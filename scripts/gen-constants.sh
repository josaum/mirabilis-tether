#!/usr/bin/env bash
#
# gen-constants.sh — single source of truth for the verified packet-size
# constants. The Lean spec (proofs/TetherOptimizeSpec.lean) *proves* properties
# of specific MTU/MSS numerals (e.g. Theorem `mss_1380_never_fragments`). This
# script copies those exact numerals into the generated block of the shipped
# engine (bin/tether-optimize) so the values the implementation runs with are,
# by construction, the values the theorems reason about.
#
#   scripts/gen-constants.sh            # --check: fail if engine block has drifted
#   scripts/gen-constants.sh --print    # print the block that *should* be in the engine
#   scripts/gen-constants.sh --write     # rewrite the engine's generated block in place
#
# Bash 3.2 compatible (ships on stock macOS): no associative arrays, no mapfile.
set -euo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "${HERE}/.." && pwd)"
LEAN="${ROOT}/proofs/TetherOptimizeSpec.lean"
ENGINE="${ROOT}/bin/tether-optimize"

BEGIN_MARKER="# >>> GENERATED verified constants (scripts/gen-constants.sh from proofs/TetherOptimizeSpec.lean) >>>"
END_MARKER="# <<< GENERATED verified constants <<<"

# Lean constant name  ->  engine shell variable. Order here is the emit order.
# Each Lean name must be a bare `def NAME : Nat := <int>` in the spec.
PAIRS="
hotspotInterfaceMtu HOTSPOT_MTU
hotspotClampedMss   HOTSPOT_MSS
overlayClampedMss   OVERLAY_MSS
homeWifiMtu         HOME_WIFI_MTU
homeWifiIpv4Mss     HOME_WIFI_MSS
homeWifiIpv6Mss     HOME_WIFI_V6MSS
homeOverlayMss      HOME_OVERLAY_MSS
"

die() { printf 'gen-constants: %s\n' "$*" >&2; exit 2; }

[ -f "$LEAN" ]   || die "Lean spec not found: $LEAN"
[ -f "$ENGINE" ] || die "engine not found: $ENGINE"

# Extract the integer from `def <name> : Nat := <int>` (comments after the int ok).
lean_value() {
  lv_name="$1"
  lv_line="$(grep -E "^[[:space:]]*def[[:space:]]+${lv_name}[[:space:]]*:[[:space:]]*Nat[[:space:]]*:=" "$LEAN" | head -1 || true)"
  [ -n "$lv_line" ] || die "no Lean def for '${lv_name}' (spec changed? update PAIRS)"
  lv_val="$(printf '%s\n' "$lv_line" | sed -E 's/^.*:=[[:space:]]*([0-9]+).*$/\1/')"
  case "$lv_val" in
    ''|*[!0-9]*) die "Lean def '${lv_name}' has a non-numeric value: ${lv_line}" ;;
  esac
  printf '%s' "$lv_val"
}

generate_block() {
  printf '%s\n' "$BEGIN_MARKER"
  printf '%s\n' "# Do NOT hand-edit: these ARE the Lean spec's numerals. Run 'make verify-constants'."
  printf '%s\n' "$PAIRS" | while read -r lean_name shell_var; do
    [ -n "${lean_name:-}" ] || continue
    val="$(lean_value "$lean_name")"
    printf '%-24s # Lean: %s\n' "${shell_var}=${val}" "$lean_name"
  done
  printf '%s\n' "$END_MARKER"
}

extract_block() {
  awk -v b="$BEGIN_MARKER" -v e="$END_MARKER" '
    index($0,b){f=1} f{print} index($0,e){f=0}
  ' "$ENGINE"
}

write_block() {
  tmp_gen="$(mktemp)"; tmp_out="$(mktemp)"
  trap 'rm -f "$tmp_gen" "$tmp_out"' EXIT
  generate_block > "$tmp_gen"
  grep -qF "$BEGIN_MARKER" "$ENGINE" || die "markers missing in engine; add them once around the constant block"
  awk -v GENFILE="$tmp_gen" -v b="$BEGIN_MARKER" -v e="$END_MARKER" '
    BEGIN { n=0; while ((getline line < GENFILE) > 0) gen[n++]=line; close(GENFILE) }
    index($0,b) { for (i=0;i<n;i++) print gen[i]; inblock=1; next }
    index($0,e) { inblock=0; next }
    inblock { next }
    { print }
  ' "$ENGINE" > "$tmp_out"
  cat "$tmp_out" > "$ENGINE"
  echo "gen-constants: wrote verified-constants block into bin/tether-optimize"
}

mode="${1:---check}"
case "$mode" in
  --print) generate_block ;;
  --write) write_block ;;
  --check)
    if ! grep -qF "$BEGIN_MARKER" "$ENGINE"; then
      die "engine has no generated-constants block (run with --write once after adding markers)"
    fi
    if diff -u <(extract_block) <(generate_block) >/tmp/gen-constants.diff 2>&1; then
      echo "gen-constants: engine constants match the Lean spec ✓"
    else
      echo "gen-constants: DRIFT — engine constants differ from the Lean spec:" >&2
      cat /tmp/gen-constants.diff >&2
      echo "Fix: change the value in proofs/TetherOptimizeSpec.lean, then run 'scripts/gen-constants.sh --write'." >&2
      exit 1
    fi
    ;;
  *) die "unknown mode '$mode' (use --check | --print | --write)" ;;
esac
