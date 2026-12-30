# Mirabilis-Tether (`tether-optimize` v1.1.7)
### *Mirabilis Abbreviatio* — Formally Verified macOS Personal Hotspot & WAN Optimizer

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24100456.svg)](https://doi.org/10.5281/zenodo.24100456)
[![Lean 4 Kernel Verified](https://img.shields.io/badge/Lean_4-110_Theorems_(0_Axioms)-3fb950)](proofs/TetherOptimizeSpec.lean)
[![Live Assertions](https://img.shields.io/badge/Live_Assertions-84%2F84_Passing-58a6ff)](bin/tether-optimize)
[![macOS Platform](https://img.shields.io/badge/macOS-Apple_Silicon_%26_XNU-bc8cff)](https://github.com/josaum/mirabilis-tether)
[![Research Paper](https://img.shields.io/badge/Paper-PDF_%26_LaTeX-f0883e)](paper/mirabilis_tether.pdf)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0000--4863--9143-a6ce39)](https://orcid.org/0009-0000-4863-9143)

**Mirabilis-Tether** (`tether-optimize`) is an event-driven macOS kernel optimization product and native Menu Bar suite that eliminates cellular baseband bufferbloat, Wi-Fi `awdl0` channel-hopping stutters, GTP-U/CLAT46 packet fragmentation, and background sync saturation when tethered to an iPhone, iPad, or Android Personal Hotspot (over Wi-Fi `en0` or USB `en7`/`en17`), while automatically restoring unshaped PPPoE-safe Gigabit Home Wi-Fi/LAN settings on disconnect.

The control laws, state machine, packet-size bounds, and statistical estimators are formally specified as an **axiom-free Lean 4 model** and discharged by **110 zero-axiom constructive theorems** ([`proofs/TetherOptimizeSpec.lean`](proofs/TetherOptimizeSpec.lean)), documented in the accompanying paper ([**PDF**](paper/mirabilis_tether.pdf) | [**Markdown**](paper/MIRABILIS_TETHER_PAPER.md) | [**LaTeX**](paper/mirabilis_tether.tex)). The proofs establish properties of that model and of the exact numeric constants it fixes; they are **not** a proof that the shell engine implements the model. The gap is partly closed mechanically: the engine's verified packet-size constants (MTU/MSS) *are* the Lean numerals, checked in CI (`make verify-constants`), and runtime behavior is continuously exercised by **84 live system & unit assertions** (`tether-optimize test`). See [§6 Scope of verification](#scope-of-verification) for exactly what is and isn't guaranteed.

---

## 1. Core Benefits: Why Stock macOS Tethering Stalls & How Mirabilis-Tether Fixes It

When a Mac tethers to an iPhone, iPad, or Android phone, six compounding OS and radio pathologies degrade interactive performance:

1. **Baseband Queue Bufferbloat (`16 MB` Socket Buffers $\to$ `>1,000 ms` Stalls)**:
   - *Pathology*: Stock macOS allows TCP send/receive buffers to balloon up to `16 MB` (`net.inet.tcp.sendspace` / `autorcvbufmax`), dumping megabytes of bulk frames into the phone's cellular baseband FIFO and causing `450–1,200+ ms` latency spikes (proven worst-case `>13 s` at 8 Mbps in **Theorem 8**).
   - *Fix*: Clamps socket buffers, enables L4S + FQ-CoDel ECN (`net.inet.tcp.l4s=1`), reserves an 80% proportional Fast-Lane (`dnctl` Pipes `#10`/`#11`) for interactive traffic (`ICMP`, `DNS`, `SSH`, `NTP`, `DoT`, `WireGuard`), and shapes bulk queues (`Pipes #12`/`#13`) via **Pontryagin's Maximum Principle** around target queue delay $\tau_0 = 20\text{ ms}$ (**Theorems 9, 101–105**).
2. **Self-Inflicted Download Throttling During Heavy Uploads (Symmetric Ping Blindness)**:
   - *Pathology*: Standard autorate controllers measure symmetric Echo RTT (`Type 8/0`). When a cloud backup or `git push` saturates the 5G/LTE uplink, symmetric RTT rises and the controller mistakenly slashes the *download* pipe by 50–80%.
   - *Fix*: Uses parallel BSD `SOCK_DGRAM` `IPPROTO_ICMP` **RFC 792 Type 13/14 Timestamp probes** across a 3-reflector quorum (`9.9.9.9`, `149.112.112.112`, `1.1.1.1`) to cancel arbitrary host-reflector clock offset $\theta \in \mathbb{Z}$ and isolate directional queueing delays $(\Delta q_\uparrow, \Delta q_\downarrow)$ (**Theorems 106 & 107**).
3. **Multi-Second Lag on Abrupt Cellular Fades (`5,500 ms` AIMD Decay vs `500 ms` 1-Step Capture)**:
   - *Pathology*: When stepping into an elevator or cellular shadow (e.g., capacity drops from `100 Mbps` to `12 Mbps`), multiplicative decrease (`×0.8` per step) takes **11 control cycles (`5.5 seconds`)** to catch up, causing massive packet loss.
   - *Fix*: Computes the **Revealed-Capacity Costate** $\lambda_{\text{cap}}(W, \hat{r}) = \lfloor W/(\hat{r}+1)\rfloor + 1$ from zero-fork 64-bit `NET_RT_IFLIST2` kernel byte counters, snapping $u^\star(\lambda)$ to the true bottleneck $\hat{r} = 12\text{ Mbps}$ in **a single `500 ms` step** (**Theorem 108**).
4. **Heavy-Tailed Cellular Jitter Underestimation (Gaussian/Plug-in Fallacy)**:
   - *Pathology*: 5G/LTE scheduling spikes follow power-law Pareto/Lomax tails where finite-sample Maximum Likelihood Estimation ($\widehat{\alpha}_{\text{MLE}}$) overestimates $\alpha$ by $\frac{n}{n-1}$, systematically understating tail risk.
   - *Fix*: Applies exact `InvGamma(n, nα)` small-sample debiasing $\widehat{\alpha}_0 = \frac{n-1}{S_n}$, computes the **Cirillo–Taleb Shadow Mean** (which remains finite even when $\alpha \le 1$), and drives the Pontryagin adjoint forcing $\Psi$ accordingly (**Theorems 96–100, 104**).
5. **AirDrop (`awdl0`) Channel-Hopping Radio Stutters (`120 ms` Periodic Spikes)**:
   - *Pathology*: While tethered over Wi-Fi (`en0`), macOS periodically switches the Wi-Fi radio off the hotspot channel to scan Apple Wireless Direct Link (`awdl0`) social channels.
   - *Fix*: Automatically holds `awdl0` `DOWN` while tethered over Wi-Fi hotspot (`en0`), and automatically restores `awdl0` `UP` when tethered via USB cable (`en7`/`en17`) or on Home Wi-Fi/LAN (**Theorems 33–38**).
6. **GTP-U / CLAT46 & Overlay VPN (`utun*`) Fragmentation Blackholes**:
   - *Pathology*: Cellular carriers encapsulate packets in GTP-U and RFC 7335 CLAT46 (`464XLAT`), reducing effective MTU below `1500 B`. Inner WireGuard/Tailscale tunnels (`utun*`) add another `80 B` of overhead, causing silent PMTU blackholes.
   - *Fix*: Enforces a dual PF MSS scrub Galois adjunction: `MTU 1420 B` + outer `max-mss 1380 B` + inner `utun*` `max-mss 1220 B` on Hotspot (and PPPoE-safe `MTU 1492 B` + outer `1452/1432 B` + inner `1332 B` on Home networks) (**Theorems 13–28, 93**).

---

## 2. Empirical Measurements & Verified Benchmarks

All measurements below were executed live on an **Apple M1 Mac** (`macOS 26.5.2`, XNU kernel, Lean `4.35.0`, Wireshark `tshark`/`dumpcap` with `tether_optimize.lua`). We strictly distinguish **live empirical measurements** from **machine-checked mathematical bounds**.

### Why not just a $40 travel router with CAKE?

A travel router's queue fix sits *downstream* of this Mac. The bufferbloat here is
created on the Mac itself — stock macOS balloons TCP socket buffers toward 16 MB and
shoves a burst into the phone before any router ever sees it. Fixing it requires
clamping the queue where it forms: on the tethered Mac. That is exactly what this
tool does, with no extra box to carry, charge, or get past IT.

### Prove it on your link

The theorems prove the policy is correct; `benchmark` proves it helps on your
hardware — a saturated-link A/B with shaping off vs on:

```bash
sudo tether-optimize benchmark --seconds 30
```

Read the before/after `RTT p95` under load. Full procedure in
[`docs/benchmark.md`](docs/benchmark.md).

### 2.1 Live System & Kernel Microbenchmarks (Measured on Apple M1)

| Subsystem / Operation | Legacy / Baseline Approach | Mirabilis-Tether (`v1.1.7`) | Measured Result / Speedup | Reproducibility Command |
| :--- | :--- | :--- | :--- | :--- |
| **64-bit Interface Byte Sensing** | Forking `/usr/sbin/netstat -ibn` (`5.41 ms` / call) | In-process `sysctl(NET_RT_IFLIST2)` (`if_msghdr2`) | **`7.8 µs` / call (`697×` faster, `0` forks)** | `tether-events --probe en0` |
| **Idle Daemon CPU & Memory** | Polling shell loops (`0.4%` CPU, `20` pings/min) | `kqueue` + `AF_ROUTE` (`tether-events`) | **`0.0%` CPU, `2.64 MB` RSS (`2,704 KB`), `0` idle pings** | `ps -o pid,%cpu,rss,comm -p $(pgrep -x tether-events)` |
| **Native Menu Bar App Footprint** | Electron / WebView tray apps (`150–400 MB` RSS) | Native Cocoa `TetherMenubar.app` (`EVFILT_VNODE`) | **`0.0%` CPU, `13.0 MB` RSS (`13,360 KB`)** | `ps -o pid,%cpu,rss,comm -p $(pgrep -x tether-menubar)` |
| **RFC 792 One-Way Delay $\theta$-Cancellation** | Unusable raw timestamps ($\tilde{d}_\uparrow = +1567\text{ ms}$, $\tilde{d}_\downarrow = -1557\text{ ms}$) | Clock-offset-cancelled conservation sum $\tilde{d}_\uparrow + \tilde{d}_\downarrow$ | **`1567 + (-1557) = 10 ms` (vs `11 ms` `median3` RTT; $\theta \approx 1.56\text{ s}$ cancelled)** | `tether-optimize owd-probe` |
| **Live 4s Wire-Level Packet Audit** | Uninspected L3/L4 framing (`791` frames, `82.6 KB`) | `dumpcap -s 128` + `tshark` + `tether_optimize.lua` | **Max L3 `1480 B` ($\le 1492\text{ B}$), `frag=0`, `retrans=0`, `dup_ack=0`, `zero_win=0`** | `tether-optimize pcap 4` |
| **Live ACK RTT Fat-Tail Analysis** | Naive plug-in sample mean & quantile (`n = 19` ACK spikes $\ge 3.82\text{ ms}$) | Debiased $\widehat{\alpha}_0 \sim \text{InvGamma}(19, 19\alpha)$ + Predictive Lomax | **$\widehat{\alpha}_0 = 1.22 \pm 0.30$ (raw MLE `1.28`), Shadow Mean `21.4 ms` (vs `18.6 ms` sample), $\text{VaR}_{99}^\star = 220.8\text{ ms}$ (vs `137.8 ms` naive — captures `+60.2%` hidden tail risk)** | `tether-optimize pcap 4` |
| **Dead Proxy & USB Guard Sweep** | Unconditional `networksetup` calls (stalls on shadow USB ports) | Attached-only `iface_exists` + `SCPreferences` guard | **`<= 1.0 s` across all attached & unplugged USB ports** | `tether-optimize test` (`PASS 33`) |
| **Lean 4 Formal Proof Check** | Unverified shell heuristics (`0` proofs) | `TetherOptimizeSpec.lean` (`4,099` lines, `0` imports) | **`110 / 110` theorems kernel-verified in `17.5 s` (`0` axioms)** | `tether-optimize verify-lean` |

### 2.2 Machine-Checked Mathematical Guarantees (Lean 4 Kernel Verified)

| Control / Network Scenario | Unoptimized / Classical Behavior | Mirabilis-Tether Formal Bound | Verified Lean 4 Theorem |
| :--- | :--- | :--- | :--- |
| **Worst-Case Uplink Bufferbloat (`16 MB` buf @ `8 Mbps`)** | $16,777,216\text{ B} / 1,000\text{ B/ms} = \mathbf{16,777\text{ ms}}$ (`> 13 s`) stall | Clamped buffer + pipe drain **$< 22\text{ ms}$** ($\tau_0 = 20\text{ ms}$) | [`unthrottled_causes_13s_bufferbloat`](proofs/TetherOptimizeSpec.lean) & [`hotspot_pipe_drain_under_22ms`](proofs/TetherOptimizeSpec.lean) (Thms 8–9) |
| **Abrupt Cellular Fade (`100 Mbps` $\to$ `12 Mbps` Elevator Drop)** | `11` AIMD ticks (`×0.8`/step) = **`5,500 ms`** overshoot | $\lambda_{\text{cap}}(2000, 12) = 154\text{ ms} \implies u^\star(154) = 12\text{ Mbps}$ in **`1` tick (`500 ms`, `11×` faster)** | [`revealed_capacity_costate_single_step_capture`](proofs/TetherOptimizeSpec.lean#L3699-L3740) (Thm 108) |
| **Byzantine Single-Reflector Spike (`350 ms` Rate-Limit Glitch)** | Single-host ping triggers false `×0.8` rate cut | Birkhoff distributive `median3(6, 8, 350) = 8 ms` (**`0%` false throttle across all $3!$ permutations**) | [`multi_reflector_median3_byzantine_resilience`](proofs/TetherOptimizeSpec.lean#L3641-L3671) (Thm 107) |
| **Small-Sample Hill-Taleb Tail Bias ($n = 4$)** | Raw MLE $\widehat{\alpha}_{\text{MLE}}$ overestimates $\alpha$ by $+33.3\%$ ($\frac{4}{3}\alpha$) | Exact `InvGamma(n, nα)` MVUE correction $\widehat{\alpha}_0 = \frac{n-1}{n}\widehat{\alpha}_{\text{MLE}}$ (**`0` first-moment bias**) | [`inv_gamma_mle_small_sample_bias_identity`](proofs/TetherOptimizeSpec.lean#L2700-L2735) (Thm 96) |
| **BDP-Isochronous CoDel/GRED Scaling ($r \in [2, 100]\text{ Mbps}$)** | Static `4/14` packet thresholds starve 5G or bloat LTE | Strict invariant $2 \le \text{min\_th}(r) < \text{max\_th}(r) < \text{slots}(r) \le 90$ (`2/6/10` at 2M $\to$ `24/64/90` at 100M) | [`bdp_isochronous_gred_invariants_and_monotonicity`](proofs/TetherOptimizeSpec.lean#L3767-L3882) (Thm 109) |

---

## 3. Architecture & Mathematical Stack

| Layer | Component | Mechanism & Formal Guarantee |
| :--- | :--- | :--- |
| **1. Event-Driven XNU Reactor** | [`src/tether-events.swift`](src/tether-events.swift) | `AF_ROUTE` raw kernel socket + `kqueue` (`EVFILT_VNODE`, `EVFILT_TIMER`, `EVFILT_PROC`) + zero-fork 64-bit `NET_RT_IFLIST2` byte counters. `0` radio probes in idle (`<16 KB/s`, `3000 ms` sleep); `500 ms` fast control under load (**Theorem 110**). |
| **2. Clock-Offset-Cancelled OWD Quorum** | [`src/tether-events.swift`](src/tether-events.swift) | Parallel BSD `SOCK_DGRAM` `IPPROTO_ICMP` 3-reflector quorum (`9.9.9.9` & `149.112.112.112` RFC 792 Type 13/14 Timestamp + `1.1.1.1` Type 8/0 Echo). Cancels arbitrary host-reflector clock offset $\theta \in \mathbb{Z}$ (**Theorem 106**) and rejects single-reflector glitches via Birkhoff distributive `median3` (**Theorem 107**). |
| **3. Taleb Fat-Tail Estimation** | [`bin/tether-optimize`](bin/tether-optimize) | Models Pareto/Lomax tail index $\widehat{\alpha}_{\text{MLE}} \sim \text{InvGamma}(n, n\alpha)$, applies exact $\frac{n-1}{n}$ small-sample debiasing $\widehat{\alpha}_0 = \frac{n-1}{S_n}$, and computes the Cirillo–Taleb Shadow Mean across $\alpha \le 1$ (**Theorems 96–100**). |
| **4. Pontryagin Hamiltonian Control** | [`bin/tether-optimize`](bin/tether-optimize) | Maximizes the discrete Kelly–Pontryagin Hamiltonian $\mathcal{H}(q, u, -\lambda) = U_W(u) + \lambda(u_{\max} - u)$ via Galois floor-division duality $u^\star(\lambda) = \operatorname{clamp}_{[u_{\min}, u_{\max}]}(\lfloor W/\lambda \rfloor)$ (**Theorems 101–105**) with 1-step revealed-capacity fade capture $\lambda_{\text{cap}}(W, \hat{r}) = \lfloor W/(\hat{r}+1)\rfloor + 1$ (**Theorem 108**). |
| **5. Dual PF Scrub & BDP-Isochronous GRED** | [`bin/tether-optimize`](bin/tether-optimize) | Enforces outer MSS (`1380 B` Hotspot / `1452 B` Home IPv4 / `1432 B` Home IPv6), inner VPN `utun*` MSS (`1220 B` Hotspot / `1332 B` Home), and rate-adaptive CoDel/GRED dummynet queues (**Theorems 13–28, 93, 109**). |
| **6. Native macOS Menu Bar App** | [`src/tether-menubar.swift`](src/tether-menubar.swift) | `TetherMenubar.app` (`LSUIElement` Cocoa app) watching `/usr/local/var/tether-optimize/ui.snapshot` via `EVFILT_VNODE` with zero main-thread blocking. |
| **7. Wireshark Lua Post-Dissector** | [`wireshark/tether_optimize.lua`](wireshark/tether_optimize.lua) | Registers `tether.l3_len`, `tether.syn_mss`, `tether.syn_ecn`, `tether.fast_lane`, `tether.ecn`, and `tether.icmp_owd` for 1-command header-only wire audits (`tether-optimize pcap`). |

---

## 4. Repository Layout

```text
tether-optimize/
├── Makefile                                  # Build, verify, test, and .pkg release targets
├── README.md                                 # Product architecture, benchmarks & runbook
├── paper/
│   ├── mirabilis_tether.pdf                  # Typeset research paper (PDF)
│   ├── mirabilis_tether.tex                  # LaTeX source of the research paper
│   └── MIRABILIS_TETHER_PAPER.md             # GitHub-rendered Markdown edition of the paper
├── bin/
│   ├── tether-optimize                       # Portable CLI & root daemon engine (v1.1.7)
│   └── tether-events                         # Compiled XNU kqueue + RFC 792 OWD reactor
├── src/
│   ├── tether-events.swift                   # XNU kqueue + PF_ROUTE + RFC 792 OWD reactor source
│   └── tether-menubar.swift                  # Native macOS Cocoa Menu Bar application source
├── proofs/
│   └── TetherOptimizeSpec.lean               # 110 zero-axiom constructive Lean 4 theorems
├── wireshark/
│   └── tether_optimize.lua                   # Wireshark Lua post-dissector (incl. RFC 792 OWD)
├── launchd/
│   ├── com.josaum.tether-optimize.plist.in   # Root LaunchDaemon template
│   └── com.josaum.tether-menubar.plist.in    # User LaunchAgent template
├── scripts/
│   ├── install.sh                            # Zero-dependency macOS installer
│   ├── uninstall.sh                          # Clean uninstaller & profile restorer
│   └── build-release.sh                      # Builds macOS .pkg + .tar.gz + SHA256SUMS.txt
├── config/
│   ├── watchlist.conf                        # Empty peer-watchlist template (site-local, one host per line)
│   └── peers.example.lua                     # Schema for site-local Wireshark peer labels
├── tests/
│   ├── test_workbench.py                     # Server parser & snapshot unit tests
│   └── test_watchlist.py                     # Watchlist emitter + no-personal-data guard
├── web/
│   ├── index.html                            # Markup-only workbench page
│   ├── serve.py                              # Loopback telemetry server (/api/snapshot, /api/history, /api/rules)
│   └── static/
│       ├── app.css                           # Styling and design tokens
│       └── app.js                            # Live polling, charts, model math, theorem browser
└── dist/
    ├── TetherOptimize-1.1.7-macos-arm64.pkg
    ├── TetherOptimize-1.1.7-macos-arm64.tar.gz
    └── SHA256SUMS.txt
```

---

## 5. Quick Start & CLI Reference

### Install or Upgrade

```bash
git clone https://github.com/josaum/mirabilis-tether.git ~/tether-optimize
cd ~/tether-optimize
./scripts/install.sh
```

### Site-Local Peer Watchlist

Firewall peer rules are **not** hardcoded. `~/.config/tether-optimize/watchlist.conf`
starts empty and accepts one host per line:

```
<address-or-cidr>   [in|out|both]   [all|tcp|udp|icmp]   [syn]

192.0.2.50                 # both directions, every protocol
192.0.2.60   in    udp     # inbound UDP only
192.0.2.61   in    tcp syn # inbound connection attempts only
```

`tether-optimize watchlist` prints the parsed entries and the exact PF rules they
produce. Wireshark peer labels live beside the plugin in `tether_peers.lua`
(see `config/peers.example.lua`); without it the dissector reports no named peers.
Both files are site-local and git-ignored.

### Everyday Commands

```bash
tether-optimize status          # Concise status (link, Pontryagin u*(λ), OWD, Taleb α̂₀, TCP, VPNs)
tether-optimize doctor          # Full environment & component readiness diagnostic
tether-optimize version         # Show product version & paths
tether-optimize web             # Serve the live workbench on 127.0.0.1:7180 and open it (--static: file copy)
tether-optimize web-stop        # Stop the local workbench server
tether-optimize watchlist       # Show the site-local peer watchlist and the PF rules it produces
tether-optimize owd-probe       # Run live 3-reflector RFC 792 One-Way Delay quorum probe
tether-optimize tail-mle        # Run Taleb InvGamma(n, nα) MLE & Pontryagin control diagnostic
tether-optimize pcap 4          # Run 4s header-only Wireshark (dumpcap/tshark/Lua) wire audit
tether-optimize cap 40 12       # Live-update hotspot ceiling to 40 Mbps down / 12 Mbps up
tether-optimize unshape         # Disable dummynet bandwidth cap (keep TCP/MSS/AWDL/QoS)
tether-optimize shape           # Re-enable dummynet bandwidth cap
tether-optimize restore         # Force Standard Home Wi-Fi / LAN profile
tether-optimize verify          # Run all 110 Lean 4 proofs + 84 live system assertions
```

---

## 6. Verification & Reproducibility

### Scope of verification

Being precise about what the "110 theorems, 0 axioms" badge does and does not mean:

- **What is proven.** `proofs/TetherOptimizeSpec.lean` is a self-contained Lean 4 *model* of the design (no Mathlib, no external imports). It has **zero `sorry`/`admit`/`axiom` declarations**, and each of the 110 theorems carries a `#print axioms` directive for which Lean reports *"does not depend on any axioms"* — not even `Classical.choice`, `propext`, or `Quot.sound` (CI now fails if that ever changes). The theorems fall into three honest tiers:
  1. *Exhaustive enumeration lemmas* over the finite interface/port/flow taxonomies (e.g. "protected ports are disjoint from hotspot candidates") — proved by case analysis. These verify the hand-written classification tables are internally consistent.
  2. *Arithmetic bounds* on the fixed packet-size constants (e.g. a `1380 B` MSS never fragments the `1450 B` cellular RA-MTU while the default `1460 B` does).
  3. The *substantive core*: the configuration **state machine** — `step`/`restoreState` preserve structural invariants, over arbitrary-length observation traces (induction), plus the AWDL/overlay/MSS guards.
- **What is _not_ proven.** There is **no extraction or refinement proof** linking the Lean model to `bin/tether-optimize`, `src/*.swift`, or `wireshark/tether_optimize.lua`. The proofs do not establish that the shell engine faithfully implements the modelled state machine. Treat the Lean layer as a verified *specification*, not a verified *implementation*.
- **What _is_ mechanically bound.** The engine's packet-size constants (MTU/MSS) are generated from the Lean numerals by [`scripts/gen-constants.sh`](scripts/gen-constants.sh) and enforced in CI via `make verify-constants`: if an engine value drifts from the value a theorem reasons about, CI fails. This binds the *constants* tier (1) to the running code.
- **Known gap.** The Swift menu bar, the web workbench, and the Lua dissector currently repeat the same MTU/MSS numerals for display/analysis; those copies are **not yet** bound by `verify-constants`. Extending the generated-constants mechanism to them is the obvious next step.

To independently verify the mathematical specification and live kernel invariants without consulting the author:

1. **Formal Proof Check (`0` axioms, `0` external imports)**:
   ```bash
   tether-optimize verify-lean
   ```
   Expected output: `All 110 tether-optimize formal specification theorems verified (0 axioms).`

2. **Unit tests and the no-personal-data guard** (no root required):
   ```bash
   python3 -m unittest discover -s tests -v
   ```
   Covers the workbench parsers (theorem catalog, PF rule grouping, sysctl
   applied-vs-live expectations, snapshot assembly), the watchlist rule emitter,
   and a guard that fails if a real LAN address, hostname or hardware address ever
   reappears in shipped files.

3. **Live System & Unit Invariant Suite**:
   ```bash
   tether-optimize test
   ```
   Expected output: `✓ 84/84 live system & unit assertions passed (0 failed)` on a fully
   installed host. The count is environment-dependent — an uninstalled checkout runs the
   reachable subset — and the suite now completes on any machine (it previously aborted
   under `set -euo pipefail` on hosts without the author's companion LaunchDaemons). Those
   site-local checks are optional and configured in `~/.config/tether-optimize/topology.local.conf`
   (see [`config/topology.conf.example`](config/topology.conf.example)). Interface names
   default to this host's reference values (`en0`/`en7`/`en17`/`en9`) but are overridable
   there (`USB_HOTSPOT_IFACES`, `PROTECTED_IFACES`, `HOME_LAN_IFACE`): detection honors the
   overrides and apply/restore act on the detected device, so the tool runs on hosts with
   different interface names. The Lean `PortId` taxonomy models the reference names only;
   user overrides are not modelled by the proofs.

4. **Distributable Package Build**:
   ```bash
   make pkg
   ```
   Produces `dist/TetherOptimize-1.1.7-macos-arm64.pkg`, `dist/TetherOptimize-1.1.7-macos-arm64.tar.gz`, and `dist/SHA256SUMS.txt`.

---

## 7. Exception Handling & Recovery Boundaries

- **Unplugged or Flapping USB Cable**: Debounced across `1.5s` transient USB resets (`watch_loop`) and guarded by `iface_exists` before touching `networksetup` or `ifconfig`.
- **ICMP Timestamp Filtered by Carrier**: If a cellular carrier strips RFC 792 Type 13/14 messages or returns non-conserving timestamps (`|(d̃_↑ + d̃_↓) - RTT| > 25 ms`), `tether-events` automatically falls back to `mode=rtt` using the `median3` Echo quorum and directional byte-activity guards.
- **Hot-Reload Without `sudo`**: When the root `com.josaum.tether-optimize` LaunchDaemon is running, atomic replacement (`mv -f`) of `~/bin/tether-optimize` triggers `EVFILT_VNODE`, causing the daemon to re-lock ownership to `root:wheel` and `exec` the new script automatically.

---

## 8. Citation & Publication Metadata

- **Author:** Dionisio Chiuratto Agourakis (`dionisio.ca@gmail.com`)
- **ORCID:** [`0009-0000-4863-9143`](https://orcid.org/0009-0000-4863-9143)
- **Zenodo DOI:** [`10.5281/zenodo.24100456`](https://doi.org/10.5281/zenodo.24100456) (Concept DOI: [`10.5281/zenodo.24100455`](https://doi.org/10.5281/zenodo.24100455))

```bibtex
@article{agourakis2026mirabilis,
  author       = {Agourakis, Dionisio Chiuratto},
  title        = {{Mirabilis-Tether: Formally Verified Cellular Hotspot Control via Pontryagin's Maximum Principle, Inverse-Gamma Fat-Tail Debiasing, and Clock-Offset-Cancelled One-Way Delay}},
  year         = {2026},
  month        = nov,
  publisher    = {Zenodo},
  version      = {1.1.7},
  doi          = {10.5281/zenodo.24100456},
  url          = {https://doi.org/10.5281/zenodo.24100456}
}
```

