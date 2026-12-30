"""Guard against version-bump mangling of the reflector / DNS IPs.

The engine's DNS fast-lane and ICMP OWD quorum had drifted to the non-existent
``1.1.2.1`` (and the README to ``1.1.7.1``) while the authoritative probe engine
(``src/tether-events.swift``), the Lean spec and the paper all still used the
real Cloudflare anycast address ``1.1.1.1``. The ``1.1.N.1`` shape (N != 1) is
consistent with a version-string find-replace (``1.1.1`` -> ``1.1.7``) that also
caught the embedded IP, though the exact commit is not confirmed. Either way the
fix is the same: every shipped reflector/DNS reference must be ``1.1.1.1``.

Same class of bug as the version/assertion-count drift already guarded: a
constant that must stay identical everywhere a user or the build reads it.
"""

import os
import re
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# The canonical directional-RTT quorum + DNS resolvers used by the engine.
CLOUDFLARE_PRIMARY = "1.1.1.1"
CLOUDFLARE_SECONDARY = "1.0.0.1"
QUAD9 = ("9.9.9.9", "149.112.112.112")

# Any 1.1.N.1 with N != 1 is the version-bump mangling signature.
MANGLED = re.compile(r"\b1\.1\.[02-9]\.1\b")

# Files that a user, the build, or the proofs can read a reflector IP from.
SCANNED_FILES = [
    "bin/tether-optimize",
    "README.md",
    "src/tether-events.swift",
    "src/tether-menubar.swift",
    "proofs/TetherOptimizeSpec.lean",
    "paper/MIRABILIS_TETHER_PAPER.md",
    "paper/mirabilis_tether.tex",
]


def _read(rel):
    with open(os.path.join(ROOT, rel), encoding="utf-8", errors="replace") as fh:
        return fh.read()


class ReflectorConsistencyTest(unittest.TestCase):
    def test_no_version_mangled_ip_in_shipped_files(self):
        offenders = []
        for rel in SCANNED_FILES:
            path = os.path.join(ROOT, rel)
            if not os.path.exists(path):
                continue
            for lineno, line in enumerate(_read(rel).splitlines(), 1):
                if MANGLED.search(line):
                    offenders.append(f"{rel}:{lineno}: {line.strip()[:90]}")
        self.assertEqual(
            offenders, [], "version-mangled reflector IP (expected 1.1.1.1):\n" + "\n".join(offenders)
        )

    def test_engine_uses_canonical_cloudflare(self):
        engine = _read("bin/tether-optimize")
        self.assertIn(CLOUDFLARE_PRIMARY, engine, "engine lost the Cloudflare primary resolver")
        self.assertIn(CLOUDFLARE_SECONDARY, engine, "engine lost the Cloudflare secondary resolver")
        self.assertNotIn("1.1.2.1", engine, "engine still points at the mangled 1.1.2.1")

    def test_swift_engine_quorum_is_authoritative_set(self):
        swift = _read("src/tether-events.swift")
        for addr in QUAD9 + (CLOUDFLARE_PRIMARY,):
            self.assertIn(addr, swift, f"Swift probe engine missing quorum reflector {addr}")


if __name__ == "__main__":
    unittest.main()
