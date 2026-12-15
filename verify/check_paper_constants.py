#!/usr/bin/env python3
"""
Cross-check paper/main.tex against verify/verify_zero_float.py:
  1) Exact digit-for-digit match of every certified numerical bound.
  2) Zero em/en/double dashes ('--', '—', '–') in paper/main.tex.
  3) Canonical author 'Lluis Eriksson' with zero accented variants.
"""

import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
TEX_PATH = REPO_ROOT / "paper" / "main.tex"
ZF_PATH = REPO_ROOT / "verify" / "verify_zero_float.py"


def main():
    tex = TEX_PATH.read_text(encoding="utf-8")

    # 1) Author & branding gate
    assert "Lluis Eriksson" in tex, "Missing canonical author 'Lluis Eriksson'"
    for bad in ["Lluís", "Llu\\'is", "Llu\\'{i}s", "Llu{\\'i}s"]:
        assert bad not in tex, f"Forbidden accented author variant found: {bad}"

    # 2) Zero dashes gate
    for dash in ["--", "\u2014", "\u2013"]:
        assert dash not in tex, f"Forbidden dash {dash!r} found in paper/main.tex"

    # 3) Run verify_zero_float.py and cross-check every certified bound digit-for-digit
    proc = subprocess.run(
        [sys.executable, "-W", "error", str(ZF_PATH)],
        capture_output=True,
        text=True,
        check=True,
    )
    out = proc.stdout
    assert "ZERO_FLOAT_ALL_PASS" in out

    required_tokens = [
        "0.76844153447",
        "0.76844153448",
        "1.587659298101",
        "1.587659298118",
        "1.712688574959",
        "1.712688574960",
        "0.125029276842",
        "0.125029276859",
        "0.8578023022",
        "0.8578023023",
        "1.7085730359",
        "1.7085730360",
        "1.7043581454",
        "1.7043581455",
        "1.6911207727",
        "1.6911207728",
        "1.6671047178",
        "1.6671047179",
    ]
    for tok in required_tokens:
        assert tok in tex, f"Certified constant {tok} missing from paper/main.tex"

    # Also verify exact match with verify_zero_float.py output (floor lo, ceil hi)
    zf_tokens = [
        "PI_IV=[3.141592653589, 3.141592653590]",
        "T_STAR_BRACKET=[0.76844153447, 0.76844153448]",
        "C_S0_2_EXACT_IV=[1.587659298101, 1.587659298118]",
        "H_STAR_IV=[1.712688574959, 1.712688574960]",
        "JUMP_GAP_IV=[0.125029276842, 0.125029276859]",
        "DFDV_CUTOFF_IV=[0.8578023022, 0.8578023023]",
        "PHI_1deg=[1.7085730359, 1.7085730360]",
        "PHI_2deg=[1.7043581454, 1.7043581455]",
        "PHI_5deg=[1.6911207727, 1.6911207728]",
        "PHI_10deg=[1.6671047178, 1.6671047179]",
    ]
    for line in zf_tokens:
        assert line in out, f"Expected line {line!r} not found in verify_zero_float.py output"

    print("PAPER_CONSTANTS_AND_STYLE_PASS")


if __name__ == "__main__":
    main()
