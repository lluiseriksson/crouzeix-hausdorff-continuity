# Hausdorff Continuity and Discontinuity of Crouzeix's Constant on Convex Domains

**Author:** Lluis Eriksson  
**License:** MIT

Complete verification repository for the paper *Hausdorff Continuity and Discontinuity of Crouzeix's Constant on Convex Domains*, resolving Crouzeix (2016, Section 11, Open Problem 12), AIM Workshop on Crouzeix's Conjecture (2017, Problems 7.1 and 2.2), and Crouzeix (2016, Section 11, Open Problem 11 for all $C^1$ domains).

## Main Results

1. **All-dimension $C^1$ Hausdorff continuity and attainment (Theorem 1):** For every $d \ge 2$ and every bounded convex open domain $\Omega \subset \mathbb{C}$ with $C^1$ boundary, both $\Omega' \mapsto C(\Omega', d)$ and $\Omega' \mapsto C_{cb}(\Omega', d)$ are continuous at $\Omega$ in the Hausdorff metric (in particular, converging unconditionally to $2$ at the unit disk $\mathbb{D}$), and both constants are attained by an extremal $d \times d$ matrix with spectrum in $\Omega$.
2. **All-dimension thin-lens strip limit (Theorem 2):** For circular lenses $L_\alpha = D(i\cot\alpha, \csc\alpha) \cap D(-i\cot\alpha, \csc\alpha)$ and every $d \ge 2$, $\lim_{\alpha \to 0^+} C(L_\alpha, d) = C(S_0, d)$ and $\lim_{\alpha \to 0^+} C_{cb}(L_\alpha, d) = C_{cb}(S_0, d)$.
3. **Exact $2 \times 2$ strip constant and truncated-lens lower bound (Theorem 3):** $C(S_0, 2) = C_{cb}(S_0, 2) = \max_{t > 0} \frac{\tanh(\pi t/4)}{t}(1 + \sqrt{1 + t^2}) \in [1.587659298101, 1.587659298118]$, whereas truncated lenses $L_{\alpha, \varepsilon} \to L_\alpha$ and $C^1$ smoothings $\Omega_{\alpha, \varepsilon}^{\mathrm{sm}} \to L_\alpha$ satisfy $\liminf_{\varepsilon \to 0^+} C(\Omega_{\alpha, \varepsilon}^{\mathrm{sm}}, 2) \ge \Phi(\alpha) \to H_* := \frac{\pi}{2\tanh(\pi/2)} \in [1.712688574959, 1.712688574960]$.
4. **Discontinuity at cornered convex domains (Theorem 4):** For all sufficiently small $\alpha > 0$, $\Omega \mapsto C(\Omega, 2) = C_{cb}(\Omega, 2)$ is discontinuous at $L_\alpha$ in the Hausdorff metric, even along $C^1$ convex approximants, with asymptotic jump exceeding $H_* - C(S_0, 2) > 1/8$.
5. **Line-segment degeneration (Theorem 5, AIM Problem 2.2):** $C(I, d) = 1$ for any non-degenerate line segment $I$, yet $\liminf_{\Omega_n \to I} C(\Omega_n, 2) \ge 3/2$ for all bounded convex open $\Omega_n \to I$, and thin lenses versus thin rectangles or $C^1$ stadia produce distinct limits separated by more than $1/8$.

## Verification Layers

| Layer | Command | Description |
|---|---|---|
| Exact-Q (zero float) | `python -W error verify/verify_zero_float.py` | AST `(0,0,0)` pure `fractions.Fraction` interval certification |
| 50-digit `mpmath` | `python -W error verify/hp_check.py` | 50-digit high-precision check (`HP_ALL_PASS`) |
| Paper consistency | `python -W error verify/check_paper_constants.py` | Digit-for-digit check of `paper/main.tex` against exact-Q |
| Test suite | `pytest -W error -v` | Positive witnesses and adversarial negative controls |
| Lean 4.36.0 | `cd lean && lake build && lake env lean AuditAxioms.lean` | 13 core algebraic theorems, `Init`-only, `-DwarningAsError=true` |
