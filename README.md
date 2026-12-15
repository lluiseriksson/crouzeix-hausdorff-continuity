# C^1 Hausdorff Continuity and 2x2 Corner Discontinuity for Crouzeix's Constants

**Author:** Lluis Eriksson  
**License:** MIT

Verification repository for the paper *$C^1$ Hausdorff Continuity and $2 \times 2$ Corner Discontinuity for Crouzeix's Constants*, addressing Crouzeix (2016, Section 11, Open Problem 12), AIM Workshop on Crouzeix's Conjecture (2017, Problems 7.1 and 2.2), and Crouzeix (2016, Section 11, Open Problem 11 for all $C^1$ domains).

## Main Results

1. **All-dimension $C^1$ Hausdorff continuity and attainment (Theorem 1):** For every $d \ge 2$ and every bounded convex open domain $\Omega \subset \mathbb{C}$ with $C^1$ boundary, both $\Omega' \mapsto C(\Omega', d)$ and $\Omega' \mapsto C_{cb}(\Omega', d)$ are continuous at $\Omega$ in the Hausdorff metric (in particular, converging to $2$ at the unit disk $\mathbb{D}$ independently of Crouzeix's conjecture), and both constants are attained by an extremal $d \times d$ matrix with spectrum in $\Omega$.
2. **All-dimension thin-lens strip limit (Theorem 2):** For circular lenses $L_\alpha = D(i\cot\alpha, \csc\alpha) \cap D(-i\cot\alpha, \csc\alpha)$ and every $d \ge 2$, $\lim_{\alpha \to 0^+} C(L_\alpha, d) = C(S_0, d)$ and $\lim_{\alpha \to 0^+} C_{cb}(L_\alpha, d) = C_{cb}(S_0, d)$.
3. **Exact $2 \times 2$ strip constant and truncated-lens lower bound (Theorem 3):** $C(S_0, 2) = C_{cb}(S_0, 2) = \max_{t > 0} \frac{\tanh(\pi t/4)}{t}(1 + \sqrt{1 + t^2}) \in [1.587659298101, 1.587659298118]$, whereas truncated lenses $L_{\alpha, \varepsilon} \to L_\alpha$ and $C^1$ smoothings $\Omega_{\alpha, \varepsilon}^{\mathrm{sm}} \to L_\alpha$ satisfy $\liminf_{\varepsilon \to 0^+} C(\Omega_{\alpha, \varepsilon}^{\mathrm{sm}}, 2) \ge \Phi(\alpha) \to H_* := \frac{\pi}{2\tanh(\pi/2)} \in [1.712688574959, 1.712688574960]$.
4. **Discontinuity at cornered convex domains for $d = 2$ (Theorem 4):** For all sufficiently small $\alpha > 0$, both $\Omega \mapsto C(\Omega, 2)$ and $\Omega \mapsto C_{cb}(\Omega, 2)$ are discontinuous at $L_\alpha$ in the Hausdorff metric, even along $C^1$ convex approximants, with asymptotic jump exceeding $H_* - C(S_0, 2) > 1/8$. (Continuity at non-$C^1$ domains for $d \ge 3$ and for $C(\Omega)$ remains open.)
5. **Line-segment degeneration and shape dependence (Theorem 5, AIM Problem 2.2):** $C(I, d) = 1$ for any non-degenerate line segment $I$, yet Crouzeix's universal $3/2$ bound rules out convergence to $1$, and thin lenses versus thin rectangles and $C^1$ stadia have asymptotic $2 \times 2$ bounds separated by more than $1/8$.

## Verification Layers

| Layer | Command | Description |
|---|---|---|
| Exact-Q (zero float) | `python -W error verify/verify_zero_float.py` | AST `(0,0,0)` pure `fractions.Fraction` interval certification |
| 50-digit `mpmath` | `python -W error verify/hp_check.py` | 50-digit high-precision check (`HP_ALL_PASS`) |
| Paper consistency | `python -W error verify/check_paper_constants.py` | Digit-for-digit check of `paper/main.tex` against exact-Q |
| Test suite | `pytest -W error -v` | Positive witnesses and adversarial negative controls |
| Lean 4.36.0 | `cd lean && lake build && lake env lean AuditAxioms.lean` | 13 core algebraic lemmas over `Int`, `Init`-only, `-DwarningAsError=true` |
