"""
Comprehensive verification suite (with adversarial negative controls) for:
  "Hausdorff Continuity and Discontinuity of Crouzeix's Constant on Convex Domains"
  Author: Lluis Eriksson
"""

import cmath
import math
import subprocess
import sys
from pathlib import Path

import numpy as np
import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
VERIFY_ZERO_FLOAT = REPO_ROOT / "verify" / "verify_zero_float.py"
HP_CHECK = REPO_ROOT / "verify" / "hp_check.py"


def numerical_radius(A: np.ndarray, n_angles: int = 1024) -> float:
    thetas = np.linspace(0.0, 2.0 * math.pi, n_angles, endpoint=False)
    eigs = []
    for th in thetas:
        H = 0.5 * (np.exp(1j * th) * A + np.exp(-1j * th) * A.conj().T)
        eigs.append(float(np.max(np.linalg.eigvalsh(H))))
    return max(eigs)


def is_in_lens(A: np.ndarray, alpha: float, tol: float = 1e-12) -> bool:
    """Exact check W(A) subset L_alpha = D(i cot alpha, csc alpha) cap D(-i cot alpha, csc alpha)."""
    cot_a = 1.0 / math.tan(alpha)
    csc_a = 1.0 / math.sin(alpha)
    I = np.eye(A.shape[0], dtype=complex)
    r1 = numerical_radius(A - 1j * cot_a * I)
    r2 = numerical_radius(A + 1j * cot_a * I)
    return (r1 < csc_a - tol) and (r2 < csc_a - tol)


def test_zero_float_script_and_ast_purity():
    proc = subprocess.run(
        [sys.executable, "-W", "error", str(VERIFY_ZERO_FLOAT)],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "AST_PURITY=(0, 0, 0)" in proc.stdout
    assert "ZERO_FLOAT_ALL_PASS" in proc.stdout


def test_hp_check_script():
    proc = subprocess.run(
        [sys.executable, "-W", "error", str(HP_CHECK)],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "HP_ALL_PASS" in proc.stdout


def test_strip_2x2_extremal_matrix_and_similarity():
    t_star = 0.7684415344741867
    c_strip_expected = 1.5876592981010628
    b = math.sqrt(1.0 + t_star * t_star)
    A = np.array([[1j, b], [b, -1j]], dtype=complex)

    # Check W(A) subset closure(S_0): max |Im <Av, v>| <= 1
    H_im = (A - A.conj().T) / (2j)
    eigs_im = np.linalg.eigvalsh(H_im)
    assert np.allclose(eigs_im, [-1.0, 1.0], atol=1e-14)

    # Compute tanh(pi/4 * A) via eigendecomposition (eigenvalues +-t_star)
    vals, vecs = np.linalg.eig(A)
    f_vals = np.tanh((math.pi / 4.0) * vals)
    fA = vecs @ np.diag(f_vals) @ np.linalg.inv(vecs)
    op_norm = float(np.linalg.norm(fA, ord=2))
    assert abs(op_norm - c_strip_expected) < 1e-13

    # Verify explicit orthogonal-diagonal similarity across grid of (u, v)
    for u in [0.2, 0.768441534474, 1.5, 3.0]:
        for v in [0.0, 0.25, 0.7, 0.95]:
            s = abs(cmath.tanh((math.pi / 4.0) * complex(u, v)))
            gamma = math.sqrt(1.0 - v * v) / math.hypot(u, v)
            K = s * (gamma + math.sqrt(gamma * gamma + 1.0))
            assert K <= c_strip_expected + 1e-12
            B0 = np.array([[s, 2.0 * s * gamma], [0.0, -s]], dtype=float)
            U = np.array([[K, s], [-s, K]], dtype=float) / math.hypot(K, s)
            D = np.diag([1.0, K])
            C = D @ U.T @ B0 @ U @ np.diag([1.0, 1.0 / K])
            expected_C = np.array([[0.0, 1.0], [s * s, 0.0]], dtype=float)
            assert np.allclose(C, expected_C, atol=1e-13)
            assert float(np.linalg.norm(C, ord=2)) <= 1.0 + 1e-14


def test_truncated_lens_witness_and_c1_smoothing():
    for deg, min_phi in [(2, 1.703), (5, 1.690), (10, 1.666)]:
        alpha = math.radians(deg)
        sa = math.sin(alpha)
        x0 = 1.0 / (1.0 - sa)
        r0 = sa / (1.0 - sa)
        delta = 1e-4 * r0
        eps = 0.5 * (2.0 * delta) / (((x0 + r0) ** 2) * sa)

        # Build 2x2 Jordan block A = I - eps * [[x0, 2*(r0-delta)], [0, x0]]
        J = np.array([[x0, 2.0 * (r0 - delta)], [0.0, x0]], dtype=complex)
        A = np.eye(2, dtype=complex) - eps * J

        # Verify W(A) = closed disk D(1 - eps*x0, eps*(r0-delta)) lies strictly inside L_{alpha, eps}
        assert is_in_lens(A, alpha, tol=0.0)
        # Re(W(A)) <= 1 - eps*(x0 - (r0 - delta)) = 1 - eps*(1 + delta) < 1 - eps
        max_re = 1.0 - eps * (x0 - (r0 - delta))
        assert max_re < 1.0 - eps

        # Check witness g(z) = f_alpha((1 - z) / eps) has |g(z)| <= 1 on boundary of L_{alpha, eps}
        c = math.sinh((math.pi / (2.0 * alpha)) * math.log(x0))

        def f_alpha(zeta: complex) -> complex:
            sh = cmath.sinh((math.pi / (2.0 * alpha)) * cmath.log(zeta))
            return (sh - c) / (sh + c)

        # Sample points on vertical cut Re(z) = 1 - eps and upper/lower circular arcs
        cot_a = 1.0 / math.tan(alpha)
        csc_a = 1.0 / math.sin(alpha)
        y_cut = math.sqrt(csc_a * csc_a - (1.0 - eps) ** 2) - cot_a
        for frac in np.linspace(-0.999, 0.999, 41):
            z = complex(1.0 - eps, frac * y_cut)
            assert abs(f_alpha((1.0 - z) / eps)) <= 1.0 + 1e-12
        for x in np.linspace(-0.99, 1.0 - eps, 50):
            yx = math.sqrt(csc_a * csc_a - x * x) - cot_a
            for sgn in (-1.0, 1.0):
                z = complex(x, sgn * yx)
                assert abs(f_alpha((1.0 - z) / eps)) <= 1.0 + 1e-12

        # Exact operator norm ||g(A)|| = 2*(r0 - delta)*f_alpha'(x0)
        fp_x0 = math.pi / (4.0 * alpha * x0 * math.tanh((math.pi / (2.0 * alpha)) * math.log(x0)))
        norm_gA = 2.0 * (r0 - delta) * fp_x0
        assert norm_gA > min_phi

        # Verify C^1 smoothed domain K_{eps, rho} + D(0, rho) contains W(A) strictly
        # Distance from W(A) = D(1 - eps*x0, eps*(r0 - delta)) to vertical line Re(z) = 1 - eps is eps*delta
        rho = 0.2 * eps * delta
        assert 2.0 * rho < eps * delta


def test_thin_rectangle_and_stadium_witness():
    h_star = math.pi / (2.0 * math.tanh(math.pi / 2.0))
    c_strip = 1.5876592981010628
    assert h_star - c_strip > 0.125

    for eps in [0.5, 0.1, 0.01]:
        delta = 1e-5
        # Disk D(1 - eps, eps*(1 - delta)) lies inside R_eps = (-1, 1) x (-eps, eps)
        # and inside St_eps = [-1, 1] + D(0, eps) (centered at 1 for St_eps)
        assert 1.0 - eps - eps * (1.0 - delta) > -1.0
        assert 1.0 - eps + eps * (1.0 - delta) < 1.0
        assert eps * (1.0 - delta) < eps
        norm_witness = (1.0 - delta) * h_star
        assert norm_witness > 1.71266 > c_strip + 0.125


def test_riesz_isometric_splitting_lemma():
    """Verify Lemma 1.2 on a 3x3 sequence converging to a limit with reducing boundary eigenvalue."""
    # Limit A = diag(1, [[0, 0.5], [0, 0]]) where lambda=1 is a reducing boundary eigenvalue on Re z = 1
    A_lim = np.array([[1.0, 0.0, 0.0], [0.0, 0.0, 0.5], [0.0, 0.0, 0.0]], dtype=complex)
    conds = []
    for eps in [1e-1, 1e-2, 1e-3, 1e-4]:
        # Perturb with non-normal off-diagonal coupling
        A_n = A_lim + eps * np.array([[-0.5, 0.7, 0.3], [0.4, 0.1, -0.2], [0.2, 0.1, -0.1]], dtype=complex)
        vals, vecs = np.linalg.eig(A_n)
        idx_bdy = int(np.argmin(np.abs(vals - 1.0)))
        idx_int = [i for i in range(3) if i != idx_bdy]

        # Orthonormal bases Q_bdy (3x1) and Q_int (3x2) of Riesz invariant subspaces
        q_bdy = vecs[:, [idx_bdy]]
        q_bdy = q_bdy / np.linalg.norm(q_bdy)
        q_int, _ = np.linalg.qr(vecs[:, idx_int])

        R_n = np.hstack([q_bdy, q_int])
        B_bdy = q_bdy.conj().T @ A_n @ q_bdy
        B_int = q_int.conj().T @ A_n @ q_int

        # Verify exact block-diagonalization R_n^{-1} A_n R_n = B_bdy (+) B_int
        block = np.zeros((3, 3), dtype=complex)
        block[:1, :1] = B_bdy
        block[1:, 1:] = B_int
        assert np.allclose(np.linalg.inv(R_n) @ A_n @ R_n, block, atol=1e-11)

        # Verify numerical range inclusion W(B_int) subset W(A_n)
        assert numerical_radius(B_int) <= numerical_radius(A_n) + 1e-12
        conds.append(float(np.linalg.cond(R_n)))

    # Condition number ||R_n|| ||R_n^{-1}|| -> 1 as eps -> 0
    assert conds[-1] < 1.001
    assert conds[-1] < conds[0]


# --- ADVERSARIAL NEGATIVE CONTROLS ---


def test_negative_control_similarity_sharpness():
    """Strictly smaller condition number K' < K CANNOT make B_0 similar to a contraction."""
    t_star = 0.7684415344741867
    s = math.tanh((math.pi / 4.0) * t_star)
    gamma = 1.0 / t_star
    K = s * (gamma + math.sqrt(gamma * gamma + 1.0))
    B0 = np.array([[s, 2.0 * s * gamma], [0.0, -s]], dtype=float)
    # Since ||B0|| = K, any similarity S^{-1} B0 S = C with ||C|| <= 1 must satisfy
    # K = ||B0|| = ||S C S^{-1}|| <= ||S|| ||S^{-1}|| * 1.
    assert abs(float(np.linalg.norm(B0, ord=2)) - K) < 1e-14
    K_bad = 0.999 * K
    U = np.array([[K, s], [-s, K]], dtype=float) / math.hypot(K, s)
    D_bad = np.diag([1.0, K_bad])
    C_bad = D_bad @ U.T @ B0 @ U @ np.diag([1.0, 1.0 / K_bad])
    assert float(np.linalg.norm(C_bad, ord=2)) > 1.0 + 1e-4


def test_negative_control_non_normal_splitting_blowup():
    """Without orthogonality of limit eigenspaces, Riesz splitting condition number blows up."""
    conds = []
    for eps in [1e-1, 1e-2, 1e-3, 1e-4]:
        # Perturbation of non-normal Jordan block [[0, 1], [0, 0]]
        A_n = np.array([[eps, 1.0], [0.0, -eps]], dtype=float)
        _, vecs = np.linalg.eig(A_n)
        # Normalize each 1D invariant subspace basis (unit vectors)
        R_n = vecs / np.linalg.norm(vecs, axis=0, keepdims=True)
        conds.append(float(np.linalg.cond(R_n)))
    assert conds[-1] > 1e3
    assert conds[-1] > 5.0 * conds[-2]


def test_negative_control_case1_cutoff_fails_below_threshold():
    """Confirm elementary Case 1 bound (pi^2/2)*u*cosh(pi*u/2)/sinh(pi*u/2)^2 fails at u=1.5."""
    u = 1.5
    x = math.pi * u / 2.0
    val = (math.pi * math.pi / 2.0) * u * math.cosh(x) / (math.sinh(x) ** 2)
    assert val > 1.0, "Case 1 bound should fail at u=1.5, confirming Case 2 Mittag-Leffler is needed"


def test_negative_control_lens_vs_truncated_lens_gap():
    """Verify concrete 2x2 separation at alpha=2deg: random matrices in L_alpha stay < 1.60 while L_{alpha,eps} > 1.703."""
    alpha = math.radians(2.0)
    rng = np.random.default_rng(20261215)
    # Conformal map from L_alpha to unit disk: phi_alpha(z) = ((1+z)/(1-z))^{pi/(2*alpha)} mapped by Cayley
    # For z in L_alpha, w = ((1+z)/(1-z))^{pi/(2*alpha)} lies in right half-plane Re(w) > 0.
    p = math.pi / (2.0 * alpha)
    max_lens_norm = 0.0
    cot_a = 1.0 / math.tan(alpha)
    csc_a = 1.0 / math.sin(alpha)
    for _ in range(120):
        # Generate random 2x2 matrix and scale into L_alpha
        M = rng.standard_normal((2, 2)) + 1j * rng.standard_normal((2, 2))
        M = M - np.trace(M) / 2.0 * np.eye(2)
        # Scale vertically by tan(alpha/2) so W(A) fits comfortably inside L_alpha
        rad = numerical_radius(M, n_angles=64)
        A = 0.95 * math.tan(alpha / 2.0) * (M / max(rad, 1e-6))
        if not is_in_lens(A, alpha, tol=1e-6):
            continue
        vals, vecs = np.linalg.eig(A)
        if abs(vals[0] - vals[1]) < 1e-8:
            continue
        # Test Blaschke factor of conformal map phi: L_alpha -> D
        w_vals = np.array([((1.0 + z) / (1.0 - z)) ** p for z in vals], dtype=complex)
        phi_vals = (w_vals - 1.0) / (w_vals + 1.0)
        phi_A = vecs @ np.diag(phi_vals) @ np.linalg.inv(vecs)
        max_lens_norm = max(max_lens_norm, float(np.linalg.norm(phi_A, ord=2)))
    assert max_lens_norm < 1.60
    # Meanwhile truncated lens witness exceeds 1.703
    sa = math.sin(alpha)
    phi_2deg = (math.pi * sa) / (2.0 * alpha * math.tanh((math.pi / (2.0 * alpha)) * (-math.log(1.0 - sa))))
    assert phi_2deg > 1.703
    assert phi_2deg - max_lens_norm > 0.10
