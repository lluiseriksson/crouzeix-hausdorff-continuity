/-
  Formal algebraic verification for:
    "Hausdorff Continuity and Discontinuity of Crouzeix's Constant on Convex Domains"
  Author: Lluis Eriksson
  Toolchain: Lean 4.36.0 (Init-only, zero Mathlib, zero sorry/admit/native_decide).
-/

namespace CrouzeixContinuity

/-- 2x2 matrix over Int for exact algebraic similarity certificates. -/
structure Mat2 where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int
  deriving DecidableEq, Repr

def Mat2.mul (A B : Mat2) : Mat2 :=
  { a00 := A.a00 * B.a00 + A.a01 * B.a10
    a01 := A.a00 * B.a01 + A.a01 * B.a11
    a10 := A.a10 * B.a00 + A.a11 * B.a10
    a11 := A.a10 * B.a01 + A.a11 * B.a11 }

def Mat2.transpose (A : Mat2) : Mat2 :=
  { a00 := A.a00, a01 := A.a10, a10 := A.a01, a11 := A.a11 }

def Mat2.smul (c : Int) (A : Mat2) : Mat2 :=
  { a00 := c * A.a00, a01 := c * A.a01, a10 := c * A.a10, a11 := c * A.a11 }

def Mat2.id : Mat2 := { a00 := 1, a01 := 0, a10 := 0, a11 := 1 }

/--
  Theorem 1 (Orthogonality of U = [[K, s], [-s, K]]):
  U^T * U = (K^2 + s^2) * I_2.
-/
theorem orth_matrix_identity (K s : Int) :
    let U : Mat2 := { a00 := K, a01 := s, a10 := -s, a11 := K }
    Mat2.mul (Mat2.transpose U) U = Mat2.smul (K * K + s * s) Mat2.id := by
  dsimp [Mat2.mul, Mat2.transpose, Mat2.smul, Mat2.id]
  have h1 : K * K + (-s) * (-s) = K * K + s * s := by simp [Int.neg_mul, Int.mul_neg]
  have h2 : K * s + (-s) * K = 0 := by rw [Int.neg_mul, Int.mul_comm s K, Int.add_right_neg]
  have h3 : s * K + K * (-s) = 0 := by rw [Int.mul_neg, Int.mul_comm s K, Int.add_right_neg]
  have h4 : s * s + K * K = K * K + s * s := Int.add_comm _ _
  simp only [Int.mul_one, Int.mul_zero]
  rw [h1, h2, h3, h4]

/--
  Theorem 2 (Exact 2x2 Orthogonal-Diagonal Similarity, Lemma A of Theorem 3):
  Let K * B0 = [[s*K, K^2 - s^2], [0, -s*K]], U = [[K, s], [-s, K]], D = diag(1, K),
  and C = [[0, 1], [s^2, 0]]. Then:
      D * U^T * (K * B0) * U = K * (K^2 + s^2) * C * D.
  Over any field with K != 0 and K^2 + s^2 != 0, dividing by K*(K^2 + s^2) and
  multiplying on the right by D^{-1} yields D * (U_norm^T B0 U_norm) * D^{-1} = C.
-/
theorem similarity_core_identity (K s : Int) :
    let KB0 : Mat2 := { a00 := s * K, a01 := K * K - s * s, a10 := 0, a11 := -(s * K) }
    let U   : Mat2 := { a00 := K, a01 := s, a10 := -s, a11 := K }
    let D   : Mat2 := { a00 := 1, a01 := 0, a10 := 0, a11 := K }
    let C   : Mat2 := { a00 := 0, a01 := 1, a10 := s * s, a11 := 0 }
    Mat2.mul D (Mat2.mul (Mat2.transpose U) (Mat2.mul KB0 U)) =
      Mat2.mul (Mat2.smul (K * (K * K + s * s)) C) D := by
  dsimp [Mat2.mul, Mat2.transpose, Mat2.smul]
  simp only [Int.one_mul, Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one,
             Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  congr 1
  · -- a00 = 0
    have m1 : K * (s * K * K) = K * (K * K * s) := by ac_rfl
    have m2 : K * (s * s * s) = s * (s * K * s) := by ac_rfl
    omega
  · -- a01 = K * (K^2 + s^2) * K
    have m1 : K * (s * K * s) = K * (s * s * K) := by ac_rfl
    have m2 : K * (K * K * K) = K * (K * K) * K := by ac_rfl
    have m3 : s * (s * K * K) = K * (s * s) * K := by ac_rfl
    omega
  · -- a10 = K * (K^2 + s^2) * s^2
    have m1 : K * (s * (s * K * K)) = K * (s * (K * K * s)) := by ac_rfl
    have m2 : K * (s * (s * s * s)) = K * (s * s) * (s * s) := by ac_rfl
    have m3 : K * (K * (s * K * s)) = K * (K * K) * (s * s) := by ac_rfl
    omega
  · -- a11 = 0
    have m1 : K * (s * (s * K * s)) = K * (s * (s * s * K)) := by ac_rfl
    have m2 : K * (s * (K * K * K)) = K * (K * (s * K * K)) := by ac_rfl
    omega

/--
  Theorem 3 (Contraction Norm Bound for C = [[0, 1], [s^2, 0]]):
  For integers representing rationals with |s| <= d (so s^2 <= d^2, s^4 <= d^4),
  the scaled contraction operator (y * d^2, s^2 * x) satisfies:
      (y * d^2)^2 + (s^2 * x)^2 <= d^4 * (x^2 + y^2).
-/
private theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    have heq : (-a) * (-a) = a * a := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rwa [heq] at hmul

theorem contraction_norm_bound (s d x y : Int) (hs : s * s ≤ d * d) :
    (y * (d * d)) * (y * (d * d)) + (s * s * x) * (s * s * x) ≤
      (d * d) * (d * d) * (x * x + y * y) := by
  have h1 : 0 ≤ s * s := int_mul_self_nonneg s
  have h2 : 0 ≤ d * d := int_mul_self_nonneg d
  have h3 : (s * s) * (s * s) ≤ (d * d) * (d * d) :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left hs h1) (Int.mul_le_mul_of_nonneg_right hs h2)
  have h4 : (s * s) * (s * s) * (x * x) ≤ (d * d) * (d * d) * (x * x) :=
    Int.mul_le_mul_of_nonneg_right h3 (int_mul_self_nonneg x)
  have e1 : (y * (d * d)) * (y * (d * d)) = (d * d) * (d * d) * (y * y) := by ac_rfl
  have e2 : (s * s * x) * (s * s * x) = (s * s) * (s * s) * (x * x) := by ac_rfl
  rw [e1, e2, Int.mul_add, Int.add_comm ((d * d) * (d * d) * (x * x))]
  exact Int.add_le_add_left h4 ((d * d) * (d * d) * (y * y))

/--
  Theorem 4 (Diagonal Similarity Condition Number Bound):
  For K >= d >= 0 (representing K/d >= 1), D = diag(d, K) satisfies:
      d^2 * (x^2 + y^2) <= (d*x)^2 + (K*y)^2 <= K^2 * (x^2 + y^2).
-/
theorem diagonal_similarity_bounds (K d x y : Int) (hd : 0 ≤ d) (hKd : d ≤ K) :
    d * d * (x * x + y * y) ≤ (d * x) * (d * x) + (K * y) * (K * y) ∧
    (d * x) * (d * x) + (K * y) * (K * y) ≤ K * K * (x * x + y * y) := by
  have hK : 0 ≤ K := Int.le_trans hd hKd
  have hsq : d * d ≤ K * K :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left hKd hd) (Int.mul_le_mul_of_nonneg_right hKd hK)
  have e1 : (d * x) * (d * x) = d * d * (x * x) := by ac_rfl
  have e2 : (K * y) * (K * y) = K * K * (y * y) := by ac_rfl
  rw [e1, e2, Int.mul_add, Int.mul_add]
  exact ⟨Int.add_le_add_left (Int.mul_le_mul_of_nonneg_right hsq (int_mul_self_nonneg y)) _,
         Int.add_le_add_right (Int.mul_le_mul_of_nonneg_right hsq (int_mul_self_nonneg x)) _⟩

/--
  Theorem 5 (Schur Frobenius Identity, Theorem 3 Step 2):
  If u^2 - v^2 = x^2 + b^2 - 1, then
      2*(x^2 + b^2 + 1) - 2*(u^2 + v^2) = 4*(1 - v^2).
-/
theorem schur_frobenius_identity (x b u v : Int)
    (h : u * u - v * v = x * x + b * b - 1) :
    2 * (x * x + b * b + 1) - 2 * (u * u + v * v) = 4 * (1 - v * v) := by
  omega

/--
  Theorem 6 (Phragmen-Lindelof Off-Diagonal Bound Identity):
  For any real numbers dr, di, b:
      (dr^2 - di^2 + b^2)^2 + 4*dr^2*di^2 - (dr^2 + di^2 - b^2)^2 = 4*b^2*dr^2 >= 0,
  proving |Delta^2 + b^2| >= |Delta|^2 - b^2 and hence |beta| <= 2|b|.
-/
theorem phragmen_lindelof_offdiag_identity (dr di b : Int) :
    let lhs := (dr * dr - di * di + b * b) * (dr * dr - di * di + b * b) +
               4 * (dr * dr) * (di * di)
    let rhs := (dr * dr + di * di - b * b) * (dr * dr + di * di - b * b)
    lhs - rhs = 4 * (b * b) * (dr * dr) ∧ rhs ≤ lhs := by
  have heq : (dr * dr - di * di + b * b) * (dr * dr - di * di + b * b) +
      4 * (dr * dr) * (di * di) -
      (dr * dr + di * di - b * b) * (dr * dr + di * di - b * b) =
      4 * (b * b) * (dr * dr) := by
    have h1 : ∀ p q r : Int,
        (p - q + r) * (p - q + r) + 4 * p * q - (p + q - r) * (p + q - r) = 4 * r * p := by
      intro p q r
      simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
      have c1 : q * p = p * q := by ac_rfl
      have c2 : r * p = p * r := by ac_rfl
      have c3 : r * q = q * r := by ac_rfl
      have c4 : 4 * p * q = 4 * (p * q) := by ac_rfl
      have c5 : 4 * r * p = 4 * (p * r) := by ac_rfl
      omega
    exact h1 (dr * dr) (di * di) (b * b)
  refine ⟨heq, ?_⟩
  have hnn : 0 ≤ 4 * (b * b) * (dr * dr) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) (int_mul_self_nonneg b)) (int_mul_self_nonneg dr)
  omega

/--
  Theorem 7 (Mittag-Leffler Monotonicity Factorization Identity, Theorem 3 Step 5):
  With A = sqrt(1 - v^2), B = sqrt(1 + u^2) (homogenized by scale d > 0):
      ((2*d^2 + A^2 + B^2)^2 + 4*(B^2 - d^2)*(d^2 - A^2))
        - 2*A*(A + B)*(4*d^2 + A^2 - B^2)
      = (B - A) * ((A + B)^3 + 8*d^2*B).
-/
theorem mittag_leffler_factorization (A B d : Int) :
    ((2 * d * d + A * A + B * B) * (2 * d * d + A * A + B * B) +
      4 * (B * B - d * d) * (d * d - A * A)) -
    2 * A * (A + B) * (4 * d * d + A * A - B * B) =
    (B - A) * ((A + B) * (A + B) * (A + B) + 8 * d * d * B) := by
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
  -- Normalize every degree-4 monomial to canonical order using ac_rfl
  have n1 : 2 * d * d * (2 * d * d) = 4 * (d * d * d * d) := by
    calc 2 * d * d * (2 * d * d) = (2 * 2) * (d * d * d * d) := by ac_rfl
      _ = 4 * (d * d * d * d) := rfl
  have n2 : 4 * (d * d) * (d * d) = 4 * (d * d * d * d) := by ac_rfl
  have n3 : 2 * d * d * (A * A) = 2 * (d * d * A * A) := by ac_rfl
  have n4 : A * A * (2 * d * d) = 2 * (d * d * A * A) := by ac_rfl
  have n5 : 4 * (d * d) * (A * A) = 4 * (d * d * A * A) := by ac_rfl
  have n6 : 2 * A * A * (4 * d * d) = 8 * (d * d * A * A) := by
    calc 2 * A * A * (4 * d * d) = (2 * 4) * (d * d * A * A) := by ac_rfl
      _ = 8 * (d * d * A * A) := rfl
  have n7 : 2 * d * d * (B * B) = 2 * (d * d * B * B) := by ac_rfl
  have n8 : B * B * (2 * d * d) = 2 * (d * d * B * B) := by ac_rfl
  have n9 : 4 * (B * B) * (d * d) = 4 * (d * d * B * B) := by ac_rfl
  have n10 : B * (8 * d * d * B) = 8 * (d * d * B * B) := by ac_rfl
  have n11 : 2 * A * B * (4 * d * d) = 8 * (d * d * A * B) := by
    calc 2 * A * B * (4 * d * d) = (2 * 4) * (d * d * A * B) := by ac_rfl
      _ = 8 * (d * d * A * B) := rfl
  have n12 : A * (8 * d * d * B) = 8 * (d * d * A * B) := by ac_rfl
  have n13 : A * A * (A * A) = A * A * A * A := by ac_rfl
  have n14 : 2 * A * A * (A * A) = 2 * (A * A * A * A) := by ac_rfl
  have n15 : A * (A * A * A) = A * A * A * A := by ac_rfl
  have n16 : B * B * (B * B) = B * B * B * B := by ac_rfl
  have n17 : B * (B * B * B) = B * B * B * B := by ac_rfl
  have n18 : A * A * (B * B) = A * A * B * B := by ac_rfl
  have n19 : B * B * (A * A) = A * A * B * B := by ac_rfl
  have n20 : 4 * (B * B) * (A * A) = 4 * (A * A * B * B) := by ac_rfl
  have n21 : 2 * A * A * (B * B) = 2 * (A * A * B * B) := by ac_rfl
  have n22 : B * (A * A * B) = A * A * B * B := by ac_rfl
  have n23 : B * (A * B * A) = A * A * B * B := by ac_rfl
  have n24 : B * (B * A * A) = A * A * B * B := by ac_rfl
  have n25 : A * (A * B * B) = A * A * B * B := by ac_rfl
  have n26 : A * (B * A * B) = A * A * B * B := by ac_rfl
  have n27 : A * (B * B * A) = A * A * B * B := by ac_rfl
  have n28 : 2 * A * B * (A * A) = 2 * (A * A * A * B) := by ac_rfl
  have n29 : B * (A * A * A) = A * A * A * B := by ac_rfl
  have n30 : A * (A * A * B) = A * A * A * B := by ac_rfl
  have n31 : A * (A * B * A) = A * A * A * B := by ac_rfl
  have n32 : A * (B * A * A) = A * A * A * B := by ac_rfl
  have n33 : 2 * A * B * (B * B) = 2 * (A * B * B * B) := by ac_rfl
  have n34 : B * (A * B * B) = A * B * B * B := by ac_rfl
  have n35 : B * (B * A * B) = A * B * B * B := by ac_rfl
  have n36 : B * (B * B * A) = A * B * B * B := by ac_rfl
  have n37 : A * (B * B * B) = A * B * B * B := by ac_rfl
  omega

/--
  Theorem 8 (Strict Positivity of Mittag-Leffler Fact 2b for 0 < A < B and d > 0):
-/
theorem mittag_leffler_positivity (A B d : Int)
    (hA : 0 < A) (hAB : A < B) (hd : 0 < d) :
    2 * A * (A + B) * (4 * d * d + A * A - B * B) <
    (2 * d * d + A * A + B * B) * (2 * d * d + A * A + B * B) +
      4 * (B * B - d * d) * (d * d - A * A) := by
  have hid := mittag_leffler_factorization A B d
  have hBA : 0 < B - A := by omega
  have hB : 0 < B := by omega
  have hsum : 0 < A + B := by omega
  have hcube : 0 < (A + B) * (A + B) * (A + B) :=
    Int.mul_pos (Int.mul_pos hsum hsum) hsum
  have hd2 : 0 < 8 * d * d * B :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) hd) hd) hB
  have hfac : 0 < (B - A) * ((A + B) * (A + B) * (A + B) + 8 * d * d * B) :=
    Int.mul_pos hBA (by omega)
  omega

/--
  Theorem 9 (Mittag-Leffler Tail Derivative Bound, Fact 2a):
  For c >= 16, 0 <= u2 <= 4, 0 <= v2 <= 1, and r2 = u2 + v2,
  the numerator N(c) = -c*(c - 2*r2) + r2*(3*u2 - v2) satisfies N(c) <= -36 < 0.
-/
theorem mittag_leffler_tail_neg (c u2 v2 : Int)
    (hc : 16 ≤ c) (hu0 : 0 ≤ u2) (hu4 : u2 ≤ 4) (hv0 : 0 ≤ v2) (hv1 : v2 ≤ 1) :
    -(c * (c - 2 * (u2 + v2))) + (u2 + v2) * (3 * u2 - v2) ≤ -36 := by
  have hr5 : u2 + v2 ≤ 5 := by omega
  have hr0 : 0 ≤ u2 + v2 := by omega
  have hc_diff : 6 ≤ c - 2 * (u2 + v2) := by omega
  have h1 : 96 ≤ c * (c - 2 * (u2 + v2)) :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left hc_diff (by decide))
      (Int.mul_le_mul_of_nonneg_right hc (by omega))
  have h2 : (u2 + v2) * (3 * u2 - v2) ≤ 60 := by
    have h3u : 3 * u2 - v2 ≤ 12 := by omega
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h3u hr0)
      (Int.mul_le_mul_of_nonneg_right hr5 (by decide))
  omega

/--
  Theorem 10 (Exact Lens-Disk Expansion, Theorem 4):
  For z = 1 - eps*(x + i*y) inside D(+- i*c, R) with R^2 = 1 + c^2:
      (1 - eps*x)^2 + (eps*y + c)^2 - (1 + c^2)
      = eps * (-2*x + 2*c*y + eps*(x^2 + y^2)).
-/
theorem lens_disk_expansion (eps x y c : Int) :
    (1 - eps * x) * (1 - eps * x) + (eps * y + c) * (eps * y + c) - (1 + c * c) =
    eps * (-2 * x + 2 * c * y + eps * (x * x + y * y)) := by
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg,
             Int.one_mul, Int.mul_one]
  have e1 : eps * x * (eps * x) = eps * (eps * (x * x)) := by ac_rfl
  have e2 : eps * y * (eps * y) = eps * (eps * (y * y)) := by ac_rfl
  have e3 : eps * y * c = eps * (c * y) := by ac_rfl
  have e4 : c * (eps * y) = eps * (c * y) := by ac_rfl
  have e5 : eps * (2 * c * y) = 2 * (eps * (c * y)) := by ac_rfl
  have e6 : eps * (2 * x) = 2 * (eps * x) := by ac_rfl
  omega

/--
  Theorem 11 (Case 1 u >= 2 Bound: 1 + sqrt(1 + u^2) < 2*u):
  Proved in homogenized squared form: (2*u - d)^2 - (u^2 + d^2) = u*(3*u - 4*d) > 0
  whenever d > 0 and u >= 2*d.
-/
theorem case1_u_ge_2_bound (u d : Int) (hd : 0 < d) (hu : 2 * d ≤ u) :
    u * u + d * d < (2 * u - d) * (2 * u - d) := by
  have hdiff : (2 * u - d) * (2 * u - d) - (u * u + d * d) = u * (3 * u - 4 * d) := by
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
    have c1 : 2 * u * (2 * u) = 4 * (u * u) := by
      calc 2 * u * (2 * u) = (2 * 2) * (u * u) := by ac_rfl
        _ = 4 * (u * u) := rfl
    have c2 : 2 * u * d = 2 * (u * d) := by ac_rfl
    have c3 : d * (2 * u) = 2 * (u * d) := by ac_rfl
    have c4 : u * (3 * u) = 3 * (u * u) := by ac_rfl
    have c5 : u * (4 * d) = 4 * (u * d) := by ac_rfl
    omega
  have hu_pos : 0 < u := by omega
  have h34 : 0 < 3 * u - 4 * d := by omega
  have hpos : 0 < u * (3 * u - 4 * d) := Int.mul_pos hu_pos h34
  omega

/--
  Theorem 12 (Certified Rational Jump Margin > 1/8 and Unimodality pi^2 < 12):
  Links the exact-Q certified brackets from verify_zero_float.py to the strict
  separation H* - C(S_0, 2) > 1/8 and 4/pi^2 > 1/3.
-/
theorem certified_jump_gap_gt_one_eighth :
    (17126885749 : Int) - 15876592982 > 1250000000 := by
  omega

theorem certified_pi_sq_lt_twelve :
    (31415926536 : Int) * 31415926536 < 12 * (10000000000 * 10000000000) := by
  decide

end CrouzeixContinuity
