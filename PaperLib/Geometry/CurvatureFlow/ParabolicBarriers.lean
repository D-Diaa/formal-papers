module

public import PaperLib.Geometry.GeometricFlow.HypersurfacePinching
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Symmetric-Matrix Principal-Curvature Pinching, Ecker–Huisken Weights, and Parabolic Barriers

This module develops (under standard Lean axioms) algebraic and analytic infrastructure for
curvature-flow maximum
principles and pinching estimates:

1. **Symmetric-matrix principal-curvature pinching identities** for real symmetric matrices
   `A : Matrix (Fin n) (Fin n) ℝ` via `Mathlib.Analysis.Matrix.Spectrum` and
   `tracelessMatrix` (`PaperLib.Geometry.GeometricFlow.HypersurfacePinching`),
   expressing $\mathrm{tr}(A)$, $\|A\|^2$, $\mathrm{tr}(A^3)$, $\|\mathring{A}\|^2$, and the
   Huisken–Simons quartic invariant $H\,\mathrm{tr}(A^3) - \|A\|^4$ in terms of principal
   curvatures (eigenvalues), together with pinching-ratio identities.
2. **Ecker–Huisken weight function** $\varphi_k(s) = s / (1 - k s)$: positivity, monotonicity,
   first and second derivatives, derivative ratios, gradient combination identity, and the
   dimension-dependent threshold $k > \sqrt{n} / (1 + \sqrt{n})$.
3. **Compact-space parabolic maximum-principle barriers** on an arbitrary compact topological
   space `M`: strict upper barriers, coupled two-sided box barriers, Riccati smoothing barriers,
   and exponential-decay (Grönwall) upper barriers proved directly from compactness and
   left-hand difference-quotient signs with zero regularity gaps.
4. **Concrete non-vacuity and hypothesis-sharpness witnesses** on `Fin 2` and `Bool`.

## Main declarations

- **Symmetric-matrix principal-curvature pinching**:
  - `TauCeti.sum_eigenvalues_eq_trace`, `TauCeti.sum_eigenvalues_sq_eq_frobenius_norm_sq`,
    `TauCeti.sum_eigenvalues_cube_eq_trace_cube`.
  - `TauCeti.sum_sq_sub_eigenvalues_eq`,
    `TauCeti.trace_mul_trace_cube_sub_frobenius_pow_four`,
    `TauCeti.mul_min_sq_mul_traceless_le_trace_mul_trace_cube_sub`.
  - `TauCeti.one_sub_mul_pinchingRatio_eq`, `TauCeti.pinchingRatio_sub_inv_eq`,
    `TauCeti.inv_le_pinchingRatio`, `TauCeti.pinchingRatio_eq_inv_iff`.
- **Ecker–Huisken weight function and threshold**:
  - `TauCeti.eckerHuiskenWeight`, `TauCeti.eckerHuiskenWeight_def`,
    `TauCeti.eckerHuiskenWeight_zero_right`, `TauCeti.eckerHuiskenWeight_zero_left`,
    `TauCeti.eckerHuiskenWeight_pos`, `TauCeti.eckerHuiskenWeight_nonneg`,
    `TauCeti.eckerHuiskenWeight_mono`.
  - `TauCeti.hasDerivAt_eckerHuiskenWeight`,
    `TauCeti.hasDerivAt_eckerHuiskenWeight_deriv`,
    `TauCeti.eckerHuiskenWeight_deriv_ratio`,
    `TauCeti.eckerHuiskenWeight_second_deriv_ratio`,
    `TauCeti.eckerHuiskenWeight_mul_deriv_div`,
    `TauCeti.eckerHuiskenWeight_gradient_combination`.
  - `TauCeti.two_mul_k_sub_sqrt_pos_iff`,
    `TauCeti.sqrt_div_one_add_sqrt_pos`,
    `TauCeti.sqrt_div_one_add_sqrt_lt_one`.
- **Compact-space parabolic maximum-principle barriers**:
  - `TauCeti.strict_upper_barrier_Icc_of_compact`,
    `TauCeti.strict_upper_barrier_of_compact`,
    `TauCeti.coupled_strict_box_barrier_of_compact`,
    `TauCeti.riccati_smoothing_barrier_of_compact`,
    `TauCeti.exp_decay_upper_barrier_of_compact`.
- **Non-vacuity and sharpness witnesses**:
  - `TauCeti.exists_isSymm_pinching_fin_two`,
    `TauCeti.exists_isSymm_neg_trace_mul_trace_cube_sub_fin_two`,
    `TauCeti.eckerHuiskenWeight_witness_four`,
    `TauCeti.coupled_strict_box_barrier_witness_bool`,
    `TauCeti.coupled_strict_box_barrier_sharp_no_lower_bool`,
    `TauCeti.riccati_smoothing_barrier_witness_bool`,
    `TauCeti.riccati_smoothing_barrier_sharp_large_linear_bool`,
    `TauCeti.exp_decay_upper_barrier_witness_bool`,
    `TauCeti.exp_decay_upper_barrier_sharp_neg_init_bool`.
-/

public section
open PaperLib.Geometry.GeometricFlow

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

namespace TauCeti

/-! ### Symmetric-Matrix Principal-Curvature Pinching Identities -/

section SymmetricPinching

variable {n : ℕ}

private theorem trace_conj_eigenvectorUnitary {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (D : Matrix (Fin n) (Fin n) ℝ) :
    (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)
      (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorUnitary D).trace = D.trace := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul]

private theorem trace_pow_eq_sum_eigenvalues_pow {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (k : ℕ) :
    (A ^ k).trace = ∑ i : Fin n, ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i) ^ k := by
  have hspec := (Matrix.isHermitian_iff_isSymm.mpr hA).spectral_theorem
  have hpow : A ^ k = Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)
      (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorUnitary
      (Matrix.diagonal (RCLike.ofReal ∘ (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues) ^
        k) := by
    conv_lhs => rw [hspec]
    rw [map_pow]
  rw [hpow, trace_conj_eigenvectorUnitary hA, Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp only [Pi.pow_apply, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]

private theorem frobenius_norm_sq_eq_trace_mul_self {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) : ‖A‖ ^ 2 = (A * A).trace := by
  have h := Matrix.frobenius_inner_eq_trace_conjTranspose_mul A A
  rw [real_inner_self_eq_norm_sq, Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq] at h
  exact h

/-- The sum of the eigenvalues (principal curvatures) of a real symmetric matrix $A$ equals its
trace $\mathrm{tr}(A)$. -/
theorem sum_eigenvalues_eq_trace {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    ∑ i : Fin n, (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i = A.trace :=
  ((Matrix.isHermitian_iff_isSymm.mpr hA).trace_eq_sum_eigenvalues).symm

/-- The sum of the squares of the eigenvalues of a real symmetric matrix $A$ equals its squared
Frobenius norm $\|A\|^2$. -/
theorem sum_eigenvalues_sq_eq_frobenius_norm_sq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    ∑ i : Fin n, ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i) ^ 2 = ‖A‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_mul_self hA, ← pow_two, trace_pow_eq_sum_eigenvalues_pow hA 2]

/-- The sum of the cubes of the eigenvalues of a real symmetric matrix $A$ equals
$\mathrm{tr}(A^3)$. -/
theorem sum_eigenvalues_cube_eq_trace_cube {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    ∑ i : Fin n, ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i) ^ 3 =
      (A * A * A).trace := by
  have h3 : A ^ 3 = A * A * A := by rw [pow_succ, pow_two]
  rw [← h3, trace_pow_eq_sum_eigenvalues_pow hA 3]

/-- Pairwise eigenvalue-difference identity for a real symmetric matrix $A$ in dimension
$n \neq 0$:
$\sum_{i, j} (\kappa_i - \kappa_j)^2 = 2 n \|\mathring{A}\|^2$. -/
theorem sum_sq_sub_eigenvalues_eq (hn : n ≠ 0) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    ∑ i : Fin n, ∑ j : Fin n,
        ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i -
          (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues j) ^ 2 =
      2 * (n : ℝ) * ‖tracelessMatrix A‖ ^ 2 := by
  set κ := (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : ∑ i : Fin n, κ i = A.trace := sum_eigenvalues_eq_trace hA
  have h2 : ∑ i : Fin n, κ i ^ 2 = ‖A‖ ^ 2 := sum_eigenvalues_sq_eq_frobenius_norm_sq hA
  have hexp : ∑ i : Fin n, ∑ j : Fin n, (κ i - κ j) ^ 2 =
      2 * (n : ℝ) * (∑ i : Fin n, κ i ^ 2) - 2 * (∑ i : Fin n, κ i) ^ 2 := by
    have hpt : ∀ i j : Fin n, (κ i - κ j) ^ 2 = κ i ^ 2 - 2 * (κ i * κ j) + κ j ^ 2 :=
      fun i j ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hleft : ∑ i : Fin n, (n : ℝ) * κ i ^ 2 = (n : ℝ) * ∑ i : Fin n, κ i ^ 2 := by
      rw [← Finset.mul_sum]
    rw [hleft]
    ring
  rw [hexp, h1, h2, frobenius_norm_sq_eq_tracelessMatrix_add hn A]
  field_simp [hn']
  ring

/-- Huisken–Simons quartic principal-curvature identity for any real symmetric matrix $A$:
$\mathrm{tr}(A)\,\mathrm{tr}(A^3) - \|A\|^4 = \frac{1}{2} \sum_{i, j} \kappa_i \kappa_j
(\kappa_i - \kappa_j)^2$. -/
theorem trace_mul_trace_cube_sub_frobenius_pow_four {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) :
    A.trace * (A * A * A).trace - (‖A‖ ^ 2) ^ 2 =
      (1 / 2) * ∑ i : Fin n, ∑ j : Fin n,
        (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i *
          (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues j *
          ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i -
            (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues j) ^ 2 := by
  set κ := (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues
  have h1 : ∑ i : Fin n, κ i = A.trace := sum_eigenvalues_eq_trace hA
  have h2 : ∑ i : Fin n, κ i ^ 2 = ‖A‖ ^ 2 := sum_eigenvalues_sq_eq_frobenius_norm_sq hA
  have h3 : ∑ i : Fin n, κ i ^ 3 = (A * A * A).trace := sum_eigenvalues_cube_eq_trace_cube hA
  have hpt : ∀ i j : Fin n,
      κ i * κ j * (κ i - κ j) ^ 2 =
        κ i ^ 3 * κ j - 2 * (κ i ^ 2 * κ j ^ 2) + κ i * κ j ^ 3 :=
    fun i j ↦ by ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have ha : ∑ i : Fin n, ∑ j : Fin n, κ i ^ 3 * κ j =
      (∑ i : Fin n, κ i ^ 3) * (∑ j : Fin n, κ j) := by
    rw [Finset.sum_mul_sum]
  have hb : ∑ i : Fin n, ∑ j : Fin n, κ i * κ j ^ 3 =
      (∑ i : Fin n, κ i) * (∑ j : Fin n, κ j ^ 3) := by
    rw [Finset.sum_mul_sum]
  have hc : ∑ i : Fin n, ∑ j : Fin n, 2 * (κ i ^ 2 * κ j ^ 2) =
      2 * (∑ i : Fin n, κ i ^ 2) ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [ha, hb, hc, h1, h2, h3]
  ring

/-- Lower bound on the Huisken–Simons quartic invariant under a uniform non-negative lower bound
$0 \le m \le \kappa_i$ on the principal curvatures of a real symmetric matrix $A$ ($n \neq 0$):
$n m^2 \|\mathring{A}\|^2 \le \mathrm{tr}(A)\,\mathrm{tr}(A^3) - \|A\|^4$. -/
theorem mul_min_sq_mul_traceless_le_trace_mul_trace_cube_sub (hn : n ≠ 0)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {m : ℝ} (hm : 0 ≤ m)
    (hle : ∀ i : Fin n, m ≤ (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i) :
    (n : ℝ) * m ^ 2 * ‖tracelessMatrix A‖ ^ 2 ≤
      A.trace * (A * A * A).trace - (‖A‖ ^ 2) ^ 2 := by
  set κ := (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues
  rw [trace_mul_trace_cube_sub_frobenius_pow_four hA]
  have hsum_le :
      ∑ i : Fin n, ∑ j : Fin n, m ^ 2 * (κ i - κ j) ^ 2 ≤
        ∑ i : Fin n, ∑ j : Fin n, κ i * κ j * (κ i - κ j) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hprod : m ^ 2 ≤ κ i * κ j := by
      rw [sq]
      exact mul_le_mul (hle i) (hle j) hm (hm.trans (hle i))
    exact mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
  have hfactor :
      ∑ i : Fin n, ∑ j : Fin n, m ^ 2 * (κ i - κ j) ^ 2 =
        m ^ 2 * (2 * (n : ℝ) * ‖tracelessMatrix A‖ ^ 2) := by
    simp_rw [← Finset.mul_sum]
    rw [sum_sq_sub_eigenvalues_eq hn hA]
  have hhalf := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [hfactor] at hhalf
  linarith

/-- Pinching-ratio defect identity for $n \neq 0$ and $\mathrm{tr}(A) \neq 0$:
$1 - n \frac{\|A\|^2}{(\mathrm{tr}\,A)^2} = - \frac{n \|\mathring{A}\|^2}{(\mathrm{tr}\,A)^2}$. -/
theorem one_sub_mul_pinchingRatio_eq (hn : n ≠ 0) {A : Matrix (Fin n) (Fin n) ℝ}
    (hH : A.trace ≠ 0) :
    1 - (n : ℝ) * (‖A‖ ^ 2 / A.trace ^ 2) =
      -((n : ℝ) * ‖tracelessMatrix A‖ ^ 2 / A.trace ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [frobenius_norm_sq_eq_tracelessMatrix_add hn A]
  field_simp [hn', hH]
  ring

/-- Normalized pinching-ratio excess identity for $n \neq 0$ and $\mathrm{tr}(A) \neq 0$:
$\frac{\|A\|^2}{(\mathrm{tr}\,A)^2} - \frac{1}{n} = \frac{\|\mathring{A}\|^2}{(\mathrm{tr}\,A)^2}$.
-/
theorem pinchingRatio_sub_inv_eq (hn : n ≠ 0) {A : Matrix (Fin n) (Fin n) ℝ}
    (hH : A.trace ≠ 0) :
    ‖A‖ ^ 2 / A.trace ^ 2 - 1 / (n : ℝ) = ‖tracelessMatrix A‖ ^ 2 / A.trace ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [frobenius_norm_sq_eq_tracelessMatrix_add hn A]
  field_simp [hn', hH]
  ring

/-- Lower bound $\frac{1}{n} \le \frac{\|A\|^2}{(\mathrm{tr}\,A)^2}$ for every matrix with
$n \neq 0$ and $\mathrm{tr}(A) \neq 0$. -/
theorem inv_le_pinchingRatio (hn : n ≠ 0) {A : Matrix (Fin n) (Fin n) ℝ} (hH : A.trace ≠ 0) :
    1 / (n : ℝ) ≤ ‖A‖ ^ 2 / A.trace ^ 2 := by
  have h := pinchingRatio_sub_inv_eq hn hH
  have hnn : 0 ≤ ‖tracelessMatrix A‖ ^ 2 / A.trace ^ 2 := by positivity
  linarith

/-- Umbilicity characterization via the pinching ratio: for $n \neq 0$ and $\mathrm{tr}(A) \neq 0$,
$\frac{\|A\|^2}{(\mathrm{tr}\,A)^2} = \frac{1}{n}$ if and only if $\mathring{A} = 0$. -/
theorem pinchingRatio_eq_inv_iff (hn : n ≠ 0) {A : Matrix (Fin n) (Fin n) ℝ}
    (hH : A.trace ≠ 0) :
    ‖A‖ ^ 2 / A.trace ^ 2 = 1 / (n : ℝ) ↔ tracelessMatrix A = 0 := by
  have h := pinchingRatio_sub_inv_eq hn hH
  have hH2 : A.trace ^ 2 ≠ 0 := pow_ne_zero 2 hH
  constructor
  · intro heq
    have hdiv : ‖tracelessMatrix A‖ ^ 2 / A.trace ^ 2 = 0 := by linarith
    have hsq : ‖tracelessMatrix A‖ ^ 2 = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hH2
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero, zero_div] at h
    linarith

end SymmetricPinching

/-! ### Ecker–Huisken Weight Function and Dimension Threshold -/

section EckerHuiskenWeight

/-- The Ecker–Huisken weight function $\varphi_k(s) = \frac{s}{1 - k s}$, used to construct
curvature-flow barriers on the domain $k s < 1$. -/
def eckerHuiskenWeight (k s : ℝ) : ℝ :=
  s / (1 - k * s)

/-- Definitional expansion of `eckerHuiskenWeight`. -/
theorem eckerHuiskenWeight_def (k s : ℝ) :
    eckerHuiskenWeight k s = s / (1 - k * s) := by
  rfl

@[simp, grind =]
theorem eckerHuiskenWeight_zero_right (k : ℝ) : eckerHuiskenWeight k 0 = 0 := by
  simp [eckerHuiskenWeight]

@[simp, grind =]
theorem eckerHuiskenWeight_zero_left (s : ℝ) : eckerHuiskenWeight 0 s = s := by
  simp [eckerHuiskenWeight]

/-- Strict positivity of `eckerHuiskenWeight k s` when $s > 0$ and $k s < 1$. -/
theorem eckerHuiskenWeight_pos {k s : ℝ} (hs : 0 < s) (hks : k * s < 1) :
    0 < eckerHuiskenWeight k s := by
  rw [eckerHuiskenWeight_def]
  exact div_pos hs (sub_pos.mpr hks)

/-- Non-negativity of `eckerHuiskenWeight k s` when $s \ge 0$ and $k s < 1$. -/
theorem eckerHuiskenWeight_nonneg {k s : ℝ} (hs : 0 ≤ s) (hks : k * s < 1) :
    0 ≤ eckerHuiskenWeight k s := by
  rw [eckerHuiskenWeight_def]
  exact div_nonneg hs (sub_pos.mpr hks).le

/-- Monotonicity of `eckerHuiskenWeight k` on the domain $\{s \mid k s < 1\}$ for any parameter
$k \in \mathbb{R}$. -/
theorem eckerHuiskenWeight_mono {k s₁ s₂ : ℝ} (h₁ : k * s₁ < 1) (h₂ : k * s₂ < 1)
    (hle : s₁ ≤ s₂) :
    eckerHuiskenWeight k s₁ ≤ eckerHuiskenWeight k s₂ := by
  rw [eckerHuiskenWeight_def, eckerHuiskenWeight_def]
  have hd₁ : 0 < 1 - k * s₁ := sub_pos.mpr h₁
  have hd₂ : 0 < 1 - k * s₂ := sub_pos.mpr h₂
  rw [div_le_div_iff₀ hd₁ hd₂]
  nlinarith

/-- First derivative of `eckerHuiskenWeight k` away from the pole $1 - k s = 0$:
$\varphi_k'(s) = \frac{1}{(1 - k s)^2}$. -/
theorem hasDerivAt_eckerHuiskenWeight {k s : ℝ} (hks : 1 - k * s ≠ 0) :
    HasDerivAt (eckerHuiskenWeight k) (1 / (1 - k * s) ^ 2) s := by
  have hfun : eckerHuiskenWeight k = fun x ↦ x / (1 - k * x) :=
    funext (eckerHuiskenWeight_def k)
  have hden : HasDerivAt (fun x ↦ 1 - k * x) (-k) s := by
    simpa only [mul_one, zero_sub] using ((hasDerivAt_id' s).const_mul k).const_sub (1 : ℝ)
  have hdiv : HasDerivAt (fun x ↦ x / (1 - k * x))
      ((1 * (1 - k * s) - s * (-k)) / (1 - k * s) ^ 2) s :=
    (hasDerivAt_id' s).div hden hks
  have heq : (1 * (1 - k * s) - s * (-k)) / (1 - k * s) ^ 2 = 1 / (1 - k * s) ^ 2 := by ring
  rw [hfun, ← heq]
  exact hdiv

/-- Second derivative of `eckerHuiskenWeight k` away from the pole $1 - k s = 0$:
$\varphi_k''(s) = \frac{2 k}{(1 - k s)^3}$. -/
theorem hasDerivAt_eckerHuiskenWeight_deriv {k s : ℝ} (hks : 1 - k * s ≠ 0) :
    HasDerivAt (fun x ↦ 1 / (1 - k * x) ^ 2) (2 * k / (1 - k * s) ^ 3) s := by
  have hden : HasDerivAt (fun x ↦ 1 - k * x) (-k) s := by
    simpa only [mul_one, zero_sub] using ((hasDerivAt_id' s).const_mul k).const_sub (1 : ℝ)
  have hsq : HasDerivAt (fun x ↦ (1 - k * x) ^ 2) (2 * (1 - k * s) * (-k)) s := by
    simpa only [Pi.pow_def, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using hden.pow 2
  have hinv : HasDerivAt (fun x ↦ 1 / (1 - k * x) ^ 2)
      ((0 * (1 - k * s) ^ 2 - 1 * (2 * (1 - k * s) * (-k))) / ((1 - k * s) ^ 2) ^ 2) s :=
    (hasDerivAt_const s (1 : ℝ)).div hsq (pow_ne_zero 2 hks)
  have heq : (0 * (1 - k * s) ^ 2 - 1 * (2 * (1 - k * s) * (-k))) / ((1 - k * s) ^ 2) ^ 2 =
      2 * k / (1 - k * s) ^ 3 := by
    field_simp [hks]
    ring
  simpa only [heq] using hinv

/-- Logarithmic derivative ratio of `eckerHuiskenWeight k`:
$\varphi_k'(s) / \varphi_k(s) = \frac{1}{s (1 - k s)}$ for $s \neq 0$ and $1 - k s \neq 0$. -/
theorem eckerHuiskenWeight_deriv_ratio {k s : ℝ} (hs : s ≠ 0) (hks : 1 - k * s ≠ 0) :
    (1 / (1 - k * s) ^ 2) / eckerHuiskenWeight k s = 1 / (s * (1 - k * s)) := by
  rw [eckerHuiskenWeight_def]
  field_simp [hs, hks]

/-- Ratio of the second derivative to the first derivative of `eckerHuiskenWeight k`:
$\varphi_k''(s) / \varphi_k'(s) = \frac{2 k}{1 - k s}$ for $1 - k s \neq 0$. -/
theorem eckerHuiskenWeight_second_deriv_ratio {k s : ℝ} (hks : 1 - k * s ≠ 0) :
    (2 * k / (1 - k * s) ^ 3) / (1 / (1 - k * s) ^ 2) = 2 * k / (1 - k * s) := by
  field_simp [hks]

/-- Elasticity ratio $s \varphi_k'(s) / \varphi_k(s) = \frac{1}{1 - k s}$ for $s \neq 0$. -/
theorem eckerHuiskenWeight_mul_deriv_div {k s : ℝ} (hs : s ≠ 0) :
    s * (1 / (1 - k * s) ^ 2) / eckerHuiskenWeight k s = 1 / (1 - k * s) := by
  rw [eckerHuiskenWeight_def]
  field_simp [hs]

/-- Gradient-term cancellation identity for `eckerHuiskenWeight k`:
$2 \frac{\varphi_k'(s)^2}{\varphi_k(s)} - \varphi_k''(s) = \frac{2}{s (1 - k s)^2}$ for $s \neq 0$
and $1 - k s \neq 0$. -/
theorem eckerHuiskenWeight_gradient_combination {k s : ℝ} (hs : s ≠ 0) (hks : 1 - k * s ≠ 0) :
    2 * (1 / (1 - k * s) ^ 2) ^ 2 / eckerHuiskenWeight k s - 2 * k / (1 - k * s) ^ 3 =
      2 / (s * (1 - k * s) ^ 2) := by
  rw [eckerHuiskenWeight_def]
  field_simp [hs, hks]

/-- Characterization of the Ecker–Huisken dimension-dependent pinching threshold:
$2 k - 2 (1 - k) \sqrt{n} > 0 \iff k > \frac{\sqrt{n}}{1 + \sqrt{n}}$. -/
theorem two_mul_k_sub_sqrt_pos_iff (n : ℕ) (k : ℝ) :
    0 < 2 * k - 2 * (1 - k) * Real.sqrt (n : ℝ) ↔
      Real.sqrt (n : ℝ) / (1 + Real.sqrt (n : ℝ)) < k := by
  have hden : 0 < 1 + Real.sqrt (n : ℝ) := by linarith [Real.sqrt_nonneg (n : ℝ)]
  rw [div_lt_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- The Ecker–Huisken threshold $\frac{\sqrt{n}}{1 + \sqrt{n}}$ is strictly positive for
$n > 0$. -/
theorem sqrt_div_one_add_sqrt_pos {n : ℕ} (hn : 0 < n) :
    0 < Real.sqrt (n : ℝ) / (1 + Real.sqrt (n : ℝ)) := by
  have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  exact div_pos hsq (by linarith)

/-- The Ecker–Huisken threshold $\frac{\sqrt{n}}{1 + \sqrt{n}}$ is strictly less than $1$ for
every $n \in \mathbb{N}$. -/
theorem sqrt_div_one_add_sqrt_lt_one (n : ℕ) :
    Real.sqrt (n : ℝ) / (1 + Real.sqrt (n : ℝ)) < 1 := by
  have hden : 0 < 1 + Real.sqrt (n : ℝ) := by linarith [Real.sqrt_nonneg (n : ℝ)]
  rw [div_lt_one hden]
  linarith

end EckerHuiskenWeight

/-! ### Compact-Space Parabolic Maximum-Principle Barriers -/

section CompactParabolicBarriers

variable {M : Type*} [TopologicalSpace M] [CompactSpace M]

private lemma nonneg_of_hasDerivAt_of_le_left {g : ℝ → ℝ} {a t d : ℝ} (hat : a < t)
    (hd : HasDerivAt g d t) (hle : ∀ s ∈ Set.Ico a t, g s ≤ g t) : 0 ≤ d := by
  have htend : Filter.Tendsto (slope g t) (𝓝[<] t) (𝓝 d) :=
    hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)
  refine ge_of_tendsto htend ?_
  filter_upwards [Ico_mem_nhdsLT hat] with s hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hle s hs)) (sub_neg.mpr hs.2).le

private lemma isCompact_sublevel_prod {F : ℝ → M → ℝ} {a b Λ : ℝ}
    (hcont : ContinuousOn (Function.uncurry F) (Set.Icc a b ×ˢ Set.univ)) :
    IsCompact
      {p : ℝ × M | p ∈ Set.Icc a b ×ˢ (Set.univ : Set M) ∧
        Λ ≤ Function.uncurry F p} := by
  let K : Set (ℝ × M) := Set.Icc a b ×ˢ (Set.univ : Set M)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Ssub : Set K := (K.domRestrict (Function.uncurry F)) ⁻¹' Set.Ici Λ
  have hSsub : IsCompact Ssub := (isClosed_Ici.preimage hcont.domRestrict).isCompact
  have himg : Subtype.val '' Ssub =
      {p : ℝ × M | p ∈ K ∧ Λ ≤ Function.uncurry F p} := by
    ext p
    simp only [Set.mem_image, Subtype.exists, Set.mem_preimage, Set.domRestrict_apply,
      Set.mem_Ici, exists_and_right, exists_eq_right, Set.mem_ofPred_eq, exists_prop, Ssub]
  rw [← himg]
  exact hSsub.image continuous_subtype_val

/-- General-start strict upper parabolic barrier on a compact space `M`: if $F$ is jointly
continuous on $[t_0, T] \times M$, starts strictly below $\Lambda$ at $t = t_0$, and has a
strictly negative time derivative at every first hitting point $(t, x) \in (t_0, T] \times M$
where $F(t, x) = \Lambda = \max_M F(t, \cdot)$, then $F < \Lambda$ on all of $[t_0, T] \times M$. -/
theorem strict_upper_barrier_Icc_of_compact {F : ℝ → M → ℝ} {t₀ T Λ : ℝ}
    (hcont : ContinuousOn (Function.uncurry F) (Set.Icc t₀ T ×ˢ Set.univ))
    (h0 : ∀ x : M, F t₀ x < Λ)
    (hcrit : ∀ t ∈ Set.Ioc t₀ T, ∀ x : M, F t x = Λ →
      (∀ s ∈ Set.Ico t₀ t, ∀ y : M, F s y < Λ) → (∀ y : M, F t y ≤ Λ) →
      ∃ d < 0, HasDerivAt (fun s ↦ F s x) d t) :
    ∀ t ∈ Set.Icc t₀ T, ∀ x : M, F t x < Λ := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t₁, ht₁, x₁, hx₁⟩ := hnot
  let S : Set (ℝ × M) :=
    {p : ℝ × M | p ∈ Set.Icc t₀ T ×ˢ (Set.univ : Set M) ∧ Λ ≤ Function.uncurry F p}
  have hS_comp : IsCompact S := isCompact_sublevel_prod hcont
  have hS_ne : S.Nonempty := ⟨(t₁, x₁), ⟨⟨ht₁, trivial⟩, hx₁⟩⟩
  obtain ⟨⟨t, x⟩, htx_mem, htx_min⟩ :=
    hS_comp.exists_isMinOn hS_ne continuous_fst.continuousOn
  have ht_Icc : t ∈ Set.Icc t₀ T := htx_mem.1.1
  have hFtx_ge : Λ ≤ F t x := htx_mem.2
  have ht_ne : t ≠ t₀ := by
    rintro rfl
    exact not_lt_of_ge hFtx_ge (h0 x)
  have ht_Ioc : t ∈ Set.Ioc t₀ T := ⟨lt_of_le_of_ne ht_Icc.1 ht_ne.symm, ht_Icc.2⟩
  have hprev : ∀ s ∈ Set.Ico t₀ t, ∀ y : M, F s y < Λ := by
    intro s hs y
    by_contra hge
    push Not at hge
    have hmem : (s, y) ∈ S := ⟨⟨⟨hs.1, hs.2.le.trans ht_Ioc.2⟩, trivial⟩, hge⟩
    exact not_lt_of_ge (htx_min hmem) hs.2
  have hcur : ∀ y : M, F t y ≤ Λ := by
    intro y
    have hcont_y : ContinuousOn (fun s ↦ F s y) (Set.Icc t₀ T) := by
      have hpair : ContinuousOn (fun s : ℝ ↦ (s, y)) (Set.Icc t₀ T) :=
        continuous_id.continuousOn.prodMk continuousOn_const
      exact hcont.comp hpair fun s hs ↦ ⟨hs, trivial⟩
    have htend : Filter.Tendsto (fun s ↦ F s y) (𝓝[<] t) (𝓝 (F t y)) := by
      have hwithin := (hcont_y t ht_Icc).tendsto
      refine hwithin.mono_left (nhdsWithin_le_iff.mpr ?_)
      filter_upwards [Ico_mem_nhdsLT ht_Ioc.1] with s hs
      exact ⟨hs.1, hs.2.le.trans ht_Ioc.2⟩
    refine le_of_tendsto htend ?_
    filter_upwards [Ico_mem_nhdsLT ht_Ioc.1] with s hs
    exact (hprev s hs y).le
  have hFtx_eq : F t x = Λ := le_antisymm (hcur x) hFtx_ge
  obtain ⟨d, hd_neg, hderiv⟩ := hcrit t ht_Ioc x hFtx_eq hprev hcur
  have hd_nonneg : 0 ≤ d := nonneg_of_hasDerivAt_of_le_left ht_Ioc.1 hderiv fun s hs ↦
    (hprev s hs x).le.trans_eq hFtx_eq.symm
  exact not_lt_of_ge hd_nonneg hd_neg

/-- Strict upper parabolic barrier on $[0, T] \times M$ for a compact space `M`: if $F$ is jointly
continuous on $[0, T] \times M$, satisfies $F(0, \cdot) < \Lambda$, and has a strictly negative
time derivative at every first hitting point $(t, x) \in (0, T] \times M$ where
$F(t, x) = \Lambda = \max_M F(t, \cdot)$, then $F(t, x) < \Lambda$ for all $t \in [0, T]$ and
$x \in M$. -/
theorem strict_upper_barrier_of_compact {F : ℝ → M → ℝ} {T Λ : ℝ}
    (hcont : ContinuousOn (Function.uncurry F) (Set.Icc 0 T ×ˢ Set.univ))
    (h0 : ∀ x : M, F 0 x < Λ)
    (hcrit : ∀ t ∈ Set.Ioc 0 T, ∀ x : M, F t x = Λ →
      (∀ s ∈ Set.Ico 0 t, ∀ y : M, F s y < Λ) → (∀ y : M, F t y ≤ Λ) →
      ∃ d < 0, HasDerivAt (fun s ↦ F s x) d t) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : M, F t x < Λ :=
  strict_upper_barrier_Icc_of_compact hcont h0 hcrit

/-- Coupled two-sided strict box barrier on $[0, T] \times M$ for a compact space `M`: if $Z$ is
jointly continuous on $[0, T] \times M$, starts strictly inside $(-\Lambda, \Lambda)$ at $t = 0$,
has strictly negative time derivative at every first upper hitting point $Z(t, x) = \Lambda$, and
has strictly positive time derivative at every first lower hitting point $Z(t, x) = -\Lambda$,
then $-\Lambda < Z(t, x) < \Lambda$ for all $t \in [0, T]$ and $x \in M$. -/
theorem coupled_strict_box_barrier_of_compact {Z : ℝ → M → ℝ} {T Λ : ℝ}
    (hcont : ContinuousOn (Function.uncurry Z) (Set.Icc 0 T ×ˢ Set.univ))
    (h0 : ∀ x : M, -Λ < Z 0 x ∧ Z 0 x < Λ)
    (hupper : ∀ t ∈ Set.Ioc 0 T, ∀ x : M, Z t x = Λ →
      (∀ s ∈ Set.Ico 0 t, ∀ y : M, -Λ < Z s y ∧ Z s y < Λ) →
      (∀ y : M, -Λ ≤ Z t y ∧ Z t y ≤ Λ) →
      ∃ d < 0, HasDerivAt (fun s ↦ Z s x) d t)
    (hlower : ∀ t ∈ Set.Ioc 0 T, ∀ x : M, Z t x = -Λ →
      (∀ s ∈ Set.Ico 0 t, ∀ y : M, -Λ < Z s y ∧ Z s y < Λ) →
      (∀ y : M, -Λ ≤ Z t y ∧ Z t y ≤ Λ) →
      ∃ d > 0, HasDerivAt (fun s ↦ Z s x) d t) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : M, -Λ < Z t x ∧ Z t x < Λ := by
  intro t ht x
  have hΛ : 0 < Λ := by linarith [(h0 x).1, (h0 x).2]
  have habs_cont : ContinuousOn (Function.uncurry fun s y ↦ |Z s y|)
      (Set.Icc 0 T ×ˢ Set.univ) :=
    continuous_abs.comp_continuousOn hcont
  have habs_0 : ∀ y : M, |Z 0 y| < Λ := fun y ↦ abs_lt.mpr (h0 y)
  have habs_crit : ∀ s ∈ Set.Ioc 0 T, ∀ y : M, |Z s y| = Λ →
      (∀ r ∈ Set.Ico 0 s, ∀ z : M, |Z r z| < Λ) → (∀ z : M, |Z s z| ≤ Λ) →
      ∃ d < 0, HasDerivAt (fun r ↦ |Z r y|) d s := by
    intro s hs y hsy hprev hcur
    have hprev' : ∀ r ∈ Set.Ico 0 s, ∀ z : M, -Λ < Z r z ∧ Z r z < Λ :=
      fun r hr z ↦ abs_lt.mp (hprev r hr z)
    have hcur' : ∀ z : M, -Λ ≤ Z s z ∧ Z s z ≤ Λ :=
      fun z ↦ abs_le.mp (hcur z)
    rcases (abs_eq hΛ.le).mp hsy with hpos | hneg
    · obtain ⟨d, hd_neg, hderiv⟩ := hupper s hs y hpos hprev' hcur'
      refine ⟨d, hd_neg, ?_⟩
      have hev : (fun r ↦ |Z r y|) =ᶠ[𝓝 s] (fun r ↦ Z r y) := by
        have hopen : ∀ᶠ r in 𝓝 s, 0 < Z r y :=
          hderiv.continuousAt.eventually (Ioi_mem_nhds (by linarith : 0 < Z s y))
        filter_upwards [hopen] with r hr
        exact abs_of_pos hr
      exact hderiv.congr_of_eventuallyEq hev
    · obtain ⟨d, hd_pos, hderiv⟩ := hlower s hs y hneg hprev' hcur'
      refine ⟨-d, neg_lt_zero.mpr hd_pos, ?_⟩
      have hev : (fun r ↦ |Z r y|) =ᶠ[𝓝 s] (fun r ↦ -Z r y) := by
        have hopen : ∀ᶠ r in 𝓝 s, Z r y < 0 :=
          hderiv.continuousAt.eventually (Iio_mem_nhds (by linarith : Z s y < 0))
        filter_upwards [hopen] with r hr
        exact abs_of_neg hr
      exact hderiv.neg.congr_of_eventuallyEq hev
  exact abs_lt.mp (strict_upper_barrier_of_compact habs_cont habs_0 habs_crit t ht x)

private lemma riccati_half_drift {μ C M₀ g : ℝ} (hμ : 0 < μ) (hM : 0 < M₀)
    (hquad : 2 * C * (M₀ + 1) ≤ μ * M₀ ^ 2) (hg : M₀ ≤ g) :
    -μ * g ^ 2 + C * (g + 1) ≤ -(μ / 2) * g ^ 2 := by
  have hg_pos : 0 < g := hM.trans_le hg
  have h2C : 2 * C * (g + 1) ≤ μ * g ^ 2 := by
    by_cases hC : C ≤ 0
    · have h1 : 2 * C * (g + 1) ≤ 0 := by nlinarith
      have h2 : 0 ≤ μ * g ^ 2 := by positivity
      linarith
    · push Not at hC
      have hratio : (g + 1) * M₀ ^ 2 ≤ (M₀ + 1) * g ^ 2 := by
        have hdiff : (M₀ + 1) * g ^ 2 - (g + 1) * M₀ ^ 2 =
            (g - M₀) * (M₀ * g + g + M₀) := by ring
        have hnn : 0 ≤ (g - M₀) * (M₀ * g + g + M₀) := by
          have : 0 ≤ g - M₀ := sub_nonneg.mpr hg
          have : 0 ≤ M₀ * g + g + M₀ := by positivity
          exact mul_nonneg ‹_› ‹_›
        linarith
      have hmul : 2 * C * (g + 1) * M₀ ^ 2 ≤ μ * g ^ 2 * M₀ ^ 2 := by
        calc
          2 * C * (g + 1) * M₀ ^ 2 = 2 * C * ((g + 1) * M₀ ^ 2) := by ring
          _ ≤ 2 * C * ((M₀ + 1) * g ^ 2) := by nlinarith
          _ = (2 * C * (M₀ + 1)) * g ^ 2 := by ring
          _ ≤ (μ * M₀ ^ 2) * g ^ 2 := by nlinarith [sq_nonneg g]
          _ = μ * g ^ 2 * M₀ ^ 2 := by ring
      exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hM)
  linarith

private lemma hasDerivAt_riccati_barrier {a μ τ t : ℝ} (hμ : μ ≠ 0) (ht : t + τ ≠ 0) :
    HasDerivAt (fun s ↦ a / (μ * (s + τ))) (-a / (μ * (t + τ) ^ 2)) t := by
  have hlin : HasDerivAt (fun s ↦ s + τ) 1 t := (hasDerivAt_id' t).add_const τ
  have hinv : HasDerivAt (fun s ↦ (s + τ)⁻¹) (-(1 : ℝ) / (t + τ) ^ 2) t := hlin.inv ht
  have hmul : HasDerivAt (fun s ↦ (a / μ) * (s + τ)⁻¹)
      ((a / μ) * (-(1 : ℝ) / (t + τ) ^ 2)) t := hinv.const_mul (a / μ)
  have hfun : (fun s ↦ (a / μ) * (s + τ)⁻¹) = (fun s ↦ a / (μ * (s + τ))) := by
    ext s
    rw [div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv]
  have hval : (a / μ) * (-(1 : ℝ) / (t + τ) ^ 2) = -a / (μ * (t + τ) ^ 2) := by
    field_simp [hμ, ht]
  simpa only [hfun, hval] using hmul

private lemma riccati_smoothing_approx {G : ℝ → M → ℝ} {T μ C M₀ a ε : ℝ}
    [Nonempty M]
    (hcont : ContinuousOn (Function.uncurry G) (Set.Icc 0 T ×ˢ Set.univ))
    (hT : 0 < T) (hμ : 0 < μ) (hM : 0 < M₀)
    (hquad : 2 * C * (M₀ + 1) ≤ μ * M₀ ^ 2)
    (ha : 2 < a) (hε : 0 < ε)
    (hderiv : ∀ t ∈ Set.Ioc 0 T, ∀ x : M, M₀ < G t x → (∀ y : M, G t y ≤ G t x) →
      ∃ d, HasDerivAt (fun s ↦ G s x) d t ∧ d ≤ -μ * G t x ^ 2 + C * (G t x + 1)) :
    ∀ t ∈ Set.Ioc 0 T, ∀ x : M, G t x ≤ max (M₀ + ε) (a / (μ * t)) := by
  have hcont0 : ContinuousOn (G 0) Set.univ := by
    have hpair : ContinuousOn (fun y : M ↦ ((0 : ℝ), y)) Set.univ :=
      continuousOn_const.prodMk continuous_id.continuousOn
    exact hcont.comp hpair fun y _ ↦ ⟨⟨le_rfl, hT.le⟩, trivial⟩
  obtain ⟨x₀, _, hx₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont0
  set B := G 0 x₀
  have hB : ∀ y : M, G 0 y ≤ B := fun y ↦ hx₀_max (Set.mem_univ y)
  have hMε_pos : 0 < M₀ + ε := by linarith
  have hden_pos : 0 < max B (M₀ + ε) + 1 := by
    have : M₀ + ε ≤ max B (M₀ + ε) := le_max_right _ _
    linarith
  have ha_pos : 0 < a := by linarith
  set τ : ℝ := a / (μ * (max B (M₀ + ε) + 1))
  have hτ_pos : 0 < τ := by positivity
  have hval0 : a / (μ * τ) = max B (M₀ + ε) + 1 := by
    dsimp only [τ]
    field_simp [hμ.ne', hden_pos.ne', ha_pos.ne']
  set t₁ : ℝ := a / (μ * (M₀ + ε)) - τ
  have ht₁_add : t₁ + τ = a / (μ * (M₀ + ε)) := sub_add_cancel _ _
  have ht₁_pos : 0 < t₁ := by
    have hlt : M₀ + ε < a / (μ * τ) := by
      rw [hval0]
      linarith [le_max_right B (M₀ + ε)]
    have hlt' : τ < a / (μ * (M₀ + ε)) := by
      rw [lt_div_iff₀ (by positivity : 0 < μ * (M₀ + ε))]
      rw [lt_div_iff₀ (by positivity : 0 < μ * τ)] at hlt
      linarith
    linarith
  have hval_t₁ : a / (μ * (t₁ + τ)) = M₀ + ε := by
    rw [ht₁_add]
    field_simp [hμ.ne', hMε_pos.ne', ha_pos.ne']
  have hphase1 : ∀ t ∈ Set.Icc 0 (min T t₁), ∀ x : M, G t x < a / (μ * (t + τ)) := by
    have hF1_cont : ContinuousOn (Function.uncurry fun s y ↦ G s y - a / (μ * (s + τ)))
        (Set.Icc 0 (min T t₁) ×ˢ Set.univ) := by
      have hG_sub : ContinuousOn (Function.uncurry G) (Set.Icc 0 (min T t₁) ×ˢ Set.univ) :=
        hcont.mono (Set.prod_mono (Set.Icc_subset_Icc_right (min_le_left T t₁)) Set.Subset.rfl)
      have hb_cont : ContinuousOn (fun p : ℝ × M ↦ a / (μ * (p.1 + τ)))
          (Set.Icc 0 (min T t₁) ×ˢ Set.univ) := by
        refine continuousOn_const.div ?_ fun p hp ↦ ?_
        · exact continuousOn_const.mul (continuous_fst.continuousOn.add continuousOn_const)
        · exact (mul_pos hμ (by linarith [hp.1.1])).ne'
      exact hG_sub.sub hb_cont
    have hF1_0 : ∀ y : M, G 0 y - a / (μ * (0 + τ)) < 0 := by
      intro y
      rw [zero_add, hval0]
      linarith [hB y, le_max_left B (M₀ + ε)]
    have hF1_crit : ∀ t ∈ Set.Ioc 0 (min T t₁), ∀ x : M,
        G t x - a / (μ * (t + τ)) = 0 →
        (∀ s ∈ Set.Ico 0 t, ∀ y : M, G s y - a / (μ * (s + τ)) < 0) →
        (∀ y : M, G t y - a / (μ * (t + τ)) ≤ 0) →
        ∃ d < 0, HasDerivAt (fun s ↦ G s x - a / (μ * (s + τ))) d t := by
      intro t ht x hzero _ hmax
      have ht_pos : 0 < t + τ := by linarith [ht.1]
      have hGeq : G t x = a / (μ * (t + τ)) := sub_eq_zero.mp hzero
      have hG_ge : M₀ + ε ≤ G t x := by
        rw [hGeq, ← hval_t₁]
        exact div_le_div_of_nonneg_left ha_pos.le (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith [ht.2.trans (min_le_right T t₁)]) hμ.le)
      have hG_gt : M₀ < G t x := by linarith
      have hG_max : ∀ y : M, G t y ≤ G t x := fun y ↦ by linarith [hmax y]
      have ht_Ioc : t ∈ Set.Ioc 0 T := ⟨ht.1, ht.2.trans (min_le_left T t₁)⟩
      obtain ⟨d, hd_deriv, hd_le⟩ := hderiv t ht_Ioc x hG_gt hG_max
      have hb_deriv := hasDerivAt_riccati_barrier (a := a) (τ := τ) hμ.ne' ht_pos.ne'
      refine ⟨d - (-a / (μ * (t + τ) ^ 2)), ?_, hd_deriv.sub hb_deriv⟩
      have hdrift := hd_le.trans (riccati_half_drift hμ hM hquad hG_gt.le)
      have hneg : -(μ / 2) * (a / (μ * (t + τ))) ^ 2 + a / (μ * (t + τ) ^ 2) < 0 := by
        have hrew : -(μ / 2) * (a / (μ * (t + τ))) ^ 2 + a / (μ * (t + τ) ^ 2) =
            a * (2 - a) / (2 * μ * (t + τ) ^ 2) := by
          field_simp [hμ.ne', ht_pos.ne']
          ring
        rw [hrew]
        exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
      have hndiv : -a / (μ * (t + τ) ^ 2) = -(a / (μ * (t + τ) ^ 2)) := neg_div _ _
      rw [hGeq] at hdrift
      rw [hndiv]
      linarith
    intro t ht x
    exact sub_lt_zero.mp (strict_upper_barrier_of_compact hF1_cont hF1_0 hF1_crit t ht x)
  intro t ht x
  by_cases hle : t ≤ t₁
  · have ht_mem : t ∈ Set.Icc 0 (min T t₁) := ⟨ht.1.le, le_min ht.2 hle⟩
    have hlt := hphase1 t ht_mem x
    have ht_pos : 0 < t := ht.1
    have hmono : a / (μ * (t + τ)) ≤ a / (μ * t) :=
      div_le_div_of_nonneg_left ha_pos.le (mul_pos hμ ht_pos)
        (mul_le_mul_of_nonneg_left (by linarith) hμ.le)
    exact (hlt.le.trans hmono).trans (le_max_right _ _)
  · push Not at hle
    have ht₁_le_T : t₁ ≤ T := hle.le.trans ht.2
    have hcont2 : ContinuousOn (Function.uncurry G) (Set.Icc t₁ T ×ˢ Set.univ) :=
      hcont.mono (Set.prod_mono (Set.Icc_subset_Icc_left ht₁_pos.le) Set.Subset.rfl)
    have hinit2 : ∀ y : M, G t₁ y < M₀ + ε := fun y ↦ by
      have ht₁_mem : t₁ ∈ Set.Icc 0 (min T t₁) :=
        ⟨ht₁_pos.le, le_min ht₁_le_T le_rfl⟩
      simpa only [hval_t₁] using hphase1 t₁ ht₁_mem y
    have hcrit2 : ∀ s ∈ Set.Ioc t₁ T, ∀ y : M, G s y = M₀ + ε →
        (∀ r ∈ Set.Ico t₁ s, ∀ z : M, G r z < M₀ + ε) →
        (∀ z : M, G s z ≤ M₀ + ε) →
        ∃ d < 0, HasDerivAt (fun r ↦ G r y) d s := by
      intro s hs y hsy _ hmax
      have hs_Ioc : s ∈ Set.Ioc 0 T := ⟨ht₁_pos.trans hs.1, hs.2⟩
      have hG_gt : M₀ < G s y := by linarith
      have hG_pos : 0 < G s y := hM.trans hG_gt
      have hG_max : ∀ z : M, G s z ≤ G s y := fun z ↦ (hmax z).trans_eq hsy.symm
      obtain ⟨d, hd_deriv, hd_le⟩ := hderiv s hs_Ioc y hG_gt hG_max
      have hdrift := hd_le.trans (riccati_half_drift hμ hM hquad hG_gt.le)
      have hd_neg : d < 0 := by
        have hpos : 0 < (μ / 2) * G s y ^ 2 := by positivity
        linarith
      exact ⟨d, hd_neg, hd_deriv⟩
    have hlt2 := strict_upper_barrier_Icc_of_compact hcont2 hinit2 hcrit2 t ⟨hle.le, ht.2⟩ x
    exact hlt2.le.trans (le_max_left _ _)

/-- Riccati smoothing parabolic barrier on a compact space `M`: if $G$ is jointly continuous on
$[0, T] \times M$, $\mu > 0$, $M_0 > 0$, $2 C (M_0 + 1) \le \mu M_0^2$, and at every spatial
maximum $(t, x) \in (0, T] \times M$ with $G(t, x) > M_0$ the time derivative satisfies
$G'(t, x) \le -\mu G(t, x)^2 + C (G(t, x) + 1)$, then
$G(t, x) \le \max\bigl(M_0, \frac{2}{\mu t}\bigr)$ for all $t \in (0, T]$ and $x \in M$. -/
theorem riccati_smoothing_barrier_of_compact {G : ℝ → M → ℝ} {T μ C M₀ : ℝ}
    (hcont : ContinuousOn (Function.uncurry G) (Set.Icc 0 T ×ˢ Set.univ))
    (hμ : 0 < μ) (hM : 0 < M₀)
    (hquad : 2 * C * (M₀ + 1) ≤ μ * M₀ ^ 2)
    (hderiv : ∀ t ∈ Set.Ioc 0 T, ∀ x : M, M₀ < G t x → (∀ y : M, G t y ≤ G t x) →
      ∃ d, HasDerivAt (fun s ↦ G s x) d t ∧ d ≤ -μ * G t x ^ 2 + C * (G t x + 1)) :
    ∀ t ∈ Set.Ioc 0 T, ∀ x : M, G t x ≤ max M₀ (2 / (μ * t)) := by
  intro t ht x
  have : Nonempty M := ⟨x⟩
  have hT : 0 < T := ht.1.trans_le ht.2
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hμt : 0 < μ * t := mul_pos hμ ht.1
  have ha : 2 < 2 + η * (μ * t) := by linarith [mul_pos hη hμt]
  have hbound := riccati_smoothing_approx hcont hT hμ hM hquad ha hη hderiv t ht x
  have hdiv : (2 + η * (μ * t)) / (μ * t) = 2 / (μ * t) + η := by
    rw [add_div, mul_div_cancel_right₀ _ hμt.ne']
  rw [hdiv, max_add_add_right] at hbound
  exact hbound

/-- Exponential-decay (and Grönwall) upper parabolic barrier on a compact space `M`: if $F$ is
jointly continuous on $[t_0, T] \times M$, $C_0 \ge 0$, $F(t_0, \cdot) \le C_0$, and at every
positive spatial maximum $(t, x) \in (t_0, T] \times M$ the time derivative satisfies
$F'(t, x) \le -\alpha F(t, x)$, then $F(t, x) \le C_0 e^{-\alpha (t - t_0)}$ for all
$t \in [t_0, T]$ and $x \in M$. -/
theorem exp_decay_upper_barrier_of_compact {F : ℝ → M → ℝ} {t₀ T α C₀ : ℝ}
    (hcont : ContinuousOn (Function.uncurry F) (Set.Icc t₀ T ×ˢ Set.univ))
    (hC₀ : 0 ≤ C₀)
    (h0 : ∀ x : M, F t₀ x ≤ C₀)
    (hderiv : ∀ t ∈ Set.Ioc t₀ T, ∀ x : M, 0 < F t x → (∀ y : M, F t y ≤ F t x) →
      ∃ d, HasDerivAt (fun s ↦ F s x) d t ∧ d ≤ -α * F t x) :
    ∀ t ∈ Set.Icc t₀ T, ∀ x : M, F t x ≤ C₀ * Real.exp (-α * (t - t₀)) := by
  have happrox : ∀ ε > 0, ∀ t ∈ Set.Icc t₀ T, ∀ x : M,
      F t x < (C₀ + ε) * Real.exp ((ε - α) * (t - t₀)) := by
    intro ε hε
    let b : ℝ → ℝ := fun s ↦ (C₀ + ε) * Real.exp ((ε - α) * (s - t₀))
    have hb_pos : ∀ s : ℝ, 0 < b s := fun s ↦
      mul_pos (add_pos_of_nonneg_of_pos hC₀ hε) (Real.exp_pos _)
    have hb_cont : Continuous b :=
      continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))
    have hH_cont : ContinuousOn (Function.uncurry fun s y ↦ F s y - b s)
        (Set.Icc t₀ T ×ˢ Set.univ) :=
      hcont.sub (hb_cont.comp continuous_fst).continuousOn
    have hH_0 : ∀ y : M, F t₀ y - b t₀ < 0 := by
      intro y
      have hbt₀ : b t₀ = C₀ + ε := by simp [b]
      linarith [h0 y]
    have hH_crit : ∀ t ∈ Set.Ioc t₀ T, ∀ x : M, F t x - b t = 0 →
        (∀ s ∈ Set.Ico t₀ t, ∀ y : M, F s y - b s < 0) →
        (∀ y : M, F t y - b t ≤ 0) →
        ∃ d < 0, HasDerivAt (fun s ↦ F s x - b s) d t := by
      intro t ht x hzero _ hmax
      have hFeq : F t x = b t := sub_eq_zero.mp hzero
      have hFpos : 0 < F t x := hFeq.symm ▸ hb_pos t
      have hFmax : ∀ y : M, F t y ≤ F t x := fun y ↦ by linarith [hmax y]
      obtain ⟨d, hd_deriv, hd_le⟩ := hderiv t ht x hFpos hFmax
      have hb_deriv : HasDerivAt b ((ε - α) * b t) t := by
        have hlin : HasDerivAt (fun s ↦ (ε - α) * (s - t₀)) (ε - α) t := by
          simpa only [mul_one] using ((hasDerivAt_id' t).sub_const t₀).const_mul (ε - α)
        have hexp : HasDerivAt (fun s ↦ Real.exp ((ε - α) * (s - t₀)))
            (Real.exp ((ε - α) * (t - t₀)) * (ε - α)) t := hlin.exp
        have hmul := hexp.const_mul (C₀ + ε)
        have hval : (C₀ + ε) * (Real.exp ((ε - α) * (t - t₀)) * (ε - α)) =
            (ε - α) * b t := by dsimp only [b]; ring
        simpa only [hval] using hmul
      refine ⟨d - (ε - α) * b t, ?_, hd_deriv.sub hb_deriv⟩
      have hneg : -α * b t - (ε - α) * b t < 0 := by
        have : -α * b t - (ε - α) * b t = -(ε * b t) := by ring
        rw [this]
        exact neg_lt_zero.mpr (mul_pos hε (hb_pos t))
      rw [hFeq] at hd_le
      linarith
    intro t ht x
    exact sub_lt_zero.mp (strict_upper_barrier_Icc_of_compact hH_cont hH_0 hH_crit t ht x)
  intro t ht x
  let g : ℝ → ℝ := fun ε ↦ (C₀ + ε) * Real.exp ((ε - α) * (t - t₀))
  have hg_cont : Continuous g :=
    (continuous_const.add continuous_id).mul
      (Real.continuous_exp.comp ((continuous_id.sub continuous_const).mul continuous_const))
  have htend :
      Filter.Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (C₀ * Real.exp (-α * (t - t₀)))) := by
    have h0val : g 0 = C₀ * Real.exp (-α * (t - t₀)) := by simp [g]
    rw [← h0val]
    exact hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (happrox ε hε t ht x).le

end CompactParabolicBarriers

/-! ### Concrete Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Positive non-umbilic witness on `Fin 2`: the diagonal symmetric matrix $\mathrm{diag}(1, 3)$
has positive eigenvalues, strictly positive traceless norm, and strictly positive Huisken–Simons
quartic invariant. -/
theorem exists_isSymm_pinching_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm ∧ A.trace = 4 ∧ ‖A‖ ^ 2 = 10 ∧ (A * A * A).trace = 28 ∧
        ‖tracelessMatrix A‖ ^ 2 = 2 ∧
        A.trace * (A * A * A).trace - (‖A‖ ^ 2) ^ 2 = 12 ∧
        ‖A‖ ^ 2 / A.trace ^ 2 - 1 / (2 : ℝ) = 1 / 8 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else 3
  have hA : A.IsSymm := Matrix.isSymm_diagonal _
  have htr : A.trace = 4 := by
    simp only [A, Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num
  have hsq : ‖A‖ ^ 2 = 10 := by
    rw [frobenius_norm_sq_eq_trace_mul_self hA]
    simp only [A, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num
  have hcube : (A * A * A).trace = 28 := by
    simp only [A, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num
  have htl : ‖tracelessMatrix A‖ ^ 2 = 2 := by
    have hpyth := frobenius_norm_sq_eq_tracelessMatrix_add (by decide : (2 : ℕ) ≠ 0) A
    rw [hsq, htr] at hpyth
    norm_num at hpyth ⊢
    linarith
  have hratio : ‖A‖ ^ 2 / A.trace ^ 2 - 1 / (2 : ℝ) = 1 / 8 := by
    have h := pinchingRatio_sub_inv_eq (n := 2) (by decide) (A := A) (by rw [htr]; norm_num)
    rw [htl, htr] at h
    rw [htr]
    norm_num at h ⊢
    exact h
  exact ⟨A, hA, htr, hsq, hcube, htl, by rw [htr, hcube, hsq]; norm_num, hratio⟩

/-- Sharpness witness on `Fin 2`: without non-negativity of the eigenvalues in
`mul_min_sq_mul_traceless_le_trace_mul_trace_cube_sub`, the Huisken–Simons quartic invariant
$\mathrm{tr}(A)\,\mathrm{tr}(A^3) - \|A\|^4$ can be strictly negative. -/
theorem exists_isSymm_neg_trace_mul_trace_cube_sub_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm ∧ A.trace * (A * A * A).trace - (‖A‖ ^ 2) ^ 2 < 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else -2
  have hA : A.IsSymm := Matrix.isSymm_diagonal _
  have htr : A.trace = -1 := by
    simp only [A, Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num
  have hsq : ‖A‖ ^ 2 = 5 := by
    rw [frobenius_norm_sq_eq_trace_mul_self hA]
    simp only [A, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num
  have hcube : (A * A * A).trace = -7 := by
    simp only [A, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num
  refine ⟨A, hA, ?_⟩
  rw [htr, hcube, hsq]
  norm_num

/-- Concrete positive and negative witnesses for `eckerHuiskenWeight` and
`two_mul_k_sub_sqrt_pos_iff` in dimension $n = 4$ (threshold $2 / 3$). -/
theorem eckerHuiskenWeight_witness_four :
    (0 < 2 * (3 / 4 : ℝ) - 2 * (1 - 3 / 4) * Real.sqrt ((4 : ℕ) : ℝ) ∧
        eckerHuiskenWeight (3 / 4) 1 = 4) ∧
      ¬ (0 < 2 * (1 / 2 : ℝ) - 2 * (1 - 1 / 2) * Real.sqrt ((4 : ℕ) : ℝ)) := by
  have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [two_mul_k_sub_sqrt_pos_iff 4, hsqrt4]; norm_num
  · rw [eckerHuiskenWeight_def]; norm_num
  · rw [two_mul_k_sub_sqrt_pos_iff 4, hsqrt4]; norm_num

/-- Active non-vacuity witness on the nontrivial compact space `Bool` for
`coupled_strict_box_barrier_of_compact` and `strict_upper_barrier_of_compact`. -/
theorem coupled_strict_box_barrier_witness_bool :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ b : Bool,
      -(2 : ℝ) < (if b then (1 : ℝ) else -1) * Real.exp (-t) ∧
        (if b then (1 : ℝ) else -1) * Real.exp (-t) < 2 := by
  let Z : ℝ → Bool → ℝ := fun t b ↦ (if b then (1 : ℝ) else -1) * Real.exp (-t)
  have hcont : ContinuousOn (Function.uncurry Z) (Set.Icc 0 1 ×ˢ Set.univ) := by
    have h1 : Continuous (fun p : ℝ × Bool ↦ if p.2 then (1 : ℝ) else -1) :=
      (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
        continuous_snd
    have h2 : Continuous (fun p : ℝ × Bool ↦ Real.exp (-p.1)) :=
      Real.continuous_exp.comp continuous_fst.neg
    exact (h1.mul h2).continuousOn
  have h0 : ∀ b : Bool, -(2 : ℝ) < Z 0 b ∧ Z 0 b < 2 := fun b ↦ by
    cases b <;> simp [Z] <;> norm_num
  have hderiv : ∀ t : ℝ, ∀ b : Bool, HasDerivAt (fun s ↦ Z s b) (-Z t b) t := by
    intro t b
    have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1 : ℝ) t := (hasDerivAt_id' t).neg
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa only [mul_neg_one] using hneg.exp
    have hmul := hexp.const_mul (if b then (1 : ℝ) else -1)
    have heq : (if b then (1 : ℝ) else -1) * (-Real.exp (-t)) = -Z t b := by
      dsimp only [Z]; ring
    simpa only [heq] using hmul
  refine coupled_strict_box_barrier_of_compact (Z := Z) hcont h0 ?_ ?_
  · intro t _ b hZ _ _
    exact ⟨-2, by norm_num, by simpa only [hZ] using hderiv t b⟩
  · intro t _ b hZ _ _
    exact ⟨2, by norm_num, by simpa only [hZ, neg_neg] using hderiv t b⟩

/-- Active non-vacuity witness on the nontrivial compact space `Bool` for
`riccati_smoothing_barrier_of_compact`. -/
theorem riccati_smoothing_barrier_witness_bool :
    ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ b : Bool,
      (if b then (2 : ℝ) else 1) / (1 + t) ≤ max 1 (2 / ((1 / 2) * t)) := by
  let G : ℝ → Bool → ℝ := fun t b ↦ (if b then (2 : ℝ) else 1) / (1 + t)
  have hcont : ContinuousOn (Function.uncurry G) (Set.Icc 0 1 ×ˢ Set.univ) := by
    have hnum : ContinuousOn (fun p : ℝ × Bool ↦ if p.2 then (2 : ℝ) else 1)
        (Set.Icc 0 1 ×ˢ Set.univ) :=
      ((continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (2 : ℝ) else 1)).comp
        continuous_snd).continuousOn
    have hden : ContinuousOn (fun p : ℝ × Bool ↦ 1 + p.1) (Set.Icc 0 1 ×ˢ Set.univ) :=
      continuousOn_const.add continuous_fst.continuousOn
    exact hnum.div hden fun p hp ↦ by linarith [hp.1.1]
  refine riccati_smoothing_barrier_of_compact (G := G) (μ := 1 / 2) (C := 0) (M₀ := 1)
    hcont (by norm_num) (by norm_num) (by norm_num) ?_
  intro t ht b _ hmax
  have h1t : 0 < 1 + t := by linarith [ht.1]
  have hb_true : b = true := by
    cases b with
    | true => rfl
    | false =>
      have hle := hmax true
      have hdiv := (div_le_div_iff_of_pos_right h1t).mp hle
      norm_num at hdiv
  subst hb_true
  have hderiv : HasDerivAt (fun s ↦ G s true) (-2 / (1 + t) ^ 2) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
    have hdiv : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) / (1 + s))
        ((0 * (1 + t) - 2 * 1) / (1 + t) ^ 2) t :=
      (hasDerivAt_const t (2 : ℝ)).div hlin h1t.ne'
    have heq : (0 * (1 + t) - 2 * 1) / (1 + t) ^ 2 = -2 / (1 + t) ^ 2 := by ring
    simpa only [G, ite_true, heq] using hdiv
  refine ⟨-2 / (1 + t) ^ 2, hderiv, ?_⟩
  change -2 / (1 + t) ^ 2 ≤ -(1 / 2) * ((2 : ℝ) / (1 + t)) ^ 2 + 0 * (2 / (1 + t) + 1)
  have heq : -(1 / 2 : ℝ) * (2 / (1 + t)) ^ 2 = -2 / (1 + t) ^ 2 := by
    field_simp [h1t.ne']
  linarith

/-- Active non-vacuity witness on the nontrivial compact space `Bool` for
`exp_decay_upper_barrier_of_compact`. -/
theorem exp_decay_upper_barrier_witness_bool :
    ∀ t ∈ Set.Icc (1 : ℝ) 2, ∀ b : Bool,
      (if b then (2 : ℝ) else 1) * Real.exp (-3 * (t - 1)) ≤ 2 * Real.exp (-3 * (t - 1)) := by
  let F : ℝ → Bool → ℝ := fun t b ↦ (if b then (2 : ℝ) else 1) * Real.exp (-3 * (t - 1))
  have hcont : ContinuousOn (Function.uncurry F) (Set.Icc 1 2 ×ˢ Set.univ) := by
    have h1 : Continuous (fun p : ℝ × Bool ↦ if p.2 then (2 : ℝ) else 1) :=
      (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (2 : ℝ) else 1)).comp
        continuous_snd
    have h2 : Continuous (fun p : ℝ × Bool ↦ Real.exp (-3 * (p.1 - 1))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_const))
    exact (h1.mul h2).continuousOn
  have h0 : ∀ b : Bool, F 1 b ≤ 2 := fun b ↦ by cases b <;> simp [F]
  refine exp_decay_upper_barrier_of_compact (F := F) (t₀ := 1) (T := 2) (α := 3) (C₀ := 2)
    hcont (by norm_num) h0 ?_
  intro t _ b _ _
  have hlin : HasDerivAt (fun s : ℝ ↦ -3 * (s - 1)) (-3) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).sub_const 1).const_mul (-3 : ℝ)
  have hmul := hlin.exp.const_mul (if b then (2 : ℝ) else 1)
  have heq : (if b then (2 : ℝ) else 1) * (Real.exp (-3 * (t - 1)) * -3) = -3 * F t b := by
    dsimp only [F]; ring
  exact ⟨-3 * F t b, by simpa only [heq] using hmul, le_rfl⟩

/-- Sharpness counterexample on `Bool`: dropping `0 ≤ C₀` from
`exp_decay_upper_barrier_of_compact` invalidates the conclusion even though all remaining
hypotheses hold. -/
theorem exp_decay_upper_barrier_sharp_neg_init_bool :
    ∃ (F : ℝ → Bool → ℝ) (t₀ T α C₀ : ℝ),
      ContinuousOn (Function.uncurry F) (Set.Icc t₀ T ×ˢ Set.univ) ∧
        (∀ b : Bool, F t₀ b ≤ C₀) ∧
        (∀ t ∈ Set.Ioc t₀ T, ∀ b : Bool, 0 < F t b → (∀ y : Bool, F t y ≤ F t b) →
          ∃ d, HasDerivAt (fun s ↦ F s b) d t ∧ d ≤ -α * F t b) ∧
        ∃ t ∈ Set.Icc t₀ T, ∃ b : Bool, C₀ * Real.exp (-α * (t - t₀)) < F t b := by
  refine ⟨fun t _ ↦ t - 1, 0, 1, 0, -1, ?_, ?_, ?_, ?_⟩
  · exact (continuous_fst.sub continuous_const).continuousOn
  · intro _; norm_num
  · intro t ht _ hpos
    linarith [ht.2]
  · refine ⟨1, ⟨by norm_num, le_rfl⟩, true, ?_⟩
    norm_num

/-- Sharpness counterexample on `Bool`: dropping the lower hitting-point derivative condition
from `coupled_strict_box_barrier_of_compact` invalidates the conclusion even though the upper
barrier condition and initial box bound hold. -/
theorem coupled_strict_box_barrier_sharp_no_lower_bool :
    ∃ (Z : ℝ → Bool → ℝ) (T Λ : ℝ),
      ContinuousOn (Function.uncurry Z) (Set.Icc 0 T ×ˢ Set.univ) ∧
        (∀ b : Bool, -Λ < Z 0 b ∧ Z 0 b < Λ) ∧
        (∀ t ∈ Set.Ioc 0 T, ∀ b : Bool, Z t b = Λ →
          (∀ s ∈ Set.Ico 0 t, ∀ y : Bool, -Λ < Z s y ∧ Z s y < Λ) →
          (∀ y : Bool, -Λ ≤ Z t y ∧ Z t y ≤ Λ) →
          ∃ d < 0, HasDerivAt (fun s ↦ Z s b) d t) ∧
        ∃ t ∈ Set.Icc 0 T, ∃ b : Bool, ¬ (-Λ < Z t b ∧ Z t b < Λ) := by
  refine ⟨fun t _ ↦ -2 * t, 1, 1, ?_, ?_, ?_, ?_⟩
  · exact (continuous_const.mul continuous_fst).continuousOn
  · intro _; norm_num
  · intro t ht _ hZ
    dsimp only at hZ
    linarith [ht.1]
  · refine ⟨1, ⟨by norm_num, le_rfl⟩, true, ?_⟩
    norm_num

/-- Sharpness counterexample on `Bool`: dropping `2 * C * (M₀ + 1) ≤ μ * M₀ ^ 2` from
`riccati_smoothing_barrier_of_compact` invalidates the smoothing bound even when all remaining
hypotheses hold. -/
theorem riccati_smoothing_barrier_sharp_large_linear_bool :
    ∃ (G : ℝ → Bool → ℝ) (T μ C M₀ : ℝ),
      ContinuousOn (Function.uncurry G) (Set.Icc 0 T ×ˢ Set.univ) ∧
        0 < μ ∧ 0 < M₀ ∧
        (∀ t ∈ Set.Ioc 0 T, ∀ b : Bool, M₀ < G t b → (∀ y : Bool, G t y ≤ G t b) →
          ∃ d, HasDerivAt (fun s ↦ G s b) d t ∧ d ≤ -μ * G t b ^ 2 + C * (G t b + 1)) ∧
        ∃ t ∈ Set.Ioc 0 T, ∃ b : Bool, max M₀ (2 / (μ * t)) < G t b := by
  refine ⟨fun _ _ ↦ 3, 2, 1, 3, 1, continuousOn_const, by norm_num, by norm_num, ?_, ?_⟩
  · intro t _ _ _ _
    refine ⟨0, hasDerivAt_const t (3 : ℝ), ?_⟩
    norm_num
  · refine ⟨2, ⟨by norm_num, le_rfl⟩, true, ?_⟩
    norm_num

end Witnesses

end TauCeti
