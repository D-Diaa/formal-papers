module

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Sharp Matrix Hoeffding Inequalities via Lieb Concavity

This module establishes the sharp Matrix Hoeffding trace-exponential moment generating function
and operator-norm tail inequalities (under standard Lean axioms) for finite sums and empirical
averages of mutually independent, bounded, real symmetric random matrices `Matrix d d ℝ`
equipped with the Euclidean operator norm `Matrix.Norms.L2Operator` and the Loewner partial order
`MatrixOrder`.

Unlike Rademacher-symmetrization arguments that incur a suboptimal constant `8` in the Gaussian
exponent, combining Lieb's trace-exponential concavity inequality directly with the exact scalar
Hoeffding cumulant-generating-function bound on `[-1, 1]` yields the sharp variance constant `2`
in the denominator—matching the classical scalar Hoeffding inequality when `Fintype.card d = 1`
without requiring the summands `W i ω` to commute with their expectations `∫ ω', W i ω' ∂μ`:

1. **Hyperbolic operator chord bound & centered matrix CGF bound**: for symmetric `A` with
   `‖A‖ ≤ 1`, `exp (τ • A) ≤ cosh τ • 1 + sinh τ • A`; for bounded symmetric random `W` with
   `‖W ω‖ ≤ M` almost surely (`0 ≤ M`), operator monotonicity of `cfc Real.log` and continuous
   functional calculus on the normalized expectation yield
   `cfc Real.log (∫ exp (θ • W)) - θ • ∫ W ≤ (θ ^ 2 * M ^ 2 / 2) • 1`, together with the
   single-step centered Lieb concavity bound `Matrix.integral_trace_exp_add_centered_le_real`.
2. **Iterated independent-sum centered trace-MGF bound**: for mutually independent bounded
   symmetric summands `W i` (`i ∈ s`, `‖W i ω‖ ≤ M i` almost surely),
   `∫ (exp (θ • ∑ i ∈ s, (W i - ∫ W i))).trace ≤ card d * exp ((θ ^ 2 / 2) * ∑ i ∈ s, M_i ^ 2)`.
3. **Sharp Matrix Hoeffding tail bounds**: one-sided `lambdaMax` tail bound with prefactor
   `card d`, two-sided Euclidean operator-norm tail bounds (`≤` and `<` forms) with prefactor
   `2 * card d` and sharp denominator `2 * ∑ i ∈ s, M_i ^ 2`, and empirical-average concentration
   over `Fin n` with exponent `-n * t ^ 2 / (2 * M ^ 2)`.
4. **Non-vacuity and sharpness witnesses on `Fin 2`**: a 24-sample non-diagonal Rademacher
   symmetric matrix ensemble on `Fin 2` achieving strictly positive tail probability and a
   nontrivial Hoeffding bound strictly below `1`, paired with a `Fin 2` counterexample showing
   that dropping the almost-sure operator-norm bound `‖W i ω‖ ≤ M` invalidates the inequality.

## Main declarations

* `Matrix.exp_smul_le_cosh_add_sinh_smul`, `Matrix.cfc_log_integral_exp_smul_sub_le`,
  `Matrix.integral_trace_exp_add_centered_le_real`
* `Matrix.integral_trace_exp_smul_centered_sum_le`
* `Matrix.matrix_hoeffding_lambdaMax_ge`, `Matrix.matrix_hoeffding_norm_ge`,
  `Matrix.matrix_hoeffding_norm_gt`, `Matrix.matrix_hoeffding_avg_norm_gt`
* `Matrix.matrix_hoeffding_witness_fin_two`,
  `Matrix.not_matrix_hoeffding_without_norm_bound_fin_two`
-/

public section

noncomputable section

open Finset MeasureTheory NormedSpace ProbabilityTheory Set
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Scalar Hoeffding CGF Inequalities (`private` Helpers) -/

section ScalarHelpers

private lemma scalar_exp_le_cosh_add_sinh_mul {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (τ : ℝ) :
    Real.exp (τ * x) ≤ Real.cosh τ + Real.sinh τ * x := by
  set p : ℝ := (1 + x) / 2
  set q : ℝ := (1 - x) / 2
  have hp : 0 ≤ p := by dsimp only [p]; linarith
  have hq : 0 ≤ q := by dsimp only [q]; linarith
  have hpq : p + q = 1 := by dsimp only [p, q]; ring
  have hconv := convexOn_exp.2 (mem_univ τ) (mem_univ (-τ)) hp hq hpq
  simp only [smul_eq_mul] at hconv
  have harg : p * τ + q * (-τ) = τ * x := by dsimp only [p, q]; ring
  rw [harg] at hconv
  have hrhs : p * Real.exp τ + q * Real.exp (-τ) = Real.cosh τ + Real.sinh τ * x := by
    rw [Real.cosh_eq, Real.sinh_eq]; dsimp only [p, q]; ring
  linarith

private lemma scalar_cosh_add_sinh_mul_pos {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (τ : ℝ) :
    0 < Real.cosh τ + Real.sinh τ * x := by
  set m₀ : ℝ := min (Real.exp τ) (Real.exp (-τ))
  have hm₀ : 0 < m₀ := lt_min (Real.exp_pos τ) (Real.exp_pos (-τ))
  have h1 : (1 + x) / 2 * m₀ ≤ (1 + x) / 2 * Real.exp τ :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
  have h2 : (1 - x) / 2 * m₀ ≤ (1 - x) / 2 * Real.exp (-τ) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
  have heq : Real.cosh τ + Real.sinh τ * x =
      (1 + x) / 2 * Real.exp τ + (1 - x) / 2 * Real.exp (-τ) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hsum : (1 + x) / 2 * m₀ + (1 - x) / 2 * m₀ = m₀ := by ring
  linarith

private lemma scalar_hoeffding_cgf_le_nonneg {m : ℝ} (hm1 : -1 ≤ m) (hm2 : m ≤ 1) {τ : ℝ}
    (hτ : 0 ≤ τ) : -τ * m + Real.log (Real.cosh τ + Real.sinh τ * m) ≤ τ ^ 2 / 2 := by
  let u : ℝ → ℝ := fun t ↦ Real.cosh t + Real.sinh t * m
  let du : ℝ → ℝ := fun t ↦ Real.sinh t + Real.cosh t * m
  let ψ : ℝ → ℝ := fun t ↦ (t + m) - du t / u t
  let φ : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - (-t * m + Real.log (u t))
  have hu_pos (t : ℝ) : 0 < u t := scalar_cosh_add_sinh_mul_pos hm1 hm2 t
  have hexp_neg (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    have hraw := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    have hval : Real.exp (-t) * -1 = -Real.exp (-t) := by ring
    exact hval ▸ hraw
  have hd_cosh (t : ℝ) : HasDerivAt Real.cosh (Real.sinh t) t := by
    rw [funext Real.cosh_eq, Real.sinh_eq]
    have hraw := ((Real.hasDerivAt_exp t).add (hexp_neg t)).div_const 2
    have hval : (Real.exp t + -Real.exp (-t)) / 2 = (Real.exp t - Real.exp (-t)) / 2 := by ring
    exact hval ▸ hraw
  have hd_sinh (t : ℝ) : HasDerivAt Real.sinh (Real.cosh t) t := by
    rw [funext Real.sinh_eq, Real.cosh_eq]
    have hraw := ((Real.hasDerivAt_exp t).sub (hexp_neg t)).div_const 2
    have hval : (Real.exp t - -Real.exp (-t)) / 2 = (Real.exp t + Real.exp (-t)) / 2 := by ring
    exact hval ▸ hraw
  have hdu (t : ℝ) : HasDerivAt u (du t) t := by
    have hraw := (hd_cosh t).add ((hd_sinh t).mul_const m)
    exact hraw
  have hddu (t : ℝ) : HasDerivAt du (u t) t := by
    have hraw := (hd_sinh t).add ((hd_cosh t).mul_const m)
    exact hraw
  have hdψ (t : ℝ) : HasDerivAt ψ (1 - (1 - m ^ 2) / (u t) ^ 2) t := by
    have hm_add : HasDerivAt (fun s : ℝ ↦ s + m) 1 t := by
      have hraw := (hasDerivAt_id t).add (hasDerivAt_const t m)
      exact (add_zero (1 : ℝ)) ▸ hraw
    have hq : HasDerivAt (fun s : ℝ ↦ du s / u s) ((1 - m ^ 2) / (u t) ^ 2) t := by
      have hraw := (hddu t).div (hdu t) (hu_pos t).ne'
      have hnum : (u t * u t - du t * du t) / (u t) ^ 2 = (1 - m ^ 2) / (u t) ^ 2 := by
        congr 1
        have hcs := Real.cosh_sq_sub_sinh_sq t
        dsimp only [u, du]
        nlinarith
      exact hnum ▸ hraw
    exact hm_add.sub hq
  have hψ_mono : Monotone ψ := by
    refine monotone_of_deriv_nonneg (fun t ↦ (hdψ t).differentiableAt) fun t ↦ ?_
    rw [(hdψ t).deriv, sub_nonneg, div_le_one (sq_pos_of_pos (hu_pos t))]
    have hcs := Real.cosh_sq_sub_sinh_sq t
    have hsq : 0 ≤ (Real.sinh t + m * Real.cosh t) ^ 2 := sq_nonneg _
    dsimp only [u]
    nlinarith
  have hψ0 : ψ 0 = 0 := by simp [ψ, u, du]
  have hdφ (t : ℝ) : HasDerivAt φ (ψ t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ -s * m) (-m) t := by
      have hraw := (hasDerivAt_id t).neg.mul_const m
      have hval : (-1 : ℝ) * m = -m := by ring
      exact hval ▸ hraw
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.log (u s)) (du t / u t) t :=
      (hdu t).log (hu_pos t).ne'
    have hraw := h1.sub (h2.add h3)
    have hval : t - (-m + du t / u t) = ψ t := by dsimp only [ψ]; ring
    exact hval ▸ hraw
  have hφ_mono : MonotoneOn φ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hdφ t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hdφ t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hdφ t).deriv]
    exact hψ0 ▸ hψ_mono ht.out.le
  have hge := hφ_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hτ) hτ
  have hφ0 : φ 0 = 0 := by simp [φ, u]
  rw [hφ0] at hge
  dsimp only [φ, u] at hge
  linarith

private lemma scalar_hoeffding_cgf_le {m : ℝ} (hm1 : -1 ≤ m) (hm2 : m ≤ 1) (τ : ℝ) :
    -τ * m + Real.log (Real.cosh τ + Real.sinh τ * m) ≤ τ ^ 2 / 2 := by
  rcases le_total 0 τ with hτ | hτ
  · exact scalar_hoeffding_cgf_le_nonneg hm1 hm2 hτ
  · have hneg := scalar_hoeffding_cgf_le_nonneg (m := -m) (by linarith) (by linarith)
      (neg_nonneg.mpr hτ)
    rw [Real.cosh_neg, Real.sinh_neg] at hneg
    have harg : Real.cosh τ + -Real.sinh τ * -m = Real.cosh τ + Real.sinh τ * m := by ring
    rw [harg] at hneg
    linarith [show (-τ) ^ 2 = τ ^ 2 by ring, show - -τ * -m = -τ * m by ring]

end ScalarHelpers

/-! ### 2. Hyperbolic Operator Chord Bound and Single-Step Centered Lieb MGF Bound -/

section CenteredLiebStep

private lemma isSymm_finsetSum_mh {d ι : Type*} {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  classical
  induction s using Finset.induction with
  | empty => exact isSymm_zero
  | @insert a s' ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self a s')).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma aemeasurable_finsetSum_mh {d ι Ω : Type*} [Finite d] [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ι → Ω → Matrix d d ℝ} (hZm : ∀ i, AEMeasurable (Z i) μ) (s : Finset ι) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, Z i ω) μ := by
  classical
  let _ : Fintype d := Fintype.ofFinite d
  induction s using Finset.induction with
  | empty => exact aemeasurable_const
  | @insert a s' ha ih => simp_rw [sum_insert ha]; exact (hZm a).add ih

private lemma continuous_trace_mh {d : Type*} [Fintype d] :
    Continuous (Matrix.trace : Matrix d d ℝ → ℝ) := by
  change Continuous fun M : Matrix d d ℝ ↦ ∑ i : d, M i i; fun_prop

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma cfc_real_exp_eq_exp_mh {A : Matrix d d ℝ} (hA : A.IsHermitian) :
    cfc Real.exp A = exp A := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  exact CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint

private lemma continuous_exp_real_mh : Continuous (exp : Matrix d d ℝ → Matrix d d ℝ) := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  exact NormedSpace.exp_continuous

private lemma exp_smul_one_eq_mh (c : ℝ) :
    exp (c • (1 : Matrix d d ℝ)) = Real.exp c • (1 : Matrix d d ℝ) := by
  have hc1 : (c • (1 : Matrix d d ℝ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_one]
  rw [← cfc_real_exp_eq_exp_mh hc1,
    show c • (1 : Matrix d d ℝ) = algebraMap ℝ (Matrix d d ℝ) c from
      (Algebra.algebraMap_eq_smul_one c).symm,
    cfc_algebraMap, Algebra.algebraMap_eq_smul_one]

private lemma trace_exp_add_smul_one_mh (H : Matrix d d ℝ) (c : ℝ) :
    (exp (H + c • (1 : Matrix d d ℝ))).trace = Real.exp c * (exp H).trace := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  have hcomm : Commute H (c • (1 : Matrix d d ℝ)) := (Commute.one_right H).smul_right c
  rw [NormedSpace.exp_add_of_commute hcomm, exp_smul_one_eq_mh, mul_smul_comm, mul_one,
    trace_smul, smul_eq_mul]

private lemma norm_exp_le_of_symm_mh {A : Matrix d d ℝ} (hA : A.IsSymm) {r : ℝ} (hAr : ‖A‖ ≤ r) :
    ‖exp A‖ ≤ Real.exp r := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  have hH := isHermitian_iff_isSymm.mpr hA
  rw [← cfc_real_exp_eq_exp_mh hH]
  refine norm_cfc_le (Real.exp_nonneg r) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((by
    rw [hH.l2_opNorm_eq_norm_eigenvalues]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i : _ ≤ ‖A‖).trans hAr))

private lemma mem_spectrum_mem_Icc_of_norm_le_one_mh {A : Matrix d d ℝ} (hA : A.IsHermitian)
    (hAb : ‖A‖ ≤ 1) {x : ℝ} (hx : x ∈ spectrum ℝ A) : -1 ≤ x ∧ x ≤ 1 := by
  rw [hA.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
  refine abs_le.mp ((? _ : |hA.eigenvalues i| ≤ ‖A‖).trans hAb)
  rw [hA.l2_opNorm_eq_norm_eigenvalues]
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm hA.eigenvalues i

private lemma isSymm_integral_mh {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Matrix d d ℝ} (hf_int : Integrable f μ) (hf_symm : ∀ᵐ ω ∂μ, (f ω).IsSymm) :
    (∫ ω, f ω ∂μ).IsSymm := by
  let T : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
    { toFun := transpose, map_add' := transpose_add, map_smul' := transpose_smul }
  have hT : (∫ ω, f ω ∂μ)ᵀ = ∫ ω, (f ω)ᵀ ∂μ := (T.integral_comp_comm hf_int).symm
  change (∫ ω, f ω ∂μ)ᵀ = ∫ ω, f ω ∂μ; rw [hT]; exact integral_congr_ae hf_symm

private lemma integral_mono_loewner_ae_mh {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → Matrix d d ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : ∀ᵐ ω ∂μ, f ω ≤ g ω) : ∫ ω, f ω ∂μ ≤ ∫ ω, g ω ∂μ := by
  rw [Matrix.le_iff, ← integral_sub hg hf]
  have hpsd : ∀ᵐ ω ∂μ, (g ω - f ω).PosSemidef := by
    filter_upwards [hfg] with ω hω; exact Matrix.le_iff.mp hω
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr (isSymm_integral_mh
    (hg.sub hf) (by filter_upwards [hpsd] with ω hω; exact isHermitian_iff_isSymm.mp hω.1)))
    fun v ↦ ?_
  let L : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ star v ⬝ᵥ M *ᵥ v
      map_add' := fun M N ↦ by simp [add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [smul_mulVec, dotProduct_smul] }
  have hL : star v ⬝ᵥ (∫ ω, (g ω - f ω) ∂μ) *ᵥ v = ∫ ω, (star v ⬝ᵥ (g ω - f ω) *ᵥ v) ∂μ :=
    (L.integral_comp_comm (hg.sub hf)).symm
  rw [hL]
  exact integral_nonneg_of_ae (by
    filter_upwards [hpsd] with ω hω; exact hω.re_dotProduct_nonneg v)

private lemma trace_exp_smul_eq_sum_mh {A : Matrix d d ℝ} (hA : A.IsHermitian) (θ : ℝ) :
    (exp (θ • A)).trace = ∑ i : d, Real.exp (θ * hA.eigenvalues i) := by
  have hθA : (θ • A).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]
  rw [← cfc_real_exp_eq_exp_mh hθA,
    ← cfc_comp_smul θ Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint, hA.trace_cfc]
  rfl

/-- **Symmetric hyperbolic operator chord bound**: for every real symmetric matrix `A` with
Euclidean operator norm `‖A‖ ≤ 1` and every real parameter `τ : ℝ`,
`exp (τ • A) ≤ cosh τ • 1 + sinh τ • A` in the Loewner order. -/
theorem exp_smul_le_cosh_add_sinh_smul {A : Matrix d d ℝ} (hA : A.IsSymm) (hAb : ‖A‖ ≤ 1)
    (τ : ℝ) : exp (τ • A) ≤ Real.cosh τ • (1 : Matrix d d ℝ) + Real.sinh τ • A := by
  have hH := isHermitian_iff_isSymm.mpr hA
  have hfin := A.finite_real_spectrum
  have hτH : (τ • A).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, hH.eq]
  rw [← cfc_real_exp_eq_exp_mh hτH,
    ← cfc_comp_smul τ Real.exp A Real.continuous_exp.continuousOn hH.isSelfAdjoint,
    show Real.cosh τ • (1 : Matrix d d ℝ) + Real.sinh τ • A =
      cfc (fun x : ℝ ↦ Real.cosh τ + Real.sinh τ * x) A by
      rw [cfc_add A (fun _ : ℝ ↦ Real.cosh τ) (fun x : ℝ ↦ Real.sinh τ * x)
        (hfin.continuousOn _) (hfin.continuousOn _),
        cfc_const (Real.cosh τ) A hH.isSelfAdjoint, Algebra.algebraMap_eq_smul_one,
        cfc_const_mul (Real.sinh τ) _ A (hfin.continuousOn _),
        cfc_id' ℝ A hH.isSelfAdjoint]]
  refine cfc_mono (fun x hx ↦ ?_) (hfin.continuousOn _) (hfin.continuousOn _)
  obtain ⟨hx1, hx2⟩ := mem_spectrum_mem_Icc_of_norm_le_one_mh hH hAb hx
  exact scalar_exp_le_cosh_add_sinh_mul hx1 hx2 τ

private lemma cfc_log_cosh_add_sinh_sub_smul_le_mh {A : Matrix d d ℝ} (hA : A.IsSymm)
    (hAb : ‖A‖ ≤ 1) (τ : ℝ) :
    cfc Real.log (Real.cosh τ • (1 : Matrix d d ℝ) + Real.sinh τ • A) - τ • A ≤
      (τ ^ 2 / 2) • (1 : Matrix d d ℝ) := by
  have hH := isHermitian_iff_isSymm.mpr hA
  have hfin := A.finite_real_spectrum
  set g : ℝ → ℝ := fun x ↦ Real.cosh τ + Real.sinh τ * x
  have hg_eq : Real.cosh τ • (1 : Matrix d d ℝ) + Real.sinh τ • A = cfc g A := by
    dsimp only [g]
    rw [cfc_add A (fun _ : ℝ ↦ Real.cosh τ) (fun x : ℝ ↦ Real.sinh τ * x)
      (hfin.continuousOn _) (hfin.continuousOn _),
      cfc_const (Real.cosh τ) A hH.isSelfAdjoint, Algebra.algebraMap_eq_smul_one,
      cfc_const_mul (Real.sinh τ) _ A (hfin.continuousOn _),
      cfc_id' ℝ A hH.isSelfAdjoint]
  have hlhs : cfc Real.log (Real.cosh τ • (1 : Matrix d d ℝ) + Real.sinh τ • A) - τ • A =
      cfc (fun x : ℝ ↦ Real.log (g x) - τ * x) A := by
    rw [hg_eq, ← cfc_comp' Real.log g A ((hfin.image g).continuousOn _) (hfin.continuousOn _)
      hH.isSelfAdjoint,
      show τ • A = cfc (fun x : ℝ ↦ τ * x) A by
        rw [cfc_const_mul τ _ A (hfin.continuousOn _), cfc_id' ℝ A hH.isSelfAdjoint],
      ← cfc_sub _ _ A (hfin.continuousOn _) (hfin.continuousOn _)]
  have hrhs : (τ ^ 2 / 2) • (1 : Matrix d d ℝ) = cfc (fun _ : ℝ ↦ τ ^ 2 / 2) A := by
    rw [cfc_const (τ ^ 2 / 2) A hH.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  rw [hlhs, hrhs]
  refine cfc_mono (fun x hx ↦ ?_) (hfin.continuousOn _) (hfin.continuousOn _)
  obtain ⟨hx1, hx2⟩ := mem_spectrum_mem_Icc_of_norm_le_one_mh hH hAb hx
  have hcgf := scalar_hoeffding_cgf_le hx1 hx2 τ
  dsimp only [g]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Sharp Loewner cumulant-generating-function bound for a bounded symmetric random matrix**:
if `W` is almost everywhere measurable, symmetric, and bounded in Euclidean operator norm by
`M` (`0 ≤ M`), then for every real parameter `θ : ℝ`,
`cfc Real.log (∫ ω, exp (θ • W ω) ∂μ) - θ • ∫ ω, W ω ∂μ ≤ (θ ^ 2 * M ^ 2 / 2) • 1`. -/
theorem cfc_log_integral_exp_smul_sub_le {W : Ω → Matrix d d ℝ} (hWm : AEMeasurable W μ)
    (hWs : ∀ᵐ ω ∂μ, (W ω).IsSymm) {M : ℝ} (hM : 0 ≤ M) (hWb : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ M) (θ : ℝ) :
    cfc Real.log (∫ ω, exp (θ • W ω) ∂μ) - θ • ∫ ω, W ω ∂μ ≤
      (θ ^ 2 * M ^ 2 / 2) • (1 : Matrix d d ℝ) := by
  rcases hM.eq_or_lt with rfl | hMpos
  · have hW0 : W =ᵐ[μ] 0 := by
      filter_upwards [hWb] with ω hω
      exact norm_le_zero_iff.mp hω
    have hint0 : ∫ ω, W ω ∂μ = 0 := by
      rw [integral_congr_ae hW0]; simp
    have hexp1 : ∫ ω, exp (θ • W ω) ∂μ = 1 := by
      have hae : (fun ω ↦ exp (θ • W ω)) =ᵐ[μ] fun _ ↦ (1 : Matrix d d ℝ) := by
        filter_upwards [hW0] with ω hω
        simp [hω]
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    have hlog1 : cfc Real.log (1 : Matrix d d ℝ) = 0 := by
      rw [show (1 : Matrix d d ℝ) = algebraMap ℝ (Matrix d d ℝ) 1 from (map_one _).symm,
        cfc_algebraMap, Real.log_one, map_zero]
    simp [hint0, hexp1, hlog1]
  · set U : Ω → Matrix d d ℝ := fun ω ↦ M⁻¹ • W ω
    set τ : ℝ := θ * M
    have hUm : AEMeasurable U μ := hWm.const_smul M⁻¹
    have hUs : ∀ᵐ ω ∂μ, (U ω).IsSymm := by
      filter_upwards [hWs] with ω hω; exact hω.smul M⁻¹
    have hUb : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ 1 := by
      filter_upwards [hWb] with ω hω
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hMpos.le)]
      exact (inv_mul_le_iff₀ hMpos).mpr (by linarith)
    have hUint : Integrable U μ := Integrable.of_bound hUm.aestronglyMeasurable 1 hUb
    set M₀ : Matrix d d ℝ := ∫ ω, U ω ∂μ
    have hM₀s : M₀.IsSymm := isSymm_integral_mh hUint hUs
    have hM₀b : ‖M₀‖ ≤ 1 := by
      calc ‖∫ ω, U ω ∂μ‖
          ≤ ∫ ω, ‖U ω‖ ∂μ := norm_integral_le_integral_norm U
        _ ≤ ∫ _ : Ω, (1 : ℝ) ∂μ := integral_mono_ae hUint.norm (integrable_const 1) hUb
        _ = 1 := by simp [probReal_univ]
    have hτU_eq (ω : Ω) : θ • W ω = τ • U ω := by
      simp only [U, τ, smul_smul]; congr 1; field_simp [hMpos.ne']
    have hτM₀_eq : θ • ∫ ω, W ω ∂μ = τ • M₀ := by
      simp only [M₀, U, τ, integral_smul, smul_smul]; congr 1; field_simp [hMpos.ne']
    have hτm : AEMeasurable (fun ω ↦ τ • U ω) μ := hUm.const_smul τ
    have hτs : ∀ᵐ ω ∂μ, (τ • U ω).IsSymm := by
      filter_upwards [hUs] with ω hω; exact hω.smul τ
    have hτb : ∀ᵐ ω ∂μ, ‖τ • U ω‖ ≤ |τ| := by
      filter_upwards [hUb] with ω hω
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hω (abs_nonneg τ)).trans_eq (mul_one |τ|)
    have hexp_int : Integrable (fun ω ↦ exp (τ • U ω)) μ := Integrable.of_bound
      ((continuous_exp_real_mh (d := d)).measurable.comp_aemeasurable hτm).aestronglyMeasurable
      (Real.exp |τ|) (by
        filter_upwards [hτs, hτb] with ω hs hb; exact norm_exp_le_of_symm_mh hs hb)
    have h1_int : Integrable (fun _ : Ω ↦ Real.cosh τ • (1 : Matrix d d ℝ)) μ :=
      integrable_const _
    have h2_int : Integrable (fun ω ↦ Real.sinh τ • U ω) μ := hUint.smul (Real.sinh τ)
    have hrhs_int :
        Integrable (fun ω ↦ Real.cosh τ • (1 : Matrix d d ℝ) + Real.sinh τ • U ω) μ :=
      h1_int.add h2_int
    have hint_le : ∫ ω, exp (τ • U ω) ∂μ ≤
        Real.cosh τ • (1 : Matrix d d ℝ) + Real.sinh τ • M₀ :=
      (integral_mono_loewner_ae_mh hexp_int hrhs_int (by
        filter_upwards [hUs, hUb] with ω hs hb
        exact exp_smul_le_cosh_add_sinh_smul hs hb τ)).trans_eq (by
        rw [integral_add h1_int h2_int, integral_const, probReal_univ, one_smul, integral_smul])
    have hlog_le : cfc Real.log (∫ ω, exp (τ • U ω) ∂μ) ≤
        cfc Real.log (Real.cosh τ • (1 : Matrix d d ℝ) + Real.sinh τ • M₀) :=
      cfc_log_le_cfc_log_of_le (posDef_integral_exp_real hτm hτs hτb) hint_le
    simp_rw [hτU_eq]
    rw [hτM₀_eq, show θ ^ 2 * M ^ 2 / 2 = τ ^ 2 / 2 by dsimp only [τ]; ring]
    exact (sub_le_sub_right hlog_le (τ • M₀)).trans
      (cfc_log_cosh_add_sinh_sub_smul_le_mh hM₀s hM₀b τ)

/-- **Single-step centered Lieb concavity Hoeffding bound**: for every deterministic symmetric
matrix `H`, almost-everywhere measurable symmetric random matrix `W` with `‖W ω‖ ≤ M` (`0 ≤ M`),
and real tilt `θ : ℝ`,
`∫ ω, (exp (H + θ • (W ω - ∫ W))).trace ∂μ ≤ exp (θ ^ 2 * M ^ 2 / 2) * (exp H).trace`. -/
theorem integral_trace_exp_add_centered_le_real {H : Matrix d d ℝ} (hH : H.IsSymm)
    {W : Ω → Matrix d d ℝ} (hWm : AEMeasurable W μ) (hWs : ∀ᵐ ω ∂μ, (W ω).IsSymm)
    {M : ℝ} (hM : 0 ≤ M) (hWb : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ M) (θ : ℝ) :
    ∫ ω, (exp (H + θ • (W ω - ∫ ω', W ω' ∂μ))).trace ∂μ ≤
      Real.exp (θ ^ 2 * M ^ 2 / 2) * (exp H).trace := by
  have hWint : Integrable W μ := Integrable.of_bound hWm.aestronglyMeasurable M hWb
  set E : Matrix d d ℝ := ∫ ω', W ω' ∂μ
  have hEs : E.IsSymm := isSymm_integral_mh hWint hWs
  have hH' : (H - θ • E).IsSymm := hH.sub (hEs.smul θ)
  have hθm : AEMeasurable (fun ω ↦ θ • W ω) μ := hWm.const_smul θ
  have hθs : ∀ᵐ ω ∂μ, (θ • W ω).IsSymm := by
    filter_upwards [hWs] with ω hω; exact hω.smul θ
  have hθb : ∀ᵐ ω ∂μ, ‖θ • W ω‖ ≤ |θ| * M := by
    filter_upwards [hWb] with ω hω
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hω (abs_nonneg θ)
  have hrew : (fun ω ↦ (exp (H + θ • (W ω - E))).trace) =
      fun ω ↦ (exp ((H - θ • E) + θ • W ω)).trace := by
    ext ω; congr 2; rw [smul_sub]; abel
  rw [hrew]
  have hlieb := integral_trace_exp_add_le_real hH' hθm hθs hθb
  have harg_eq : (H - θ • E) + cfc Real.log (∫ ω, exp (θ • W ω) ∂μ) =
      H + (cfc Real.log (∫ ω, exp (θ • W ω) ∂μ) - θ • E) := by abel
  rw [harg_eq] at hlieb
  have hlogs : (cfc Real.log (∫ ω, exp (θ • W ω) ∂μ)).IsSymm :=
    isHermitian_iff_isSymm.mp (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))
  have hloew : H + (cfc Real.log (∫ ω, exp (θ • W ω) ∂μ) - θ • E) ≤
      H + (θ ^ 2 * M ^ 2 / 2) • (1 : Matrix d d ℝ) :=
    add_le_add le_rfl (cfc_log_integral_exp_smul_sub_le hWm hWs hM hWb θ)
  exact hlieb.trans ((trace_exp_le_of_le_real (hH.add (hlogs.sub (hEs.smul θ))) hloew).trans_eq
    (trace_exp_add_smul_one_mh H _))

end CenteredLiebStep

/-! ### 3. Iterated Independent-Sum Centered Trace-MGF Bound -/

section SumMGF

variable {d ι Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- **Sharp Matrix Hoeffding trace-exponential MGF bound**: for mutually independent, almost
everywhere measurable symmetric random matrices `W i` (`i ∈ s`) with `‖W i ω‖ ≤ M i` (`0 ≤ M i`),
`∫ ω, (exp (θ • ∑ i ∈ s, (W i ω - ∫ W i))).trace ∂μ ≤ card d * exp ((θ ^ 2 / 2) * ∑ M_i ^ 2)`. -/
theorem integral_trace_exp_smul_centered_sum_le {W : ι → Ω → Matrix d d ℝ}
    (hW_ind : iIndepFun W μ) (hW_meas : ∀ i, AEMeasurable (W i) μ) {s : Finset ι}
    (hW_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (W i ω).IsSymm) {M : ι → ℝ}
    (hM : ∀ i ∈ s, 0 ≤ M i) (hW_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ M i) (θ : ℝ) :
    ∫ ω, (exp (θ • ∑ i ∈ s, (W i ω - ∫ ω', W i ω' ∂μ))).trace ∂μ ≤
      (Fintype.card d : ℝ) * Real.exp ((θ ^ 2 / 2) * ∑ i ∈ s, (M i) ^ 2) := by
  set Z : ι → Ω → Matrix d d ℝ := fun i ω ↦ θ • W i ω
  set H : Matrix d d ℝ := -∑ i ∈ s, θ • ∫ ω', W i ω' ∂μ
  set b : ℝ := ∑ i ∈ s, |θ| * M i
  have hZ_ind : iIndepFun Z μ := hW_ind.comp (fun _ A ↦ θ • A) (fun _ ↦ measurable_const_smul θ)
  have hZ_m (i : ι) : AEMeasurable (Z i) μ := (hW_meas i).const_smul θ
  have hZ_s (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, (Z i ω).IsSymm := by
    filter_upwards [hW_symm i hi] with ω hω; exact hω.smul θ
  have hZ_b (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b := by
    filter_upwards [hW_bdd i hi] with ω hω
    dsimp only [Z, b]
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hω (abs_nonneg θ)).trans
      (single_le_sum (fun j hj ↦ mul_nonneg (abs_nonneg θ) (hM j hj)) hi)
  have hEs (i : ι) (hi : i ∈ s) : (∫ ω', W i ω' ∂μ).IsSymm :=
    isSymm_integral_mh (Integrable.of_bound (hW_meas i).aestronglyMeasurable (M i) (hW_bdd i hi))
      (hW_symm i hi)
  have hH : H.IsSymm := (isSymm_finsetSum_mh fun i hi ↦ (hEs i hi).smul θ).neg
  have hmaster := integral_trace_exp_add_sum_le hZ_ind hZ_m hZ_s hZ_b hH
  have hlhs_eq : (fun ω ↦ (exp (θ • ∑ i ∈ s, (W i ω - ∫ ω', W i ω' ∂μ))).trace) =
      fun ω ↦ (exp (H + ∑ i ∈ s, Z i ω)).trace := by
    ext ω; congr 2
    simp only [H, Z, smul_sum, smul_sub, sum_sub_distrib]
    abel
  rw [hlhs_eq]
  have hrhs_arg : H + ∑ i ∈ s, cfc Real.log (∫ ω, exp (Z i ω) ∂μ) =
      ∑ i ∈ s, (cfc Real.log (∫ ω, exp (θ • W i ω) ∂μ) - θ • ∫ ω', W i ω' ∂μ) := by
    simp only [H, Z, sum_sub_distrib]
    abel
  rw [hrhs_arg] at hmaster
  have hsum_symm :
      (∑ i ∈ s, (cfc Real.log (∫ ω, exp (θ • W i ω) ∂μ) - θ • ∫ ω', W i ω' ∂μ)).IsSymm :=
    isSymm_finsetSum_mh fun i hi ↦
      (isHermitian_iff_isSymm.mp (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))).sub
        ((hEs i hi).smul θ)
  have hsum_le : ∑ i ∈ s, (cfc Real.log (∫ ω, exp (θ • W i ω) ∂μ) - θ • ∫ ω', W i ω' ∂μ) ≤
      ((θ ^ 2 / 2) * ∑ i ∈ s, (M i) ^ 2) • (1 : Matrix d d ℝ) := by
    calc ∑ i ∈ s, (cfc Real.log (∫ ω, exp (θ • W i ω) ∂μ) - θ • ∫ ω', W i ω' ∂μ)
        ≤ ∑ i ∈ s, (θ ^ 2 * (M i) ^ 2 / 2) • (1 : Matrix d d ℝ) :=
          sum_le_sum fun i hi ↦ cfc_log_integral_exp_smul_sub_le (hW_meas i) (hW_symm i hi)
            (hM i hi) (hW_bdd i hi) θ
      _ = (∑ i ∈ s, (θ ^ 2 * (M i) ^ 2 / 2)) • (1 : Matrix d d ℝ) := (sum_smul).symm
      _ = ((θ ^ 2 / 2) * ∑ i ∈ s, (M i) ^ 2) • (1 : Matrix d d ℝ) := by
          congr 1
          rw [mul_sum]
          exact sum_congr rfl fun i _ ↦ by ring
  have htr_one : (exp (((θ ^ 2 / 2) * ∑ i ∈ s, (M i) ^ 2) • (1 : Matrix d d ℝ))).trace =
      (Fintype.card d : ℝ) * Real.exp ((θ ^ 2 / 2) * ∑ i ∈ s, (M i) ^ 2) := by
    simpa only [zero_add, NormedSpace.exp_zero, trace_one, mul_comm] using
      trace_exp_add_smul_one_mh (0 : Matrix d d ℝ) ((θ ^ 2 / 2) * ∑ i ∈ s, (M i) ^ 2)
  exact hmaster.trans ((trace_exp_le_of_le_real hsum_symm hsum_le).trans_eq htr_one)

end SumMGF

/-! ### 4. Sharp Matrix Hoeffding Tail Inequalities -/

section TailBounds

variable {d ι Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

private lemma integrable_trace_exp_smul_centered_sum_mh {W : ι → Ω → Matrix d d ℝ}
    (hW_meas : ∀ i, AEMeasurable (W i) μ) {s : Finset ι}
    (hW_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (W i ω).IsSymm) {M : ι → ℝ}
    (hW_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ M i) (θ : ℝ) :
    Integrable (fun ω ↦ (exp (θ • ∑ i ∈ s, (W i ω - ∫ ω', W i ω' ∂μ))).trace) μ := by
  have hY_meas : AEMeasurable (fun ω ↦ ∑ i ∈ s, (W i ω - ∫ ω', W i ω' ∂μ)) μ :=
    aemeasurable_finsetSum_mh (fun i ↦ (hW_meas i).sub_const _) s
  have hc : Continuous fun A : Matrix d d ℝ ↦ (exp (θ • A)).trace :=
    (continuous_trace_mh (d := d)).comp
      ((continuous_exp_real_mh (d := d)).comp (continuous_const_smul θ))
  set B : ℝ := ∑ i ∈ s, 2 * M i
  refine Integrable.of_bound (hc.measurable.comp_aemeasurable hY_meas).aestronglyMeasurable
    ((Fintype.card d : ℝ) * Real.exp (|θ| * B)) ?_
  have hEs (i : ι) (hi : i ∈ s) : (∫ ω', W i ω' ∂μ).IsSymm :=
    isSymm_integral_mh (Integrable.of_bound (hW_meas i).aestronglyMeasurable (M i) (hW_bdd i hi))
      (hW_symm i hi)
  have hEb (i : ι) (hi : i ∈ s) : ‖∫ ω', W i ω' ∂μ‖ ≤ M i := by
    have hint : Integrable (W i) μ :=
      Integrable.of_bound (hW_meas i).aestronglyMeasurable (M i) (hW_bdd i hi)
    calc ‖∫ ω', W i ω' ∂μ‖
        ≤ ∫ ω', ‖W i ω'‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Ω, M i ∂μ := integral_mono_ae hint.norm (integrable_const _) (hW_bdd i hi)
      _ = M i := by simp [probReal_univ]
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr hW_symm,
    (ae_ball_iff s.countable_toSet).mpr hW_bdd] with ω hsym hbdd
  have hYs : (θ • ∑ i ∈ s, (W i ω - ∫ ω', W i ω' ∂μ)).IsSymm :=
    (isSymm_finsetSum_mh fun i hi ↦ (hsym i hi).sub (hEs i hi)).smul θ
  have hYb : ‖θ • ∑ i ∈ s, (W i ω - ∫ ω', W i ω' ∂μ)‖ ≤ |θ| * B := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg θ)
    calc ‖∑ i ∈ s, (W i ω - ∫ ω', W i ω' ∂μ)‖
        ≤ ∑ i ∈ s, ‖W i ω - ∫ ω', W i ω' ∂μ‖ := norm_sum_le s _
      _ ≤ ∑ i ∈ s, 2 * M i := sum_le_sum fun i hi ↦ by
          have := norm_sub_le (W i ω) (∫ ω', W i ω' ∂μ)
          linarith [hbdd i hi, hEb i hi]
  exact (norm_trace_le_card_mul_l2_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_exp_le_of_symm_mh hYs hYb) (Nat.cast_nonneg _))

private lemma exp_mul_le_trace_exp_of_lambdaMax_ge_mh [Nonempty d] {A : Matrix d d ℝ}
    (hA : A.IsHermitian) {θ t : ℝ} (hθ : 0 ≤ θ) (ht : t ≤ A.lambdaMax) :
    Real.exp (θ * t) ≤ (exp (θ • A)).trace := by
  obtain ⟨i₀, hi₀⟩ := hA.exists_eigenvalues_eq_lambdaMax
  rw [trace_exp_smul_eq_sum_mh hA θ]
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hi₀ ▸ ht) hθ)).trans
    (single_le_sum (f := fun i : d ↦ Real.exp (θ * hA.eigenvalues i))
      (fun i _ ↦ (Real.exp_pos _).le) (mem_univ i₀))

/-- **Sharp one-sided Matrix Hoeffding inequality for `lambdaMax`**: on nonempty `d`, for mutually
independent, almost everywhere measurable symmetric random matrices `W i` (`i ∈ s`) satisfying
`‖W i ω‖ ≤ M i` almost surely (`0 ≤ M i`, `0 < ∑ i ∈ s, (M i) ^ 2`) and every `t ≥ 0`,
`μ.real {ω | t ≤ (∑ i ∈ s, (W i ω - ∫ W i)).lambdaMax} ≤
  card d * exp (-t ^ 2 / (2 * ∑ i ∈ s, (M i) ^ 2))`. -/
theorem matrix_hoeffding_lambdaMax_ge [Nonempty d] {W : ι → Ω → Matrix d d ℝ}
    (hW_ind : iIndepFun W μ) (hW_meas : ∀ i, AEMeasurable (W i) μ) {s : Finset ι}
    (hW_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (W i ω).IsSymm) {M : ι → ℝ}
    (hM : ∀ i ∈ s, 0 ≤ M i) (hW_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ M i)
    (hv : 0 < ∑ i ∈ s, (M i) ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ (∑ i ∈ s, (W i ω - ∫ ω', W i ω' ∂μ)).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-t ^ 2 / (2 * ∑ i ∈ s, (M i) ^ 2)) := by
  set v : ℝ := ∑ i ∈ s, (M i) ^ 2
  set θ : ℝ := t / v
  have hθ : 0 ≤ θ := div_nonneg ht hv.le
  set Y : Ω → Matrix d d ℝ := fun ω ↦ ∑ i ∈ s, (W i ω - ∫ ω', W i ω' ∂μ)
  set f : Ω → ℝ := fun ω ↦ (exp (θ • Y ω)).trace
  have hEs (i : ι) (hi : i ∈ s) : (∫ ω', W i ω' ∂μ).IsSymm :=
    isSymm_integral_mh (Integrable.of_bound (hW_meas i).aestronglyMeasurable (M i) (hW_bdd i hi))
      (hW_symm i hi)
  have hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm := by
    filter_upwards [(ae_ball_iff s.countable_toSet).mpr hW_symm] with ω hω
    exact isSymm_finsetSum_mh fun i hi ↦ (hω i hi).sub (hEs i hi)
  have hsub : {ω | t ≤ (Y ω).lambdaMax} ⊆
      {ω | Real.exp (θ * t) ≤ f ω} ∪ {ω | ¬ (Y ω).IsSymm} := fun ω hω ↦
    if hsy : (Y ω).IsSymm then
      Or.inl (exp_mul_le_trace_exp_of_lambdaMax_ge_mh (isHermitian_iff_isSymm.mpr hsy) hθ hω)
    else Or.inr hsy
  have hnull : μ.real {ω | ¬ (Y ω).IsSymm} = 0 := by simp [Measure.real, ae_iff.mp hYs]
  have hmeas_le : μ.real {ω | t ≤ (Y ω).lambdaMax} ≤ μ.real {ω | Real.exp (θ * t) ≤ f ω} := by
    calc μ.real {ω | t ≤ (Y ω).lambdaMax}
        ≤ μ.real ({ω | Real.exp (θ * t) ≤ f ω} ∪ {ω | ¬ (Y ω).IsSymm}) := measureReal_mono hsub
      _ ≤ μ.real {ω | Real.exp (θ * t) ≤ f ω} + μ.real {ω | ¬ (Y ω).IsSymm} :=
          measureReal_union_le _ _
      _ = μ.real {ω | Real.exp (θ * t) ≤ f ω} := by rw [hnull, add_zero]
  have hmarkov : Real.exp (θ * t) * μ.real {ω | t ≤ (Y ω).lambdaMax} ≤ ∫ ω, f ω ∂μ :=
    (mul_le_mul_of_nonneg_left hmeas_le (Real.exp_pos _).le).trans
      (mul_meas_ge_le_integral_of_nonneg (by
        filter_upwards [hYs] with ω hω
        change 0 ≤ (exp (θ • Y ω)).trace
        rw [trace_exp_smul_eq_sum_mh (isHermitian_iff_isSymm.mpr hω) θ]
        exact sum_nonneg fun i _ ↦ (Real.exp_pos _).le)
        (integrable_trace_exp_smul_centered_sum_mh hW_meas hW_symm hW_bdd θ) (Real.exp (θ * t)))
  have hmgf := integral_trace_exp_smul_centered_sum_le hW_ind hW_meas hW_symm hM hW_bdd θ
  have hdiv := (le_div_iff₀' (Real.exp_pos (θ * t))).mpr (hmarkov.trans hmgf)
  refine hdiv.trans_eq ?_
  rw [mul_div_assoc, ← Real.exp_sub]
  congr 2
  dsimp only [θ, v]
  field_simp [hv.ne']
  ring

/-- **Sharp two-sided Matrix Hoeffding inequality (`≤` operator-norm tail)**: on nonempty `d`, for
mutually independent, almost everywhere measurable symmetric random matrices `W i` (`i ∈ s`)
satisfying `‖W i ω‖ ≤ M i` almost surely (`0 ≤ M i`, `0 < ∑ i ∈ s, (M i) ^ 2`) and `t ≥ 0`,
`μ.real {ω | t ≤ ‖∑ i ∈ s, (W i ω - ∫ W i)‖} ≤
  2 * card d * exp (-t ^ 2 / (2 * ∑ i ∈ s, (M i) ^ 2))`. -/
theorem matrix_hoeffding_norm_ge [Nonempty d] {W : ι → Ω → Matrix d d ℝ}
    (hW_ind : iIndepFun W μ) (hW_meas : ∀ i, AEMeasurable (W i) μ) {s : Finset ι}
    (hW_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (W i ω).IsSymm) {M : ι → ℝ}
    (hM : ∀ i ∈ s, 0 ≤ M i) (hW_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ M i)
    (hv : 0 < ∑ i ∈ s, (M i) ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, (W i ω - ∫ ω', W i ω' ∂μ)‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-t ^ 2 / (2 * ∑ i ∈ s, (M i) ^ 2)) := by
  set Y : Ω → Matrix d d ℝ := fun ω ↦ ∑ i ∈ s, (W i ω - ∫ ω', W i ω' ∂μ)
  have hup := matrix_hoeffding_lambdaMax_ge hW_ind hW_meas hW_symm hM hW_bdd hv ht
  set Wn : ι → Ω → Matrix d d ℝ := fun i ω ↦ -W i ω
  have hWn_ind : iIndepFun Wn μ := hW_ind.comp (fun _ A ↦ -A) (fun _ ↦ measurable_neg)
  have hWn_m (i : ι) : AEMeasurable (Wn i) μ := (hW_meas i).neg
  have hWn_s (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, (Wn i ω).IsSymm := by
    filter_upwards [hW_symm i hi] with ω hω; exact hω.neg
  have hWn_b (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, ‖Wn i ω‖ ≤ M i := by
    filter_upwards [hW_bdd i hi] with ω hω; simpa only [Wn, norm_neg] using hω
  have hlo := matrix_hoeffding_lambdaMax_ge hWn_ind hWn_m hWn_s hM hWn_b hv ht
  have hlo_eq (ω : Ω) : ∑ i ∈ s, (Wn i ω - ∫ ω', Wn i ω' ∂μ) = -Y ω := by
    dsimp only [Wn, Y]
    rw [← sum_neg_distrib]
    refine sum_congr (rfl : s = s) fun i _ ↦ ?_
    rw [integral_neg]
    abel
  simp_rw [hlo_eq] at hlo
  have hEs (i : ι) (hi : i ∈ s) : (∫ ω', W i ω' ∂μ).IsSymm :=
    isSymm_integral_mh (Integrable.of_bound (hW_meas i).aestronglyMeasurable (M i) (hW_bdd i hi))
      (hW_symm i hi)
  have hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm := by
    filter_upwards [(ae_ball_iff s.countable_toSet).mpr hW_symm] with ω hω
    exact isSymm_finsetSum_mh fun i hi ↦ (hω i hi).sub (hEs i hi)
  set E₁ : Set Ω := {ω | t ≤ (Y ω).lambdaMax}
  set E₂ : Set Ω := {ω | t ≤ (-Y ω).lambdaMax}
  have hsub : {ω | t ≤ ‖Y ω‖} ⊆ (E₁ ∪ E₂) ∪ {ω | ¬ (Y ω).IsSymm} := by
    intro ω hω
    by_cases hsy : (Y ω).IsSymm
    · left
      rw [mem_ofPred_eq, hsy.l2_opNorm_eq_max_lambdaMax, le_max_iff] at hω
      exact hω
    · exact Or.inr hsy
  have hnull : μ.real {ω | ¬ (Y ω).IsSymm} = 0 := by simp [Measure.real, ae_iff.mp hYs]
  have hunion : μ.real {ω | t ≤ ‖Y ω‖} ≤ μ.real E₁ + μ.real E₂ := by
    calc μ.real {ω | t ≤ ‖Y ω‖}
        ≤ μ.real ((E₁ ∪ E₂) ∪ {ω | ¬ (Y ω).IsSymm}) := measureReal_mono hsub
      _ ≤ μ.real (E₁ ∪ E₂) + μ.real {ω | ¬ (Y ω).IsSymm} := measureReal_union_le _ _
      _ = μ.real (E₁ ∪ E₂) := by rw [hnull, add_zero]
      _ ≤ μ.real E₁ + μ.real E₂ := measureReal_union_le _ _
  linarith

/-- **Sharp two-sided Matrix Hoeffding inequality (`<` operator-norm tail)**: for any finite index
type `d` (empty or nonempty), mutually independent, almost everywhere measurable symmetric random
matrices `W i` (`i ∈ s`) with `‖W i ω‖ ≤ M i` almost surely (`0 ≤ M i`), and every `t ≥ 0`,
`μ.real {ω | t < ‖∑ i ∈ s, (W i ω - ∫ W i)‖} ≤
  2 * card d * exp (-t ^ 2 / (2 * ∑ i ∈ s, (M i) ^ 2))`. -/
theorem matrix_hoeffding_norm_gt {W : ι → Ω → Matrix d d ℝ}
    (hW_ind : iIndepFun W μ) (hW_meas : ∀ i, AEMeasurable (W i) μ) {s : Finset ι}
    (hW_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (W i ω).IsSymm) {M : ι → ℝ}
    (hM : ∀ i ∈ s, 0 ≤ M i) (hW_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ M i)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t < ‖∑ i ∈ s, (W i ω - ∫ ω', W i ω' ∂μ)‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-t ^ 2 / (2 * ∑ i ∈ s, (M i) ^ 2)) := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    have hv_nonneg : 0 ≤ ∑ i ∈ s, (M i) ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg (M i)
    rcases hv_nonneg.eq_or_lt with hv0 | hv_pos
    · have hM0 (i : ι) (hi : i ∈ s) : M i = 0 :=
        sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (M j)).mp hv0.symm i hi)
      have hW0 (i : ι) (hi : i ∈ s) : W i =ᵐ[μ] 0 := by
        filter_upwards [hW_bdd i hi] with ω hω
        exact norm_le_zero_iff.mp (hM0 i hi ▸ hω)
      have hE0 (i : ι) (hi : i ∈ s) : ∫ ω', W i ω' ∂μ = 0 := by
        rw [integral_congr_ae (hW0 i hi)]; simp
      set Y : Ω → Matrix d d ℝ := fun ω ↦ ∑ i ∈ s, (W i ω - ∫ ω', W i ω' ∂μ)
      have hY0 : ∀ᵐ ω ∂μ, Y ω = 0 := by
        filter_upwards [(ae_ball_iff s.countable_toSet).mpr hW0] with ω hω
        exact sum_eq_zero fun i hi ↦ by simp [hω i hi, hE0 i hi]
      have hsub : {ω | t < ‖Y ω‖} ⊆ {ω | ¬ Y ω = 0} := by
        intro ω hω h0
        rw [mem_ofPred_eq, h0, norm_zero] at hω
        linarith
      have hnull : μ.real {ω | ¬ Y ω = 0} = 0 := by
        rw [Measure.real, ae_iff.mp hY0, ENNReal.toReal_zero]
      have hprob0 : μ.real {ω | t < ‖Y ω‖} = 0 :=
        le_antisymm ((measureReal_mono hsub).trans_eq hnull) measureReal_nonneg
      change μ.real {ω | t < ‖Y ω‖} ≤ _
      rw [hprob0]
      positivity
    · refine (measureReal_mono fun ω hω ↦ ?_).trans
        (matrix_hoeffding_norm_ge hW_ind hW_meas hW_symm hM hW_bdd hv_pos ht)
      rw [mem_ofPred_eq] at hω ⊢
      exact hω.le
  · have : IsEmpty d := not_nonempty_iff.mp hd
    have hempty : {ω : Ω | t < ‖∑ i ∈ s, (W i ω - ∫ ω', W i ω' ∂μ)‖} = ∅ := by
      ext ω
      rw [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      have h0 : ∑ i ∈ s, (W i ω - ∫ ω', W i ω' ∂μ) = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero]
      exact ht
    rw [hempty, measureReal_empty, Fintype.card_eq_zero]
    simp

/-- **Sharp Matrix Hoeffding concentration for empirical averages**: for `n > 0` mutually
independent, almost everywhere measurable symmetric random matrices `W : Fin n → Ω → Matrix d d ℝ`
with `‖W i ω‖ ≤ M` almost surely (`0 < M`) and every threshold `t ≥ 0`,
`μ.real {ω | t < ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (W i ω - ∫ W i)‖} ≤
  2 * card d * exp (-n * t ^ 2 / (2 * M ^ 2))`. -/
theorem matrix_hoeffding_avg_norm_gt {n : ℕ} (hn : 0 < n)
    {W : Fin n → Ω → Matrix d d ℝ} (hW_ind : iIndepFun W μ)
    (hW_meas : ∀ i, AEMeasurable (W i) μ) (hW_symm : ∀ i, ∀ᵐ ω ∂μ, (W i ω).IsSymm)
    {M : ℝ} (hM : 0 < M) (hW_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t < ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (W i ω - ∫ ω', W i ω' ∂μ)‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(n : ℝ) * t ^ 2 / (2 * M ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hset : {ω | t < ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (W i ω - ∫ ω', W i ω' ∂μ)‖} =
      {ω | (n : ℝ) * t < ‖∑ i : Fin n, (W i ω - ∫ ω', W i ω' ∂μ)‖} := by
    ext ω
    simp only [mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    constructor <;> intro h
    · have hmul := mul_lt_mul_of_pos_left h hn_pos
      rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
    · have hmul := mul_lt_mul_of_pos_left h (inv_pos.mpr hn_pos)
      rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hmul
  rw [hset]
  refine (matrix_hoeffding_norm_gt hW_ind hW_meas (s := univ) (fun i _ ↦ hW_symm i)
    (M := fun _ ↦ M) (fun _ _ ↦ hM.le) (fun i _ ↦ hW_bdd i) (mul_nonneg hn_pos.le ht)).trans_eq ?_
  congr 2
  have hsum : ∑ _ : Fin n, M ^ 2 = (n : ℝ) * M ^ 2 := by simp
  rw [hsum]
  field_simp [hn_pos.ne', hM.ne']

end TailBounds

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

private def pauliX2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0

private lemma pauliX2_isSymm : pauliX2.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma pauliX2_norm_eq_one : ‖pauliX2‖ = 1 := by
  have hX2 : pauliX2ᴴ * pauliX2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX2, Matrix.mul_apply, Fin.sum_univ_two]
  have hsq := Matrix.l2_opNorm_conjTranspose_mul_self pauliX2
  rw [hX2] at hsq
  have hle : ‖pauliX2‖ ≤ 1 := by
    nlinarith [l2_opNorm_one_le (n := Fin 2) (𝕜 := ℝ), norm_nonneg pauliX2]
  have hge : 1 ≤ ‖pauliX2‖ := by
    have hv : pauliX2 *ᵥ Pi.single 1 (1 : ℝ) = Pi.single 0 (1 : ℝ) := by
      ext i; fin_cases i <;> simp [pauliX2, mulVec]
    have hmul := Matrix.l2_opNorm_mulVec pauliX2 (WithLp.toLp 2 (Pi.single 1 (1 : ℝ)))
    have hn0 : ‖(WithLp.toLp 2 (Pi.single 0 (1 : ℝ)) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
    have hn1 : ‖(WithLp.toLp 2 (Pi.single 1 (1 : ℝ)) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
    change ‖(WithLp.toLp 2 (pauliX2 *ᵥ Pi.single 1 (1 : ℝ)) : EuclideanSpace ℝ (Fin 2))‖ ≤ _
      at hmul
    rw [hv, hn0, hn1, mul_one] at hmul
    exact hmul
  exact le_antisymm hle hge

private lemma prob_fin2_uniform_mh :
    IsProbabilityMeasure (((2 : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin 2))) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat, ENat.toENNReal_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma iIndepFun_fin1_mh {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Fin 1 → Ω → β) : iIndepFun X μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _
  rcases Finset.eq_empty_or_nonempty s with rfl | ⟨i, hi⟩
  · simp
  · have hs : s = {i} := by
      ext j; simp only [Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim j i, fun h ↦ h ▸ hi⟩
    subst hs; simp

private lemma four_lt_exp_three_mh : (4 : ℝ) < Real.exp 3 := by
  have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 3
  simp [sum_range_succ, Nat.factorial] at h1
  linarith

/-- **Non-vacuity witness on `Fin 2`**: on the 24-fold uniform coin space `Fin 24 → Fin 2`, the
independent centered non-diagonal Rademacher random matrices `W i ω = ±[[0, 1], [1, 0]]` satisfy
all hypotheses of `matrix_hoeffding_avg_norm_gt` with `M = 1` and `t = 1 / 2`, achieving strictly
positive tail probability bounded strictly below `1` by `4 * exp (-3)`. -/
theorem matrix_hoeffding_witness_fin_two :
    ∃ (μ : Measure (Fin 24 → Fin 2)) (W : Fin 24 → (Fin 24 → Fin 2) → Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure μ ∧ iIndepFun W μ ∧ (∀ i, AEMeasurable (W i) μ) ∧
        (∀ i, ∀ᵐ ω ∂μ, (W i ω).IsSymm) ∧ W 0 (fun _ ↦ 0) 0 1 ≠ 0 ∧
        (∀ i, ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ (1 : ℝ)) ∧ (∀ i, ∫ ω, W i ω ∂μ = 0) ∧
        0 < μ.real {ω | (1 / 2 : ℝ) < ‖(24 : ℝ)⁻¹ • ∑ i : Fin 24, (W i ω - ∫ ω', W i ω' ∂μ)‖} ∧
        μ.real {ω | (1 / 2 : ℝ) < ‖(24 : ℝ)⁻¹ • ∑ i : Fin 24, (W i ω - ∫ ω', W i ω' ∂μ)‖} ≤
          2 * (Fintype.card (Fin 2) : ℝ) *
            Real.exp (-(24 : ℝ) * (1 / 2 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ∧
        2 * (Fintype.card (Fin 2) : ℝ) *
          Real.exp (-(24 : ℝ) * (1 / 2 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) < 1 := by
  let ν : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  let _ : IsProbabilityMeasure ν := prob_fin2_uniform_mh
  let μ : Measure (Fin 24 → Fin 2) := Measure.pi fun _ : Fin 24 ↦ ν
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  let f : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun b ↦ if b = 0 then pauliX2 else -pauliX2
  let W : Fin 24 → (Fin 24 → Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun i ω ↦ f (ω i)
  have hf_meas : Measurable f := measurable_of_finite f
  have hW_ind : iIndepFun W μ :=
    iIndepFun_pi (μ := fun _ : Fin 24 ↦ ν) fun _ ↦ hf_meas.aemeasurable
  have hW_meas (i : Fin 24) : AEMeasurable (W i) μ :=
    (hf_meas.comp (measurable_pi_apply i)).aemeasurable
  have hW_symm (i : Fin 24) : ∀ᵐ ω ∂μ, (W i ω).IsSymm :=
    Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [W, f]; split_ifs
      · exact pauliX2_isSymm
      · exact pauliX2_isSymm.neg
  have hW_nondiag : W 0 (fun _ ↦ 0) 0 1 ≠ 0 := by
    simp [W, f, pauliX2]
  have hW_bdd (i : Fin 24) : ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ (1 : ℝ) :=
    Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [W, f]; split_ifs <;> simp [pauliX2_norm_eq_one]
  have hW_mean (i : Fin 24) : ∫ ω, W i ω ∂μ = 0 := by
    have hmap : μ.map (Function.eval i) = ν :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 24 ↦ ν) i).map_eq
    have hf_asm : AEStronglyMeasurable f (μ.map (Function.eval i)) := by
      rw [hmap]; exact Integrable.of_finite.aestronglyMeasurable
    rw [show (∫ ω, W i ω ∂μ) = ∫ ω, f (Function.eval i ω) ∂μ from rfl,
      ← integral_map (measurable_pi_apply i).aemeasurable hf_asm, hmap,
      integral_fintype Integrable.of_finite]
    simp [ν, f, Fin.sum_univ_two, Measure.real]
  let ω₀ : Fin 24 → Fin 2 := fun _ ↦ 0
  have hω₀_mem : ω₀ ∈
      {ω | (1 / 2 : ℝ) < ‖(24 : ℝ)⁻¹ • ∑ i : Fin 24, (W i ω - ∫ ω', W i ω' ∂μ)‖} := by
    simp only [mem_ofPred_eq, hW_mean, sub_zero, ω₀, W, f, ↓reduceIte]
    have hsum : ∑ _ : Fin 24, pauliX2 = (24 : ℝ) • pauliX2 := by
      rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      rfl
    rw [hsum, smul_smul, inv_mul_cancel₀ (by norm_num : (24 : ℝ) ≠ 0), one_smul,
      pauliX2_norm_eq_one]
    norm_num
  have hpos : 0 <
      μ.real {ω | (1 / 2 : ℝ) < ‖(24 : ℝ)⁻¹ • ∑ i : Fin 24, (W i ω - ∫ ω', W i ω' ∂μ)‖} := by
    have hsing : 0 < μ.real {ω₀} := by
      rw [Measure.real, Measure.pi_singleton]
      have hν0 : ν {0} = (2 : ℝ≥0∞)⁻¹ := by simp [ν]
      simp only [ω₀, hν0, prod_const, card_univ, Fintype.card_fin]
      exact ENNReal.toReal_pos (pow_ne_zero 24 (by norm_num))
        (ENNReal.pow_ne_top (by norm_num))
    exact hsing.trans_le (measureReal_mono (singleton_subset_iff.mpr hω₀_mem))
  have htail := matrix_hoeffding_avg_norm_gt (by norm_num : 0 < 24) hW_ind hW_meas hW_symm
    (by norm_num : (0 : ℝ) < 1) hW_bdd (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hlt1 : 2 * (Fintype.card (Fin 2) : ℝ) *
      Real.exp (-(24 : ℝ) * (1 / 2 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) < 1 := by
    rw [Fintype.card_fin]
    have hexp_arg : -(24 : ℝ) * (1 / 2 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -3 := by norm_num
    rw [hexp_arg, Real.exp_neg]
    have hinv : (Real.exp 3)⁻¹ < 1 / 4 := by
      rw [one_div]; exact inv_strictAnti₀ (by norm_num) four_lt_exp_three_mh
    have hc : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hc]; linarith
  exact ⟨μ, W, hμ_prob, hW_ind, hW_meas, hW_symm, hW_nondiag, hW_bdd, hW_mean, hpos, htail, hlt1⟩

/-- **Sharpness of the operator-norm bound `‖W i ω‖ ≤ M`**: on `Fin 2` with uniform probability
measure and centered non-diagonal symmetric Rademacher summand `W 0 ω = ±4 • [[0, 1], [1, 0]]`
(whose true norm is `4`, violating `M = 1`), the empirical deviation above `t = 3` occurs with
probability `1`, strictly exceeding the Matrix Hoeffding bound `4 * exp (-9 / 2)` evaluated at
`M = 1`. -/
theorem not_matrix_hoeffding_without_norm_bound_fin_two :
    ∃ (μ : Measure (Fin 2)) (W : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure μ ∧ iIndepFun W μ ∧ (∀ i, AEMeasurable (W i) μ) ∧
        (∀ i, ∀ᵐ ω ∂μ, (W i ω).IsSymm) ∧ (∀ i, ∫ ω, W i ω ∂μ = 0) ∧
        2 * (Fintype.card (Fin 2) : ℝ) *
          Real.exp (-(1 : ℝ) * (3 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) <
          μ.real {ω : Fin 2 | (3 : ℝ) <
            ‖(1 : ℝ)⁻¹ • ∑ i : Fin 1, (W i ω - ∫ ω', W i ω' ∂μ)‖} := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  let _ : IsProbabilityMeasure μ := prob_fin2_uniform_mh
  let W : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ω ↦
    if ω = 0 then (4 : ℝ) • pauliX2 else -((4 : ℝ) • pauliX2)
  have hW_ind : iIndepFun W μ := iIndepFun_fin1_mh W
  have hW_meas (i : Fin 1) : AEMeasurable (W i) μ := (measurable_of_finite (W i)).aemeasurable
  have hW_symm (i : Fin 1) : ∀ᵐ ω ∂μ, (W i ω).IsSymm :=
    Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [W]; split_ifs
      · exact pauliX2_isSymm.smul 4
      · exact (pauliX2_isSymm.smul 4).neg
  have hW_mean (i : Fin 1) : ∫ ω, W i ω ∂μ = 0 := by
    rw [integral_fintype Integrable.of_finite]
    simp [μ, W, Fin.sum_univ_two, Measure.real]
  have hset : {ω : Fin 2 | (3 : ℝ) <
      ‖(1 : ℝ)⁻¹ • ∑ i : Fin 1, (W i ω - ∫ ω', W i ω' ∂μ)‖} = Set.univ := by
    ext ω
    simp only [mem_ofPred_eq, mem_univ, iff_true, inv_one, one_smul, Finset.univ_unique,
      Fin.default_eq_zero, sum_singleton, hW_mean, sub_zero]
    fin_cases ω
    · simp only [Fin.zero_eta, W, ↓reduceIte, norm_smul,
        Real.norm_of_nonneg (by norm_num : 0 ≤ (4 : ℝ)), pauliX2_norm_eq_one, mul_one]
      norm_num
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Fin.mk_one, W, ite_eq_right_iff.mpr fun h ↦ False.elim (h10 h), norm_neg,
        norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (4 : ℝ)), pauliX2_norm_eq_one, mul_one]
      norm_num
  refine ⟨μ, W, ‹_›, hW_ind, hW_meas, hW_symm, hW_mean, ?_⟩
  rw [hset, probReal_univ, Fintype.card_fin]
  have harg : -(1 : ℝ) * (3 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) < -3 := by norm_num
  have hexp_lt : Real.exp (-(1 : ℝ) * (3 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) < 1 / 4 := by
    calc Real.exp (-(1 : ℝ) * (3 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))
        < Real.exp (-3) := Real.exp_lt_exp.mpr harg
      _ = (Real.exp 3)⁻¹ := Real.exp_neg 3
      _ < 1 / 4 := by rw [one_div]; exact inv_strictAnti₀ (by norm_num) four_lt_exp_three_mh
  have hc : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hc]; linarith

end Witnesses

end Matrix
