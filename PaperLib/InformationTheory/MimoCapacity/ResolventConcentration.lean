module

public import PaperLib.InformationTheory.MimoCapacity.ComplexGaussianMatrix
public import PaperLib.InformationTheory.MimoCapacity.ResolventCalculus
public import PaperLib.InformationTheory.MimoCapacity.Yates
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Moments.Variance

/-!
# Leave-One-Out Resolvent Concentration and Deterministic Equivalent Error Bounds

This module establishes non-asymptotic probabilistic concentration inequalities and deterministic
equivalent error bounds for rank-1 random matrix resolvents under independent standard proper
complex Gaussian vector factors, building on the deterministic Sherman–Morrison calculus in
`PaperLib.InformationTheory.MimoCapacity.ResolventCalculus`:

1. **Quadratic-form concentration and Efron–Stein variance bounds**: second-moment and
   first-moment bounds for leave-one-out complex Gaussian quadratic forms around their trace
   expectations, and $O(N^{-1})$ Efron–Stein variance bounds for resolvent trace functionals.
2. **Non-asymptotic trace concentration and expected-trace error bounds**: operator-norm-weighted
   leave-one-out trace bounds, zero-mean centering of leave-one-out quadratic forms with
   deterministic multipliers, $L^2$ and $L^1$ concentration of the Sherman–Morrison denominator
   scalars around the expected trace, and explicit $O(c_M N^{-1/2})$ bounds on
   `‖∫ h, (M * ((rank1Psi t R p eTilde)⁻¹ - rank1Resolvent t A p h)).trace ∂μ_h‖`.

## Main declarations

* `InformationTheory.integral_norm_sq_dotProduct_mulVec_sub_trace_general`: exact second moment
  `(Kᴴ * K).trace.re` for a centered complex Gaussian quadratic form with arbitrary `K`.
* `InformationTheory.integral_norm_sq_dotProduct_mulVec_rank1ResolventWithout_le`: leave-one-out
  complex Gaussian quadratic-form concentration bound `t⁻¹ ^ 2 * (R b * R b).trace.re`.
* `InformationTheory.integral_norm_dotProduct_mulVec_mul_rank1ResolventWithout_le`: weighted
  leave-one-out quadratic-form first-moment concentration bound.
* `InformationTheory.variance_re_trace_mul_rank1Resolvent_le`: Efron–Stein variance bound on
  `h ↦ (Ra * rank1Resolvent t A p h).trace.re`.
* `InformationTheory.abs_re_trace_mul_rank1ResolventWithout_sub_le_of_le`: operator-norm
  leave-one-out trace perturbation bound `t⁻¹ * cR`.
* `InformationTheory.integral_dotProduct_mulVec_rank1ResolventWithout_sub_trace_eq_zero`: zero
  expectation of centered leave-one-out quadratic forms with arbitrary deterministic matrix `D`.
* `InformationTheory.integral_norm_sq_sub_mean_trace_rank1Resolvent_le` and
  `InformationTheory.integral_norm_sub_mean_trace_rank1Resolvent_le`: $L^2$ and $L^1$
  concentration of `q b h` around `eTilde b`.
* `InformationTheory.norm_integral_trace_mul_rank1Psi_inv_sub_rank1Resolvent_le`: non-asymptotic
  bound on `‖∫ h, (M * ((rank1Psi t R p eTilde)⁻¹ - rank1Resolvent t A p h)).trace ∂μ_h‖`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace InformationTheory

/-! ### 1. Quadratic-form concentration and Efron–Stein variance bounds -/

private theorem integrable_norm_sq_dotProduct_mulVec_sub_trace_general {r : Type*} [Fintype r]
    [DecidableEq r] (K : Matrix r r ℂ) :
    Integrable (fun z : r → ℂ ↦ ‖star z ⬝ᵥ K *ᵥ z - K.trace‖ ^ 2)
      (ProbabilityTheory.standardComplexGaussianVectorMeasure r) := by
  have hint_q : Integrable (fun z : r → ℂ ↦ ‖star z ⬝ᵥ K *ᵥ z‖ ^ 2)
      (ProbabilityTheory.standardComplexGaussianVectorMeasure r) :=
    ProbabilityTheory.integrable_norm_sq_dotProduct_mulVec_standardComplexGaussianVector K
  have hmeas : Measurable (fun z : r → ℂ ↦ ‖star z ⬝ᵥ K *ᵥ z - K.trace‖ ^ 2) := by
    have hcont : Continuous (fun z : r → ℂ ↦ ‖star z ⬝ᵥ K *ᵥ z - K.trace‖ ^ 2) := by
      have h1 : Continuous (fun z : r → ℂ ↦ star z ⬝ᵥ K *ᵥ z) := by
        simp only [dotProduct, Matrix.mulVec]
        fun_prop
      exact (h1.sub continuous_const).norm.pow 2
    exact hcont.measurable
  refine (hint_q.const_mul 2 |>.add (integrable_const (2 * ‖K.trace‖ ^ 2))).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖star z ⬝ᵥ K *ᵥ z - K.trace‖ ≤ ‖star z ⬝ᵥ K *ᵥ z‖ + ‖K.trace‖ :=
    norm_sub_le _ _
  have h2 : (‖star z ⬝ᵥ K *ᵥ z‖ + ‖K.trace‖) ^ 2 ≤
      2 * ‖star z ⬝ᵥ K *ᵥ z‖ ^ 2 + 2 * ‖K.trace‖ ^ 2 := by
    nlinarith [sq_nonneg (‖star z ⬝ᵥ K *ᵥ z‖ - ‖K.trace‖)]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- Second moment of the centered complex Gaussian quadratic form `star z ⬝ᵥ K *ᵥ z - K.trace`
for an arbitrary (not necessarily Hermitian) complex matrix `K`. -/
theorem integral_norm_sq_dotProduct_mulVec_sub_trace_general {r : Type*} [Fintype r]
    [DecidableEq r] (K : Matrix r r ℂ) :
    ∫ z : r → ℂ, ‖star z ⬝ᵥ K *ᵥ z - K.trace‖ ^ 2
        ∂ProbabilityTheory.standardComplexGaussianVectorMeasure r =
      (Kᴴ * K).trace.re := by
  set H₁ : Matrix r r ℂ := ((1 / 2 : ℝ) : ℂ) • (K + Kᴴ)
  set H₂ : Matrix r r ℂ := (-((1 / 2 : ℝ) : ℂ) * Complex.I) • (K - Kᴴ)
  have hH₁ : H₁.IsHermitian := by
    ext i j
    simp only [H₁, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal, map_add,
      Complex.conj_conj]
    ring
  have hH₂ : H₂.IsHermitian := by
    ext i j
    simp only [H₂, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, star_mul, star_neg, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, map_sub, Complex.conj_conj]
    ring
  have hK_eq : K = H₁ + Complex.I • H₂ := by
    ext i j
    simp only [H₁, H₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc K i j
        = ((1 / 2 : ℝ) : ℂ) * (K i j + Kᴴ i j) -
            ((1 / 2 : ℝ) : ℂ) * (-1) * (K i j - Kᴴ i j) := by push_cast; ring
      _ = ((1 / 2 : ℝ) : ℂ) * (K i j + Kᴴ i j) -
            ((1 / 2 : ℝ) : ℂ) * (Complex.I * Complex.I) * (K i j - Kᴴ i j) := by rw [hI2]
      _ = ((1 / 2 : ℝ) : ℂ) * (K i j + Kᴴ i j) +
            Complex.I * (-((1 / 2 : ℝ) : ℂ) * Complex.I * (K i j - Kᴴ i j)) := by ring
  have him_zero (H : Matrix r r ℂ) (hH : H.IsHermitian) (z : r → ℂ) :
      (star z ⬝ᵥ H *ᵥ z - H.trace).im = 0 := by
    have h1 : (star z ⬝ᵥ H *ᵥ z).im = 0 := by
      have hreal : star (star z ⬝ᵥ H *ᵥ z) = star z ⬝ᵥ H *ᵥ z := by
        calc star (star z ⬝ᵥ H *ᵥ z)
            = star (H *ᵥ z) ⬝ᵥ z := by simpa using (Matrix.star_dotProduct (H *ᵥ z) z).symm
          _ = (star z ᵥ* Hᴴ) ⬝ᵥ z := by rw [Matrix.star_mulVec H z]
          _ = star z ⬝ᵥ H *ᵥ z := by rw [hH.eq, Matrix.dotProduct_mulVec (star z) H z]
      exact Complex.conj_eq_iff_im.1 hreal
    have h2 : H.trace.im = 0 := by
      simp only [Matrix.trace, Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h := congrArg Complex.im (hH.apply i i)
      simp only [Complex.star_def, Complex.conj_im] at h
      exact eq_zero_of_neg_eq h
    rw [Complex.sub_im, h1, h2, sub_zero]
  have hpt (z : r → ℂ) :
      ‖star z ⬝ᵥ K *ᵥ z - K.trace‖ ^ 2 =
        ‖star z ⬝ᵥ H₁ *ᵥ z - H₁.trace‖ ^ 2 + ‖star z ⬝ᵥ H₂ *ᵥ z - H₂.trace‖ ^ 2 := by
    set d₁ := star z ⬝ᵥ H₁ *ᵥ z - H₁.trace
    set d₂ := star z ⬝ᵥ H₂ *ᵥ z - H₂.trace
    have hd₁ : d₁ = (d₁.re : ℂ) := (Complex.conj_eq_iff_re.1
      (Complex.conj_eq_iff_im.2 (him_zero H₁ hH₁ z))).symm
    have hd₂ : d₂ = (d₂.re : ℂ) := (Complex.conj_eq_iff_re.1
      (Complex.conj_eq_iff_im.2 (him_zero H₂ hH₂ z))).symm
    have hdec : star z ⬝ᵥ K *ᵥ z - K.trace = (d₁.re : ℂ) + (d₂.re : ℂ) * Complex.I := by
      rw [← hd₁, ← hd₂]
      dsimp only [d₁, d₂]
      conv_lhs =>
        rw [hK_eq, Matrix.add_mulVec, dotProduct_add, Matrix.trace_add,
          Matrix.smul_mulVec Complex.I H₂ z, dotProduct_smul,
          Matrix.trace_smul Complex.I H₂, smul_eq_mul]
      ring
    rw [hdec, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I,
      ← Complex.normSq_eq_norm_sq d₁, ← Complex.normSq_eq_norm_sq d₂,
      Complex.normSq_apply, Complex.normSq_apply, him_zero H₁ hH₁ z, him_zero H₂ hH₂ z]
    ring
  simp_rw [hpt]
  rw [integral_add
      (integrable_norm_sq_dotProduct_mulVec_sub_trace_general H₁)
      (integrable_norm_sq_dotProduct_mulVec_sub_trace_general H₂),
    ProbabilityTheory.integral_norm_sq_dotProduct_mulVec_sub_trace hH₁,
    ProbabilityTheory.integral_norm_sq_dotProduct_mulVec_sub_trace hH₂]
  have htr : (H₁ * H₁).trace.re + (H₂ * H₂).trace.re = (Kᴴ * K).trace.re := by
    have hsum : H₁ * H₁ + H₂ * H₂ = ((1 / 2 : ℝ) : ℂ) • (K * Kᴴ + Kᴴ * K) := by
      ext i j
      simp only [H₁, H₂, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc ((1 / 2 : ℝ) : ℂ) * (K i k + Kᴴ i k) * (((1 / 2 : ℝ) : ℂ) * (K k j + Kᴴ k j)) +
            -((1 / 2 : ℝ) : ℂ) * Complex.I * (K i k - Kᴴ i k) *
              (-((1 / 2 : ℝ) : ℂ) * Complex.I * (K k j - Kᴴ k j))
          = ((1 / 4 : ℝ) : ℂ) * ((K i k + Kᴴ i k) * (K k j + Kᴴ k j)) +
              ((1 / 4 : ℝ) : ℂ) * (Complex.I * Complex.I) *
                ((K i k - Kᴴ i k) * (K k j - Kᴴ k j)) := by push_cast; ring
        _ = ((1 / 4 : ℝ) : ℂ) * ((K i k + Kᴴ i k) * (K k j + Kᴴ k j)) +
              ((1 / 4 : ℝ) : ℂ) * (-1) * ((K i k - Kᴴ i k) * (K k j - Kᴴ k j)) := by rw [hI2]
        _ = ((1 / 2 : ℝ) : ℂ) * (K i k * Kᴴ k j + Kᴴ i k * K k j) := by push_cast; ring
    have htr_c : (H₁ * H₁).trace + (H₂ * H₂).trace = (Kᴴ * K).trace := by
      rw [← Matrix.trace_add, hsum, Matrix.trace_smul, Matrix.trace_add,
        Matrix.trace_mul_comm K Kᴴ, smul_eq_mul]
      push_cast
      ring
    simpa only [Complex.add_re] using congrArg Complex.re htr_c
  exact htr

private theorem integral_update_le_of_bound {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    {f : (α → Fin N → ℂ) → ℝ} (hf_meas : Measurable f) (b : α) (C : ℝ)
    (hslice_int : ∀ h, Integrable (fun z : Fin N → ℂ ↦ f (Function.update h b z))
      (ProbabilityTheory.standardComplexGaussianVectorMeasure (Fin N)))
    (hslice_bound : ∀ h, ∫ z : Fin N → ℂ, ‖f (Function.update h b z)‖
      ∂ProbabilityTheory.standardComplexGaussianVectorMeasure (Fin N) ≤ C) :
    Integrable f
      (Measure.pi fun _ : α ↦ ProbabilityTheory.standardComplexGaussianVectorMeasure (Fin N)) ∧
      ∫ h, f h ∂(Measure.pi fun _ : α ↦
        ProbabilityTheory.standardComplexGaussianVectorMeasure (Fin N)) ≤ C := by
  let μ_v := ProbabilityTheory.standardComplexGaussianVectorMeasure (Fin N)
  let μ : α → Measure (Fin N → ℂ) := fun _ ↦ μ_v
  have hmp := TauCeti.measurePreserving_update_prod_pi μ b
  have hcomp_meas : Measurable (fun q : (α → Fin N → ℂ) × (Fin N → ℂ) ↦
      f (Function.update q.1 b q.2)) :=
    hf_meas.comp measurable_update'
  have hcomp_int : Integrable (fun q : (α → Fin N → ℂ) × (Fin N → ℂ) ↦
      f (Function.update q.1 b q.2)) ((Measure.pi μ).prod μ_v) := by
    rw [integrable_prod_iff hcomp_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ hslice_int, ?_⟩
    exact (integrable_const C).mono'
      (hcomp_meas.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable)
      (ae_of_all _ fun h ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun z ↦ norm_nonneg _)]
        exact hslice_bound h)
  have hf_int : Integrable f (Measure.pi μ) := by
    have hae : AEStronglyMeasurable f
        (Measure.map (fun q : (α → Fin N → ℂ) × (Fin N → ℂ) ↦ Function.update q.1 b q.2)
          ((Measure.pi μ).prod μ_v)) := by
      rw [hmp.map_eq]
      exact hf_meas.aestronglyMeasurable
    exact hmp.map_eq ▸ (integrable_map_measure hae hmp.measurable.aemeasurable).2 hcomp_int
  refine ⟨hf_int, ?_⟩
  rw [← TauCeti.integral_integral_update_pi μ b hf_int]
  refine integral_mono hcomp_int.integral_prod_left (integrable_const C) (fun h ↦ ?_) |>.trans_eq
    (by simp)
  exact (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans (hslice_bound h))

private lemma posSemidef_mul_self_trace_le_of_le {L : ℕ} {P Q : Matrix (Fin L) (Fin L) ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hPQ : (Q - P).PosSemidef) :
    (P * P).trace.re ≤ (Q * Q).trace.re := by
  have h1 : (Q * Q - P * P).trace.re =
      ((Q - P) * Q).trace.re + (P * (Q - P)).trace.re := by
    have hmat : Q * Q - P * P = (Q - P) * Q + P * (Q - P) := by
      rw [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hmat, Matrix.trace_add, Complex.add_re]
  have htr1 : 0 ≤ ((Q - P) * Q).trace.re := (posSemidef_trace_mul_nonneg hPQ hQ).1
  have htr2 : 0 ≤ (P * (Q - P)).trace.re := (posSemidef_trace_mul_nonneg hP hPQ).1
  have hsub : 0 ≤ (Q * Q - P * P).trace.re := by linarith
  rw [Matrix.trace_sub, Complex.sub_re] at hsub
  linarith

/-- Leave-one-out complex Gaussian quadratic-form concentration inequality:
`∫ h, ‖star (A b *ᵥ h b) ⬝ᵥ (B_{-b} *ᵥ (A b *ᵥ h b)) - (R b * B_{-b}).trace‖ ^ 2 ∂μ_h ≤
  t⁻¹ ^ 2 * (R b * R b).trace.re`. -/
theorem integral_norm_sq_dotProduct_mulVec_rank1ResolventWithout_le
    {L N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℝ} (ht : 0 < t) (A : α → Matrix (Fin L) (Fin N) ℂ)
    {R : α → Matrix (Fin L) (Fin L) ℂ} (hRA : ∀ a, R a = A a * (A a)ᴴ)
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (b : α) :
    Integrable
        (fun h : α → Fin N → ℂ ↦
          ‖star (A b *ᵥ h b) ⬝ᵥ (rank1ResolventWithout t A p h b *ᵥ (A b *ᵥ h b)) -
            (R b * rank1ResolventWithout t A p h b).trace‖ ^ 2)
        (Measure.pi fun _ : α ↦ ProbabilityTheory.standardComplexGaussianVectorMeasure (Fin N)) ∧
      ∫ h : α → Fin N → ℂ,
          ‖star (A b *ᵥ h b) ⬝ᵥ (rank1ResolventWithout t A p h b *ᵥ (A b *ᵥ h b)) -
            (R b * rank1ResolventWithout t A p h b).trace‖ ^ 2
          ∂(Measure.pi fun _ : α ↦
            ProbabilityTheory.standardComplexGaussianVectorMeasure (Fin N)) ≤
        t⁻¹ ^ 2 * (R b * R b).trace.re := by
  let f : (α → Fin N → ℂ) → ℝ := fun h ↦
    ‖star (A b *ᵥ h b) ⬝ᵥ (rank1ResolventWithout t A p h b *ᵥ (A b *ᵥ h b)) -
      (R b * rank1ResolventWithout t A p h b).trace‖ ^ 2
  have hf_meas : Measurable f := by
    have hcont : Continuous f := by
      have hBw : Continuous (fun h ↦ rank1ResolventWithout t A p h b) :=
        continuous_rank1ResolventWithout ht A hp b
      have hv : Continuous (fun h : α → Fin N → ℂ ↦ A b *ᵥ h b) := by
        refine continuous_pi fun i ↦ ?_
        simp only [Matrix.mulVec, dotProduct]
        fun_prop
      have hquad : Continuous (fun h ↦
          star (A b *ᵥ h b) ⬝ᵥ (rank1ResolventWithout t A p h b *ᵥ (A b *ᵥ h b))) := by
        simp only [dotProduct, Matrix.mulVec]
        fun_prop
      have htr : Continuous (fun h ↦ (R b * rank1ResolventWithout t A p h b).trace) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        fun_prop
      exact (hquad.sub htr).norm.pow 2
    exact hcont.measurable
  have hslice (h : α → Fin N → ℂ) :
      let K : Matrix (Fin N) (Fin N) ℂ := (A b)ᴴ * rank1ResolventWithout t A p h b * A b
      (∀ z, f (Function.update h b z) = ‖star z ⬝ᵥ K *ᵥ z - K.trace‖ ^ 2) ∧
        (Kᴴ * K).trace.re ≤ t⁻¹ ^ 2 * (R b * R b).trace.re := by
    intro K
    refine ⟨fun z ↦ ?_, ?_⟩
    · simp only [f, Function.update_self, rank1ResolventWithout_update_eq]
      have hq_eq : star (A b *ᵥ z) ⬝ᵥ (rank1ResolventWithout t A p h b *ᵥ (A b *ᵥ z)) =
          star z ⬝ᵥ K *ᵥ z := by
        calc star (A b *ᵥ z) ⬝ᵥ (rank1ResolventWithout t A p h b *ᵥ (A b *ᵥ z))
            = (star z ᵥ* (A b)ᴴ) ⬝ᵥ (rank1ResolventWithout t A p h b *ᵥ (A b *ᵥ z)) := by
                rw [Matrix.star_mulVec]
          _ = star z ⬝ᵥ ((A b)ᴴ *ᵥ (rank1ResolventWithout t A p h b *ᵥ (A b *ᵥ z))) :=
                (Matrix.dotProduct_mulVec _ _ _).symm
          _ = star z ⬝ᵥ K *ᵥ z := by
                simp only [K, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      have htr_eq : (R b * rank1ResolventWithout t A p h b).trace = K.trace := by
        rw [hRA b, Matrix.mul_assoc (A b) (A b)ᴴ, Matrix.trace_mul_comm (A b)]
      rw [hq_eq, htr_eq]
    · have hRb_psd : (R b).PosSemidef := by
        rw [hRA b]
        exact Matrix.posSemidef_self_mul_conjTranspose (A b)
      set Bw := rank1ResolventWithout t A p h b
      have hBw_psd := (rank1ResolventWithout_posDef ht A hp h b).posSemidef
      have hBw_herm : Bwᴴ = Bw := hBw_psd.isHermitian.eq
      have hBw_le := rank1ResolventWithout_le_smul_one ht A hp h b
      have hK_herm : Kᴴ = K := by
        simp only [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
        rw [hBw_herm]
      have htr_K2 : (Kᴴ * K).trace = (R b * Bw * (R b * Bw)).trace := by
        rw [hK_herm, hRA b]
        calc ((A b)ᴴ * Bw * A b * ((A b)ᴴ * Bw * A b)).trace
            = (((A b)ᴴ * Bw * A b * ((A b)ᴴ * Bw)) * A b).trace := by
                simp only [Matrix.mul_assoc]
          _ = (A b * ((A b)ᴴ * Bw * A b * ((A b)ᴴ * Bw))).trace :=
                Matrix.trace_mul_comm _ (A b)
          _ = (A b * (A b)ᴴ * Bw * (A b * (A b)ᴴ * Bw)).trace := by
                simp only [Matrix.mul_assoc]
      set S := CFC.sqrt (R b)
      have hsqS : S * S = R b := CFC.sqrt_mul_sqrt_self (R b) hRb_psd.nonneg
      have hSh : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (R b))).1.eq
      have hP_psd : (S * Bw * Sᴴ).PosSemidef := hBw_psd.mul_mul_conjTranspose_same S
      have hQ_psd : (S * (((t⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) * Sᴴ).PosSemidef :=
        (posSemidef_smul_real Matrix.PosSemidef.one
          (inv_nonneg.2 ht.le)).mul_mul_conjTranspose_same S
      have hPQ_psd : (S * (((t⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) * Sᴴ -
          S * Bw * Sᴴ).PosSemidef := by
        have hdiff : S * (((t⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) * Sᴴ - S * Bw * Sᴴ =
            S * (((t⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - Bw) * Sᴴ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
        rw [hdiff]
        exact hBw_le.mul_mul_conjTranspose_same S
      have htr_P2 : (R b * Bw * (R b * Bw)).trace.re =
          ((S * Bw * Sᴴ) * (S * Bw * Sᴴ)).trace.re := by
        congr 1
        rw [hSh, ← hsqS]
        calc (S * S * Bw * (S * S * Bw)).trace
            = (S * (S * Bw * S * (S * Bw))).trace := by simp only [Matrix.mul_assoc]
          _ = ((S * Bw * S * (S * Bw)) * S).trace := Matrix.trace_mul_comm S _
          _ = ((S * Bw * S) * (S * Bw * S)).trace := by simp only [Matrix.mul_assoc]
      have htr_Q2 : ((S * (((t⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) * Sᴴ) *
          (S * (((t⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) * Sᴴ)).trace.re =
          t⁻¹ ^ 2 * (R b * R b).trace.re := by
        have hS1 : S * (((t⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) * Sᴴ =
            ((t⁻¹ : ℝ) : ℂ) • R b := by
          rw [hSh, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hsqS]
        rw [hS1, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.trace_smul, smul_eq_mul,
          ← Complex.ofReal_mul, Complex.re_ofReal_mul]
        ring
      rw [htr_K2, htr_P2, ← htr_Q2]
      exact posSemidef_mul_self_trace_le_of_le hP_psd hQ_psd hPQ_psd
  refine integral_update_le_of_bound hf_meas b (t⁻¹ ^ 2 * (R b * R b).trace.re)
    (fun h ↦ ?_) (fun h ↦ ?_)
  · simp_rw [(hslice h).1]
    exact integrable_norm_sq_dotProduct_mulVec_sub_trace_general _
  · simp_rw [(hslice h).1, Real.norm_of_nonneg (sq_nonneg _)]
    rw [integral_norm_sq_dotProduct_mulVec_sub_trace_general _]
    exact (hslice h).2

private lemma trace_conjTranspose_mul_weighted_resolvent_le
    {L N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℝ} (ht : 0 < t) (A : α → Matrix (Fin L) (Fin N) ℂ)
    {R : α → Matrix (Fin L) (Fin L) ℂ} (hRA : ∀ a, R a = A a * (A a)ᴴ)
    (hR : ∀ a, (R a).PosSemidef) {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    {e : α → ℝ} (he : ∀ a, 0 ≤ e a) (b : α)
    {cR : ℝ} (hcR : 0 ≤ cR) (hRb_le : ((cR : ℂ) • 1 - R b).PosSemidef)
    (M : Matrix (Fin L) (Fin L) ℂ) (cM : ℝ)
    (hM_le : ((cM ^ 2 : ℝ) : ℂ) • 1 - Mᴴ * M |>.PosSemidef)
    (h : α → Fin N → ℂ) :
    let Ψinv : Matrix (Fin L) (Fin L) ℂ := (rank1Psi t R p e)⁻¹
    let Bw : Matrix (Fin L) (Fin L) ℂ := rank1ResolventWithout t A p h b
    let K : Matrix (Fin N) (Fin N) ℂ := (A b)ᴴ * Bw * M * Ψinv * A b
    (Kᴴ * K).trace.re ≤ (t⁻¹ ^ 2 * cM * Real.sqrt (cR * (R b).trace.re)) ^ 2 := by
  intro Ψinv Bw K
  have hRb_tr_nonneg : 0 ≤ (R b).trace.re := (re_trace_nonneg_of_posSemidef (hR b)).1
  have hBw_psd := (rank1ResolventWithout_posDef ht A hp h b).posSemidef
  have hBw_herm : Bwᴴ = Bw := hBw_psd.isHermitian.eq
  have hBw_le := rank1ResolventWithout_le_smul_one ht A hp h b
  have hBw2 : (((t⁻¹ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - Bw * Bw).PosSemidef :=
    posSemidef_mul_self_le hBw_psd (inv_nonneg.2 ht.le) hBw_le
  have hΨ_psd := (rank1Psi_posDef ht hR hp he).inv.posSemidef
  have hΨ_herm : Ψinvᴴ = Ψinv := hΨ_psd.isHermitian.eq
  have hΨ_le := rank1Psi_inv_le_smul_one ht hR hp he
  have hΨ2 :
      (((t⁻¹ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - Ψinv * Ψinv).PosSemidef :=
    posSemidef_mul_self_le hΨ_psd (inv_nonneg.2 ht.le) hΨ_le
  have hKK : (Kᴴ * K).trace.re =
      ((M * Ψinv * A b)ᴴ * (Bw * R b * Bw) * (M * Ψinv * A b)).trace.re := by
    congr 1
    simp only [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hBw_herm, hΨ_herm, hRA b, Matrix.mul_assoc]
  have h1 : ((M * Ψinv * A b)ᴴ * (Bw * R b * Bw) * (M * Ψinv * A b)).trace.re ≤
      cR * ((M * Ψinv * A b)ᴴ * (Bw * Bw) * (M * Ψinv * A b)).trace.re := by
    have hstep := posSemidef_trace_conjTranspose_mul_le hRb_le (Bw * (M * Ψinv * A b))
    have hL_eq : (Bw * (M * Ψinv * A b))ᴴ * R b * (Bw * (M * Ψinv * A b)) =
        (M * Ψinv * A b)ᴴ * (Bw * R b * Bw) * (M * Ψinv * A b) := by
      simp only [Matrix.conjTranspose_mul, hBw_herm, Matrix.mul_assoc]
    have hR_eq : (Bw * (M * Ψinv * A b))ᴴ * (Bw * (M * Ψinv * A b)) =
        (M * Ψinv * A b)ᴴ * (Bw * Bw) * (M * Ψinv * A b) := by
      simp only [Matrix.conjTranspose_mul, hBw_herm, Matrix.mul_assoc]
    rwa [hL_eq, hR_eq] at hstep
  have h2 : ((M * Ψinv * A b)ᴴ * (Bw * Bw) * (M * Ψinv * A b)).trace.re ≤
      t⁻¹ ^ 2 * ((M * Ψinv * A b)ᴴ * (M * Ψinv * A b)).trace.re :=
    posSemidef_trace_conjTranspose_mul_le hBw2 (M * Ψinv * A b)
  have h3 : ((M * Ψinv * A b)ᴴ * (M * Ψinv * A b)).trace.re ≤
      cM ^ 2 * ((Ψinv * A b)ᴴ * (Ψinv * A b)).trace.re := by
    have hstep := posSemidef_trace_conjTranspose_mul_le hM_le (Ψinv * A b)
    have hL_eq : (Ψinv * A b)ᴴ * (Mᴴ * M) * (Ψinv * A b) =
        (M * Ψinv * A b)ᴴ * (M * Ψinv * A b) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rwa [hL_eq] at hstep
  have h4 : ((Ψinv * A b)ᴴ * (Ψinv * A b)).trace.re ≤ t⁻¹ ^ 2 * ((A b)ᴴ * A b).trace.re := by
    have hstep := posSemidef_trace_conjTranspose_mul_le hΨ2 (A b)
    have hL_eq : (A b)ᴴ * (Ψinv * Ψinv) * A b = (Ψinv * A b)ᴴ * (Ψinv * A b) := by
      simp only [Matrix.conjTranspose_mul, hΨ_herm, Matrix.mul_assoc]
    rwa [hL_eq] at hstep
  have h5 : ((A b)ᴴ * A b).trace.re = (R b).trace.re := by
    rw [hRA b, Matrix.trace_mul_comm]
  have hC_sq : (t⁻¹ ^ 2 * cM * Real.sqrt (cR * (R b).trace.re)) ^ 2 =
      cR * (t⁻¹ ^ 2 * (cM ^ 2 * (t⁻¹ ^ 2 * (R b).trace.re))) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hcR hRb_tr_nonneg)]
    ring
  rw [hKK, hC_sq]
  calc ((M * Ψinv * A b)ᴴ * (Bw * R b * Bw) * (M * Ψinv * A b)).trace.re
      ≤ cR * ((M * Ψinv * A b)ᴴ * (Bw * Bw) * (M * Ψinv * A b)).trace.re := h1
    _ ≤ cR * (t⁻¹ ^ 2 * ((M * Ψinv * A b)ᴴ * (M * Ψinv * A b)).trace.re) :=
        mul_le_mul_of_nonneg_left h2 hcR
    _ ≤ cR * (t⁻¹ ^ 2 * (cM ^ 2 * ((Ψinv * A b)ᴴ * (Ψinv * A b)).trace.re)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)) hcR
    _ ≤ cR * (t⁻¹ ^ 2 * (cM ^ 2 * (t⁻¹ ^ 2 * ((A b)ᴴ * A b).trace.re))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)) (sq_nonneg _)) hcR
    _ = cR * (t⁻¹ ^ 2 * (cM ^ 2 * (t⁻¹ ^ 2 * (R b).trace.re))) := by rw [h5]

/-- First-moment concentration inequality for the weighted leave-one-out quadratic form
`star (A b *ᵥ h b) ⬝ᵥ ((B_{-b} * M * Ψ⁻¹) *ᵥ (A b *ᵥ h b)) - (R b * (B_{-b} * M * Ψ⁻¹)).trace`. -/
theorem integral_norm_dotProduct_mulVec_mul_rank1ResolventWithout_le
    {L N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℝ} (ht : 0 < t) (A : α → Matrix (Fin L) (Fin N) ℂ)
    {R : α → Matrix (Fin L) (Fin L) ℂ} (hRA : ∀ a, R a = A a * (A a)ᴴ)
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    {e : α → ℝ} (he : ∀ a, 0 ≤ e a) (b : α)
    {cR : ℝ} (hcR : 0 ≤ cR) (hRb_le : ((cR : ℂ) • 1 - R b).PosSemidef)
    (M : Matrix (Fin L) (Fin L) ℂ) {cM : ℝ} (hcM : 0 ≤ cM)
    (hM_le : ((cM ^ 2 : ℝ) : ℂ) • 1 - Mᴴ * M |>.PosSemidef) :
    let Ψinv : Matrix (Fin L) (Fin L) ℂ := (rank1Psi t R p e)⁻¹
    let Bw : (α → Fin N → ℂ) → Matrix (Fin L) (Fin L) ℂ := fun h ↦ rank1ResolventWithout t A p h b
    let v : (α → Fin N → ℂ) → Fin L → ℂ := fun h ↦ A b *ᵥ h b
    Integrable
        (fun h : α → Fin N → ℂ ↦
          ‖star (v h) ⬝ᵥ ((Bw h * M * Ψinv) *ᵥ v h) - (R b * (Bw h * M * Ψinv)).trace‖)
        (Measure.pi fun _ : α ↦ ProbabilityTheory.standardComplexGaussianVectorMeasure (Fin N)) ∧
      ∫ h : α → Fin N → ℂ,
          ‖star (v h) ⬝ᵥ ((Bw h * M * Ψinv) *ᵥ v h) - (R b * (Bw h * M * Ψinv)).trace‖
          ∂(Measure.pi fun _ : α ↦
            ProbabilityTheory.standardComplexGaussianVectorMeasure (Fin N)) ≤
        t⁻¹ ^ 2 * cM * Real.sqrt (cR * (R b).trace.re) := by
  intro Ψinv Bw v
  have hR : ∀ a, (R a).PosSemidef := fun a ↦
    hRA a ▸ Matrix.posSemidef_self_mul_conjTranspose (A a)
  let μ_v := ProbabilityTheory.standardComplexGaussianVectorMeasure (Fin N)
  let f : (α → Fin N → ℂ) → ℝ := fun h ↦
    ‖star (v h) ⬝ᵥ ((Bw h * M * Ψinv) *ᵥ v h) - (R b * (Bw h * M * Ψinv)).trace‖
  have hf_meas : Measurable f := by
    have hcont : Continuous f := by
      have hBw : Continuous Bw := continuous_rank1ResolventWithout ht A hp b
      have hv : Continuous v := by
        refine continuous_pi fun i ↦ ?_
        simp only [v, Matrix.mulVec, dotProduct]
        fun_prop
      have hquad : Continuous (fun h ↦ star (v h) ⬝ᵥ ((Bw h * M * Ψinv) *ᵥ v h)) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply]
        fun_prop
      have htr : Continuous (fun h ↦ (R b * (Bw h * M * Ψinv)).trace) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        fun_prop
      exact (hquad.sub htr).norm
    exact hcont.measurable
  have hRb_tr_nonneg : 0 ≤ (R b).trace.re := (re_trace_nonneg_of_posSemidef (hR b)).1
  set C : ℝ := t⁻¹ ^ 2 * cM * Real.sqrt (cR * (R b).trace.re)
  have hC_nonneg : 0 ≤ C := by positivity
  have hslice (h : α → Fin N → ℂ) :
      let K : Matrix (Fin N) (Fin N) ℂ := (A b)ᴴ * Bw h * M * Ψinv * A b
      (∀ z, f (Function.update h b z) = ‖star z ⬝ᵥ K *ᵥ z - K.trace‖) ∧
        (Kᴴ * K).trace.re ≤ C ^ 2 := by
    intro K
    refine ⟨fun z ↦ ?_, ?_⟩
    · have hBw_upd : Bw (Function.update h b z) = Bw h :=
        rank1ResolventWithout_update_eq t A p h b z
      have hv_upd : v (Function.update h b z) = A b *ᵥ z := by
        simp only [v, Function.update_self]
      simp only [f, hBw_upd, hv_upd]
      have hq_eq : star (A b *ᵥ z) ⬝ᵥ ((Bw h * M * Ψinv) *ᵥ (A b *ᵥ z)) =
          star z ⬝ᵥ K *ᵥ z := by
        calc star (A b *ᵥ z) ⬝ᵥ ((Bw h * M * Ψinv) *ᵥ (A b *ᵥ z))
            = (star z ᵥ* (A b)ᴴ) ⬝ᵥ ((Bw h * M * Ψinv) *ᵥ (A b *ᵥ z)) := by
                rw [Matrix.star_mulVec]
          _ = star z ⬝ᵥ ((A b)ᴴ *ᵥ ((Bw h * M * Ψinv) *ᵥ (A b *ᵥ z))) :=
                (Matrix.dotProduct_mulVec _ _ _).symm
          _ = star z ⬝ᵥ K *ᵥ z := by
                simp only [K, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      have htr_eq : (R b * (Bw h * M * Ψinv)).trace = K.trace := by
        rw [hRA b, Matrix.mul_assoc (A b) (A b)ᴴ, Matrix.trace_mul_comm (A b)]
        simp only [K, Matrix.mul_assoc]
      rw [hq_eq, htr_eq]
    · exact trace_conjTranspose_mul_weighted_resolvent_le ht A hRA hR hp he b hcR
        hRb_le M cM hM_le h
  refine integral_update_le_of_bound hf_meas b C (fun h ↦ ?_) (fun h ↦ ?_)
  · simp_rw [(hslice h).1]
    set K := (A b)ᴴ * Bw h * M * Ψinv * A b
    have hmeas1 : Measurable (fun z : Fin N → ℂ ↦ ‖star z ⬝ᵥ K *ᵥ z - K.trace‖) := by
      have hcont : Continuous (fun z : Fin N → ℂ ↦ ‖star z ⬝ᵥ K *ᵥ z - K.trace‖) := by
        have h1 : Continuous (fun z : Fin N → ℂ ↦ star z ⬝ᵥ K *ᵥ z) := by
          simp only [dotProduct, Matrix.mulVec]
          fun_prop
        exact (h1.sub continuous_const).norm
      exact hcont.measurable
    have hL2 : MemLp (fun z : Fin N → ℂ ↦ ‖star z ⬝ᵥ K *ᵥ z - K.trace‖) 2 μ_v := by
      rw [memLp_two_iff_integrable_sq hmeas1.aestronglyMeasurable]
      exact integrable_norm_sq_dotProduct_mulVec_sub_trace_general K
    exact hL2.integrable one_le_two
  · simp_rw [(hslice h).1, Real.norm_of_nonneg (norm_nonneg _)]
    set K := (A b)ᴴ * Bw h * M * Ψinv * A b
    have hmeas1 : Measurable (fun z : Fin N → ℂ ↦ ‖star z ⬝ᵥ K *ᵥ z - K.trace‖) := by
      have hcont : Continuous (fun z : Fin N → ℂ ↦ ‖star z ⬝ᵥ K *ᵥ z - K.trace‖) := by
        have h1 : Continuous (fun z : Fin N → ℂ ↦ star z ⬝ᵥ K *ᵥ z) := by
          simp only [dotProduct, Matrix.mulVec]
          fun_prop
        exact (h1.sub continuous_const).norm
      exact hcont.measurable
    have hL2 : MemLp (fun z : Fin N → ℂ ↦ ‖star z ⬝ᵥ K *ᵥ z - K.trace‖) 2 μ_v := by
      rw [memLp_two_iff_integrable_sq hmeas1.aestronglyMeasurable]
      exact integrable_norm_sq_dotProduct_mulVec_sub_trace_general K
    have hle := MeasureTheory.integral_le_sqrt_integral_sq hL2
    rw [integral_norm_sq_dotProduct_mulVec_sub_trace_general K] at hle
    exact hle.trans ((Real.sqrt_le_sqrt (hslice h).2).trans_eq (Real.sqrt_sq hC_nonneg))

/-- Efron–Stein variance bound for the resolvent trace functional
`h ↦ (Ra * rank1Resolvent t A p h).trace.re` under the product standard complex Gaussian measure:
`Var(h ↦ (Ra * rank1Resolvent t A p h).trace.re) ≤
  2 * t⁻¹ ^ 4 * cRa ^ 2 * ∑ b', p b' ^ 2 * (R b').trace.re ^ 2`. -/
theorem variance_re_trace_mul_rank1Resolvent_le
    {L N : ℕ} {α : Type*} [Fintype α]
    {t : ℝ} (ht : 0 < t) (A : α → Matrix (Fin L) (Fin N) ℂ)
    {R : α → Matrix (Fin L) (Fin L) ℂ} (hRA : ∀ a, R a = A a * (A a)ᴴ)
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    {Ra : Matrix (Fin L) (Fin L) ℂ} (hRa : Ra.PosSemidef)
    {cRa : ℝ} (hcRa : 0 ≤ cRa) (hRa_le : ((cRa : ℂ) • 1 - Ra).PosSemidef) :
    let μ_h := Measure.pi fun _ : α ↦ ProbabilityTheory.standardComplexGaussianVectorMeasure (Fin N)
    let f : (α → Fin N → ℂ) → ℝ := fun h ↦ (Ra * rank1Resolvent t A p h).trace.re
    ∫ h, (f h - ∫ h', f h' ∂μ_h) ^ 2 ∂μ_h ≤
      2 * t⁻¹ ^ 4 * cRa ^ 2 * ∑ b' : α, p b' ^ 2 * (R b').trace.re ^ 2 := by
  classical
  intro μ_h f
  let μ_v := ProbabilityTheory.standardComplexGaussianVectorMeasure (Fin N)
  let μ : α → Measure (Fin N → ℂ) := fun _ ↦ μ_v
  have hf_meas : Measurable f := by
    have hB := continuous_rank1Resolvent ht A hp
    exact (Complex.continuous_re.comp (by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; fun_prop)).measurable
  have hf_bound (h : α → Fin N → ℂ) : |f h| ≤ t⁻¹ * Ra.trace.re := by
    rw [abs_of_nonneg (posSemidef_trace_mul_nonneg hRa
      (rank1Resolvent_posDef ht A hp h).posSemidef).1]
    exact re_trace_mul_le_smul_of_posSemidef_le (rank1Resolvent_le_smul_one ht A hp h) hRa
  have hf_L2 : MemLp f 2 μ_h :=
    MemLp.of_bound hf_meas.aestronglyMeasurable (t⁻¹ * Ra.trace.re) (ae_of_all _ hf_bound)
  let g : α → (α → Fin N → ℂ) → ℝ := fun b' h ↦ (Ra * rank1ResolventWithout t A p h b').trace.re
  have hg_inv (b' : α) (h : α → Fin N → ℂ) (z : Fin N → ℂ) :
      g b' (Function.update h b' z) = g b' h := by simp only [g, rank1ResolventWithout_update_eq]
  have hg_meas (b' : α) : Measurable (g b') := by
    have hBw := continuous_rank1ResolventWithout ht A hp b'
    exact (Complex.continuous_re.comp (by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; fun_prop)).measurable
  have hg_bound (b' : α) (h : α → Fin N → ℂ) : |g b' h| ≤ t⁻¹ * Ra.trace.re := by
    rw [abs_of_nonneg (posSemidef_trace_mul_nonneg hRa
      (rank1ResolventWithout_posDef ht A hp h b').posSemidef).1]
    exact re_trace_mul_le_smul_of_posSemidef_le (rank1ResolventWithout_le_smul_one ht A hp h b') hRa
  have hg_int (b' : α) : Integrable (fun h ↦ (f h - g b' h) ^ 2) μ_h := by
    refine (integrable_const ((2 * (t⁻¹ * Ra.trace.re)) ^ 2)).mono'
      ((hf_meas.sub (hg_meas b')).pow_const 2 |>.aestronglyMeasurable) (ae_of_all _ fun h ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : |f h - g b' h| ≤ 2 * (t⁻¹ * Ra.trace.re) := by
      have habs : |f h - g b' h| ≤ |f h| + |g b' h| := abs_sub _ _
      linarith [hf_bound h, hg_bound b' h]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hterm (b' : α) :
      ∫ h, (f h - g b' h) ^ 2 ∂μ_h ≤
        2 * t⁻¹ ^ 4 * cRa ^ 2 * (p b' ^ 2 * (R b').trace.re ^ 2) := by
    have hdiff_meas : Measurable (fun h ↦ (f h - g b' h) ^ 2) :=
      (hf_meas.sub (hg_meas b')).pow_const 2
    have hslice (h : α → Fin N → ℂ) :
        let Bw := rank1ResolventWithout t A p h b'
        let K : Matrix (Fin N) (Fin N) ℂ := (A b')ᴴ * Bw * Ra * Bw * A b'
        K.PosSemidef ∧
          (∀ z : Fin N → ℂ, (f (Function.update h b' z) - g b' (Function.update h b' z)) ^ 2 ≤
            p b' ^ 2 * (star z ⬝ᵥ K *ᵥ z).re ^ 2) ∧
          2 * p b' ^ 2 * K.trace.re ^ 2 ≤
            2 * t⁻¹ ^ 4 * cRa ^ 2 * (p b' ^ 2 * (R b').trace.re ^ 2) := by
      intro Bw K
      have hBw_psd := (rank1ResolventWithout_posDef ht A hp h b').posSemidef
      have hBw_herm : Bwᴴ = Bw := hBw_psd.isHermitian.eq
      have hBw_le := rank1ResolventWithout_le_smul_one ht A hp h b'
      have hK_psd : K.PosSemidef := by
        have h1 : (Bw * Ra * Bw).PosSemidef := by
          have h := hRa.mul_mul_conjTranspose_same Bw
          rwa [hBw_herm] at h
        have h2 : ((A b')ᴴ * (Bw * Ra * Bw) * A b').PosSemidef := by
          have h := h1.mul_mul_conjTranspose_same (A b')ᴴ
          rwa [Matrix.conjTranspose_conjTranspose] at h
        simpa only [K, Matrix.mul_assoc] using h2
      refine ⟨hK_psd, fun z ↦ ?_, ?_⟩
      · set hu := Function.update h b' z
        have hBw'_eq : rank1ResolventWithout t A p hu b' = Bw :=
          rank1ResolventWithout_update_eq t A p h b' z
        set v := A b' *ᵥ z
        have hv_eq : A b' *ᵥ hu b' = v := by simp only [hu, Function.update_self, v]
        set q := (star v ⬝ᵥ (Bw *ᵥ v)).re
        set w : Fin L → ℂ := ((Real.sqrt (p b' / (1 + p b' * q)) : ℝ) : ℂ) • (Bw *ᵥ v)
        have hdiff_raw := rank1ResolventWithout_sub_rank1Resolvent_eq ht A hp hu b'
        have hdiff : Bw - rank1Resolvent t A p hu = Matrix.vecMulVec w (star w) := by
          simpa only [hBw'_eq, hv_eq, Bw, v, q, w] using hdiff_raw
        have htr : g b' hu - f hu = (star w ⬝ᵥ (Ra *ᵥ w)).re := by
          have htr_c : (Ra * Bw).trace - (Ra * rank1Resolvent t A p hu).trace =
              star w ⬝ᵥ (Ra *ᵥ w) := by
            rw [← Matrix.trace_sub, ← Matrix.mul_sub, hdiff, trace_mul_vecMulVec_eq]
          simpa only [g, f, hBw'_eq, Complex.sub_re] using congrArg Complex.re htr_c
        have hquad_K :
            (star z ⬝ᵥ K *ᵥ z).re = (star (Bw *ᵥ v) ⬝ᵥ (Ra *ᵥ (Bw *ᵥ v))).re := by
          congr 1
          calc star z ⬝ᵥ K *ᵥ z
              = star z ⬝ᵥ ((A b')ᴴ *ᵥ (Bw *ᵥ (Ra *ᵥ (Bw *ᵥ (A b' *ᵥ z))))) := by
                  simp only [K, Matrix.mul_assoc, Matrix.mulVec_mulVec]
            _ = (star z ᵥ* (A b')ᴴ) ⬝ᵥ (Bw *ᵥ (Ra *ᵥ (Bw *ᵥ v))) := by
                  rw [Matrix.dotProduct_mulVec]
            _ = star v ⬝ᵥ (Bw *ᵥ (Ra *ᵥ (Bw *ᵥ v))) := by
                  rw [← Matrix.star_mulVec]
            _ = (star v ᵥ* Bw) ⬝ᵥ (Ra *ᵥ (Bw *ᵥ v)) :=
                  Matrix.dotProduct_mulVec _ _ _
            _ = star (Bw *ᵥ v) ⬝ᵥ (Ra *ᵥ (Bw *ᵥ v)) := by
                  rw [Matrix.star_mulVec Bw v, hBw_herm]
        have hquad_w : (star w ⬝ᵥ (Ra *ᵥ w)).re =
            (p b' / (1 + p b' * q)) * (star z ⬝ᵥ K *ᵥ z).re := by
          rw [hquad_K]
          simp only [w, star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_smul,
            smul_dotProduct, dotProduct_smul, smul_eq_mul]
          have hq_nonneg : 0 ≤ q := hBw_psd.re_dotProduct_nonneg v
          have hden_pos : 0 < 1 + p b' * q := by nlinarith [hp b']
          have hsq : Real.sqrt (p b' / (1 + p b' * q)) * Real.sqrt (p b' / (1 + p b' * q)) =
              p b' / (1 + p b' * q) := Real.mul_self_sqrt (div_nonneg (hp b') hden_pos.le)
          have h1 : ((Real.sqrt (p b' / (1 + p b' * q)) : ℂ) *
              ((Real.sqrt (p b' / (1 + p b' * q)) : ℂ) *
                (star (Bw *ᵥ v) ⬝ᵥ (Ra *ᵥ (Bw *ᵥ v))))) =
              ((p b' / (1 + p b' * q) : ℝ) : ℂ) * (star (Bw *ᵥ v) ⬝ᵥ (Ra *ᵥ (Bw *ᵥ v))) := by
            calc _ = (((Real.sqrt (p b' / (1 + p b' * q)) *
                    Real.sqrt (p b' / (1 + p b' * q)) : ℝ) : ℂ)) *
                    (star (Bw *ᵥ v) ⬝ᵥ (Ra *ᵥ (Bw *ᵥ v))) := by push_cast; ring
              _ = ((p b' / (1 + p b' * q) : ℝ) : ℂ) *
                    (star (Bw *ᵥ v) ⬝ᵥ (Ra *ᵥ (Bw *ᵥ v))) := by rw [hsq]
          rw [h1, Complex.re_ofReal_mul]
        have hq_nonneg : 0 ≤ q := hBw_psd.re_dotProduct_nonneg v
        have hden_ge : 1 ≤ 1 + p b' * q := le_add_of_nonneg_right (mul_nonneg (hp b') hq_nonneg)
        have hK_nonneg : 0 ≤ (star z ⬝ᵥ K *ᵥ z).re := hK_psd.re_dotProduct_nonneg z
        have hdiff_nonneg : 0 ≤ g b' hu - f hu := htr ▸ hRa.re_dotProduct_nonneg w
        have hdiff_le : g b' hu - f hu ≤ p b' * (star z ⬝ᵥ K *ᵥ z).re := by
          rw [htr, hquad_w]
          exact mul_le_mul_of_nonneg_right (div_le_self (hp b') hden_ge) hK_nonneg
        rw [show (f hu - g b' hu) ^ 2 = (g b' hu - f hu) ^ 2 by ring]
        calc (g b' hu - f hu) ^ 2 ≤ (p b' * (star z ⬝ᵥ K *ᵥ z).re) ^ 2 :=
              pow_le_pow_left₀ hdiff_nonneg hdiff_le 2
          _ = p b' ^ 2 * (star z ⬝ᵥ K *ᵥ z).re ^ 2 := by ring
      · have hBw2 : (((t⁻¹ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - Bw * Bw).PosSemidef :=
          posSemidef_mul_self_le hBw_psd (inv_nonneg.2 ht.le) hBw_le
        have h1 : K.trace.re ≤ cRa * ((Bw * A b')ᴴ * (Bw * A b')).trace.re := by
          have hstep := posSemidef_trace_conjTranspose_mul_le hRa_le (Bw * A b')
          rwa [show (Bw * A b')ᴴ * Ra * (Bw * A b') = K by
            simp only [K, Matrix.conjTranspose_mul, hBw_herm, Matrix.mul_assoc]] at hstep
        have h2 :
            ((Bw * A b')ᴴ * (Bw * A b')).trace.re ≤ t⁻¹ ^ 2 * ((A b')ᴴ * A b').trace.re := by
          have hstep := posSemidef_trace_conjTranspose_mul_le hBw2 (A b')
          rwa [show (A b')ᴴ * (Bw * Bw) * A b' = (Bw * A b')ᴴ * (Bw * A b') by
            simp only [Matrix.conjTranspose_mul, hBw_herm, Matrix.mul_assoc]] at hstep
        have h3 : ((A b')ᴴ * A b').trace.re = (R b').trace.re := by
          rw [hRA b', Matrix.trace_mul_comm]
        have hK_nonneg : 0 ≤ K.trace.re := (re_trace_nonneg_of_posSemidef hK_psd).1
        have hK_le : K.trace.re ≤ t⁻¹ ^ 2 * cRa * (R b').trace.re := by
          calc K.trace.re ≤ cRa * ((Bw * A b')ᴴ * (Bw * A b')).trace.re := h1
            _ ≤ cRa * (t⁻¹ ^ 2 * ((A b')ᴴ * A b').trace.re) :=
                mul_le_mul_of_nonneg_left h2 hcRa
            _ = t⁻¹ ^ 2 * cRa * (R b').trace.re := by rw [h3]; ring
        have hK_sq := pow_le_pow_left₀ hK_nonneg hK_le 2
        calc 2 * p b' ^ 2 * K.trace.re ^ 2
            ≤ 2 * p b' ^ 2 * (t⁻¹ ^ 2 * cRa * (R b').trace.re) ^ 2 :=
                mul_le_mul_of_nonneg_left hK_sq (by positivity)
          _ = 2 * t⁻¹ ^ 4 * cRa ^ 2 * (p b' ^ 2 * (R b').trace.re ^ 2) := by ring
    refine (integral_update_le_of_bound hdiff_meas b'
      (2 * t⁻¹ ^ 4 * cRa ^ 2 * (p b' ^ 2 * (R b').trace.re ^ 2)) (fun h ↦ ?_) (fun h ↦ ?_)).2
    · refine (integrable_const ((2 * (t⁻¹ * Ra.trace.re)) ^ 2)).mono' ?_ (ae_of_all _ fun z ↦ ?_)
      · exact ((hf_meas.sub (hg_meas b')).pow_const 2).comp
          (measurable_update'.comp measurable_prodMk_left) |>.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : |f (Function.update h b' z) - g b' (Function.update h b' z)| ≤
            2 * (t⁻¹ * Ra.trace.re) := by
          have habs := abs_sub (f (Function.update h b' z)) (g b' (Function.update h b' z))
          linarith [hf_bound (Function.update h b' z), hg_bound b' (Function.update h b' z)]
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    · simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
      set Bw := rank1ResolventWithout t A p h b'
      set K : Matrix (Fin N) (Fin N) ℂ := (A b')ᴴ * Bw * Ra * Bw * A b'
      have hK_psd : K.PosSemidef := (hslice h).1
      have hquad_re_eq (z : Fin N → ℂ) : ((star z ⬝ᵥ K *ᵥ z).re : ℂ) = star z ⬝ᵥ K *ᵥ z := by
        rw [← Complex.conj_eq_iff_re, ← Complex.star_def, (Matrix.star_dotProduct (K *ᵥ z) z).symm,
          Matrix.star_mulVec, hK_psd.isHermitian.eq, Matrix.dotProduct_mulVec]
      have hK_int : Integrable (fun z : Fin N → ℂ ↦ (star z ⬝ᵥ K *ᵥ z).re ^ 2) μ_v := by
        have h_eq (z : Fin N → ℂ) : (star z ⬝ᵥ K *ᵥ z).re ^ 2 = ‖star z ⬝ᵥ K *ᵥ z‖ ^ 2 := by
          nth_rw 2 [← hquad_re_eq z]
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        simp_rw [h_eq]
        exact ProbabilityTheory.integrable_norm_sq_dotProduct_mulVec_standardComplexGaussianVector K
      have hint1 :
          ∫ z : Fin N → ℂ, (f (Function.update h b' z) - g b' (Function.update h b' z)) ^ 2 ∂μ_v ≤
          ∫ z : Fin N → ℂ, p b' ^ 2 * (star z ⬝ᵥ K *ᵥ z).re ^ 2 ∂μ_v :=
        integral_mono_of_nonneg (ae_of_all _ fun z ↦ sq_nonneg _) (hK_int.const_mul _)
          (ae_of_all _ (hslice h).2.1)
      rw [integral_const_mul] at hint1
      have hint2 := mul_le_mul_of_nonneg_left
        (ProbabilityTheory.integral_re_dotProduct_mulVec_sq_le hK_psd) (sq_nonneg (p b'))
      have hint3 : p b' ^ 2 * (2 * K.trace.re ^ 2) = 2 * p b' ^ 2 * K.trace.re ^ 2 := by ring
      exact hint1.trans (hint2.trans (hint3 ▸ (hslice h).2.2))
  calc ∫ h, (f h - ∫ h', f h' ∂μ_h) ^ 2 ∂μ_h
      ≤ ∑ b' : α, ∫ h, (f h - g b' h) ^ 2 ∂μ_h :=
          ProbabilityTheory.variance_pi_le_of_update_invariant μ hf_meas hf_L2 g hg_inv hg_int
    _ ≤ ∑ b' : α, 2 * t⁻¹ ^ 4 * cRa ^ 2 * (p b' ^ 2 * (R b').trace.re ^ 2) :=
          Finset.sum_le_sum fun b' _ ↦ hterm b'
    _ = 2 * t⁻¹ ^ 4 * cRa ^ 2 * ∑ b' : α, p b' ^ 2 * (R b').trace.re ^ 2 := by
          rw [← Finset.mul_sum]

/-! ### 2. Non-asymptotic trace concentration and fixed-point error bounds -/

private lemma sherman_morrison_vec_norm_le {L N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℝ} (ht : 0 < t) (A : α → Matrix (Fin L) (Fin N) ℂ)
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (h : α → Fin N → ℂ) (b : α) :
    let Bw := rank1ResolventWithout t A p h b
    let v := A b *ᵥ h b
    let q := (star v ⬝ᵥ (Bw *ᵥ v)).re
    let z : Fin L → ℂ := ((Real.sqrt (p b / (1 + p b * q)) : ℝ) : ℂ) • (Bw *ᵥ v)
    (star z ⬝ᵥ z).re ≤ t⁻¹ := by
  intro Bw v q z
  have hBw_psd := (rank1ResolventWithout_posDef ht A hp h b).posSemidef
  have hBw_le := rank1ResolventWithout_le_smul_one ht A hp h b
  have hq_nonneg : 0 ≤ q := hBw_psd.re_dotProduct_nonneg v
  have hden_pos : 0 < 1 + p b * q := by nlinarith [hp b]
  have hsq : Real.sqrt (p b / (1 + p b * q)) * Real.sqrt (p b / (1 + p b * q)) =
      p b / (1 + p b * q) := Real.mul_self_sqrt (div_nonneg (hp b) hden_pos.le)
  have hdot_z :
      (star z ⬝ᵥ z).re = (p b / (1 + p b * q)) * (star (Bw *ᵥ v) ⬝ᵥ (Bw *ᵥ v)).re := by
    simp only [z, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, hsq,
      Complex.re_ofReal_mul]
  have hBw_quad : (star (Bw *ᵥ v) ⬝ᵥ (Bw *ᵥ v)).re ≤ t⁻¹ * q := by
    set S := CFC.sqrt Bw
    have hsqS : S * S = Bw := CFC.sqrt_mul_sqrt_self Bw hBw_psd.nonneg
    have hSh : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Bw)).1.eq
    have hpsd_diff : (((t⁻¹ : ℝ) : ℂ) • Bw - Bw * Bw).PosSemidef := by
      have h3 : S * (((t⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - Bw) * Sᴴ =
          ((t⁻¹ : ℝ) : ℂ) • Bw - Bw * Bw := by
        rw [hSh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          hsqS, show S * Bw * S = Bw * Bw by rw [← hsqS]; simp only [Matrix.mul_assoc]]
      exact h3 ▸ hBw_le.mul_mul_conjTranspose_same S
    have hv_quad := hpsd_diff.re_dotProduct_nonneg v
    have hdot_Bw : star (Bw *ᵥ v) ⬝ᵥ (Bw *ᵥ v) = star v ⬝ᵥ (Bw *ᵥ (Bw *ᵥ v)) := by
      rw [Matrix.star_mulVec Bw v, hBw_psd.isHermitian.eq, ← Matrix.dotProduct_mulVec]
    change 0 ≤ (star v ⬝ᵥ ((((t⁻¹ : ℝ) : ℂ) • Bw - Bw * Bw) *ᵥ v)).re at hv_quad
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, ← Matrix.mulVec_mulVec,
      ← hdot_Bw] at hv_quad
    linarith
  have hfrac_le : p b * q / (1 + p b * q) ≤ 1 :=
    (div_le_one hden_pos).2 (le_add_of_nonneg_left zero_le_one)
  calc (star z ⬝ᵥ z).re
      = (p b / (1 + p b * q)) * (star (Bw *ᵥ v) ⬝ᵥ (Bw *ᵥ v)).re := hdot_z
    _ ≤ (p b / (1 + p b * q)) * (t⁻¹ * q) :=
        mul_le_mul_of_nonneg_left hBw_quad (div_nonneg (hp b) hden_pos.le)
    _ = t⁻¹ * (p b * q / (1 + p b * q)) := by ring
    _ ≤ t⁻¹ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hfrac_le (inv_nonneg.2 ht.le)

/-- Operator-norm leave-one-out trace perturbation bound: if `(cR : ℂ) • 1 - Ra ≽ 0`, then
`|(Ra * rank1ResolventWithout t A p h b).trace.re - (Ra * rank1Resolvent t A p h).trace.re| ≤
  t⁻¹ * cR`. -/
theorem abs_re_trace_mul_rank1ResolventWithout_sub_le_of_le
    {L N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℝ} (ht : 0 < t) (A : α → Matrix (Fin L) (Fin N) ℂ)
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (h : α → Fin N → ℂ) (b : α)
    {Ra : Matrix (Fin L) (Fin L) ℂ} (hRa : Ra.PosSemidef)
    {cR : ℝ} (hcR : 0 ≤ cR) (hRa_le : ((cR : ℂ) • 1 - Ra).PosSemidef) :
    |(Ra * rank1ResolventWithout t A p h b).trace.re -
        (Ra * rank1Resolvent t A p h).trace.re| ≤
      t⁻¹ * cR := by
  set Bw := rank1ResolventWithout t A p h b
  set B := rank1Resolvent t A p h
  set v := A b *ᵥ h b
  set q := (star v ⬝ᵥ (Bw *ᵥ v)).re
  set z : Fin L → ℂ := ((Real.sqrt (p b / (1 + p b * q)) : ℝ) : ℂ) • (Bw *ᵥ v)
  have hdiff := rank1ResolventWithout_sub_rank1Resolvent_eq ht A hp h b
  change Bw - B = Matrix.vecMulVec z (star z) at hdiff
  have htr_re : (Ra * Bw).trace.re - (Ra * B).trace.re = (star z ⬝ᵥ (Ra *ᵥ z)).re := by
    have htr : (Ra * Bw).trace - (Ra * B).trace = star z ⬝ᵥ (Ra *ᵥ z) := by
      rw [← Matrix.trace_sub, ← Matrix.mul_sub, hdiff, trace_mul_vecMulVec_eq]
    simpa only [Complex.sub_re] using congrArg Complex.re htr
  have hnonneg : 0 ≤ (star z ⬝ᵥ (Ra *ᵥ z)).re := hRa.re_dotProduct_nonneg z
  have hquad_le : (star z ⬝ᵥ (Ra *ᵥ z)).re ≤ cR * (star z ⬝ᵥ z).re := by
    have hq := hRa_le.re_dotProduct_nonneg z
    change 0 ≤ (star z ⬝ᵥ (((cR : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - Ra) *ᵥ z)).re at hq
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at hq
    linarith
  rw [htr_re, abs_of_nonneg hnonneg, mul_comm t⁻¹]
  exact hquad_le.trans
    (mul_le_mul_of_nonneg_left (sherman_morrison_vec_norm_le ht A hp h b) hcR)

/-- Zero-mean centering identity for leave-one-out quadratic forms with an arbitrary deterministic
multiplier `D`: conditioning on the coordinates other than `b`,
`star (A b *ᵥ h b) ⬝ᵥ ((B_{-b} * D) *ᵥ (A b *ᵥ h b)) - (R b * (B_{-b} * D)).trace` has expectation
`0` under the product standard complex Gaussian vector measure. -/
theorem integral_dotProduct_mulVec_rank1ResolventWithout_sub_trace_eq_zero
    {L N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℝ} (ht : 0 < t) (A : α → Matrix (Fin L) (Fin N) ℂ)
    {R : α → Matrix (Fin L) (Fin L) ℂ} (hRA : ∀ a, R a = A a * (A a)ᴴ)
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (b : α)
    (D : Matrix (Fin L) (Fin L) ℂ) :
    let μ_h := Measure.pi fun _ : α ↦ ProbabilityTheory.standardComplexGaussianVectorMeasure (Fin N)
    let Bw : (α → Fin N → ℂ) → Matrix (Fin L) (Fin L) ℂ := fun h ↦ rank1ResolventWithout t A p h b
    let v : (α → Fin N → ℂ) → Fin L → ℂ := fun h ↦ A b *ᵥ h b
    Integrable
        (fun h : α → Fin N → ℂ ↦
          star (v h) ⬝ᵥ ((Bw h * D) *ᵥ v h) - (R b * (Bw h * D)).trace) μ_h ∧
      ∫ h : α → Fin N → ℂ,
          (star (v h) ⬝ᵥ ((Bw h * D) *ᵥ v h) - (R b * (Bw h * D)).trace) ∂μ_h = 0 := by
  intro μ_h Bw v
  let μ_v := ProbabilityTheory.standardComplexGaussianVectorMeasure (Fin N)
  let μ : α → Measure (Fin N → ℂ) := fun _ ↦ μ_v
  let g : (α → Fin N → ℂ) → ℂ := fun h ↦
    star (v h) ⬝ᵥ ((Bw h * D) *ᵥ v h) - (R b * (Bw h * D)).trace
  have hg_cont : Continuous g := by
    have hBw : Continuous Bw := continuous_rank1ResolventWithout ht A hp b
    have hv : Continuous v := by
      refine continuous_pi fun i ↦ ?_
      simp only [v, Matrix.mulVec, dotProduct]
      fun_prop
    have hquad : Continuous (fun h ↦ star (v h) ⬝ᵥ ((Bw h * D) *ᵥ v h)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply]
      fun_prop
    have htr : Continuous (fun h ↦ (R b * (Bw h * D)).trace) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      fun_prop
    exact hquad.sub htr
  have hRb_psd : (R b).PosSemidef := hRA b ▸ Matrix.posSemidef_self_mul_conjTranspose (A b)
  set cR₀ : ℝ := (R b).trace.re
  have hcR₀ : 0 ≤ cR₀ := (re_trace_nonneg_of_posSemidef hRb_psd).1
  have hRb_le : ((cR₀ : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - R b).PosSemidef :=
    posSemidef_le_trace_smul_one hRb_psd
  have hDD_psd : (Dᴴ * D).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self D
  set cD : ℝ := Real.sqrt (Dᴴ * D).trace.re
  have hcD : 0 ≤ cD := Real.sqrt_nonneg _
  have hD_le : (((cD ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - Dᴴ * D).PosSemidef := by
    rw [Real.sq_sqrt (re_trace_nonneg_of_posSemidef hDD_psd).1]
    exact posSemidef_le_trace_smul_one hDD_psd
  have hslice_eq (h : α → Fin N → ℂ) (z : Fin N → ℂ) :
      let K : Matrix (Fin N) (Fin N) ℂ := (A b)ᴴ * Bw h * D * A b
      g (Function.update h b z) = star z ⬝ᵥ K *ᵥ z - K.trace := by
    intro K
    have hBw_upd : Bw (Function.update h b z) = Bw h :=
      rank1ResolventWithout_update_eq t A p h b z
    have hv_upd : v (Function.update h b z) = A b *ᵥ z := by simp only [v, Function.update_self]
    simp only [g, hBw_upd, hv_upd]
    have hq_eq : star (A b *ᵥ z) ⬝ᵥ ((Bw h * D) *ᵥ (A b *ᵥ z)) = star z ⬝ᵥ K *ᵥ z := by
      calc star (A b *ᵥ z) ⬝ᵥ ((Bw h * D) *ᵥ (A b *ᵥ z))
          = (star z ᵥ* (A b)ᴴ) ⬝ᵥ ((Bw h * D) *ᵥ (A b *ᵥ z)) := by rw [Matrix.star_mulVec]
        _ = star z ⬝ᵥ ((A b)ᴴ *ᵥ ((Bw h * D) *ᵥ (A b *ᵥ z))) :=
              (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star z ⬝ᵥ K *ᵥ z := by simp only [K, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    have htr_eq : (R b * (Bw h * D)).trace = K.trace := by
      rw [hRA b, Matrix.mul_assoc (A b) (A b)ᴴ, Matrix.trace_mul_comm (A b)]
      simp only [K, Matrix.mul_assoc]
    rw [hq_eq, htr_eq]
  have hg_norm_int : Integrable (fun h ↦ ‖g h‖) μ_h := by
    set Cg : ℝ := t⁻¹ * cD * Real.sqrt (cR₀ * (R b).trace.re)
    refine (integral_update_le_of_bound hg_cont.norm.measurable b Cg (fun h ↦ ?_) (fun h ↦ ?_)).1
    · simp_rw [hslice_eq h]
      set K := (A b)ᴴ * Bw h * D * A b
      have hmeas1 : Measurable (fun z : Fin N → ℂ ↦ ‖star z ⬝ᵥ K *ᵥ z - K.trace‖) :=
        ((by simp only [dotProduct, Matrix.mulVec]; fun_prop :
          Continuous fun z : Fin N → ℂ ↦ star z ⬝ᵥ K *ᵥ z).sub continuous_const |>.norm).measurable
      have hL2 : MemLp (fun z : Fin N → ℂ ↦ ‖star z ⬝ᵥ K *ᵥ z - K.trace‖) 2 μ_v := by
        rw [memLp_two_iff_integrable_sq hmeas1.aestronglyMeasurable]
        exact integrable_norm_sq_dotProduct_mulVec_sub_trace_general K
      exact hL2.integrable one_le_two
    · simp_rw [hslice_eq h, Real.norm_of_nonneg (norm_nonneg _)]
      set K := (A b)ᴴ * Bw h * D * A b
      have hmeas1 : Measurable (fun z : Fin N → ℂ ↦ ‖star z ⬝ᵥ K *ᵥ z - K.trace‖) :=
        ((by simp only [dotProduct, Matrix.mulVec]; fun_prop :
          Continuous fun z : Fin N → ℂ ↦ star z ⬝ᵥ K *ᵥ z).sub continuous_const |>.norm).measurable
      have hL2 : MemLp (fun z : Fin N → ℂ ↦ ‖star z ⬝ᵥ K *ᵥ z - K.trace‖) 2 μ_v := by
        rw [memLp_two_iff_integrable_sq hmeas1.aestronglyMeasurable]
        exact integrable_norm_sq_dotProduct_mulVec_sub_trace_general K
      have hBw_psd := (rank1ResolventWithout_posDef ht A hp h b).posSemidef
      have hBw_herm : (Bw h)ᴴ = Bw h := hBw_psd.isHermitian.eq
      have hBw2 :
          (((t⁻¹ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - Bw h * Bw h).PosSemidef :=
        posSemidef_mul_self_le hBw_psd (inv_nonneg.2 ht.le)
          (rank1ResolventWithout_le_smul_one ht A hp h b)
      have hKK_le : (Kᴴ * K).trace.re ≤ Cg ^ 2 := by
        have hKK :
            (Kᴴ * K).trace.re = ((D * A b)ᴴ * (Bw h * R b * Bw h) * (D * A b)).trace.re := by
          congr 1
          simp only [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            hBw_herm, hRA b, Matrix.mul_assoc]
        have h1 : ((D * A b)ᴴ * (Bw h * R b * Bw h) * (D * A b)).trace.re ≤
            cR₀ * ((D * A b)ᴴ * (Bw h * Bw h) * (D * A b)).trace.re := by
          have hstep := posSemidef_trace_conjTranspose_mul_le hRb_le (Bw h * (D * A b))
          simpa only [Matrix.conjTranspose_mul, hBw_herm, Matrix.mul_assoc] using hstep
        have h2 : ((D * A b)ᴴ * (Bw h * Bw h) * (D * A b)).trace.re ≤
            t⁻¹ ^ 2 * ((D * A b)ᴴ * (D * A b)).trace.re :=
          posSemidef_trace_conjTranspose_mul_le hBw2 (D * A b)
        have h3 : ((D * A b)ᴴ * (D * A b)).trace.re ≤ cD ^ 2 * ((A b)ᴴ * A b).trace.re := by
          have hstep := posSemidef_trace_conjTranspose_mul_le hD_le (A b)
          simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hstep
        have h4 : ((A b)ᴴ * A b).trace.re = (R b).trace.re := by
          rw [hRA b, Matrix.trace_mul_comm]
        have hCg_sq : Cg ^ 2 = cR₀ * (t⁻¹ ^ 2 * (cD ^ 2 * (R b).trace.re)) := by
          dsimp only [Cg]
          rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hcR₀ hcR₀)]
          ring
        rw [hKK, hCg_sq]
        exact h1.trans (mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_left (h3.trans_eq (by rw [h4])) (sq_nonneg _))) hcR₀)
      have hle := MeasureTheory.integral_le_sqrt_integral_sq hL2
      rw [integral_norm_sq_dotProduct_mulVec_sub_trace_general K] at hle
      have hCg_nn : 0 ≤ Cg := by positivity
      exact hle.trans ((Real.sqrt_le_sqrt hKK_le).trans_eq (Real.sqrt_sq hCg_nn))
  have hg_int : Integrable g μ_h := hg_norm_int.mono' hg_cont.aestronglyMeasurable
    (ae_of_all _ fun h ↦ le_rfl)
  refine ⟨hg_int, ?_⟩
  rw [← TauCeti.integral_integral_update_pi μ b hg_int]
  refine integral_eq_zero_of_ae (ae_of_all _ fun h ↦ ?_)
  rw [Pi.zero_apply]
  simp_rw [hslice_eq h]
  set K := (A b)ᴴ * Bw h * D * A b
  rw [integral_sub (ProbabilityTheory.integrable_dotProduct_mulVec_standardComplexGaussianVector K)
      (integrable_const K.trace),
    ProbabilityTheory.integral_dotProduct_mulVec_standardComplexGaussianVector K,
    integral_const, probReal_univ, one_smul, sub_self]

/-- $L^2$ concentration of the leave-one-out quadratic form
`q b h = (star (A b *ᵥ h b) ⬝ᵥ (rank1ResolventWithout t A p h b *ᵥ (A b *ᵥ h b))).re` around the
expected full-resolvent trace `eTilde b = ∫ h', (R b * rank1Resolvent t A p h').trace.re ∂μ_h`. -/
theorem integral_norm_sq_sub_mean_trace_rank1Resolvent_le
    {L N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℝ} (ht : 0 < t) (A : α → Matrix (Fin L) (Fin N) ℂ)
    {R : α → Matrix (Fin L) (Fin L) ℂ} (hRA : ∀ a, R a = A a * (A a)ᴴ)
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (b : α)
    {cR : ℝ} (hcR : 0 ≤ cR) (hRb_le : ((cR : ℂ) • 1 - R b).PosSemidef) :
    let μ_h := Measure.pi fun _ : α ↦ ProbabilityTheory.standardComplexGaussianVectorMeasure (Fin N)
    let q : (α → Fin N → ℂ) → ℝ := fun h ↦
      (star (A b *ᵥ h b) ⬝ᵥ (rank1ResolventWithout t A p h b *ᵥ (A b *ᵥ h b))).re
    let eTilde : ℝ := ∫ h', (R b * rank1Resolvent t A p h').trace.re ∂μ_h
    MemLp (fun h ↦ q h - eTilde) 2 μ_h ∧
      ∫ h, (q h - eTilde) ^ 2 ∂μ_h ≤
        3 * (t⁻¹ ^ 2 * (R b * R b).trace.re + (t⁻¹ * cR) ^ 2 +
          2 * t⁻¹ ^ 4 * cR ^ 2 * ∑ b' : α, p b' ^ 2 * (R b').trace.re ^ 2) := by
  intro μ_h q eTilde
  have hRb_psd : (R b).PosSemidef := hRA b ▸ Matrix.posSemidef_self_mul_conjTranspose (A b)
  let two : (α → Fin N → ℂ) → ℝ := fun h ↦ (R b * rank1ResolventWithout t A p h b).trace.re
  let tfull : (α → Fin N → ℂ) → ℝ := fun h ↦ (R b * rank1Resolvent t A p h).trace.re
  have hq_cont : Continuous q := by
    have hBw := continuous_rank1ResolventWithout ht A hp b
    have hv : Continuous (fun h : α → Fin N → ℂ ↦ A b *ᵥ h b) :=
      continuous_pi fun i ↦ by simp only [Matrix.mulVec, dotProduct]; fun_prop
    have hquad : Continuous (fun h ↦
        star (A b *ᵥ h b) ⬝ᵥ (rank1ResolventWithout t A p h b *ᵥ (A b *ᵥ h b))) := by
      simp only [dotProduct, Matrix.mulVec]; fun_prop
    exact Complex.continuous_re.comp hquad
  obtain ⟨hint1, hle1⟩ :=
    integral_norm_sq_dotProduct_mulVec_rank1ResolventWithout_le ht A hRA hp b
  have htfull_cont : Continuous tfull := by
    have hB := continuous_rank1Resolvent ht A hp
    have htr : Continuous (fun h ↦ (R b * rank1Resolvent t A p h).trace) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; fun_prop
    exact Complex.continuous_re.comp htr
  have htfull_L2 : MemLp (fun h ↦ tfull h - eTilde) 2 μ_h := by
    refine MemLp.of_bound (htfull_cont.sub continuous_const).aestronglyMeasurable
      (2 * (t⁻¹ * (R b).trace.re)) (ae_of_all _ fun h ↦ ?_)
    have hb1 : ∀ h', |tfull h'| ≤ t⁻¹ * (R b).trace.re := fun h' ↦ by
      have hB_psd := (rank1Resolvent_posDef ht A hp h').posSemidef
      rw [abs_of_nonneg (posSemidef_trace_mul_nonneg hRb_psd hB_psd).1]
      exact re_trace_mul_le_smul_of_posSemidef_le (rank1Resolvent_le_smul_one ht A hp h') hRb_psd
    have he_le : |eTilde| ≤ t⁻¹ * (R b).trace.re := by
      have h1 : ‖∫ h', tfull h' ∂μ_h‖ ≤ ∫ h', ‖tfull h'‖ ∂μ_h :=
        norm_integral_le_integral_norm tfull
      rw [Real.norm_eq_abs] at h1
      refine h1.trans ?_
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrable_const (t⁻¹ * (R b).trace.re)) (ae_of_all _ fun h' ↦ ?_)).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
      simpa only [Real.norm_eq_abs] using hb1 h'
    rw [Real.norm_eq_abs]
    linarith [abs_sub (tfull h) eTilde, hb1 h]
  have hint3 : Integrable (fun h ↦ (tfull h - eTilde) ^ 2) μ_h :=
    htfull_L2.integrable_sq
  have hle3 : ∫ h, (tfull h - eTilde) ^ 2 ∂μ_h ≤
      2 * t⁻¹ ^ 4 * cR ^ 2 * ∑ b' : α, p b' ^ 2 * (R b').trace.re ^ 2 :=
    variance_re_trace_mul_rank1Resolvent_le ht A hRA hp hRb_psd hcR hRb_le
  let f1 : (α → Fin N → ℂ) → ℝ := fun h ↦
    ‖star (A b *ᵥ h b) ⬝ᵥ (rank1ResolventWithout t A p h b *ᵥ (A b *ᵥ h b)) -
      (R b * rank1ResolventWithout t A p h b).trace‖ ^ 2
  change Integrable f1 μ_h at hint1
  change ∫ h, f1 h ∂μ_h ≤ t⁻¹ ^ 2 * (R b * R b).trace.re at hle1
  have hpt (h : α → Fin N → ℂ) :
      (q h - eTilde) ^ 2 ≤
        3 * f1 h + 3 * (t⁻¹ * cR) ^ 2 + 3 * (tfull h - eTilde) ^ 2 := by
    have hre_le : |q h - two h| ≤
        ‖star (A b *ᵥ h b) ⬝ᵥ (rank1ResolventWithout t A p h b *ᵥ (A b *ᵥ h b)) -
          (R b * rank1ResolventWithout t A p h b).trace‖ := by
      have hsub := Complex.abs_re_le_norm
        (star (A b *ᵥ h b) ⬝ᵥ (rank1ResolventWithout t A p h b *ᵥ (A b *ᵥ h b)) -
          (R b * rank1ResolventWithout t A p h b).trace)
      simpa only [q, two, Complex.sub_re] using hsub
    have hre_sq : (q h - two h) ^ 2 ≤ f1 h := by
      simpa only [f1, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hre_le 2
    have hloo_le :=
      abs_re_trace_mul_rank1ResolventWithout_sub_le_of_le ht A hp h b hRb_psd hcR hRb_le
    have hloo_sq : (two h - tfull h) ^ 2 ≤ (t⁻¹ * cR) ^ 2 := by
      simpa only [two, tfull, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hloo_le 2
    have hsplit : q h - eTilde = (q h - two h) + (two h - tfull h) + (tfull h - eTilde) := by ring
    have h3sq : ((q h - two h) + (two h - tfull h) + (tfull h - eTilde)) ^ 2 ≤
        3 * (q h - two h) ^ 2 + 3 * (two h - tfull h) ^ 2 + 3 * (tfull h - eTilde) ^ 2 := by
      nlinarith [sq_nonneg ((q h - two h) - (two h - tfull h)),
        sq_nonneg ((q h - two h) - (tfull h - eTilde)),
        sq_nonneg ((two h - tfull h) - (tfull h - eTilde))]
    rw [hsplit]
    linarith
  have h12_int : Integrable (fun h ↦ 3 * f1 h + 3 * (t⁻¹ * cR) ^ 2) μ_h :=
    (hint1.const_mul 3).add (integrable_const _)
  have hmaj_int : Integrable (fun h ↦
      (3 * f1 h + 3 * (t⁻¹ * cR) ^ 2) + 3 * (tfull h - eTilde) ^ 2) μ_h :=
    h12_int.add (hint3.const_mul 3)
  have hsq_int : Integrable (fun h ↦ (q h - eTilde) ^ 2) μ_h :=
    hmaj_int.mono' ((hq_cont.sub continuous_const).pow 2).aestronglyMeasurable
      (ae_of_all _ fun h ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt h)
  have hL2 : MemLp (fun h ↦ q h - eTilde) 2 μ_h :=
    (memLp_two_iff_integrable_sq (hq_cont.sub continuous_const).aestronglyMeasurable).2 hsq_int
  refine ⟨hL2, ?_⟩
  have hint_le := integral_mono hsq_int hmaj_int hpt
  have hadd1 : ∫ h, ((3 * f1 h + 3 * (t⁻¹ * cR) ^ 2) + 3 * (tfull h - eTilde) ^ 2) ∂μ_h =
      (∫ h, (3 * f1 h + 3 * (t⁻¹ * cR) ^ 2) ∂μ_h) + ∫ h, 3 * (tfull h - eTilde) ^ 2 ∂μ_h :=
    integral_add h12_int (hint3.const_mul 3)
  have hadd2 : ∫ h, (3 * f1 h + 3 * (t⁻¹ * cR) ^ 2) ∂μ_h =
      (∫ h, 3 * f1 h ∂μ_h) + ∫ _h, 3 * (t⁻¹ * cR) ^ 2 ∂μ_h :=
    integral_add (hint1.const_mul 3) (integrable_const _)
  rw [hadd1, hadd2, integral_const_mul 3 f1, integral_const_mul 3 (fun h ↦ (tfull h - eTilde) ^ 2),
    integral_const, probReal_univ, one_smul] at hint_le
  linarith

/-- $L^1$ concentration of the leave-one-out quadratic form `q b h` around `eTilde b`, obtained
from `integral_norm_sq_sub_mean_trace_rank1Resolvent_le` via Cauchy–Schwarz. -/
theorem integral_norm_sub_mean_trace_rank1Resolvent_le
    {L N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℝ} (ht : 0 < t) (A : α → Matrix (Fin L) (Fin N) ℂ)
    {R : α → Matrix (Fin L) (Fin L) ℂ} (hRA : ∀ a, R a = A a * (A a)ᴴ)
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (b : α)
    {cR : ℝ} (hcR : 0 ≤ cR) (hRb_le : ((cR : ℂ) • 1 - R b).PosSemidef) :
    let μ_h := Measure.pi fun _ : α ↦ ProbabilityTheory.standardComplexGaussianVectorMeasure (Fin N)
    let q : (α → Fin N → ℂ) → ℝ := fun h ↦
      (star (A b *ᵥ h b) ⬝ᵥ (rank1ResolventWithout t A p h b *ᵥ (A b *ᵥ h b))).re
    let eTilde : ℝ := ∫ h', (R b * rank1Resolvent t A p h').trace.re ∂μ_h
    Integrable (fun h ↦ |q h - eTilde|) μ_h ∧
      ∫ h, |q h - eTilde| ∂μ_h ≤
        Real.sqrt (3 * (t⁻¹ ^ 2 * (R b * R b).trace.re + (t⁻¹ * cR) ^ 2 +
          2 * t⁻¹ ^ 4 * cR ^ 2 * ∑ b' : α, p b' ^ 2 * (R b').trace.re ^ 2)) := by
  intro μ_h q eTilde
  obtain ⟨hL2, hsq⟩ :=
    integral_norm_sq_sub_mean_trace_rank1Resolvent_le ht A hRA hp b hcR hRb_le
  have hL2_abs : MemLp (fun h ↦ |q h - eTilde|) 2 μ_h := by
    simpa only [Real.norm_eq_abs] using hL2.norm
  refine ⟨hL2_abs.integrable one_le_two, ?_⟩
  have hcs := MeasureTheory.integral_le_sqrt_integral_sq hL2_abs
  simp_rw [sq_abs] at hcs
  exact hcs.trans (Real.sqrt_le_sqrt hsq)

private lemma mulVec_norm_sq_le_of_posSemidef_conjTranspose_mul {L : ℕ}
    {X : Matrix (Fin L) (Fin L) ℂ} {cX : ℝ}
    (hX : (((cX ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) - Xᴴ * X).PosSemidef)
    (y : Fin L → ℂ) :
    (star (X *ᵥ y) ⬝ᵥ (X *ᵥ y)).re ≤ cX ^ 2 * (star y ⬝ᵥ y).re := by
  have hq := hX.re_dotProduct_nonneg y
  have hdot : star (X *ᵥ y) ⬝ᵥ (X *ᵥ y) = star y ⬝ᵥ ((Xᴴ * X) *ᵥ y) := by
    rw [Matrix.star_mulVec X y, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [RCLike.re_to_complex, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul,
    ← hdot] at hq
  linarith

private lemma norm_dotProduct_mulVec_le_of_mulVec_sq {L : ℕ}
    {X : Matrix (Fin L) (Fin L) ℂ} {cX : ℝ} (hcX : 0 ≤ cX)
    (hX_vec : ∀ y : Fin L → ℂ, (star (X *ᵥ y) ⬝ᵥ (X *ᵥ y)).re ≤ cX ^ 2 * (star y ⬝ᵥ y).re)
    (z : Fin L → ℂ) :
    ‖star z ⬝ᵥ (X *ᵥ z)‖ ≤ cX * (star z ⬝ᵥ z).re := by
  have hnorm_eq (w : Fin L → ℂ) : ‖WithLp.toLp 2 w‖ = Real.sqrt (star w ⬝ᵥ w).re := by
    rw [EuclideanSpace.norm_eq]
    simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm ((starRingEnd ℂ) _),
      Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.re_sum]
  have hz_nn : 0 ≤ (star z ⬝ᵥ z).re := by
    simpa only [Matrix.one_mulVec, RCLike.re_to_complex] using
      Matrix.PosSemidef.one.re_dotProduct_nonneg z
  have hXz : ‖WithLp.toLp 2 (X *ᵥ z)‖ ≤ cX * Real.sqrt (star z ⬝ᵥ z).re := by
    rw [hnorm_eq]
    exact (Real.sqrt_le_sqrt (hX_vec z)).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg cX), Real.sqrt_sq hcX])
  rw [← (EuclideanSpace.inner_eq_star_dotProduct
    (WithLp.toLp 2 z) (WithLp.toLp 2 (X *ᵥ z))).trans (dotProduct_comm _ _)]
  calc ‖inner ℂ (WithLp.toLp 2 z) (WithLp.toLp 2 (X *ᵥ z))‖
      = ‖inner ℂ (WithLp.toLp 2 (X *ᵥ z)) (WithLp.toLp 2 z)‖ := norm_inner_symm _ _
    _ ≤ ‖WithLp.toLp 2 (X *ᵥ z)‖ * ‖WithLp.toLp 2 z‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
    _ ≤ (cX * Real.sqrt (star z ⬝ᵥ z).re) * Real.sqrt (star z ⬝ᵥ z).re := by
        rw [hnorm_eq z]; exact mul_le_mul_of_nonneg_right hXz (Real.sqrt_nonneg _)
    _ = cX * (star z ⬝ᵥ z).re := by rw [mul_assoc, Real.mul_self_sqrt hz_nn]

/-- Non-asymptotic concentration bound for the expected trace discrepancy
`‖∫ h, (M * ((rank1Psi t R p eTilde)⁻¹ - rank1Resolvent t A p h)).trace ∂μ_h‖` around the
expected-trace parameter `eTilde b = ∫ h', (R b * rank1Resolvent t A p h').trace.re ∂μ_h`,
exploiting the zero-mean property of the leave-one-out quadratic form so every summand scales as
`O(cM * N^{-3/2})` (summing to `O(cM * N^{-1/2})` when `cR = O(1/N)` and `|α| = O(N)`). -/
theorem norm_integral_trace_mul_rank1Psi_inv_sub_rank1Resolvent_le
    {L N : ℕ} {α : Type*} [Fintype α]
    {t : ℝ} (ht : 0 < t) (A : α → Matrix (Fin L) (Fin N) ℂ)
    {R : α → Matrix (Fin L) (Fin L) ℂ} (hRA : ∀ a, R a = A a * (A a)ᴴ)
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    {cR : ℝ} (hcR : 0 ≤ cR) (hR_le : ∀ a, ((cR : ℂ) • 1 - R a).PosSemidef)
    (M : Matrix (Fin L) (Fin L) ℂ) {cM : ℝ} (hcM : 0 ≤ cM)
    (hM_le : ((cM ^ 2 : ℝ) : ℂ) • 1 - Mᴴ * M |>.PosSemidef) :
    let μ_h := Measure.pi fun _ : α ↦ ProbabilityTheory.standardComplexGaussianVectorMeasure (Fin N)
    let eTilde : α → ℝ := fun b ↦ ∫ h', (R b * rank1Resolvent t A p h').trace.re ∂μ_h
    let C_q : α → ℝ := fun b ↦
      Real.sqrt (3 * (t⁻¹ ^ 2 * (R b * R b).trace.re + (t⁻¹ * cR) ^ 2 +
        2 * t⁻¹ ^ 4 * cR ^ 2 * ∑ b' : α, p b' ^ 2 * (R b').trace.re ^ 2))
    ‖∫ h, (M * ((rank1Psi t R p eTilde)⁻¹ - rank1Resolvent t A p h)).trace ∂μ_h‖ ≤
      ∑ b : α, p b * (
        (p b / (1 + p b * eTilde b)) * C_q b *
          (t⁻¹ ^ 2 * cM * Real.sqrt (cR * (R b).trace.re)) +
        (p b / (1 + p b * eTilde b)) * C_q b * (t⁻¹ ^ 2 * cM * (R b).trace.re) +
        (1 + p b * eTilde b)⁻¹ * (t⁻¹ ^ 2 * cM * cR)) := by
  classical
  intro μ_h eTilde C_q
  let μ_v := ProbabilityTheory.standardComplexGaussianVectorMeasure (Fin N)
  have hR : ∀ a, (R a).PosSemidef := fun a ↦
    hRA a ▸ Matrix.posSemidef_self_mul_conjTranspose (A a)
  have heT : ∀ a, 0 ≤ eTilde a := fun a ↦
    integral_nonneg fun h' ↦
      (posSemidef_trace_mul_nonneg (hR a) (rank1Resolvent_posDef ht A hp h').posSemidef).1
  set Ψinv : Matrix (Fin L) (Fin L) ℂ := (rank1Psi t R p eTilde)⁻¹
  have hΨ_psd := (rank1Psi_posDef ht hR hp heT).inv.posSemidef
  have hΨ_le := rank1Psi_inv_le_smul_one ht hR hp heT
  have hΨ_vec : ∀ y : Fin L → ℂ, (star (Ψinv *ᵥ y) ⬝ᵥ (Ψinv *ᵥ y)).re ≤
      (t⁻¹) ^ 2 * (star y ⬝ᵥ y).re := fun y ↦
    mulVec_norm_sq_le_of_posSemidef_conjTranspose_mul
      (hΨ_psd.isHermitian.eq.symm ▸ posSemidef_mul_self_le hΨ_psd (inv_nonneg.2 ht.le) hΨ_le) y
  have hM_vec : ∀ y : Fin L → ℂ, (star (M *ᵥ y) ⬝ᵥ (M *ᵥ y)).re ≤
      cM ^ 2 * (star y ⬝ᵥ y).re :=
    mulVec_norm_sq_le_of_posSemidef_conjTranspose_mul hM_le
  let q : α → (α → Fin N → ℂ) → ℝ := fun b h ↦
    (star (A b *ᵥ h b) ⬝ᵥ (rank1ResolventWithout t A p h b *ᵥ (A b *ᵥ h b))).re
  let S_term : α → (α → Fin N → ℂ) → ℂ := fun b h ↦
    let Bw := rank1ResolventWithout t A p h b
    let B := rank1Resolvent t A p h
    let v := A b *ᵥ h b
    (p b : ℂ) * (
      ((1 + p b * q b h : ℝ) : ℂ)⁻¹ *
        (star v ⬝ᵥ ((Bw * M * Ψinv) *ᵥ v) - (R b * (Bw * M * Ψinv)).trace) +
      (((1 + p b * q b h : ℝ) : ℂ)⁻¹ - ((1 + p b * eTilde b : ℝ) : ℂ)⁻¹) *
        (M * Ψinv * R b * Bw).trace +
      ((1 + p b * eTilde b : ℝ) : ℂ)⁻¹ * (M * Ψinv * R b * (Bw - B)).trace)
  have hdec_pt (h : α → Fin N → ℂ) :
      (M * (Ψinv - rank1Resolvent t A p h)).trace = ∑ b : α, S_term b h :=
    trace_mul_rank1Psi_inv_sub_rank1Resolvent_eq ht A hR hp heT h M
  have hS_bound (b : α) : Integrable (S_term b) μ_h ∧
      ‖∫ h, S_term b h ∂μ_h‖ ≤
        p b * (
          (p b / (1 + p b * eTilde b)) * C_q b *
            (t⁻¹ ^ 2 * cM * Real.sqrt (cR * (R b).trace.re)) +
          (p b / (1 + p b * eTilde b)) * C_q b * (t⁻¹ ^ 2 * cM * (R b).trace.re) +
          (1 + p b * eTilde b)⁻¹ * (t⁻¹ ^ 2 * cM * cR)) := by
    have hRb_tr_nn : 0 ≤ (R b).trace.re := (re_trace_nonneg_of_posSemidef (hR b)).1
    have hRRb_nn : 0 ≤ (R b * R b).trace.re := (posSemidef_trace_mul_nonneg (hR b) (hR b)).1
    have hden_e : 0 < 1 + p b * eTilde b := by linarith [mul_nonneg (hp b) (heT b)]
    have hq_nn (h : α → Fin N → ℂ) : 0 ≤ q b h :=
      (rank1ResolventWithout_posDef ht A hp h b).posSemidef.re_dotProduct_nonneg _
    have hden_q (h : α → Fin N → ℂ) : 0 < 1 + p b * q b h := by
      linarith [mul_nonneg (hp b) (hq_nn h)]
    have hinv_diff_le (h : α → Fin N → ℂ) :
        ‖((1 + p b * q b h : ℝ) : ℂ)⁻¹ - ((1 + p b * eTilde b : ℝ) : ℂ)⁻¹‖ ≤
          (p b / (1 + p b * eTilde b)) * |q b h - eTilde b| := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      have hsub : (1 + p b * q b h)⁻¹ - (1 + p b * eTilde b)⁻¹ =
          p b * (eTilde b - q b h) / ((1 + p b * q b h) * (1 + p b * eTilde b)) := by
        rw [inv_sub_inv (hden_q h).ne' hden_e.ne']; ring
      have hge1 : 1 ≤ 1 + p b * q b h := le_add_of_nonneg_right (mul_nonneg (hp b) (hq_nn h))
      rw [hsub, abs_div, abs_mul, abs_of_nonneg (hp b),
        abs_of_pos (mul_pos (hden_q h) hden_e), abs_sub_comm]
      calc p b * |q b h - eTilde b| / ((1 + p b * q b h) * (1 + p b * eTilde b))
          ≤ p b * |q b h - eTilde b| / (1 * (1 + p b * eTilde b)) :=
            div_le_div_of_nonneg_left (mul_nonneg (hp b) (abs_nonneg _))
              (by linarith) (mul_le_mul_of_nonneg_right hge1 hden_e.le)
        _ = (p b / (1 + p b * eTilde b)) * |q b h - eTilde b| := by ring
    let Q_b : (α → Fin N → ℂ) → ℂ := fun h ↦
      star (A b *ᵥ h b) ⬝ᵥ ((rank1ResolventWithout t A p h b * M * Ψinv) *ᵥ (A b *ᵥ h b)) -
        (R b * (rank1ResolventWithout t A p h b * M * Ψinv)).trace
    let T1a : (α → Fin N → ℂ) → ℂ := fun h ↦
      (((1 + p b * q b h : ℝ) : ℂ)⁻¹ - ((1 + p b * eTilde b : ℝ) : ℂ)⁻¹) * Q_b h
    let T1b : (α → Fin N → ℂ) → ℂ := fun h ↦ ((1 + p b * eTilde b : ℝ) : ℂ)⁻¹ * Q_b h
    let T2 : (α → Fin N → ℂ) → ℂ := fun h ↦
      (((1 + p b * q b h : ℝ) : ℂ)⁻¹ - ((1 + p b * eTilde b : ℝ) : ℂ)⁻¹) *
        (M * Ψinv * R b * rank1ResolventWithout t A p h b).trace
    let T3 : (α → Fin N → ℂ) → ℂ := fun h ↦
      ((1 + p b * eTilde b : ℝ) : ℂ)⁻¹ *
        (M * Ψinv * R b * (rank1ResolventWithout t A p h b - rank1Resolvent t A p h)).trace
    have hQ_zero := integral_dotProduct_mulVec_rank1ResolventWithout_sub_trace_eq_zero
      ht A hRA hp b (M * Ψinv)
    have hQb_eq : Q_b = fun h ↦
        star (A b *ᵥ h b) ⬝ᵥ ((rank1ResolventWithout t A p h b * (M * Ψinv)) *ᵥ (A b *ᵥ h b)) -
          (R b * (rank1ResolventWithout t A p h b * (M * Ψinv))).trace := by
      ext h; simp only [Q_b, Matrix.mul_assoc]
    have hQ_int : Integrable Q_b μ_h := hQb_eq ▸ hQ_zero.1
    have hQ_int_zero : ∫ h, Q_b h ∂μ_h = 0 := hQb_eq ▸ hQ_zero.2
    have hT1b_int : Integrable T1b μ_h := hQ_int.const_mul _
    have hT1b_zero : ∫ h, T1b h ∂μ_h = 0 := by
      dsimp only [T1b]; rw [integral_const_mul, hQ_int_zero, mul_zero]
    set C1 : ℝ := t⁻¹ ^ 2 * cM * Real.sqrt (cR * (R b).trace.re)
    have hC1_nn : 0 ≤ C1 := by positivity
    have hQ_cont : Continuous Q_b := by
      have hBw := continuous_rank1ResolventWithout ht A hp b
      have hv : Continuous (fun h : α → Fin N → ℂ ↦ A b *ᵥ h b) :=
        continuous_pi fun i ↦ by simp only [Matrix.mulVec, dotProduct]; fun_prop
      have hquad : Continuous (fun h ↦ star (A b *ᵥ h b) ⬝ᵥ
          ((rank1ResolventWithout t A p h b * M * Ψinv) *ᵥ (A b *ᵥ h b))) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply]; fun_prop
      have htr : Continuous (fun h ↦
          (R b * (rank1ResolventWithout t A p h b * M * Ψinv)).trace) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; fun_prop
      exact hquad.sub htr
    have hQ_L2_pair : Integrable (fun h ↦ ‖Q_b h‖ ^ 2) μ_h ∧
        ∫ h, ‖Q_b h‖ ^ 2 ∂μ_h ≤ C1 ^ 2 := by
      have hslice (h : α → Fin N → ℂ) :
          let K : Matrix (Fin N) (Fin N) ℂ :=
            (A b)ᴴ * rank1ResolventWithout t A p h b * M * Ψinv * A b
          (∀ z, ‖Q_b (Function.update h b z)‖ ^ 2 = ‖star z ⬝ᵥ K *ᵥ z - K.trace‖ ^ 2) ∧
            (Kᴴ * K).trace.re ≤ C1 ^ 2 := by
        intro K
        refine ⟨fun z ↦ ?_, trace_conjTranspose_mul_weighted_resolvent_le ht A hRA hR hp heT
          b hcR (hR_le b) M cM hM_le h⟩
        have hBw_upd := rank1ResolventWithout_update_eq t A p h b z
        simp only [Q_b, hBw_upd, Function.update_self]
        congr 2
        have hq_eq : star (A b *ᵥ z) ⬝ᵥ
            ((rank1ResolventWithout t A p h b * M * Ψinv) *ᵥ (A b *ᵥ z)) =
            star z ⬝ᵥ K *ᵥ z := by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
          simp only [K, Matrix.mul_assoc, Matrix.mulVec_mulVec]
        have htr_eq : (R b * (rank1ResolventWithout t A p h b * M * Ψinv)).trace = K.trace := by
          rw [hRA b, Matrix.mul_assoc (A b) (A b)ᴴ, Matrix.trace_mul_comm (A b)]
          simp only [K, Matrix.mul_assoc]
        rw [hq_eq, htr_eq]
      refine integral_update_le_of_bound (hQ_cont.norm.pow 2).measurable b (C1 ^ 2)
        (fun h ↦ by
          dsimp only [Pi.pow_apply]
          simp_rw [(hslice h).1]
          exact integrable_norm_sq_dotProduct_mulVec_sub_trace_general _)
        (fun h ↦ by
          dsimp only [Pi.pow_apply]
          simp_rw [(hslice h).1, Real.norm_of_nonneg (sq_nonneg _)]
          rw [integral_norm_sq_dotProduct_mulVec_sub_trace_general _]
          exact (hslice h).2)
    have hQ_L2 : MemLp (fun h ↦ ‖Q_b h‖) 2 μ_h :=
      (memLp_two_iff_integrable_sq hQ_cont.norm.aestronglyMeasurable).2 hQ_L2_pair.1
    obtain ⟨hq_L2_raw, hq_sq_le⟩ :=
      integral_norm_sq_sub_mean_trace_rank1Resolvent_le ht A hRA hp b hcR (hR_le b)
    have hq_abs_L2 : MemLp (fun h ↦ |q b h - eTilde b|) 2 μ_h := by
      simpa only [Real.norm_eq_abs] using hq_L2_raw.norm
    obtain ⟨hq_L1_int, hq_L1_le⟩ :=
      integral_norm_sub_mean_trace_rank1Resolvent_le ht A hRA hp b hcR (hR_le b)
    have hq_cont : Continuous (q b) := by
      have hBw := continuous_rank1ResolventWithout ht A hp b
      have hv : Continuous (fun h : α → Fin N → ℂ ↦ A b *ᵥ h b) :=
        continuous_pi fun i ↦ by simp only [Matrix.mulVec, dotProduct]; fun_prop
      have hquad : Continuous (fun h ↦
          star (A b *ᵥ h b) ⬝ᵥ (rank1ResolventWithout t A p h b *ᵥ (A b *ᵥ h b))) := by
        simp only [dotProduct, Matrix.mulVec]; fun_prop
      exact Complex.continuous_re.comp hquad
    have hinv_cont : Continuous (fun h ↦
        ((1 + p b * q b h : ℝ) : ℂ)⁻¹ - ((1 + p b * eTilde b : ℝ) : ℂ)⁻¹) := by
      refine Continuous.sub ?_ continuous_const
      refine Continuous.inv₀ ?_ fun h ↦ Complex.ofReal_ne_zero.2 (hden_q h).ne'
      exact Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul hq_cont))
    have hprod_int : Integrable (fun h ↦ |q b h - eTilde b| * ‖Q_b h‖) μ_h :=
      hq_abs_L2.integrable_mul hQ_L2
    have hT1a_int : Integrable T1a μ_h := by
      refine (hprod_int.const_mul (p b / (1 + p b * eTilde b))).mono'
        (hinv_cont.mul hQ_cont).aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
      dsimp only [T1a]; rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hinv_diff_le h) (norm_nonneg _)
    have hT1a_le : ‖∫ h, T1a h ∂μ_h‖ ≤ (p b / (1 + p b * eTilde b)) * C_q b * C1 := by
      have h1 : ‖∫ h, T1a h ∂μ_h‖ ≤
          (p b / (1 + p b * eTilde b)) * ∫ h, |q b h - eTilde b| * ‖Q_b h‖ ∂μ_h := by
        refine (norm_integral_le_integral_norm _).trans ?_
        rw [← integral_const_mul]
        refine integral_mono hT1a_int.norm (hprod_int.const_mul _) fun h ↦ ?_
        dsimp only [T1a]; rw [norm_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hinv_diff_le h) (norm_nonneg _)
      have hcs_sq := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hq_abs_L2 hQ_L2
      simp_rw [sq_abs] at hcs_sq
      have hprod_nn : 0 ≤ ∫ h, |q b h - eTilde b| * ‖Q_b h‖ ∂μ_h :=
        integral_nonneg fun h ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)
      have hcs : ∫ h, |q b h - eTilde b| * ‖Q_b h‖ ∂μ_h ≤ C_q b * C1 := by
        have hsq_bound : (∫ h, |q b h - eTilde b| * ‖Q_b h‖ ∂μ_h) ^ 2 ≤ (C_q b * C1) ^ 2 := by
          have hCq_sq : C_q b ^ 2 =
              3 * (t⁻¹ ^ 2 * (R b * R b).trace.re + (t⁻¹ * cR) ^ 2 +
                2 * t⁻¹ ^ 4 * cR ^ 2 * ∑ b' : α, p b' ^ 2 * (R b').trace.re ^ 2) :=
            Real.sq_sqrt (by positivity)
          have hmul : (∫ h, (q b h - eTilde b) ^ 2 ∂μ_h) * ∫ h, ‖Q_b h‖ ^ 2 ∂μ_h ≤
              C_q b ^ 2 * C1 ^ 2 := by
            rw [hCq_sq]
            exact mul_le_mul hq_sq_le hQ_L2_pair.2
              (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
          exact hcs_sq.trans (hmul.trans_eq (mul_pow _ _ _).symm)
        exact (Real.sqrt_sq hprod_nn) ▸ (Real.sqrt_le_sqrt hsq_bound).trans_eq
          (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hC1_nn))
      calc ‖∫ h, T1a h ∂μ_h‖
          ≤ (p b / (1 + p b * eTilde b)) * ∫ h, |q b h - eTilde b| * ‖Q_b h‖ ∂μ_h := h1
        _ ≤ (p b / (1 + p b * eTilde b)) * (C_q b * C1) :=
            mul_le_mul_of_nonneg_left hcs (div_nonneg (hp b) hden_e.le)
        _ = (p b / (1 + p b * eTilde b)) * C_q b * C1 := (mul_assoc _ _ _).symm
    have htr_T2_le (h : α → Fin N → ℂ) :
        ‖(M * Ψinv * R b * rank1ResolventWithout t A p h b).trace‖ ≤
          t⁻¹ ^ 2 * cM * (R b).trace.re := by
      set Bw := rank1ResolventWithout t A p h b
      have hBw_psd := (rank1ResolventWithout_posDef ht A hp h b).posSemidef
      have hBw_le := rank1ResolventWithout_le_smul_one ht A hp h b
      have hBw_vec : ∀ y : Fin L → ℂ,
          (star (Bw *ᵥ y) ⬝ᵥ (Bw *ᵥ y)).re ≤ (t⁻¹) ^ 2 * (star y ⬝ᵥ y).re := fun y ↦
        mulVec_norm_sq_le_of_posSemidef_conjTranspose_mul (hBw_psd.isHermitian.eq.symm ▸
          posSemidef_mul_self_le hBw_psd (inv_nonneg.2 ht.le) hBw_le) y
      have htr_cyc : (M * Ψinv * R b * Bw).trace = ((Bw * M * Ψinv) * R b).trace := by
        rw [Matrix.trace_mul_comm _ Bw]; simp only [Matrix.mul_assoc]
      rw [htr_cyc]
      refine norm_trace_mul_posSemidef_le (by positivity) (hR b) fun y ↦ ?_
      calc (star ((Bw * M * Ψinv) *ᵥ y) ⬝ᵥ ((Bw * M * Ψinv) *ᵥ y)).re
          = (star (Bw *ᵥ (M *ᵥ (Ψinv *ᵥ y))) ⬝ᵥ (Bw *ᵥ (M *ᵥ (Ψinv *ᵥ y)))).re := by
              simp only [← Matrix.mulVec_mulVec]
        _ ≤ t⁻¹ ^ 2 * (star (M *ᵥ (Ψinv *ᵥ y)) ⬝ᵥ (M *ᵥ (Ψinv *ᵥ y))).re := hBw_vec _
        _ ≤ t⁻¹ ^ 2 * (cM ^ 2 * (star (Ψinv *ᵥ y) ⬝ᵥ (Ψinv *ᵥ y)).re) :=
            mul_le_mul_of_nonneg_left (hM_vec _) (sq_nonneg _)
        _ ≤ t⁻¹ ^ 2 * (cM ^ 2 * (t⁻¹ ^ 2 * (star y ⬝ᵥ y).re)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hΨ_vec y) (sq_nonneg _))
              (sq_nonneg _)
        _ = (t⁻¹ ^ 2 * cM) ^ 2 * (star y ⬝ᵥ y).re := by ring
    have hT2_cont : Continuous T2 := by
      have hBw := continuous_rank1ResolventWithout ht A hp b
      have htr : Continuous (fun h ↦
          (M * Ψinv * R b * rank1ResolventWithout t A p h b).trace) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; fun_prop
      exact hinv_cont.mul htr
    have hT2_pt (h : α → Fin N → ℂ) : ‖T2 h‖ ≤
        (p b / (1 + p b * eTilde b)) * (t⁻¹ ^ 2 * cM * (R b).trace.re) * |q b h - eTilde b| := by
      dsimp only [T2]; rw [norm_mul]
      calc ‖((1 + p b * q b h : ℝ) : ℂ)⁻¹ - ((1 + p b * eTilde b : ℝ) : ℂ)⁻¹‖ *
            ‖(M * Ψinv * R b * rank1ResolventWithout t A p h b).trace‖
          ≤ ((p b / (1 + p b * eTilde b)) * |q b h - eTilde b|) *
              (t⁻¹ ^ 2 * cM * (R b).trace.re) :=
            mul_le_mul (hinv_diff_le h) (htr_T2_le h) (norm_nonneg _)
              (mul_nonneg (div_nonneg (hp b) hden_e.le) (abs_nonneg _))
        _ = (p b / (1 + p b * eTilde b)) * (t⁻¹ ^ 2 * cM * (R b).trace.re) *
              |q b h - eTilde b| := by ring
    have hT2_int : Integrable T2 μ_h :=
      (hq_L1_int.const_mul _).mono' hT2_cont.aestronglyMeasurable (ae_of_all _ hT2_pt)
    have hT2_le : ‖∫ h, T2 h ∂μ_h‖ ≤
        (p b / (1 + p b * eTilde b)) * C_q b * (t⁻¹ ^ 2 * cM * (R b).trace.re) := by
      have hcoeff_nn : 0 ≤ (p b / (1 + p b * eTilde b)) * (t⁻¹ ^ 2 * cM * (R b).trace.re) :=
        mul_nonneg (div_nonneg (hp b) hden_e.le) (by positivity)
      refine (norm_integral_le_integral_norm _).trans
        ((integral_mono hT2_int.norm (hq_L1_int.const_mul _) hT2_pt).trans ?_)
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hq_L1_le hcoeff_nn).trans_eq (by ring)
    have hRb_vec : ∀ y : Fin L → ℂ, (star (R b *ᵥ y) ⬝ᵥ (R b *ᵥ y)).re ≤
        cR ^ 2 * (star y ⬝ᵥ y).re := fun y ↦
      mulVec_norm_sq_le_of_posSemidef_conjTranspose_mul
        ((hR b).isHermitian.eq.symm ▸ posSemidef_mul_self_le (hR b) hcR (hR_le b)) y
    have hT3_pt (h : α → Fin N → ℂ) : ‖T3 h‖ ≤ (1 + p b * eTilde b)⁻¹ * (t⁻¹ ^ 2 * cM * cR) := by
      dsimp only [T3]
      rw [norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 hden_e.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hden_e.le)
      set Bw := rank1ResolventWithout t A p h b
      set v := A b *ᵥ h b
      set z : Fin L → ℂ :=
        ((Real.sqrt (p b / (1 + p b * (star v ⬝ᵥ (Bw *ᵥ v)).re)) : ℝ) : ℂ) • (Bw *ᵥ v)
      have hdiff := rank1ResolventWithout_sub_rank1Resolvent_eq ht A hp h b
      change Bw - rank1Resolvent t A p h = Matrix.vecMulVec z (star z) at hdiff
      rw [hdiff, trace_mul_vecMulVec_eq]
      have hX_vec : ∀ y : Fin L → ℂ, (star ((M * Ψinv * R b) *ᵥ y) ⬝ᵥ
          ((M * Ψinv * R b) *ᵥ y)).re ≤ (t⁻¹ * cM * cR) ^ 2 * (star y ⬝ᵥ y).re := fun y ↦ by
        calc (star ((M * Ψinv * R b) *ᵥ y) ⬝ᵥ ((M * Ψinv * R b) *ᵥ y)).re
            = (star (M *ᵥ (Ψinv *ᵥ (R b *ᵥ y))) ⬝ᵥ (M *ᵥ (Ψinv *ᵥ (R b *ᵥ y)))).re := by
                simp only [← Matrix.mulVec_mulVec]
          _ ≤ cM ^ 2 * (star (Ψinv *ᵥ (R b *ᵥ y)) ⬝ᵥ (Ψinv *ᵥ (R b *ᵥ y))).re := hM_vec _
          _ ≤ cM ^ 2 * (t⁻¹ ^ 2 * (star (R b *ᵥ y) ⬝ᵥ (R b *ᵥ y)).re) :=
              mul_le_mul_of_nonneg_left (hΨ_vec _) (sq_nonneg _)
          _ ≤ cM ^ 2 * (t⁻¹ ^ 2 * (cR ^ 2 * (star y ⬝ᵥ y).re)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hRb_vec y) (sq_nonneg _))
                (sq_nonneg _)
          _ = (t⁻¹ * cM * cR) ^ 2 * (star y ⬝ᵥ y).re := by ring
      calc ‖star z ⬝ᵥ ((M * Ψinv * R b) *ᵥ z)‖
          ≤ (t⁻¹ * cM * cR) * (star z ⬝ᵥ z).re :=
            norm_dotProduct_mulVec_le_of_mulVec_sq (by positivity) hX_vec z
        _ ≤ (t⁻¹ * cM * cR) * t⁻¹ :=
            mul_le_mul_of_nonneg_left (sherman_morrison_vec_norm_le ht A hp h b) (by positivity)
        _ = t⁻¹ ^ 2 * cM * cR := by ring
    have hT3_cont : Continuous T3 := by
      have hBw := continuous_rank1ResolventWithout ht A hp b
      have hB := continuous_rank1Resolvent ht A hp
      have htr : Continuous (fun h ↦
          (M * Ψinv * R b * (rank1ResolventWithout t A p h b - rank1Resolvent t A p h)).trace) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply]; fun_prop
      exact continuous_const.mul htr
    have hT3_int : Integrable T3 μ_h :=
      (integrable_const _).mono' hT3_cont.aestronglyMeasurable (ae_of_all _ hT3_pt)
    have hT3_le : ‖∫ h, T3 h ∂μ_h‖ ≤ (1 + p b * eTilde b)⁻¹ * (t⁻¹ ^ 2 * cM * cR) :=
      (norm_integral_le_integral_norm _).trans ((integral_mono hT3_int.norm (integrable_const _)
        hT3_pt).trans_eq (by rw [integral_const, probReal_univ, one_smul]))
    have hS_eq : S_term b = fun h ↦ (p b : ℂ) * ((T1a h + T1b h) + T2 h + T3 h) := by
      ext h; dsimp only [S_term, T1a, T1b, T2, T3, Q_b]; ring
    have hsum_int : Integrable (fun h ↦ (T1a h + T1b h) + T2 h + T3 h) μ_h :=
      ((hT1a_int.add hT1b_int).add hT2_int).add hT3_int
    have hsum_eq : ∫ h, ((T1a h + T1b h) + T2 h + T3 h) ∂μ_h =
        ((∫ h, T1a h ∂μ_h + ∫ h, T1b h ∂μ_h) + ∫ h, T2 h ∂μ_h) + ∫ h, T3 h ∂μ_h := by
      rw [integral_add (f := fun h ↦ (T1a h + T1b h) + T2 h) (g := T3)
          ((hT1a_int.add hT1b_int).add hT2_int) hT3_int,
        integral_add (f := fun h ↦ T1a h + T1b h) (g := T2) (hT1a_int.add hT1b_int) hT2_int,
        integral_add (f := T1a) (g := T1b) hT1a_int hT1b_int]
    refine ⟨hS_eq ▸ hsum_int.const_mul (p b : ℂ), ?_⟩
    rw [hS_eq, integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp b),
      hsum_eq, hT1b_zero, add_zero]
    refine mul_le_mul_of_nonneg_left ?_ (hp b)
    calc ‖(∫ h, T1a h ∂μ_h + ∫ h, T2 h ∂μ_h) + ∫ h, T3 h ∂μ_h‖
        ≤ ‖∫ h, T1a h ∂μ_h + ∫ h, T2 h ∂μ_h‖ + ‖∫ h, T3 h ∂μ_h‖ := norm_add_le _ _
      _ ≤ ‖∫ h, T1a h ∂μ_h‖ + ‖∫ h, T2 h ∂μ_h‖ + ‖∫ h, T3 h ∂μ_h‖ :=
          add_le_add_left (norm_add_le _ _) _
      _ ≤ (p b / (1 + p b * eTilde b)) * C_q b * C1 + (p b / (1 + p b * eTilde b)) * C_q b *
            (t⁻¹ ^ 2 * cM * (R b).trace.re) + (1 + p b * eTilde b)⁻¹ * (t⁻¹ ^ 2 * cM * cR) :=
          add_le_add (add_le_add hT1a_le hT2_le) hT3_le
  have hint_sum : ∀ s : Finset α, Integrable (fun h ↦ ∑ b ∈ s, S_term b h) μ_h ∧
      ∫ h, (∑ b ∈ s, S_term b h) ∂μ_h = ∑ b ∈ s, ∫ h, S_term b h ∂μ_h := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hS_bound a).1.add ih.1, (integral_add (f := S_term a)
        (g := fun h ↦ ∑ b ∈ s, S_term b h) (hS_bound a).1 ih.1).trans (congrArg _ ih.2)⟩
  simp_rw [hdec_pt]
  rw [(hint_sum Finset.univ).2]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ (hS_bound b).2)

end InformationTheory
