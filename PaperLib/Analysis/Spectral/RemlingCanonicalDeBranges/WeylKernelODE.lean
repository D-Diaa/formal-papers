module

public import PaperLib.Analysis.Spectral.RemlingCanonicalDeBranges.ChainOrdering

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Weyl–Titchmarsh Kernel ODE and Invertibility Criterion

This module develops the dual restriction–extension calculus on `WeightedL2H`, the integral
representation `PaperLib.CanonicalSystem.weylTransform_eq_integral_sqrt`, the energy-inequality and
Phragmén–Lindelöf / Liouville rigidity engine
`PaperLib.CanonicalSystem.exists_y0_of_mem_ker_weylTransform` for functions in the kernel of the
Weyl–Titchmarsh transform, and the invertibility criterion
`PaperLib.CanonicalSystem.ker_weylTransform_eq_bot_of_ae_det_ne_zero`.

## Main definitions

* `PaperLib.CanonicalSystem.restrictWeightedL2H`: restriction of elements of `WeightedL2H H a x₂`
  to `WeightedL2H H a x₁` for `x₁ ≤ x₂`.

## Main results

* `PaperLib.CanonicalSystem.inner_extendWeightedL2H`: adjunction between `extendWeightedL2H` and
  `restrictWeightedL2H`.
* `PaperLib.CanonicalSystem.weylTransform_eq_integral_sqrt`: coordinate integral representation of
  the Weyl–Titchmarsh transform.
* `PaperLib.CanonicalSystem.exists_y0_of_mem_ker_weylTransform`: existence of a `z`-independent
  absolutely continuous null-space solution `y₀` for any `g ∈ ker (weylTransform)`.
* `PaperLib.CanonicalSystem.ker_weylTransform_eq_bot_of_ae_det_ne_zero`: injectivity of
  `weylTransform` whenever `det (H t) ≠ 0` almost everywhere on `[a, x]`.

## References

* L. de Branges, *Hilbert Spaces of Entire Functions*, Prentice–Hall, 1968.
* C. Remling, *Spectral Theory of Canonical Systems*, De Gruyter Studies in Mathematics 70, 2018.

All results are proved under standard Lean axioms.
-/

public section

open Filter Function Matrix MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator MatrixOrder NNReal Topology

open CanonicalSystem

namespace PaperLib.CanonicalSystem

section WeylKernelODE

/-- The ambient `L²` space on `[a, x]` with respect to `canonicalMeasure a x`. -/
private noncomputable abbrev L2C (a x : ℝ) := Lp (EuclideanSpace ℂ (Fin 2)) 2 (canonicalMeasure a x)

/-- Lebesgue measure restricted to `[a, x]` equals `π • canonicalMeasure a x`. -/
theorem volume_restrict_Icc_eq_smul_cm (a x : ℝ) :
    volume.restrict (Icc a x) = ENNReal.ofReal Real.pi • canonicalMeasure a x := by
  rw [canonicalMeasure_def, smul_smul, ← ENNReal.ofReal_mul Real.pi_pos.le,
    mul_inv_cancel₀ Real.pi_ne_zero, ENNReal.ofReal_one, one_smul]

/-- Almost-everywhere properties on `[a, x]` with respect to Lebesgue measure coincide with those
with respect to `canonicalMeasure a x`. -/
theorem ae_volume_Icc_iff_ae_canonicalMeasure {a x : ℝ} (p : ℝ → Prop) :
    (∀ᵐ t ∂volume.restrict (Icc a x), p t) ↔ ∀ᵐ t ∂canonicalMeasure a x, p t := by
  rw [canonicalMeasure_def]; have hne := (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
  simp only [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero, hne, false_or]

/-- Any property holding `canonicalMeasure a x`-almost everywhere also holds almost everywhere on
`Ioc a x` with respect to Lebesgue measure. -/
theorem ae_Ioc_of_ae_cm {a x : ℝ} {p : ℝ → Prop} (hp : ∀ᵐ t ∂canonicalMeasure a x, p t) :
    ∀ᵐ t ∂volume.restrict (Ioc a x), p t :=
  ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
    ((ae_volume_Icc_iff_ae_canonicalMeasure _).mpr hp)

private theorem canonicalMeasure_restrict_Icc {a x₁ x₂ : ℝ} (hx₁₂ : x₁ ≤ x₂) :
    (canonicalMeasure a x₂).restrict (Icc a x₁) = canonicalMeasure a x₁ := by
  rw [canonicalMeasure_def, canonicalMeasure_def, Measure.restrict_smul,
    Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr (Icc_subset_Icc_right hx₁₂)]

private theorem Ioc_inter_Icc_of_le {a x₁ x₂ : ℝ} (hx₁₂ : x₁ ≤ x₂) :
    Ioc a x₂ ∩ Icc a x₁ = Ioc a x₁ := by
  ext t
  exact ⟨fun ⟨⟨h1, _⟩, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hx₁₂⟩, h1.le, h2⟩⟩

private noncomputable def projC (i : Fin 2) : (Fin 2 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj i

private theorem sq_integral_mul_le {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : Integrable (fun x ↦ f x ^ 2) μ) (hg : Integrable (fun x ↦ g x ^ 2) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  let A := ∫ x, f x * g x ∂μ; let B := ∫ x, g x ^ 2 ∂μ
  rcases eq_or_lt_of_le (integral_nonneg fun x ↦ sq_nonneg (g x)) with hB0 | hBpos
  · have hgz : (fun x ↦ g x ^ 2) =ᵐ[μ] (fun _ ↦ (0 : ℝ)) :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (g x)) hg).mp hB0.symm
    have hfz : (fun x ↦ f x * g x) =ᵐ[μ] (fun _ ↦ (0 : ℝ)) := hgz.mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [sq_eq_zero_iff.mp hx, mul_zero]
    rw [integral_congr_ae hfz, integral_zero, zero_pow two_ne_zero]; positivity
  · have hnn : 0 ≤ ∫ x, (B * f x - A * g x) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    have h1 : Integrable (fun x ↦ B ^ 2 * f x ^ 2 - 2 * A * B * (f x * g x)) μ :=
      (hf.const_mul _).sub (hfg.const_mul _)
    rw [show (fun x ↦ (B * f x - A * g x) ^ 2) =
        fun x ↦ (B ^ 2 * f x ^ 2 - 2 * A * B * (f x * g x)) + A ^ 2 * g x ^ 2 from
      funext fun x ↦ by ring, integral_add h1 (hg.const_mul _),
      integral_sub (hf.const_mul _) (hfg.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul] at hnn
    have hfac : 0 ≤ B * (B * ∫ x, f x ^ 2 ∂μ - A ^ 2) := by
      change 0 ≤ B ^ 2 * ∫ x, f x ^ 2 ∂μ - 2 * A * B * A + A ^ 2 * B at hnn; linarith
    have hfin := (mul_nonneg_iff_of_pos_left hBpos).mp hfac
    change 0 ≤ B * ∫ x, f x ^ 2 ∂μ - A ^ 2 at hfin; linarith

private theorem cfc_sqrt_row_sq_sum_le_trace {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosSemidef)
    (i : Fin 2) : CFC.sqrt A i 0 ^ 2 + CFC.sqrt A i 1 ^ 2 ≤ A.trace := by
  have hsq := congrArg (fun M ↦ M i i) (CFC.sqrt_mul_sqrt_self A hA.nonneg)
  have ht := congrArg (fun M ↦ M 1 0) (show (CFC.sqrt A)ᵀ = CFC.sqrt A by
    simpa using (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] at hsq ht
  have h00 : 0 ≤ A 0 0 := hA.diag_nonneg; have h11 : 0 ≤ A 1 1 := hA.diag_nonneg
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  fin_cases i <;> dsimp at hsq ⊢
  · rw [← ht] at hsq; nlinarith [h00, h11]
  · rw [ht] at hsq; nlinarith [h00, h11]

/-- Pointwise `ℓ^∞` bound `‖liftRealMatrix (CFC.sqrt A) *ᵥ v.ofLp‖ ≤ √A.trace * ‖v‖` for a
`2 × 2` positive semidefinite real matrix `A`. -/
theorem norm_liftRealMatrix_cfc_sqrt_apply_le {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.PosSemidef) (v : EuclideanSpace ℂ (Fin 2)) :
    ‖liftRealMatrix (CFC.sqrt A) *ᵥ v.ofLp‖ ≤ √A.trace * ‖v‖ := by
  have h00 : 0 ≤ A 0 0 := hA.diag_nonneg; have h11 : 0 ≤ A 1 1 := hA.diag_nonneg
  have htr : 0 ≤ A.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; linarith [h00, h11]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
  have hrow := cfc_sqrt_row_sq_sum_le_trace hA i
  have hv2 : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
    simpa [Fin.sum_univ_two] using EuclideanSpace.norm_sq_eq v
  have htri : ‖(liftRealMatrix (CFC.sqrt A) *ᵥ v.ofLp) i‖ ≤
      |CFC.sqrt A i 0| * ‖v 0‖ + |CFC.sqrt A i 1| * ‖v 1‖ := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, liftRealMatrix_apply]
    exact (norm_add_le _ _).trans_eq
      (by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs])
  have hsq : ‖(liftRealMatrix (CFC.sqrt A) *ᵥ v.ofLp) i‖ ^ 2 ≤ A.trace * ‖v‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs : (|CFC.sqrt A i 0| * ‖v 0‖ + |CFC.sqrt A i 1| * ‖v 1‖) ^ 2 ≤
        (CFC.sqrt A i 0 ^ 2 + CFC.sqrt A i 1 ^ 2) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
      nlinarith [sq_abs (CFC.sqrt A i 0), sq_abs (CFC.sqrt A i 1),
        sq_nonneg (|CFC.sqrt A i 0| * ‖v 1‖ - |CFC.sqrt A i 1| * ‖v 0‖)]
    nlinarith [h1, hcs, hv2, mul_le_mul_of_nonneg_right hrow
      (add_nonneg (sq_nonneg ‖v 0‖) (sq_nonneg ‖v 1‖))]
  calc ‖(liftRealMatrix (CFC.sqrt A) *ᵥ v.ofLp) i‖
      = √(‖(liftRealMatrix (CFC.sqrt A) *ᵥ v.ofLp) i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(A.trace * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √A.trace * ‖v‖ := by rw [Real.sqrt_mul htr, Real.sqrt_sq (norm_nonneg _)]

private theorem inner_liftRealMatrix_symm {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : Sᵀ = S)
    (v w : Fin 2 → ℂ) :
    ⟪WithLp.toLp 2 (liftRealMatrix S *ᵥ v), WithLp.toLp 2 w⟫_ℂ =
      ⟪WithLp.toLp 2 v, WithLp.toLp 2 (liftRealMatrix S *ᵥ w)⟫_ℂ := by
  have h10 : S 1 0 = S 0 1 := by simpa using congrArg (fun M ↦ M 1 0) hS.symm
  simp only [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
    liftRealMatrix_apply, map_add, map_mul, Complex.conj_ofReal, h10]; ring

private theorem restrictWeightedL2H_memLp {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a x₁ x₂ : ℝ}
    (hx₁₂ : x₁ ≤ x₂) (u : WeightedL2H H a x₂) :
    MemLp (u : L2C a x₂) 2 (canonicalMeasure a x₁) :=
  (Lp.memLp (u : L2C a x₂)).mono_measure <| by
    rw [← canonicalMeasure_restrict_Icc hx₁₂]; exact Measure.restrict_le_self

/-- Restriction of an element of `WeightedL2H H a x₂` to `WeightedL2H H a x₁` for `x₁ ≤ x₂`. -/
noncomputable def restrictWeightedL2H {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x₁ x₂ : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx₁ : x₁ ∈ Icc a b) (hx₂ : x₂ ∈ Icc a b)
    (hx₁₂ : x₁ ≤ x₂) (u : WeightedL2H H a x₂) : WeightedL2H H a x₁ :=
  let hm := restrictWeightedL2H_memLp hx₁₂ u
  ⟨hm.toLp _, by
    rw [mem_weightedL2H_iff hH hx₁]
    have hcm : canonicalMeasure a x₁ ≪ canonicalMeasure a x₂ := by
      rw [← canonicalMeasure_restrict_Icc hx₁₂]
      exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
    filter_upwards [hm.coeFn_toLp, hcm ((mem_weightedL2H_iff hH hx₂ _).mp u.2)] with _ h1 h2
    rw [h1]; exact h2⟩

/-- `restrictWeightedL2H hH hx₁ hx₂ hx₁₂ u` agrees `canonicalMeasure a x₁`-almost everywhere with
`u`. -/
theorem coeFn_restrictWeightedL2H {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x₁ x₂ : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx₁ : x₁ ∈ Icc a b) (hx₂ : x₂ ∈ Icc a b)
    (hx₁₂ : x₁ ≤ x₂) (u : WeightedL2H H a x₂) :
    ((restrictWeightedL2H hH hx₁ hx₂ hx₁₂ u :
        Lp (EuclideanSpace ℂ (Fin 2)) 2 (canonicalMeasure a x₁)) :
        ℝ → EuclideanSpace ℂ (Fin 2))
      =ᵐ[canonicalMeasure a x₁]
      (u : Lp (EuclideanSpace ℂ (Fin 2)) 2 (canonicalMeasure a x₂)) :=
  (restrictWeightedL2H_memLp hx₁₂ u).coeFn_toLp

/-- Adjunction between zero-extension `extendWeightedL2H` and restriction `restrictWeightedL2H`. -/
theorem inner_extendWeightedL2H {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x₁ x₂ : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx₁ : x₁ ∈ Icc a b) (hx₂ : x₂ ∈ Icc a b)
    (hx₁₂ : x₁ ≤ x₂) (u₁ : WeightedL2H H a x₁) (u₂ : WeightedL2H H a x₂) :
    ⟪extendWeightedL2H hH hx₁ hx₂ hx₁₂ u₁, u₂⟫_ℂ =
      ⟪u₁, restrictWeightedL2H hH hx₁ hx₂ hx₁₂ u₂⟫_ℂ := by
  rw [inner_weightedL2H_eq_integral hx₂.1, inner_weightedL2H_eq_integral hx₁.1,
    intervalIntegral.integral_of_le hx₂.1, intervalIntegral.integral_of_le hx₁.1]; congr 1
  have hv₁ := ae_Ioc_of_ae_cm (coeFn_extendWeightedL2H hH hx₁ hx₂ hx₁₂ u₁)
  have hr₂ := ae_Ioc_of_ae_cm (coeFn_restrictWeightedL2H hH hx₁ hx₂ hx₁₂ u₂)
  have hind : ∫ t in Ioc a x₂, ⟪(extendWeightedL2H hH hx₁ hx₂ hx₁₂ u₁ : L2C a x₂) t,
      (u₂ : L2C a x₂) t⟫_ℂ = ∫ t in Ioc a x₂, (Icc a x₁).indicator
        (fun t ↦ ⟪(u₁ : L2C a x₁) t, (u₂ : L2C a x₂) t⟫_ℂ) t := by
    refine integral_congr_ae ?_; filter_upwards [hv₁] with t ht; rw [ht]
    by_cases h : t ∈ Icc a x₁
    · rw [indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h, inner_zero_left]
  rw [hind, setIntegral_indicator measurableSet_Icc, Ioc_inter_Icc_of_le hx₁₂]
  exact integral_congr_ae (by filter_upwards [hr₂] with t ht; rw [ht])

/-- Coordinate integral representation of the Weyl–Titchmarsh transform `weylTransform` in terms
of `(transferMatrix H a t z)⁻¹ *ᵥ (symplecticJ *ᵥ (liftRealMatrix (CFC.sqrt (H t)) *ᵥ u t))`. -/
theorem weylTransform_eq_integral_sqrt {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (hpos : 0 < ∫ t in a..x, H t 0 0)
    (u : WeightedL2H H a x) (z : ℂ) :
    weylTransform hH hx hpos u z = (Real.pi : ℂ)⁻¹ * ∫ t in a..x,
      ((transferMatrix H a t z)⁻¹ *ᵥ (symplecticJ *ᵥ (liftRealMatrix (CFC.sqrt (H t)) *ᵥ
        ((u : Lp (EuclideanSpace ℂ (Fin 2)) 2 (canonicalMeasure a x)) t).ofLp))) 1 := by
  rw [weylTransform_apply, inner_weightedL2H_eq_integral hx.1, intervalIntegral.integral_of_le hx.1,
    intervalIntegral.integral_of_le hx.1]; congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_Ioc_of_ae_cm (WeightedL2H.coeFn_basisVec hH hx z),
    ae_restrict_mem measurableSet_Ioc] with t hb ht
  have htm : t ∈ Icc a b := ⟨ht.1.le, ht.2.trans hx.2⟩
  rw [hb, inner_liftRealMatrix_symm (by
    simpa using (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (H t))).isHermitian.eq)]
  have hinv := inv_mul_symplecticJ_of_det_eq_one (det_transferMatrix hH htm z)
  have hrow1 : ∀ v : Fin 2 → ℂ, ((transferMatrix H a t z)⁻¹ *ᵥ (symplecticJ *ᵥ v)) 1 =
      transferMatrix H a t z 0 0 * v 0 + transferMatrix H a t z 1 0 * v 1 := fun v ↦ by
    rw [Matrix.mulVec_mulVec, hinv]
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two, symplecticJ_one_zero,
      symplecticJ_one_one]
  rw [hrow1, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, transferMatrix_conj, Matrix.map_apply,
    starRingEnd_self_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero]; ring

private theorem transferMatrix_entry_norm_le {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) {t : ℝ} (ht : t ∈ Icc a b) (z : ℂ) (i j : Fin 2) :
    ‖transferMatrix H a t z i j‖ ≤
      Real.exp (‖z‖ * ∫ s in a..b, ‖symplecticJReal * H s‖) := by
  let K := ∫ s in a..b, ‖symplecticJReal * H s‖
  have hsum : Summable (fun n : ℕ ↦ ‖z‖ ^ n * (K ^ n / (n.factorial : ℝ))) := by
    simpa [mul_pow, mul_div_assoc] using Real.summable_pow_div_factorial (‖z‖ * K)
  have hle : ∀ n : ℕ, ‖z ^ n * (picardVolterraTerm H a n t i j : ℂ)‖ ≤
      ‖z‖ ^ n * (K ^ n / (n.factorial : ℝ)) := fun n ↦ by
    rw [norm_mul, norm_pow, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left
      ((Matrix.norm_apply_le_l2_opNorm _ i j).trans (norm_picardVolterraTerm_le_endpoint hH n ht))
      (pow_nonneg (norm_nonneg z) n)
  rw [transferMatrix_apply hH ht z i j]
  calc ‖∑' n : ℕ, z ^ n * (picardVolterraTerm H a n t i j : ℂ)‖
      ≤ ∑' n : ℕ, ‖z ^ n * (picardVolterraTerm H a n t i j : ℂ)‖ :=
        norm_tsum_le_tsum_norm (hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle)
    _ ≤ ∑' n : ℕ, ‖z‖ ^ n * (K ^ n / (n.factorial : ℝ)) :=
        (hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle).tsum_le_tsum hle hsum
    _ = Real.exp (‖z‖ * K) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        exact tsum_congr fun n ↦ by rw [mul_pow, mul_div_assoc]

private theorem transferMatrix_inv_eq {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) {t : ℝ} (ht : t ∈ Icc a b) (z : ℂ) :
    (transferMatrix H a t z)⁻¹ = -symplecticJ * (transferMatrix H a t z)ᵀ * symplecticJ :=
  inv_eq_symplecticJ_conj_of_det_eq_one (det_transferMatrix hH ht z)

private lemma inv_symplectic_entries (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (-symplecticJ * Mᵀ * symplecticJ) 0 0 = M 1 1 ∧
      (-symplecticJ * Mᵀ * symplecticJ) 0 1 = -M 0 1 ∧
      (-symplecticJ * Mᵀ * symplecticJ) 1 0 = -M 1 0 ∧
      (-symplecticJ * Mᵀ * symplecticJ) 1 1 = M 0 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, symplecticJ_zero_zero, symplecticJ_zero_one,
      symplecticJ_one_zero, symplecticJ_one_one]

/-- Exponential entrywise norm bound on the inverse transfer matrix `(transferMatrix H a t z)⁻¹`. -/
theorem transferMatrix_inv_entry_norm_le {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) {t : ℝ} (ht : t ∈ Icc a b) (z : ℂ) (i j : Fin 2) :
    ‖(transferMatrix H a t z)⁻¹ i j‖ ≤
      Real.exp (‖z‖ * ∫ s in a..b, ‖symplecticJReal * H s‖) := by
  rw [transferMatrix_inv_eq hH ht z]
  have h := inv_symplectic_entries (transferMatrix H a t z)
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [h.1]; exact transferMatrix_entry_norm_le hH ht z 1 1
  · rw [h.2.1, norm_neg]; exact transferMatrix_entry_norm_le hH ht z 0 1
  · rw [h.2.2.1, norm_neg]; exact transferMatrix_entry_norm_le hH ht z 1 0
  · rw [h.2.2.2]; exact transferMatrix_entry_norm_le hH ht z 0 0

private theorem differentiable_transferMatrix_inv_entry {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {a b : ℝ} (hH : IsCanonicalHamiltonianOn H a b) {t : ℝ} (ht : t ∈ Icc a b) (i j : Fin 2) :
    Differentiable ℂ (fun z ↦ (transferMatrix H a t z)⁻¹ i j) := by
  simp_rw [transferMatrix_inv_eq hH ht]
  have h (z : ℂ) := inv_symplectic_entries (transferMatrix H a t z)
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp_rw [(h _).1]; exact differentiable_transferMatrix hH ht 1 1
  · simp_rw [(h _).2.1]; exact (differentiable_transferMatrix hH ht 0 1).neg
  · simp_rw [(h _).2.2.1]; exact (differentiable_transferMatrix hH ht 1 0).neg
  · simp_rw [(h _).2.2.2]; exact differentiable_transferMatrix hH ht 0 0

/-- Sup-norm bound `‖M *ᵥ v‖ ≤ 2 * B * ‖v‖` for a `2 × 2` complex matrix with entry norms
bounded by `B`. -/
theorem norm_mat2_mulVec_le {M : Matrix (Fin 2) (Fin 2) ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (v : Fin 2 → ℂ) : ‖M *ᵥ v‖ ≤ 2 * B * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  calc ‖M i 0 * v 0 + M i 1 * v 1‖
      ≤ ‖M i 0‖ * ‖v 0‖ + ‖M i 1‖ * ‖v 1‖ :=
        (norm_add_le _ _).trans_eq (by simp only [norm_mul])
    _ ≤ B * ‖v‖ + B * ‖v‖ := add_le_add (mul_le_mul (hM i 0) (norm_le_pi_norm v 0)
        (norm_nonneg _) hB) (mul_le_mul (hM i 1) (norm_le_pi_norm v 1) (norm_nonneg _) hB)
    _ = 2 * B * ‖v‖ := by ring

/-- Measurability and `Icc a x`-integrability of `t ↦ liftRealMatrix (CFC.sqrt (H t)) *ᵥ u t`
together with its `√(H t).trace * ‖u t‖` majorant for `u ∈ WeightedL2H H a x`. -/
theorem integrableOn_sqrt_mul_L2 {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (u : WeightedL2H H a x) :
    let g : ℝ → Fin 2 → ℂ := fun t ↦ liftRealMatrix (CFC.sqrt (H t)) *ᵥ
      ((u : Lp (EuclideanSpace ℂ (Fin 2)) 2 (canonicalMeasure a x)) t).ofLp
    AEStronglyMeasurable g (volume.restrict (Icc a x)) ∧
      IntegrableOn (fun t ↦ √(H t).trace *
        ‖(u : Lp (EuclideanSpace ℂ (Fin 2)) 2 (canonicalMeasure a x)) t‖) (Icc a x) ∧
      IntegrableOn g (Icc a x) := by
  intro g
  have htr_int : IntegrableOn (fun t ↦ (H t).trace) (Icc a x) :=
    (isCanonicalHamiltonianOn_iff_trace.mp hH).2.2.1.mono_set (Icc_subset_Icc_right hx.2)
  have hu_sq : IntegrableOn (fun t ↦ ‖(u : L2C a x) t‖ ^ 2) (Icc a x) := by
    have h1 := ((Lp.memLp (u : L2C a x)).norm.integrable_sq).smul_measure
      (c := ENNReal.ofReal Real.pi) ENNReal.ofReal_ne_top
    rwa [← volume_restrict_Icc_eq_smul_cm] at h1
  have hu_meas : AEStronglyMeasurable (fun t ↦ (u : L2C a x) t) (volume.restrict (Icc a x)) := by
    rw [volume_restrict_Icc_eq_smul_cm]
    exact (Lp.aestronglyMeasurable (u : L2C a x)).smul_measure _
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Icc a x)) := by
    have hm : ∀ i j, AEStronglyMeasurable (fun t ↦ (CFC.sqrt (H t) i j : ℂ))
        (volume.restrict (Icc a x)) := fun i j ↦
      (Complex.continuous_ofReal.measurable.comp ((measurable_pi_iff.mp
        (measurable_pi_iff.mp Matrix.measurable_cfc_sqrt i) j))).comp_aemeasurable
        (hH.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono (Icc_subset_Icc_right hx.2) le_rfl)).aemeasurable
        |>.aestronglyMeasurable
    have hu_c : ∀ j, AEStronglyMeasurable (fun t ↦ ((u : L2C a x) t).ofLp j)
        (volume.restrict (Icc a x)) := fun j ↦
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) j).comp_aestronglyMeasurable hu_meas
    have hg0 : AEStronglyMeasurable (fun t ↦ g t 0) (volume.restrict (Icc a x)) := by
      rw [show (fun t ↦ g t 0) = fun t ↦ (CFC.sqrt (H t) 0 0 : ℂ) * ((u : L2C a x) t).ofLp 0 +
          (CFC.sqrt (H t) 0 1 : ℂ) * ((u : L2C a x) t).ofLp 1 from funext fun t ↦ by
        simp only [g, Matrix.mulVec, dotProduct, Fin.sum_univ_two, liftRealMatrix_apply]]
      exact ((hm 0 0).mul (hu_c 0)).add ((hm 0 1).mul (hu_c 1))
    have hg1 : AEStronglyMeasurable (fun t ↦ g t 1) (volume.restrict (Icc a x)) := by
      rw [show (fun t ↦ g t 1) = fun t ↦ (CFC.sqrt (H t) 1 0 : ℂ) * ((u : L2C a x) t).ofLp 0 +
          (CFC.sqrt (H t) 1 1 : ℂ) * ((u : L2C a x) t).ofLp 1 from funext fun t ↦ by
        simp only [g, Matrix.mulVec, dotProduct, Fin.sum_univ_two, liftRealMatrix_apply]]
      exact ((hm 1 0).mul (hu_c 0)).add ((hm 1 1).mul (hu_c 1))
    have heq : g = fun t ↦ ![g t 0, g t 1] := by ext t i; fin_cases i <;> rfl
    rw [heq]
    have hc : Continuous (fun p : ℂ × ℂ ↦ ![p.1, p.2]) :=
      continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
    exact hc.comp_aestronglyMeasurable (hg0.prodMk hg1)
  have hprod_int : IntegrableOn (fun t ↦ √(H t).trace * ‖(u : L2C a x) t‖) (Icc a x) := by
    refine (htr_int.add hu_sq).mono' ?_ ?_
    · refine (Real.continuous_sqrt.comp_aestronglyMeasurable ?_).mul hu_meas.norm
      have hm0 := ((isCanonicalHamiltonianOn_iff_trace.mp hH).2.1 0 0).mono_measure
        (Measure.restrict_mono (Icc_subset_Icc_right hx.2) le_rfl)
      have hm1 := ((isCanonicalHamiltonianOn_iff_trace.mp hH).2.1 1 1).mono_measure
        (Measure.restrict_mono (Icc_subset_Icc_right hx.2) le_rfl)
      rw [show (fun t ↦ (H t).trace) = fun t ↦ H t 0 0 + H t 1 1 from
        funext fun t ↦ Matrix.trace_fin_two (H t)]
      exact hm0.add hm1
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have h00 : 0 ≤ H t 0 0 := (hH.posSemidef (Icc_subset_Icc_right hx.2 ht)).diag_nonneg
      have h11 : 0 ≤ H t 1 1 := (hH.posSemidef (Icc_subset_Icc_right hx.2 ht)).diag_nonneg
      have htr_nn : 0 ≤ (H t).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; linarith [h00, h11]
      dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (√(H t).trace - ‖(u : L2C a x) t‖), Real.mul_self_sqrt htr_nn]
  refine ⟨hg_meas, hprod_int, hprod_int.mono' hg_meas ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact norm_liftRealMatrix_cfc_sqrt_apply_le (hH.posSemidef (Icc_subset_Icc_right hx.2 ht)) _

private theorem differentiable_setIntegral_of_bound {μ : Measure ℝ} {F : ℂ → ℝ → ℂ}
    (hmeas : ∀ z : ℂ, AEStronglyMeasurable (F z) μ) (hint : ∀ z : ℂ, Integrable (F z) μ)
    (hdiff : ∀ᵐ s ∂μ, Differentiable ℂ (fun z ↦ F z s))
    (hbd : ∀ R : ℝ, ∃ B : ℝ → ℝ, Integrable B μ ∧ ∀ᵐ s ∂μ, ∀ z : ℂ, ‖z‖ ≤ R → ‖F z s‖ ≤ B s) :
    Differentiable ℂ (fun z ↦ ∫ s, F z s ∂μ) := fun z₀ ↦ by
  obtain ⟨B, hB_int, hB_le⟩ := hbd (‖z₀‖ + 2)
  let F' : ℂ → ℝ → ℂ := fun z s ↦ deriv (fun w ↦ F w s) z
  have hF'_meas : AEStronglyMeasurable (F' z₀) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n : ℕ ↦
      ((hmeas (z₀ + ((n : ℂ) + 1)⁻¹)).sub (hmeas z₀)).const_mul ((n : ℂ) + 1)) ?_
    filter_upwards [hdiff] with s hs
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n ↦
          inv_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < n + 1).ne'))
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun n : ℕ ↦ ‖((n : ℂ) + 1)⁻¹‖) = fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := by
        ext n; rw [norm_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hnorm]; exact tendsto_inv_atTop_zero.comp hnat
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp (hs z₀).hasDerivAt).comp hlim
    simpa [Function.comp_def, smul_eq_mul, inv_inv] using hslope
  have hbd_deriv : ∀ᵐ s ∂μ, ∀ z ∈ Metric.ball z₀ 1, ‖F' z s‖ ≤ B s := by
    filter_upwards [hdiff, hB_le] with s hs hBs z hz
    refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
      (hs.differentiableOn.diffContOnCl_ball (subset_univ _)) fun w hw ↦ hBs w ?_).trans_eq
      (div_one _)
    have h1' : ‖w - z‖ = 1 := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hw
    have h2' : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
    have htri1 : ‖w‖ ≤ ‖w - z₀‖ + ‖z₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (w - z₀) z₀
    have htri2 : ‖w - z₀‖ ≤ ‖w - z‖ + ‖z - z₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (w - z) (z - z₀)
    linarith [h1', h2', htri1, htri2]
  have hhas : ∀ᵐ s ∂μ, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (fun w ↦ F w s) (F' z s) z :=
    hdiff.mono fun s hs z _ ↦ (hs z).hasDerivAt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall hmeas) (hint z₀) hF'_meas hbd_deriv hB_int hhas).2.differentiableAt

private noncomputable def mat2MulVecCLM :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ M *ᵥ w, map_add' := M.mulVec_add,
          map_smul' := fun (r : ℝ) w ↦ by simp [Matrix.mulVec_smul] }
      map_add' := fun M N ↦ by
        ext w i; change ((M + N) *ᵥ w) i = (M *ᵥ w) i + (N *ᵥ w) i; rw [Matrix.add_mulVec]; rfl
      map_smul' := fun (r : ℝ) M ↦ by
        ext w i; change ((r • M) *ᵥ w) i = r • (M *ᵥ w) i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
          Complex.real_smul]; ring }

private theorem ac_const {E : Type*} [NormedAddCommGroup E] (c : E) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) a b :=
  (LipschitzWith.const' c (K := (0 : ℝ≥0))).lipschitzOnWith.absolutelyContinuousOnInterval

private theorem ac_mat2_mulVec_sub {a x₂ : ℝ} {A : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {y : ℝ → Fin 2 → ℂ} (v : Fin 2 → ℂ)
    (hA : AbsolutelyContinuousOnInterval A a x₂)
    (hy : AbsolutelyContinuousOnInterval y a x₂) :
    AbsolutelyContinuousOnInterval (fun t ↦ A t *ᵥ (y t - v)) a x₂ :=
  AbsolutelyContinuousOnInterval.comp_of_contDiffAt
    (AbsolutelyContinuousOnInterval.prodMk hA (hy.sub (ac_const v a x₂)))
    (fun _ _ ↦ mat2MulVecCLM.isBoundedBilinearMap.contDiff.contDiffAt)

private theorem Z_integral_props {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x₂ : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx₂ : x₂ ∈ Icc a b)
    {g : ℝ → Fin 2 → ℂ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Icc a x₂)))
    (hg_int : IntegrableOn g (Icc a x₂)) :
    let Z : ℝ → ℂ → Fin 2 → ℂ := fun t z ↦
      ∫ s in a..t, (transferMatrix H a s z)⁻¹ *ᵥ (symplecticJ *ᵥ g s)
    let K := ∫ s in a..b, ‖symplecticJReal * H s‖
    (∀ t ∈ Icc a x₂, Differentiable ℂ (Z t)) ∧
    (∀ z, ∀ t ∈ Icc a x₂, IntervalIntegrable
      (fun s ↦ (transferMatrix H a s z)⁻¹ *ᵥ (symplecticJ *ᵥ g s)) volume a t) ∧
    (∀ z, AbsolutelyContinuousOnInterval (fun t ↦ Z t z) a x₂) ∧
    (∀ z, ∀ᵐ t ∂volume.restrict (Icc a x₂),
      HasDerivAt (fun s ↦ Z s z) ((transferMatrix H a t z)⁻¹ *ᵥ (symplecticJ *ᵥ g t)) t) ∧
    (∀ t ∈ Icc a x₂, ∀ z : ℂ, ‖Z t z‖ ≤ 4 * Real.exp (‖z‖ * K) * ∫ s in a..x₂, ‖g s‖) := by
  intro Z K
  have hK : 0 ≤ K := intervalIntegral.integral_nonneg hH.le fun s _ ↦ norm_nonneg _
  have hJ : ∀ v : Fin 2 → ℂ, ‖symplecticJ *ᵥ v‖ ≤ 2 * ‖v‖ := fun v ↦ by
    refine (norm_mat2_mulVec_le zero_le_one (fun i j ↦ ?_) v).trans (by ring_nf; rfl)
    fin_cases i <;> fin_cases j <;> simp [symplecticJ_zero_zero, symplecticJ_zero_one,
      symplecticJ_one_zero, symplecticJ_one_one]
  have hmeas_int : ∀ z, ∀ t ∈ Icc a x₂,
      AEStronglyMeasurable (fun s ↦ (transferMatrix H a s z)⁻¹ *ᵥ (symplecticJ *ᵥ g s))
        (volume.restrict (Icc a t)) ∧
      IntegrableOn (fun s ↦ (transferMatrix H a s z)⁻¹ *ᵥ (symplecticJ *ᵥ g s)) (Icc a t) := by
    intro z t ht
    have hM_cont : ContinuousOn (fun s ↦ (transferMatrix H a s z)⁻¹) (Icc a t) := by
      have hc := (continuousOn_transferMatrix hH z).mono (Icc_subset_Icc_right (ht.2.trans hx₂.2))
      have htr : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ Mᵀ) :=
        continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply_apply j i
      have hlin : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ -symplecticJ * Mᵀ * symplecticJ) :=
        (continuous_const.mul htr).mul continuous_const
      exact (hlin.comp_continuousOn hc).congr fun s hs ↦
        transferMatrix_inv_eq hH ⟨hs.1, hs.2.trans (ht.2.trans hx₂.2)⟩ z
    have hmeas : AEStronglyMeasurable
        (fun s ↦ (transferMatrix H a s z)⁻¹ *ᵥ (symplecticJ *ᵥ g s))
        (volume.restrict (Icc a t)) := by
      have hg_t := hg_meas.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl)
      have hM_m := hM_cont.aestronglyMeasurable (μ := volume) measurableSet_Icc
      have hc_mv : Continuous (fun p : Matrix (Fin 2) (Fin 2) ℂ × (Fin 2 → ℂ) ↦
          p.1 *ᵥ (symplecticJ *ᵥ p.2)) := by
        refine continuous_pi fun i ↦ ?_
        have heq : (fun p : Matrix (Fin 2) (Fin 2) ℂ × (Fin 2 → ℂ) ↦
            (p.1 *ᵥ (symplecticJ *ᵥ p.2)) i) =
            fun p ↦ p.1 i 0 * (-p.2 1) + p.1 i 1 * p.2 0 := by
          ext p; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, symplecticJ_zero_zero,
            symplecticJ_zero_one, symplecticJ_one_zero, symplecticJ_one_one]
        rw [heq]
        exact (((continuous_apply_apply i 0).comp continuous_fst).mul
          ((continuous_apply 1 |>.comp continuous_snd).neg)).add
          (((continuous_apply_apply i 1).comp continuous_fst).mul
            (continuous_apply 0 |>.comp continuous_snd))
      exact hc_mv.comp_aestronglyMeasurable (hM_m.prodMk hg_t)
    refine ⟨hmeas, ((hg_int.mono_set (Icc_subset_Icc_right ht.2)).norm.const_mul
      (4 * Real.exp (‖z‖ * K))).mono' hmeas ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hsm : s ∈ Icc a b := ⟨hs.1, hs.2.trans (ht.2.trans hx₂.2)⟩
    refine (norm_mat2_mulVec_le (Real.exp_pos _).le (transferMatrix_inv_entry_norm_le hH hsm z) _)
      |>.trans ?_
    calc 2 * Real.exp (‖z‖ * K) * ‖symplecticJ *ᵥ g s‖
        ≤ 2 * Real.exp (‖z‖ * K) * (2 * ‖g s‖) :=
          mul_le_mul_of_nonneg_left (hJ _) (by positivity)
      _ = 4 * Real.exp (‖z‖ * K) * ‖g s‖ := by ring
  have hii : ∀ z, ∀ t ∈ Icc a x₂, IntervalIntegrable
      (fun s ↦ (transferMatrix H a s z)⁻¹ *ᵥ (symplecticJ *ᵥ g s)) volume a t :=
    fun z t ht ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hmeas_int z t ht).2
  refine ⟨?_, hii, ?_, ?_, ?_⟩
  · intro t ht; rw [differentiable_pi]; intro i
    have hcomp : ∀ z, Z t z i = ∫ s in Ioc a t,
        ((transferMatrix H a s z)⁻¹ *ᵥ (symplecticJ *ᵥ g s)) i := fun z ↦ by
      rw [← intervalIntegral.integral_of_le ht.1]
      exact (projC i).intervalIntegral_comp_comm (hii z t ht) |>.symm
    simp_rw [hcomp]
    refine differentiable_setIntegral_of_bound (μ := volume.restrict (Ioc a t))
      (fun z ↦ (continuous_apply i).comp_aestronglyMeasurable
        ((hmeas_int z t ht).1.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)))
      (fun z ↦ (projC i).integrable_comp
        ((hmeas_int z t ht).2.mono_set Ioc_subset_Icc_self))
      ?_ (fun R ↦ ⟨fun s ↦ 4 * Real.exp (max R 0 * K) * ‖g s‖, ?_, ?_⟩)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsm : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans (ht.2.trans hx₂.2)⟩
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact ((differentiable_transferMatrix_inv_entry hH hsm i 0).mul (differentiable_const _)).add
        ((differentiable_transferMatrix_inv_entry hH hsm i 1).mul (differentiable_const _))
    · exact ((hg_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).norm
        |>.const_mul (4 * Real.exp (max R 0 * K)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs z hz
      have hsm : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans (ht.2.trans hx₂.2)⟩
      refine (norm_le_pi_norm _ i).trans <|
        (norm_mat2_mulVec_le (Real.exp_pos _).le (transferMatrix_inv_entry_norm_le hH hsm z) _)
          |>.trans ?_
      have hexp : Real.exp (‖z‖ * K) ≤ Real.exp (max R 0 * K) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hz.trans (le_max_left R 0)) hK)
      calc 2 * Real.exp (‖z‖ * K) * ‖symplecticJ *ᵥ g s‖
          ≤ 2 * Real.exp (max R 0 * K) * (2 * ‖g s‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp zero_le_two) (hJ _) (norm_nonneg _)
              (by positivity)
        _ = 4 * Real.exp (max R 0 * K) * ‖g s‖ := by ring
  · intro z
    exact (hii z x₂ (right_mem_Icc.mpr hx₂.1)).absolutelyContinuousOnInterval_intervalIntegral'
      left_mem_uIcc
  · intro z
    have hdrv := (hii z x₂ (right_mem_Icc.mpr hx₂.1)).ae_hasDerivAt_integral
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hdrv] with t ht htm
    exact ht (Icc_subset_uIcc htm) a left_mem_uIcc
  · intro t ht z
    rw [show Z t z = ∫ s in Ioc a t, (transferMatrix H a s z)⁻¹ *ᵥ (symplecticJ *ᵥ g s) from
      intervalIntegral.integral_of_le ht.1]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hbd_int : IntegrableOn (fun s ↦ 4 * Real.exp (‖z‖ * K) * ‖g s‖) (Icc a x₂) :=
      hg_int.norm.const_mul _
    calc ∫ s in Ioc a t, ‖(transferMatrix H a s z)⁻¹ *ᵥ (symplecticJ *ᵥ g s)‖
        ≤ ∫ s in Ioc a t, 4 * Real.exp (‖z‖ * K) * ‖g s‖ := by
          refine setIntegral_mono_on ?_
            (hbd_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
            measurableSet_Ioc fun s hs ↦ ?_
          · exact IntegrableOn.mono_set (hmeas_int z t ht).2.norm Ioc_subset_Icc_self
          · have hsm : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans (ht.2.trans hx₂.2)⟩
            refine (norm_mat2_mulVec_le (Real.exp_pos _).le
              (transferMatrix_inv_entry_norm_le hH hsm z) _).trans ?_
            nlinarith [hJ (g s), Real.exp_pos (‖z‖ * K)]
      _ ≤ ∫ s in Ioc a x₂, 4 * Real.exp (‖z‖ * K) * ‖g s‖ := by
          refine setIntegral_mono_set (hbd_int.mono_set Ioc_subset_Icc_self) ?_
            (Eventually.of_forall fun _ h ↦ ⟨h.1, h.2.trans ht.2⟩)
          filter_upwards with s; positivity
      _ = 4 * Real.exp (‖z‖ * K) * ∫ s in a..x₂, ‖g s‖ := by
          rw [← intervalIntegral.integral_of_le hx₂.1, intervalIntegral.integral_const_mul]

/-- Interval integrability on `[a, x]` of the Weyl–Titchmarsh transform integrand for any
`u ∈ WeightedL2H H a x` and `z ∈ ℂ`. -/
theorem intervalIntegrable_weylIntegrand {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (u : WeightedL2H H a x)
    (z : ℂ) :
    IntervalIntegrable (fun t ↦ (transferMatrix H a t z)⁻¹ *ᵥ (symplecticJ *ᵥ
      (liftRealMatrix (CFC.sqrt (H t)) *ᵥ
        ((u : Lp (EuclideanSpace ℂ (Fin 2)) 2 (canonicalMeasure a x)) t).ofLp))) volume a x :=
  have ⟨hm, _, hi⟩ := integrableOn_sqrt_mul_L2 hH hx u
  (Z_integral_props hH hx hm hi).2.1 z x (right_mem_Icc.mpr hx.1)

private theorem ae_hasDerivAt_mat2_mulVec {A A' : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {w w' : ℝ → Fin 2 → ℂ} {t : ℝ} (hA : HasDerivAt A (A' t) t) (hw : HasDerivAt w (w' t) t) :
    HasDerivAt (fun s ↦ A s *ᵥ w s) (A' t *ᵥ w t + A t *ᵥ w' t) t :=
  (mat2MulVecCLM.hasFDerivAt.comp_hasDerivAt t hA).clm_apply hw

private theorem ae_hasDerivAt_energyForm {a x : ℝ}
    {y y' : ℝ → Fin 2 → ℂ} (hy : AbsolutelyContinuousOnInterval y a x)
    (hy' : ∀ᵐ t ∂volume.restrict (Icc a x), HasDerivAt y (y' t) t) :
    AbsolutelyContinuousOnInterval
        (fun t ↦ 2 * ((starRingEnd ℂ (y t 0) * y t 1).im)) a x ∧
      ∀ᵐ t ∂volume.restrict (Icc a x),
        HasDerivAt (fun s ↦ 2 * ((starRingEnd ℂ (y s 0) * y s 1).im))
          (2 * (starRingEnd ℂ (y t 0) * y' t 1 + starRingEnd ℂ (y' t 0) * y t 1).im) t := by
  let Φ : (Fin 2 → ℂ) → ℝ := fun v ↦ 2 * ((v 0).re * (v 1).im - (v 0).im * (v 1).re)
  have hΦ_eq : (fun t ↦ 2 * ((starRingEnd ℂ (y t 0) * y t 1).im)) = Φ ∘ y := by
    ext t; simp [Φ, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have hΦ_cd : ContDiff ℝ 1 Φ := by
    have hr0 : ContDiff ℝ 1 (Complex.reCLM.comp (projC 0)) :=
      (Complex.reCLM.comp (projC 0)).contDiff
    have hi0 : ContDiff ℝ 1 (Complex.imCLM.comp (projC 0)) :=
      (Complex.imCLM.comp (projC 0)).contDiff
    have hr1 : ContDiff ℝ 1 (Complex.reCLM.comp (projC 1)) :=
      (Complex.reCLM.comp (projC 1)).contDiff
    have hi1 : ContDiff ℝ 1 (Complex.imCLM.comp (projC 1)) :=
      (Complex.imCLM.comp (projC 1)).contDiff
    exact contDiff_const.mul ((hr0.mul hi1).sub (hi0.mul hr1))
  refine ⟨?_, ?_⟩
  · rw [hΦ_eq]
    exact AbsolutelyContinuousOnInterval.comp_of_contDiffAt hy (fun _ _ ↦ hΦ_cd.contDiffAt)
  · filter_upwards [hy'] with t ht
    have hr0 : HasDerivAt (fun s ↦ (y s 0).re) (y' t 0).re t :=
      (Complex.reCLM.comp (projC 0)).hasFDerivAt.comp_hasDerivAt t ht
    have hi0 : HasDerivAt (fun s ↦ (y s 0).im) (y' t 0).im t :=
      (Complex.imCLM.comp (projC 0)).hasFDerivAt.comp_hasDerivAt t ht
    have hr1 : HasDerivAt (fun s ↦ (y s 1).re) (y' t 1).re t :=
      (Complex.reCLM.comp (projC 1)).hasFDerivAt.comp_hasDerivAt t ht
    have hi1 : HasDerivAt (fun s ↦ (y s 1).im) (y' t 1).im t :=
      (Complex.imCLM.comp (projC 1)).hasFDerivAt.comp_hasDerivAt t ht
    have hdrv := ((hr0.mul hi1).sub (hi0.mul hr1)).const_mul 2
    rw [hΦ_eq]
    convert hdrv using 1
    · ext u; simp [Φ]
    · simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

private theorem y_energy_norm_bound
    {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b)
    {g : WeightedL2H H a x} {Y : ℝ → ℂ → Fin 2 → ℂ}
    (hY_ac : ∀ z, AbsolutelyContinuousOnInterval (fun t ↦ Y t z) a x)
    (hY_drv : ∀ z, ∀ᵐ t ∂volume.restrict (Icc a x),
      HasDerivAt (fun s ↦ Y s z) (symplecticJ *ᵥ
        (z • liftRealMatrix (H t) *ᵥ Y t z +
          liftRealMatrix (CFC.sqrt (H t)) *ᵥ ((g : L2C a x) t).ofLp)) t)
    (hYx : ∀ z : ℂ, Y x z = 0) (hYa1 : ∀ z : ℂ, Y a z 1 = 0) :
    let Ig : ℝ := ∫ t in a..x, ‖(g : L2C a x) t‖ ^ 2
    let T : ℝ := ∫ t in a..x, (H t).trace
    let G1 : ℝ := ∫ t in a..x, ‖liftRealMatrix (CFC.sqrt (H t)) *ᵥ ((g : L2C a x) t).ofLp‖
    (∀ t ∈ Icc a x, ∀ z : ℂ, z.im ≠ 0 →
      ‖Y t z‖ ≤ 2 * (‖z‖ * √T * √Ig / |z.im| + G1)) ∧
    (∀ t ∈ Icc a x, ‖Y t 0‖ ≤ 2 * G1) := by
  intro Ig T G1
  let gtilde : ℝ → Fin 2 → ℂ := fun t ↦
    liftRealMatrix (CFC.sqrt (H t)) *ᵥ ((g : L2C a x) t).ofLp
  obtain ⟨_, _, hgt_int⟩ := integrableOn_sqrt_mul_L2 hH hx g
  have hT_int : IntegrableOn (fun t ↦ (H t).trace) (Icc a x) :=
    (isCanonicalHamiltonianOn_iff_trace.mp hH).2.2.1.mono_set (Icc_subset_Icc_right hx.2)
  have hT_nn : 0 ≤ T := intervalIntegral.integral_nonneg hx.1 fun t ht ↦ by
    have htm : t ∈ Icc a b := ⟨ht.1, ht.2.trans hx.2⟩
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    linarith [(hH.posSemidef htm).diag_nonneg (i := 0), (hH.posSemidef htm).diag_nonneg (i := 1)]
  have hg_sq : IntegrableOn (fun t ↦ ‖(g : L2C a x) t‖ ^ 2) (Icc a x) := by
    have h1 := ((Lp.memLp (g : L2C a x)).norm.integrable_sq).smul_measure
      (c := ENNReal.ofReal Real.pi) ENNReal.ofReal_ne_top
    rwa [← volume_restrict_Icc_eq_smul_cm] at h1
  have hg_meas : AEStronglyMeasurable (fun t ↦ (g : L2C a x) t) (volume.restrict (Icc a x)) := by
    rw [volume_restrict_Icc_eq_smul_cm]; exact (Lp.aestronglyMeasurable _).smul_measure _
  have hIg_nn : 0 ≤ Ig := intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ sq_nonneg _
  have hJ_le : ∀ v : Fin 2 → ℂ, ‖symplecticJ *ᵥ v‖ ≤ 2 * ‖v‖ := fun v ↦ by
    refine (norm_mat2_mulVec_le zero_le_one (fun i j ↦ ?_) v).trans (by ring_nf; rfl)
    fin_cases i <;> fin_cases j <;> simp [symplecticJ_zero_zero, symplecticJ_zero_one,
      symplecticJ_one_zero, symplecticJ_one_one]
  refine ⟨?_, ?_⟩
  · intro t ht z hz_im
    let HY : ℝ → EuclideanSpace ℂ (Fin 2) := fun s ↦
      WithLp.toLp 2 (liftRealMatrix (CFC.sqrt (H s)) *ᵥ Y s z)
    have hY_cont : ContinuousOn (fun s ↦ Y s z) (Icc a x) := by
      have hc := (hY_ac z).continuousOn'; rwa [uIcc_of_le hx.1] at hc
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hY_cont.norm
    let MY := max M 0
    have hMY_le : ∀ s ∈ Icc a x, ‖Y s z‖ ≤ MY := fun s hs ↦
      (hM ⟨s, hs, rfl⟩).trans (le_max_left _ _)
    have hHY_meas : AEStronglyMeasurable HY (volume.restrict (Icc a x)) := by
      have hm_sqrt : ∀ i j, AEStronglyMeasurable (fun s ↦ (CFC.sqrt (H s) i j : ℂ))
          (volume.restrict (Icc a x)) := fun i j ↦
        (Complex.continuous_ofReal.measurable.comp ((measurable_pi_iff.mp
          (measurable_pi_iff.mp Matrix.measurable_cfc_sqrt i) j))).comp_aemeasurable
          (hH.aestronglyMeasurable.mono_measure
            (Measure.restrict_mono (Icc_subset_Icc_right hx.2) le_rfl)).aemeasurable
          |>.aestronglyMeasurable
      have hY_m : AEStronglyMeasurable (fun s ↦ Y s z) (volume.restrict (Icc a x)) :=
        hY_cont.aestronglyMeasurable measurableSet_Icc
      have hYc : ∀ j, AEStronglyMeasurable (fun s ↦ Y s z j) (volume.restrict (Icc a x)) :=
        fun j ↦ (continuous_apply j).comp_aestronglyMeasurable hY_m
      have hcomp : ∀ i, AEStronglyMeasurable (fun s ↦ (HY s).ofLp i)
          (volume.restrict (Icc a x)) := fun i ↦ by
        have heq : (fun s ↦ (HY s).ofLp i) = fun s ↦
            (CFC.sqrt (H s) i 0 : ℂ) * Y s z 0 + (CFC.sqrt (H s) i 1 : ℂ) * Y s z 1 := by
          ext s; simp [HY, Matrix.mulVec, dotProduct, Fin.sum_univ_two, liftRealMatrix_apply]
        rw [heq]; exact ((hm_sqrt i 0).mul (hYc 0)).add ((hm_sqrt i 1).mul (hYc 1))
      have hpi : AEStronglyMeasurable (fun s ↦ (HY s).ofLp) (volume.restrict (Icc a x)) := by
        have heq : (fun s ↦ (HY s).ofLp) = fun s ↦ ![(HY s).ofLp 0, (HY s).ofLp 1] := by
          ext s i; fin_cases i <;> rfl
        rw [heq]
        have hc : Continuous (fun p : ℂ × ℂ ↦ ![p.1, p.2]) :=
          continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
        exact hc.comp_aestronglyMeasurable ((hcomp 0).prodMk (hcomp 1))
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp_aestronglyMeasurable hpi
    have hHY_sq_int : IntegrableOn (fun s ↦ ‖HY s‖ ^ 2) (Icc a x) := by
      refine (hT_int.const_mul (4 * MY ^ 2)).mono' (hHY_meas.norm.pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hsm : s ∈ Icc a b := ⟨hs.1, hs.2.trans hx.2⟩
      have hpsd := hH.posSemidef hsm
      have htr_nn : 0 ≤ (H s).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
        linarith [hpsd.diag_nonneg (i := 0), hpsd.diag_nonneg (i := 1)]
      have hle := norm_liftRealMatrix_cfc_sqrt_apply_le hpsd (WithLp.toLp 2 (Y s z))
      have hnsq : ‖WithLp.toLp 2 (Y s z)‖ ^ 2 = ‖Y s z 0‖ ^ 2 + ‖Y s z 1‖ ^ 2 := by
        simpa [Fin.sum_univ_two] using EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (Y s z))
      have hY2 : ‖WithLp.toLp 2 (Y s z)‖ ^ 2 ≤ 2 * MY ^ 2 := by
        rw [hnsq]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm (Y s z) 0).trans
          (hMY_le s hs)) 2, pow_le_pow_left₀ (norm_nonneg _)
          ((norm_le_pi_norm (Y s z) 1).trans (hMY_le s hs)) 2]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hHY2 : ‖HY s‖ ^ 2 =
          ‖(liftRealMatrix (CFC.sqrt (H s)) *ᵥ Y s z) 0‖ ^ 2 +
            ‖(liftRealMatrix (CFC.sqrt (H s)) *ᵥ Y s z) 1‖ ^ 2 := by
        simpa [HY, Fin.sum_univ_two] using EuclideanSpace.norm_sq_eq (HY s)
      have hle_pi : ∀ i, ‖(liftRealMatrix (CFC.sqrt (H s)) *ᵥ Y s z) i‖ ≤
          √(H s).trace * ‖WithLp.toLp 2 (Y s z)‖ := fun i ↦
        (norm_le_pi_norm (liftRealMatrix (CFC.sqrt (H s)) *ᵥ Y s z) i).trans hle
      have hsq_sum : ‖HY s‖ ^ 2 ≤ 2 * (√(H s).trace * ‖WithLp.toLp 2 (Y s z)‖) ^ 2 := by
        rw [hHY2]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hle_pi 0) 2,
          pow_le_pow_left₀ (norm_nonneg _) (hle_pi 1) 2]
      calc ‖HY s‖ ^ 2 ≤ 2 * (√(H s).trace * ‖WithLp.toLp 2 (Y s z)‖) ^ 2 := hsq_sum
        _ = 2 * ((H s).trace * ‖WithLp.toLp 2 (Y s z)‖ ^ 2) := by
            rw [mul_pow, Real.sq_sqrt htr_nn]
        _ ≤ 2 * ((H s).trace * (2 * MY ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY2 htr_nn) zero_le_two
        _ = 4 * MY ^ 2 * (H s).trace := by ring
    have hHY_g_int : IntegrableOn (fun s ↦ ‖HY s‖ * ‖(g : L2C a x) s‖) (Icc a x) := by
      refine (hHY_sq_int.add hg_sq).mono' (hHY_meas.norm.mul hg_meas.norm) ?_
      filter_upwards with s
      rw [Real.norm_of_nonneg (by positivity)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖HY s‖ - ‖(g : L2C a x) s‖)]
    have him_int : IntegrableOn (fun s ↦ (⟪HY s, (g : L2C a x) s⟫_ℂ).im) (Icc a x) := by
      refine hHY_g_int.mono'
        (Complex.imCLM.continuous.comp_aestronglyMeasurable
          (continuous_inner.comp_aestronglyMeasurable (hHY_meas.prodMk hg_meas))) ?_
      filter_upwards with s
      rw [Real.norm_eq_abs]
      exact (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)
    obtain ⟨hΦ_ac, hΦ_drv⟩ := ae_hasDerivAt_energyForm (hY_ac z) (hY_drv z)
    have hΦ_eq_drv : ∀ᵐ s ∂volume.restrict (Ioc a x),
        HasDerivAt (fun u ↦ 2 * ((starRingEnd ℂ (Y u z 0) * Y u z 1).im))
          (2 * z.im * ‖HY s‖ ^ 2 + 2 * (⟪HY s, (g : L2C a x) s⟫_ℂ).im) s := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hΦ_drv,
        ae_restrict_mem measurableSet_Ioc] with s hs hsm
      have hsab : s ∈ Icc a b := ⟨hsm.1.le, hsm.2.trans hx.2⟩
      have hpsd := hH.posSemidef hsab
      have hw : 2 * (starRingEnd ℂ (Y s z 0) * (symplecticJ *ᵥ (z • liftRealMatrix (H s) *ᵥ Y s z +
          gtilde s)) 1 + starRingEnd ℂ ((symplecticJ *ᵥ (z • liftRealMatrix (H s) *ᵥ Y s z +
          gtilde s)) 0) * Y s z 1).im =
          2 * z.im * ‖HY s‖ ^ 2 + 2 * (⟪HY s, (g : L2C a x) s⟫_ℂ).im := by
        let w : Fin 2 → ℂ := z • liftRealMatrix (H s) *ᵥ Y s z + gtilde s
        have hj0 : (symplecticJ *ᵥ w) 0 = -w 1 := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, symplecticJ_zero_zero,
            symplecticJ_zero_one]
        have hj1 : (symplecticJ *ᵥ w) 1 = w 0 := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, symplecticJ_one_zero,
            symplecticJ_one_one]
        have him_w : (starRingEnd ℂ (Y s z 0) * w 0 + starRingEnd ℂ (-w 1) * Y s z 1).im =
            (⟪WithLp.toLp 2 (Y s z), WithLp.toLp 2 w⟫_ℂ).im := by
          rw [EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two]
          simp [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
        have hw_split : WithLp.toLp 2 w =
            z • WithLp.toLp 2 (liftRealMatrix (H s) *ᵥ Y s z) + WithLp.toLp 2 (gtilde s) := rfl
        have h1 : ⟪WithLp.toLp 2 (Y s z), z • WithLp.toLp 2 (liftRealMatrix (H s) *ᵥ Y s z)⟫_ℂ =
            z * ((‖HY s‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_smul_right]
          have hin := (inner_liftRealMatrix_cfc_sqrt hpsd (WithLp.toLp 2 (Y s z))
            (WithLp.toLp 2 (Y s z))).symm
          change z * ⟪WithLp.toLp 2 (Y s z), WithLp.toLp 2 (liftRealMatrix (H s) *ᵥ Y s z)⟫_ℂ = _
          rw [hin, inner_self_eq_norm_sq_to_K]
          change z * (↑‖HY s‖) ^ 2 = z * ↑(‖HY s‖ ^ 2)
          rw [Complex.ofReal_pow]
        have h2 : ⟪WithLp.toLp 2 (Y s z), WithLp.toLp 2 (gtilde s)⟫_ℂ =
            ⟪HY s, (g : L2C a x) s⟫_ℂ := by
          have hS_sym : (CFC.sqrt (H s))ᵀ = CFC.sqrt (H s) := by
            simpa using (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (H s))).isHermitian.eq
          have hin := (inner_liftRealMatrix_symm hS_sym (Y s z)
            ((g : L2C a x) s).ofLp).symm
          simpa [HY, gtilde] using hin
        change 2 * (starRingEnd ℂ (Y s z 0) * (symplecticJ *ᵥ w) 1 +
            starRingEnd ℂ ((symplecticJ *ᵥ w) 0) * Y s z 1).im = _
        rw [hj0, hj1, him_w, hw_split, inner_add_right, h1, h2, Complex.add_im, mul_add]
        simp [Complex.mul_im, sq]; ring
      rwa [hw] at hs
    have hint_id := hΦ_ac.integral_eq_sub_of_ae_hasDerivAt
      ((ae_restrict_iff' measurableSet_Ioc).mp hΦ_eq_drv |>.mono fun s hs hsm ↦ by
        rw [uIoc_of_le hx.1] at hsm; exact hs hsm)
    have hΦx : 2 * (starRingEnd ℂ (Y x z 0) * Y x z 1).im = 0 := by simp [hYx z]
    have hΦa : 2 * (starRingEnd ℂ (Y a z 0) * Y a z 1).im = 0 := by simp [hYa1 z]
    rw [hΦx, hΦa, sub_zero] at hint_id
    have hint1 : IntervalIntegrable (fun s ↦ 2 * z.im * ‖HY s‖ ^ 2) volume a x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr (hHY_sq_int.const_mul _)
    have hint2 : IntervalIntegrable (fun s ↦ 2 * (⟪HY s, (g : L2C a x) s⟫_ℂ).im) volume a x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr (him_int.const_mul _)
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hint_id
    let IY : ℝ := ∫ s in a..x, ‖HY s‖ ^ 2
    have hIY_nn : 0 ≤ IY := intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ sq_nonneg _
    have h_bal : z.im * IY = -∫ s in a..x, (⟪HY s, (g : L2C a x) s⟫_ℂ).im := by
      change 2 * z.im * IY + 2 * ∫ s in a..x, (⟪HY s, (g : L2C a x) s⟫_ℂ).im = 0 at hint_id
      linarith
    have h_abs : |z.im| * IY ≤ ∫ s in a..x, ‖HY s‖ * ‖(g : L2C a x) s‖ := by
      calc |z.im| * IY = |z.im * IY| := by rw [abs_mul, abs_of_nonneg hIY_nn]
        _ = |∫ s in a..x, (⟪HY s, (g : L2C a x) s⟫_ℂ).im| := by rw [h_bal, abs_neg]
        _ = ‖∫ s in a..x, (⟪HY s, (g : L2C a x) s⟫_ℂ).im‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ s in a..x, ‖(⟪HY s, (g : L2C a x) s⟫_ℂ).im‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx.1
        _ ≤ ∫ s in a..x, ‖HY s‖ * ‖(g : L2C a x) s‖ := by
            refine intervalIntegral.integral_mono_on hx.1
              ((intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr him_int.norm)
              ((intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr hHY_g_int) fun s _ ↦ ?_
            rw [Real.norm_eq_abs]; exact (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)
    have h_cs : (∫ s in a..x, ‖HY s‖ * ‖(g : L2C a x) s‖) ^ 2 ≤ IY * Ig := by
      dsimp only [IY, Ig]
      rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
        intervalIntegral.integral_of_le hx.1]
      exact sq_integral_mul_le (hHY_sq_int.mono_set Ioc_subset_Icc_self)
        (hg_sq.mono_set Ioc_subset_Icc_self) (hHY_g_int.mono_set Ioc_subset_Icc_self)
    have hIY_le : IY ≤ Ig / z.im ^ 2 := by
      have hz2 : 0 < z.im ^ 2 := sq_pos_of_ne_zero hz_im
      rw [le_div_iff₀ hz2]
      have hsq1 := pow_le_pow_left₀ (by positivity) h_abs 2
      have hsq2 : (|z.im| * IY) ^ 2 = z.im ^ 2 * IY * IY := by rw [mul_pow, sq_abs]; ring
      rcases eq_or_lt_of_le hIY_nn with h0 | hpos
      · rw [← h0, zero_mul]; exact hIg_nn
      · exact le_of_mul_le_mul_right (by linarith [hsq2 ▸ hsq1.trans h_cs]) hpos
    have hY_ac_sub : AbsolutelyContinuousOnInterval (fun s ↦ Y s z) t x := by
      refine (hY_ac z).mono ?_
      rw [uIcc_of_le ht.2, uIcc_of_le hx.1]
      exact Icc_subset_Icc_left ht.1
    have hY_int_eq : Y t z = -∫ s in t..x, symplecticJ *ᵥ (z • liftRealMatrix (H s) *ᵥ Y s z +
        gtilde s) := by
      have hdrv_t := hY_ac_sub.integral_eq_sub_of_ae_hasDerivAt
        ((ae_restrict_iff' measurableSet_Ioc).mp
          (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans
            (Icc_subset_Icc_left ht.1)) (hY_drv z)) |>.mono fun s hs hsm ↦ by
              rw [uIoc_of_le ht.2] at hsm; exact hs hsm)
      rw [hYx z, zero_sub] at hdrv_t
      exact (neg_neg (Y t z)).symm.trans (congrArg Neg.neg hdrv_t.symm)
    have hH_tr_HY_int : IntegrableOn (fun s ↦ √(H s).trace * ‖HY s‖) (Icc a x) := by
      refine (hT_int.add hHY_sq_int).mono' ?_ ?_
      · refine (Real.continuous_sqrt.comp_aestronglyMeasurable ?_).mul hHY_meas.norm
        have hm0 := ((isCanonicalHamiltonianOn_iff_trace.mp hH).2.1 0 0).mono_measure
          (Measure.restrict_mono (Icc_subset_Icc_right hx.2) le_rfl)
        have hm1 := ((isCanonicalHamiltonianOn_iff_trace.mp hH).2.1 1 1).mono_measure
          (Measure.restrict_mono (Icc_subset_Icc_right hx.2) le_rfl)
        rw [show (fun s ↦ (H s).trace) = fun s ↦ H s 0 0 + H s 1 1 from
          funext fun s ↦ Matrix.trace_fin_two (H s)]
        exact hm0.add hm1
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have hpsd := hH.posSemidef ⟨hs.1, hs.2.trans hx.2⟩
        have htr_nn : 0 ≤ (H s).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
          linarith [hpsd.diag_nonneg (i := 0), hpsd.diag_nonneg (i := 1)]
        rw [Real.norm_of_nonneg (by positivity)]
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (√(H s).trace - ‖HY s‖), Real.mul_self_sqrt htr_nn]
    have hcs_T : (∫ s in t..x, √(H s).trace * ‖HY s‖) ≤ √T * √Ig / |z.im| := by
      have hsq : (∫ s in t..x, √(H s).trace * ‖HY s‖) ^ 2 ≤ (√T * √Ig / |z.im|) ^ 2 := by
        rw [intervalIntegral.integral_of_le ht.2]
        have hsq_eq : EqOn (fun s ↦ √(H s).trace ^ 2) (fun s ↦ (H s).trace) (Ioc t x) := by
          intro s hs
          have hpsd := hH.posSemidef ⟨ht.1.trans hs.1.le, hs.2.trans hx.2⟩
          exact Real.sq_sqrt <| by
            simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
            linarith [hpsd.diag_nonneg (i := 0), hpsd.diag_nonneg (i := 1)]
        have hsqrt_sq_int : IntegrableOn (fun s ↦ √(H s).trace ^ 2) (Ioc t x) :=
          (hT_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1))).congr_fun
            (fun s hs ↦ (hsq_eq hs).symm) measurableSet_Ioc
        have hcs2 := sq_integral_mul_le hsqrt_sq_int
          (hHY_sq_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)))
          (hH_tr_HY_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)))
        rw [setIntegral_congr_fun measurableSet_Ioc hsq_eq] at hcs2
        have hT_sub : ∫ s in Ioc t x, (H s).trace ≤ T := by
          dsimp only [T]; rw [intervalIntegral.integral_of_le hx.1]
          refine setIntegral_mono_set (hT_int.mono_set Ioc_subset_Icc_self) ?_
            (Eventually.of_forall fun s hs ↦ ⟨ht.1.trans_lt hs.1, hs.2⟩)
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hpsd := hH.posSemidef ⟨hs.1.le, hs.2.trans hx.2⟩
          change 0 ≤ (H s).trace
          simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
          linarith [hpsd.diag_nonneg (i := 0), hpsd.diag_nonneg (i := 1)]
        have hIY_sub : ∫ s in Ioc t x, ‖HY s‖ ^ 2 ≤ IY := by
          dsimp only [IY]; rw [intervalIntegral.integral_of_le hx.1]
          refine setIntegral_mono_set (hHY_sq_int.mono_set Ioc_subset_Icc_self)
            (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall fun s hs ↦ ⟨ht.1.trans_lt hs.1, hs.2⟩)
        have hprod : (∫ s in Ioc t x, (H s).trace) * ∫ s in Ioc t x, ‖HY s‖ ^ 2 ≤
            T * (Ig / z.im ^ 2) :=
          mul_le_mul hT_sub (hIY_sub.trans hIY_le)
            (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _) hT_nn
        calc (∫ s in Ioc t x, √(H s).trace * ‖HY s‖) ^ 2 ≤
              (∫ s in Ioc t x, (H s).trace) * ∫ s in Ioc t x, ‖HY s‖ ^ 2 := hcs2
          _ ≤ T * (Ig / z.im ^ 2) := hprod
          _ = (√T * √Ig / |z.im|) ^ 2 := by
              rw [div_pow, mul_pow, Real.sq_sqrt hT_nn, Real.sq_sqrt hIg_nn, sq_abs]; ring
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    have hnorm_bnd : ∀ s ∈ Icc t x,
        ‖symplecticJ *ᵥ (z • liftRealMatrix (H s) *ᵥ Y s z + gtilde s)‖ ≤
          2 * (‖z‖ * (√(H s).trace * ‖HY s‖) + ‖gtilde s‖) := fun s hs ↦ by
      refine (hJ_le _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
      have hpsd := hH.posSemidef ⟨ht.1.trans hs.1, hs.2.trans hx.2⟩
      have heq : liftRealMatrix (H s) *ᵥ Y s z =
          liftRealMatrix (CFC.sqrt (H s)) *ᵥ (HY s).ofLp := by
        simp only [HY, Matrix.mulVec_mulVec, ← liftRealMatrix_mul,
          CFC.sqrt_mul_sqrt_self _ hpsd.nonneg]
      rw [heq]
      exact norm_liftRealMatrix_cfc_sqrt_apply_le hpsd (HY s)
    have hii_1 : IntervalIntegrable (fun s ↦ ‖z‖ * (√(H s).trace * ‖HY s‖)) volume t x :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hH_tr_HY_int.mono_set (Icc_subset_Icc_left ht.1))).const_mul ‖z‖
    have hii_2 : IntervalIntegrable (fun s ↦ ‖gtilde s‖) volume t x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hgt_int.mono_set (Icc_subset_Icc_left ht.1)).norm
    calc ‖Y t z‖ = ‖∫ s in t..x, symplecticJ *ᵥ (z • liftRealMatrix (H s) *ᵥ Y s z +
            gtilde s)‖ := by rw [hY_int_eq, norm_neg]
      _ ≤ ∫ s in t..x, ‖symplecticJ *ᵥ (z • liftRealMatrix (H s) *ᵥ Y s z + gtilde s)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.2
      _ ≤ ∫ s in t..x, 2 * (‖z‖ * (√(H s).trace * ‖HY s‖) + ‖gtilde s‖) := by
          refine intervalIntegral.integral_mono_on ht.2 ?_ ((hii_1.add hii_2).const_mul 2) hnorm_bnd
          have h_ii := hY_ac_sub.intervalIntegrable_of_ae_hasDerivAt
            ((ae_restrict_iff' measurableSet_Ioc).mp (ae_restrict_of_ae_restrict_of_subset
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)) (hY_drv z)) |>.mono
              fun s hs hsm ↦ by rw [uIoc_of_le ht.2] at hsm; exact hs hsm)
          exact h_ii.norm
      _ = 2 * (‖z‖ * ∫ s in t..x, √(H s).trace * ‖HY s‖) + 2 * ∫ s in t..x, ‖gtilde s‖ := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hii_1 hii_2,
            intervalIntegral.integral_const_mul]; ring
      _ ≤ 2 * (‖z‖ * (√T * √Ig / |z.im|)) + 2 * G1 := by
          refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs_T
            (norm_nonneg _)) zero_le_two) (mul_le_mul_of_nonneg_left ?_ zero_le_two)
          dsimp only [G1]
          rw [intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le hx.1]
          exact setIntegral_mono_set (hgt_int.mono_set Ioc_subset_Icc_self).norm
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Eventually.of_forall fun s hs ↦ ⟨ht.1.trans_lt hs.1, hs.2⟩)
      _ = 2 * (‖z‖ * √T * √Ig / |z.im| + G1) := by ring
  · intro t ht
    have hY_ac_sub : AbsolutelyContinuousOnInterval (fun s ↦ Y s 0) t x := by
      refine (hY_ac 0).mono ?_
      rw [uIcc_of_le ht.2, uIcc_of_le hx.1]
      exact Icc_subset_Icc_left ht.1
    have hY_int_eq : Y t 0 = -∫ s in t..x, symplecticJ *ᵥ gtilde s := by
      have hdrv_t := hY_ac_sub.integral_eq_sub_of_ae_hasDerivAt
        ((ae_restrict_iff' measurableSet_Ioc).mp
          (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans
            (Icc_subset_Icc_left ht.1)) (hY_drv 0)) |>.mono fun s hs hsm ↦ by
              rw [uIoc_of_le ht.2] at hsm
              simpa only [zero_smul, zero_add] using hs hsm)
      rw [hYx 0, zero_sub] at hdrv_t
      exact (neg_neg (Y t 0)).symm.trans (congrArg Neg.neg hdrv_t.symm)
    have hG_sub : ∫ s in t..x, ‖gtilde s‖ ≤ G1 := by
      dsimp only [G1]
      rw [intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le hx.1]
      exact setIntegral_mono_set (hgt_int.mono_set Ioc_subset_Icc_self).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun s hs ↦ ⟨ht.1.trans_lt hs.1, hs.2⟩)
    have hii_g : IntervalIntegrable (fun s ↦ ‖gtilde s‖) volume t x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hgt_int.mono_set (Icc_subset_Icc_left ht.1)).norm
    calc ‖Y t 0‖ = ‖∫ s in t..x, symplecticJ *ᵥ gtilde s‖ := by rw [hY_int_eq, norm_neg]
      _ ≤ ∫ s in t..x, ‖symplecticJ *ᵥ gtilde s‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.2
      _ ≤ ∫ s in t..x, 2 * ‖gtilde s‖ := by
          refine intervalIntegral.integral_mono_on ht.2 ?_ (hii_g.const_mul 2) fun s _ ↦ hJ_le _
          have h_ii := hY_ac_sub.intervalIntegrable_of_ae_hasDerivAt
            ((ae_restrict_iff' measurableSet_Ioc).mp (ae_restrict_of_ae_restrict_of_subset
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)) (hY_drv 0)) |>.mono
              fun s hs hsm ↦ by
                rw [uIoc_of_le ht.2] at hsm
                simpa only [zero_smul, zero_add] using hs hsm)
          exact h_ii.norm
      _ = 2 * ∫ s in t..x, ‖gtilde s‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ 2 * G1 := mul_le_mul_of_nonneg_left hG_sub zero_le_two

/-- Existence of a `z`-independent absolutely continuous solution `y₀` for any `g` in the kernel
of the Weyl–Titchmarsh transform. -/
theorem exists_y0_of_mem_ker_weylTransform
    {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (hpos : 0 < ∫ t in a..x, H t 0 0)
    (g : WeightedL2H H a x)
    (hg : g ∈ LinearMap.ker (weylTransform hH hx hpos).toLinearMap) :
    ∃ y₀ : ℝ → Fin 2 → ℂ,
      let gtilde : ℝ → Fin 2 → ℂ := fun t ↦ liftRealMatrix (CFC.sqrt (H t)) *ᵥ
        ((g : Lp (EuclideanSpace ℂ (Fin 2)) 2 (canonicalMeasure a x)) t).ofLp
      let Z : ℝ → ℂ → Fin 2 → ℂ := fun t z ↦
        ∫ s in a..t, (transferMatrix H a s z)⁻¹ *ᵥ (symplecticJ *ᵥ gtilde s)
      AbsolutelyContinuousOnInterval y₀ a x ∧
      ContinuousOn y₀ (Icc a x) ∧
      y₀ x = 0 ∧
      y₀ a 1 = 0 ∧
      (∀ t ∈ Icc a x, ∀ z : ℂ, (transferMatrix H a t z)⁻¹ *ᵥ y₀ t = Z t z - Z x z) ∧
      (∀ᵐ t ∂volume.restrict (Icc a x), HasDerivAt y₀ (symplecticJ *ᵥ gtilde t) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc a x), liftRealMatrix (H t) *ᵥ y₀ t = 0) ∧
      (∀ᵐ t ∂volume.restrict (Icc a x),
        y₀ t 0 * (symplecticJ *ᵥ gtilde t) 1 - y₀ t 1 * (symplecticJ *ᵥ gtilde t) 0 = 0) := by
  let gtilde : ℝ → Fin 2 → ℂ := fun t ↦
    liftRealMatrix (CFC.sqrt (H t)) *ᵥ ((g : L2C a x) t).ofLp
  obtain ⟨hgt_meas, _, hgt_int⟩ := integrableOn_sqrt_mul_L2 hH hx g
  let Z : ℝ → ℂ → Fin 2 → ℂ := fun t z ↦
    ∫ s in a..t, (transferMatrix H a s z)⁻¹ *ᵥ (symplecticJ *ᵥ gtilde s)
  let K := ∫ s in a..b, ‖symplecticJReal * H s‖
  obtain ⟨hZ_diff, hZ_ii, hZ_ac, hZ_drv, hZ_bd⟩ := Z_integral_props hH hx hgt_meas hgt_int
  let Y : ℝ → ℂ → Fin 2 → ℂ := fun t z ↦ transferMatrix H a t z *ᵥ (Z t z - Z x z)
  have hYx : ∀ z : ℂ, Y x z = 0 := fun z ↦ by simp [Y]
  have hYa1 : ∀ z : ℂ, Y a z 1 = 0 := fun z ↦ by
    have hker : weylTransform hH hx hpos g = 0 := LinearMap.mem_ker.mp hg
    have hW := congrArg
      (fun F : DeBranges.DeBrangesSpace ((isHermiteBiehler_deBrangesE_iff hH hx).mpr hpos)
          (deBrangesE_ne_zero_ofReal hH hx) ↦ F z) hker
    rw [DeBranges.deBrangesSpace_zero_apply, weylTransform_eq_integral_sqrt hH hx hpos g z,
      mul_eq_zero] at hW
    have hpi : (Real.pi : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hZ1 : Z x z 1 = 0 := by
      have hcomm := (projC 1).intervalIntegral_comp_comm (hZ_ii z x (right_mem_Icc.mpr hx.1))
      exact hcomm.symm.trans (hW.resolve_left hpi)
    have hZa : Z a z = 0 := by simp [Z]
    simp [Y, transferMatrix_initial, hZa, hZ1]
  have hY_ac : ∀ z, AbsolutelyContinuousOnInterval (fun t ↦ Y t z) a x := fun z ↦
    ac_mat2_mulVec_sub (Z x z)
      ((absolutelyContinuousOnInterval_transferMatrix hH z).mono
        (by rw [uIcc_of_le hx.1, uIcc_of_le hH.le]; exact Icc_subset_Icc_right hx.2))
      (hZ_ac z)
  have hY_drv : ∀ z, ∀ᵐ t ∂volume.restrict (Icc a x),
      HasDerivAt (fun s ↦ Y s z) (symplecticJ *ᵥ (z • liftRealMatrix (H t) *ᵥ Y t z +
        gtilde t)) t := fun z ↦ by
    have hM_drv := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hx.2)
      (ae_hasDerivAt_transferMatrix hH z)
    filter_upwards [hM_drv, hZ_drv z, ae_restrict_mem measurableSet_Icc] with t hMt hZt htm
    have htm_ab : t ∈ Icc a b := ⟨htm.1, htm.2.trans hx.2⟩
    have hdt := ae_hasDerivAt_mat2_mulVec
      (A' := fun s ↦ z • (symplecticJ * liftRealMatrix (H s)) * transferMatrix H a s z)
      (w' := fun s ↦ (transferMatrix H a s z)⁻¹ *ᵥ (symplecticJ *ᵥ gtilde s))
      hMt (hZt.sub_const (Z x z))
    have hunit : IsUnit (transferMatrix H a t z).det := by
      rw [det_transferMatrix hH htm_ab]; exact isUnit_one
    have hid : transferMatrix H a t z *ᵥ ((transferMatrix H a t z)⁻¹ *ᵥ (symplecticJ *ᵥ gtilde t)) =
        symplecticJ *ᵥ gtilde t := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    have hsum : (z • (symplecticJ * liftRealMatrix (H t)) * transferMatrix H a t z) *ᵥ
          (Z t z - Z x z) + transferMatrix H a t z *ᵥ
          ((transferMatrix H a t z)⁻¹ *ᵥ (symplecticJ *ᵥ gtilde t)) =
        symplecticJ *ᵥ (z • liftRealMatrix (H t) *ᵥ Y t z + gtilde t) := by
      rw [hid, Matrix.mulVec_add, Matrix.mulVec_smul]
      simp only [Y, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mulVec_mulVec, Matrix.smul_mulVec]
    exact hsum ▸ hdt
  obtain ⟨hbd_nz, hbd_0⟩ := y_energy_norm_bound hH hx hY_ac hY_drv hYx hYa1
  let Ig : ℝ := ∫ t in a..x, ‖(g : L2C a x) t‖ ^ 2
  let T : ℝ := ∫ t in a..x, (H t).trace
  let G1 : ℝ := ∫ t in a..x, ‖gtilde t‖
  have hY_indep : ∀ t ∈ Icc a x, ∀ z : ℂ, Y t z = Y t 0 := fun t ht z ↦ by
    let f : ℂ → Fin 2 → ℂ := fun w ↦ Y t ((1 + Complex.I) * w)
    have hf_diff : Differentiable ℂ f := by
      rw [differentiable_pi]; intro i
      have hYi : Differentiable ℂ (fun u ↦ Y t u i) := by
        simp only [Y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have htm_ab : t ∈ Icc a b := ⟨ht.1, ht.2.trans hx.2⟩
        have hz_sub0 : Differentiable ℂ (fun u ↦ Z t u 0 - Z x u 0) :=
          ((differentiable_pi.mp (hZ_diff t ht)) 0).sub
            ((differentiable_pi.mp (hZ_diff x (right_mem_Icc.mpr hx.1))) 0)
        have hz_sub1 : Differentiable ℂ (fun u ↦ Z t u 1 - Z x u 1) :=
          ((differentiable_pi.mp (hZ_diff t ht)) 1).sub
            ((differentiable_pi.mp (hZ_diff x (right_mem_Icc.mpr hx.1))) 1)
        exact ((differentiable_transferMatrix hH htm_ab i 0).mul hz_sub0).add
          ((differentiable_transferMatrix hH htm_ab i 1).mul hz_sub1)
      exact hYi.comp (differentiable_const _ |>.mul differentiable_id)
    let M := 2 * (√2 * √T * √Ig + G1)
    have h2G1_le_M : 2 * G1 ≤ M := by
      have hp : 0 ≤ √2 * √T * √Ig := by positivity
      dsimp only [M]; linarith [hp]
    have h_norm1I : ‖(1 : ℂ) + Complex.I‖ = √2 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]; norm_num
    have h_axis_re : ∀ r : ℝ, ‖f (r : ℂ)‖ ≤ M := fun r ↦ by
      rcases eq_or_ne r 0 with rfl | hr0
      · simpa [f] using (hbd_0 t ht).trans h2G1_le_M
      · have hz_im : ((1 + Complex.I) * (r : ℂ)).im = r := by simp
        have hzn : ‖(1 + Complex.I) * (r : ℂ)‖ = √2 * |r| := by
          rw [norm_mul, h_norm1I, Complex.norm_real, Real.norm_eq_abs]
        have hle := hbd_nz t ht ((1 + Complex.I) * (r : ℂ)) (by rw [hz_im]; exact hr0)
        have hsim : √2 * |r| * √T * √Ig / |r| = √2 * √T * √Ig := by
          field_simp [abs_ne_zero.mpr hr0]
        rw [hz_im, hzn] at hle
        exact hle.trans_eq (by dsimp only [M, T, Ig, G1]; rw [hsim])
    have h_axis_im : ∀ r : ℝ, ‖f ((r : ℂ) * Complex.I)‖ ≤ M := fun r ↦ by
      rcases eq_or_ne r 0 with rfl | hr0
      · simpa [f] using (hbd_0 t ht).trans h2G1_le_M
      · have hz_im : ((1 + Complex.I) * ((r : ℂ) * Complex.I)).im = r := by simp
        have hzn : ‖(1 + Complex.I) * ((r : ℂ) * Complex.I)‖ = √2 * |r| := by
          rw [norm_mul, norm_mul, h_norm1I, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs]
        have hle := hbd_nz t ht _ (by rw [hz_im]; exact hr0)
        have hsim : √2 * |r| * √T * √Ig / |r| = √2 * √T * √Ig := by
          field_simp [abs_ne_zero.mpr hr0]
        rw [hz_im, hzn] at hle
        exact hle.trans_eq (by dsimp only [M, T, Ig, G1]; rw [hsim])
    have hgrowth : ∀ w : ℂ, ‖f w‖ ≤ (16 * G1) * Real.exp ((2 * √2 * K) * ‖w‖ ^ (1 : ℝ)) :=
      fun w ↦ by
      have htm_ab : t ∈ Icc a b := ⟨ht.1, ht.2.trans hx.2⟩
      let u := (1 + Complex.I) * w
      have hu_n : ‖u‖ = √2 * ‖w‖ := by rw [norm_mul, h_norm1I]
      have hZ_sub : ‖Z t u - Z x u‖ ≤ 8 * G1 * Real.exp (‖u‖ * K) := by
        calc ‖Z t u - Z x u‖ ≤ ‖Z t u‖ + ‖Z x u‖ := norm_sub_le _ _
          _ ≤ 4 * Real.exp (‖u‖ * K) * G1 + 4 * Real.exp (‖u‖ * K) * G1 :=
              add_le_add (hZ_bd t ht u) (hZ_bd x (right_mem_Icc.mpr hx.1) u)
          _ = 8 * G1 * Real.exp (‖u‖ * K) := by ring
      have hM_mul := norm_mat2_mulVec_le (Real.exp_pos _).le
        (transferMatrix_entry_norm_le hH htm_ab u) (Z t u - Z x u)
      calc ‖f w‖ ≤ 2 * Real.exp (‖u‖ * K) * ‖Z t u - Z x u‖ := hM_mul
        _ ≤ 2 * Real.exp (‖u‖ * K) * (8 * G1 * Real.exp (‖u‖ * K)) :=
            mul_le_mul_of_nonneg_left hZ_sub (by positivity)
        _ = (16 * G1) * (Real.exp (‖u‖ * K) * Real.exp (‖u‖ * K)) := by ring
        _ = (16 * G1) * Real.exp (2 * (‖u‖ * K)) := by rw [← Real.exp_add]; ring_nf
        _ = (16 * G1) * Real.exp ((2 * √2 * K) * ‖w‖ ^ (1 : ℝ)) := by
            rw [hu_n, Real.rpow_one]; ring_nf
    have hO : ∀ Q : Set ℂ, f =O[Bornology.cobounded ℂ ⊓ 𝓟 Q]
        fun w ↦ Real.exp ((2 * √2 * K) * ‖w‖ ^ (1 : ℝ)) := fun Q ↦
      Asymptotics.IsBigO.of_bound (16 * G1) <| Filter.Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hgrowth w
    have hbd_all : ∀ w : ℂ, ‖f w‖ ≤ M := fun w ↦ by
      rcases le_total 0 w.re with hre_pos | hre_neg <;>
        rcases le_total 0 w.im with him_pos | him_neg
      · exact PhragmenLindelof.quadrant_I hf_diff.diffContOnCl ⟨1, by norm_num, _, hO _⟩
          (fun r _ ↦ h_axis_re r) (fun r _ ↦ h_axis_im r) hre_pos him_pos
      · exact PhragmenLindelof.quadrant_IV hf_diff.diffContOnCl ⟨1, by norm_num, _, hO _⟩
          (fun r _ ↦ h_axis_re r) (fun r _ ↦ h_axis_im r) hre_pos him_neg
      · exact PhragmenLindelof.quadrant_II hf_diff.diffContOnCl ⟨1, by norm_num, _, hO _⟩
          (fun r _ ↦ h_axis_re r) (fun r _ ↦ h_axis_im r) hre_neg him_pos
      · exact PhragmenLindelof.quadrant_III hf_diff.diffContOnCl ⟨1, by norm_num, _, hO _⟩
          (fun r _ ↦ h_axis_re r) (fun r _ ↦ h_axis_im r) hre_neg him_neg
    have h1I_ne : (1 : ℂ) + Complex.I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    have heq := hf_diff.apply_eq_apply_of_bounded
      (isBounded_iff_forall_norm_le.mpr ⟨M, forall_mem_range.mpr hbd_all⟩)
      (z / (1 + Complex.I)) 0
    simpa [f, mul_div_cancel₀ _ h1I_ne] using heq
  let y₀ : ℝ → Fin 2 → ℂ := fun t ↦ Y t 0
  have hy₀_cont : ContinuousOn y₀ (Icc a x) := by
    have hc := (hY_ac 0).continuousOn'; rwa [uIcc_of_le hx.1] at hc
  have hy₀_drv : ∀ᵐ t ∂volume.restrict (Icc a x), HasDerivAt y₀ (symplecticJ *ᵥ gtilde t) t := by
    filter_upwards [hY_drv 0] with t ht; simpa [y₀, gtilde] using ht
  have hy₀_H : ∀ᵐ t ∂volume.restrict (Icc a x), liftRealMatrix (H t) *ᵥ y₀ t = 0 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (hY_drv 1),
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hy₀_drv,
      ae_restrict_mem measurableSet_Ioo] with t h1 h0 htm
    have hev : (fun s ↦ Y s 1) =ᶠ[𝓝 t] y₀ := by
      filter_upwards [Icc_mem_nhds htm.1 htm.2] with s hs
      exact hY_indep s hs 1
    have h1' := h1.congr_of_eventuallyEq hev.symm
    have hEq := h1'.unique h0
    rw [hY_indep t ⟨htm.1.le, htm.2.le⟩ 1, one_smul] at hEq
    have hJ : symplecticJ *ᵥ (liftRealMatrix (H t) *ᵥ y₀ t) = 0 := by
      have hsub := congrArg (fun v ↦ v - symplecticJ *ᵥ gtilde t) hEq
      rw [Matrix.mulVec_add, add_sub_cancel_right, sub_self] at hsub
      exact hsub
    have hjj : symplecticJ *ᵥ (symplecticJ *ᵥ (liftRealMatrix (H t) *ᵥ y₀ t)) = 0 := by
      rw [hJ, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, symplecticJ_sq, Matrix.neg_mulVec, Matrix.one_mulVec,
      neg_eq_zero] at hjj
    exact hjj
  have hy₀_wr : ∀ᵐ t ∂volume.restrict (Icc a x),
      y₀ t 0 * (symplecticJ *ᵥ gtilde t) 1 - y₀ t 1 * (symplecticJ *ᵥ gtilde t) 0 = 0 := by
    filter_upwards [hy₀_H, ae_restrict_mem measurableSet_Icc] with t hHt htm
    have htm_ab : t ∈ Icc a b := ⟨htm.1, htm.2.trans hx.2⟩
    have hpsd := hH.posSemidef htm_ab
    have hsq0 : ‖WithLp.toLp 2 (liftRealMatrix (CFC.sqrt (H t)) *ᵥ y₀ t)‖ ^ 2 = 0 := by
      have hin := congrArg Complex.re
        (inner_liftRealMatrix_cfc_sqrt hpsd (WithLp.toLp 2 (y₀ t)) (WithLp.toLp 2 (y₀ t)))
      rw [hHt, WithLp.toLp_zero, inner_zero_right, inner_self_eq_norm_sq_to_K] at hin
      simpa [sq, Complex.mul_re] using hin.symm
    have hsq_vec : liftRealMatrix (CFC.sqrt (H t)) *ᵥ y₀ t = 0 := by
      have h0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      ext i; exact congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v i) h0
    have hsym : (CFC.sqrt (H t))ᵀ = CFC.sqrt (H t) := by
      simpa using (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (H t))).isHermitian.eq
    have h10 : CFC.sqrt (H t) 1 0 = CFC.sqrt (H t) 0 1 := by
      simpa using congrArg (fun M ↦ M 1 0) hsym.symm
    have hdot : dotProduct (y₀ t) (gtilde t) =
        dotProduct (liftRealMatrix (CFC.sqrt (H t)) *ᵥ y₀ t) ((g : L2C a x) t).ofLp := by
      simp only [gtilde, dotProduct, Matrix.mulVec, Fin.sum_univ_two, liftRealMatrix_apply, h10]
      ring
    rw [hsq_vec, zero_dotProduct] at hdot
    have hj0 : (symplecticJ *ᵥ gtilde t) 0 = -gtilde t 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, symplecticJ_zero_zero,
        symplecticJ_zero_one]
    have hj1 : (symplecticJ *ᵥ gtilde t) 1 = gtilde t 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, symplecticJ_one_zero, symplecticJ_one_one]
    rw [hj0, hj1]
    simpa [dotProduct, Fin.sum_univ_two] using hdot
  refine ⟨y₀, hY_ac 0, hy₀_cont, hYx 0, hYa1 0, ?_, hy₀_drv, hy₀_H, hy₀_wr⟩
  intro t ht z
  dsimp only [y₀]
  rw [← hY_indep t ht z]
  have htm_ab : t ∈ Icc a b := ⟨ht.1, ht.2.trans hx.2⟩
  have hunit : IsUnit (transferMatrix H a t z).det := by
    rw [det_transferMatrix hH htm_ab]; exact isUnit_one
  dsimp only [Y]
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

/-- A function continuous on `[a, x]` (`a < x`) that vanishes almost everywhere on `[a, x]`
vanishes identically on `[a, x]`. -/
theorem continuousOn_eq_zero_of_ae_eq_zero_Icc {E : Type*} [NormedAddCommGroup E]
    {a x : ℝ} (hax : a < x) {f : ℝ → E} (hf : ContinuousOn f (Icc a x))
    (hae : ∀ᵐ t ∂volume.restrict (Icc a x), f t = 0) :
    ∀ t ∈ Icc a x, f t = 0 := by
  have hIoo : EqOn f 0 (Ioo a x) := by
    intro t₀ ht₀
    by_contra hne
    have hpos : 0 < ‖f t₀‖ := norm_pos_iff.mpr hne
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
      (hf t₀ ⟨ht₀.1.le, ht₀.2.le⟩) ‖f t₀‖ hpos
    let δ' := min δ (min (t₀ - a) (x - t₀))
    have hδ' : 0 < δ' := lt_min hδ_pos (lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2))
    have hsub : Ioo (t₀ - δ') (t₀ + δ') ⊆ Icc a x ∩ {t | f t ≠ 0} := fun t ht ↦ by
      have ha_lt : a < t := by
        have := min_le_right δ (min (t₀ - a) (x - t₀))
        have := min_le_left (t₀ - a) (x - t₀)
        linarith [ht.1]
      have ht_lt : t < x := by
        have := min_le_right δ (min (t₀ - a) (x - t₀))
        have := min_le_right (t₀ - a) (x - t₀)
        linarith [ht.2]
      have hball : dist t t₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        have := min_le_left δ (min (t₀ - a) (x - t₀))
        constructor <;> linarith [ht.1, ht.2]
      have hn : dist (f t) (f t₀) < ‖f t₀‖ := hδ ⟨ha_lt.le, ht_lt.le⟩ hball
      rw [dist_eq_norm] at hn
      exact ⟨⟨ha_lt.le, ht_lt.le⟩, fun h0 ↦ by rw [h0, zero_sub, norm_neg] at hn; exact hn.false⟩
    have hm0 : volume.restrict (Icc a x) {t | f t ≠ 0} = 0 := ae_iff.mp hae
    have hIoo_pos : 0 < volume.restrict (Icc a x) (Ioo (t₀ - δ') (t₀ + δ')) := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr fun t ht ↦ (hsub ht).1,
        Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith [hδ'])
    have hIoo_zero : volume.restrict (Icc a x) (Ioo (t₀ - δ') (t₀ + δ')) = 0 :=
      le_antisymm ((measure_mono (fun t ht ↦ (hsub ht).2)).trans hm0.le) bot_le
    exact hIoo_pos.ne' hIoo_zero
  intro t ht
  rw [← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hf t ht) ε hε
  obtain ⟨s, hs_mem, hs_dist⟩ := Metric.mem_closure_iff.mp
    ((closure_Ioo hax.ne).symm ▸ ht : t ∈ closure (Ioo a x)) δ hδ_pos
  have hs_eq : f s = 0 := hIoo hs_mem
  have h1 := hδ ⟨hs_mem.1.le, hs_mem.2.le⟩ (by simpa [dist_comm] using hs_dist)
  rw [hs_eq, dist_zero_left] at h1
  linarith

/-- If `det (H t) ≠ 0` almost everywhere on `[a, x]`, then `weylTransform` is injective. -/
theorem ker_weylTransform_eq_bot_of_ae_det_ne_zero
    {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (hpos : 0 < ∫ t in a..x, H t 0 0)
    (hdet : ∀ᵐ t ∂volume.restrict (Icc a x), (H t).det ≠ 0) :
    LinearMap.ker (weylTransform hH hx hpos).toLinearMap = ⊥ := by
  have hax : a < x := by
    rcases eq_or_lt_of_le hx.1 with rfl | hlt
    · simp at hpos
    · exact hlt
  rw [eq_bot_iff]; intro g hg
  obtain ⟨y₀, _, hy₀_cont, _, _, _, hy₀_drv, hy₀_H, _⟩ :=
    exists_y0_of_mem_ker_weylTransform hH hx hpos g hg
  have hy₀_ae0 : ∀ᵐ t ∂volume.restrict (Icc a x), y₀ t = 0 := by
    filter_upwards [hy₀_H, hdet] with t hHt hdt
    have hunit : IsUnit (liftRealMatrix (H t)).det := by
      rw [liftRealMatrix_det]; exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hdt)
    calc y₀ t = ((liftRealMatrix (H t))⁻¹ * liftRealMatrix (H t)) *ᵥ y₀ t := by
          rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
      _ = (liftRealMatrix (H t))⁻¹ *ᵥ (liftRealMatrix (H t) *ᵥ y₀ t) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hHt, Matrix.mulVec_zero]
  have hy₀_all0 : ∀ t ∈ Icc a x, y₀ t = 0 :=
    continuousOn_eq_zero_of_ae_eq_zero_Icc hax hy₀_cont hy₀_ae0
  have hgt_0 : ∀ᵐ t ∂volume.restrict (Icc a x),
      liftRealMatrix (CFC.sqrt (H t)) *ᵥ ((g : L2C a x) t).ofLp = 0 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hy₀_drv,
      ae_restrict_mem measurableSet_Ioo] with t ht htm
    have hev : y₀ =ᶠ[𝓝 t] (fun _ ↦ (0 : Fin 2 → ℂ)) := by
      filter_upwards [Icc_mem_nhds htm.1 htm.2] with s hs; exact hy₀_all0 s hs
    have h0 : HasDerivAt y₀ 0 t := (hasDerivAt_const t (0 : Fin 2 → ℂ)).congr_of_eventuallyEq hev
    have hJ0 := ht.unique h0
    have hjj : symplecticJ *ᵥ (symplecticJ *ᵥ
        (liftRealMatrix (CFC.sqrt (H t)) *ᵥ ((g : L2C a x) t).ofLp)) = 0 := by
      rw [hJ0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, symplecticJ_sq, Matrix.neg_mulVec, Matrix.one_mulVec,
      neg_eq_zero] at hjj
    exact hjj
  have hg_ae0 : (g : L2C a x) =ᵐ[canonicalMeasure a x] 0 := by
    change ∀ᵐ t ∂canonicalMeasure a x, (g : L2C a x) t = 0
    rw [← ae_volume_Icc_iff_ae_canonicalMeasure]
    filter_upwards [hgt_0, hdet, ae_restrict_mem measurableSet_Icc] with t hgt hdt htm
    have hpsd := hH.posSemidef ⟨htm.1, htm.2.trans hx.2⟩
    have hsq_det : (CFC.sqrt (H t)).det ≠ 0 := fun h0 ↦ hdt <| by
      rw [← CFC.sqrt_mul_sqrt_self _ hpsd.nonneg, Matrix.det_mul, h0, mul_zero]
    have hunit : IsUnit (liftRealMatrix (CFC.sqrt (H t))).det := by
      rw [liftRealMatrix_det]; exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hsq_det)
    have hof0 : ((g : L2C a x) t).ofLp = 0 :=
      calc ((g : L2C a x) t).ofLp
          = ((liftRealMatrix (CFC.sqrt (H t)))⁻¹ * liftRealMatrix (CFC.sqrt (H t))) *ᵥ
              ((g : L2C a x) t).ofLp := by
            rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
        _ = (liftRealMatrix (CFC.sqrt (H t)))⁻¹ *ᵥ
              (liftRealMatrix (CFC.sqrt (H t)) *ᵥ ((g : L2C a x) t).ofLp) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hgt, Matrix.mulVec_zero]
    exact WithLp.ofLp_injective 2 hof0
  rw [Submodule.mem_bot]
  exact Subtype.ext (Lp.ext (hg_ae0.trans (Lp.coeFn_zero _ 2 _).symm))

end WeylKernelODE

end PaperLib.CanonicalSystem
