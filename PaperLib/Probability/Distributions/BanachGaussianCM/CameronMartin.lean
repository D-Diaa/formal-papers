/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.CovarianceRKHS
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Cameron–Martin Subspace, Weak Sequential Tools, and Cameron–Martin Theorem in Banach Spaces

This module develops the functional-analytic and quasi-invariance properties of the Cameron–Martin
subspace `cameronMartinSpace γ` associated with a centered Gaussian Borel probability measure `γ` on
a real Banach space `X`:

1. **Hilbert weak sequential tools**: weak sequential compactness of bounded sequences and weak
   lower semicontinuity of `‖·‖` and `‖·‖ ^ 2` in real Hilbert spaces.
2. **Cameron–Martin subspace and isomorphism**: `ProbabilityTheory.cameronMartinSpace γ` (the range
   of `covarianceRKHSEmb γ`) and the canonical linear isomorphism
   `ProbabilityTheory.cameronMartinEquiv γ : CovarianceRKHS γ ≃ₗ[ℝ] cameronMartinSpace γ`.
3. **Variational attainment and density**: minimum-norm Cameron–Martin points in nonempty preimages
   of closed convex sets, and Hahn–Banach density when `γ.support = Set.univ`.
4. **Gaussian law on RKHS and Cameron–Martin theorem**: centered normal laws on `CovarianceRKHS γ`,
   orthogonality-independence, exponential moments, and quasi-invariance with density
   `ProbabilityTheory.rkhsCameronMartinDensity γ f` and negation symmetry.

## Main declarations

* `ProbabilityTheory.exists_subseq_tendsto_toWeakSpace_of_bounded`,
  `ProbabilityTheory.norm_le_liminf_norm_of_tendsto_toWeakSpace`,
  `ProbabilityTheory.norm_sq_le_liminf_norm_sq_of_tendsto_toWeakSpace`:
  Hilbert weak sequential compactness and weak lower semicontinuity.
* `ProbabilityTheory.cameronMartinSpace`, `ProbabilityTheory.cameronMartinEquiv`:
  Cameron–Martin subspace and canonical linear isomorphism from `CovarianceRKHS γ`.
* `ProbabilityTheory.exists_norm_eq_iInf_covarianceRKHS`,
  `ProbabilityTheory.IsGaussian.dense_cameronMartinSpace_of_isOpenPosMeasure`,
  `ProbabilityTheory.IsGaussian.dense_cameronMartinSpace_of_support_eq_univ`:
  variational attainment and Hahn–Banach density criterion.
* `ProbabilityTheory.IsGaussian.hasLaw_covarianceRKHS`,
  `ProbabilityTheory.IsGaussian.indepFun_covarianceRKHS_of_inner_eq_zero`,
  `ProbabilityTheory.IsGaussian.integrable_exp_mul_covarianceRKHS`,
  `ProbabilityTheory.IsGaussian.integral_exp_mul_covarianceRKHS`,
  `ProbabilityTheory.rkhsCameronMartinDensity`,
  `ProbabilityTheory.IsGaussian.map_add_covarianceRKHSEmb_eq_withDensity`,
  `ProbabilityTheory.IsGaussian.map_sub_covarianceRKHSEmb_eq_withDensity`,
  `ProbabilityTheory.IsGaussian.measure_closedBall_eq_cameronMartin`,
  `ProbabilityTheory.IsGaussian.covarianceRKHS_comp_neg_ae`:
  RKHS Gaussian laws, exponential moments, and the Banach-space Cameron–Martin theorem.
-/

public section

open Filter MeasureTheory InnerProductSpace Topology
open scoped ENNReal NNReal Real RealInnerProductSpace Pointwise

/-! ### Section 1: Hilbert Weak Sequential Tools -/

namespace ProbabilityTheory

section HilbertWeakTools

/-- Bounded sequences in a real Hilbert space admit weakly convergent subsequences, with the weak
limit satisfying the same norm bound. -/
theorem exists_subseq_tendsto_toWeakSpace_of_bounded {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : ℕ → H} {C : ℝ} (hC : ∀ n, ‖f n‖ ≤ C) :
    ∃ (fstar : H) (φ : ℕ → ℕ), StrictMono φ ∧ ‖fstar‖ ≤ C ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (f (φ n))) atTop (𝓝 (toWeakSpace ℝ H fstar)) := by
  have hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hK : IsCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) C) :=
    TauCeti.isCompact_toWeakSpace_closedBall hRefl 0 C
  have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hK
  obtain ⟨_, ⟨fstar, hfstar, rfl⟩, φ, hφ, hlim⟩ :=
    hseq (fun n ↦ ⟨f n, by simpa [Metric.mem_closedBall, dist_zero_right] using hC n, rfl⟩)
  exact ⟨fstar, φ, hφ, by simpa [Metric.mem_closedBall, dist_zero_right] using hfstar, hlim⟩

/-- Weak lower semicontinuity of the Hilbert norm along weakly convergent sequences. -/
theorem norm_le_liminf_norm_of_tendsto_toWeakSpace {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ℕ → H} {fstar : H}
    (hf : Tendsto (fun n ↦ toWeakSpace ℝ H (f n)) atTop (𝓝 (toWeakSpace ℝ H fstar))) :
    ‖fstar‖ ≤ Filter.liminf (fun n ↦ ‖f n‖) atTop := by
  have hbdd : Bornology.IsBounded (Set.range f) := hf.isBounded_range_of_toWeakSpace
  obtain ⟨C, hC⟩ := hbdd.exists_norm_le
  have hcob : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖f n‖) :=
    ⟨C, eventually_map.mpr (Eventually.of_forall fun n ↦ hC (f n) (Set.mem_range_self n))⟩
  by_cases hf0 : fstar = 0
  · rw [hf0, norm_zero]
    exact Filter.le_liminf_of_le hcob.isCoboundedUnder_ge (Eventually.of_forall fun n ↦
      norm_nonneg (f n))
  · have hpos : 0 < ‖fstar‖ := norm_pos_iff.mpr hf0
    have hdual : Tendsto (fun n ↦ (innerSL ℝ fstar) (f n)) atTop (𝓝 ((innerSL ℝ fstar) fstar)) :=
      ((WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ fstar)).tendsto
        (toWeakSpace ℝ H fstar)).comp hf
    have hlim_inner : Tendsto (fun n ↦ ⟪fstar, f n⟫_ℝ / ‖fstar‖) atTop (𝓝 ‖fstar‖) := by
      have h1 : Tendsto (fun n ↦ ⟪fstar, f n⟫_ℝ / ‖fstar‖) atTop
          (𝓝 (⟪fstar, fstar⟫_ℝ / ‖fstar‖)) := hdual.div_const ‖fstar‖
      have h2 : ⟪fstar, fstar⟫_ℝ / ‖fstar‖ = ‖fstar‖ := by
        rw [real_inner_self_eq_norm_sq, sq, mul_div_cancel_right₀ _ hpos.ne']
      rwa [h2] at h1
    have hlim_inf : Filter.liminf (fun n ↦ ⟪fstar, f n⟫_ℝ / ‖fstar‖) atTop = ‖fstar‖ :=
      hlim_inner.liminf_eq
    rw [← hlim_inf]
    refine Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
      hlim_inner.isBoundedUnder_ge hcob.isCoboundedUnder_ge
    exact div_le_of_le_mul₀ hpos.le (norm_nonneg _)
      ((real_inner_le_norm fstar (f n)).trans_eq (mul_comm _ _))

/-- Weak lower semicontinuity of the squared Hilbert norm along weakly convergent sequences. -/
theorem norm_sq_le_liminf_norm_sq_of_tendsto_toWeakSpace {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ℕ → H} {fstar : H}
    (hf : Tendsto (fun n ↦ toWeakSpace ℝ H (f n)) atTop (𝓝 (toWeakSpace ℝ H fstar))) :
    ‖fstar‖ ^ 2 ≤ Filter.liminf (fun n ↦ ‖f n‖ ^ 2) atTop := by
  have hle := norm_le_liminf_norm_of_tendsto_toWeakSpace hf
  have hbdd : Bornology.IsBounded (Set.range f) := hf.isBounded_range_of_toWeakSpace
  obtain ⟨C, hC⟩ := hbdd.exists_norm_le
  have hcob_sq : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖f n‖ ^ 2) :=
    ⟨C ^ 2, eventually_map.mpr (Eventually.of_forall fun n ↦
      pow_le_pow_left₀ (norm_nonneg _) (hC (f n) (Set.mem_range_self n)) 2)⟩
  have hcob_ge : Filter.IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖f n‖) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦ norm_nonneg (f n))⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hf0 : fstar = 0
  · rw [hf0, norm_zero, zero_pow two_ne_zero]
    exact (Filter.le_liminf_of_le hcob_sq.isCoboundedUnder_ge
      (Eventually.of_forall fun n ↦ sq_nonneg (‖f n‖))).trans (by linarith)
  · have hpos : 0 < ‖fstar‖ := norm_pos_iff.mpr hf0
    set δ : ℝ := min (‖fstar‖ / 2) (ε / (2 * ‖fstar‖ + 1))
    have hδ_pos : 0 < δ := lt_min (half_pos hpos) (div_pos hε (by positivity))
    have hlt : ‖fstar‖ - δ < Filter.liminf (fun n ↦ ‖f n‖) atTop := by linarith
    have hev : ∀ᶠ n in atTop, ‖fstar‖ - δ ≤ ‖f n‖ :=
      (Filter.eventually_lt_of_lt_liminf hlt hcob_ge).mono fun _ hn ↦ hn.le
    have hev_sq : ∀ᶠ n in atTop, (‖fstar‖ - δ) ^ 2 ≤ ‖f n‖ ^ 2 := hev.mono fun n hn ↦ by
      have hnn : 0 ≤ ‖fstar‖ - δ := by linarith [min_le_left (‖fstar‖ / 2) (ε / (2 * ‖fstar‖ + 1))]
      exact pow_le_pow_left₀ hnn hn 2
    have hlim_sq := Filter.le_liminf_of_le hcob_sq.isCoboundedUnder_ge hev_sq
    have hδ_bound : 2 * ‖fstar‖ * δ ≤ ε := by
      have h1 : δ ≤ ε / (2 * ‖fstar‖ + 1) := min_le_right _ _
      calc 2 * ‖fstar‖ * δ ≤ 2 * ‖fstar‖ * (ε / (2 * ‖fstar‖ + 1)) := by gcongr
        _ ≤ (2 * ‖fstar‖ + 1) * (ε / (2 * ‖fstar‖ + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)
    have hsq_ge : ‖fstar‖ ^ 2 ≤ (‖fstar‖ - δ) ^ 2 + ε := by nlinarith [sq_nonneg δ]
    linarith

end HilbertWeakTools

/-! ### Section 2: Cameron–Martin Subspace and Canonical Isomorphism -/

section CameronMartinSubspace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

/-- The Cameron–Martin subspace `E ⊆ X` of a measure `γ`, defined as the range of the canonical
embedding `covarianceRKHSEmb γ : CovarianceRKHS γ →L[ℝ] X`. -/
noncomputable def cameronMartinSpace (γ : Measure X) : Submodule ℝ X :=
  LinearMap.range (covarianceRKHSEmb γ).toLinearMap

/-- Definitional unfolding of `cameronMartinSpace`. -/
lemma cameronMartinSpace_def (γ : Measure X) :
    cameronMartinSpace γ = LinearMap.range (covarianceRKHSEmb γ).toLinearMap := by rfl

/-- Membership in `cameronMartinSpace γ` means lying in the range of `covarianceRKHSEmb γ`. -/
@[simp]
theorem mem_cameronMartinSpace_iff (γ : Measure X) (x : X) :
    x ∈ cameronMartinSpace γ ↔ ∃ f : CovarianceRKHS γ, covarianceRKHSEmb γ f = x := by
  rw [cameronMartinSpace_def]; rfl

/-- Every embedded RKHS element `covarianceRKHSEmb γ f` belongs to `cameronMartinSpace γ`. -/
theorem covarianceRKHSEmb_mem_cameronMartinSpace (γ : Measure X) (f : CovarianceRKHS γ) :
    covarianceRKHSEmb γ f ∈ cameronMartinSpace γ :=
  (mem_cameronMartinSpace_iff γ _).mpr ⟨f, rfl⟩

/-- The image of `uncenteredCovarianceOp γ` lies in `cameronMartinSpace γ`. -/
theorem uncenteredCovarianceOp_mem_cameronMartinSpace (γ : Measure X) (xStar : StrongDual ℝ X) :
    uncenteredCovarianceOp γ xStar ∈ cameronMartinSpace γ :=
  (mem_cameronMartinSpace_iff γ _).mpr
    ⟨toCovarianceRKHS γ xStar, covarianceRKHSEmb_toCovarianceRKHS γ xStar⟩

/-- For a centered measure `γ`, the image of `covarianceOp γ` lies in `cameronMartinSpace γ`. -/
theorem covarianceOp_mem_cameronMartinSpace {γ : Measure X} (hγ0 : ∫ h, h ∂γ = 0)
    (xStar : StrongDual ℝ X) :
    covarianceOp γ xStar ∈ cameronMartinSpace γ := by
  rw [covarianceOp_eq_uncentered hγ0]
  exact uncenteredCovarianceOp_mem_cameronMartinSpace γ xStar

section Complete

variable [CompleteSpace X]

/-- Canonical linear isomorphism `CovarianceRKHS γ ≃ₗ[ℝ] cameronMartinSpace γ` induced by the
injective embedding `covarianceRKHSEmb γ`. -/
noncomputable def cameronMartinEquiv (γ : Measure X) :
    CovarianceRKHS γ ≃ₗ[ℝ] cameronMartinSpace γ :=
  LinearEquiv.ofInjective (covarianceRKHSEmb γ).toLinearMap (covarianceRKHSEmb_injective γ)

/-- Coercion of `cameronMartinEquiv γ f` to `X` coincides with `covarianceRKHSEmb γ f`. -/
@[simp]
theorem coe_cameronMartinEquiv (γ : Measure X) (f : CovarianceRKHS γ) :
    (cameronMartinEquiv γ f : X) = covarianceRKHSEmb γ f := by rfl

/-- Subtype characterization of `cameronMartinEquiv γ f`. -/
theorem cameronMartinEquiv_apply_mem (γ : Measure X) (f : CovarianceRKHS γ) :
    cameronMartinEquiv γ f =
      ⟨covarianceRKHSEmb γ f, covarianceRKHSEmb_mem_cameronMartinSpace γ f⟩ :=
  Subtype.ext (coe_cameronMartinEquiv γ f)

/-- Applying `covarianceRKHSEmb γ` after `(cameronMartinEquiv γ).symm` recovers the point in
`cameronMartinSpace γ`. -/
@[simp]
theorem covarianceRKHSEmb_cameronMartinEquiv_symm (γ : Measure X) (x : cameronMartinSpace γ) :
    covarianceRKHSEmb γ ((cameronMartinEquiv γ).symm x) = x := by
  rw [← coe_cameronMartinEquiv, LinearEquiv.apply_symm_apply]

/-- `(cameronMartinEquiv γ).symm` is the left inverse of `covarianceRKHSEmb γ` onto
`cameronMartinSpace γ`. -/
@[simp]
theorem cameronMartinEquiv_symm_apply_emb (γ : Measure X) (f : CovarianceRKHS γ) :
    (cameronMartinEquiv γ).symm
      ⟨covarianceRKHSEmb γ f, covarianceRKHSEmb_mem_cameronMartinSpace γ f⟩ = f := by
  rw [← cameronMartinEquiv_apply_mem γ f, LinearEquiv.symm_apply_apply]

end Complete

end CameronMartinSubspace

/-! ### Section 3: Variational Attainment and Density -/

section VariationalAndDensity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X]

omit [CompleteSpace X] in
/-- Existence and variational inequality for the minimum-norm Cameron–Martin element in a nonempty
preimage of a closed convex set `K ⊆ X`. -/
theorem exists_norm_eq_iInf_covarianceRKHS (γ : Measure X) {K : Set X}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hne : (covarianceRKHSEmb γ ⁻¹' K).Nonempty) :
    ∃ hstar : CovarianceRKHS γ,
      covarianceRKHSEmb γ hstar ∈ K ∧
      (∀ h : CovarianceRKHS γ, covarianceRKHSEmb γ h ∈ K → ‖hstar‖ ≤ ‖h‖) ∧
      (∀ h : CovarianceRKHS γ, covarianceRKHSEmb γ h ∈ K → ‖hstar‖ ^ 2 ≤ ⟪h, hstar⟫_ℝ) := by
  let S : Set (CovarianceRKHS γ) := covarianceRKHSEmb γ ⁻¹' K
  have hS_closed : IsClosed S := hK_closed.preimage (covarianceRKHSEmb γ).continuous
  have hS_conv : Convex ℝ S := hK_conv.linear_preimage (covarianceRKHSEmb γ).toLinearMap
  obtain ⟨hstar, hhstar, hmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hS_closed.isComplete hS_conv (0 : CovarianceRKHS γ)
  rw [zero_sub, norm_neg] at hmin
  have hle : ∀ h : CovarianceRKHS γ, covarianceRKHSEmb γ h ∈ K → ‖hstar‖ ≤ ‖h‖ := fun h hh ↦ by
    have hbdd :
        BddBelow (Set.range fun x : S ↦ ‖(0 : CovarianceRKHS γ) - (x : CovarianceRKHS γ)‖) :=
      ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩
    have hinf : ⨅ x : S, ‖(0 : CovarianceRKHS γ) - (x : CovarianceRKHS γ)‖ ≤ ‖h‖ := by
      simpa [zero_sub, norm_neg] using ciInf_le hbdd (⟨h, hh⟩ : S)
    linarith
  have hinner : ∀ h : CovarianceRKHS γ, covarianceRKHSEmb γ h ∈ K → ‖hstar‖ ^ 2 ≤ ⟪h, hstar⟫_ℝ := by
    intro h hh
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖hstar‖ ^ 2 ≤ ‖(1 - t) • hstar + t • h‖ ^ 2 := fun t ⟨h0, h1⟩ ↦ by
      have hmem : (1 - t) • hstar + t • h ∈ S :=
        hS_conv hhstar hh (sub_nonneg.mpr h1) h0 (by ring)
      exact pow_le_pow_left₀ (norm_nonneg _) (hle _ hmem) 2
    have hlin : ∀ t : ℝ, 0 < t → t ≤ 1 →
        2 * (‖hstar‖ ^ 2 - ⟪h, hstar⟫_ℝ) ≤ t * ‖h - hstar‖ ^ 2 := fun t hpos h1 ↦ by
      have hstep := hderiv t ⟨hpos.le, h1⟩
      have hexp : (1 - t) • hstar + t • h = hstar + t • (h - hstar) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [hexp, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, mul_pow,
        inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq] at hstep
      have hcomm : ⟪hstar, h⟫_ℝ = ⟪h, hstar⟫_ℝ := real_inner_comm _ _
      have hrew : 2 * (t * (⟪hstar, h⟫_ℝ - ‖hstar‖ ^ 2)) =
          -(t * (2 * (‖hstar‖ ^ 2 - ⟪h, hstar⟫_ℝ))) := by rw [hcomm]; ring
      have hmul : t * (2 * (‖hstar‖ ^ 2 - ⟪h, hstar⟫_ℝ)) ≤ t * (t * ‖h - hstar‖ ^ 2) := by
        linarith
      exact le_of_mul_le_mul_left hmul hpos
    by_contra! hlt
    have hdiff_pos : 0 < 2 * (‖hstar‖ ^ 2 - ⟪h, hstar⟫_ℝ) := by linarith
    by_cases hhh : ‖h - hstar‖ = 0
    · have := hlin 1 zero_lt_one le_rfl
      rw [hhh] at this
      linarith
    · have hnorm_pos : 0 < ‖h - hstar‖ ^ 2 := sq_pos_of_ne_zero hhh
      set t : ℝ := min 1 ((‖hstar‖ ^ 2 - ⟪h, hstar⟫_ℝ) / ‖h - hstar‖ ^ 2)
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) hnorm_pos)
      have ht_le : t ≤ 1 := min_le_left _ _
      have ht_bd : t * ‖h - hstar‖ ^ 2 ≤ ‖hstar‖ ^ 2 - ⟪h, hstar⟫_ℝ :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_pos.le).trans_eq
          (div_mul_cancel₀ _ hnorm_pos.ne')
      linarith [hlin t ht_pos ht_le]
  exact ⟨hstar, hhstar, hle, hinner⟩

/-- If `γ` is Gaussian and assigns positive measure to every nonempty open set (e.g. when
`γ.support = Set.univ`), then `cameronMartinSpace γ` is norm-dense in `X`. -/
theorem IsGaussian.dense_cameronMartinSpace_of_isOpenPosMeasure [SecondCountableTopology X]
    {γ : Measure X} [IsGaussian γ] [γ.IsOpenPosMeasure] :
    Dense (cameronMartinSpace γ : Set X) := by
  rw [Submodule.dense_iff_orthogonalBilin_topDualPairing_flip_eq_bot, Submodule.eq_bot_iff]
  intro xStar hxStar
  rw [Submodule.mem_orthogonalBilin] at hxStar
  have hmem : covarianceRKHSEmb γ (toCovarianceRKHS γ xStar) ∈ cameronMartinSpace γ :=
    covarianceRKHSEmb_mem_cameronMartinSpace γ _
  have hpair := hxStar (covarianceRKHSEmb γ (toCovarianceRKHS γ xStar)) hmem
  simp only [LinearMap.flip_apply, topDualPairing_apply] at hpair
  rw [apply_covarianceRKHSEmb, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hpair
  have hsq_zero : ∫ h, xStar h ^ 2 ∂γ = 0 := by
    have hcongr := norm_sq_toCovarianceRKHS (IsGaussian.memLp_two_id (μ := γ)) xStar
    rw [hpair, norm_zero, zero_pow two_ne_zero] at hcongr
    exact hcongr.symm
  ext x
  by_contra hne
  rw [zero_apply] at hne
  set c : ℝ := (xStar x / 2) ^ 2
  have hc_pos : 0 < c := sq_pos_of_ne_zero (div_ne_zero hne two_ne_zero)
  let U : Set X := {y : X | c < xStar y ^ 2}
  have hU_open : IsOpen U := isOpen_lt continuous_const (xStar.continuous.pow 2)
  have hxU : x ∈ U := by
    change c < xStar x ^ 2
    have hsq : xStar x ^ 2 = 4 * c := by dsimp only [c]; ring
    linarith
  have hU_pos : 0 < γ U := hU_open.measure_pos γ ⟨x, hxU⟩
  have hint_sq : Integrable (fun h ↦ xStar h ^ 2) γ := by
    simpa [Real.norm_eq_abs] using
      (xStar.comp_memLp' (IsGaussian.memLp_two_id (μ := γ))).integrable_norm_pow two_ne_zero
  have hmarkov : c * γ.real U ≤ ∫ h, xStar h ^ 2 ∂γ := by
    calc c * γ.real U = ∫ _ in U, c ∂γ := by simp [mul_comm]
      _ ≤ ∫ h in U, xStar h ^ 2 ∂γ :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top γ U))
            hint_sq.integrableOn hU_open.measurableSet fun y hy ↦ (hy : c < xStar y ^ 2).le
      _ ≤ ∫ h, xStar h ^ 2 ∂γ :=
          setIntegral_le_integral hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hreal_pos : 0 < γ.real U := ENNReal.toReal_pos hU_pos.ne' (measure_ne_top γ U)
  nlinarith

/-- If a Gaussian measure `γ` on a second-countable real Banach space has full support
`γ.support = Set.univ`, then `cameronMartinSpace γ` is norm-dense in `X`. -/
theorem IsGaussian.dense_cameronMartinSpace_of_support_eq_univ [SecondCountableTopology X]
    {γ : Measure X} [IsGaussian γ] (hsupp : γ.support = Set.univ) :
    Dense (cameronMartinSpace γ : Set X) := by
  have hopen : γ.IsOpenPosMeasure := ⟨fun U hU hne ↦ by
    rcases hne with ⟨x, hx⟩
    have hxm : x ∈ γ.support := hsupp ▸ Set.mem_univ x
    exact ((Measure.mem_support_iff_forall x).mp hxm U (hU.mem_nhds hx)).ne'⟩
  exact IsGaussian.dense_cameronMartinSpace_of_isOpenPosMeasure

end VariationalAndDensity

/-! ### Section 4: Gaussian Law on RKHS and the Cameron–Martin Theorem -/

section CameronMartinDensity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

/-- Radon–Nikodym density `x ↦ ENNReal.ofReal (exp (f x - ‖f‖² / 2))` of the Cameron–Martin shift
`γ.map (· + covarianceRKHSEmb γ f)` with respect to `γ`. -/
noncomputable def rkhsCameronMartinDensity (γ : Measure X) (f : CovarianceRKHS γ) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((f : Lp ℝ 2 γ) x - ‖f‖ ^ 2 / 2))

/-- Definitional unfolding of `rkhsCameronMartinDensity`. -/
lemma rkhsCameronMartinDensity_def (γ : Measure X) (f : CovarianceRKHS γ) (x : X) :
    rkhsCameronMartinDensity γ f x =
      ENNReal.ofReal (Real.exp ((f : Lp ℝ 2 γ) x - ‖f‖ ^ 2 / 2)) := by
  rfl

/-- `rkhsCameronMartinDensity γ f` is `γ`-almost everywhere measurable. -/
lemma aemeasurable_rkhsCameronMartinDensity (γ : Measure X) (f : CovarianceRKHS γ) :
    AEMeasurable (rkhsCameronMartinDensity γ f) γ := by
  rw [show rkhsCameronMartinDensity γ f = fun x ↦
      ENNReal.ofReal (Real.exp ((f : Lp ℝ 2 γ) x - ‖f‖ ^ 2 / 2)) from
    funext (rkhsCameronMartinDensity_def γ f)]
  exact ((Lp.aestronglyMeasurable (f : Lp ℝ 2 γ)).aemeasurable.sub_const _).exp.ennreal_ofReal

/-- At `0 : CovarianceRKHS γ`, `rkhsCameronMartinDensity γ 0` equals `1` `γ`-almost everywhere. -/
@[simp]
lemma rkhsCameronMartinDensity_zero (γ : Measure X) :
    rkhsCameronMartinDensity γ 0 =ᵐ[γ] 1 := by
  filter_upwards [Lp.coeFn_zero ℝ 2 γ] with u hu
  rw [rkhsCameronMartinDensity_def]
  have hu0 : ((0 : CovarianceRKHS γ) : Lp ℝ 2 γ) u = 0 := by
    change ((0 : Lp ℝ 2 γ) u) = 0
    simpa using hu
  rw [hu0]
  simp

end CameronMartinDensity

section Aux

private lemma integral_abs_lp_sub_le' {X : Type*} [MeasurableSpace X] {γ : Measure X}
    [IsProbabilityMeasure γ] (u v : Lp ℝ 2 γ) : ∫ h, |u h - v h| ∂γ ≤ ‖u - v‖ := by
  have hmem := Lp.memLp (u - v)
  have hsub := Lp.coeFn_sub u v
  have hcongr : ∫ h, |u h - v h| ∂γ = ∫ h, ‖(u - v : Lp ℝ 2 γ) h‖ ∂γ :=
    integral_congr_ae (hsub.symm.mono fun h hh ↦ by simpa [Real.norm_eq_abs] using congrArg norm hh)
  rw [hcongr, integral_norm_eq_lintegral_eNorm hmem.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_eNorm hmem.aestronglyMeasurable]
  exact (ENNReal.toReal_mono hmem.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) one_le_two)).trans_eq (Lp.norm_def _).symm

end Aux

section CameronMartinTheorem

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- Every element `f : CovarianceRKHS γ` has mean zero as a function in `L²(γ)`. -/
theorem IsGaussian.integral_covarianceRKHS_eq_zero {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) (f : CovarianceRKHS γ) :
    ∫ h, (f : Lp ℝ 2 γ) h ∂γ = 0 := by
  have happrox : ∀ ε > 0, |∫ h, (f : Lp ℝ 2 γ) h ∂γ| ≤ ε := fun ε hε ↦ by
    obtain ⟨xStar, hx⟩ := Metric.mem_closure_range_iff.mp (denseRange_toCovarianceRKHS γ f) ε hε
    have hν := IsGaussian.memLp_two_id (μ := γ)
    have hx_int : ∫ h, (toCovarianceRKHS γ xStar : Lp ℝ 2 γ) h ∂γ = 0 := by
      have hae : (toCovarianceRKHS γ xStar : Lp ℝ 2 γ) =ᵐ[γ] fun h ↦ xStar h := by
        rw [coe_toCovarianceRKHS, StrongDual.toLp_apply hν]
        exact (xStar.comp_memLp' hν).coeFn_toLp
      rw [integral_congr_ae hae, IsGaussian.integral_dual, hγ0, map_zero]
    rw [← sub_zero (∫ h, _ ∂γ), ← hx_int,
      ← integral_sub ((Lp.memLp _).integrable one_le_two) ((Lp.memLp _).integrable one_le_two)]
    calc |∫ h, ((f : Lp ℝ 2 γ) h - (toCovarianceRKHS γ xStar : Lp ℝ 2 γ) h) ∂γ|
        ≤ ∫ h, |(f : Lp ℝ 2 γ) h - (toCovarianceRKHS γ xStar : Lp ℝ 2 γ) h| ∂γ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun h ↦ (f : Lp ℝ 2 γ) h - (toCovarianceRKHS γ xStar : Lp ℝ 2 γ) h)
      _ ≤ ‖(f : Lp ℝ 2 γ) - (toCovarianceRKHS γ xStar : Lp ℝ 2 γ)‖ :=
          integral_abs_lp_sub_le' _ _
      _ = dist f (toCovarianceRKHS γ xStar) := (dist_eq_norm _ _).symm
      _ ≤ ε := hx.le
  by_contra hne
  exact absurd (happrox _ (half_pos (abs_pos.mpr hne))) (by linarith [abs_pos.mpr hne])

/-- Characteristic function of an RKHS element `f : CovarianceRKHS γ` under centered `γ`. -/
theorem IsGaussian.charFun_covarianceRKHS {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) (f : CovarianceRKHS γ) :
    ∫ h, Complex.exp (↑((f : Lp ℝ 2 γ) h) * Complex.I) ∂γ =
      Complex.exp (-(‖f‖ ^ 2 : ℂ) / 2) := by
  have happrox : ∀ ε > 0,
      ‖(∫ h, Complex.exp (↑((f : Lp ℝ 2 γ) h) * Complex.I) ∂γ) -
        Complex.exp (-(‖f‖ ^ 2 : ℂ) / 2)‖ ≤ ε := fun ε hε ↦ by
    have hcont : Continuous (fun r : ℝ ↦ Complex.exp (-(↑(r ^ 2) : ℂ) / 2)) := by fun_prop
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := ‖f‖))
      (ε / 2) (half_pos hε)
    obtain ⟨xStar, hx⟩ := Metric.mem_closure_range_iff.mp (denseRange_toCovarianceRKHS γ f)
      (min (ε / 4) δ) (lt_min (by positivity) hδ_pos)
    have hν := IsGaussian.memLp_two_id (μ := γ)
    have hcf_dual : ∫ h, Complex.exp (↑((toCovarianceRKHS γ xStar : Lp ℝ 2 γ) h) * Complex.I) ∂γ =
        Complex.exp (-(‖toCovarianceRKHS γ xStar‖ ^ 2 : ℂ) / 2) := by
      have hae : (toCovarianceRKHS γ xStar : Lp ℝ 2 γ) =ᵐ[γ] fun h ↦ xStar h := by
        rw [coe_toCovarianceRKHS, StrongDual.toLp_apply hν]
        exact (xStar.comp_memLp' hν).coeFn_toLp
      rw [integral_congr_ae (hae.mono fun h hh ↦ by rw [hh])]
      have hcd := IsGaussian.charFunDual_eq_of_integral_eq_zero (μ := γ) hγ0 xStar
      rw [charFunDual_apply] at hcd
      have hvar : Var[xStar; γ] = ‖toCovarianceRKHS γ xStar‖ ^ 2 := by
        rw [variance_eq_integral xStar.continuous.aemeasurable, IsGaussian.integral_dual, hγ0,
          map_zero, norm_sq_toCovarianceRKHS hν]
        simp
      rw [hvar] at hcd
      simpa only [Complex.ofReal_pow] using hcd
    have hint_exp : ∀ u : Lp ℝ 2 γ,
        Integrable (fun h ↦ Complex.exp (↑(u h) * Complex.I)) γ := fun u ↦
      Integrable.of_bound (Complex.continuous_exp.comp_aestronglyMeasurable
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable u)).mul_const Complex.I)) 1
        (ae_of_all _ fun h ↦ by simp [Complex.norm_exp_ofReal_mul_I])
    have hnorm_diff : ∀ x y : ℝ,
        ‖Complex.exp (↑x * Complex.I) - Complex.exp (↑y * Complex.I)‖ ≤ 2 * |x - y| := fun x y ↦ by
      have h1 : Complex.exp (↑x * Complex.I) - Complex.exp (↑y * Complex.I) =
          ↑(Real.cos x - Real.cos y) + ↑(Real.sin x - Real.sin y) * Complex.I := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I]; push_cast; ring
      rw [h1]
      calc ‖(↑(Real.cos x - Real.cos y) : ℂ) + ↑(Real.sin x - Real.sin y) * Complex.I‖
          ≤ ‖(↑(Real.cos x - Real.cos y) : ℂ)‖ +
              ‖↑(Real.sin x - Real.sin y) * Complex.I‖ := norm_add_le _ _
        _ = |Real.cos x - Real.cos y| + |Real.sin x - Real.sin y| := by
            rw [Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |x - y| + |x - y| := add_le_add (Real.abs_cos_sub_cos_le x y)
            (Real.abs_sin_sub_sin_le x y)
        _ = 2 * |x - y| := (two_mul _).symm
    have hterm1 : ‖(∫ h, Complex.exp (↑((f : Lp ℝ 2 γ) h) * Complex.I) ∂γ) -
        ∫ h, Complex.exp (↑((toCovarianceRKHS γ xStar : Lp ℝ 2 γ) h) * Complex.I) ∂γ‖ ≤
        2 * dist f (toCovarianceRKHS γ xStar) := by
      rw [← integral_sub (hint_exp _) (hint_exp _)]
      have habs : ∫ h, |(f : Lp ℝ 2 γ) h - (toCovarianceRKHS γ xStar : Lp ℝ 2 γ) h| ∂γ ≤
          dist f (toCovarianceRKHS γ xStar) :=
        (integral_abs_lp_sub_le' _ _).trans_eq (dist_eq_norm _ _).symm
      calc ‖∫ h, (Complex.exp (↑((f : Lp ℝ 2 γ) h) * Complex.I) -
              Complex.exp (↑((toCovarianceRKHS γ xStar : Lp ℝ 2 γ) h) * Complex.I)) ∂γ‖
          ≤ ∫ h, ‖Complex.exp (↑((f : Lp ℝ 2 γ) h) * Complex.I) -
              Complex.exp (↑((toCovarianceRKHS γ xStar : Lp ℝ 2 γ) h) * Complex.I)‖ ∂γ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ h, 2 * |(f : Lp ℝ 2 γ) h - (toCovarianceRKHS γ xStar : Lp ℝ 2 γ) h| ∂γ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              ((((Lp.memLp _).integrable one_le_two).sub
                ((Lp.memLp _).integrable one_le_two)).abs.const_mul 2)
              (ae_of_all _ fun h ↦ hnorm_diff _ _)
        _ = 2 * ∫ h, |(f : Lp ℝ 2 γ) h - (toCovarianceRKHS γ xStar : Lp ℝ 2 γ) h| ∂γ :=
            integral_const_mul _ _
        _ ≤ 2 * dist f (toCovarianceRKHS γ xStar) := mul_le_mul_of_nonneg_left habs zero_le_two
    have hterm2 : ‖Complex.exp (-(‖toCovarianceRKHS γ xStar‖ ^ 2 : ℂ) / 2) -
        Complex.exp (-(‖f‖ ^ 2 : ℂ) / 2)‖ < ε / 2 := by
      have hdist_norm : dist ‖toCovarianceRKHS γ xStar‖ ‖f‖ < δ := by
        rw [Real.dist_eq, abs_sub_comm]
        have hx' : ‖f - toCovarianceRKHS γ xStar‖ < min (ε / 4) δ := by
          rwa [← dist_eq_norm]
        exact (abs_norm_sub_norm_le f (toCovarianceRKHS γ xStar)).trans_lt
          (hx'.trans_le (min_le_right _ _))
      simpa only [Complex.ofReal_pow, dist_eq_norm] using hδ hdist_norm
    calc ‖(∫ h, Complex.exp (↑((f : Lp ℝ 2 γ) h) * Complex.I) ∂γ) -
            Complex.exp (-(‖f‖ ^ 2 : ℂ) / 2)‖
        ≤ ‖(∫ h, Complex.exp (↑((f : Lp ℝ 2 γ) h) * Complex.I) ∂γ) -
            ∫ h, Complex.exp (↑((toCovarianceRKHS γ xStar : Lp ℝ 2 γ) h) * Complex.I) ∂γ‖ +
          ‖Complex.exp (-(‖toCovarianceRKHS γ xStar‖ ^ 2 : ℂ) / 2) -
            Complex.exp (-(‖f‖ ^ 2 : ℂ) / 2)‖ := by
          rw [← hcf_dual]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * (ε / 4) + ε / 2 := by
          gcongr
          exact hterm1.trans (mul_le_mul_of_nonneg_left (hx.le.trans (min_le_left _ _)) zero_le_two)
      _ = ε := by ring
  by_contra hne
  have hpos : 0 < ‖(∫ h, Complex.exp (↑((f : Lp ℝ 2 γ) h) * Complex.I) ∂γ) -
      Complex.exp (-(‖f‖ ^ 2 : ℂ) / 2)‖ := norm_sub_pos_iff.mpr hne
  linarith [happrox _ (half_pos hpos)]

/-- Every `f : CovarianceRKHS γ` pushes centered `γ` forward to `gaussianReal 0 (‖f‖₊ ^ 2)`. -/
theorem IsGaussian.hasLaw_covarianceRKHS {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) (f : CovarianceRKHS γ) :
    HasLaw (fun h ↦ (f : Lp ℝ 2 γ) h) (gaussianReal 0 (‖f‖₊ ^ 2)) γ where
  aemeasurable := (Lp.aestronglyMeasurable (f : Lp ℝ 2 γ)).aemeasurable
  map_eq := by
    refine Measure.ext_of_charFun ?_
    ext t
    rw [charFun_apply_real, integral_map (Lp.aestronglyMeasurable (f : Lp ℝ 2 γ)).aemeasurable
      (by fun_prop), charFun_gaussianReal]
    have hsm : (fun h ↦ Complex.exp (↑t * ↑((f : Lp ℝ 2 γ) h) * Complex.I)) =ᵐ[γ]
        fun h ↦ Complex.exp (↑(((t • f : CovarianceRKHS γ) : Lp ℝ 2 γ) h) * Complex.I) := by
      filter_upwards [Lp.coeFn_smul t (f : Lp ℝ 2 γ)] with h hh
      have h1 : (((t • f : CovarianceRKHS γ) : Lp ℝ 2 γ) h) = t * (f : Lp ℝ 2 γ) h := by
        simpa [Submodule.coe_smul] using hh
      rw [h1]
      push_cast
      ring_nf
    have hnorm_sq : ((‖t • f‖₊ ^ 2 : ℝ≥0) : ℝ) = ‖f‖ ^ 2 * t ^ 2 := by
      rw [NNReal.coe_pow, coe_nnNorm, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
    rw [integral_congr_ae hsm, IsGaussian.charFun_covarianceRKHS hγ0 (t • f),
      show -(↑‖t • f‖ ^ 2 : ℂ) / 2 = -(↑((‖t • f‖₊ ^ 2 : ℝ≥0) : ℝ) : ℂ) / 2 by
        simp [Complex.ofReal_pow]]
    simp only [Complex.ofReal_zero, mul_zero, sub_eq_add_neg]
    rw [hnorm_sq]
    push_cast
    congr 1
    ring

/-- Exponential integrability of RKHS elements under centered `γ`. -/
theorem IsGaussian.integrable_exp_mul_covarianceRKHS {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) (f : CovarianceRKHS γ) (t : ℝ) :
    Integrable (fun h ↦ Real.exp (t * (f : Lp ℝ 2 γ) h)) γ := by
  have hlaw := IsGaussian.hasLaw_covarianceRKHS hγ0 f
  have hint : Integrable (fun u : ℝ ↦ Real.exp (t * u)) (gaussianReal 0 (‖f‖₊ ^ 2)) :=
    integrable_exp_mul_gaussianReal t
  rw [← hlaw.map_eq] at hint
  exact (integrable_map_measure hint.aestronglyMeasurable hlaw.aemeasurable).mp hint

/-- Exponential moment formula `∫ h, exp (t * f h) ∂γ = exp (t ^ 2 * ‖f‖ ^ 2 / 2)`. -/
theorem IsGaussian.integral_exp_mul_covarianceRKHS {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) (f : CovarianceRKHS γ) (t : ℝ) :
    ∫ h, Real.exp (t * (f : Lp ℝ 2 γ) h) ∂γ = Real.exp (t ^ 2 * ‖f‖ ^ 2 / 2) := by
  have hlaw := IsGaussian.hasLaw_covarianceRKHS hγ0 f
  have hmgf := mgf_gaussianReal hlaw t
  simp only [mgf, NNReal.coe_pow, coe_nnNorm] at hmgf
  rw [hmgf]
  congr 1
  ring

private lemma hasGaussianLaw_pair_covarianceRKHS {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) (f g : CovarianceRKHS γ) :
    HasGaussianLaw (fun h ↦ ((f : Lp ℝ 2 γ) h, (g : Lp ℝ 2 γ) h)) γ := by
  have hmeas : AEMeasurable (fun h ↦ ((f : Lp ℝ 2 γ) h, (g : Lp ℝ 2 γ) h)) γ :=
    (Lp.aestronglyMeasurable (f : Lp ℝ 2 γ)).aemeasurable.prodMk
      (Lp.aestronglyMeasurable (g : Lp ℝ 2 γ)).aemeasurable
  let B : StrongDual ℝ (ℝ × ℝ) →L[ℝ] StrongDual ℝ (ℝ × ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      (LinearMap.mk₂ ℝ
        (fun L₁ L₂ ↦ ⟪L₁ (1, 0) • f + L₁ (0, 1) • g, L₂ (1, 0) • f + L₂ (0, 1) • g⟫_ℝ)
        (fun x y z ↦ by simp [add_smul, inner_add_left]; abel_nf)
        (fun c x y ↦ by
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
          rw [← smul_add, real_inner_smul_left])
        (fun x y z ↦ by simp [add_smul, inner_add_right]; abel_nf)
        (fun c x y ↦ by
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
          rw [← smul_add, real_inner_smul_right]))
      ((‖f‖ + ‖g‖) ^ 2)
      (fun L₁ L₂ ↦ by
        simp only [LinearMap.mk₂_apply]
        have hbd (L : StrongDual ℝ (ℝ × ℝ)) :
            ‖L (1, 0) • f + L (0, 1) • g‖ ≤ ‖L‖ * (‖f‖ + ‖g‖) := by
          have h10 : |L (1, 0)| ≤ ‖L‖ := by
            simpa [Prod.norm_def] using (L.le_opNorm (1, 0))
          have h01 : |L (0, 1)| ≤ ‖L‖ := by
            simpa [Prod.norm_def] using (L.le_opNorm (0, 1))
          calc ‖L (1, 0) • f + L (0, 1) • g‖
              ≤ ‖L (1, 0) • f‖ + ‖L (0, 1) • g‖ := norm_add_le _ _
            _ = |L (1, 0)| * ‖f‖ + |L (0, 1)| * ‖g‖ := by simp only [norm_smul, Real.norm_eq_abs]
            _ ≤ ‖L‖ * ‖f‖ + ‖L‖ * ‖g‖ := by gcongr
            _ = ‖L‖ * (‖f‖ + ‖g‖) := (mul_add _ _ _).symm
        calc |⟪L₁ (1, 0) • f + L₁ (0, 1) • g, L₂ (1, 0) • f + L₂ (0, 1) • g⟫_ℝ|
            ≤ ‖L₁ (1, 0) • f + L₁ (0, 1) • g‖ * ‖L₂ (1, 0) • f + L₂ (0, 1) • g‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (‖L₁‖ * (‖f‖ + ‖g‖)) * (‖L₂‖ * (‖f‖ + ‖g‖)) :=
              mul_le_mul (hbd L₁) (hbd L₂) (norm_nonneg _) (by positivity)
          _ = (‖f‖ + ‖g‖) ^ 2 * ‖L₁‖ * ‖L₂‖ := by ring)
  have hpsd : B.toBilinForm.IsPosSemidef :=
    { eq := fun x y ↦ by
        change ⟪x (1, 0) • f + x (0, 1) • g, y (1, 0) • f + y (0, 1) • g⟫_ℝ = _
        exact real_inner_comm _ _
      nonneg := fun x ↦ by
        change 0 ≤ ⟪x (1, 0) • f + x (0, 1) • g, x (1, 0) • f + x (0, 1) • g⟫_ℝ
        exact real_inner_self_nonneg }
  refine ⟨hmeas, (isGaussian_iff_gaussian_charFunDual (μ := γ.map
    (fun h ↦ ((f : Lp ℝ 2 γ) h, (g : Lp ℝ 2 γ) h)))).mpr ⟨0, B, hpsd, fun L ↦ ?_⟩⟩
  rw [charFunDual_apply, integral_map hmeas (by fun_prop)]
  let u : CovarianceRKHS γ := L (1, 0) • f + L (0, 1) • g
  have hae : (fun h ↦ L ((f : Lp ℝ 2 γ) h, (g : Lp ℝ 2 γ) h)) =ᵐ[γ]
      fun h ↦ (u : Lp ℝ 2 γ) h := by
    have hsm1 : (L (1, 0) • (f : Lp ℝ 2 γ)) =ᵐ[γ] fun h ↦ L (1, 0) * (f : Lp ℝ 2 γ) h :=
      (Lp.coeFn_smul _ _).mono fun h hh ↦ by rw [hh, Pi.smul_apply, smul_eq_mul]
    have hsm2 : (L (0, 1) • (g : Lp ℝ 2 γ)) =ᵐ[γ] fun h ↦ L (0, 1) * (g : Lp ℝ 2 γ) h :=
      (Lp.coeFn_smul _ _).mono fun h hh ↦ by rw [hh, Pi.smul_apply, smul_eq_mul]
    filter_upwards [Lp.coeFn_add (L (1, 0) • (f : Lp ℝ 2 γ)) (L (0, 1) • (g : Lp ℝ 2 γ)),
      hsm1, hsm2] with h hadd h1 h2
    have hpt : (u : Lp ℝ 2 γ) h = L (1, 0) * (f : Lp ℝ 2 γ) h + L (0, 1) * (g : Lp ℝ 2 γ) h := by
      change ((L (1, 0) • (f : Lp ℝ 2 γ) + L (0, 1) • (g : Lp ℝ 2 γ)) : Lp ℝ 2 γ) h = _
      rw [hadd, Pi.add_apply, h1, h2]
    rw [hpt, show ((f : Lp ℝ 2 γ) h, (g : Lp ℝ 2 γ) h) =
        (f : Lp ℝ 2 γ) h • (1, 0) + (g : Lp ℝ 2 γ) h • (0, 1) from by ext <;> simp,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [integral_congr_ae (hae.mono fun h hh ↦
      congrArg (fun r : ℝ ↦ Complex.exp (↑r * Complex.I)) hh),
    IsGaussian.charFun_covarianceRKHS hγ0 u]
  simp [B, u, neg_div]

/-- Orthogonal elements of `CovarianceRKHS γ` yield independent `γ`-measurable random variables. -/
theorem IsGaussian.indepFun_covarianceRKHS_of_inner_eq_zero {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) {f g : CovarianceRKHS γ} (hfg : ⟪f, g⟫_ℝ = 0) :
    IndepFun (fun h ↦ (f : Lp ℝ 2 γ) h) (fun h ↦ (g : Lp ℝ 2 γ) h) γ := by
  refine (hasGaussianLaw_pair_covarianceRKHS hγ0 f g).indepFun_of_covariance_eq_zero ?_
  rw [covariance_eq_sub (Lp.memLp (f : Lp ℝ 2 γ)) (Lp.memLp (g : Lp ℝ 2 γ)),
    IsGaussian.integral_covarianceRKHS_eq_zero hγ0 f,
    IsGaussian.integral_covarianceRKHS_eq_zero hγ0 g, mul_zero, sub_zero]
  have hinner : ∫ h, (f : Lp ℝ 2 γ) h * (g : Lp ℝ 2 γ) h ∂γ = ⟪f, g⟫_ℝ := by
    change _ = ⟪(f : Lp ℝ 2 γ), (g : Lp ℝ 2 γ)⟫_ℝ
    rw [L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun h ↦ mul_comm _ _)
  simp only [Pi.mul_apply, hinner, hfg]

/-- The integral of `rkhsCameronMartinDensity γ f` against centered `γ` equals `1`. -/
theorem IsGaussian.lintegral_rkhsCameronMartinDensity {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) (f : CovarianceRKHS γ) :
    ∫⁻ x, rkhsCameronMartinDensity γ f x ∂γ = 1 := by
  have hint : Integrable (fun x ↦ Real.exp ((f : Lp ℝ 2 γ) x - ‖f‖ ^ 2 / 2)) γ := by
    simp_rw [sub_eq_add_neg, Real.exp_add]
    exact ((IsGaussian.integrable_exp_mul_covarianceRKHS hγ0 f 1).congr
      (ae_of_all _ fun h ↦ by simp)).mul_const _
  simp_rw [rkhsCameronMartinDensity_def]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  have heq : ∫ x, Real.exp ((f : Lp ℝ 2 γ) x - ‖f‖ ^ 2 / 2) ∂γ =
      (∫ x, Real.exp (1 * (f : Lp ℝ 2 γ) x) ∂γ) * Real.exp (-(‖f‖ ^ 2 / 2)) := by
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [one_mul, ← Real.exp_add, sub_eq_add_neg]
  rw [heq, IsGaussian.integral_exp_mul_covarianceRKHS hγ0 f 1, one_pow, one_mul,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]

/-- **Banach-space Cameron–Martin Theorem (addition form)**: for a centered Gaussian measure `γ` on
a second-countable real Banach space `X` and `f : CovarianceRKHS γ`, pushing `γ` forward by
`· + covarianceRKHSEmb γ f` yields `γ.withDensity (rkhsCameronMartinDensity γ f)`. -/
theorem IsGaussian.map_add_covarianceRKHSEmb_eq_withDensity {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) (f : CovarianceRKHS γ) :
    γ.map (fun x ↦ x + covarianceRKHSEmb γ f) = γ.withDensity (rkhsCameronMartinDensity γ f) := by
  have hint_dens : Integrable (fun x ↦ Real.exp ((f : Lp ℝ 2 γ) x - ‖f‖ ^ 2 / 2)) γ := by
    simp_rw [sub_eq_add_neg, Real.exp_add]
    exact ((IsGaussian.integrable_exp_mul_covarianceRKHS hγ0 f 1).congr
      (ae_of_all _ fun h ↦ by simp)).mul_const _
  have hprob_rhs : IsProbabilityMeasure (γ.withDensity (rkhsCameronMartinDensity γ f)) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        exact IsGaussian.lintegral_rkhsCameronMartinDensity hγ0 f⟩
  refine Measure.ext_of_charFunDual ?_
  ext xStar
  let g : CovarianceRKHS γ := toCovarianceRKHS γ xStar
  have hν := IsGaussian.memLp_two_id (μ := γ)
  have hg_ae : (g : Lp ℝ 2 γ) =ᵐ[γ] fun x ↦ xStar x := by
    rw [coe_toCovarianceRKHS, StrongDual.toLp_apply hν]
    exact (xStar.comp_memLp' hν).coeFn_toLp
  have hL_lhs : charFunDual (γ.map (fun x ↦ x + covarianceRKHSEmb γ f)) xStar =
      Complex.exp (↑⟪g, f⟫_ℝ * Complex.I - (‖g‖ ^ 2 : ℂ) / 2) := by
    rw [charFunDual_apply, integral_map (by fun_prop) (by fun_prop)]
    simp_rw [map_add, Complex.ofReal_add, add_mul, Complex.exp_add]
    have hcomm : (fun x ↦ Complex.exp (↑(xStar x) * Complex.I) *
        Complex.exp (↑(xStar (covarianceRKHSEmb γ f)) * Complex.I)) =
        fun x ↦ Complex.exp (↑(xStar (covarianceRKHSEmb γ f)) * Complex.I) *
          Complex.exp (↑(xStar x) * Complex.I) := funext fun x ↦ mul_comm _ _
    rw [hcomm, integral_const_mul]
    have hprod : ∫ x, Complex.exp (↑(xStar x) * Complex.I) ∂γ =
        Complex.exp (-(‖g‖ ^ 2 : ℂ) / 2) := by
      rw [integral_congr_ae (hg_ae.symm.mono fun x hx ↦
        congrArg (fun r : ℝ ↦ Complex.exp (↑r * Complex.I)) hx)]
      exact IsGaussian.charFun_covarianceRKHS hγ0 g
    rw [hprod, apply_covarianceRKHSEmb, mul_comm, ← Complex.exp_add]
    congr 1
    ring
  have hL_rhs : charFunDual (γ.withDensity (rkhsCameronMartinDensity γ f)) xStar =
      Complex.exp (↑⟪g, f⟫_ℝ * Complex.I - (‖g‖ ^ 2 : ℂ) / 2) := by
    rw [charFunDual_apply,
      integral_withDensity_eq_integral_toReal_smul₀ (aemeasurable_rkhsCameronMartinDensity γ f)]
    · simp_rw [rkhsCameronMartinDensity_def,
        ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul]
      have hcongr_in : (fun x ↦ (↑(Real.exp ((f : Lp ℝ 2 γ) x - ‖f‖ ^ 2 / 2)) : ℂ) *
          Complex.exp (↑(xStar x) * Complex.I)) =ᵐ[γ]
          fun x ↦ (↑(Real.exp ((f : Lp ℝ 2 γ) x - ‖f‖ ^ 2 / 2)) : ℂ) *
            Complex.exp (↑((g : Lp ℝ 2 γ) x) * Complex.I) := by
        filter_upwards [hg_ae] with x hx
        rw [hx]
      rw [integral_congr_ae hcongr_in]
      have hcongr_in2 : (fun x ↦ (↑(Real.exp ((f : Lp ℝ 2 γ) x - ‖f‖ ^ 2 / 2)) : ℂ) *
          Complex.exp (↑((g : Lp ℝ 2 γ) x) * Complex.I)) =
          fun x ↦ Real.exp ((f : Lp ℝ 2 γ) x - ‖f‖ ^ 2 / 2) *
            Complex.exp (↑((g : Lp ℝ 2 γ) x) * Complex.I) := rfl
      rw [hcongr_in2]
      by_cases hf0 : f = 0
      · have hg_char := IsGaussian.charFun_covarianceRKHS hγ0 g
        have hzero_ae : (fun x ↦ (Real.exp ((f : Lp ℝ 2 γ) x - ‖f‖ ^ 2 / 2) : ℂ) *
            Complex.exp (↑((g : Lp ℝ 2 γ) x) * Complex.I)) =ᵐ[γ]
            fun x ↦ Complex.exp (↑((g : Lp ℝ 2 γ) x) * Complex.I) := by
          filter_upwards [Lp.coeFn_zero ℝ 2 γ] with x hx
          subst hf0
          have hu0 : ((0 : CovarianceRKHS γ) : Lp ℝ 2 γ) x = 0 := by
            change ((0 : Lp ℝ 2 γ) x) = 0
            simp
          rw [hu0]
          simp
        rw [integral_congr_ae hzero_ae, hg_char, hf0, inner_zero_right]
        simp [neg_div]
      · have hf_norm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
        set c : ℝ := ⟪g, f⟫_ℝ / ‖f‖ ^ 2
        set r : CovarianceRKHS γ := g - c • f
        have hrf : ⟪r, f⟫_ℝ = 0 := by
          simp only [r, c, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
          field_simp [hf_norm_pos.ne']
          ring
        have hr_comb : (g : Lp ℝ 2 γ) =ᵐ[γ]
            fun x ↦ (r : Lp ℝ 2 γ) x + c * (f : Lp ℝ 2 γ) x := by
          have hgr : g = r + c • f := by simp [r]
          rw [hgr]
          filter_upwards [Lp.coeFn_add (r : Lp ℝ 2 γ) (c • (f : Lp ℝ 2 γ)),
            Lp.coeFn_smul c (f : Lp ℝ 2 γ)] with x h1 h2
          change ((r : Lp ℝ 2 γ) + c • (f : Lp ℝ 2 γ)) x = _
          rw [h1, Pi.add_apply]
          exact congrArg ((r : Lp ℝ 2 γ) x + ·) (by simpa using h2)
        have hfact : (fun x ↦ Real.exp ((f : Lp ℝ 2 γ) x - ‖f‖ ^ 2 / 2) *
            Complex.exp (↑((g : Lp ℝ 2 γ) x) * Complex.I)) =ᵐ[γ]
            fun x ↦ (Complex.exp (↑((r : Lp ℝ 2 γ) x) * Complex.I) *
              Complex.exp ((1 + ↑c * Complex.I) * ↑((f : Lp ℝ 2 γ) x))) *
              Complex.exp (-(‖f‖ ^ 2 : ℂ) / 2) := by
          filter_upwards [hr_comb] with x hx
          rw [hx, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [integral_congr_ae hfact, integral_mul_const]
        have hind := IsGaussian.indepFun_covarianceRKHS_of_inner_eq_zero hγ0 hrf
        let φ₁ : ℝ → ℂ := fun u ↦ Complex.exp (↑u * Complex.I)
        let φ₂ : ℝ → ℂ := fun u ↦ Complex.exp ((1 + ↑c * Complex.I) * ↑u)
        have hφ₁ : Measurable φ₁ := by dsimp only [φ₁]; fun_prop
        have hφ₂ : Measurable φ₂ := by dsimp only [φ₂]; fun_prop
        have hind_c : IndepFun (fun x ↦ φ₁ ((r : Lp ℝ 2 γ) x))
            (fun x ↦ φ₂ ((f : Lp ℝ 2 γ) x)) γ :=
          hind.comp hφ₁ hφ₂
        have h1_int : AEStronglyMeasurable (fun x ↦ φ₁ ((r : Lp ℝ 2 γ) x)) γ :=
          Complex.continuous_exp.comp_aestronglyMeasurable
            ((Complex.continuous_ofReal.comp_aestronglyMeasurable
              (Lp.aestronglyMeasurable (r : Lp ℝ 2 γ))).mul_const Complex.I)
        have h2_int : AEStronglyMeasurable (fun x ↦ φ₂ ((f : Lp ℝ 2 γ) x)) γ :=
          Complex.continuous_exp.comp_aestronglyMeasurable
            (aestronglyMeasurable_const.mul
              (Complex.continuous_ofReal.comp_aestronglyMeasurable
                (Lp.aestronglyMeasurable (f : Lp ℝ 2 γ))))
        rw [hind_c.integral_fun_mul_eq_mul_integral h1_int h2_int]
        have hfirst : ∫ x, φ₁ ((r : Lp ℝ 2 γ) x) ∂γ = Complex.exp (-(‖r‖ ^ 2 : ℂ) / 2) :=
          IsGaussian.charFun_covarianceRKHS hγ0 r
        have hsecond : ∫ x, φ₂ ((f : Lp ℝ 2 γ) x) ∂γ =
            Complex.exp (↑‖f‖ ^ 2 * (1 + ↑c * Complex.I) ^ 2 / 2) := by
          have hlaw := IsGaussian.hasLaw_covarianceRKHS hγ0 f
          have hmgf := complexMGF_gaussianReal hlaw (1 + ↑c * Complex.I)
          simpa [φ₂, complexMGF, mul_comm (↑((f : Lp ℝ 2 γ) _))] using hmgf
        rw [hfirst, hsecond, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        have hpyth : ‖g‖ ^ 2 = ‖r‖ ^ 2 + c ^ 2 * ‖f‖ ^ 2 := by
          have hgr : g = r + c • f := by simp [r]
          rw [hgr, norm_add_sq_real, inner_smul_right, hrf, mul_zero, mul_zero, add_zero,
            norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hpythC : (‖r‖ ^ 2 : ℂ) = (‖g‖ ^ 2 : ℂ) - ↑c ^ 2 * (‖f‖ ^ 2 : ℂ) := by
          exact_mod_cast (by linarith : ‖r‖ ^ 2 = ‖g‖ ^ 2 - c ^ 2 * ‖f‖ ^ 2)
        have hcf_eq : (↑c : ℂ) * (‖f‖ ^ 2 : ℂ) = ↑⟪g, f⟫_ℝ := by
          exact_mod_cast (div_mul_cancel₀ ⟪g, f⟫_ℝ (pow_ne_zero 2 hf_norm_pos.ne') :
            c * ‖f‖ ^ 2 = ⟪g, f⟫_ℝ)
        rw [hpythC]
        calc -((‖g‖ ^ 2 : ℂ) - ↑c ^ 2 * (‖f‖ ^ 2 : ℂ)) / 2 +
                ↑‖f‖ ^ 2 * (1 + ↑c * Complex.I) ^ 2 / 2 + -(‖f‖ ^ 2 : ℂ) / 2
            = (↑c * (‖f‖ ^ 2 : ℂ)) * Complex.I - (‖g‖ ^ 2 : ℂ) / 2 := by
                rw [add_sq, mul_pow, Complex.I_sq]; ring
          _ = ↑⟪g, f⟫_ℝ * Complex.I - (‖g‖ ^ 2 : ℂ) / 2 := by rw [hcf_eq]
    · filter_upwards with x
      rw [rkhsCameronMartinDensity_def]
      exact ENNReal.ofReal_lt_top
  rw [hL_lhs, hL_rhs]

/-- **Banach-space Cameron–Martin Theorem (subtraction form)**: pushing `γ` forward by
`· - covarianceRKHSEmb γ f` yields `γ.withDensity (rkhsCameronMartinDensity γ (-f))`. -/
theorem IsGaussian.map_sub_covarianceRKHSEmb_eq_withDensity {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) (f : CovarianceRKHS γ) :
    γ.map (fun x ↦ x - covarianceRKHSEmb γ f) =
      γ.withDensity (rkhsCameronMartinDensity γ (-f)) := by
  have heq : (fun x ↦ x - covarianceRKHSEmb γ f) = fun x ↦ x + covarianceRKHSEmb γ (-f) := by
    ext x; rw [map_neg, sub_eq_add_neg]
  rw [heq]
  exact IsGaussian.map_add_covarianceRKHSEmb_eq_withDensity hγ0 (-f)

/-- Measure-theoretic change of variables for Cameron–Martin translation:
`γ s = ∫⁻ u in covarianceRKHSEmb γ f +ᵥ s, rkhsCameronMartinDensity γ f u ∂γ`. -/
theorem IsGaussian.measure_eq_setLIntegral_vadd_rkhsCameronMartinDensity
    {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) (f : CovarianceRKHS γ) {s : Set X} (hs : MeasurableSet s) :
    γ s = ∫⁻ u in covarianceRKHSEmb γ f +ᵥ s, rkhsCameronMartinDensity γ f u ∂γ := by
  have hpre : (fun x ↦ x + covarianceRKHSEmb γ f) ⁻¹' (covarianceRKHSEmb γ f +ᵥ s) = s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_vadd_set, vadd_eq_add]
    exact ⟨by rintro ⟨y, hy, hxy⟩
              have hxy' : x = y := add_left_cancel (by rw [add_comm, ← hxy])
              rwa [hxy'],
      fun hx ↦ ⟨x, hx, add_comm _ _⟩⟩
  have hmeas_vadd : MeasurableSet (covarianceRKHSEmb γ f +ᵥ s) :=
    hs.const_vadd (covarianceRKHSEmb γ f)
  calc γ s
      = γ ((fun x ↦ x + covarianceRKHSEmb γ f) ⁻¹' (covarianceRKHSEmb γ f +ᵥ s)) := by rw [hpre]
    _ = (γ.map (fun x ↦ x + covarianceRKHSEmb γ f)) (covarianceRKHSEmb γ f +ᵥ s) :=
        (Measure.map_apply (continuous_id.add continuous_const).measurable hmeas_vadd).symm
    _ = (γ.withDensity (rkhsCameronMartinDensity γ f)) (covarianceRKHSEmb γ f +ᵥ s) := by
        rw [IsGaussian.map_add_covarianceRKHSEmb_eq_withDensity hγ0 f]
    _ = ∫⁻ u in covarianceRKHSEmb γ f +ᵥ s, rkhsCameronMartinDensity γ f u ∂γ :=
        withDensity_apply' _ _

/-- **Cameron–Martin shift formula on arbitrary measurable sets**:
`γ (covarianceRKHSEmb γ f +ᵥ s) = ∫⁻ u in s, rkhsCameronMartinDensity γ (-f) u ∂γ`. -/
theorem IsGaussian.measure_vadd_covarianceRKHSEmb {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) (f : CovarianceRKHS γ) {s : Set X} (hs : MeasurableSet s) :
    γ (covarianceRKHSEmb γ f +ᵥ s) = ∫⁻ u in s, rkhsCameronMartinDensity γ (-f) u ∂γ := by
  have hpre : (fun x ↦ x - covarianceRKHSEmb γ f) ⁻¹' s = covarianceRKHSEmb γ f +ᵥ s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_vadd_set, vadd_eq_add]
    exact ⟨fun hx ↦ ⟨x - covarianceRKHSEmb γ f, hx, by abel⟩,
      by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
  calc γ (covarianceRKHSEmb γ f +ᵥ s)
      = γ ((fun x ↦ x - covarianceRKHSEmb γ f) ⁻¹' s) := by rw [hpre]
    _ = (γ.map (fun x ↦ x - covarianceRKHSEmb γ f)) s :=
        (Measure.map_apply (continuous_id.sub continuous_const).measurable hs).symm
    _ = (γ.withDensity (rkhsCameronMartinDensity γ (-f))) s := by
        rw [IsGaussian.map_sub_covarianceRKHSEmb_eq_withDensity hγ0 f]
    _ = ∫⁻ u in s, rkhsCameronMartinDensity γ (-f) u ∂γ := withDensity_apply' _ _

/-- **Cameron–Martin formula on closed metric balls**: `γ (Metric.closedBall x r)` equals
`ENNReal.ofReal (Real.exp (-‖f‖ ^ 2 / 2)) * ∫⁻ u in closedBall (x - ι f) r, ofReal (exp (-f u))`.
-/
theorem IsGaussian.measure_closedBall_eq_cameronMartin {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) (f : CovarianceRKHS γ) (x : X) (r : ℝ) :
    γ (Metric.closedBall x r) =
      ENNReal.ofReal (Real.exp (-‖f‖ ^ 2 / 2)) *
        ∫⁻ u in Metric.closedBall (x - covarianceRKHSEmb γ f) r,
          ENNReal.ofReal (Real.exp (-((f : Lp ℝ 2 γ) u))) ∂γ := by
  have hpre : (fun u ↦ u - covarianceRKHSEmb γ f) ⁻¹'
      Metric.closedBall (x - covarianceRKHSEmb γ f) r = Metric.closedBall x r := by
    ext u; simp
  have hmap : γ (Metric.closedBall x r) =
      ∫⁻ u in Metric.closedBall (x - covarianceRKHSEmb γ f) r,
        rkhsCameronMartinDensity γ (-f) u ∂γ := by
    calc γ (Metric.closedBall x r)
        = γ ((fun u ↦ u - covarianceRKHSEmb γ f) ⁻¹'
            Metric.closedBall (x - covarianceRKHSEmb γ f) r) := by rw [hpre]
      _ = (γ.map (fun u ↦ u - covarianceRKHSEmb γ f))
            (Metric.closedBall (x - covarianceRKHSEmb γ f) r) :=
          (Measure.map_apply (continuous_id.sub continuous_const).measurable
            Metric.isClosed_closedBall.measurableSet).symm
      _ = (γ.withDensity (rkhsCameronMartinDensity γ (-f)))
            (Metric.closedBall (x - covarianceRKHSEmb γ f) r) := by
          rw [IsGaussian.map_sub_covarianceRKHSEmb_eq_withDensity hγ0 f]
      _ = ∫⁻ u in Metric.closedBall (x - covarianceRKHSEmb γ f) r,
            rkhsCameronMartinDensity γ (-f) u ∂γ := withDensity_apply' _ _
  rw [hmap]
  have hae : (fun u ↦ rkhsCameronMartinDensity γ (-f) u) =ᵐ[γ.restrict
      (Metric.closedBall (x - covarianceRKHSEmb γ f) r)]
      fun u ↦ ENNReal.ofReal (Real.exp (-‖f‖ ^ 2 / 2)) *
        ENNReal.ofReal (Real.exp (-((f : Lp ℝ 2 γ) u))) := by
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_neg (f : Lp ℝ 2 γ))] with u hu
    rw [rkhsCameronMartinDensity_def]
    change ENNReal.ofReal (Real.exp (((-(f : Lp ℝ 2 γ)) : Lp ℝ 2 γ) u - ‖-f‖ ^ 2 / 2)) = _
    rw [hu, Pi.neg_apply, norm_neg, sub_eq_add_neg, add_comm, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le, neg_div]
  rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Every RKHS element `f : CovarianceRKHS γ` satisfies `(f : Lp ℝ 2 γ) (-x) = -((f : Lp ℝ 2 γ) x)`
`γ`-almost everywhere when `γ` is centered. -/
theorem IsGaussian.covarianceRKHS_comp_neg_ae {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) (f : CovarianceRKHS γ) :
    (fun x ↦ (f : Lp ℝ 2 γ) (-x)) =ᵐ[γ] fun x ↦ -((f : Lp ℝ 2 γ) x) := by
  have hmp : MeasurePreserving (fun x : X ↦ -x) γ γ :=
    ⟨continuous_neg.measurable, IsGaussian.map_neg_eq_self γ hγ0⟩
  have hν := IsGaussian.memLp_two_id (μ := γ)
  have hex : ∀ n : ℕ, ∃ xStar : StrongDual ℝ X,
      dist (toCovarianceRKHS γ xStar) f < ((n + 1 : ℕ) : ℝ)⁻¹ := fun n ↦ by
    obtain ⟨xStar, hx⟩ := Metric.mem_closure_range_iff.mp (denseRange_toCovarianceRKHS γ f)
      ((n + 1 : ℕ) : ℝ)⁻¹ (inv_pos.mpr (by positivity))
    exact ⟨xStar, by rwa [dist_comm]⟩
  choose xStar hxStar using hex
  have hlim : Tendsto (fun n ↦ (toCovarianceRKHS γ (xStar n) : Lp ℝ 2 γ)) atTop
      (𝓝 (f : Lp ℝ 2 γ)) := by
    have hnorm : Tendsto (fun n ↦ toCovarianceRKHS γ (xStar n)) atTop (𝓝 f) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ (hxStar n).trans_le ?_⟩
      calc ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ((N + 1 : ℕ) : ℝ)⁻¹ := by
            rw [inv_le_inv₀ (by positivity) (by positivity)]
            exact_mod_cast Nat.add_le_add_right hn 1
        _ = 1 / ((N : ℝ) + 1) := by rw [one_div]; push_cast; rfl
        _ ≤ ε := hN.le
    exact (continuous_subtype_val.tendsto f).comp hnorm
  have htm : TendstoInMeasure γ (fun n ↦ ⇑(toCovarianceRKHS γ (xStar n) : Lp ℝ 2 γ))
      atTop ⇑(f : Lp ℝ 2 γ) := by
    have hfact : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
    exact tendstoInMeasure_of_tendsto_Lp hlim
  obtain ⟨ns, -, hns_ae⟩ := htm.exists_seq_tendsto_ae
  have hdual_ae : ∀ k : ℕ, (toCovarianceRKHS γ (xStar (ns k)) : Lp ℝ 2 γ) =ᵐ[γ]
      fun x ↦ xStar (ns k) x := fun k ↦ by
    rw [coe_toCovarianceRKHS, StrongDual.toLp_apply hν]
    exact ((xStar (ns k)).comp_memLp' hν).coeFn_toLp
  have hns_dual : ∀ᵐ x ∂γ,
      Tendsto (fun k ↦ xStar (ns k) x) atTop (𝓝 ((f : Lp ℝ 2 γ) x)) := by
    filter_upwards [hns_ae, ae_all_iff.mpr hdual_ae] with x hlimx hdx
    exact hlimx.congr fun k ↦ hdx k
  have hns_neg : ∀ᵐ x ∂γ,
      Tendsto (fun k ↦ xStar (ns k) (-x)) atTop (𝓝 ((f : Lp ℝ 2 γ) (-x))) :=
    hmp.quasiMeasurePreserving.ae hns_dual
  filter_upwards [hns_dual, hns_neg] with x hx hneg
  exact tendsto_nhds_unique hneg (by simpa only [map_neg] using hx.neg)

end CameronMartinTheorem

end ProbabilityTheory
