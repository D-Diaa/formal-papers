/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GagliardoWsp
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Module.DoubleDual

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.MeasureTheory.Function.Lp.Precomposition
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Fractional Sobolev Banach Spaces `W^{s,p}(U)` and Local Spaces `W^{s,p}_{loc}(Ω)`

This module constructs the fractional Sobolev space `W^{s,p}(U)` as a genuine Banach space
`PaperLib.FractionalSobolev.Wsp E U p s` for any open subset `U` of a finite-dimensional real
inner product space `E`, exponent `1 ≤ p ≤ ∞`, and regularity `s : ℝ`. An element is realized as
a pair `(u, D)` in the `ℓ¹`-product `PaperLib.FractionalSobolev.FracSobolevJetLp E U p` of
`Lᵖ(U)` and `Lᵖ(U × U)` satisfying `D(x, y) = (u x - u y) / ‖x - y‖ ^ (n / p + s)` almost
everywhere.

Presenting this condition as the intersection of the kernels of countably many continuous linear
restriction operators (onto the diagonal and onto bounded annuli `{1/(k+1) ≤ ‖x - y‖}`) proves
closedness of `PaperLib.FractionalSobolev.wspSubmodule` and completeness of
`PaperLib.FractionalSobolev.Wsp`.

## Main declarations

* `PaperLib.FractionalSobolev.gagliardoQuotient`: the Gagliardo difference quotient
  `(u z.1 - u z.2) / ‖z.1 - z.2‖ ^ (finrank ℝ E / p + s)`.
* `PaperLib.FractionalSobolev.FracSobolevJetLp`, `PaperLib.FractionalSobolev.wspSubmodule`,
  `PaperLib.FractionalSobolev.isClosed_wspSubmodule`, `PaperLib.FractionalSobolev.Wsp`: ambient
  `ℓ¹`-jet space, closed fractional-jet submodule, and Banach space `W^{s,p}(U)`.
* `PaperLib.FractionalSobolev.Wsp.toLpL`, `PaperLib.FractionalSobolev.Wsp.toLp`,
  `PaperLib.FractionalSobolev.Wsp.diffQuotL`, `PaperLib.FractionalSobolev.Wsp.diffQuot`,
  `PaperLib.FractionalSobolev.Wsp.ext`, `PaperLib.FractionalSobolev.Wsp.norm_eq_add`: continuous
  projections, extensionality, and the exact norm formula
  `‖u‖ = ‖u.toLp‖ + gagliardoSeminorm p.toReal s U u.toLp`.
* `PaperLib.FractionalSobolev.Wsp.memWsp_toLp`, `PaperLib.FractionalSobolev.Wsp.ofMemWsp`,
  `PaperLib.FractionalSobolev.memWsp_iff_exists_wsp`: equivalence with `TauCeti.MemWsp`.
* `PaperLib.FractionalSobolev.Wsp.surjective_inclusionInDoubleDual`: reflexivity of `W^{s,p}(U)`
  for `1 < p < ∞`.
* `PaperLib.FractionalSobolev.Wsp.restrictL`: contractive restriction operator
  `W^{s,p}(V) →L[ℝ] W^{s,p}(U)`.
* `PaperLib.FractionalSobolev.Wsp.ofCompactSupport`,
  `PaperLib.FractionalSobolev.Wsp.ofTestFunctionₗ`,
  `PaperLib.FractionalSobolev.Wsp.exists_norm_ofTestFunctionₗ_le`: embeddings of compactly
  supported smooth functions and test functions `𝓓(U, ℝ)` into `W^{s,p}(E)`, with uniform norm
  bounds on compact supports.
* `PaperLib.FractionalSobolev.MemWspLoc`, `PaperLib.FractionalSobolev.memWspLoc_iff`,
  `PaperLib.FractionalSobolev.memWspLoc_iff_forall_wsp`: local fractional Sobolev class
  `W^{s,p}_{loc}(Ω)`.
* `PaperLib.FractionalSobolev.exists_ne_zero_wsp_ball`,
  `PaperLib.FractionalSobolev.exists_ne_zero_ofTestFunctionₗ_wsp`,
  `PaperLib.FractionalSobolev.memWspLoc_const`,
  `PaperLib.FractionalSobolev.memWspLoc_and_not_memWsp_const_univ`,
  `PaperLib.FractionalSobolev.Wsp.not_exists_toLp_ae_const_top`: non-vacuity and sharpness
  witnesses.

## References

* E. Di Nezza, G. Palatucci, and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev
  spaces*, Bull. Sci. Math. (2011), `doi:10.1016/j.bulsci.2011.12.004`.
* T. Runst and W. Sickel, *Sobolev Spaces of Fractional Order, Nemytskij Operators, and Nonlinear
  Partial Differential Equations*, De Gruyter (1996), `doi:10.1515/9783110812411`.
* G. Leoni, *A First Course in Fractional Sobolev Spaces*, American Mathematical Society (2023),
  `doi:10.1090/gsm/229`.
-/

public section

noncomputable section

namespace PaperLib.FractionalSobolev

open TauCeti
open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped BoundedContinuousFunction Distributions ENNReal Gradient NNReal Topology

/-! ### Difference quotient and energy bridge -/

section GagliardoQuotient

/-- The Gagliardo fractional difference quotient
`(u z.1 - u z.2) / ‖z.1 - z.2‖ ^ (finrank ℝ E / p + s)`. -/
def gagliardoQuotient (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p s : ℝ) (u : E → ℝ) (z : E × E) : ℝ :=
  (u z.1 - u z.2) / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) / p + s)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unfolding lemma for `PaperLib.FractionalSobolev.gagliardoQuotient`. -/
theorem gagliardoQuotient_def (p s : ℝ) (u : E → ℝ) (z : E × E) :
    gagliardoQuotient E p s u z =
      (u z.1 - u z.2) / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) / p + s) := by
  rfl

@[simp]
theorem gagliardoQuotient_zero (p s : ℝ) (z : E × E) :
    gagliardoQuotient E p s 0 z = 0 := by
  simp [gagliardoQuotient_def]

@[simp]
theorem gagliardoQuotient_neg (p s : ℝ) (u : E → ℝ) (z : E × E) :
    gagliardoQuotient E p s (-u) z = -gagliardoQuotient E p s u z := by
  simp only [gagliardoQuotient_def, Pi.neg_apply]
  ring

@[simp]
theorem gagliardoQuotient_add (p s : ℝ) (u v : E → ℝ) (z : E × E) :
    gagliardoQuotient E p s (u + v) z =
      gagliardoQuotient E p s u z + gagliardoQuotient E p s v z := by
  simp only [gagliardoQuotient_def, Pi.add_apply]
  rw [← add_div]
  congr 1
  ring

@[simp]
theorem gagliardoQuotient_sub (p s : ℝ) (u v : E → ℝ) (z : E × E) :
    gagliardoQuotient E p s (u - v) z =
      gagliardoQuotient E p s u z - gagliardoQuotient E p s v z := by
  simp only [gagliardoQuotient_def, Pi.sub_apply]
  rw [← sub_div]
  congr 1
  ring

@[simp]
theorem gagliardoQuotient_smul (p s : ℝ) (c : ℝ) (u : E → ℝ) (z : E × E) :
    gagliardoQuotient E p s (c • u) z = c * gagliardoQuotient E p s u z := by
  simp only [gagliardoQuotient_def, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_div_assoc]

/-- On the diagonal `(x, x)`, `gagliardoQuotient` vanishes identically. -/
theorem gagliardoQuotient_self (p s : ℝ) (u : E → ℝ) (x : E) :
    gagliardoQuotient E p s u (x, x) = 0 := by
  simp [gagliardoQuotient_def]

end GagliardoQuotient

section QuotientMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Functions equal almost everywhere on `Ω` have almost-everywhere equal Gagliardo quotients on
`Ω × Ω`. -/
theorem gagliardoQuotient_congr_ae {p s : ℝ} {Ω : Set E} {u v : E → ℝ}
    (h : u =ᵐ[volume.restrict Ω] v) :
    gagliardoQuotient E p s u =ᵐ[(volume.restrict Ω).prod (volume.restrict Ω)]
      gagliardoQuotient E p s v := by
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict Ω)
    (ν := volume.restrict Ω)).ae_eq_comp h
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := volume.restrict Ω)
    (ν := volume.restrict Ω)).ae_eq_comp h
  filter_upwards [h1, h2] with z hz1 hz2
  dsimp only [Function.comp_apply] at hz1 hz2
  simp only [gagliardoQuotient_def]
  rw [hz1, hz2]

/-- Measurability of the Gagliardo quotient wrt the product measure on `Ω × Ω`. -/
theorem aemeasurable_gagliardoQuotient {p s : ℝ} {Ω : Set E} {u : E → ℝ}
    (hu : AEMeasurable u (volume.restrict Ω)) :
    AEMeasurable (gagliardoQuotient E p s u)
      ((volume.restrict Ω).prod (volume.restrict Ω)) := by
  have h1 : AEMeasurable (fun z : E × E ↦ u z.1)
      ((volume.restrict Ω).prod (volume.restrict Ω)) :=
    hu.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := volume.restrict Ω) (ν := volume.restrict Ω))
  have h2 : AEMeasurable (fun z : E × E ↦ u z.2)
      ((volume.restrict Ω).prod (volume.restrict Ω)) :=
    hu.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := volume.restrict Ω) (ν := volume.restrict Ω))
  have hden : Measurable (fun z : E × E ↦
      ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) / p + s)) :=
    (continuous_fst.sub continuous_snd).norm.measurable.pow_const _
  exact (h1.sub h2).div hden.aemeasurable

/-- When `0 < p`, the `Lᵖ(Ω × Ω)` integral of `‖gagliardoQuotient E p s u‖ₑ ^ p` equals
`gagliardoEnergy p s Ω u`. -/
theorem lintegral_enorm_rpow_gagliardoQuotient {p : ℝ} (hp : 0 < p) (s : ℝ) (Ω : Set E)
    {u : E → ℝ} (hu : AEMeasurable u (volume.restrict Ω)) :
    ∫⁻ z : E × E, ‖gagliardoQuotient E p s u z‖ₑ ^ p
        ∂((volume.restrict Ω).prod (volume.restrict Ω)) =
      gagliardoEnergy p s Ω u := by
  have hm : AEMeasurable (fun z : E × E ↦ ‖gagliardoQuotient E p s u z‖ₑ ^ p)
      ((volume.restrict Ω).prod (volume.restrict Ω)) :=
    (aemeasurable_gagliardoQuotient hu).eNorm.pow_const p
  rw [lintegral_prod _ hm, gagliardoEnergy_def]
  refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
  by_cases hxy : x = y
  · subst hxy
    simp [gagliardoQuotient_def, ENNReal.zero_rpow_of_pos hp]
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    set α : ℝ := (Module.finrank ℝ E : ℝ) / p + s
    have hden_pos : 0 < ‖x - y‖ ^ α := Real.rpow_pos_of_pos hpos α
    have hen : ‖gagliardoQuotient E p s u (x, y)‖ₑ = ‖u x - u y‖ₑ / ‖x - y‖ₑ ^ α := by
      rw [gagliardoQuotient_def, Real.eNorm_eq_ofReal_abs, abs_div, abs_of_pos hden_pos,
        ENNReal.ofReal_div_of_pos hden_pos, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_rpow_of_pos hpos, ofReal_norm]
    rw [hen, ENNReal.div_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul]
    have hexp : α * p = (Module.finrank ℝ E : ℝ) + p * s := by
      dsimp only [α]
      field_simp [hp.ne']
    rw [hexp]

end QuotientMeasure

/-! ### Ambient jet space, closed subspace, and Banach space `W^{s,p}(U)` -/

section BanachSpace

/-- The ambient `ℓ¹`-product jet space `Lᵖ(U) × Lᵖ(U × U)` hosting fractional Sobolev functions
paired with their Gagliardo difference quotients. -/
abbrev FracSobolevJetLp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (U : Opens E) (p : ℝ≥0∞) :=
  WithLp 1 (Lp ℝ p (volume.restrict (U : Set E)) ×
    Lp ℝ p ((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))))

section ClosednessHelpers

private def diagSet (E : Type*) : Set (E × E) := {z : E × E | z.1 = z.2}

private def annulusSet (E : Type*) [NormedAddCommGroup E] (k : ℕ) : Set (E × E) :=
  {z : E × E | (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖z.1 - z.2‖ ∧ ‖z.1‖ ≤ (k : ℝ) + 1 ∧
    ‖z.2‖ ≤ (k : ℝ) + 1}

private theorem diagSet_union_iUnion_annulusSet (E : Type*) [NormedAddCommGroup E] :
    diagSet E ∪ ⋃ k : ℕ, annulusSet E k = Set.univ := by
  ext z
  simp only [mem_union, mem_iUnion, mem_univ, iff_true]
  by_cases hz : z.1 = z.2
  · exact Or.inl hz
  · right
    have hpos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    obtain ⟨k, hk⟩ := exists_nat_gt (max (1 / ‖z.1 - z.2‖) (max ‖z.1‖ ‖z.2‖))
    have hk1 : max (1 / ‖z.1 - z.2‖) (max ‖z.1‖ ‖z.2‖) ≤ (k : ℝ) + 1 := by linarith
    refine ⟨k, ?_, ?_, ?_⟩
    · rw [one_div_le (by positivity) hpos]
      exact (le_max_left _ _).trans hk1
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hk1
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans hk1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem measurableSet_diagSet : MeasurableSet (diagSet E) :=
  (isClosed_eq continuous_fst continuous_snd).measurableSet

private theorem measurableSet_annulusSet (k : ℕ) : MeasurableSet (annulusSet E k) :=
  ((isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm).inter
    ((isClosed_le continuous_fst.norm continuous_const).inter
      (isClosed_le continuous_snd.norm continuous_const))).measurableSet

private def diagRestrMap (U : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    FracSobolevJetLp E U p →L[ℝ]
      Lp ℝ p (((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))).restrict
        (diagSet E)) :=
  (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := p) (c := 1) (by simp)
    (by simpa only [one_smul] using Measure.restrict_le_self)).comp (WithLp.sndL 1 ℝ _ _)

private theorem diagRestrMap_eq_zero_iff (U : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : FracSobolevJetLp E U p) :
    diagRestrMap U p J = 0 ↔
      J.snd =ᵐ[((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))).restrict
        (diagSet E)] 0 := by
  have hcoe := Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := p) (c := 1) (by simp)
    (by simpa only [one_smul] using
      Measure.restrict_le_self (μ := (volume.restrict (U : Set E)).prod
        (volume.restrict (U : Set E))) (s := diagSet E)) J.snd
  constructor
  · intro h
    have h0 : (diagRestrMap U p J : E × E → ℝ) =ᵐ[((volume.restrict (U : Set E)).prod
        (volume.restrict (U : Set E))).restrict (diagSet E)] 0 := by
      simpa only [h] using Lp.coeFn_zero ℝ p
        (((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))).restrict
          (diagSet E))
    exact hcoe.symm.trans h0
  · intro h
    exact Lp.ext (hcoe.trans (h.trans (Lp.coeFn_zero ℝ p _).symm))

private theorem annulus_map_fst_le (U : Opens E) (k : ℕ) :
    let μU : Measure E := volume.restrict (U : Set E)
    ((μU.prod μU).restrict (annulusSet E k)).map Prod.fst ≤
      μU (closedBall (0 : E) ((k : ℝ) + 1)) • μU := by
  intro μU
  rw [Measure.le_iff]
  intro S hS
  rw [Measure.map_apply measurable_fst hS, Measure.restrict_apply' (measurableSet_annulusSet k),
    smul_apply, smul_eq_mul]
  have hsub : Prod.fst ⁻¹' S ∩ annulusSet E k ⊆
      (S ∩ closedBall (0 : E) ((k : ℝ) + 1)) ×ˢ closedBall (0 : E) ((k : ℝ) + 1) := by
    rintro ⟨x, y⟩ ⟨hxS, _, hxB, hyB⟩
    exact ⟨⟨hxS, by simpa [mem_closedBall, dist_zero_right] using hxB⟩,
      by simpa [mem_closedBall, dist_zero_right] using hyB⟩
  calc (μU.prod μU) (Prod.fst ⁻¹' S ∩ annulusSet E k)
      ≤ (μU.prod μU) ((S ∩ closedBall (0 : E) ((k : ℝ) + 1)) ×ˢ
          closedBall (0 : E) ((k : ℝ) + 1)) := measure_mono (μ := μU.prod μU) hsub
    _ = μU (S ∩ closedBall (0 : E) ((k : ℝ) + 1)) *
          μU (closedBall (0 : E) ((k : ℝ) + 1)) := Measure.prod_prod _ _
    _ ≤ μU S * μU (closedBall (0 : E) ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (measure_mono (μ := μU) inter_subset_left) zero_le
    _ = μU (closedBall (0 : E) ((k : ℝ) + 1)) * μU S := mul_comm _ _

private theorem annulus_map_snd_le (U : Opens E) (k : ℕ) :
    let μU : Measure E := volume.restrict (U : Set E)
    ((μU.prod μU).restrict (annulusSet E k)).map Prod.snd ≤
      μU (closedBall (0 : E) ((k : ℝ) + 1)) • μU := by
  intro μU
  rw [Measure.le_iff]
  intro S hS
  rw [Measure.map_apply measurable_snd hS, Measure.restrict_apply' (measurableSet_annulusSet k),
    smul_apply, smul_eq_mul]
  have hsub : Prod.snd ⁻¹' S ∩ annulusSet E k ⊆
      closedBall (0 : E) ((k : ℝ) + 1) ×ˢ (S ∩ closedBall (0 : E) ((k : ℝ) + 1)) := by
    rintro ⟨x, y⟩ ⟨hyS, _, hxB, hyB⟩
    exact ⟨by simpa [mem_closedBall, dist_zero_right] using hxB,
      ⟨hyS, by simpa [mem_closedBall, dist_zero_right] using hyB⟩⟩
  calc (μU.prod μU) (Prod.snd ⁻¹' S ∩ annulusSet E k)
      ≤ (μU.prod μU) (closedBall (0 : E) ((k : ℝ) + 1) ×ˢ
          (S ∩ closedBall (0 : E) ((k : ℝ) + 1))) := measure_mono (μ := μU.prod μU) hsub
    _ = μU (closedBall (0 : E) ((k : ℝ) + 1)) *
          μU (S ∩ closedBall (0 : E) ((k : ℝ) + 1)) := Measure.prod_prod _ _
    _ ≤ μU (closedBall (0 : E) ((k : ℝ) + 1)) * μU S :=
        mul_le_mul_of_nonneg_left (measure_mono (μ := μU) inter_subset_left) zero_le

private theorem restrict_closedBall_ne_top (U : Opens E) (r : ℝ) :
    volume.restrict (U : Set E) (closedBall (0 : E) r) ≠ ∞ :=
  ((Measure.restrict_le_self (closedBall (0 : E) r)).trans_lt
    (isCompact_closedBall (0 : E) r).measure_lt_top).ne

private def annulusWeightFun (p : ℝ≥0∞) (s : ℝ) (k : ℕ) : E × E → ℝ :=
  (annulusSet E k).indicator
    (fun z : E × E ↦ (‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) / p.toReal + s))⁻¹)

private theorem memLp_annulusWeightFun (U : Opens E) (p : ℝ≥0∞) (s : ℝ) (k : ℕ) :
    MemLp (annulusWeightFun (E := E) p s k) ∞
      (((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))).restrict
        (annulusSet E k)) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) / p.toReal + s
  set M : ℝ := max ((1 / ((k : ℝ) + 1)) ^ (-α)) ((2 * ((k : ℝ) + 1)) ^ (-α))
  refine memLp_top_of_bound ?_ M (Filter.Eventually.of_forall fun z ↦ ?_)
  · exact (((continuous_fst.sub continuous_snd).norm.measurable.pow_const α).inv).indicator
      (measurableSet_annulusSet k) |>.aestronglyMeasurable
  · dsimp only [annulusWeightFun]
    by_cases hz : z ∈ annulusSet E k
    · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr
        (Real.rpow_nonneg (norm_nonneg _) _)), ← Real.rpow_neg (norm_nonneg _)]
      have hhi : ‖z.1 - z.2‖ ≤ 2 * ((k : ℝ) + 1) := by
        calc ‖z.1 - z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := norm_sub_le z.1 z.2
          _ ≤ ((k : ℝ) + 1) + ((k : ℝ) + 1) := add_le_add hz.2.1 hz.2.2
          _ = 2 * ((k : ℝ) + 1) := by ring
      rcases le_total (-α) 0 with hneg | hpos
      · exact (Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr (by positivity)) hz.1 hneg).trans
          (le_max_left _ _)
      · exact (Real.rpow_le_rpow (norm_nonneg _) hhi hpos).trans (le_max_right _ _)
    · rw [indicator_of_notMem hz, norm_zero]
      exact (Real.rpow_nonneg (by positivity) _).trans (le_max_right _ _)

private def annulusWeightLp (U : Opens E) (p : ℝ≥0∞) (s : ℝ) (k : ℕ) :
    Lp ℝ ∞ (((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))).restrict
      (annulusSet E k)) :=
  (memLp_annulusWeightFun U p s k).toLp (annulusWeightFun (E := E) p s k)

private theorem annulusWeightLp_ae (U : Opens E) (p : ℝ≥0∞) (s : ℝ) (k : ℕ) :
    (annulusWeightLp U p s k : E × E → ℝ) =ᵐ[((volume.restrict (U : Set E)).prod
      (volume.restrict (U : Set E))).restrict (annulusSet E k)]
      fun z : E × E ↦ (‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) / p.toReal + s))⁻¹ := by
  have h1 := MemLp.coeFn_toLp (memLp_annulusWeightFun U p s k)
  filter_upwards [h1, ae_restrict_mem (measurableSet_annulusSet k)] with z hz1 hzA
  rw [annulusWeightLp, hz1, annulusWeightFun, indicator_of_mem hzA]

private def annulusResk (U : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :
    Lp ℝ p ((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))) →L[ℝ]
      Lp ℝ p (((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))).restrict
        (annulusSet E k)) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using Measure.restrict_le_self)

private def annulusFstK (U : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :
    Lp ℝ p (volume.restrict (U : Set E)) →L[ℝ]
      Lp ℝ p (((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))).restrict
        (annulusSet E k)) :=
  Lp.compOfMapLeSmul ℝ measurable_fst (restrict_closedBall_ne_top U _) (annulus_map_fst_le U k)

private def annulusSndK (U : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :
    Lp ℝ p (volume.restrict (U : Set E)) →L[ℝ]
      Lp ℝ p (((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))).restrict
        (annulusSet E k)) :=
  Lp.compOfMapLeSmul ℝ measurable_snd (restrict_closedBall_ne_top U _) (annulus_map_snd_le U k)

private def annulusMulK (U : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ) (k : ℕ) :
    Lp ℝ p (((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))).restrict
      (annulusSet E k)) →L[ℝ]
    Lp ℝ p (((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))).restrict
      (annulusSet E k)) :=
  let _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  (ContinuousLinearMap.mul ℝ ℝ).holderL _ ∞ p p (annulusWeightLp U p s k)

private def annulusRestrMap (U : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ) (k : ℕ) :
    FracSobolevJetLp E U p →L[ℝ]
      Lp ℝ p (((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))).restrict
        (annulusSet E k)) :=
  (annulusResk U p k).comp (WithLp.sndL 1 ℝ _ _) -
    (annulusMulK U p s k).comp ((annulusFstK U p k - annulusSndK U p k).comp
      (WithLp.fstL 1 ℝ _ _))

private theorem annulusRestrMap_eq_zero_iff (U : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ)
    (k : ℕ) (J : FracSobolevJetLp E U p) :
    annulusRestrMap U p s k J = 0 ↔
      J.snd =ᵐ[((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))).restrict
        (annulusSet E k)] gagliardoQuotient E p.toReal s J.fst := by
  let νk := ((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))).restrict
    (annulusSet E k)
  have h1 := Lp.coeFn_sub (annulusResk U p k J.snd)
    (annulusMulK U p s k ((annulusFstK U p k - annulusSndK U p k) J.fst))
  have hle_νk : νk ≤ (1 : ℝ≥0∞) • ((volume.restrict (U : Set E)).prod
      (volume.restrict (U : Set E))) := by
    simpa only [one_smul] using Measure.restrict_le_self
  have h2 := Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := p) (c := 1) (by simp) hle_νk J.snd
  have h3 := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := p) (annulusWeightLp U p s k)
    ((annulusFstK U p k - annulusSndK U p k) J.fst)
  have h4 := Lp.coeFn_sub (annulusFstK U p k J.fst) (annulusSndK U p k J.fst)
  have h5 := Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) measurable_fst (restrict_closedBall_ne_top U _)
    (annulus_map_fst_le U k) J.fst
  have h6 := Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) measurable_snd (restrict_closedBall_ne_top U _)
    (annulus_map_snd_le U k) J.fst
  have hw := annulusWeightLp_ae U p s k
  have hae : (annulusRestrMap U p s k J : E × E → ℝ) =ᵐ[νk]
      fun z ↦ J.snd z - gagliardoQuotient E p.toReal s J.fst z := by
    filter_upwards [h1, h2, h3, h4, h5, h6, hw] with z hz1 hz2 hz3 hz4 hz5 hz6 hzw
    have happ : annulusRestrMap U p s k J = annulusResk U p k J.snd -
        annulusMulK U p s k ((annulusFstK U p k - annulusSndK U p k) J.fst) := rfl
    have hres : annulusResk U p k J.snd =
        Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
          (by simpa only [one_smul] using Measure.restrict_le_self) J.snd := rfl
    have hmul : annulusMulK U p s k ((annulusFstK U p k - annulusSndK U p k) J.fst) =
        (ContinuousLinearMap.mul ℝ ℝ).holder p (annulusWeightLp U p s k)
          ((annulusFstK U p k - annulusSndK U p k) J.fst) := rfl
    have hfst : annulusFstK U p k J.fst =
        Lp.compOfMapLeSmul ℝ measurable_fst (restrict_closedBall_ne_top U _)
          (annulus_map_fst_le U k) J.fst := rfl
    have hsnd : annulusSndK U p k J.fst =
        Lp.compOfMapLeSmul ℝ measurable_snd (restrict_closedBall_ne_top U _)
          (annulus_map_snd_le U k) J.fst := rfl
    rw [happ, hz1, Pi.sub_apply, hres, hz2, hmul, hz3, ContinuousLinearMap.mul_apply']
    have hsub : (annulusFstK U p k - annulusSndK U p k) J.fst =
        annulusFstK U p k J.fst - annulusSndK U p k J.fst := rfl
    rw [hsub, hz4, Pi.sub_apply, hfst, hsnd, hz5, hz6, hzw, Function.comp_apply,
      Function.comp_apply, gagliardoQuotient_def]
    ring
  constructor
  · intro h
    have h0 : (annulusRestrMap U p s k J : E × E → ℝ) =ᵐ[νk] 0 := by
      simpa only [h] using Lp.coeFn_zero ℝ p νk
    filter_upwards [hae, h0] with z hza hz0
    rw [hz0, Pi.zero_apply] at hza
    exact sub_eq_zero.mp hza.symm
  · intro h
    refine Lp.ext ((hae.trans ?_).trans (Lp.coeFn_zero ℝ p νk).symm)
    filter_upwards [h] with z hz
    simp [hz]

end ClosednessHelpers

section SubmoduleAndSpace

/-- The closed submodule of fractional Sobolev jets `(u, D) ∈ FracSobolevJetLp E U p` whose
second component agrees almost everywhere with the Gagliardo difference quotient of `u`. -/
def wspSubmodule (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (U : Opens E) (p : ℝ≥0∞)
    (s : ℝ) : Submodule ℝ (FracSobolevJetLp E U p) where
  carrier := {J | J.snd =ᵐ[(volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))]
    gagliardoQuotient E p.toReal s J.fst}
  zero_mem' := by
    have h1 := Lp.coeFn_zero ℝ p (volume.restrict (U : Set E))
    have h2 := Lp.coeFn_zero ℝ p
      ((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E)))
    have hq := gagliardoQuotient_congr_ae (p := p.toReal) (s := s) h1
    filter_upwards [h2, hq] with z hz2 hqz
    simp only [WithLp.zero_snd, WithLp.zero_fst] at hqz ⊢
    rw [hz2, Pi.zero_apply, ← gagliardoQuotient_zero p.toReal s z, ← hqz]
  add_mem' {J K} hJ hK := by
    have h1 := Lp.coeFn_add J.fst K.fst
    have h2 := Lp.coeFn_add J.snd K.snd
    have hq := gagliardoQuotient_congr_ae (p := p.toReal) (s := s) h1
    filter_upwards [h2, hJ, hK, hq] with z hz2 hzJ hzK hqz
    simp only [WithLp.add_snd, WithLp.add_fst] at hqz ⊢
    rw [hz2, Pi.add_apply, hzJ, hzK, ← gagliardoQuotient_add, ← hqz]
  smul_mem' c {J} hJ := by
    have h1 := Lp.coeFn_smul c J.fst
    have h2 := Lp.coeFn_smul c J.snd
    have hq := gagliardoQuotient_congr_ae (p := p.toReal) (s := s) h1
    filter_upwards [h2, hJ, hq] with z hz2 hzJ hqz
    simp only [WithLp.smul_snd, WithLp.smul_fst] at hqz ⊢
    rw [hz2, Pi.smul_apply, smul_eq_mul, hzJ, ← gagliardoQuotient_smul, ← hqz]

/-- Membership in `PaperLib.FractionalSobolev.wspSubmodule` characterizes `D` as the Gagliardo
quotient of `u`. -/
theorem mem_wspSubmodule_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {U : Opens E} {p : ℝ≥0∞}
    {s : ℝ} (J : FracSobolevJetLp E U p) :
    J ∈ wspSubmodule E U p s ↔
      J.snd =ᵐ[(volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))]
        gagliardoQuotient E p.toReal s J.fst :=
  Iff.rfl

/-- `PaperLib.FractionalSobolev.wspSubmodule E U p s` is a closed subspace of
`PaperLib.FractionalSobolev.FracSobolevJetLp E U p`. -/
theorem isClosed_wspSubmodule (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (U : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (s : ℝ) :
    IsClosed (wspSubmodule E U p s : Set (FracSobolevJetLp E U p)) := by
  let μU := volume.restrict (U : Set E)
  let ν := μU.prod μU
  have hset : (wspSubmodule E U p s : Set (FracSobolevJetLp E U p)) =
      (diagRestrMap U p ⁻¹' {0}) ∩ ⋂ k : ℕ, (annulusRestrMap U p s k ⁻¹' {0}) := by
    ext J
    simp only [SetLike.mem_coe, mem_wspSubmodule_iff, mem_inter_iff, mem_preimage,
      mem_singleton_iff, mem_iInter, diagRestrMap_eq_zero_iff, annulusRestrMap_eq_zero_iff]
    constructor
    · intro hJ
      refine ⟨?_, fun k ↦ hJ.filter_mono (ae_mono Measure.restrict_le_self)⟩
      filter_upwards [hJ.filter_mono (ae_mono Measure.restrict_le_self),
        ae_restrict_mem measurableSet_diagSet] with z hz hzd
      rw [hz, gagliardoQuotient_def]
      change z.1 = z.2 at hzd
      simp [hzd]
    · rintro ⟨hdiag, hann⟩
      rw [Filter.EventuallyEq, ae_iff]
      let S : Set (E × E) := {z : E × E | J.snd z ≠ gagliardoQuotient E p.toReal s J.fst z}
      change ν S = 0
      have hS_diag : ν (S ∩ diagSet E) = 0 := by
        have hsub : S ∩ diagSet E ⊆ {z : E × E | J.snd z ≠ 0} ∩ diagSet E := by
          rintro z ⟨hzS, hzd⟩
          refine ⟨?_, hzd⟩
          change z.1 = z.2 at hzd
          simpa [S, gagliardoQuotient_def, hzd] using hzS
        refine measure_mono_null hsub ?_
        rw [← Measure.restrict_apply' measurableSet_diagSet]
        exact ae_iff.1 hdiag
      have hS_ann : ∀ k : ℕ, ν (S ∩ annulusSet E k) = 0 := fun k ↦ by
        rw [← Measure.restrict_apply' (measurableSet_annulusSet k)]
        exact ae_iff.1 (hann k)
      have hcov : S ⊆ (S ∩ diagSet E) ∪ ⋃ k : ℕ, (S ∩ annulusSet E k) := by
        intro z hz
        have hmem : z ∈ diagSet E ∪ ⋃ k : ℕ, annulusSet E k := by
          rw [diagSet_union_iUnion_annulusSet]; exact mem_univ z
        rcases hmem with hzd | hzk
        · exact Or.inl ⟨hz, hzd⟩
        · obtain ⟨k, hzk⟩ := mem_iUnion.1 hzk
          exact Or.inr (mem_iUnion.2 ⟨k, hz, hzk⟩)
      exact measure_mono_null hcov (measure_union_null hS_diag (measure_iUnion_null hS_ann))
  rw [hset]
  exact (isClosed_singleton.preimage (diagRestrMap U p).continuous).inter
    (isClosed_iInter fun k ↦ isClosed_singleton.preimage (annulusRestrMap U p s k).continuous)

/-- The genuine fractional Sobolev Banach space `W^{s,p}(U)` realized as the closed subspace
`PaperLib.FractionalSobolev.wspSubmodule E U p s` of
`PaperLib.FractionalSobolev.FracSobolevJetLp E U p`. -/
def Wsp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (U : Opens E) (p : ℝ≥0∞) (s : ℝ) : Type _ :=
  wspSubmodule E U p s

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `Wsp E U p s` inherits a `NormedAddCommGroup` structure from `FracSobolevJetLp E U p`. -/
instance Wsp.instNormedAddCommGroup (U : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ) :
    NormedAddCommGroup (Wsp E U p s) :=
  inferInstanceAs (NormedAddCommGroup (wspSubmodule E U p s))

/-- `Wsp E U p s` is a real normed vector space. -/
instance Wsp.instNormedSpace (U : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ) :
    NormedSpace ℝ (Wsp E U p s) :=
  inferInstanceAs (NormedSpace ℝ (wspSubmodule E U p s))

/-- `Wsp E U p s` is complete, being a closed subspace of `FracSobolevJetLp E U p`. -/
instance Wsp.instCompleteSpace (U : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ) :
    CompleteSpace (Wsp E U p s) :=
  (isClosed_wspSubmodule E U p s).completeSpace_coe

/-- The continuous linear projection from `W^{s,p}(U)` to `Lᵖ(U)`. -/
def Wsp.toLpL {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} :
    Wsp E U p s →L[ℝ] Lp ℝ p (volume.restrict (U : Set E)) :=
  (WithLp.fstL 1 ℝ _ _).comp (wspSubmodule E U p s).subtypeL

/-- The underlying `Lᵖ(U)` class of a fractional Sobolev function `u : Wsp E U p s`. -/
def Wsp.toLp {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} (u : Wsp E U p s) :
    Lp ℝ p (volume.restrict (U : Set E)) :=
  Wsp.toLpL u

@[simp]
theorem Wsp.toLpL_apply {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} (u : Wsp E U p s) :
    Wsp.toLpL u = u.toLp := by
  rfl

/-- The continuous linear projection from `W^{s,p}(U)` to its Gagliardo difference-quotient
component in `Lᵖ(U × U)`. -/
def Wsp.diffQuotL {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} :
    Wsp E U p s →L[ℝ] Lp ℝ p ((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))) :=
  (WithLp.sndL 1 ℝ _ _).comp (wspSubmodule E U p s).subtypeL

/-- The Gagliardo difference-quotient component of `u : Wsp E U p s` in `Lᵖ(U × U)`. -/
def Wsp.diffQuot {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} (u : Wsp E U p s) :
    Lp ℝ p ((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))) :=
  Wsp.diffQuotL u

@[simp]
theorem Wsp.diffQuotL_apply {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} (u : Wsp E U p s) :
    Wsp.diffQuotL u = u.diffQuot := by
  rfl

/-- Construct an element of `Wsp E U p s` from its `Lᵖ(U)` class and difference quotient. -/
def Wsp.mk {U : Opens E} {p : ℝ≥0∞} {s : ℝ}
    (u : Lp ℝ p (volume.restrict (U : Set E)))
    (D : Lp ℝ p ((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))))
    (h : D =ᵐ[(volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))]
      gagliardoQuotient E p.toReal s u) : Wsp E U p s :=
  ⟨WithLp.toLp 1 (u, D), h⟩

@[simp]
theorem Wsp.toLp_mk {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
    (u : Lp ℝ p (volume.restrict (U : Set E)))
    (D : Lp ℝ p ((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))))
    (h : D =ᵐ[(volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))]
      gagliardoQuotient E p.toReal s u) :
    (Wsp.mk u D h).toLp = u := by
  rfl

@[simp]
theorem Wsp.diffQuot_mk {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
    (u : Lp ℝ p (volume.restrict (U : Set E)))
    (D : Lp ℝ p ((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))))
    (h : D =ᵐ[(volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))]
      gagliardoQuotient E p.toReal s u) :
    (Wsp.mk u D h).diffQuot = D := by
  rfl

/-- The difference-quotient component of `u : Wsp E U p s` agrees almost everywhere with
`gagliardoQuotient E p.toReal s u.toLp`. -/
theorem Wsp.diffQuot_ae_eq {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} (u : Wsp E U p s) :
    u.diffQuot =ᵐ[(volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))]
      gagliardoQuotient E p.toReal s u.toLp :=
  (mem_wspSubmodule_iff u.1).1 u.2

/-- Two elements of `W^{s,p}(U)` are equal whenever their `Lᵖ(U)` classes coincide. -/
@[ext]
theorem Wsp.ext {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} {u v : Wsp E U p s}
    (h : u.toLp = v.toLp) : u = v := by
  refine Subtype.ext ((WithLp.ext_iff 1).2 (Prod.ext h ?_))
  refine Lp.ext (u.diffQuot_ae_eq.trans ?_)
  have hq : gagliardoQuotient E p.toReal s u.toLp =
      gagliardoQuotient E p.toReal s v.toLp := by
    rw [h]
  exact (hq ▸ v.diffQuot_ae_eq.symm)

@[simp]
theorem Wsp.toLp_zero {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} :
    (0 : Wsp E U p s).toLp = 0 :=
  map_zero Wsp.toLpL

@[simp]
theorem Wsp.toLp_neg {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} (u : Wsp E U p s) :
    (-u).toLp = -u.toLp :=
  map_neg Wsp.toLpL u

@[simp]
theorem Wsp.toLp_add {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} (u v : Wsp E U p s) :
    (u + v).toLp = u.toLp + v.toLp :=
  map_add Wsp.toLpL u v

@[simp]
theorem Wsp.toLp_sub {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} (u v : Wsp E U p s) :
    (u - v).toLp = u.toLp - v.toLp :=
  map_sub Wsp.toLpL u v

@[simp]
theorem Wsp.toLp_smul {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} (c : ℝ)
    (u : Wsp E U p s) : (c • u).toLp = c • u.toLp :=
  map_smul Wsp.toLpL c u

@[simp]
theorem Wsp.diffQuot_zero {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} :
    (0 : Wsp E U p s).diffQuot = 0 :=
  map_zero Wsp.diffQuotL

@[simp]
theorem Wsp.diffQuot_neg {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} (u : Wsp E U p s) :
    (-u).diffQuot = -u.diffQuot :=
  map_neg Wsp.diffQuotL u

@[simp]
theorem Wsp.diffQuot_add {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} (u v : Wsp E U p s) :
    (u + v).diffQuot = u.diffQuot + v.diffQuot :=
  map_add Wsp.diffQuotL u v

@[simp]
theorem Wsp.diffQuot_sub {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} (u v : Wsp E U p s) :
    (u - v).diffQuot = u.diffQuot - v.diffQuot :=
  map_sub Wsp.diffQuotL u v

@[simp]
theorem Wsp.diffQuot_smul {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} (c : ℝ)
    (u : Wsp E U p s) : (c • u).diffQuot = c • u.diffQuot :=
  map_smul Wsp.diffQuotL c u

/-- The `Lᵖ(U)` norm of `u.toLp` is bounded by `‖u‖`. -/
theorem Wsp.norm_toLp_le {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} (u : Wsp E U p s) :
    ‖u.toLp‖ ≤ ‖u‖ :=
  WithLp.norm_fst_le _ u.1

/-- The `Lᵖ(U × U)` norm of `u.diffQuot` is bounded by `‖u‖`. -/
theorem Wsp.norm_diffQuot_le {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} (u : Wsp E U p s) :
    ‖u.diffQuot‖ ≤ ‖u‖ :=
  WithLp.norm_snd_le _ u.1

/-- For `1 ≤ p < ∞`, the norm of `u.diffQuot` equals the Gagliardo seminorm of `u.toLp`. -/
theorem Wsp.norm_diffQuot_eq_gagliardoSeminorm {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {s : ℝ} (u : Wsp E U p s) :
    ‖u.diffQuot‖ = gagliardoSeminorm p.toReal s (U : Set E) u.toLp := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable _),
    ← ENNReal.toReal_rpow, gagliardoSeminorm_def]
  have hcongr :
      ∫⁻ z : E × E, ‖u.diffQuot z‖ₑ ^ p.toReal
          ∂((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))) =
        ∫⁻ z : E × E, ‖gagliardoQuotient E p.toReal s u.toLp z‖ₑ ^ p.toReal
          ∂((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))) :=
    lintegral_congr_ae (u.diffQuot_ae_eq.mono fun z hz ↦ by dsimp only; rw [hz])
  rw [hcongr, lintegral_enorm_rpow_gagliardoQuotient hpr s (U : Set E)
    (Lp.aestronglyMeasurable _).aemeasurable]

/-- For `1 ≤ p < ∞`, the norm on `Wsp E U p s` is the sum `‖u.toLp‖ + [u.toLp]_{W^{s,p}(U)}`. -/
theorem Wsp.norm_eq_add {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ}
    (u : Wsp E U p s) :
    ‖u‖ = ‖u.toLp‖ + gagliardoSeminorm p.toReal s (U : Set E) u.toLp := by
  have hL1 : ‖u.1‖ = ‖u.toLp‖ + ‖u.diffQuot‖ := WithLp.prod_norm_eq_of_L1 u.1
  change ‖u.1‖ = _
  rw [hL1, Wsp.norm_diffQuot_eq_gagliardoSeminorm hp u]

/-! ### Equivalence with `TauCeti.MemWsp` -/

/-- Every element `u : Wsp E U p s` (`1 ≤ p < ∞`) satisfies `TauCeti.MemWsp` on `U`. -/
theorem Wsp.memWsp_toLp {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ}
    (u : Wsp E U p s) : MemWsp p.toReal s (U : Set E) u.toLp := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  refine (memWsp_iff _ _ _ _).2 ⟨by rw [ENNReal.ofReal_toReal hp]; exact Lp.memLp u.toLp, ?_⟩
  rw [← lintegral_enorm_rpow_gagliardoQuotient hpr s (U : Set E)
    (Lp.aestronglyMeasurable _).aemeasurable]
  have hcongr :
      ∫⁻ z : E × E, ‖gagliardoQuotient E p.toReal s u.toLp z‖ₑ ^ p.toReal
          ∂((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))) =
        ∫⁻ z : E × E, ‖u.diffQuot z‖ₑ ^ p.toReal
          ∂((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))) :=
    lintegral_congr_ae (u.diffQuot_ae_eq.symm.mono fun z hz ↦ by dsimp only; rw [hz])
  rw [hcongr]
  have hv := (Lp.memLp u.diffQuot).eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable _)] at hv
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hpr)] at hv
  exact lt_irrefl ⊤ hv

/-- Construct an element of `Wsp E U p s` from a function satisfying `TauCeti.MemWsp`. -/
def Wsp.ofMemWsp {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ} {u : E → ℝ}
    (hu : MemWsp p.toReal s (U : Set E) u) : Wsp E U p s :=
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hu_lp : MemLp u p (volume.restrict (U : Set E)) := by
    rw [← ENNReal.ofReal_toReal hp]; exact hu.memLp
  have hq_meas : AEStronglyMeasurable (gagliardoQuotient E p.toReal s u)
      ((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))) :=
    (aemeasurable_gagliardoQuotient hu_lp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hq_lp : MemLp (gagliardoQuotient E p.toReal s u) p
      ((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))) := by
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hq_meas,
      lintegral_enorm_rpow_gagliardoQuotient hpr s (U : Set E)
        hu_lp.aestronglyMeasurable.aemeasurable]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hpr).le hu.gagliardoEnergy_ne_top
  Wsp.mk (hu_lp.toLp u) (hq_lp.toLp (gagliardoQuotient E p.toReal s u))
    (hq_lp.coeFn_toLp.trans (gagliardoQuotient_congr_ae hu_lp.coeFn_toLp.symm))

/-- The `Lᵖ(U)` class of `Wsp.ofMemWsp hp hu` agrees almost everywhere on `U` with `u`. -/
@[simp]
theorem Wsp.toLp_ofMemWsp_ae {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ}
    {u : E → ℝ} (hu : MemWsp p.toReal s (U : Set E) u) :
    (Wsp.ofMemWsp hp hu).toLp =ᵐ[volume.restrict (U : Set E)] u := by
  rw [Wsp.ofMemWsp, Wsp.toLp_mk]
  exact MemLp.coeFn_toLp _

/-- Rebuilding `u : Wsp E U p s` via `Wsp.ofMemWsp` from `u.memWsp_toLp` recovers `u`. -/
@[simp]
theorem Wsp.ofMemWsp_memWsp_toLp {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ}
    (u : Wsp E U p s) :
    Wsp.ofMemWsp hp (Wsp.memWsp_toLp hp u) = u :=
  Wsp.ext (Lp.ext (Wsp.toLp_ofMemWsp_ae hp _))

/-- `Wsp.ofMemWsp` depends only on the `volume.restrict U`-a.e. equivalence class of `u`. -/
theorem Wsp.ofMemWsp_congr_ae {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ}
    {u v : E → ℝ} (hu : MemWsp p.toReal s (U : Set E) u)
    (hv : MemWsp p.toReal s (U : Set E) v) (h : u =ᵐ[volume.restrict (U : Set E)] v) :
    Wsp.ofMemWsp hp hu = Wsp.ofMemWsp hp hv :=
  Wsp.ext (Lp.ext (((Wsp.toLp_ofMemWsp_ae hp hu).trans h).trans
    (Wsp.toLp_ofMemWsp_ae hp hv).symm))

/-- A function `u : E → ℝ` satisfies `MemWsp p.toReal s U u` (`1 ≤ p < ∞`) if and only if it is
represented almost everywhere on `U` by an element of `Wsp E U p s`. -/
theorem memWsp_iff_exists_wsp {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ}
    (u : E → ℝ) :
    MemWsp p.toReal s (U : Set E) u ↔
      ∃ v : Wsp E U p s, v.toLp =ᵐ[volume.restrict (U : Set E)] u :=
  ⟨fun hu ↦ ⟨Wsp.ofMemWsp hp hu, Wsp.toLp_ofMemWsp_ae hp hu⟩,
   fun ⟨v, hv⟩ ↦ (Wsp.memWsp_toLp hp v).congr_ae hv⟩

end SubmoduleAndSpace

end BanachSpace

/-! ### Reflexivity for `1 < p < ∞` -/

section Reflexivity

private theorem prod_surjective_inclusionInDoubleDual {𝕜 X Y : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 Y)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (X × Y)) := by
  intro Φ
  obtain ⟨x, hx⟩ := hX (Φ.comp ((ContinuousLinearMap.fst 𝕜 X Y).precomp 𝕜))
  obtain ⟨y, hy⟩ := hY (Φ.comp ((ContinuousLinearMap.snd 𝕜 X Y).precomp 𝕜))
  refine ⟨(x, y), ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hf : f = (f.comp (ContinuousLinearMap.inl 𝕜 X Y)).comp (ContinuousLinearMap.fst 𝕜 X Y) +
      (f.comp (ContinuousLinearMap.inr 𝕜 X Y)).comp (ContinuousLinearMap.snd 𝕜 X Y) :=
    ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp [← map_add]
  have h1 := congrArg (fun Ψ ↦ Ψ (f.comp (ContinuousLinearMap.inl 𝕜 X Y))) hx
  have h2 := congrArg (fun Ψ ↦ Ψ (f.comp (ContinuousLinearMap.inr 𝕜 X Y))) hy
  simp only [NormedSpace.dual_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply] at h1 h2
  rw [NormedSpace.dual_def]
  conv_rhs => rw [hf]
  rw [map_add, ← h1, ← h2, ← map_add]
  simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Reflexivity of `W^{s,p}(U)` for `1 < p < ∞`**: the canonical map from `Wsp E U p s` into
its continuous bidual is surjective. -/
theorem Wsp.surjective_inclusionInDoubleDual (U : Opens E) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (s : ℝ) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Wsp E U p s)) := by
  have _ : UniformConvexSpace (Lp ℝ p (volume.restrict (U : Set E))) :=
    MeasureTheory.Lp.uniformConvexSpace hp hp_top
  have _ : UniformConvexSpace
      (Lp ℝ p ((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E)))) :=
    MeasureTheory.Lp.uniformConvexSpace hp hp_top
  have h1 : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ p (volume.restrict (U : Set E)))) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual hp hp_top
  have h2 : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
      (Lp ℝ p ((volume.restrict (U : Set E)).prod (volume.restrict (U : Set E))))) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual hp hp_top
  have hjet : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (FracSobolevJetLp E U p)) :=
    (WithLp.prodContinuousLinearEquiv 1 ℝ _ _).surjective_inclusionInDoubleDual_iff.mpr
      (prod_surjective_inclusionInDoubleDual h1 h2)
  exact (wspSubmodule E U p s).surjective_inclusionInDoubleDual
    (isClosed_wspSubmodule E U p s) hjet

end Reflexivity

/-! ### Domain restriction -/

section Restriction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def jetRestrictL {U V : Opens E} (hUV : U ≤ V) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    FracSobolevJetLp E V p →L[ℝ] FracSobolevJetLp E U p :=
  let μU := volume.restrict (U : Set E)
  let μV := volume.restrict (V : Set E)
  have hμ : μU ≤ (1 : ℝ≥0∞) • μV := by
    simpa only [one_smul] using Measure.restrict_mono (SetLike.coe_subset_coe.mpr hUV) le_rfl
  have hν : μU.prod μU ≤ (1 : ℝ≥0∞) • (μV.prod μV) := by
    simpa only [one_smul] using Measure.prod_mono
      (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hUV) le_rfl)
      (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hUV) le_rfl)
  (Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) hμ).withLpProdMap 1
    (Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) hν)

private theorem norm_jetRestrictL_le {U V : Opens E} (hUV : U ≤ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : FracSobolevJetLp E V p) :
    ‖jetRestrictL hUV p J‖ ≤ ‖J‖ := by
  let μU := volume.restrict (U : Set E)
  let μV := volume.restrict (V : Set E)
  have hμ : μU ≤ (1 : ℝ≥0∞) • μV := by
    simpa only [one_smul] using Measure.restrict_mono (SetLike.coe_subset_coe.mpr hUV) le_rfl
  have hν : μU.prod μU ≤ (1 : ℝ≥0∞) • (μV.prod μV) := by
    simpa only [one_smul] using Measure.prod_mono
      (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hUV) le_rfl)
      (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hUV) le_rfl)
  have hop1 : ‖(Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := p) (c := 1) (by simp) hμ :
      Lp ℝ p μV →L[ℝ] Lp ℝ p μU)‖ ≤ 1 := by
    simpa only [ENNReal.toReal_one, Real.one_rpow] using
      Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := p) (c := 1) (by simp) hμ
  have hop2 : ‖(Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := p) (c := 1) (by simp) hν :
      Lp ℝ p (μV.prod μV) →L[ℝ] Lp ℝ p (μU.prod μU))‖ ≤ 1 := by
    simpa only [ENNReal.toReal_one, Real.one_rpow] using
      Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := p) (c := 1) (by simp) hν
  have hop : ‖jetRestrictL hUV p‖ ≤ 1 := by
    change ‖(Lp.LpToLpOfMeasureLeSMul _ _).withLpProdMap 1 (Lp.LpToLpOfMeasureLeSMul _ _)‖ ≤ 1
    rw [ContinuousLinearMap.norm_withLpProdMap]
    exact max_le hop1 hop2
  simpa only [one_mul] using (jetRestrictL hUV p).le_of_opNorm_le hop J

/-- Contractive continuous linear restriction map `W^{s,p}(V) →L[ℝ] W^{s,p}(U)` for `U ≤ V`. -/
def Wsp.restrictL {U V : Opens E} (hUV : U ≤ V) {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} :
    Wsp E V p s →L[ℝ] Wsp E U p s :=
  ContinuousLinearMap.codRestrict
    ((jetRestrictL hUV p).comp (wspSubmodule E V p s).subtypeL)
    (wspSubmodule E U p s)
    (fun u ↦ by
      rw [mem_wspSubmodule_iff]
      let μU := volume.restrict (U : Set E)
      let μV := volume.restrict (V : Set E)
      have hμ : μU ≤ (1 : ℝ≥0∞) • μV := by
        simpa only [one_smul] using Measure.restrict_mono (SetLike.coe_subset_coe.mpr hUV) le_rfl
      have hν : μU.prod μU ≤ (1 : ℝ≥0∞) • (μV.prod μV) := by
        simpa only [one_smul] using Measure.prod_mono
          (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hUV) le_rfl)
          (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hUV) le_rfl)
      have h1 : ((jetRestrictL hUV p u.1).fst : E → ℝ) =ᵐ[μU] u.1.fst := by
        simpa only [jetRestrictL, ContinuousLinearMap.withLpProdMap_apply, WithLp.toLp_fst] using
          Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp) hμ u.1.fst
      have h2 : ((jetRestrictL hUV p u.1).snd : E × E → ℝ) =ᵐ[μU.prod μU] u.1.snd := by
        simpa only [jetRestrictL, ContinuousLinearMap.withLpProdMap_apply, WithLp.toLp_snd] using
          Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp) hν u.1.snd
      have hν_le : μU.prod μU ≤ μV.prod μV := by simpa only [one_smul] using hν
      have hu_sub : u.1.snd =ᵐ[μU.prod μU] gagliardoQuotient E p.toReal s u.1.fst :=
        ((mem_wspSubmodule_iff u.1).1 u.2).filter_mono (ae_mono hν_le)
      exact (h2.trans hu_sub).trans (gagliardoQuotient_congr_ae h1).symm)

/-- Restricting to a subdomain does not increase the `W^{s,p}` norm. -/
theorem Wsp.norm_restrictL_le {U V : Opens E} (hUV : U ≤ V) {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
    (u : Wsp E V p s) :
    ‖Wsp.restrictL hUV u‖ ≤ ‖u‖ :=
  norm_jetRestrictL_le hUV p u.1

/-- The restriction operator `Wsp.restrictL` has operator norm at most `1`. -/
theorem Wsp.norm_restrictL_le_one {U V : Opens E} (hUV : U ≤ V) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {s : ℝ} :
    ‖(Wsp.restrictL hUV : Wsp E V p s →L[ℝ] Wsp E U p s)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using Wsp.norm_restrictL_le hUV u

private theorem Wsp.toLp_restrictL_eq {U V : Opens E} (hUV : U ≤ V) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {s : ℝ} (u : Wsp E V p s) :
    (Wsp.restrictL hUV u).toLp =
      Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := p) (c := 1) (by simp)
        (by
          simpa only [one_smul] using
            Measure.restrict_mono (SetLike.coe_subset_coe.mpr hUV) le_rfl) u.toLp := by
  have h1 : (Wsp.restrictL hUV u).toLp = (jetRestrictL hUV p u.1).fst := rfl
  have h2 : u.toLp = u.1.fst := rfl
  rw [h1, h2]
  simp only [jetRestrictL, ContinuousLinearMap.withLpProdMap_apply, WithLp.toLp_fst]

/-- Restricting `u : Wsp E V p s` to `U ≤ V` preserves its `Lᵖ` representative almost
everywhere on `U`. -/
theorem Wsp.toLp_restrictL_ae {U V : Opens E} (hUV : U ≤ V) {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
    (u : Wsp E V p s) :
    (Wsp.restrictL hUV u).toLp =ᵐ[volume.restrict (U : Set E)] u.toLp := by
  rw [Wsp.toLp_restrictL_eq]
  exact Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := p) (c := 1) (by simp) _ u.toLp

/-- Restricting to the same open set is the identity. -/
@[simp]
theorem Wsp.restrictL_self {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} (u : Wsp E U p s) :
    Wsp.restrictL le_rfl u = u :=
  Wsp.ext (Lp.ext (Wsp.toLp_restrictL_ae le_rfl u))

/-- Restriction is functorial with respect to open inclusions. -/
@[simp]
theorem Wsp.restrictL_restrictL {U V W : Opens E} (hUV : U ≤ V) (hVW : V ≤ W) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {s : ℝ} (u : Wsp E W p s) :
    Wsp.restrictL hUV (Wsp.restrictL hVW u) = Wsp.restrictL (hUV.trans hVW) u := by
  refine Wsp.ext (Lp.ext ?_)
  have h1 := Wsp.toLp_restrictL_ae hUV (Wsp.restrictL hVW u)
  have h2 := (Wsp.toLp_restrictL_ae hVW u).filter_mono
    (ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hUV) le_rfl))
  exact (h1.trans h2).trans (Wsp.toLp_restrictL_ae (hUV.trans hVW) u).symm

end Restriction

/-! ### Compactly supported smooth functions and test functions -/

section CompactSupportAndTestFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem toReal_eLpNorm_le_of_compact_bound {F : Type*} [NormedAddCommGroup F]
    {K : Set E} (hK : IsCompact K) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {g : E → F}
    (hg : AEStronglyMeasurable g volume) (hsupp : ∀ x ∉ K, g x = 0) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ x : E, ‖g x‖ ≤ M) :
    (eLpNorm g p volume).toReal ≤ (volume K).toReal ^ (1 / p.toReal) * M := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hK_m : MeasurableSet K := hK.isClosed.measurableSet
  have hle : eLpNorm g p volume ≤ eLpNorm (K.indicator fun _ : E ↦ M) p volume := by
    refine eLpNorm_mono_eNorm hg fun x ↦ ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hM, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hbd x)
    · rw [indicator_of_notMem hx, hsupp x hx, eNorm_zero]
      exact zero_le
  rw [eLpNorm_indicator_const (c := M) hK_m.nullMeasurableSet hp0 hp, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg hM] at hle
  have hfin : ENNReal.ofReal M * volume K ^ (1 / p.toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr hpr).le hK.measure_lt_top.ne)
  have hto := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, ← ENNReal.toReal_rpow, mul_comm] at hto
  exact hto

private theorem gagliardoEnergy_eq_zero_of_subsingleton [Subsingleton E] {p : ℝ} (hp : 0 < p)
    (s : ℝ) (Ω : Set E) {f : E → ℝ} (hf : Measurable f) :
    gagliardoEnergy p s Ω f = 0 := by
  rw [gagliardoEnergy_def]
  refine (lintegral_eq_zero_iff' ?_).mpr (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact (Measurable.lintegral_prod_right' (ν := volume.restrict Ω)
      ((((hf.comp measurable_fst).sub (hf.comp measurable_snd)).eNorm.pow_const p).div
        ((measurable_fst.sub measurable_snd).eNorm.pow_const _))).aemeasurable
  · refine (lintegral_eq_zero_iff' ?_).mpr (Filter.Eventually.of_forall fun y ↦ ?_)
    · exact ((((measurable_const.sub hf).eNorm.pow_const p).div
        ((measurable_const.sub measurable_id).eNorm.pow_const _))).aemeasurable
    · simp [Subsingleton.elim x y, ENNReal.zero_rpow_of_pos hp]

/-- Any compactly supported `C¹` function on `E` belongs to `W^{s,p}(E)` for `1 ≤ p < ∞` and
`0 < s < 1`. -/
theorem memWsp_top_of_contDiff_of_hasCompactSupport {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) :
    MemWsp p.toReal s Set.univ f := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rcases subsingleton_or_nontrivial E with hE | _hE
  · refine (memWsp_iff _ _ _ _).2 ⟨?_, ?_⟩
    · rw [ENNReal.ofReal_toReal hp, Measure.restrict_univ]
      exact hf.continuous.memLp_of_hasCompactSupport hfc
    · rw [gagliardoEnergy_eq_zero_of_subsingleton hpr s Set.univ hf.continuous.measurable]
      exact ENNReal.zero_ne_top
  · obtain ⟨v, hv, -⟩ :=
      W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := volume) (p := p) hf hfc
    exact (W1p.memWsp_top hp hs0 hs1 v).congr_ae (by simpa only [Measure.restrict_univ] using hv)

/-- Embed a smooth compactly supported function `f : E → ℝ` into `Wsp E ⊤ p s`
(`1 ≤ p < ∞`, `0 < s < 1`). -/
def Wsp.ofCompactSupport {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    Wsp E ⊤ p s :=
  Wsp.ofMemWsp hp
    (memWsp_top_of_contDiff_of_hasCompactSupport hp hs0 hs1 (hf.of_le (by simp)) hfc)

/-- The `Lᵖ(E)` representative of `Wsp.ofCompactSupport` agrees almost everywhere with `f`. -/
theorem Wsp.toLp_ofCompactSupport_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) :
    (Wsp.ofCompactSupport hp hs0 hs1 hf hfc).toLp =ᵐ[volume] f := by
  rw [Wsp.ofCompactSupport]
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    Wsp.toLp_ofMemWsp_ae (U := ⊤) hp
      (memWsp_top_of_contDiff_of_hasCompactSupport hp hs0 hs1 (hf.of_le (by simp)) hfc)

/-- The canonical linear embedding `𝓓(U, ℝ) →ₗ[ℝ] Wsp E ⊤ p s` of test functions on `U` into
`W^{s,p}(E)` (`1 ≤ p < ∞`, `0 < s < 1`). -/
def Wsp.ofTestFunctionₗ (U : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) : 𝓓(U, ℝ) →ₗ[ℝ] Wsp E ⊤ p s where
  toFun φ := Wsp.ofCompactSupport hp hs0 hs1 φ.contDiff φ.hasCompactSupport
  map_add' φ ψ := by
    refine Wsp.ext (Lp.ext ?_)
    have h1 : (Wsp.ofCompactSupport (p := p) hp hs0 hs1 (φ + ψ).contDiff
        (φ + ψ).hasCompactSupport).toLp =ᵐ[volume.restrict ((⊤ : Opens E) : Set E)]
        ⇑(φ + ψ) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Wsp.toLp_ofCompactSupport_ae (p := p) hp hs0 hs1 (φ + ψ).contDiff
          (φ + ψ).hasCompactSupport
    have h2 : (Wsp.ofCompactSupport (p := p) hp hs0 hs1 φ.contDiff
        φ.hasCompactSupport).toLp =ᵐ[volume.restrict ((⊤ : Opens E) : Set E)] ⇑φ := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Wsp.toLp_ofCompactSupport_ae (p := p) hp hs0 hs1 φ.contDiff φ.hasCompactSupport
    have h3 : (Wsp.ofCompactSupport (p := p) hp hs0 hs1 ψ.contDiff
        ψ.hasCompactSupport).toLp =ᵐ[volume.restrict ((⊤ : Opens E) : Set E)] ⇑ψ := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Wsp.toLp_ofCompactSupport_ae (p := p) hp hs0 hs1 ψ.contDiff ψ.hasCompactSupport
    have hadd := Lp.coeFn_add (Wsp.ofCompactSupport (p := p) hp hs0 hs1 φ.contDiff
      φ.hasCompactSupport).toLp
      (Wsp.ofCompactSupport (p := p) hp hs0 hs1 ψ.contDiff ψ.hasCompactSupport).toLp
    rw [Wsp.toLp_add]
    filter_upwards [h1, h2, h3, hadd] with x hx1 hx2 hx3 hxadd
    rw [hx1, hxadd, Pi.add_apply, hx2, hx3]
    rfl
  map_smul' c φ := by
    refine Wsp.ext (Lp.ext ?_)
    have h1 : (Wsp.ofCompactSupport (p := p) hp hs0 hs1 (c • φ).contDiff
        (c • φ).hasCompactSupport).toLp =ᵐ[volume.restrict ((⊤ : Opens E) : Set E)]
        ⇑(c • φ) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Wsp.toLp_ofCompactSupport_ae (p := p) hp hs0 hs1 (c • φ).contDiff
          (c • φ).hasCompactSupport
    have h2 : (Wsp.ofCompactSupport (p := p) hp hs0 hs1 φ.contDiff
        φ.hasCompactSupport).toLp =ᵐ[volume.restrict ((⊤ : Opens E) : Set E)] ⇑φ := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Wsp.toLp_ofCompactSupport_ae (p := p) hp hs0 hs1 φ.contDiff φ.hasCompactSupport
    have hsm := Lp.coeFn_smul c (Wsp.ofCompactSupport (p := p) hp hs0 hs1 φ.contDiff
      φ.hasCompactSupport).toLp
    rw [RingHom.id_apply, Wsp.toLp_smul]
    filter_upwards [h1, h2, hsm] with x hx1 hx2 hxsm
    rw [hx1, hxsm, Pi.smul_apply, smul_eq_mul, hx2]
    rfl

/-- The `Lᵖ(E)` representative of `Wsp.ofTestFunctionₗ U p hp hs0 hs1 φ` agrees almost
everywhere with `φ`. -/
theorem Wsp.toLp_ofTestFunctionₗ_ae {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (φ : 𝓓(U, ℝ)) :
    (Wsp.ofTestFunctionₗ U p hp hs0 hs1 φ).toLp =ᵐ[volume] φ :=
  Wsp.toLp_ofCompactSupport_ae hp hs0 hs1 φ.contDiff φ.hasCompactSupport

/-- Uniform `W^{s,p}(E)` norm bound on test functions supported in a fixed compact set `K` in
terms of sup-norm and gradient sup-norm bounds. -/
theorem Wsp.exists_norm_ofTestFunctionₗ_le_of_bound {U : Opens E} {K : Set E} (hK : IsCompact K)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : 𝓓(U, ℝ)) {M₀ M₁ : ℝ}, tsupport φ ⊆ K → 0 ≤ M₀ → 0 ≤ M₁ →
      (∀ x : E, |φ x| ≤ M₀) → (∀ x : E, ‖fderiv ℝ (φ : E → ℝ) x‖ ≤ M₁) →
      ‖Wsp.ofTestFunctionₗ U p hp hs0 hs1 φ‖ ≤ C * (M₀ + M₁) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set C_K : ℝ := (volume K).toReal ^ (1 / p.toReal)
  have hCK0 : 0 ≤ C_K := Real.rpow_nonneg ENNReal.toReal_nonneg _
  rcases subsingleton_or_nontrivial E with hE | _hE
  · refine ⟨C_K, hCK0, fun φ {M₀ M₁} hsupp hM₀ hM₁ hfM₀ _ ↦ ?_⟩
    have hae : (Wsp.ofTestFunctionₗ U p hp hs0 hs1 φ).toLp =ᵐ[volume] φ :=
      Wsp.toLp_ofTestFunctionₗ_ae hp hs0 hs1 φ
    have hae_top : (Wsp.ofTestFunctionₗ U p hp hs0 hs1 φ).toLp =ᵐ[volume.restrict
        ((⊤ : Opens E) : Set E)] φ := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hae
    have hnorm : ‖(Wsp.ofTestFunctionₗ U p hp hs0 hs1 φ).toLp‖ =
        (eLpNorm (φ : E → ℝ) p volume).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae hae_top, Opens.coe_top, Measure.restrict_univ]
    have hsemi0 : gagliardoSeminorm p.toReal s ((⊤ : Opens E) : Set E)
        (Wsp.ofTestFunctionₗ U p hp hs0 hs1 φ).toLp = 0 := by
      rw [gagliardoSeminorm_congr_ae hae_top, gagliardoSeminorm_def,
        gagliardoEnergy_eq_zero_of_subsingleton hpr s _ φ.continuous.measurable,
        ENNReal.toReal_zero, one_div, Real.zero_rpow (inv_ne_zero hpr.ne')]
    have hM0_bd : (eLpNorm (φ : E → ℝ) p volume).toReal ≤ C_K * M₀ :=
      toReal_eLpNorm_le_of_compact_bound hK hp φ.continuous.aestronglyMeasurable
        (fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hxt ↦ hx (hsupp hxt)) hM₀
        fun x ↦ by simpa only [Real.norm_eq_abs] using hfM₀ x
    rw [Wsp.norm_eq_add hp, hnorm, hsemi0, add_zero]
    exact hM0_bd.trans (mul_le_mul_of_nonneg_left (by linarith) hCK0)
  · obtain ⟨C₀, hC₀_pos, hC₀⟩ := W1p.exists_wspNorm_univ_le (E := E) (p := p) hp hs0 hs1
    refine ⟨(1 + C₀) * C_K, by positivity, fun φ {M₀ M₁} hsupp hM₀ hM₁ hfM₀ hfM₁ ↦ ?_⟩
    have hae : (Wsp.ofTestFunctionₗ U p hp hs0 hs1 φ).toLp =ᵐ[volume] φ :=
      Wsp.toLp_ofTestFunctionₗ_ae hp hs0 hs1 φ
    have hsupp_φ : ∀ x ∉ K, φ x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hxt ↦ hx (hsupp hxt)
    have hsupp_g : ∀ x ∉ K, (∇ (φ : E → ℝ)) x = 0 := fun x hx ↦ by
      have hev : (φ : E → ℝ) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun hxt ↦ hx (hsupp hxt)
      have hfd : fderiv ℝ (φ : E → ℝ) x = 0 := by rw [hev.fderiv_eq]; simp
      rw [_root_.gradient, hfd, map_zero]
    have hM0_bd : (eLpNorm (φ : E → ℝ) p volume).toReal ≤ C_K * M₀ :=
      toReal_eLpNorm_le_of_compact_bound hK hp φ.continuous.aestronglyMeasurable hsupp_φ hM₀
        fun x ↦ by simpa only [Real.norm_eq_abs] using hfM₀ x
    have hgrad_cont : Continuous (∇ (φ : E → ℝ)) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp
        ((φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero)
    have hM1_bd : (eLpNorm (∇ (φ : E → ℝ)) p volume).toReal ≤ C_K * M₁ :=
      toReal_eLpNorm_le_of_compact_bound hK hp hgrad_cont.aestronglyMeasurable hsupp_g hM₁
        fun x ↦ by simpa only [norm_gradient_eq_norm_fderiv] using hfM₁ x
    obtain ⟨v, hv, _, hv_norm, hg_norm⟩ := W1p.exists_value_gradient_ae_eq_of_hasCompactSupport
      (mu := volume) (p := p) (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
    have hv_bd : ‖v‖ ≤ C_K * (M₀ + M₁) := calc
      ‖v‖ ≤ ‖W1p.value v‖ + ‖W1p.gradient v‖ := W1p.norm_le_norm_value_add_norm_gradient v
      _ = (eLpNorm (φ : E → ℝ) p volume).toReal + (eLpNorm (∇ (φ : E → ℝ)) p volume).toReal := by
          rw [hv_norm, hg_norm]
      _ ≤ C_K * M₀ + C_K * M₁ := add_le_add hM0_bd hM1_bd
      _ = C_K * (M₀ + M₁) := by ring
    have hnorm_lp : ‖(Wsp.ofTestFunctionₗ U p hp hs0 hs1 φ).toLp‖ ≤ C_K * (M₀ + M₁) := by
      rw [Lp.norm_def, eLpNorm_congr_ae (by simpa only [Opens.coe_top, Measure.restrict_univ]
        using hae), Opens.coe_top, Measure.restrict_univ]
      exact hM0_bd.trans (mul_le_mul_of_nonneg_left (by linarith) hCK0)
    have hmem_v := W1p.memWsp_top hp hs0 hs1 v
    have hsemi_le : gagliardoSeminorm p.toReal s ((⊤ : Opens E) : Set E)
        (Wsp.ofTestFunctionₗ U p hp hs0 hs1 φ).toLp ≤ C₀ * (C_K * (M₀ + M₁)) := by
      have hae_top : (Wsp.ofTestFunctionₗ U p hp hs0 hs1 φ).toLp =ᵐ[volume.restrict
          ((⊤ : Opens E) : Set E)] (φ : E → ℝ) := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using hae
      have hv_univ : (W1p.value v : E → ℝ) =ᵐ[volume.restrict Set.univ] (φ : E → ℝ) := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using hv
      rw [gagliardoSeminorm_congr_ae hae_top, Opens.coe_top,
        ← gagliardoSeminorm_congr_ae hv_univ]
      have hfin_lp : ∫⁻ x in (Set.univ : Set E), ‖W1p.value v x‖ₑ ^ p.toReal ∂volume ≠ ⊤ := by
        rw [Measure.restrict_univ]
        have hlt := (W1p.memLp_value v).eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
          (W1p.memLp_value v).aestronglyMeasurable] at hlt
        intro htop
        rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hpr)] at hlt
        exact lt_irrefl ⊤ hlt
      calc gagliardoSeminorm p.toReal s Set.univ (W1p.value v)
          ≤ wspNorm p.toReal s Set.univ (W1p.value v) :=
            gagliardoSeminorm_le_wspNorm hpr s Set.univ hfin_lp hmem_v.gagliardoEnergy_ne_top
        _ ≤ C₀ * ‖v‖ := hC₀ v
        _ ≤ C₀ * (C_K * (M₀ + M₁)) := mul_le_mul_of_nonneg_left hv_bd hC₀_pos.le
    rw [Wsp.norm_eq_add hp]
    calc ‖(Wsp.ofTestFunctionₗ U p hp hs0 hs1 φ).toLp‖ +
          gagliardoSeminorm p.toReal s ((⊤ : Opens E) : Set E)
            (Wsp.ofTestFunctionₗ U p hp hs0 hs1 φ).toLp
        ≤ C_K * (M₀ + M₁) + C₀ * (C_K * (M₀ + M₁)) := add_le_add hnorm_lp hsemi_le
      _ = (1 + C₀) * C_K * (M₀ + M₁) := by ring

/-- Uniform `W^{s,p}(E)` norm bound on test functions supported in a fixed compact set `K` in
terms of bounded-continuous norms of `φ` and `TestFunction.fderivCLM`. -/
theorem Wsp.exists_norm_ofTestFunctionₗ_le {U : Opens E} {K : Set E} (hK : IsCompact K)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : 𝓓(U, ℝ), tsupport φ ⊆ K →
      ‖Wsp.ofTestFunctionₗ U p hp hs0 hs1 φ‖ ≤
        C * (‖(φ : E →ᵇ ℝ)‖ +
          ‖((TestFunction.fderivCLM ℝ (⊤ : ℕ∞) ⊤ φ : 𝓓(U, E →L[ℝ] ℝ)) :
            E →ᵇ (E →L[ℝ] ℝ))‖) := by
  obtain ⟨C, hC0, hC⟩ := Wsp.exists_norm_ofTestFunctionₗ_le_of_bound (U := U) hK hp hs0 hs1
  refine ⟨C, hC0, fun φ hsupp ↦ ?_⟩
  refine hC φ hsupp (norm_nonneg (φ : E →ᵇ ℝ))
    (norm_nonneg ((TestFunction.fderivCLM ℝ (⊤ : ℕ∞) ⊤ φ : 𝓓(U, E →L[ℝ] ℝ)) :
      E →ᵇ (E →L[ℝ] ℝ)))
    (fun x ↦ ?_) (fun x ↦ ?_)
  · change |((φ : E →ᵇ ℝ) x)| ≤ ‖(φ : E →ᵇ ℝ)‖
    simpa only [Real.norm_eq_abs] using (φ : E →ᵇ ℝ).norm_coe_le_norm x
  · have heq : ((TestFunction.fderivCLM ℝ (⊤ : ℕ∞) ⊤ φ : 𝓓(U, E →L[ℝ] ℝ)) :
        E →ᵇ (E →L[ℝ] ℝ)) x = fderiv ℝ (φ : E → ℝ) x := by
      change (TestFunction.fderivCLM ℝ (⊤ : ℕ∞) ⊤ φ : E → E →L[ℝ] ℝ) x = _
      rw [TestFunction.fderivCLM_apply_of_le φ (by simp)]
    rw [← heq]
    exact ((TestFunction.fderivCLM ℝ (⊤ : ℕ∞) ⊤ φ : 𝓓(U, E →L[ℝ] ℝ)) :
      E →ᵇ (E →L[ℝ] ℝ)).norm_coe_le_norm x

end CompactSupportAndTestFunction

/-! ### Local fractional Sobolev space `W^{s,p}_{loc}(Ω)` -/

section LocalWsp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A function `u : E → ℝ` belongs to the local fractional Sobolev space `W^{s,p}_{loc}(Ω)` when
it belongs to `W^{s,p}(U)` on every open set `U` whose closure is compact and contained in `Ω`. -/
def MemWspLoc (p s : ℝ) (Ω : Set E) (u : E → ℝ) : Prop :=
  ∀ U : Opens E, IsCompact (closure (U : Set E)) → closure (U : Set E) ⊆ Ω →
    MemWsp p s (U : Set E) u

/-- Unfolding lemma for `PaperLib.FractionalSobolev.MemWspLoc`. -/
theorem memWspLoc_def (p s : ℝ) (Ω : Set E) (u : E → ℝ) :
    MemWspLoc p s Ω u ↔
      ∀ U : Opens E, IsCompact (closure (U : Set E)) → closure (U : Set E) ⊆ Ω →
        MemWsp p s (U : Set E) u :=
  Iff.rfl

/-- Characterization of `PaperLib.FractionalSobolev.MemWspLoc`. -/
theorem memWspLoc_iff (p s : ℝ) (Ω : Set E) (u : E → ℝ) :
    MemWspLoc p s Ω u ↔
      ∀ U : Opens E, IsCompact (closure (U : Set E)) → closure (U : Set E) ⊆ Ω →
        MemWsp p s (U : Set E) u :=
  Iff.rfl

/-- Local fractional Sobolev membership is antitone in the domain `Ω`. -/
theorem MemWspLoc.mono_set {p s : ℝ} {Ω₁ Ω₂ : Set E} {u : E → ℝ} (hu : MemWspLoc p s Ω₂ u)
    (hΩ : Ω₁ ⊆ Ω₂) : MemWspLoc p s Ω₁ u :=
  fun U hUc hUΩ ↦ hu U hUc (hUΩ.trans hΩ)

/-- Every global member of `W^{s,p}(Ω)` belongs to `W^{s,p}_{loc}(Ω)`. -/
theorem MemWsp.memWspLoc {p s : ℝ} {Ω : Set E} {u : E → ℝ} (hu : MemWsp p s Ω u) :
    MemWspLoc p s Ω u :=
  fun _ _ hUΩ ↦ hu.mono (subset_closure.trans hUΩ)

/-- Local fractional Sobolev membership on `Ω` is invariant under `volume.restrict Ω`-a.e.
equality. -/
theorem MemWspLoc.congr_ae {p s : ℝ} {Ω : Set E} {u v : E → ℝ} (hu : MemWspLoc p s Ω u)
    (h : u =ᵐ[volume.restrict Ω] v) : MemWspLoc p s Ω v := by
  intro U hUc hUΩ
  have hsub : (U : Set E) ⊆ Ω := subset_closure.trans hUΩ
  exact (hu U hUc hUΩ).congr_ae (ae_mono (Measure.restrict_mono hsub le_rfl) h)

/-- `W^{s,p}_{loc}(Ω)` is closed under addition when `1 ≤ p`. -/
theorem MemWspLoc.add {p : ℝ} (hp : 1 ≤ p) {s : ℝ} {Ω : Set E} {u v : E → ℝ}
    (hu : MemWspLoc p s Ω u) (hv : MemWspLoc p s Ω v) : MemWspLoc p s Ω (u + v) :=
  fun U hUc hUΩ ↦ (hu U hUc hUΩ).add hp (hv U hUc hUΩ)

/-- `W^{s,p}_{loc}(Ω)` is closed under negation. -/
theorem MemWspLoc.neg {p s : ℝ} {Ω : Set E} {u : E → ℝ} (hu : MemWspLoc p s Ω u) :
    MemWspLoc p s Ω (-u) :=
  fun U hUc hUΩ ↦ (hu U hUc hUΩ).neg

/-- `W^{s,p}_{loc}(Ω)` is closed under subtraction when `1 ≤ p`. -/
theorem MemWspLoc.sub {p : ℝ} (hp : 1 ≤ p) {s : ℝ} {Ω : Set E} {u v : E → ℝ}
    (hu : MemWspLoc p s Ω u) (hv : MemWspLoc p s Ω v) : MemWspLoc p s Ω (u - v) :=
  fun U hUc hUΩ ↦ (hu U hUc hUΩ).sub hp (hv U hUc hUΩ)

/-- `W^{s,p}_{loc}(Ω)` is closed under scalar multiplication when `0 ≤ p`. -/
theorem MemWspLoc.smul {p : ℝ} (hp : 0 ≤ p) {s : ℝ} {Ω : Set E} (c : ℝ) {u : E → ℝ}
    (hu : MemWspLoc p s Ω u) : MemWspLoc p s Ω (c • u) :=
  fun U hUc hUΩ ↦ (hu U hUc hUΩ).smul hp c

/-- Constant functions belong to `W^{s,p}_{loc}(Ω)` for every `0 < p` and every `Ω`. -/
theorem memWspLoc_const {p : ℝ} (hp : 0 < p) (s : ℝ) (Ω : Set E) (c : ℝ) :
    MemWspLoc p s Ω (fun _ ↦ c) := by
  intro U hUc _
  have hU_fin : volume (U : Set E) < ⊤ :=
    (measure_mono subset_closure).trans_lt hUc.measure_lt_top
  exact memWsp_const_of_measure_lt_top hp s hU_fin c

/-- The zero function belongs to `W^{s,p}_{loc}(Ω)` for every `0 < p`. -/
theorem memWspLoc_zero {p : ℝ} (hp : 0 < p) (s : ℝ) (Ω : Set E) :
    MemWspLoc p s Ω 0 :=
  memWspLoc_const hp s Ω 0

/-- **Comparison between `MemWspLoc` and `Wsp`**: for `1 ≤ p < ∞`, `u ∈ W^{s,p}_{loc}(Ω)` if
and only if `u` is represented almost everywhere on every relatively compact open `U ⋐ Ω` by an
element of `Wsp E U p s`. -/
theorem memWspLoc_iff_forall_wsp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (s : ℝ) (Ω : Set E)
    (u : E → ℝ) :
    MemWspLoc p.toReal s Ω u ↔
      ∀ U : Opens E, IsCompact (closure (U : Set E)) → closure (U : Set E) ⊆ Ω →
        ∃ v : Wsp E U p s, v.toLp =ᵐ[volume.restrict (U : Set E)] u := by
  rw [memWspLoc_iff]
  exact forall₃_congr fun U _ _ ↦ memWsp_iff_exists_wsp hp u

end LocalWsp

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Positive non-vacuity witness for `PaperLib.FractionalSobolev.Wsp`: on any open ball
`B(x₀, R)` (`R > 0`) and for `1 ≤ p < ∞`, the space `Wsp E ⟨ball x₀ R, isOpen_ball⟩ p s`
contains a nonzero element. -/
theorem exists_ne_zero_wsp_ball (x₀ : E) {R : ℝ} (hR : 0 < R) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (s : ℝ) :
    ∃ u : Wsp E ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ p s, u ≠ 0 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set U : Opens E := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
  have hmem : MemWsp p.toReal s (U : Set E) (fun _ ↦ 1) :=
    memWsp_const_of_measure_lt_top hpr s (isBounded_ball.measure_lt_top) 1
  refine ⟨Wsp.ofMemWsp hp hmem, ?_⟩
  intro h0
  have hae0 : (Wsp.ofMemWsp hp hmem).toLp =ᵐ[volume.restrict (U : Set E)] (0 : E → ℝ) := by
    rw [h0, Wsp.toLp_zero]
    exact Lp.coeFn_zero ℝ p _
  have hae1 : (Wsp.ofMemWsp hp hmem).toLp =ᵐ[volume.restrict (U : Set E)] fun _ ↦ (1 : ℝ) :=
    Wsp.toLp_ofMemWsp_ae hp hmem
  have h01 : ∀ᵐ _ ∂volume.restrict (U : Set E), (0 : ℝ) = 1 := hae0.symm.trans hae1
  have hpos : 0 < volume (U : Set E) :=
    Metric.isOpen_ball.measure_pos volume ⟨x₀, Metric.mem_ball_self hR⟩
  have hzero : volume (U : Set E) = 0 := by
    rw [← Measure.restrict_apply_univ, ← ae_iff.1 h01]
    simp
  exact hpos.ne' hzero

/-- Positive non-vacuity witness for `Wsp.ofTestFunctionₗ`: on any nonempty open set `U`, there
exists a test function `φ : 𝓓(U, ℝ)` whose image in `Wsp E ⊤ p s` is nonzero (`1 ≤ p < ∞`,
`0 < s < 1`). -/
theorem exists_ne_zero_ofTestFunctionₗ_wsp {U : Opens E} (hne : (U : Set E).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ φ : 𝓓(U, ℝ), Wsp.ofTestFunctionₗ U p hp hs0 hs1 φ ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨g, hgs, hgc, hg, _, hgx₀⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (U.isOpen.mem_nhds hx₀)
  let φ : 𝓓(U, ℝ) := ⟨g, hg, hgc, hgs⟩
  refine ⟨φ, ?_⟩
  intro h0
  have hae0 : (Wsp.ofTestFunctionₗ U p hp hs0 hs1 φ).toLp =ᵐ[volume] (0 : E → ℝ) := by
    rw [h0, Wsp.toLp_zero]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.coeFn_zero ℝ p (volume.restrict ((⊤ : Opens E) : Set E))
  have hae_g : (Wsp.ofTestFunctionₗ U p hp hs0 hs1 φ).toLp =ᵐ[volume] g :=
    Wsp.toLp_ofTestFunctionₗ_ae hp hs0 hs1 φ
  have hga : g =ᵐ[volume] 0 := hae_g.symm.trans hae0
  have hopen : IsOpen {x : E | 0 < g x} := isOpen_lt continuous_const hg.continuous
  have hne_set : ({x : E | 0 < g x}).Nonempty := ⟨x₀, show 0 < g x₀ by linarith⟩
  have hpos : 0 < volume {x : E | 0 < g x} := hopen.measure_pos volume hne_set
  have hnull : volume {x : E | 0 < g x} = 0 :=
    measure_mono_null (fun x (hx : 0 < g x) ↦ hx.ne') (ae_iff.1 hga)
  exact hpos.ne' hnull

/-- Strict inclusion `W^{s,p}(E) ⊊ W^{s,p}_{loc}(E)`: on a nontrivial space `E`, every nonzero
constant function lies in `MemWspLoc p s Set.univ` (`0 < p`), yet fails `MemWsp p s Set.univ`. -/
theorem memWspLoc_and_not_memWsp_const_univ [Nontrivial E] {p s c : ℝ} (hp : 0 < p)
    (hc : c ≠ 0) :
    MemWspLoc p s (Set.univ : Set E) (fun _ ↦ c) ∧
      ¬ MemWsp p s (Set.univ : Set E) (fun _ ↦ c) :=
  ⟨memWspLoc_const hp s (Set.univ : Set E) c, not_memWsp_const_univ (E := E) hp hc⟩

/-- Negative witness on `Wsp E ⊤ p s`: on a nontrivial space `E`, no element of `Wsp E ⊤ p s`
(`1 ≤ p < ∞`) can represent a nonzero constant function almost everywhere on `E`. -/
theorem Wsp.not_exists_toLp_ae_const_top [Nontrivial E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {s c : ℝ} (hc : c ≠ 0) :
    ¬ ∃ u : Wsp E ⊤ p s, (u.toLp : E → ℝ) =ᵐ[volume] fun _ ↦ c := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rintro ⟨u, hu⟩
  have hmem := (Wsp.memWsp_toLp hp u).congr_ae (by simpa only [Opens.coe_top,
    Measure.restrict_univ] using hu)
  exact not_memWsp_const_univ (E := E) hpr hc hmem

end Witnesses

end PaperLib.FractionalSobolev
