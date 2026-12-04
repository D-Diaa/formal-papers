/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Probability.Decision.DiscreteChoice.Surplus
public import TauCeti.Probability.Distributions.Gumbel.Basic

import PaperLib.Probability.Distributions.GumbelLogit
import PaperLib.Probability.Distributions.GumbelTruncation
import TauCeti.Probability.Distributions.Gumbel.Moments

/-!
# Centered Gumbel Noise and the Multinomial Logit Model

This module specializes the additive random utility surplus and Williams–Daly–Zachary framework of
`PaperLib.Probability.Decision.DiscreteChoice.Surplus` to independent centered Gumbel shocks
$\varepsilon_j \sim \mathrm{Gumbel}(-\gamma / \beta, 1 / \beta)$ ($\beta > 0$):

1. **Centered Gumbel law**: `ProbabilityTheory.centeredGumbelMeasure β` defines
   `TauCeti.Probability.gumbelMeasure (-(1 / β) * Real.eulerMascheroniConstant) (1 / β)`, which
   for `β > 0` is an atomless probability measure with integrable identity and mean `0` (and equals
   `0` for `β ≤ 0`).
2. **Multinomial logit surplus and choice probabilities**: for i.i.d. `centeredGumbelMeasure β`
   noise on a nonempty finite alternative set `ι`, `ε` is tie-free
   (`ProbabilityTheory.isTieFree_of_centeredGumbelMeasure`), the realized maximum
   `Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω)` has shifted Gumbel law
   (`ProbabilityTheory.hasLaw_sup'_add_of_centeredGumbelMeasure`), expected surplus equals
   `β⁻¹ * Finset.univ.logSumExp (fun j ↦ β * u j)`
   (`ProbabilityTheory.surplusFun_eq_inv_mul_logSumExp`), weak and strict choice probabilities
   equal `Finset.univ.softmax (fun j ↦ β * u j) i`
   (`ProbabilityTheory.choiceProb_eq_softmax_of_centeredGumbelMeasure`,
   `ProbabilityTheory.strictChoiceProb_eq_softmax_of_centeredGumbelMeasure`), and direct
   differentiation recovers the softmax gradient and coordinate derivatives
   (`ProbabilityTheory.hasFDerivAt_inv_mul_logSumExp`,
   `ProbabilityTheory.hasDerivAt_inv_mul_logSumExp_single`).
3. **Product-space specializations and non-vacuity witnesses**: explicit evaluations on
   `Measure.pi (fun _ : ι ↦ centeredGumbelMeasure β)` and concrete `Fin 2` witnesses at `β = 1`
   for `u = 0` (`surplusFun = Real.log 2`, `choiceProb = 1 / 2`) and `u = ![0, Real.log 2]`
   (`surplusFun = Real.log 3`, `choiceProb 0 = 1 / 3`, `choiceProb 1 = 2 / 3`).

## Main declarations

* `ProbabilityTheory.centeredGumbelMeasure`, `ProbabilityTheory.centeredGumbelMeasure_def`,
  `ProbabilityTheory.centeredGumbelMeasure_of_nonpos`,
  `ProbabilityTheory.isProbabilityMeasure_centeredGumbelMeasure`,
  `ProbabilityTheory.nullSingletonClass_centeredGumbelMeasure`,
  `ProbabilityTheory.integrable_id_centeredGumbelMeasure`,
  `ProbabilityTheory.integral_id_centeredGumbelMeasure`
* `ProbabilityTheory.isTieFree_of_centeredGumbelMeasure`,
  `ProbabilityTheory.hasLaw_sup'_add_of_centeredGumbelMeasure`,
  `ProbabilityTheory.surplusFun_eq_inv_mul_logSumExp`,
  `ProbabilityTheory.surplusFun_pi_centeredGumbelMeasure`,
  `ProbabilityTheory.choiceProb_eq_softmax_of_centeredGumbelMeasure`,
  `ProbabilityTheory.strictChoiceProb_eq_softmax_of_centeredGumbelMeasure`,
  `ProbabilityTheory.choiceProb_pi_centeredGumbelMeasure`,
  `ProbabilityTheory.hasFDerivAt_inv_mul_logSumExp`,
  `ProbabilityTheory.hasDerivAt_inv_mul_logSumExp_single`
* `ProbabilityTheory.surplusFun_pi_centeredGumbel_fin2_zero`,
  `ProbabilityTheory.choiceProb_pi_centeredGumbel_fin2_log_two`
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Centered Gumbel Law -/

section CenteredGumbel

/-- The centered Gumbel probability measure with precision parameter `β : ℝ`, defined as
`TauCeti.Probability.gumbelMeasure (-(1 / β) * Real.eulerMascheroniConstant) (1 / β)`. For `β ≤ 0`
this is the totalized zero measure; for `β > 0` it is a zero-mean, atomless probability measure. -/
def centeredGumbelMeasure (β : ℝ) : Measure ℝ :=
  TauCeti.Probability.gumbelMeasure (-(1 / β) * Real.eulerMascheroniConstant) (1 / β)

/-- Definitional expansion of `centeredGumbelMeasure`. -/
theorem centeredGumbelMeasure_def (β : ℝ) :
    centeredGumbelMeasure β =
      TauCeti.Probability.gumbelMeasure (-(1 / β) * Real.eulerMascheroniConstant) (1 / β) :=
  rfl

/-- For nonpositive precision parameter `β ≤ 0`, `centeredGumbelMeasure β` vanishes. -/
@[simp]
theorem centeredGumbelMeasure_of_nonpos {β : ℝ} (hβ : β ≤ 0) :
    centeredGumbelMeasure β = 0 := by
  rw [centeredGumbelMeasure_def]
  exact TauCeti.Probability.gumbelMeasure_of_nonpos
    (one_div_nonpos.mpr hβ) (-(1 / β) * Real.eulerMascheroniConstant)

/-- For positive precision `β > 0`, `centeredGumbelMeasure β` is a probability measure. -/
theorem isProbabilityMeasure_centeredGumbelMeasure {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (centeredGumbelMeasure β) := by
  rw [centeredGumbelMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_gumbelMeasure (one_div_pos.mpr hβ) _

/-- Every `centeredGumbelMeasure β` (including the zero measure for `β ≤ 0`) assigns measure zero
to every singleton. -/
theorem nullSingletonClass_centeredGumbelMeasure (β : ℝ) :
    NullSingletonClass (centeredGumbelMeasure β) := by
  refine ⟨fun x ↦ ?_⟩
  rcases le_or_gt β 0 with hβ | hβ
  · simp [centeredGumbelMeasure_of_nonpos hβ]
  · rw [centeredGumbelMeasure_def, TauCeti.Probability.gumbelMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton x)

/-- The identity function `id : ℝ → ℝ` is integrable against `centeredGumbelMeasure β` for every
`β : ℝ`. -/
theorem integrable_id_centeredGumbelMeasure (β : ℝ) :
    Integrable id (centeredGumbelMeasure β) := by
  rcases le_or_gt β 0 with hβ | hβ
  · simp [centeredGumbelMeasure_of_nonpos hβ]
  · rw [centeredGumbelMeasure_def]
    have : IsProbabilityMeasure
        (TauCeti.Probability.gumbelMeasure (-(1 / β) * Real.eulerMascheroniConstant) (1 / β)) :=
      TauCeti.Probability.isProbabilityMeasure_gumbelMeasure (one_div_pos.mpr hβ) _
    exact (TauCeti.Probability.memLp_id_gumbelMeasure _ _ 1).integrable le_rfl

/-- For `β > 0`, `centeredGumbelMeasure β` has mean zero. -/
@[simp]
theorem integral_id_centeredGumbelMeasure {β : ℝ} (hβ : 0 < β) :
    ∫ x, x ∂centeredGumbelMeasure β = 0 := by
  rw [centeredGumbelMeasure_def,
    TauCeti.Probability.integral_id_gumbelMeasure (one_div_pos.mpr hβ)]
  ring

end CenteredGumbel

/-! ### 2. Multinomial Logit Surplus and Choice Probabilities -/

section MNLHelpers

private lemma hasLaw_stdGumbel_of_centered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℝ} (hβ : 0 < β) {X : Ω → ℝ} (hX : HasLaw X (centeredGumbelMeasure β) P) :
    HasLaw (fun ω ↦ β * X ω + Real.eulerMascheroniConstant)
      (TauCeti.Probability.gumbelMeasure 0 1) P := by
  rw [centeredGumbelMeasure_def] at hX
  have haff := TauCeti.Probability.hasLaw_affine_gumbelMeasure hβ Real.eulerMascheroniConstant hX
  have hm : Real.eulerMascheroniConstant + β * (-(1 / β) * Real.eulerMascheroniConstant) = 0 := by
    field_simp [hβ.ne']
    ring
  have hs : β * (1 / β) = 1 := mul_one_div_cancel hβ.ne'
  rw [hm, hs] at haff
  simpa only [add_comm Real.eulerMascheroniConstant] using haff

private lemma iIndepFun_stdGumbel_of_centered {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℝ} {ε : ι → Ω → ℝ} (hindep : iIndepFun ε P) :
    iIndepFun (fun j ω ↦ β * ε j ω + Real.eulerMascheroniConstant) P :=
  hindep.comp (fun _ x ↦ β * x + Real.eulerMascheroniConstant) fun _ ↦ by fun_prop

private lemma sup'_add_eq_affine_stdGumbel {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    {β : ℝ} (hβ : 0 < β) (ε : ι → Ω → ℝ) (u : ι → ℝ) (ω : Ω) :
    Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω) =
      -(β⁻¹ * Real.eulerMascheroniConstant) +
        β⁻¹ * Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ (β * ε j ω + Real.eulerMascheroniConstant) + β * u j) := by
  have hmul :
      Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ (β * ε j ω + Real.eulerMascheroniConstant) + β * u j) =
        β * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω) +
          Real.eulerMascheroniConstant := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j hj ↦ ?_
      have hle := Finset.le_sup' (fun k ↦ u k + ε k ω) hj
      nlinarith
    · obtain ⟨j₀, hj₀, hj₀eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j ↦ u j + ε j ω)
      rw [hj₀eq]
      have hle := Finset.le_sup'
        (fun j ↦ (β * ε j ω + Real.eulerMascheroniConstant) + β * u j) hj₀
      nlinarith
  rw [hmul]
  field_simp [hβ.ne']
  ring

private lemma iIndepFun_eval_pi_centeredGumbel {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β) :
    iIndepFun (fun j (ε : ι → ℝ) ↦ ε j) (Measure.pi fun _ : ι ↦ centeredGumbelMeasure β) := by
  have : IsProbabilityMeasure (centeredGumbelMeasure β) :=
    isProbabilityMeasure_centeredGumbelMeasure hβ
  exact iIndepFun_pi (X := fun _ : ι ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id

private lemma hasLaw_eval_pi_centeredGumbel {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (j : ι) :
    HasLaw (fun ε : ι → ℝ ↦ ε j) (centeredGumbelMeasure β)
      (Measure.pi fun _ : ι ↦ centeredGumbelMeasure β) := by
  have : IsProbabilityMeasure (centeredGumbelMeasure β) :=
    isProbabilityMeasure_centeredGumbelMeasure hβ
  exact (measurePreserving_eval (fun _ : ι ↦ centeredGumbelMeasure β) j).hasLaw

end MNLHelpers

section TieFreeGumbel

/-- Mutually independent `centeredGumbelMeasure β` noise components (`β : ℝ`) are tie-free. -/
theorem isTieFree_of_centeredGumbelMeasure {ι Ω : Type*} [MeasurableSpace Ω] {β : ℝ}
    {ε : ι → Ω → ℝ} {P : Measure Ω} (hindep : iIndepFun ε P)
    (hlaw : ∀ j, HasLaw (ε j) (centeredGumbelMeasure β) P) :
    IsTieFree ε P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact IsTieFree.of_pairwise_indepFun_noAtoms (fun j ↦ (hlaw j).aemeasurable)
    (fun _ _ hij ↦ hindep.indepFun hij) fun j ↦ by
      rw [(hlaw j).map_eq]
      exact nullSingletonClass_centeredGumbelMeasure β

end TieFreeGumbel

section MultinomialLogit

variable {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]

/-- For i.i.d. `centeredGumbelMeasure β` shocks (`β > 0`), the realized maximum utility
`Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω)` has the shifted Gumbel law
`gumbelMeasure (β⁻¹ * Finset.univ.logSumExp (fun j ↦ β * u j) - β⁻¹ * Real.eulerMascheroniConstant)
(1 / β)`. -/
theorem hasLaw_sup'_add_of_centeredGumbelMeasure {β : ℝ} (hβ : 0 < β) {ε : ι → Ω → ℝ}
    {P : Measure Ω} (hindep : iIndepFun ε P)
    (hlaw : ∀ j, HasLaw (ε j) (centeredGumbelMeasure β) P) (u : ι → ℝ) :
    HasLaw (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω))
      (TauCeti.Probability.gumbelMeasure
        (β⁻¹ * Finset.univ.logSumExp (fun j ↦ β * u j) -
          β⁻¹ * Real.eulerMascheroniConstant) (1 / β)) P := by
  let ζ : ι → Ω → ℝ := fun j ω ↦ β * ε j ω + Real.eulerMascheroniConstant
  have hζ_indep : iIndepFun ζ P := iIndepFun_stdGumbel_of_centered hindep
  have hζ_law : ∀ j ∈ (Finset.univ : Finset ι),
      HasLaw (ζ j) (TauCeti.Probability.gumbelMeasure 0 1) P :=
    fun j _ ↦ hasLaw_stdGumbel_of_centered hβ (hlaw j)
  have hsup := hasLaw_sup'_add_gumbelMeasure (c := fun j ↦ β * u j)
    Finset.univ_nonempty hζ_indep hζ_law
  have haff := TauCeti.Probability.hasLaw_affine_gumbelMeasure (inv_pos.mpr hβ)
    (-(β⁻¹ * Real.eulerMascheroniConstant)) hsup
  have hfun : (fun ω ↦ -(β⁻¹ * Real.eulerMascheroniConstant) +
      β⁻¹ * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ζ j ω + β * u j)) =
      fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω) := by
    ext ω
    exact (sup'_add_eq_affine_stdGumbel hβ ε u ω).symm
  have hm : -(β⁻¹ * Real.eulerMascheroniConstant) +
      β⁻¹ * Real.log (∑ j ∈ (Finset.univ : Finset ι), Real.exp (β * u j)) =
      β⁻¹ * Finset.univ.logSumExp (fun j ↦ β * u j) - β⁻¹ * Real.eulerMascheroniConstant := by
    rw [Finset.logSumExp_def]
    ring
  have hs : β⁻¹ * 1 = 1 / β := by ring
  rw [hfun, hm, hs] at haff
  exact haff

/-- **Multinomial logit expected surplus formula.** For i.i.d. `centeredGumbelMeasure β` noise
(`β > 0`), `surplusFun ε P u = β⁻¹ * Finset.univ.logSumExp (fun j ↦ β * u j)`. -/
theorem surplusFun_eq_inv_mul_logSumExp {β : ℝ} (hβ : 0 < β) {ε : ι → Ω → ℝ} {P : Measure Ω}
    (hindep : iIndepFun ε P) (hlaw : ∀ j, HasLaw (ε j) (centeredGumbelMeasure β) P) (u : ι → ℝ) :
    surplusFun ε P u = β⁻¹ * Finset.univ.logSumExp (fun j ↦ β * u j) := by
  have hM := hasLaw_sup'_add_of_centeredGumbelMeasure hβ hindep hlaw u
  have hint : ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω) ∂P =
      ∫ x : ℝ, x ∂(P.map fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω)) :=
    (integral_map hM.aemeasurable aestronglyMeasurable_id).symm
  rw [surplusFun_def, hint, hM.map_eq,
    TauCeti.Probability.integral_id_gumbelMeasure (one_div_pos.mpr hβ)]
  field_simp [hβ.ne']
  ring

/-- Canonical product-measure specialization of `surplusFun_eq_inv_mul_logSumExp` on `(ι → ℝ)`
with `Measure.pi (fun _ : ι ↦ centeredGumbelMeasure β)`. -/
theorem surplusFun_pi_centeredGumbelMeasure {β : ℝ} (hβ : 0 < β) (u : ι → ℝ) :
    surplusFun (fun j (ε : ι → ℝ) ↦ ε j) (Measure.pi fun _ : ι ↦ centeredGumbelMeasure β) u =
      β⁻¹ * Finset.univ.logSumExp (fun j ↦ β * u j) :=
  surplusFun_eq_inv_mul_logSumExp hβ (iIndepFun_eval_pi_centeredGumbel hβ)
    (hasLaw_eval_pi_centeredGumbel hβ) u

/-- **Multinomial logit weak choice probability formula.** For i.i.d. `centeredGumbelMeasure β`
noise (`β > 0`), `choiceProb ε P u i = Finset.univ.softmax (fun j ↦ β * u j) i`. -/
theorem choiceProb_eq_softmax_of_centeredGumbelMeasure {β : ℝ} (hβ : 0 < β) {ε : ι → Ω → ℝ}
    {P : Measure Ω} (hindep : iIndepFun ε P) (hlaw : ∀ j, HasLaw (ε j) (centeredGumbelMeasure β) P)
    (u : ι → ℝ) (i : ι) :
    choiceProb ε P u i = Finset.univ.softmax (fun j ↦ β * u j) i := by
  let ζ : ι → Ω → ℝ := fun j ω ↦ β * ε j ω + Real.eulerMascheroniConstant
  have hζ_indep : iIndepFun ζ P := iIndepFun_stdGumbel_of_centered hindep
  have hζ_law : ∀ j ∈ (Finset.univ : Finset ι),
      HasLaw (ζ j) (TauCeti.Probability.gumbelMeasure 0 1) P :=
    fun j _ ↦ hasLaw_stdGumbel_of_centered hβ (hlaw j)
  have hset :
      {ω | u i + ε i ω = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω)} =
        {ω | ζ i ω + β * u i =
          Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun j ↦ ζ j ω + β * u j} := by
    ext ω
    simp only [mem_ofPred_eq]
    have hmul : ∀ a b : ℝ, a = b ↔
        β * a + Real.eulerMascheroniConstant = β * b + Real.eulerMascheroniConstant :=
      fun a b ↦ ⟨fun h ↦ by rw [h], fun h ↦ mul_left_cancel₀ hβ.ne' (by linarith)⟩
    have hsup : β * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω) +
          Real.eulerMascheroniConstant =
        Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun j ↦ ζ j ω + β * u j := by
      have heq := sup'_add_eq_affine_stdGumbel hβ ε u ω
      have h1 : β * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u j + ε j ω) +
          Real.eulerMascheroniConstant =
          Finset.univ.sup' Finset.univ_nonempty
            (fun j ↦ (β * ε j ω + Real.eulerMascheroniConstant) + β * u j) := by
        rw [heq]
        field_simp [hβ.ne']
        ring
      simpa only [ζ] using h1
    rw [hmul, hsup]
    have hleft : β * (u i + ε i ω) + Real.eulerMascheroniConstant = ζ i ω + β * u i := by
      dsimp only [ζ]; ring
    rw [hleft]
  rw [choiceProb_def, hset]
  exact measureReal_eq_sup'_add_of_gumbel (Finset.mem_univ i) (fun j ↦ β * u j) hζ_indep hζ_law

/-- **Multinomial logit strict choice probability formula.** For i.i.d. `centeredGumbelMeasure β`
noise (`β > 0`), `strictChoiceProb ε P u i = Finset.univ.softmax (fun j ↦ β * u j) i`. -/
theorem strictChoiceProb_eq_softmax_of_centeredGumbelMeasure {β : ℝ} (hβ : 0 < β)
    {ε : ι → Ω → ℝ} {P : Measure Ω} (hindep : iIndepFun ε P)
    (hlaw : ∀ j, HasLaw (ε j) (centeredGumbelMeasure β) P) (u : ι → ℝ) (i : ι) :
    strictChoiceProb ε P u i = Finset.univ.softmax (fun j ↦ β * u j) i := by
  rw [← choiceProb_eq_strictChoiceProb (isTieFree_of_centeredGumbelMeasure hindep hlaw) u i]
  exact choiceProb_eq_softmax_of_centeredGumbelMeasure hβ hindep hlaw u i

/-- Canonical product-measure specialization of `choiceProb_eq_softmax_of_centeredGumbelMeasure` on
`(ι → ℝ)` with `Measure.pi (fun _ : ι ↦ centeredGumbelMeasure β)`. -/
theorem choiceProb_pi_centeredGumbelMeasure {β : ℝ} (hβ : 0 < β) (u : ι → ℝ) (i : ι) :
    choiceProb (fun j (ε : ι → ℝ) ↦ ε j) (Measure.pi fun _ : ι ↦ centeredGumbelMeasure β) u i =
      Finset.univ.softmax (fun j ↦ β * u j) i :=
  choiceProb_eq_softmax_of_centeredGumbelMeasure hβ (iIndepFun_eval_pi_centeredGumbel hβ)
    (hasLaw_eval_pi_centeredGumbel hβ) u i

/-- **Fréchet derivative of the MNL log-sum-exp surplus.** For `β ≠ 0`, the Fréchet derivative of
`u ↦ β⁻¹ * Finset.univ.logSumExp (fun j ↦ β * u j)` at `u` is
`∑ j, Finset.univ.softmax (fun k ↦ β * u k) j • ContinuousLinearMap.proj j`. -/
theorem hasFDerivAt_inv_mul_logSumExp {β : ℝ} (hβ : β ≠ 0) (u : ι → ℝ) :
    HasFDerivAt (fun v : ι → ℝ ↦ β⁻¹ * Finset.univ.logSumExp (fun j ↦ β * v j))
      (∑ j : ι, Finset.univ.softmax (fun k ↦ β * u k) j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) u := by
  have hsum_pos : 0 < ∑ j : ι, Real.exp (β * u j) := Finset.sum_exp_pos Finset.univ_nonempty _
  have hterm : ∀ j : ι, HasFDerivAt (fun v : ι → ℝ ↦ Real.exp (β * v j))
      ((β * Real.exp (β * u j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) u :=
    fun j ↦ by
      have hproj : HasFDerivAt (fun v : ι → ℝ ↦ β * v j)
          (β • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) u :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).hasFDerivAt.const_smul β
      simpa only [smul_smul, mul_comm (Real.exp (β * u j)) β] using hproj.exp
  have hsum : HasFDerivAt (fun v : ι → ℝ ↦ ∑ j : ι, Real.exp (β * v j))
      (∑ j : ι, (β * Real.exp (β * u j)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) u :=
    HasFDerivAt.fun_sum fun j _ ↦ hterm j
  have hlog : HasFDerivAt (fun v : ι → ℝ ↦ Finset.univ.logSumExp (fun j ↦ β * v j))
      ((∑ j : ι, Real.exp (β * u j))⁻¹ •
        ∑ j : ι, (β * Real.exp (β * u j)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) u :=
    hsum.log hsum_pos.ne'
  have hscaled := hlog.const_mul β⁻¹
  have hderiv : β⁻¹ • ((∑ j : ι, Real.exp (β * u j))⁻¹ •
      ∑ j : ι, (β * Real.exp (β * u j)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) =
      ∑ j : ι, Finset.univ.softmax (fun k ↦ β * u k) j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j := by
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, smul_smul, Finset.softmax_apply]
    congr 1
    field_simp [hβ, hsum_pos.ne']
  rw [← hderiv]
  simpa only [Finset.logSumExp_def, smul_eq_mul] using hscaled

/-- **Partial derivative of the MNL log-sum-exp surplus.** For `β ≠ 0`, differentiating
`t ↦ β⁻¹ * Finset.univ.logSumExp (fun j ↦ β * (u + t • Pi.single i 1) j)` at `0` recovers
`Finset.univ.softmax (fun j ↦ β * u j) i`. -/
theorem hasDerivAt_inv_mul_logSumExp_single [DecidableEq ι] {β : ℝ} (hβ : β ≠ 0)
    (u : ι → ℝ) (i : ι) :
    HasDerivAt
      (fun t : ℝ ↦ β⁻¹ * Finset.univ.logSumExp
        (fun j ↦ β * (u + t • (Pi.single i (1 : ℝ) : ι → ℝ)) j))
      (Finset.univ.softmax (fun j ↦ β * u j) i) 0 := by
  let g : ℝ → ι → ℝ := fun t ↦ u + t • (Pi.single i (1 : ℝ) : ι → ℝ)
  have hg : HasDerivAt g (Pi.single i (1 : ℝ) : ι → ℝ) 0 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    have hpi : HasFDerivAt g
        (ContinuousLinearMap.pi fun j ↦
          (Pi.single i (1 : ℝ) : ι → ℝ) j • ContinuousLinearMap.id ℝ ℝ) 0 := by
      refine hasFDerivAt_pi.mpr fun j ↦ ?_
      by_cases hji : j = i
      · subst hji
        simpa only [g, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
          one_smul, id_eq] using (hasFDerivAt_id (0 : ℝ)).const_add (u j)
      · simpa only [g, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hji, smul_zero, add_zero,
          zero_smul] using hasFDerivAt_const (u j) (0 : ℝ)
    convert hpi using 1
    ext x
    simp [ContinuousLinearMap.pi_apply]
  have hg0 : g 0 = u := by simp [g]
  have hcomp := (hasFDerivAt_inv_mul_logSumExp hβ (g 0)).comp_hasDerivAt 0 hg
  have hval : (∑ j : ι, Finset.univ.softmax (fun k ↦ β * g 0 k) j •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) (Pi.single i (1 : ℝ)) =
      Finset.univ.softmax (fun j ↦ β * u j) i := by
    simp only [hg0, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      simp [Pi.single_eq_of_ne hne]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  simpa only [Function.comp_def, g, hval] using hcomp

end MultinomialLogit

/-! ### 3. Non-Vacuity and Evaluation Witnesses -/

section Witnesses

/-- Non-vacuity witness: on `Fin 2` at `β = 1` and zero utility `0`, independent
`centeredGumbelMeasure 1` noise gives expected surplus `Real.log 2` and uniform choice
probabilities `1 / 2`. -/
theorem surplusFun_pi_centeredGumbel_fin2_zero (i : Fin 2) :
    surplusFun (fun j (ε : Fin 2 → ℝ) ↦ ε j)
        (Measure.pi fun _ : Fin 2 ↦ centeredGumbelMeasure 1) 0 = Real.log 2 ∧
      choiceProb (fun j (ε : Fin 2 → ℝ) ↦ ε j)
        (Measure.pi fun _ : Fin 2 ↦ centeredGumbelMeasure 1) 0 i = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · rw [surplusFun_pi_centeredGumbelMeasure one_pos]
    simp only [Pi.zero_apply, mul_zero, Finset.logSumExp_const Finset.univ_nonempty (0 : ℝ),
      inv_one, one_mul, zero_add, Finset.card_univ, Fintype.card_fin]
    norm_num
  · rw [choiceProb_pi_centeredGumbelMeasure one_pos]
    simp only [Pi.zero_apply, mul_zero, Finset.softmax_const Finset.univ_nonempty (0 : ℝ) i,
      Finset.card_univ, Fintype.card_fin]
    norm_num

/-- Sharpness witness: on `Fin 2` at `β = 1` and `u = ![0, Real.log 2]`, independent
`centeredGumbelMeasure 1` noise yields expected surplus `Real.log 3`, `choiceProb ... u 0 = 1 / 3`,
and `choiceProb ... u 1 = 2 / 3`. -/
theorem choiceProb_pi_centeredGumbel_fin2_log_two :
    surplusFun (fun j (ε : Fin 2 → ℝ) ↦ ε j)
        (Measure.pi fun _ : Fin 2 ↦ centeredGumbelMeasure 1) ![0, Real.log 2] = Real.log 3 ∧
      choiceProb (fun j (ε : Fin 2 → ℝ) ↦ ε j)
        (Measure.pi fun _ : Fin 2 ↦ centeredGumbelMeasure 1) ![0, Real.log 2] 0 = 1 / 3 ∧
      choiceProb (fun j (ε : Fin 2 → ℝ) ↦ ε j)
        (Measure.pi fun _ : Fin 2 ↦ centeredGumbelMeasure 1) ![0, Real.log 2] 1 = 2 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [surplusFun_pi_centeredGumbelMeasure one_pos, Finset.logSumExp_def, Fin.sum_univ_two]
    simp only [one_mul, inv_one, Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · rw [choiceProb_pi_centeredGumbelMeasure one_pos, Finset.softmax_apply, Fin.sum_univ_two]
    simp only [one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · rw [choiceProb_pi_centeredGumbelMeasure one_pos, Finset.softmax_apply, Fin.sum_univ_two]
    simp only [one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num

end Witnesses

end ProbabilityTheory
