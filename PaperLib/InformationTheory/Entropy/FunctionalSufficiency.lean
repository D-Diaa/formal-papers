/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.FiniteImage

/-!
# Functional Sufficiency, Shannon Minimality, and Almost-Everywhere Equivalence

Functional $\mathcal{F}$-sufficiency via vanishing conditional Shannon entropy of finite-image
corestrictions, sufficiency and mutual information invariance of factoring statistics, Shannon
minimality of separating statistics across finite and arbitrary measurable singleton codomains,
uniqueness up to $P$-almost-everywhere equivalence, and concrete separation witnesses on
`Bool × Bool`. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `InformationTheory.IsFunctionallySufficient`: $\mathcal{F}$-sufficiency of a finite-alphabet
  statistic `S : Ω → Y` for `U : Ω → X` under `P`, defined by vanishing conditional Shannon
  entropy of `restrictToImage F ∘ U` given `S` for every `F` satisfying `ℱ`.

## Main results

- `InformationTheory.isFunctionallySufficient_def`,
  `InformationTheory.isFunctionallySufficient_iff`,
  `InformationTheory.isFunctionallySufficient_iff_ae_function`,
  `InformationTheory.isFunctionallySufficient_restrictStat_iff_ae_function`: conditional-entropy
  and $P$-almost-everywhere functional factorability characterizations of $\mathcal{F}$-sufficiency.
- `InformationTheory.isFunctionallySufficient_comp_of_factors`,
  `InformationTheory.mutualInfoRV_eq_mutualInfoRV_factor`,
  `InformationTheory.toReal_mutualInfoRV_eq_mutualInfoRV_factor`: sufficiency and mutual
  information invariance for statistics through which every $F \in \mathcal{F}$ factors.
- `InformationTheory.ae_eq_comp_of_isFunctionallySufficient`,
  `InformationTheory.mutualInfoRV_le_of_isFunctionallySufficient`,
  `InformationTheory.toReal_mutualInfoRV_le_of_isFunctionallySufficient`,
  `InformationTheory.mutualInfoRV_le_of_stat_isFunctionallySufficient`,
  `InformationTheory.toReal_mutualInfoRV_le_of_stat_isFunctionallySufficient`: Shannon minimality of
  separating statistics across finite and arbitrary measurable singleton codomains.
- `InformationTheory.exists_ae_bijection_of_mutualInfoRV_eq`: almost-everywhere mutual
  factorability, inverse relations on positive-mass atoms, and $\sigma$-algebra equivalence up to
  $P$-null sets when mutual information equality holds.
- `InformationTheory.exists_boolProd_sufficient_minimal_and_strict_gap`: witness on `Bool × Bool`
  showing that the first projection is $\mathcal{F}$-sufficient and Shannon-minimal ($\log 2$) for
  first-coordinate functionals while the identity statistic has strictly larger mutual information
  ($2 \log 2$).

## References

- P. R. Halmos and L. J. Savage, *Application of the Radon-Nikodym Theorem to the Theory of
  Sufficient Statistics*, Ann. Math. Statist. **20** (1949), no. 2, 225–241,
  `doi:10.1214/aoms/1177730032`.
- S. Kullback and R. A. Leibler, *On Information and Sufficiency*, Ann. Math. Statist. **22**
  (1951), no. 1, 79–86, `doi:10.1214/aoms/1177729694`.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, `doi:10.1002/047174882x`, ISBN 978-0-471-24195-9, Zbl 1140.94001.

## Tags

functional sufficiency, conditional entropy, mutual information, Shannon minimality,
sufficient statistic
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

section FunctionalSufficiency

/-- A statistic `S : Ω → Y` is `ℱ`-sufficient for `U : Ω → X` under `P` if for every functional
`F` in `ℱ`, the conditional Shannon entropy of `restrictToImage F ∘ U` given `S` vanishes. -/
@[expose]
def IsFunctionallySufficient {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace Y] (ℱ : (X → ℝ) → Prop) (U : Ω → X) (S : Ω → Y) (P : Measure Ω) : Prop :=
  ∀ F, ℱ F → condEntropyRVReal (fun ω ↦ restrictToImage F (U ω)) S P = 0

/-- Definitional unfolding of `IsFunctionallySufficient`. -/
theorem isFunctionallySufficient_def {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace Y] (ℱ : (X → ℝ) → Prop) (U : Ω → X) (S : Ω → Y) (P : Measure Ω) :
    IsFunctionallySufficient ℱ U S P =
      ∀ F, ℱ F → condEntropyRVReal (fun ω ↦ restrictToImage F (U ω)) S P = 0 :=
  rfl

/-- Characterization of `IsFunctionallySufficient` via vanishing conditional Shannon entropy of
finite-image restrictions. -/
@[simp, grind =]
theorem isFunctionallySufficient_iff {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace Y] (ℱ : (X → ℝ) → Prop) (U : Ω → X) (S : Ω → Y) (P : Measure Ω) :
    IsFunctionallySufficient ℱ U S P ↔
      ∀ F, ℱ F → condEntropyRVReal (fun ω ↦ restrictToImage F (U ω)) S P = 0 :=
  Iff.rfl

/-- Characterization of `IsFunctionallySufficient` in terms of `P`-almost-everywhere functional
representations `F (U ω) = g (S ω)`. -/
theorem isFunctionallySufficient_iff_ae_function {Ω X Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {ℱ : (X → ℝ) → Prop} {U : Ω → X} {S : Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hS : AEMeasurable S P) :
    IsFunctionallySufficient ℱ U S P ↔
      ∀ F, ℱ F → ∃ g : Y → ℝ, (fun ω ↦ F (U ω)) =ᵐ[P] (fun ω ↦ g (S ω)) := by
  rw [isFunctionallySufficient_iff]
  exact forall₂_congr fun F _ ↦ condEntropyRVReal_restrictToImage_eq_zero_iff F hU hS

/-- Characterization of `IsFunctionallySufficient` for the finite-image restriction of an
arbitrary-codomain statistic `s : X → Y'` in terms of `P`-almost-everywhere functional
representations `F (U ω) = g (s (U ω))`. -/
theorem isFunctionallySufficient_restrictStat_iff_ae_function {Ω X Y' : Type*}
    [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y'] [MeasurableSingletonClass Y']
    {ℱ : (X → ℝ) → Prop} {U : Ω → X} (s : X → Y') {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) :
    IsFunctionallySufficient ℱ U (restrictStat s ∘ U) P ↔
      ∀ F, ℱ F → ∃ g : Y' → ℝ, (fun ω ↦ F (U ω)) =ᵐ[P] (fun ω ↦ g (s (U ω))) := by
  have hrs : AEMeasurable (restrictStat s ∘ U) P :=
    (Measurable.of_discrete (f := restrictStat s)).comp_aemeasurable hU
  rw [isFunctionallySufficient_iff_ae_function hU hrs]
  refine forall₂_congr fun F _ ↦ ⟨?_, ?_⟩
  · rintro ⟨g₀, hg₀⟩
    have hΩ : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
    let _ : Nonempty X := ⟨U (Classical.arbitrary Ω)⟩
    refine ⟨g₀ ∘ retractStat s, ?_⟩
    filter_upwards [hg₀] with ω hω
    exact hω.trans (congrArg g₀ (congrFun (retractStat_comp_self s) (U ω)).symm)
  · rintro ⟨g, hg⟩
    exact ⟨fun y ↦ g (y : Y'), hg⟩

/-- If every functional in `ℱ` factors through `T : X → Z`, then `T ∘ U` is `ℱ`-sufficient for
`U` under `P`. -/
theorem isFunctionallySufficient_comp_of_factors {Ω X Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {ℱ : (X → ℝ) → Prop} {U : Ω → X} {T : X → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hfac : ∀ F, ℱ F → ∃ f : Z → ℝ, ∀ x, F x = f (T x)) :
    IsFunctionallySufficient ℱ U (T ∘ U) P := by
  have hTU : AEMeasurable (T ∘ U) P :=
    (Measurable.of_discrete (f := T)).comp_aemeasurable hU
  rw [isFunctionallySufficient_iff_ae_function hU hTU]
  intro F hF
  obtain ⟨f, hf⟩ := hfac F hF
  exact ⟨f, ae_of_all P fun ω ↦ hf (U ω)⟩

private lemma toReal_mutualInfoRV_comp_eq_shannonEntropyRVReal {Ω X Z : Type*} [MeasurableSpace Ω]
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {U : Ω → X} {T : X → Z} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) :
    (mutualInfoRV U (T ∘ U) P).toReal = shannonEntropyRVReal (T ∘ U) P := by
  let _ : Fintype X := Fintype.ofFinite X
  have hT : Measurable T := Measurable.of_discrete
  have hTU : AEMeasurable (T ∘ U) P := hT.comp_aemeasurable hU
  rw [mutualInfoRV_comm hU hTU, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hTU hU,
    condEntropyRVReal_comp_self hT hU, sub_zero]

/-- If every functional in `ℱ` factors through `T : X → Z`, then for every `F` in `ℱ`, the
mutual information `mutualInfoRV U (F ∘ U) P` equals `mutualInfoRV (T ∘ U) (F ∘ U) P`. -/
theorem mutualInfoRV_eq_mutualInfoRV_factor {Ω X Z : Type*} [MeasurableSpace Ω]
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {ℱ : (X → ℝ) → Prop} {U : Ω → X} {T : X → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hfac : ∀ F, ℱ F → ∃ f : Z → ℝ, ∀ x, F x = f (T x)) {F : X → ℝ} (hF : ℱ F) :
    mutualInfoRV U (F ∘ U) P = mutualInfoRV (T ∘ U) (F ∘ U) P := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Z := Fintype.ofFinite Z
  have hΩ : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  let _ : Nonempty X := ⟨U (Classical.arbitrary Ω)⟩
  obtain ⟨f, hf⟩ := hfac F hF
  have hT : Measurable T := Measurable.of_discrete
  have hTU : AEMeasurable (T ∘ U) P := hT.comp_aemeasurable hU
  have hFU : AEMeasurable (F ∘ U) P :=
    (Measurable.of_discrete (f := F)).comp_aemeasurable hU
  have hle₁ : mutualInfoRV (T ∘ U) (F ∘ U) P ≤ mutualInfoRV U (F ∘ U) P :=
    mutualInfoRV_comp_le hU hFU hT measurable_id
  have hcomp_F : (F ∘ U) = f ∘ (T ∘ U) := funext fun ω ↦ hf (U ω)
  have hfin₁ : mutualInfoRV U (F ∘ U) P ≠ ∞ := mutualInfoRV_comp_real_ne_top F U P
  have hfin₂ : mutualInfoRV (T ∘ U) (F ∘ U) P ≠ ∞ := by
    rw [hcomp_F]
    exact mutualInfoRV_comp_real_ne_top f (T ∘ U) P
  have hle₂ : mutualInfoRV U (F ∘ U) P ≤ mutualInfoRV (T ∘ U) (F ∘ U) P := by
    rw [← ENNReal.toReal_le_toReal hfin₁ hfin₂]
    have hV_eq : (fun ω ↦ restrictToImage F (U ω)) =
        (retractStat F ∘ Subtype.val) ∘ (fun ω ↦ restrictToImage f ((T ∘ U) ω)) := by
      refine funext fun ω ↦ ?_
      change restrictToImage F (U ω) = retractStat F (f (T (U ω)))
      rw [← hf (U ω)]
      exact (congrFun (retractStat_comp_self F) (U ω)).symm
    have hfTU : AEMeasurable (fun ω ↦ restrictToImage f ((T ∘ U) ω)) P :=
      (Measurable.of_discrete (f := restrictToImage f)).comp_aemeasurable hTU
    have hent_le : shannonEntropyRVReal (fun ω ↦ restrictToImage F (U ω)) P ≤
        shannonEntropyRVReal (fun ω ↦ restrictToImage f ((T ∘ U) ω)) P := by
      rw [hV_eq]
      exact shannonEntropyRVReal_comp_le hfTU Measurable.of_discrete
    have hlhs : mutualInfoRV U (F ∘ U) P = mutualInfoRV U (restrictToImage F ∘ U) P :=
      mutualInfoRV_comp_real_eq_restrictToImage F hU
    have hrhs : mutualInfoRV (T ∘ U) (F ∘ U) P =
        mutualInfoRV (T ∘ U) (restrictToImage f ∘ (T ∘ U)) P := by
      rw [hcomp_F]
      exact mutualInfoRV_comp_real_eq_restrictToImage f hTU
    rw [hlhs, hrhs, toReal_mutualInfoRV_comp_eq_shannonEntropyRVReal hU,
      toReal_mutualInfoRV_comp_eq_shannonEntropyRVReal hTU]
    exact hent_le
  exact le_antisymm hle₂ hle₁

/-- Real-valued version of `mutualInfoRV_eq_mutualInfoRV_factor`. -/
theorem toReal_mutualInfoRV_eq_mutualInfoRV_factor {Ω X Z : Type*} [MeasurableSpace Ω]
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {ℱ : (X → ℝ) → Prop} {U : Ω → X} {T : X → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hfac : ∀ F, ℱ F → ∃ f : Z → ℝ, ∀ x, F x = f (T x)) {F : X → ℝ} (hF : ℱ F) :
    (mutualInfoRV U (F ∘ U) P).toReal = (mutualInfoRV (T ∘ U) (F ∘ U) P).toReal :=
  congrArg ENNReal.toReal (mutualInfoRV_eq_mutualInfoRV_factor hU hfac hF)

end FunctionalSufficiency

section ShannonMinimality

variable {Ω X Y Y' Z ι : Type*} [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
  [MeasurableSingletonClass X]

/-- If a finite family `(Ffam i)_{i ∈ ι}` in `ℱ` determines `T : X → Z`, then for every
`ℱ`-sufficient random variable `S : Ω → Y`, `T ∘ U` agrees `P`-almost everywhere with a
deterministic function `Φ ∘ S`. -/
theorem ae_eq_comp_of_isFunctionallySufficient [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [Finite ι]
    {ℱ : (X → ℝ) → Prop} {U : Ω → X} {T : X → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (Ffam : ι → X → ℝ) (hFfam : ∀ i, ℱ (Ffam i))
    (hdet : ∀ x₁ x₂, (∀ i, Ffam i x₁ = Ffam i x₂) → T x₁ = T x₂)
    {S : Ω → Y} (hS : AEMeasurable S P) (hS_suff : IsFunctionallySufficient ℱ U S P) :
    ∃ Φ : Y → Z, (T ∘ U) =ᵐ[P] (Φ ∘ S) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hΩ : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have z₀ : Z := T (U (Classical.arbitrary Ω))
  have hg_ex : ∀ i : ι, ∃ g : Y → ℝ, (fun ω ↦ Ffam i (U ω)) =ᵐ[P] (fun ω ↦ g (S ω)) :=
    fun i ↦ (isFunctionallySufficient_iff_ae_function hU hS).1 hS_suff (Ffam i) (hFfam i)
  choose g hg using hg_ex
  have hae : ∀ᵐ ω ∂P, ∀ i : ι, Ffam i (U ω) = g i (S ω) := ae_all_iff.2 hg
  classical
  let Φ : Y → Z := fun y ↦
    if hx : ∃ x : X, ∀ i : ι, Ffam i x = g i y then T hx.choose else z₀
  refine ⟨Φ, ?_⟩
  filter_upwards [hae] with ω hω
  have hex : ∃ x : X, ∀ i : ι, Ffam i x = g i (S ω) := ⟨U ω, hω⟩
  change T (U ω) = Φ (S ω)
  dsimp only [Φ]
  rw [dite_eq_left hex]
  exact hdet (U ω) hex.choose fun i ↦ (hω i).trans (hex.choose_spec i).symm

/-- **Shannon minimality (finite codomain)**: if a finite family `(Ffam i)_{i ∈ ι}` in `ℱ`
determines `T : X → Z`, then for every `ℱ`-sufficient random variable `S : Ω → Y`,
`mutualInfoRV U (T ∘ U) P ≤ mutualInfoRV U S P`. -/
theorem mutualInfoRV_le_of_isFunctionallySufficient [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace Z] [Finite ι]
    {ℱ : (X → ℝ) → Prop} {U : Ω → X} {T : X → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (Ffam : ι → X → ℝ) (hFfam : ∀ i, ℱ (Ffam i))
    (hdet : ∀ x₁ x₂, (∀ i, Ffam i x₁ = Ffam i x₂) → T x₁ = T x₂)
    {S : Ω → Y} (hS : AEMeasurable S P) (hS_suff : IsFunctionallySufficient ℱ U S P) :
    mutualInfoRV U (T ∘ U) P ≤ mutualInfoRV U S P := by
  obtain ⟨Φ, hΦ⟩ := ae_eq_comp_of_isFunctionallySufficient hU Ffam hFfam hdet hS hS_suff
  have hjoint : (fun ω ↦ (U ω, (T ∘ U) ω)) =ᵐ[P] (fun ω ↦ (U ω, (Φ ∘ S) ω)) := by
    filter_upwards [hΦ] with ω hω
    exact Prod.ext rfl hω
  rw [mutualInfoRV_def, Measure.map_congr hjoint, ← mutualInfoRV_def]
  exact mutualInfoRV_comp_le hU hS measurable_id Measurable.of_discrete

/-- Real-valued version of `mutualInfoRV_le_of_isFunctionallySufficient`. -/
theorem toReal_mutualInfoRV_le_of_isFunctionallySufficient [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace Z] [Finite ι]
    {ℱ : (X → ℝ) → Prop} {U : Ω → X} {T : X → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (Ffam : ι → X → ℝ) (hFfam : ∀ i, ℱ (Ffam i))
    (hdet : ∀ x₁ x₂, (∀ i, Ffam i x₁ = Ffam i x₂) → T x₁ = T x₂)
    {S : Ω → Y} (hS : AEMeasurable S P) (hS_suff : IsFunctionallySufficient ℱ U S P) :
    (mutualInfoRV U (T ∘ U) P).toReal ≤ (mutualInfoRV U S P).toReal :=
  ENNReal.toReal_mono (mutualInfoRV_ne_top_of_fintype U S P)
    (mutualInfoRV_le_of_isFunctionallySufficient hU Ffam hFfam hdet hS hS_suff)

/-- **Shannon minimality (arbitrary measurable singleton codomain)**: if a finite family
`(Ffam i)_{i ∈ ι}` in `ℱ` determines `T : X → Z`, and `s : X → Y'` is any statistic into a
measurable singleton space `Y'` whose finite-image restriction `restrictStat s ∘ U` is
`ℱ`-sufficient, then `mutualInfoRV U (T ∘ U) P ≤ mutualInfoRV U (s ∘ U) P`. -/
theorem mutualInfoRV_le_of_stat_isFunctionallySufficient [MeasurableSpace Y']
    [MeasurableSingletonClass Y'] [MeasurableSpace Z] [Finite ι]
    {ℱ : (X → ℝ) → Prop} {U : Ω → X} {T : X → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (Ffam : ι → X → ℝ) (hFfam : ∀ i, ℱ (Ffam i))
    (hdet : ∀ x₁ x₂, (∀ i, Ffam i x₁ = Ffam i x₂) → T x₁ = T x₂)
    (s : X → Y') (hs_suff : IsFunctionallySufficient ℱ U (restrictStat s ∘ U) P) :
    mutualInfoRV U (T ∘ U) P ≤ mutualInfoRV U (s ∘ U) P := by
  have hrs : AEMeasurable (restrictStat s ∘ U) P :=
    (Measurable.of_discrete (f := restrictStat s)).comp_aemeasurable hU
  rw [mutualInfoRV_comp_eq_restrictStat s hU]
  exact mutualInfoRV_le_of_isFunctionallySufficient hU Ffam hFfam hdet hrs hs_suff

/-- Real-valued version of `mutualInfoRV_le_of_stat_isFunctionallySufficient`. -/
theorem toReal_mutualInfoRV_le_of_stat_isFunctionallySufficient [MeasurableSpace Y']
    [MeasurableSingletonClass Y'] [MeasurableSpace Z] [Finite ι]
    {ℱ : (X → ℝ) → Prop} {U : Ω → X} {T : X → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (Ffam : ι → X → ℝ) (hFfam : ∀ i, ℱ (Ffam i))
    (hdet : ∀ x₁ x₂, (∀ i, Ffam i x₁ = Ffam i x₂) → T x₁ = T x₂)
    (s : X → Y') (hs_suff : IsFunctionallySufficient ℱ U (restrictStat s ∘ U) P) :
    (mutualInfoRV U (T ∘ U) P).toReal ≤ (mutualInfoRV U (s ∘ U) P).toReal :=
  ENNReal.toReal_mono (mutualInfoRV_comp_ne_top s U P)
    (mutualInfoRV_le_of_stat_isFunctionallySufficient hU Ffam hFfam hdet s hs_suff)

end ShannonMinimality

section EquivalenceUniqueness

private lemma eq_of_ae_eq_comp_of_measure_preimage_ne_zero {Ω α β : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A : Ω → α} {B : Ω → β} {φ : α → β} {ψ : β → α}
    (hAB : B =ᵐ[P] (φ ∘ A)) (hBA : A =ᵐ[P] (ψ ∘ B)) {a : α}
    (ha : P (A ⁻¹' {a}) ≠ 0) : ψ (φ a) = a := by
  by_contra hne
  have hsub : A ⁻¹' {a} ⊆ {ω | B ω ≠ φ (A ω)} ∪ {ω | A ω ≠ ψ (B ω)} := by
    intro ω hω
    by_cases h1 : B ω = φ (A ω)
    · right
      intro h2
      apply hne
      have hωa : A ω = a := hω
      calc ψ (φ a)
          = ψ (φ (A ω)) := by rw [hωa]
        _ = ψ (B ω) := by rw [h1]
        _ = A ω := h2.symm
        _ = a := hωa
    · exact Or.inl h1
  exact ha (measure_mono_null hsub (measure_union_null (ae_iff.1 hAB) (ae_iff.1 hBA)))

private lemma symmDiff_preimage_comp_ae_eq_zero {Ω α β : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A : Ω → α} {B : Ω → β} {φ : α → β}
    (hBA : B =ᵐ[P] (φ ∘ A)) (S : Set β) :
    P (symmDiff (B ⁻¹' S) (A ⁻¹' (φ ⁻¹' S))) = 0 := by
  have hsub : symmDiff (B ⁻¹' S) (A ⁻¹' (φ ⁻¹' S)) ⊆ {ω | B ω ≠ φ (A ω)} := by
    intro ω hω hEq
    rcases Set.mem_symmDiff.1 hω with ⟨hL, hR⟩ | ⟨hR, hL⟩
    · exact hR (by simpa only [Set.mem_preimage, hEq] using hL)
    · exact hL (by simpa only [Set.mem_preimage, hEq] using hR)
  exact measure_mono_null hsub (ae_iff.1 hBA)

/-- **Uniqueness up to `P`-a.e. equivalence**: if `s ∘ U : Ω → Y'` is an `ℱ`-sufficient statistic
into an arbitrary measurable singleton space `Y'` attaining the same mutual information with `U` as
`T ∘ U` (where `T` is determined by a finite family in `ℱ`), then `s ∘ U` and `T ∘ U` are
`P`-almost everywhere deterministic functions of each other, act as pointwise inverses on atoms
of positive `P`-measure, and generate the same measurable events up to `P`-null sets. -/
theorem exists_ae_bijection_of_mutualInfoRV_eq {Ω X Y' Z ι : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y'] [MeasurableSingletonClass Y']
    [Finite Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [Finite ι] {ℱ : (X → ℝ) → Prop} {U : Ω → X} {T : X → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (Ffam : ι → X → ℝ) (hFfam : ∀ i, ℱ (Ffam i))
    (hdet : ∀ x₁ x₂, (∀ i, Ffam i x₁ = Ffam i x₂) → T x₁ = T x₂)
    (s : X → Y') (hs_suff : IsFunctionallySufficient ℱ U (restrictStat s ∘ U) P)
    (hmi : mutualInfoRV U (s ∘ U) P = mutualInfoRV U (T ∘ U) P) :
    ∃ (Φ : Y' → Z) (Ψ : Z → Y'),
      (T ∘ U) =ᵐ[P] (Φ ∘ (s ∘ U)) ∧
      (s ∘ U) =ᵐ[P] (Ψ ∘ T ∘ U) ∧
      (∀ y, P ((s ∘ U) ⁻¹' {y}) ≠ 0 → Ψ (Φ y) = y) ∧
      (∀ z, P ((T ∘ U) ⁻¹' {z}) ≠ 0 → Φ (Ψ z) = z) ∧
      (∀ B : Set Y', MeasurableSet B →
        ∃ C : Set Z, MeasurableSet C ∧
          P (symmDiff ((s ∘ U) ⁻¹' B) ((T ∘ U) ⁻¹' C)) = 0) ∧
      (∀ C : Set Z, MeasurableSet C →
        ∃ B : Set Y', MeasurableSet B ∧
          P (symmDiff ((T ∘ U) ⁻¹' C) ((s ∘ U) ⁻¹' B)) = 0) := by
  let _ : Fintype Z := Fintype.ofFinite Z
  have hΩ : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  let _ : Nonempty X := ⟨U (Classical.arbitrary Ω)⟩
  set S₀ : Ω → StatImage s := restrictStat s ∘ U
  have hS₀ : AEMeasurable S₀ P :=
    (Measurable.of_discrete (f := restrictStat s)).comp_aemeasurable hU
  have hTU : AEMeasurable (T ∘ U) P :=
    (Measurable.of_discrete (f := T)).comp_aemeasurable hU
  -- Step 1: Factor `T ∘ U` through `s ∘ U` via Shannon minimality and `retractStat`.
  obtain ⟨Φ₀, hΦ₀⟩ :=
    ae_eq_comp_of_isFunctionallySufficient hU Ffam hFfam hdet hS₀ hs_suff
  let Φ : Y' → Z := Φ₀ ∘ retractStat s
  have hΦ_meas : Measurable Φ := Measurable.of_discrete.comp (measurable_retractStat s)
  have hΦ_eq : (T ∘ U) =ᵐ[P] (Φ ∘ (s ∘ U)) := by
    filter_upwards [hΦ₀] with ω hω
    exact hω.trans (congrArg Φ₀ (congrFun (retractStat_comp_self s) (U ω)).symm)
  -- Step 2: Deduce `H(S₀ | T ∘ U) = 0` from mutual-information equality to factor `s ∘ U`.
  have hΦ₀_meas : Measurable Φ₀ := Measurable.of_discrete
  have hprod_eq : (fun ω ↦ (S₀ ω, (T ∘ U) ω)) =ᵐ[P] (fun ω ↦ (S₀ ω, (Φ₀ ∘ S₀) ω)) := by
    filter_upwards [hΦ₀] with ω hω
    exact Prod.ext rfl hω
  have hcond_eq : condEntropyRVReal S₀ (T ∘ U) P = condEntropyRVReal S₀ (Φ₀ ∘ S₀) P := by
    rw [condEntropyRVReal_def, Measure.map_congr hprod_eq, ← condEntropyRVReal_def]
  have hent_eq : shannonEntropyRVReal (T ∘ U) P = shannonEntropyRVReal (Φ₀ ∘ S₀) P := by
    rw [shannonEntropyRVReal_def, Measure.map_congr hΦ₀, ← shannonEntropyRVReal_def]
  have hchain : shannonEntropyRVReal S₀ P =
      shannonEntropyRVReal (T ∘ U) P + condEntropyRVReal S₀ (T ∘ U) P := by
    have h1 := shannonEntropyRVReal_prod_eq_right hS₀ (hΦ₀_meas.comp_aemeasurable hS₀)
    have h2 := shannonEntropyRVReal_prod_eq_left hS₀ (hΦ₀_meas.comp_aemeasurable hS₀)
    rw [condEntropyRVReal_comp_self hΦ₀_meas hS₀, add_zero] at h2
    linarith [h1, h2, hcond_eq, hent_eq]
  have hmi_real : (mutualInfoRV U (s ∘ U) P).toReal = (mutualInfoRV U (T ∘ U) P).toReal :=
    congrArg ENNReal.toReal hmi
  rw [mutualInfoRV_comp_eq_restrictStat s hU] at hmi_real
  change (mutualInfoRV U (restrictStat s ∘ U) P).toReal =
    (mutualInfoRV U (T ∘ U) P).toReal at hmi_real
  rw [toReal_mutualInfoRV_comp_eq_shannonEntropyRVReal hU,
    toReal_mutualInfoRV_comp_eq_shannonEntropyRVReal hU] at hmi_real
  have hcond₀ : condEntropyRVReal S₀ (T ∘ U) P = 0 := by linarith
  obtain ⟨Ψ₀, hΨ₀⟩ := (condEntropyRVReal_eq_zero_iff_ae_eq hS₀ hTU).1 hcond₀
  let Ψ : Z → Y' := Subtype.val ∘ Ψ₀
  have hΨ_eq : (s ∘ U) =ᵐ[P] (Ψ ∘ T ∘ U) := by
    filter_upwards [hΨ₀] with ω hω
    exact congrArg Subtype.val hω
  -- Step 3: Derive inverse relations on positive-mass atoms and `σ`-algebra equivalence.
  refine ⟨Φ, Ψ, hΦ_eq, hΨ_eq, ?_, ?_, ?_, ?_⟩
  · exact fun _ hy ↦ eq_of_ae_eq_comp_of_measure_preimage_ne_zero hΦ_eq hΨ_eq hy
  · exact fun _ hz ↦ eq_of_ae_eq_comp_of_measure_preimage_ne_zero hΨ_eq hΦ_eq hz
  · exact fun B _ ↦ ⟨Ψ ⁻¹' B, MeasurableSet.of_discrete, symmDiff_preimage_comp_ae_eq_zero hΨ_eq B⟩
  · exact fun C hC ↦ ⟨Φ ⁻¹' C, hC.preimage hΦ_meas, symmDiff_preimage_comp_ae_eq_zero hΦ_eq C⟩

end EquivalenceUniqueness

section Witnesses

/-- Concrete witness on `Bool × Bool` under the uniform product distribution: for the class `ℱ`
of functionals depending only on the first coordinate, `Prod.fst` is `ℱ`-sufficient and
Shannon-minimal with mutual information `log 2`, whereas `(Prod.fst, Prod.snd)` is also
`ℱ`-sufficient with strictly larger mutual information `2 * log 2`. -/
theorem exists_boolProd_sufficient_minimal_and_strict_gap :
    ∃ (P : Measure (Bool × Bool)) (ℱ : ((Bool × Bool) → ℝ) → Prop),
      IsProbabilityMeasure P ∧
      IsFunctionallySufficient ℱ id Prod.fst P ∧
      IsFunctionallySufficient ℱ id (fun x ↦ (x.1, x.2)) P ∧
      (∀ {Y : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
        (S : Bool × Bool → Y), AEMeasurable S P → IsFunctionallySufficient ℱ id S P →
        mutualInfoRV id Prod.fst P ≤ mutualInfoRV id S P) ∧
      mutualInfoRV id Prod.fst P = ENNReal.ofReal (Real.log 2) ∧
      mutualInfoRV id (fun x ↦ (x.1, x.2)) P = ENNReal.ofReal (2 * Real.log 2) ∧
      mutualInfoRV id Prod.fst P < mutualInfoRV id (fun x ↦ (x.1, x.2)) P := by
  let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  let ℱ : ((Bool × Bool) → ℝ) → Prop := fun F ↦ ∃ f : Bool → ℝ, ∀ x, F x = f x.1
  let F₀ : (Bool × Bool) → ℝ := fun x ↦ if x.1 then 1 else 0
  have hF₀ : ℱ F₀ := ⟨fun b ↦ if b then 1 else 0, fun _ ↦ rfl⟩
  have hdet : ∀ x₁ x₂ : Bool × Bool, (∀ _ : Unit, F₀ x₁ = F₀ x₂) → x₁.1 = x₂.1 := by
    rintro ⟨b₁, _⟩ ⟨b₂, _⟩ h
    have h0 := h ()
    cases b₁ <;> cases b₂ <;> simp_all [F₀]
  have hfst_suff : IsFunctionallySufficient ℱ id Prod.fst P :=
    isFunctionallySufficient_comp_of_factors measurable_id.aemeasurable fun F hF ↦ hF
  have hid_suff : IsFunctionallySufficient ℱ id (fun x : Bool × Bool ↦ (x.1, x.2)) P :=
    isFunctionallySufficient_comp_of_factors (T := fun x : Bool × Bool ↦ (x.1, x.2))
      measurable_id.aemeasurable fun F _ ↦ ⟨F, fun ⟨_, _⟩ ↦ rfl⟩
  have hmin : ∀ {Y : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
      (S : Bool × Bool → Y), AEMeasurable S P → IsFunctionallySufficient ℱ id S P →
      mutualInfoRV id Prod.fst P ≤ mutualInfoRV id S P :=
    fun S hS hS_suff ↦
      mutualInfoRV_le_of_isFunctionallySufficient measurable_id.aemeasurable
        (fun _ : Unit ↦ F₀) (fun _ ↦ hF₀) hdet hS hS_suff
  have hent_unif : shannonEntropyReal uniformBoolMeasure = Real.log 2 := by
    rw [shannonEntropyReal_def, Fintype.sum_bool]
    have hreal : ∀ b : Bool, uniformBoolMeasure.real {b} = (2 : ℝ)⁻¹ := fun b ↦ by
      rw [Measure.real, uniformBoolMeasure_singleton]
      norm_num
    rw [hreal false, hreal true, Real.negMulLog, Real.log_inv]
    ring
  have hfst_map : P.map Prod.fst = uniformBoolMeasure := by
    dsimp only [P]
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd_P : P.snd = uniformBoolMeasure := by
    dsimp only [P]
    rw [Measure.snd_prod]
  have hmi_fst : mutualInfoRV id Prod.fst P = ENNReal.ofReal (Real.log 2) := by
    have hne : mutualInfoRV id Prod.fst P ≠ ∞ :=
      mutualInfoRV_ne_top_of_fintype id Prod.fst P
    rw [← ENNReal.ofReal_toReal hne,
      show mutualInfoRV id Prod.fst P = mutualInfoRV id (Prod.fst ∘ id) P from rfl,
      toReal_mutualInfoRV_comp_eq_shannonEntropyRVReal measurable_id.aemeasurable,
      shannonEntropyRVReal_def, show P.map (Prod.fst ∘ id) = P.map Prod.fst from rfl,
      hfst_map, hent_unif]
  have hmi_id : mutualInfoRV id (fun x : Bool × Bool ↦ (x.1, x.2)) P =
      ENNReal.ofReal (2 * Real.log 2) := by
    have hne : mutualInfoRV id (fun x : Bool × Bool ↦ (x.1, x.2)) P ≠ ∞ :=
      mutualInfoRV_ne_top_of_fintype id (fun x : Bool × Bool ↦ (x.1, x.2)) P
    have hjoint : shannonEntropyReal P = 2 * Real.log 2 := by
      rw [shannonEntropyReal_eq_snd_add_condEntropyReal P, condEntropyReal_prod,
        hsnd_P, hent_unif, two_mul]
    rw [← ENNReal.ofReal_toReal hne,
      show mutualInfoRV id (fun x : Bool × Bool ↦ (x.1, x.2)) P =
        mutualInfoRV id ((fun x : Bool × Bool ↦ (x.1, x.2)) ∘ id) P from rfl,
      toReal_mutualInfoRV_comp_eq_shannonEntropyRVReal (T := fun x : Bool × Bool ↦ (x.1, x.2))
        measurable_id.aemeasurable,
      shannonEntropyRVReal_def,
      show P.map ((fun x : Bool × Bool ↦ (x.1, x.2)) ∘ id) = P from Measure.map_id,
      hjoint]
  have hlt :
      mutualInfoRV id Prod.fst P < mutualInfoRV id (fun x : Bool × Bool ↦ (x.1, x.2)) P := by
    rw [hmi_fst, hmi_id,
      ENNReal.ofReal_lt_ofReal_iff (mul_pos zero_lt_two (Real.log_pos one_lt_two))]
    linarith [Real.log_pos one_lt_two]
  exact ⟨P, ℱ, inferInstance, hfst_suff, hid_suff, hmin, hmi_fst, hmi_id, hlt⟩

end Witnesses

end InformationTheory

end
