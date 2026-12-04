module

public import PaperLib.GroupTheory.Amenable.CoSpectralRadius
public import Mathlib.Dynamics.Ergodic.Action.Basic

import Mathlib.Probability.ProductMeasure

/-!
# Chabauty Topology, Invariant Random Subgroups, and Stabilizer Realization

This module equips the space `Subgroup G` of subgroups of a discrete group `G` with the Chabauty
topology and measurable structure (induced from the indicator embedding into `G → Bool`, scoped
under `Chabauty`), develops invariant random subgroups (IRSs), ergodic IRSs, and co-amenable IRSs
under the conjugation action of `ConjAct G`, establishes measurability and equivariance of
stabilizer maps, proves the Abert–Glasner–Virag stabilizer realization theorem for countable
groups, and establishes Chabauty lower semicontinuity, Borel measurability, and ergodic constancy
of the co-spectral radius `Subgroup.coSpectralRadius` together with Borel measurability of
`Subgroup.IsCoamenable`.

## Main declarations

- `Subgroup.indicatorBool`, `Subgroup.indicatorBool_def`, `Subgroup.indicatorBool_apply`,
  `Subgroup.indicatorBool_injective`, `Subgroup.isClosed_range_indicatorBool`: indicator embedding
  of `Subgroup G` into `G → Bool` with closed range.
- `Subgroup.instTopologicalSpace`, `Subgroup.instMeasurableSpace`,
  `Subgroup.isClosedEmbedding_indicatorBool`, `Subgroup.instCompactSpace`, `Subgroup.instT2Space`,
  `Subgroup.instSecondCountableTopology`, `Subgroup.instPolishSpace`, `Subgroup.instBorelSpace`,
  `Subgroup.instStandardBorelSpace`: scoped `Chabauty` topological and Borel structures on
  `Subgroup G`, making `Subgroup G` compact Hausdorff for all groups and Polish and standard Borel
  for countable groups.
- `Subgroup.isClopen_mem`, `Subgroup.isClopen_agree_finset`, `Subgroup.tendsto_chabauty_iff`,
  `Subgroup.measurableSet_mem`, `Subgroup.continuous_inf`, `Subgroup.measurable_inf`,
  `Subgroup.instContinuousConstSMulConjAct`, `Subgroup.instMeasurableConstSMulConjAct`: basic
  clopen/measurable cylinders, pointwise membership characterization of Chabauty convergence, and
  continuity and measurability of subgroup intersection and conjugation.
- `MulAction.stabilizer_smul_eq_conj`, `MulAction.measurable_stabilizer`: equivariance and
  measurability of the stabilizer map `x ↦ MulAction.stabilizer G x`.
- `Subgroup.IsInvariantRandomSubgroup`, `Subgroup.isInvariantRandomSubgroup_def`,
  `Subgroup.isInvariantRandomSubgroup_iff`, `Subgroup.IsErgodicIRS`, `Subgroup.isErgodicIRS_def`,
  `Subgroup.isErgodicIRS_iff`, `Subgroup.IsErgodicIRS.toIsInvariantRandomSubgroup`: invariant
  random subgroups and ergodic IRSs.
- `Subgroup.isErgodicIRS_dirac_of_normal`, `Subgroup.isInvariantRandomSubgroup_dirac_of_normal`,
  `Subgroup.isInvariantRandomSubgroup_map_inf`, `Subgroup.isInvariantRandomSubgroup_map_stabilizer`,
  `Subgroup.isErgodicIRS_map_stabilizer`: standard constructions of IRSs from normal subgroups,
  independent intersections, and stabilizer pushforwards of probability-measure-preserving actions.
- `Subgroup.isErgodicIRS_dirac_bot_perm_fin_three`,
  `Subgroup.not_isInvariantRandomSubgroup_dirac_swap_perm_fin_three`,
  `Subgroup.not_isErgodicIRS_half_bot_add_top_perm_fin_three`: nontrivial positive and negative
  witnesses on `Equiv.Perm (Fin 3)` for `IsInvariantRandomSubgroup` and `IsErgodicIRS`.
- `Subgroup.exists_pmp_realization_of_isInvariantRandomSubgroup`: the Abert–Glasner–Virag
  stabilizer realization theorem showing that every IRS of a countable group is the stabilizer
  distribution of a Borel probability-measure-preserving action on a standard Borel space.
- `Subgroup.lowerSemicontinuous_coSpectralRadius`, `Subgroup.measurable_coSpectralRadius`,
  `Subgroup.measurableSet_isCoamenable`, `Subgroup.coSpectralRadius_conjAct_smul`: Chabauty lower
  semicontinuity and Borel measurability of `Subgroup.coSpectralRadius`, Borel measurability of
  `{H : Subgroup G | H.IsCoamenable}` for countable groups, and `ConjAct G`-invariance of
  `Subgroup.coSpectralRadius`.
- `Subgroup.IsCoamenableIRS`, `Subgroup.isCoamenableIRS_def`, `Subgroup.isCoamenableIRS_iff`,
  `Subgroup.isCoamenableIRS_iff_measure_eq_one`, `Subgroup.isCoamenableIRS_dirac_of_normal_iff`,
  `Subgroup.isCoamenableIRS_dirac_top`, `Subgroup.isCoamenableIRS_dirac_top_freeGroup_fin_two`,
  `Subgroup.isCoamenableIRS_dirac_freeGroupParitySubgroup`,
  `Subgroup.not_isCoamenableIRS_dirac_bot_freeGroup_fin_two`,
  `Subgroup.exists_ae_eq_const_coSpectralRadius_of_isErgodicIRS`: co-amenable IRSs, nontrivial
  positive and negative witnesses on `FreeGroup (Fin 2)`, and almost-sure constancy of
  `Subgroup.coSpectralRadius` for ergodic IRSs of countable groups.

- Following C. Chabauty, *Limite d'ensembles et géométrie des nombres*, Bull. Soc. Math. France 78
  (1950),
  143–151, and M. Abért, Y. Glasner, and B. Virág, *Kesten's theorem for invariant random
  subgroups*, Duke Math. J. 163 (2014), 465–488.
-/

@[expose] public section

universe u

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

/-! ### Chabauty topology and Borel structure on `Subgroup G` -/

namespace Subgroup

section IndicatorBool

variable {G : Type*} [Group G]

/-- Classical Boolean indicator function of a subgroup `H : Subgroup G`, sending `g` to `true`
iff `g ∈ H`. -/
noncomputable def indicatorBool (H : Subgroup G) : G → Bool :=
  fun g ↦ @decide (g ∈ H) (Classical.propDecidable _)

/-- Definitional unfolding of `Subgroup.indicatorBool`. -/
theorem indicatorBool_def (H : Subgroup G) :
    indicatorBool H = fun g ↦ @decide (g ∈ H) (Classical.propDecidable _) :=
  rfl

@[simp, grind =]
theorem indicatorBool_apply (H : Subgroup G) (g : G) :
    indicatorBool H g = @decide (g ∈ H) (Classical.propDecidable _) :=
  rfl

/-- `Subgroup.indicatorBool` is injective: distinct subgroups have distinct indicator functions. -/
theorem indicatorBool_injective : Injective (indicatorBool (G := G)) := by
  intro H₁ H₂ h
  ext g
  have hg := congr_fun h g
  simpa only [indicatorBool_apply, decide_eq_decide] using hg

/-- The image of `Subgroup.indicatorBool : Subgroup G → (G → Bool)` is closed in the product
topology on `G → Bool`. -/
theorem isClosed_range_indicatorBool : IsClosed (range (indicatorBool (G := G))) := by
  have hrange :
      range (indicatorBool (G := G)) =
        {f : G → Bool | f 1 = true} ∩
          (⋂ (a : G) (b : G), {f : G → Bool | f a = false ∨ f b = false ∨ f (a * b) = true}) ∩
          (⋂ (a : G), {f : G → Bool | f a = false ∨ f a⁻¹ = true}) := by
    ext f
    simp only [mem_range, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨H, rfl⟩
      refine ⟨⟨by simp, fun a b ↦ ?_⟩, fun a ↦ ?_⟩
      · by_cases ha : a ∈ H
        · by_cases hb : b ∈ H
          · exact Or.inr (Or.inr (by simp [H.mul_mem ha hb]))
          · exact Or.inr (Or.inl (by simp [hb]))
        · exact Or.inl (by simp [ha])
      · by_cases ha : a ∈ H
        · exact Or.inr (by simp [H.inv_mem ha])
        · exact Or.inl (by simp [ha])
    · rintro ⟨⟨h1, hmul⟩, hinv⟩
      refine ⟨{
        carrier := {g : G | f g = true}
        one_mem' := h1
        mul_mem' := fun {a b} ha hb ↦ by
          rcases hmul a b with hfa | hfb | hfab
          · rw [ha] at hfa; exact Bool.noConfusion hfa
          · rw [hb] at hfb; exact Bool.noConfusion hfb
          · exact hfab
        inv_mem' := fun {a} ha ↦ by
          rcases hinv a with hfa | hfai
          · rw [ha] at hfa; exact Bool.noConfusion hfa
          · exact hfai
      }, ?_⟩
      ext g
      change @decide (f g = true) (Classical.propDecidable _) = f g
      cases hfg : f g <;> simp
  rw [hrange]
  have hclosed_eq : ∀ (g : G) (b : Bool), IsClosed {f : G → Bool | f g = b} := fun g b ↦
    isClosed_eq (continuous_apply g) continuous_const
  refine ((hclosed_eq 1 true).inter ?_).inter ?_
  · refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_
    change IsClosed ({f : G → Bool | f a = false} ∪
      ({f : G → Bool | f b = false} ∪ {f : G → Bool | f (a * b) = true}))
    exact (hclosed_eq a false).union ((hclosed_eq b false).union (hclosed_eq (a * b) true))
  · refine isClosed_iInter fun a ↦ ?_
    change IsClosed ({f : G → Bool | f a = false} ∪ {f : G → Bool | f a⁻¹ = true})
    exact (hclosed_eq a false).union (hclosed_eq a⁻¹ true)

/-- The Chabauty topology on `Subgroup G`, induced by `Subgroup.indicatorBool : Subgroup G →
(G → Bool)` with the product topology on discrete `Bool` (scoped under `Chabauty`). -/
@[instance_reducible]
noncomputable def instTopologicalSpace : TopologicalSpace (Subgroup G) :=
  TopologicalSpace.induced Subgroup.indicatorBool inferInstance

scoped[Chabauty] attribute [instance] Subgroup.instTopologicalSpace

/-- The Chabauty measurable structure on `Subgroup G`, induced by
`Subgroup.indicatorBool : Subgroup G → (G → Bool)` (scoped under `Chabauty`). -/
@[instance_reducible]
noncomputable def instMeasurableSpace : MeasurableSpace (Subgroup G) :=
  MeasurableSpace.comap Subgroup.indicatorBool inferInstance

scoped[Chabauty] attribute [instance] Subgroup.instMeasurableSpace

scoped[Chabauty] attribute [instance] Subgroup.pointwiseMulAction

end IndicatorBool

section ChabautyTopology

open scoped Chabauty

variable {G : Type*} [Group G]

/-- `Subgroup.indicatorBool` is a closed embedding of `Subgroup G` (with the Chabauty topology)
into `G → Bool`. -/
theorem isClosedEmbedding_indicatorBool : IsClosedEmbedding (indicatorBool (G := G)) :=
  ⟨⟨⟨rfl⟩, indicatorBool_injective⟩, isClosed_range_indicatorBool⟩

/-- `Subgroup G` equipped with the Chabauty topology is compact (scoped under `Chabauty`). -/
theorem instCompactSpace : CompactSpace (Subgroup G) :=
  ⟨by
    rw [← preimage_univ (f := indicatorBool (G := G))]
    exact isClosedEmbedding_indicatorBool.isCompact_preimage isCompact_univ⟩

scoped[Chabauty] attribute [instance] Subgroup.instCompactSpace

/-- `Subgroup G` equipped with the Chabauty topology is Hausdorff (scoped under `Chabauty`). -/
theorem instT2Space : T2Space (Subgroup G) :=
  isClosedEmbedding_indicatorBool.isEmbedding.t2Space

scoped[Chabauty] attribute [instance] Subgroup.instT2Space

/-- For a countable group `G`, `Subgroup G` with the Chabauty topology is second-countable
(scoped under `Chabauty`). -/
theorem instSecondCountableTopology [Countable G] :
    SecondCountableTopology (Subgroup G) :=
  isClosedEmbedding_indicatorBool.isEmbedding.secondCountableTopology

scoped[Chabauty] attribute [instance] Subgroup.instSecondCountableTopology

/-- For a countable group `G`, `Subgroup G` with the Chabauty topology is a Polish space
(scoped under `Chabauty`). -/
theorem instPolishSpace [Countable G] : PolishSpace (Subgroup G) := by
  have hcm : TopologicalSpace.IsCompletelyMetrizableSpace (Subgroup G) :=
    isClosedEmbedding_indicatorBool.IsCompletelyMetrizableSpace
  exact ⟨⟩

scoped[Chabauty] attribute [instance] Subgroup.instPolishSpace

/-- For a countable group `G`, the Chabauty measurable space on `Subgroup G` coincides with the
Borel σ-algebra of the Chabauty topology (scoped under `Chabauty`). -/
theorem instBorelSpace [Countable G] : BorelSpace (Subgroup G) :=
  ⟨by
    change MeasurableSpace.comap (indicatorBool (G := G)) inferInstance =
      @borel (Subgroup G) (TopologicalSpace.induced (indicatorBool (G := G)) inferInstance)
    rw [BorelSpace.measurable_eq (α := G → Bool), ← borel_comap]⟩

scoped[Chabauty] attribute [instance] Subgroup.instBorelSpace

/-- For a countable group `G`, `Subgroup G` with the Chabauty measurable structure is a standard
Borel space (scoped under `Chabauty`). -/
theorem instStandardBorelSpace [Countable G] :
    StandardBorelSpace (Subgroup G) :=
  inferInstance

scoped[Chabauty] attribute [instance] Subgroup.instStandardBorelSpace

/-- The indicator map `Subgroup.indicatorBool` is measurable with respect to the Chabauty
measurable space on `Subgroup G`. -/
theorem measurable_indicatorBool : Measurable (indicatorBool (G := G)) :=
  comap_measurable _

/-- For any `g : G`, the set of subgroups containing `g` is clopen in the Chabauty topology. -/
theorem isClopen_mem (g : G) : IsClopen {H : Subgroup G | g ∈ H} := by
  rw [show {H : Subgroup G | g ∈ H} = (fun H : Subgroup G ↦ indicatorBool H g) ⁻¹' {true} by
    ext H; simp]
  exact (isClopen_discrete ({true} : Set Bool)).preimage
    ((continuous_apply g).comp isClosedEmbedding_indicatorBool.continuous)

/-- For any `g : G`, the set of subgroups containing `g` is measurable in the Chabauty measurable
space. -/
theorem measurableSet_mem (g : G) : MeasurableSet {H : Subgroup G | g ∈ H} := by
  rw [show {H : Subgroup G | g ∈ H} = (fun H : Subgroup G ↦ indicatorBool H g) ⁻¹' {true} by
    ext H; simp]
  exact (measurableSet_singleton true).preimage
    ((measurable_pi_apply g).comp measurable_indicatorBool)

private lemma measurable_of_indicatorBool {α : Type*} [MeasurableSpace α]
    {f : α → Subgroup G} (hf : ∀ g : G, Measurable (fun a ↦ indicatorBool (f a) g)) :
    Measurable f := by
  refine Measurable.of_comap_le ?_
  rw [show Subgroup.instMeasurableSpace (G := G) =
    MeasurableSpace.comap (indicatorBool (G := G)) inferInstance from rfl,
    MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp <| measurable_pi_iff.mpr hf

/-- Subgroup intersection `(H₁, H₂) ↦ H₁ ⊓ H₂` is continuous in the Chabauty topology. -/
theorem continuous_inf : Continuous (fun p : Subgroup G × Subgroup G ↦ p.1 ⊓ p.2) := by
  rw [isClosedEmbedding_indicatorBool.isInducing.continuous_iff]
  refine continuous_pi fun g ↦ ?_
  have hfun : (fun p : Subgroup G × Subgroup G ↦ indicatorBool (p.1 ⊓ p.2) g) =
      (fun b : Bool × Bool ↦ b.1 && b.2) ∘
        (fun p : Subgroup G × Subgroup G ↦ (indicatorBool p.1 g, indicatorBool p.2 g)) := by
    ext p; by_cases h1 : g ∈ p.1 <;> by_cases h2 : g ∈ p.2 <;> simp [h1, h2]
  change Continuous (fun p : Subgroup G × Subgroup G ↦ indicatorBool (p.1 ⊓ p.2) g)
  rw [hfun]
  exact continuous_of_discreteTopology.comp <|
    ((continuous_apply g).comp
        (isClosedEmbedding_indicatorBool.continuous.comp continuous_fst)).prodMk
      ((continuous_apply g).comp (isClosedEmbedding_indicatorBool.continuous.comp continuous_snd))

/-- Subgroup intersection `(H₁, H₂) ↦ H₁ ⊓ H₂` is measurable in the Chabauty measurable space. -/
theorem measurable_inf : Measurable (fun p : Subgroup G × Subgroup G ↦ p.1 ⊓ p.2) :=
  measurable_of_indicatorBool fun g ↦ by
    have hfun : (fun p : Subgroup G × Subgroup G ↦ indicatorBool (p.1 ⊓ p.2) g) =
        (fun b : Bool × Bool ↦ b.1 && b.2) ∘
          (fun p : Subgroup G × Subgroup G ↦ (indicatorBool p.1 g, indicatorBool p.2 g)) := by
      ext p; by_cases h1 : g ∈ p.1 <;> by_cases h2 : g ∈ p.2 <;> simp [h1, h2]
    rw [hfun]
    exact (measurable_of_countable _).comp <|
      ((measurable_pi_apply g).comp (measurable_indicatorBool.comp measurable_fst)).prodMk
        ((measurable_pi_apply g).comp (measurable_indicatorBool.comp measurable_snd))

/-- Conjugation by a fixed element of `ConjAct G` is continuous on `Subgroup G` in the Chabauty
topology (scoped under `Chabauty`). -/
theorem instContinuousConstSMulConjAct :
    ContinuousConstSMul (ConjAct G) (Subgroup G) where
  continuous_const_smul c := by
    rw [isClosedEmbedding_indicatorBool.isInducing.continuous_iff]
    refine continuous_pi fun g ↦ ?_
    have hfun : (fun H : Subgroup G ↦ indicatorBool (c • H) g) =
        (fun H : Subgroup G ↦ indicatorBool H (c⁻¹ • g)) := by
      ext H; simp [mem_pointwise_smul_iff_inv_smul_mem]
    change Continuous (fun H : Subgroup G ↦ indicatorBool (c • H) g)
    rw [hfun]
    exact (continuous_apply (c⁻¹ • g)).comp isClosedEmbedding_indicatorBool.continuous

scoped[Chabauty] attribute [instance] Subgroup.instContinuousConstSMulConjAct

/-- Conjugation by a fixed element of `ConjAct G` is measurable on `Subgroup G` in the Chabauty
measurable space (scoped under `Chabauty`). -/
theorem instMeasurableConstSMulConjAct :
    MeasurableConstSMul (ConjAct G) (Subgroup G) where
  measurable_const_smul c := measurable_of_indicatorBool fun g ↦ by
    have hfun : (fun H : Subgroup G ↦ indicatorBool (c • H) g) =
        (fun H : Subgroup G ↦ indicatorBool H (c⁻¹ • g)) := by
      ext H; simp [mem_pointwise_smul_iff_inv_smul_mem]
    rw [hfun]
    exact (measurable_pi_apply (c⁻¹ • g)).comp measurable_indicatorBool

scoped[Chabauty] attribute [instance] Subgroup.instMeasurableConstSMulConjAct

/-- For any subgroup `H : Subgroup G` and finite subset `W : Finset G`, the cylinder of subgroups
agreeing with `H` on `W` is clopen in the Chabauty topology. -/
theorem isClopen_agree_finset (H : Subgroup G) (W : Finset G) :
    IsClopen {K : Subgroup G | ∀ w ∈ W, w ∈ K ↔ w ∈ H} := by
  classical
  have hset : {K : Subgroup G | ∀ w ∈ W, w ∈ K ↔ w ∈ H} =
      ⋂ w ∈ W, if w ∈ H then {K : Subgroup G | w ∈ K} else {K : Subgroup G | w ∈ K}ᶜ := by
    ext K
    simp only [mem_ofPred_eq, mem_iInter]
    refine forall₂_congr fun w _ ↦ ?_
    by_cases hw : w ∈ H <;> simp [hw]
  rw [hset]
  refine isClopen_biInter_finset fun w _ ↦ ?_
  split_ifs
  · exact isClopen_mem w
  · exact (isClopen_mem w).compl

/-- Convergence in the Chabauty topology on `Subgroup G` is pointwise stabilization of membership:
`Tendsto u l (𝓝 H)` holds if and only if for every `g : G`, eventually `g ∈ u i ↔ g ∈ H` along
`l`. -/
theorem tendsto_chabauty_iff {ι : Type*} {l : Filter ι} {u : ι → Subgroup G} {H : Subgroup G} :
    Tendsto u l (𝓝 H) ↔ ∀ g : G, ∀ᶠ i in l, g ∈ u i ↔ g ∈ H := by
  rw [isClosedEmbedding_indicatorBool.tendsto_nhds_iff, tendsto_pi_nhds]
  refine forall_congr' fun g ↦ ?_
  rw [congr_fun (nhds_discrete Bool) (indicatorBool H g), tendsto_pure]
  exact eventually_congr (Eventually.of_forall fun i ↦ by
    simp only [Function.comp_apply, indicatorBool_apply, decide_eq_decide])

end ChabautyTopology

end Subgroup

/-! ### Equivariance and measurability of stabilizer maps -/

namespace MulAction

open scoped Chabauty

section Stabilizer

variable {G X : Type*} [Group G] [MulAction G X]

/-- The stabilizer map `x ↦ MulAction.stabilizer G x` is equivariant with respect to the
conjugation action of `ConjAct G` on `Subgroup G`. -/
theorem stabilizer_smul_eq_conj (g : G) (x : X) :
    MulAction.stabilizer G (g • x) = ConjAct.toConjAct g • MulAction.stabilizer G x := by
  ext h
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, mem_stabilizer_iff, mem_stabilizer_iff,
    ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul, inv_inv, mul_smul, mul_smul,
    inv_smul_eq_iff]

/-- For any measurable `G`-action on a measurable space `X` with measurable equality, the
stabilizer map `x ↦ MulAction.stabilizer G x` is measurable with respect to the Chabauty
measurable structure on `Subgroup G`. -/
theorem measurable_stabilizer [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul G X] :
    Measurable (fun x : X ↦ MulAction.stabilizer G x) :=
  Subgroup.measurable_of_indicatorBool fun g ↦ measurable_to_countable' fun b ↦ by
    cases b
    · have hpre : (fun x : X ↦ Subgroup.indicatorBool (MulAction.stabilizer G x) g) ⁻¹' {false} =
          {x : X | g • x = x}ᶜ := by ext x; simp [mem_stabilizer_iff]
      rw [hpre]
      exact (measurableSet_eq_fun (measurable_const_smul g) measurable_id).compl
    · have hpre : (fun x : X ↦ Subgroup.indicatorBool (MulAction.stabilizer G x) g) ⁻¹' {true} =
          {x : X | g • x = x} := by ext x; simp [mem_stabilizer_iff]
      rw [hpre]
      exact measurableSet_eq_fun (measurable_const_smul g) measurable_id

end Stabilizer

end MulAction

/-! ### Invariant random subgroups and ergodic IRSs -/

namespace Subgroup

open scoped Chabauty

/-- An invariant random subgroup (IRS) of a group `G` is a conjugation-invariant probability
measure on `Subgroup G` equipped with the Chabauty measurable structure. -/
class IsInvariantRandomSubgroup (G : Type*) [Group G] (μ : Measure (Subgroup G)) : Prop
    extends IsProbabilityMeasure μ, SMulInvariantMeasure (ConjAct G) (Subgroup G) μ

/-- An ergodic invariant random subgroup of a group `G` is a probability measure on `Subgroup G`
for which the conjugation action of `ConjAct G` is ergodic. -/
class IsErgodicIRS (G : Type*) [Group G] (μ : Measure (Subgroup G)) : Prop
    extends IsProbabilityMeasure μ, ErgodicSMul (ConjAct G) (Subgroup G) μ

section IRSBasic

variable {G : Type*} [Group G]

/-- Definitional characterization of `Subgroup.IsInvariantRandomSubgroup`. -/
theorem isInvariantRandomSubgroup_def {μ : Measure (Subgroup G)} :
    IsInvariantRandomSubgroup G μ ↔
      IsProbabilityMeasure μ ∧ SMulInvariantMeasure (ConjAct G) (Subgroup G) μ :=
  ⟨fun h ↦ ⟨h.toIsProbabilityMeasure, h.toSMulInvariantMeasure⟩, fun ⟨_, _⟩ ↦ ⟨⟩⟩

@[simp, grind =]
theorem isInvariantRandomSubgroup_iff {μ : Measure (Subgroup G)} :
    IsInvariantRandomSubgroup G μ ↔
      IsProbabilityMeasure μ ∧ SMulInvariantMeasure (ConjAct G) (Subgroup G) μ :=
  isInvariantRandomSubgroup_def

/-- Definitional characterization of `Subgroup.IsErgodicIRS`. -/
theorem isErgodicIRS_def {μ : Measure (Subgroup G)} :
    IsErgodicIRS G μ ↔ IsProbabilityMeasure μ ∧ ErgodicSMul (ConjAct G) (Subgroup G) μ :=
  ⟨fun h ↦ ⟨h.toIsProbabilityMeasure, h.toErgodicSMul⟩, fun ⟨_, _⟩ ↦ ⟨⟩⟩

@[simp, grind =]
theorem isErgodicIRS_iff {μ : Measure (Subgroup G)} :
    IsErgodicIRS G μ ↔ IsProbabilityMeasure μ ∧ ErgodicSMul (ConjAct G) (Subgroup G) μ :=
  isErgodicIRS_def

/-- Every ergodic IRS is an invariant random subgroup. -/
instance IsErgodicIRS.toIsInvariantRandomSubgroup {μ : Measure (Subgroup G)}
    [IsErgodicIRS G μ] : IsInvariantRandomSubgroup G μ :=
  ⟨⟩

/-- The Dirac measure at any normal subgroup is an ergodic IRS. -/
theorem isErgodicIRS_dirac_of_normal (N : Subgroup G) [hN : N.Normal] :
    IsErgodicIRS G (Measure.dirac N) := by
  have hinv : SMulInvariantMeasure (ConjAct G) (Subgroup G) (Measure.dirac N) := by
    refine ⟨fun c s hs ↦ ?_⟩
    rw [Measure.dirac_apply' N (hs.preimage (measurable_const_smul c)), Measure.dirac_apply' N hs]
    have hmem : N ∈ (c • ·) ⁻¹' s ↔ N ∈ s := by
      simp [mem_preimage, hN.conjAct c]
    by_cases hNs : N ∈ s
    · rw [Set.indicator_of_mem (hmem.mpr hNs), Set.indicator_of_mem hNs]
    · rw [Set.indicator_of_notMem (mt hmem.mp hNs), Set.indicator_of_notMem hNs]
  have herg : ErgodicSMul (ConjAct G) (Subgroup G) (Measure.dirac N) := by
    refine ⟨fun {s} hs _ ↦ ?_⟩
    rw [Filter.eventuallyEmptyOrUniv_iff]
    by_cases hNs : N ∈ s
    · refine Or.inl ?_
      rw [ae_iff, show {a : Subgroup G | a ∉ s} = sᶜ from rfl, Measure.dirac_apply' N hs.compl]
      simp [hNs]
    · refine Or.inr ?_
      rw [ae_iff, show {H : Subgroup G | ¬ H ∉ s} = s by ext H; simp, Measure.dirac_apply' N hs]
      simp [hNs]
  exact ⟨⟩

/-- The Dirac measure at any normal subgroup is an invariant random subgroup. -/
theorem isInvariantRandomSubgroup_dirac_of_normal (N : Subgroup G) [N.Normal] :
    IsInvariantRandomSubgroup G (Measure.dirac N) :=
  let _ := isErgodicIRS_dirac_of_normal N
  inferInstance

/-- The intersection of two independent invariant random subgroups is an invariant random
subgroup. -/
theorem isInvariantRandomSubgroup_map_inf (μ₁ μ₂ : Measure (Subgroup G))
    [IsInvariantRandomSubgroup G μ₁] [IsInvariantRandomSubgroup G μ₂] :
    IsInvariantRandomSubgroup G
      ((μ₁.prod μ₂).map (fun p : Subgroup G × Subgroup G ↦ p.1 ⊓ p.2)) := by
  have hprod_inv :
      SMulInvariantMeasure (ConjAct G) (Subgroup G × Subgroup G) (μ₁.prod μ₂) := by
    refine ⟨fun c S hS ↦ ?_⟩
    have hsmul_prod : Measurable (fun p : Subgroup G × Subgroup G ↦ c • p) :=
      ((measurable_const_smul c).comp measurable_fst).prodMk
        ((measurable_const_smul c).comp measurable_snd)
    rw [Measure.prod_apply (hS.preimage hsmul_prod), Measure.prod_apply hS]
    have hfiber : ∀ H₁ : Subgroup G,
        μ₂ (Prod.mk H₁ ⁻¹' ((c • ·) ⁻¹' S)) = μ₂ (Prod.mk (c • H₁) ⁻¹' S) := fun H₁ ↦ by
      have hpre : Prod.mk H₁ ⁻¹' ((c • ·) ⁻¹' S) = (c • ·) ⁻¹' (Prod.mk (c • H₁) ⁻¹' S) := rfl
      rw [hpre]
      exact SMulInvariantMeasure.measure_preimage_smul c (hS.preimage measurable_prodMk_left)
    simp_rw [hfiber]
    rw [← lintegral_map (measurable_measure_prodMk_left hS) (measurable_const_smul c),
      MeasureTheory.map_smul c μ₁]
  have hmap_inv :
      SMulInvariantMeasure (ConjAct G) (Subgroup G)
        ((μ₁.prod μ₂).map (fun p : Subgroup G × Subgroup G ↦ p.1 ⊓ p.2)) :=
    smulInvariantMeasure_map (μ₁.prod μ₂) (fun p : Subgroup G × Subgroup G ↦ p.1 ⊓ p.2)
      (fun c p ↦ (Subgroup.smul_inf c p.1 p.2).symm) measurable_inf
  exact ⟨⟩

/-- The pushforward of an invariant probability measure under the stabilizer map is an invariant
random subgroup. -/
theorem isInvariantRandomSubgroup_map_stabilizer {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    [MulAction G X] [MeasurableConstSMul G X] (ν : Measure X) [IsProbabilityMeasure ν]
    [SMulInvariantMeasure G X ν] :
    IsInvariantRandomSubgroup G (ν.map (MulAction.stabilizer G)) := by
  have hinv : SMulInvariantMeasure (ConjAct G) (Subgroup G) (ν.map (MulAction.stabilizer G)) := by
    refine ⟨fun c s hs ↦ ?_⟩
    rw [Measure.map_apply (MulAction.measurable_stabilizer (G := G) (X := X))
        (hs.preimage (measurable_const_smul c)),
      Measure.map_apply (MulAction.measurable_stabilizer (G := G) (X := X)) hs]
    have hpre : (MulAction.stabilizer G : X → Subgroup G) ⁻¹' ((c • ·) ⁻¹' s) =
        (ConjAct.ofConjAct c • ·) ⁻¹' ((MulAction.stabilizer G : X → Subgroup G) ⁻¹' s) := by
      ext x
      simp only [mem_preimage, MulAction.stabilizer_smul_eq_conj, ConjAct.toConjAct_ofConjAct]
    rw [hpre]
    exact SMulInvariantMeasure.measure_preimage_smul (ConjAct.ofConjAct c)
      (hs.preimage (MulAction.measurable_stabilizer (G := G) (X := X)))
  exact ⟨⟩

/-- The pushforward of an ergodic invariant probability measure under the stabilizer map is an
ergodic IRS. -/
theorem isErgodicIRS_map_stabilizer {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    [MulAction G X] [MeasurableConstSMul G X] (ν : Measure X) [IsProbabilityMeasure ν]
    [ErgodicSMul G X ν] :
    IsErgodicIRS G (ν.map (MulAction.stabilizer G)) := by
  have hirs : IsInvariantRandomSubgroup G (ν.map (MulAction.stabilizer G)) :=
    isInvariantRandomSubgroup_map_stabilizer ν
  have hstab_meas : Measurable (MulAction.stabilizer G : X → Subgroup G) :=
    MulAction.measurable_stabilizer
  have herg : ErgodicSMul (ConjAct G) (Subgroup G) (ν.map (MulAction.stabilizer G)) := by
    refine ⟨fun {s} hs hinv ↦ ?_⟩
    have hpre_inv : ∀ g : G,
        (g • ·) ⁻¹' ((MulAction.stabilizer G : X → Subgroup G) ⁻¹' s) =ᵐ[ν]
          (MulAction.stabilizer G : X → Subgroup G) ⁻¹' s := by
      intro g
      have hc := hinv (ConjAct.toConjAct g)
      rw [← measure_symmDiff_eq_zero_iff] at hc ⊢
      have hsymm :
          symmDiff ((g • ·) ⁻¹' ((MulAction.stabilizer G : X → Subgroup G) ⁻¹' s))
              ((MulAction.stabilizer G : X → Subgroup G) ⁻¹' s) =
            (MulAction.stabilizer G : X → Subgroup G) ⁻¹'
              (symmDiff ((ConjAct.toConjAct g • ·) ⁻¹' s) s) := by
        ext x
        simp only [mem_symmDiff, mem_preimage, MulAction.stabilizer_smul_eq_conj]
      rw [hsymm, ← Measure.map_apply hstab_meas
        ((hs.preimage (measurable_const_smul (ConjAct.toConjAct g))).symmDiff hs)]
      exact hc
    have hae := ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := G) (μ := ν)
      (hs.preimage hstab_meas) hpre_inv
    rw [Filter.eventuallyEmptyOrUniv_iff] at hae ⊢
    rcases hae with h1 | h2
    · refine Or.inl ?_
      rw [ae_iff] at h1 ⊢
      have hsc : {a : Subgroup G | a ∉ s} = sᶜ := rfl
      rw [hsc, Measure.map_apply hstab_meas hs.compl]
      exact h1
    · refine Or.inr ?_
      rw [ae_iff] at h2 ⊢
      have hset : {a : X | ¬ a ∉ (MulAction.stabilizer G : X → Subgroup G) ⁻¹' s} =
          (MulAction.stabilizer G : X → Subgroup G) ⁻¹' s := by
        ext x
        simp
      have h2' : ν ((MulAction.stabilizer G : X → Subgroup G) ⁻¹' s) = 0 := by
        rwa [← hset]
      have hgoal : {H : Subgroup G | ¬ H ∉ s} = s := by ext H; simp
      rw [hgoal, Measure.map_apply hstab_meas hs]
      exact h2'
  exact ⟨⟩

end IRSBasic

section Witnesses

/-- Positive witness on the nontrivial group `Equiv.Perm (Fin 3)`: the Dirac measure at the trivial
subgroup `⊥` is an ergodic IRS. -/
theorem isErgodicIRS_dirac_bot_perm_fin_three :
    IsErgodicIRS (Equiv.Perm (Fin 3)) (Measure.dirac (⊥ : Subgroup (Equiv.Perm (Fin 3)))) :=
  isErgodicIRS_dirac_of_normal ⊥

/-- Negative witness on the nontrivial group `Equiv.Perm (Fin 3)`: the Dirac measure at the
non-normal cyclic subgroup generated by the transposition `Equiv.swap 0 1` is not an IRS. -/
theorem not_isInvariantRandomSubgroup_dirac_swap_perm_fin_three :
    ¬ IsInvariantRandomSubgroup (Equiv.Perm (Fin 3))
        (Measure.dirac (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1))) := by
  intro hIRS
  let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hσ_not_mem : σ ∉ H := by
    intro hmem
    have hfix01 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    have hfix01_inv : (Equiv.swap (0 : Fin 3) 1)⁻¹ 2 = 2 := by decide
    have hfix : ∀ ρ ∈ H, ρ 2 = 2 := by
      intro ρ hρ
      rw [Subgroup.mem_zpowers_iff] at hρ
      obtain ⟨k, rfl⟩ := hρ
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hfix01, ih]
      | pred n ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, hfix01_inv, ih]
    exact (by decide : σ 2 ≠ 2) (hfix σ hmem)
  have hconj : (ConjAct.toConjAct τ)⁻¹ • σ = Equiv.swap (0 : Fin 3) 1 := by
    rw [← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul, inv_inv]
    ext x; fin_cases x <;> decide
  have hσ_mem_conj : σ ∈ ConjAct.toConjAct τ • H := by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, hconj]
    exact Subgroup.mem_zpowers _
  have hS : MeasurableSet {K : Subgroup (Equiv.Perm (Fin 3)) | σ ∈ K} :=
    Subgroup.measurableSet_mem σ
  have hinv := SMulInvariantMeasure.measure_preimage_smul (μ := Measure.dirac H)
    (ConjAct.toConjAct τ) hS
  rw [Measure.dirac_apply' H (hS.preimage (measurable_const_smul (ConjAct.toConjAct τ))),
    Measure.dirac_apply' H hS] at hinv
  have hlhs :
      Set.indicator ((ConjAct.toConjAct τ • ·) ⁻¹' {K : Subgroup (Equiv.Perm (Fin 3)) | σ ∈ K})
        (1 : Subgroup (Equiv.Perm (Fin 3)) → ℝ≥0∞) H = 1 :=
    Set.indicator_of_mem
      (show H ∈ (ConjAct.toConjAct τ • ·) ⁻¹' {K | σ ∈ K} from hσ_mem_conj) _
  have hrhs :
      Set.indicator {K : Subgroup (Equiv.Perm (Fin 3)) | σ ∈ K}
        (1 : Subgroup (Equiv.Perm (Fin 3)) → ℝ≥0∞) H = 0 :=
    Set.indicator_of_notMem
      (show H ∉ {K : Subgroup (Equiv.Perm (Fin 3)) | σ ∈ K} from hσ_not_mem) _
  exact one_ne_zero (hlhs.symm.trans (hinv.trans hrhs))

/-- Negative witness on the nontrivial group `Equiv.Perm (Fin 3)` for ergodicity: the equal
mixture of the Dirac measures at `⊥` and `⊤` is an IRS that is not ergodic. -/
theorem not_isErgodicIRS_half_bot_add_top_perm_fin_three :
    let μ : Measure (Subgroup (Equiv.Perm (Fin 3))) :=
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac ⊥ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac ⊤
    IsInvariantRandomSubgroup (Equiv.Perm (Fin 3)) μ ∧
      ¬ IsErgodicIRS (Equiv.Perm (Fin 3)) μ := by
  let μ : Measure (Subgroup (Equiv.Perm (Fin 3))) :=
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac ⊥ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac ⊤
  have hbot := isInvariantRandomSubgroup_dirac_of_normal (⊥ : Subgroup (Equiv.Perm (Fin 3)))
  have htop := isInvariantRandomSubgroup_dirac_of_normal (⊤ : Subgroup (Equiv.Perm (Fin 3)))
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hinv : SMulInvariantMeasure (ConjAct (Equiv.Perm (Fin 3)))
      (Subgroup (Equiv.Perm (Fin 3))) μ := inferInstance
  refine ⟨⟨⟩, fun herg ↦ ?_⟩
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s : Set (Subgroup (Equiv.Perm (Fin 3))) := {K | σ ∈ K}
  have hs : MeasurableSet s := Subgroup.measurableSet_mem σ
  have hσ_ne : σ ≠ 1 := by decide
  have hbot_not_mem : (⊥ : Subgroup (Equiv.Perm (Fin 3))) ∉ s := by
    simpa [s] using hσ_ne
  have htop_mem : (⊤ : Subgroup (Equiv.Perm (Fin 3))) ∈ s := Subgroup.mem_top σ
  have hs_inv : ∀ c : ConjAct (Equiv.Perm (Fin 3)), (c • ·) ⁻¹' s =ᵐ[μ] s := fun c ↦ by
    rw [← measure_symmDiff_eq_zero_iff]
    have hbot_notin : (⊥ : Subgroup (Equiv.Perm (Fin 3))) ∉ symmDiff ((c • ·) ⁻¹' s) s := by
      simp [mem_symmDiff, hbot_not_mem]
    have htop_notin : (⊤ : Subgroup (Equiv.Perm (Fin 3))) ∉ symmDiff ((c • ·) ⁻¹' s) s := by
      have hctop : c • (⊤ : Subgroup (Equiv.Perm (Fin 3))) = ⊤ :=
        Subgroup.Normal.conjAct inferInstance c
      simp [mem_symmDiff, htop_mem, hctop]
    have hms := (hs.preimage (measurable_const_smul c)).symmDiff hs
    simp [μ, Measure.dirac_apply' _ hms, Set.indicator_of_notMem hbot_notin,
      Set.indicator_of_notMem htop_notin]
  have hae := ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq
    (G := ConjAct (Equiv.Perm (Fin 3))) (μ := μ) hs hs_inv
  rw [Filter.eventuallyEmptyOrUniv_iff] at hae
  have hμs : μ s = (2 : ℝ≥0∞)⁻¹ := by
    simp [μ, Measure.dirac_apply' _ hs, Set.indicator_of_notMem hbot_not_mem,
      Set.indicator_of_mem htop_mem]
  have hμsc : μ sᶜ = (2 : ℝ≥0∞)⁻¹ := by
    simp [μ, Measure.dirac_apply' _ hs.compl,
      Set.indicator_of_mem (show (⊥ : Subgroup (Equiv.Perm (Fin 3))) ∈ sᶜ from hbot_not_mem),
      Set.indicator_of_notMem (show (⊤ : Subgroup (Equiv.Perm (Fin 3))) ∉ sᶜ by simp [htop_mem])]
  have hhalf_ne : (2 : ℝ≥0∞)⁻¹ ≠ 0 := by norm_num
  rcases hae with h1 | h2
  · rw [ae_iff] at h1; exact hhalf_ne (hμsc ▸ h1)
  · rw [ae_iff] at h2
    have hset : {a : Subgroup (Equiv.Perm (Fin 3)) | ¬ a ∉ s} = s := by ext K; simp
    exact hhalf_ne (hμs ▸ (hset ▸ h2))

end Witnesses

/-! ### Abert–Glasner–Virag stabilizer realization theorem -/

section Realization

private noncomputable def uniformBool : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true

private lemma uniformBool_singleton (b : Bool) : uniformBool {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> simp [uniformBool]

private lemma isProbabilityMeasure_uniformBool : IsProbabilityMeasure uniformBool := by
  constructor
  have huniv : (univ : Set Bool) = {false} ∪ {true} := by ext b; cases b <;> simp
  rw [huniv, measure_union (by simp) (measurableSet_singleton true),
    uniformBool_singleton false, uniformBool_singleton true, ENNReal.inv_two_add_inv_two]

private noncomputable def cantorMeasure : Measure (ℕ → Bool) :=
  let _ := isProbabilityMeasure_uniformBool
  Measure.infinitePi (fun _ : ℕ ↦ uniformBool)

private lemma isProbabilityMeasure_cantorMeasure : IsProbabilityMeasure cantorMeasure := by
  let _ := isProbabilityMeasure_uniformBool
  change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ uniformBool))
  infer_instance

private lemma cantorMeasure_singleton (ω : ℕ → Bool) : cantorMeasure {ω} = 0 := by
  let _ := isProbabilityMeasure_uniformBool
  have hle : ∀ N : ℕ, cantorMeasure {ω} ≤ ((2 : ℝ≥0∞)⁻¹) ^ N := fun N ↦ by
    have hsub : ({ω} : Set (ℕ → Bool)) ⊆ (Finset.range N : Set ℕ).pi (fun n ↦ {ω n}) := by
      intro x hx n _
      rw [mem_singleton_iff.mp hx]
      exact mem_singleton _
    calc
      cantorMeasure {ω}
        ≤ cantorMeasure ((Finset.range N : Set ℕ).pi (fun n ↦ {ω n})) := measure_mono hsub
      _ = ∏ n ∈ Finset.range N, uniformBool {ω n} :=
        Measure.infinitePi_pi _ (fun n _ ↦ measurableSet_singleton _)
      _ = ∏ _n ∈ Finset.range N, (2 : ℝ≥0∞)⁻¹ := by simp [uniformBool_singleton]
      _ = ((2 : ℝ≥0∞)⁻¹) ^ N := by simp
  have htend : Tendsto (fun N : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ N) atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) zero_le

private lemma cantorMeasure_prod_diag :
    (cantorMeasure.prod cantorMeasure) {p : (ℕ → Bool) × (ℕ → Bool) | p.1 = p.2} = 0 := by
  let _ := isProbabilityMeasure_cantorMeasure
  have hdiag : MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [Measure.prod_apply hdiag]
  have hfiber : ∀ u : ℕ → Bool,
      Prod.mk u ⁻¹' {p : (ℕ → Bool) × (ℕ → Bool) | p.1 = p.2} = {u} := fun u ↦ by
    ext v
    simp [eq_comm]
  simp_rw [hfiber, cantorMeasure_singleton]
  simp

private lemma ae_injective_infinitePi_cantor {G : Type*} [Countable G] :
    ∀ᵐ ω ∂(let _ := isProbabilityMeasure_cantorMeasure
      Measure.infinitePi (fun _ : G ↦ cantorMeasure)), Injective ω := by
  let _ := isProbabilityMeasure_cantorMeasure
  set P : Measure (G → ℕ → Bool) := Measure.infinitePi (fun _ : G ↦ cantorMeasure)
  have hpair : ∀ x y : G, x ≠ y → P {ω : G → ℕ → Bool | ω x = ω y} = 0 := by
    intro x y hxy
    classical
    let I : Finset G := {x, y}
    have hdiag : MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    let evalPair : (G → ℕ → Bool) → (ℕ → Bool) × (ℕ → Bool) := fun ω ↦ (ω x, ω y)
    have heval_meas : Measurable evalPair :=
      (measurable_pi_apply x).prodMk (measurable_pi_apply y)
    have hmap : P.map evalPair = cantorMeasure.prod cantorMeasure := by
      let e : I ≃ Bool :=
        { toFun := fun i ↦ if i.1 = x then false else true
          invFun := fun b ↦ if b then ⟨y, by simp [I]⟩ else ⟨x, by simp [I]⟩
          left_inv := fun ⟨i, hi⟩ ↦ by
            simp only [I, Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl <;> simp [hxy.symm]
          right_inv := fun b ↦ by cases b <;> simp [hxy.symm] }
      let toProd : (I → ℕ → Bool) → (ℕ → Bool) × (ℕ → Bool) :=
        fun u ↦ (u ⟨x, by simp [I]⟩, u ⟨y, by simp [I]⟩)
      have htoProd_meas : Measurable toProd :=
        (measurable_pi_apply _).prodMk (measurable_pi_apply _)
      rw [show evalPair = toProd ∘ I.restrict from rfl,
        ← Measure.map_map htoProd_meas (Finset.measurable_restrict I),
        Measure.infinitePi_map_restrict]
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      rw [Measure.map_apply htoProd_meas (hs.prod ht)]
      have hpre : toProd ⁻¹' (s ×ˢ t) =
          (univ : Set I).pi (fun i ↦ if i.1 = x then s else t) := by
        ext u
        simp only [mem_preimage, toProd, mem_univ_pi]
        constructor
        · rintro ⟨hx, hy⟩ ⟨i, hi⟩
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl
          · simpa using hx
          · simpa [hxy.symm] using hy
        · intro h
          exact ⟨by simpa using h ⟨x, by simp [I]⟩, by simpa [hxy.symm] using h ⟨y, by simp [I]⟩⟩
      rw [hpre, Measure.pi_pi,
        Fintype.prod_equiv e (fun i : I ↦ cantorMeasure (if i.1 = x then s else t))
          (fun b : Bool ↦ cantorMeasure (if b then t else s))]
      · simp [mul_comm]
      · intro ⟨i, hi⟩; by_cases hix : i = x <;> simp [e, hix]
    rw [show {ω : G → ℕ → Bool | ω x = ω y} = evalPair ⁻¹' {p | p.1 = p.2} from rfl,
      ← Measure.map_apply heval_meas hdiag, hmap]
    exact cantorMeasure_prod_diag
  rw [ae_iff]
  have hsub : {ω : G → ℕ → Bool | ¬ Injective ω} ⊆
      ⋃ p : {p : G × G // p.1 ≠ p.2}, {ω : G → ℕ → Bool | ω p.1.1 = ω p.1.2} := by
    intro ω hω
    rw [mem_ofPred_eq, Injective] at hω
    push Not at hω
    obtain ⟨x, y, hxy_eq, hxy_ne⟩ := hω
    exact mem_iUnion.mpr ⟨⟨(x, y), hxy_ne⟩, hxy_eq⟩
  exact measure_mono_null hsub <| measure_iUnion_null fun ⟨⟨x, y⟩, hxy⟩ ↦ hpair x y hxy

private lemma infinitePi_map_comp_eq_of_kernel_eq {G : Type*} (r₁ r₂ : G → G)
    (hker : ∀ x y : G, r₁ x = r₁ y ↔ r₂ x = r₂ y) :
    let _ := isProbabilityMeasure_cantorMeasure
    (Measure.infinitePi (fun _ : G ↦ cantorMeasure)).map (fun ω ↦ ω ∘ r₁) =
      (Measure.infinitePi (fun _ : G ↦ cantorMeasure)).map (fun ω ↦ ω ∘ r₂) := by
  let _ := isProbabilityMeasure_cantorMeasure
  set P : Measure (G → ℕ → Bool) := Measure.infinitePi (fun _ : G ↦ cantorMeasure)
  have hmeas : ∀ r : G → G, Measurable (fun ω : G → ℕ → Bool ↦ ω ∘ r) := fun r ↦
    measurable_pi_iff.mpr fun x ↦ measurable_pi_apply (r x)
  set Q₁ := P.map (fun ω ↦ ω ∘ r₁)
  set Q₂ := P.map (fun ω ↦ ω ∘ r₂)
  have hproj₁ : IsProjectiveLimit Q₁ (fun I : Finset G ↦ Q₁.map I.restrict) := fun _ ↦ rfl
  have hproj₂ : IsProjectiveLimit Q₂ (fun I : Finset G ↦ Q₁.map I.restrict) := by
    intro I
    classical
    let J₁ : Finset G := I.image r₁
    let J₂ : Finset G := I.image r₂
    let f₁ : (J₁ → ℕ → Bool) → (I → ℕ → Bool) :=
      fun u x ↦ u ⟨r₁ x.1, Finset.mem_image_of_mem r₁ x.2⟩
    let f₂ : (J₂ → ℕ → Bool) → (I → ℕ → Bool) :=
      fun u x ↦ u ⟨r₂ x.1, Finset.mem_image_of_mem r₂ x.2⟩
    have hf₁ : Measurable f₁ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hf₂ : Measurable f₂ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hQ₁ : Q₁.map I.restrict = (Measure.pi (fun _ : J₁ ↦ cantorMeasure)).map f₁ := by
      rw [Measure.map_map (Finset.measurable_restrict I) (hmeas r₁),
        ← Measure.infinitePi_map_restrict (μ := fun _ : G ↦ cantorMeasure) (I := J₁),
        Measure.map_map hf₁ (Finset.measurable_restrict J₁)]
      rfl
    have hQ₂ : Q₂.map I.restrict = (Measure.pi (fun _ : J₂ ↦ cantorMeasure)).map f₂ := by
      rw [Measure.map_map (Finset.measurable_restrict I) (hmeas r₂),
        ← Measure.infinitePi_map_restrict (μ := fun _ : G ↦ cantorMeasure) (I := J₂),
        Measure.map_map hf₂ (Finset.measurable_restrict J₂)]
      rfl
    let φ : J₁ ≃ J₂ :=
      { toFun := fun a ↦
          ⟨r₂ (Finset.mem_image.mp a.2).choose,
            Finset.mem_image_of_mem r₂ (Finset.mem_image.mp a.2).choose_spec.1⟩
        invFun := fun b ↦
          ⟨r₁ (Finset.mem_image.mp b.2).choose,
            Finset.mem_image_of_mem r₁ (Finset.mem_image.mp b.2).choose_spec.1⟩
        left_inv := fun a ↦ Subtype.ext <| by
          have hx := (Finset.mem_image.mp a.2).choose_spec
          have hy := (Finset.mem_image.mp (Finset.mem_image_of_mem r₂ hx.1)).choose_spec
          exact ((hker _ _).mpr hy.2).trans hx.2
        right_inv := fun b ↦ Subtype.ext <| by
          have hx := (Finset.mem_image.mp b.2).choose_spec
          have hy := (Finset.mem_image.mp (Finset.mem_image_of_mem r₁ hx.1)).choose_spec
          exact ((hker _ _).mp hy.2).trans hx.2 }
    have hφ_symm : ∀ x : I,
        φ.symm ⟨r₂ x.1, Finset.mem_image_of_mem r₂ x.2⟩ =
          ⟨r₁ x.1, Finset.mem_image_of_mem r₁ x.2⟩ := fun x ↦ Subtype.ext <| by
      have hy := (Finset.mem_image.mp (Finset.mem_image_of_mem r₂ x.2)).choose_spec
      exact (hker _ x.1).mpr hy.2
    have hmp := measurePreserving_piCongrLeft (fun _ : J₂ ↦ cantorMeasure) φ
    have hcomp : f₂ ∘ ⇑(MeasurableEquiv.piCongrLeft (fun _ : J₂ ↦ ℕ → Bool) φ) = f₁ := by
      ext u x n
      simp only [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft, f₁, f₂]
      rw [Equiv.piCongrLeft_apply_eq_cast, cast_eq, hφ_symm x]
    change Q₂.map I.restrict = Q₁.map I.restrict
    rw [hQ₂, hQ₁, ← hmp.map_eq,
      Measure.map_map hf₂ (MeasurableEquiv.piCongrLeft (fun _ : J₂ ↦ ℕ → Bool) φ).measurable,
      hcomp]
  exact hproj₁.unique hproj₂

private noncomputable def minRightCosetRep {G : Type*} [Group G] (e : Encodable G)
    (H : Subgroup G) (x : G) : G := by
  classical
  exact (Nat.find_spec (p := fun n ↦ ∃ y : G, e.encode y = n ∧ x * y⁻¹ ∈ H)
    ⟨e.encode x, x, rfl, by simp⟩).choose

private lemma minRightCosetRep_mem {G : Type*} [Group G] (e : Encodable G)
    (H : Subgroup G) (x : G) : x * (minRightCosetRep e H x)⁻¹ ∈ H := by
  classical
  exact (Nat.find_spec (p := fun n ↦ ∃ y : G, e.encode y = n ∧ x * y⁻¹ ∈ H)
    ⟨e.encode x, x, rfl, by simp⟩).choose_spec.2

private lemma minRightCosetRep_encode_le {G : Type*} [Group G] (e : Encodable G)
    (H : Subgroup G) (x y : G) (hy : x * y⁻¹ ∈ H) :
    e.encode (minRightCosetRep e H x) ≤ e.encode y := by
  classical
  have hex : ∃ n : ℕ, ∃ z : G, e.encode z = n ∧ x * z⁻¹ ∈ H := ⟨e.encode x, x, rfl, by simp⟩
  have heq : e.encode (minRightCosetRep e H x) = Nat.find hex := (Nat.find_spec hex).choose_spec.1
  rw [heq]
  exact Nat.find_min' hex ⟨y, rfl, hy⟩

private lemma minRightCosetRep_eq_iff {G : Type*} [Group G] (e : Encodable G)
    (H : Subgroup G) (x y : G) :
    minRightCosetRep e H x = y ↔
      x * y⁻¹ ∈ H ∧ ∀ z : G, e.encode z < e.encode y → x * z⁻¹ ∉ H := by
  constructor
  · rintro rfl
    exact ⟨minRightCosetRep_mem e H x, fun z hz hmem ↦
      absurd (minRightCosetRep_encode_le e H x z hmem) (not_le.mpr hz)⟩
  · rintro ⟨hy, hmin⟩
    have hle1 := minRightCosetRep_encode_le e H x y hy
    have hle2 : e.encode y ≤ e.encode (minRightCosetRep e H x) := by
      by_contra hlt
      exact hmin _ (not_le.mp hlt) (minRightCosetRep_mem e H x)
    exact e.encode_injective (le_antisymm hle1 hle2)

private lemma minRightCosetRep_eq_minRightCosetRep_iff {G : Type*} [Group G] (e : Encodable G)
    (H : Subgroup G) (x₁ x₂ : G) :
    minRightCosetRep e H x₁ = minRightCosetRep e H x₂ ↔ x₁ * x₂⁻¹ ∈ H := by
  constructor
  · intro heq
    have h1 := minRightCosetRep_mem e H x₁
    have h2 := minRightCosetRep_mem e H x₂
    rw [heq] at h1
    simpa [mul_assoc] using H.mul_mem h1 (H.inv_mem h2)
  · intro h12
    have hiff : ∀ z : G, x₁ * z⁻¹ ∈ H ↔ x₂ * z⁻¹ ∈ H := fun z ↦ by
      rw [show x₁ * z⁻¹ = (x₁ * x₂⁻¹) * (x₂ * z⁻¹) by group]
      exact H.mul_mem_cancel_left h12
    rw [minRightCosetRep_eq_iff]
    exact ⟨(hiff _).mpr (minRightCosetRep_mem e H x₂), fun z hz hmem ↦
      absurd (minRightCosetRep_encode_le e H x₂ z ((hiff z).mp hmem)) (not_le.mpr hz)⟩

private lemma measurableSet_minRightCosetRep_eq {G : Type*} [Group G] [Countable G]
    (e : Encodable G) (x y : G) :
    MeasurableSet {H : Subgroup G | minRightCosetRep e H x = y} := by
  have hset : {H : Subgroup G | minRightCosetRep e H x = y} =
      {H : Subgroup G | x * y⁻¹ ∈ H} ∩
        ⋂ (z : {z : G // e.encode z < e.encode y}), {H : Subgroup G | x * z.1⁻¹ ∈ H}ᶜ := by
    ext H; simp [minRightCosetRep_eq_iff]
  rw [hset]
  exact (Subgroup.measurableSet_mem (x * y⁻¹)).inter
    (MeasurableSet.iInter fun z ↦ (Subgroup.measurableSet_mem (x * z.1⁻¹)).compl)

/-- Abert–Glasner–Virag stabilizer realization theorem: every invariant random subgroup `μ` of a
countable group `G` is the pushforward along `MulAction.stabilizer G` of a `G`-invariant
probability measure on a standard Borel space equipped with a measurable `G`-action. -/
theorem exists_pmp_realization_of_isInvariantRandomSubgroup
    {G : Type u} [Group G] [Countable G] (μ : Measure (Subgroup G))
    [IsInvariantRandomSubgroup G μ] :
    ∃ (X : Type u) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
      (_ : MulAction G X) (_ : MeasurableConstSMul G X) (ν : Measure X),
      IsProbabilityMeasure ν ∧ SMulInvariantMeasure G X ν ∧
        ν.map (MulAction.stabilizer G) = μ := by
  let _ := isProbabilityMeasure_cantorMeasure
  let e : Encodable G := Encodable.ofCountable G
  let X : Type u := Subgroup G × (G → ℕ → Bool)
  let act : MulAction G X :=
    { smul := fun g p ↦ (ConjAct.toConjAct g • p.1, fun x ↦ p.2 (g⁻¹ * x))
      one_smul := fun ⟨H, f⟩ ↦ Prod.ext (by change ConjAct.toConjAct (1 : G) • H = H; simp)
        (by funext x; change f ((1 : G)⁻¹ * x) = f x; simp)
      mul_smul := fun g₁ g₂ ⟨H, f⟩ ↦
        Prod.ext
          (by change ConjAct.toConjAct (g₁ * g₂) • H =
                ConjAct.toConjAct g₁ • (ConjAct.toConjAct g₂ • H)
              simp [mul_smul])
          (by funext x; change f ((g₁ * g₂)⁻¹ * x) = f (g₂⁻¹ * (g₁⁻¹ * x)); simp [mul_assoc]) }
  let _ : MulAction G X := act
  have hMCS : MeasurableConstSMul G X :=
    ⟨fun g ↦
      ((measurable_const_smul (ConjAct.toConjAct g)).comp measurable_fst).prodMk
        (measurable_pi_iff.mpr fun x ↦ (measurable_pi_apply (g⁻¹ * x)).comp measurable_snd)⟩
  let P : Measure (G → ℕ → Bool) := Measure.infinitePi (fun _ : G ↦ cantorMeasure)
  let Ψ : X → X := fun p ↦ (p.1, fun x ↦ p.2 (minRightCosetRep e p.1 x))
  have hΨ_meas : Measurable Ψ := by
    refine measurable_fst.prodMk (measurable_pi_iff.mpr fun x ↦ ?_)
    intro A hA
    have hpre : (fun p : X ↦ p.2 (minRightCosetRep e p.1 x)) ⁻¹' A =
        ⋃ y : G, {H : Subgroup G | minRightCosetRep e H x = y} ×ˢ
          {ω : G → ℕ → Bool | ω y ∈ A} := by
      ext ⟨H, ω⟩
      simp only [mem_preimage, mem_iUnion]
      exact ⟨fun h ↦ ⟨minRightCosetRep e H x, rfl, h⟩, fun ⟨y, hy, hmem⟩ ↦ hy ▸ hmem⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun y ↦
      (measurableSet_minRightCosetRep_eq e x y).prod (hA.preimage (measurable_pi_apply y))
  let ν : Measure X := (μ.prod P).map Ψ
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hν_inv : SMulInvariantMeasure G X ν := by
    refine ⟨fun g S hS ↦ ?_⟩
    rw [Measure.map_apply hΨ_meas (hS.preimage (measurable_const_smul g)),
      Measure.map_apply hΨ_meas hS,
      Measure.prod_apply ((hS.preimage (measurable_const_smul g)).preimage hΨ_meas),
      Measure.prod_apply (hS.preimage hΨ_meas)]
    have hfiber : ∀ H : Subgroup G,
        P (Prod.mk H ⁻¹' (Ψ ⁻¹' ((g • ·) ⁻¹' S))) =
          P (Prod.mk (ConjAct.toConjAct g • H) ⁻¹' (Ψ ⁻¹' S)) := fun H ↦ by
      let r₁ : G → G := minRightCosetRep e (ConjAct.toConjAct g • H)
      let r₂ : G → G := fun x ↦ minRightCosetRep e H (g⁻¹ * x)
      have hker : ∀ x y : G, r₁ x = r₁ y ↔ r₂ x = r₂ y := fun x y ↦ by
        rw [minRightCosetRep_eq_minRightCosetRep_iff, minRightCosetRep_eq_minRightCosetRep_iff,
          Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
          ConjAct.toConjAct_smul, inv_inv,
          show g⁻¹ * x * (g⁻¹ * y)⁻¹ = g⁻¹ * (x * y⁻¹) * g by group]
      have hr₁ : Measurable (fun ω : G → ℕ → Bool ↦ ω ∘ r₁) :=
        measurable_pi_iff.mpr fun x ↦ measurable_pi_apply (r₁ x)
      have hr₂ : Measurable (fun ω : G → ℕ → Bool ↦ ω ∘ r₂) :=
        measurable_pi_iff.mpr fun x ↦ measurable_pi_apply (r₂ x)
      have hslice : MeasurableSet (Prod.mk (ConjAct.toConjAct g • H) ⁻¹' S) :=
        hS.preimage measurable_prodMk_left
      have hpre₂ : Prod.mk H ⁻¹' (Ψ ⁻¹' ((g • ·) ⁻¹' S)) =
          (fun ω : G → ℕ → Bool ↦ ω ∘ r₂) ⁻¹' (Prod.mk (ConjAct.toConjAct g • H) ⁻¹' S) := rfl
      have hpre₁ : Prod.mk (ConjAct.toConjAct g • H) ⁻¹' (Ψ ⁻¹' S) =
          (fun ω : G → ℕ → Bool ↦ ω ∘ r₁) ⁻¹' (Prod.mk (ConjAct.toConjAct g • H) ⁻¹' S) := rfl
      rw [hpre₂, hpre₁, ← Measure.map_apply hr₂ hslice, ← Measure.map_apply hr₁ hslice,
        infinitePi_map_comp_eq_of_kernel_eq r₁ r₂ hker]
    simp_rw [hfiber]
    rw [← lintegral_map (measurable_measure_prodMk_left (hS.preimage hΨ_meas))
      (measurable_const_smul (ConjAct.toConjAct g)), MeasureTheory.map_smul (ConjAct.toConjAct g) μ]
  have hstab_eq : ∀ H : Subgroup G, ∀ ω : G → ℕ → Bool, Injective ω →
      MulAction.stabilizer G (Ψ (H, ω)) = H := fun H ω hω ↦ by
    ext g
    rw [MulAction.mem_stabilizer_iff]
    change (ConjAct.toConjAct g • H, fun x ↦ ω (minRightCosetRep e H (g⁻¹ * x))) =
      (H, fun x ↦ ω (minRightCosetRep e H x)) ↔ g ∈ H
    refine ⟨fun hpair ↦ ?_, fun hg ↦ Prod.ext
      (Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hg)) (by
        funext x; dsimp only
        rw [(minRightCosetRep_eq_minRightCosetRep_iff e H (g⁻¹ * x) x).mpr
          (by simpa [mul_assoc] using H.inv_mem hg)])⟩
    have hrep := hω (congr_fun (congr_arg Prod.snd hpair) (1 : G))
    rw [minRightCosetRep_eq_minRightCosetRep_iff] at hrep
    simpa using H.inv_mem hrep
  have hae_stab : (MulAction.stabilizer G ∘ Ψ) =ᵐ[μ.prod P] Prod.fst := by
    have hae_inj : ∀ᵐ p : X ∂(μ.prod P), Injective p.2 := by
      have hset : {p : X | ¬ Injective p.2} = univ ×ˢ {ω : G → ℕ → Bool | Injective ω}ᶜ := by
        ext ⟨H, ω⟩
        exact ⟨fun h ↦ ⟨mem_univ H, h⟩, fun h ↦ h.2⟩
      have hnull : P {ω : G → ℕ → Bool | Injective ω}ᶜ = 0 :=
        ae_iff.mp ae_injective_infinitePi_cantor
      rw [ae_iff, hset, Measure.prod_prod, hnull, mul_zero]
    filter_upwards [hae_inj] with ⟨H, ω⟩ hω
    exact hstab_eq H ω hω
  have hν_map : ν.map (MulAction.stabilizer G) = μ := by
    rw [Measure.map_map MulAction.measurable_stabilizer hΨ_meas,
      Measure.map_congr hae_stab, Measure.map_fst_prod, measure_univ, one_smul]
  exact ⟨X, inferInstance, inferInstance, act, hMCS, ν, hν_prob, hν_inv, hν_map⟩

end Realization

/-! ### Semicontinuity, measurability, and ergodic constancy of co-spectral radius -/

section CoSpectralRadiusChabauty

open MeasureTheory.Measure
open scoped InnerProductSpace

private lemma hasSum_norm_sq_lp_count {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (ξ : Lp ℝ 2 (count : Measure α)) : HasSum (fun x : α ↦ ((ξ : α → ℝ) x) ^ 2) (‖ξ‖ ^ 2) := by
  have h := hasSum_integral_measure (L2.integrable_inner (𝕜 := ℝ) ξ ξ)
  simp only [integral_dirac] at h
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact h.congr_fun fun x ↦ by simp [sq]

private noncomputable def finsetSumLp {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (F : Finset α) (f : α → ℝ) : Lp ℝ 2 (count : Measure α) :=
  ∑ x ∈ F, f x • indicatorConstLp 2 (measurableSet_singleton x) (by simp) (1 : ℝ)

private lemma coeFn_finsetSumLp {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [DecidableEq α] (F : Finset α) (f : α → ℝ) (y : α) :
    (finsetSumLp F f : α → ℝ) y = if y ∈ F then f y else 0 := by
  rw [finsetSumLp, ae_count_iff.mp (Lp.coeFn_finsetSum F fun x ↦
    f x • indicatorConstLp 2 (measurableSet_singleton x) (by simp) (1 : ℝ)) y, Finset.sum_apply]
  have hterm (x : α) :
      ((f x • indicatorConstLp 2 (measurableSet_singleton x) (by simp) (1 : ℝ) :
        Lp ℝ 2 (count : Measure α)) : α → ℝ) y = if y = x then f x else 0 := by
    rw [ae_count_iff.mp (Lp.coeFn_smul (f x)
        (indicatorConstLp 2 (measurableSet_singleton x) (by simp) (1 : ℝ))) y, Pi.smul_apply,
      ae_count_iff.mp (indicatorConstLp_coeFn (p := 2) (μ := (count : Measure α))
        (s := ({x} : Set α)) (hs := measurableSet_singleton x) (hμs := by simp) (c := (1 : ℝ))) y]
    by_cases hyx : y = x <;> simp [hyx]
  simp_rw [hterm]
  simp

private lemma norm_sq_finsetSumLp {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (F : Finset α) (f : α → ℝ) : ‖finsetSumLp F f‖ ^ 2 = ∑ x ∈ F, f x ^ 2 := by
  classical
  have hsum : ∑ x ∈ F, ((finsetSumLp F f : α → ℝ) x) ^ 2 = ∑ x ∈ F, f x ^ 2 :=
    Finset.sum_congr rfl fun x hx ↦ by simp [coeFn_finsetSumLp, hx]
  exact (hasSum_norm_sq_lp_count (finsetSumLp F f)).unique
    (hsum ▸ hasSum_sum_of_ne_finset_zero fun y hy ↦ by simp [coeFn_finsetSumLp, hy])

private lemma exists_finset_lt_coSpectralRadius {G : Type*} [Group G] (H : Subgroup G)
    (S : Finset G) {r : ℝ} (hr : r < H.coSpectralRadius S) :
    ∃ W : Finset G, ∀ K : Subgroup G, (∀ w ∈ W, w ∈ K ↔ w ∈ H) → r < K.coSpectralRadius S := by
  classical
  by_cases hr0 : r < 0
  · exact ⟨∅, fun K _ ↦ hr0.trans_le (coSpectralRadius_nonneg K S)⟩
  push Not at hr0
  let : MeasurableSpace (G ⧸ H) := ⊤
  rw [coSpectralRadius_eq_norm_schreierMarkovOp] at hr
  set M := H.schreierMarkovOp S
  obtain ⟨ξ, hMξ⟩ := M.exists_mul_lt_of_lt_opNorm hr0 hr
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hMξ
  set gap : ℝ := ‖M ξ‖ - r * ‖ξ‖
  have hgap : 0 < gap := sub_pos.mpr hMξ
  set δ : ℝ := min (‖ξ‖ / 2) (gap / (2 * (‖M‖ + r + 1)))
  have hδ : 0 < δ := by positivity
  obtain ⟨F₁, hF₁⟩ := ((hasSum_norm_sq_lp_count ξ).eventually
    (Metric.ball_mem_nhds (‖ξ‖ ^ 2) (sq_pos_of_pos hδ))).exists
  rw [Real.dist_eq] at hF₁
  set f : G ⧸ H → ℝ := fun q ↦ (ξ : G ⧸ H → ℝ) q
  set v : Lp ℝ 2 (count : Measure (G ⧸ H)) := finsetSumLp F₁ f
  have hsub_sq : ‖ξ - v‖ ^ 2 = ‖ξ‖ ^ 2 - ∑ q ∈ F₁, f q ^ 2 := by
    have hpt :
        (fun y : G ⧸ H ↦ (((ξ - v : Lp ℝ 2 (count : Measure (G ⧸ H))) : G ⧸ H → ℝ) y) ^ 2 +
          ((v : G ⧸ H → ℝ) y) ^ 2) = fun y : G ⧸ H ↦ (f y) ^ 2 := funext fun y ↦ by
      rw [ae_count_iff.mp (Lp.coeFn_sub ξ v) y, Pi.sub_apply, coeFn_finsetSumLp]
      by_cases hy : y ∈ F₁ <;> simp [hy, f]
    have heq := ((hasSum_norm_sq_lp_count (ξ - v)).add (hasSum_norm_sq_lp_count v)).unique
      (hpt ▸ hasSum_norm_sq_lp_count ξ)
    rw [norm_sq_finsetSumLp] at heq
    linarith
  have hdist : ‖ξ - v‖ < δ :=
    (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp (by rw [hsub_sq]; linarith [abs_lt.mp hF₁])
  have hv_pos : 0 < ‖v‖ := by
    linarith [norm_sub_norm_le ξ v, show δ ≤ ‖ξ‖ / 2 from min_le_left _ _]
  have hMv_gt : r * ‖v‖ < ‖M v‖ := by
    have hMdiff : ‖M ξ‖ - ‖M v‖ ≤ ‖M‖ * δ := by
      calc ‖M ξ‖ - ‖M v‖ ≤ ‖M (ξ - v)‖ := by rw [map_sub]; exact norm_sub_norm_le _ _
        _ ≤ ‖M‖ * ‖ξ - v‖ := M.le_opNorm _
        _ ≤ ‖M‖ * δ := mul_le_mul_of_nonneg_left hdist.le (norm_nonneg M)
    have hv_le : ‖v‖ ≤ ‖ξ‖ + δ := by linarith [norm_sub_norm_le v ξ, norm_sub_rev ξ v]
    have hδ_gap : (‖M‖ + r + 1) * δ < gap := by
      have hle : 2 * (‖M‖ + r + 1) * δ ≤ gap :=
        (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
      nlinarith [norm_nonneg M, hr0, hδ]
    nlinarith [mul_le_mul_of_nonneg_left hv_le hr0]
  have hMv_sq : (r * ‖v‖) ^ 2 < ‖M v‖ ^ 2 :=
    (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mpr hMv_gt
  obtain ⟨F₂, hF₂⟩ :=
    ((hasSum_norm_sq_lp_count (M v)).eventually (Ioi_mem_nhds hMv_sq)).exists
  dsimp only [mem_Ioi] at hF₂
  let t : G ⧸ H → G := Quotient.out
  have ht_mk (q : G ⧸ H) : ((t q : G) : G ⧸ H) = q := QuotientGroup.out_eq' q
  set F : Finset (G ⧸ H) := F₁ ∪ F₂
  set W : Finset G :=
    (F ×ˢ F).image (fun p ↦ (t p.1)⁻¹ * t p.2) ∪
      (S ×ˢ (F₂ ×ˢ F₁)).image (fun p ↦ (t p.2.2)⁻¹ * (p.1⁻¹ * t p.2.1))
  refine ⟨W, fun K hKH ↦ ?_⟩
  let : MeasurableSpace (G ⧸ K) := ⊤
  rw [coSpectralRadius_eq_norm_schreierMarkovOp]
  let ι : G ⧸ H → G ⧸ K := fun q ↦ ((t q : G) : G ⧸ K)
  have hι_inj : Set.InjOn ι F := fun q₁ h1 q₂ h2 h12 ↦ by
    have hw : (t q₁)⁻¹ * t q₂ ∈ W := Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(q₁, q₂), Finset.mem_product.mpr ⟨h1, h2⟩, rfl⟩)
    have hmemH : (t q₁)⁻¹ * t q₂ ∈ H := (hKH _ hw).mp (QuotientGroup.eq.mp h12)
    rw [← ht_mk q₁, ← ht_mk q₂]
    exact QuotientGroup.eq.mpr hmemH
  have hι_inj₁ : Set.InjOn ι F₁ := hι_inj.mono Finset.subset_union_left
  have hι_inj₂ : Set.InjOn ι F₂ := hι_inj.mono Finset.subset_union_right
  let g : G ⧸ K → ℝ := fun y ↦ if hy : ∃ q ∈ F₁, ι q = y then f hy.choose else 0
  have hg_ι {q : G ⧸ H} (hq : q ∈ F₁) : g (ι q) = f q := by
    have hex : ∃ q' ∈ F₁, ι q' = ι q := ⟨q, hq, rfl⟩
    rw [show g (ι q) = f hex.choose from dite_eq_left hex]
    exact congrArg f (hι_inj₁ hex.choose_spec.1 hq hex.choose_spec.2)
  set vK : Lp ℝ 2 (count : Measure (G ⧸ K)) := finsetSumLp (F₁.image ι) g
  have hvK_norm_sq : ‖vK‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_finsetSumLp, norm_sq_finsetSumLp, Finset.sum_image hι_inj₁]
    exact Finset.sum_congr rfl fun q hq ↦ by rw [hg_ι hq]
  have hvK_norm : ‖vK‖ = ‖v‖ := by nlinarith [norm_nonneg vK, norm_nonneg v]
  have hvK_smul {p : G ⧸ H} (hp : p ∈ F₂) {s : G} (hs : s ∈ S) :
      (vK : G ⧸ K → ℝ) (s⁻¹ • ι p) = (v : G ⧸ H → ℝ) (s⁻¹ • p) := by
    rw [coeFn_finsetSumLp, coeFn_finsetSumLp]
    by_cases hsp : s⁻¹ • p ∈ F₁
    · have hw : (t (s⁻¹ • p))⁻¹ * (s⁻¹ * t p) ∈ W := Finset.mem_union_right _
        (Finset.mem_image.mpr
          ⟨(s, (p, s⁻¹ • p)), Finset.mem_product.mpr ⟨hs, Finset.mem_product.mpr ⟨hp, hsp⟩⟩, rfl⟩)
      have hmemH : (t (s⁻¹ • p))⁻¹ * (s⁻¹ * t p) ∈ H := QuotientGroup.eq.mp <|
        calc ((t (s⁻¹ • p) : G) : G ⧸ H) = s⁻¹ • p := ht_mk _
          _ = s⁻¹ • ((t p : G) : G ⧸ H) := by rw [ht_mk]
          _ = ((s⁻¹ * t p : G) : G ⧸ H) := rfl
      have hι_eq : s⁻¹ • ι p = ι (s⁻¹ • p) :=
        (QuotientGroup.eq.mpr ((hKH _ hw).mpr hmemH)).symm
      rw [hι_eq, ite_eq_left (Finset.mem_image_of_mem ι hsp), ite_eq_left hsp, hg_ι hsp]
    · rw [ite_eq_right hsp]
      refine ite_eq_right fun hy ↦ ?_
      obtain ⟨q, hq, hq_eq⟩ := Finset.mem_image.mp hy
      have hw : (t q)⁻¹ * (s⁻¹ * t p) ∈ W := Finset.mem_union_right _
        (Finset.mem_image.mpr
          ⟨(s, (p, q)), Finset.mem_product.mpr ⟨hs, Finset.mem_product.mpr ⟨hp, hq⟩⟩, rfl⟩)
      have hmemH : (t q)⁻¹ * (s⁻¹ * t p) ∈ H := (hKH _ hw).mp (QuotientGroup.eq.mp hq_eq)
      have hq_sp : q = s⁻¹ • p := by
        calc q = ((t q : G) : G ⧸ H) := (ht_mk q).symm
          _ = ((s⁻¹ * t p : G) : G ⧸ H) := QuotientGroup.eq.mpr hmemH
          _ = s⁻¹ • ((t p : G) : G ⧸ H) := rfl
          _ = s⁻¹ • p := by rw [ht_mk]
      exact hsp (hq_sp ▸ hq)
  have hMK_eq {p : G ⧸ H} (hp : p ∈ F₂) :
      (K.schreierMarkovOp S vK : G ⧸ K → ℝ) (ι p) = (M v : G ⧸ H → ℝ) p := by
    rw [coeFn_schreierMarkovOp_apply, coeFn_schreierMarkovOp_apply]
    exact congrArg _ (Finset.sum_congr rfl fun s hs ↦ hvK_smul hp hs)
  have hlt_sq : (r * ‖v‖) ^ 2 < (‖K.schreierMarkovOp S‖ * ‖v‖) ^ 2 := by
    calc (r * ‖v‖) ^ 2
        < ∑ p ∈ F₂, ((M v : G ⧸ H → ℝ) p) ^ 2 := hF₂
      _ = ∑ p ∈ F₂, ((K.schreierMarkovOp S vK : G ⧸ K → ℝ) (ι p)) ^ 2 :=
          Finset.sum_congr rfl fun p hp ↦ by rw [hMK_eq hp]
      _ = ∑ y ∈ F₂.image ι, ((K.schreierMarkovOp S vK : G ⧸ K → ℝ) y) ^ 2 :=
          (Finset.sum_image (f := fun y : G ⧸ K ↦ ((K.schreierMarkovOp S vK : G ⧸ K → ℝ) y) ^ 2)
            hι_inj₂).symm
      _ ≤ ‖K.schreierMarkovOp S vK‖ ^ 2 :=
          sum_le_hasSum _ (fun _ _ ↦ sq_nonneg _) (hasSum_norm_sq_lp_count _)
      _ ≤ (‖K.schreierMarkovOp S‖ * ‖vK‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((K.schreierMarkovOp S).le_opNorm vK) 2
      _ = (‖K.schreierMarkovOp S‖ * ‖v‖) ^ 2 := by rw [hvK_norm]
  exact lt_of_mul_lt_mul_right
    ((sq_lt_sq₀ (by positivity) (by positivity)).mp hlt_sq) hv_pos.le

variable {G : Type*} [Group G]

/-- For any group `G` and finite subset `S : Finset G`, the co-spectral radius
`H ↦ H.coSpectralRadius S` is lower semicontinuous with respect to the Chabauty topology on
`Subgroup G`. -/
theorem lowerSemicontinuous_coSpectralRadius (S : Finset G) :
    LowerSemicontinuous (fun H : Subgroup G ↦ H.coSpectralRadius S) := fun H r hr ↦ by
  obtain ⟨W, hW⟩ := exists_finset_lt_coSpectralRadius H S hr
  filter_upwards [(isClopen_agree_finset H W).isOpen.mem_nhds fun _ _ ↦ Iff.rfl] with K hK
  exact hW K hK

/-- For any countable group `G` and finite subset `S : Finset G`, the co-spectral radius
`H ↦ H.coSpectralRadius S` is measurable with respect to the Chabauty measurable structure on
`Subgroup G`. -/
theorem measurable_coSpectralRadius [Countable G] (S : Finset G) :
    Measurable (fun H : Subgroup G ↦ H.coSpectralRadius S) :=
  (lowerSemicontinuous_coSpectralRadius S).measurable

/-- For any countable group `G`, the set of co-amenable subgroups is measurable in the Chabauty
measurable space on `Subgroup G`. -/
theorem measurableSet_isCoamenable [Countable G] :
    MeasurableSet {H : Subgroup G | H.IsCoamenable} := by
  have hset : {H : Subgroup G | H.IsCoamenable} =
      ⋂ S : {S : Finset G // S.Nonempty ∧ ∀ s ∈ S, s⁻¹ ∈ S},
        (fun H : Subgroup G ↦ H.coSpectralRadius S.1) ⁻¹' {(1 : ℝ)} := by
    ext H
    rw [mem_ofPred_eq, H.isCoamenable_iff_forall_coSpectralRadius_eq_one, mem_iInter]
    exact ⟨fun h S ↦ h S.1 S.2.1 S.2.2, fun h S hne hsymm ↦ h ⟨S, hne, hsymm⟩⟩
  rw [hset]
  exact MeasurableSet.iInter fun S ↦
    (measurableSet_singleton (1 : ℝ)).preimage (measurable_coSpectralRadius S.1)

/-- Conjugation by `c : ConjAct G` preserves `Subgroup.coSpectralRadius`. -/
@[simp]
theorem coSpectralRadius_conjAct_smul (c : ConjAct G) (H : Subgroup G) (S : Finset G) :
    (c • H).coSpectralRadius S = H.coSpectralRadius S := by
  have heq : c • H = MulAut.conj (ConjAct.ofConjAct c) • H := by
    ext x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ← map_inv, MulAut.smul_def, MulAut.conj_apply, ← ConjAct.toConjAct_ofConjAct c,
      ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul, ConjAct.ofConjAct_toConjAct]
  rw [heq, coSpectralRadius_conj]

end CoSpectralRadiusChabauty

/-- A co-amenable invariant random subgroup of a group `G` is an invariant random subgroup `μ` on
`Subgroup G` that is concentrated on co-amenable subgroups (`∀ᵐ H ∂μ, H.IsCoamenable`). -/
class IsCoamenableIRS (G : Type*) [Group G] (μ : Measure (Subgroup G)) : Prop
    extends IsInvariantRandomSubgroup G μ where
  /-- Almost every subgroup sampled from `μ` is co-amenable in `G`. -/
  ae_isCoamenable : ∀ᵐ H ∂μ, H.IsCoamenable

section CoamenableIRS

variable {G : Type*} [Group G]

/-- Definitional characterization of `Subgroup.IsCoamenableIRS`. -/
theorem isCoamenableIRS_def {μ : Measure (Subgroup G)} :
    IsCoamenableIRS G μ ↔ IsInvariantRandomSubgroup G μ ∧ ∀ᵐ H ∂μ, H.IsCoamenable :=
  ⟨fun h ↦ ⟨h.toIsInvariantRandomSubgroup, h.ae_isCoamenable⟩, fun ⟨_, hae⟩ ↦ ⟨hae⟩⟩

@[simp, grind =]
theorem isCoamenableIRS_iff {μ : Measure (Subgroup G)} :
    IsCoamenableIRS G μ ↔ IsInvariantRandomSubgroup G μ ∧ ∀ᵐ H ∂μ, H.IsCoamenable :=
  isCoamenableIRS_def

/-- For a countable group `G`, a measure `μ` on `Subgroup G` is a co-amenable IRS if and only if
`μ` is an IRS and assigns measure `1` to `{H : Subgroup G | H.IsCoamenable}`. -/
theorem isCoamenableIRS_iff_measure_eq_one [Countable G] {μ : Measure (Subgroup G)} :
    IsCoamenableIRS G μ ↔
      IsInvariantRandomSubgroup G μ ∧ μ {H : Subgroup G | H.IsCoamenable} = 1 := by
  rw [isCoamenableIRS_def]
  refine and_congr_right fun hIRS ↦ ?_
  let _ := hIRS.toIsProbabilityMeasure
  rw [ae_iff]
  exact prob_compl_eq_zero_iff measurableSet_isCoamenable

/-- For any normal subgroup `N` of a countable group `G`, the Dirac measure `Measure.dirac N` is a
co-amenable IRS if and only if `N` is co-amenable in `G`. -/
theorem isCoamenableIRS_dirac_of_normal_iff [Countable G] (N : Subgroup G) [N.Normal] :
    IsCoamenableIRS G (Measure.dirac N) ↔ N.IsCoamenable := by
  have hIRS : IsInvariantRandomSubgroup G (Measure.dirac N) :=
    isInvariantRandomSubgroup_dirac_of_normal N
  rw [isCoamenableIRS_def, ae_dirac_iff measurableSet_isCoamenable]
  exact ⟨fun h ↦ h.2, fun hN ↦ ⟨hIRS, hN⟩⟩

/-- For any countable group `G`, the Dirac measure `Measure.dirac ⊤` at the whole group is a
co-amenable IRS. -/
theorem isCoamenableIRS_dirac_top [Countable G] :
    IsCoamenableIRS G (Measure.dirac (⊤ : Subgroup G)) :=
  (isCoamenableIRS_dirac_of_normal_iff ⊤).mpr isCoamenable_top

/-- For any ergodic invariant random subgroup `μ` of a countable group `G` and any finite subset
`S : Finset G`, the co-spectral radius `H.coSpectralRadius S` is `μ`-almost everywhere constant. -/
theorem exists_ae_eq_const_coSpectralRadius_of_isErgodicIRS [Countable G]
    (μ : Measure (Subgroup G)) [IsErgodicIRS G μ] (S : Finset G) :
    ∃ c : ℝ, ∀ᵐ H ∂μ, H.coSpectralRadius S = c :=
  exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU ↦
    eventuallyEmptyOrUniv_iff.mp <|
      ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := ConjAct G) (μ := μ)
        (hU.preimage (measurable_coSpectralRadius S)) fun c ↦ by
        rw [show (c • ·) ⁻¹' ((fun H : Subgroup G ↦ H.coSpectralRadius S) ⁻¹' U) =
            (fun H : Subgroup G ↦ H.coSpectralRadius S) ⁻¹' U by ext H; simp]

end CoamenableIRS

section CoamenableIRSWitnesses

private lemma countable_freeGroup {α : Type*} [Countable α] : Countable (FreeGroup α) := by
  classical
  exact FreeGroup.toWord_injective.countable

/-- Positive witness on the nontrivial non-amenable group `FreeGroup (Fin 2)`: the Dirac measure at
`⊤` is a co-amenable IRS. -/
theorem isCoamenableIRS_dirac_top_freeGroup_fin_two :
    IsCoamenableIRS (FreeGroup (Fin 2)) (Measure.dirac (⊤ : Subgroup (FreeGroup (Fin 2)))) := by
  have _ : Countable (FreeGroup (Fin 2)) := countable_freeGroup
  exact isCoamenableIRS_dirac_top

/-- Positive proper-subgroup witness on `FreeGroup (Fin 2)`: the Dirac measure at the index-`2`
normal subgroup `Subgroup.freeGroupParitySubgroup` is a co-amenable IRS. -/
theorem isCoamenableIRS_dirac_freeGroupParitySubgroup :
    IsCoamenableIRS (FreeGroup (Fin 2)) (Measure.dirac freeGroupParitySubgroup) := by
  have _ : Countable (FreeGroup (Fin 2)) := countable_freeGroup
  have _ : freeGroupParitySubgroup.Normal :=
    freeGroupParitySubgroup_def ▸ freeGroupParityHom.normal_ker
  exact (isCoamenableIRS_dirac_of_normal_iff freeGroupParitySubgroup).mpr
    isCoamenable_freeGroupParitySubgroup

/-- Negative witness on the nontrivial group `FreeGroup (Fin 2)`: the Dirac measure at the trivial
subgroup `⊥` is an ergodic IRS that is not a co-amenable IRS. -/
theorem not_isCoamenableIRS_dirac_bot_freeGroup_fin_two :
    IsErgodicIRS (FreeGroup (Fin 2)) (Measure.dirac (⊥ : Subgroup (FreeGroup (Fin 2)))) ∧
      ¬ IsCoamenableIRS (FreeGroup (Fin 2))
          (Measure.dirac (⊥ : Subgroup (FreeGroup (Fin 2)))) := by
  have _ : Countable (FreeGroup (Fin 2)) := countable_freeGroup
  exact ⟨isErgodicIRS_dirac_of_normal ⊥, fun h ↦
    not_isCoamenable_bot_freeGroup ((isCoamenableIRS_dirac_of_normal_iff ⊥).mp h)⟩

end CoamenableIRSWitnesses

end Subgroup
