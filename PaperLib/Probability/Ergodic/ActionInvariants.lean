/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.QuasiErgodicMarkov
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.SetAlgebra

import Mathlib.MeasureTheory.Measure.MeasuredSets
import TauCeti.MeasureTheory.Group.CountableAction
import TauCeti.MeasureTheory.Group.ErgodicExtreme

/-!
# Action-Invariant σ-Algebras and Alaoglu–Birkhoff Projection Criteria

This file develops the invariant $\sigma$-algebra of a measurable scalar or additive action and the
$L^2$-projection criteria underlying ergodic decomposition for countable group actions:

1. **Action-invariant $\sigma$-algebras (`MeasurableSpace.smulInvariants` from
   `PaperLib.Dynamics.Ergodic.QuasiErgodicMarkov` and `MeasurableSpace.vaddInvariants`)**:
   sub-$\sigma$-algebras of measurable sets strictly invariant under every group element,
   coinciding with $\bigsqcap_{g \in G} \mathcal{I}_g$ when $G$ is nonempty, together with
   `IterateMulAct`/`IterateAddAct` and `Multiplicative` bridges.
2. **Countable-group ergodicity and measurable representatives**: testing `ErgodicSMul` /
   `ErgodicVAdd` on `smulInvariants` / `vaddInvariants` and constructing strictly invariant
   measurable representatives of almost-invariant real observables.
3. **Alaoglu–Birkhoff $L^2$ projection and rational convex approximations**: characterizing the
   orthogonal projection onto the fixed subspace of the Koopman action on $L^2(\nu)$ as the
   unique norm-minimizer in the closed convex hull of orbit translates, giving Giry-measurable
   near-minimizing rational convex combinations and a generating set-algebra projection criterion
   for `ErgodicSMul`.

## Main declarations

* `MeasurableSpace.vaddInvariants`: invariant $\sigma$-algebra of an additive action (extending
  `MeasurableSpace.smulInvariants`).
* `MeasureTheory.measurableConstSMul_multiplicative`,
  `MeasureTheory.smulInvariantMeasure_multiplicative_iff`,
  `MeasureTheory.ergodicSMul_multiplicative_iff`: multiplicative/additive action transport bridges.
* `ErgodicSMul.iff_forall_measurableSet_smulInvariants`,
  `ErgodicVAdd.iff_forall_measurableSet_vaddInvariants`: testing ergodicity of a countable group
  action on the invariant $\sigma$-algebra.
* `MeasureTheory.aestronglyMeasurable_smulInvariants_iff_forall_comp_ae_eq`,
  `MeasureTheory.aestronglyMeasurable_vaddInvariants_iff_forall_comp_ae_eq`: invariant
  measurable representative of an almost-invariant real observable.
* `MeasureTheory.koopmanFixedSubmodule`, `MeasureTheory.indicatorLp`,
  `MeasureTheory.indicatorLp_def`, `MeasureTheory.convexEvalLp`, `MeasureTheory.convexEvalLp_def`,
  `MeasureTheory.convexEval_approx_starProjection`, `MeasureTheory.measurable_nearMinIdx`,
  `MeasureTheory.tendsto_convexEvalLp_nearMin_starProjection`,
  `MeasureTheory.ae_tendsto_nearMin_starProjection`: Alaoglu–Birkhoff $L^2$-projection and
  near-minimizer convergence infrastructure for countable group actions.
* `MeasureTheory.starProjection_indicatorLp_ae_eq_const_of_ergodicSMul`,
  `MeasureTheory.ergodicSMul_of_forall_starProjection_const`,
  `MeasureTheory.ergodicSMul_iff_forall_starProjection_const`,
  `MeasureTheory.norm_sq_starProjection_indicatorLp_eq_iff_ae_const`,
  `MeasureTheory.ergodicSMul_iff_forall_norm_sq_starProjection_eq`,
  `MeasureTheory.ergodicSMul_of_forall_approx_convexEval`: generating set-algebra projection and
  rational convex approximation criteria for countable-group ergodicity.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Pointwise Topology InnerProductSpace

/-! ### Action-Invariant σ-Algebras -/

namespace MeasurableSpace

section Basic

variable {G α : Type*}

/-- The $\sigma$-algebra of measurable sets strictly invariant under every additive translation
`x ↦ g +ᵥ x` (`g : G`). -/
@[instance_reducible]
def vaddInvariants (G : Type*) {α : Type*} [VAdd G α] [m : MeasurableSpace α] :
    MeasurableSpace α :=
  { m ⊓ ⟨fun s ↦ ∀ g : G, (g +ᵥ ·) ⁻¹' s = s,
      by simp, fun _ hs g ↦ by simp [hs g], fun _ hf g ↦ by simp [hf]⟩ with
    MeasurableSet' := fun s ↦ MeasurableSet[m] s ∧ ∀ g : G, (g +ᵥ ·) ⁻¹' s = s }

/-- A set is `smulInvariants G α`-measurable iff it is ambient-measurable and `g • ·`-fixed. -/
theorem measurableSet_smulInvariants (G : Type*) {α : Type*} [SMul G α] [MeasurableSpace α]
    {s : Set α} :
    MeasurableSet[smulInvariants G α] s ↔ MeasurableSet s ∧ ∀ g : G, (g • ·) ⁻¹' s = s :=
  measurableSet_smulInvariants_iff G α

/-- A set is `vaddInvariants G`-measurable iff it is ambient-measurable and `g +ᵥ ·`-fixed. -/
@[simp]
theorem measurableSet_vaddInvariants (G : Type*) {α : Type*} [VAdd G α] [MeasurableSpace α]
    {s : Set α} :
    MeasurableSet[vaddInvariants G] s ↔ MeasurableSet s ∧ ∀ g : G, (g +ᵥ ·) ⁻¹' s = s :=
  Iff.rfl

/-- Definitional characterization of `MeasurableSpace.vaddInvariants`. -/
theorem vaddInvariants_def (G : Type*) {α : Type*} [VAdd G α] [m : MeasurableSpace α] :
    ∀ s : Set α, MeasurableSet[vaddInvariants G] s ↔
      MeasurableSet[m] s ∧ ∀ g : G, (g +ᵥ ·) ⁻¹' s = s := fun _ ↦ Iff.rfl

/-- `vaddInvariants G` is a sub-$\sigma$-algebra of the ambient measurable space. -/
theorem vaddInvariants_le (G : Type*) {α : Type*} [VAdd G α] [m : MeasurableSpace α] :
    vaddInvariants G (α := α) ≤ m := fun _ hs ↦ hs.1

/-- `smulInvariants G α` is contained in `invariants (g • ·)` for every `g : G`. -/
theorem smulInvariants_le_invariants (G : Type*) [SMul G α] [MeasurableSpace α] (g : G) :
    smulInvariants G α ≤ invariants (fun x : α ↦ g • x) := fun _ hs ↦ ⟨hs.1, hs.2 g⟩

/-- `vaddInvariants G` is contained in `invariants (g +ᵥ ·)` for every `g : G`. -/
theorem vaddInvariants_le_invariants (G : Type*) [VAdd G α] [MeasurableSpace α] (g : G) :
    vaddInvariants G (α := α) ≤ invariants (fun x : α ↦ g +ᵥ x) := fun _ hs ↦ ⟨hs.1, hs.2 g⟩

/-- For any nonempty `G`, `smulInvariants G α` equals `⨅ g : G, invariants (g • ·)`. -/
theorem smulInvariants_eq_iInf (G : Type*) [Nonempty G] [SMul G α] [MeasurableSpace α] :
    smulInvariants G α = ⨅ g : G, invariants (fun x : α ↦ g • x) := by
  refine le_antisymm (le_iInf fun g ↦ smulInvariants_le_invariants G g) fun s hs ↦ ?_
  rw [measurableSet_iInf] at hs; obtain ⟨g₀⟩ := ‹Nonempty G›; exact ⟨(hs g₀).1, fun g ↦ (hs g).2⟩

/-- For any nonempty `G`, `vaddInvariants G` equals `⨅ g : G, invariants (g +ᵥ ·)`. -/
theorem vaddInvariants_eq_iInf (G : Type*) [Nonempty G] [VAdd G α] [MeasurableSpace α] :
    vaddInvariants G (α := α) = ⨅ g : G, invariants (fun x : α ↦ g +ᵥ x) := by
  refine le_antisymm (le_iInf fun g ↦ vaddInvariants_le_invariants G g) fun s hs ↦ ?_
  rw [measurableSet_iInf] at hs; obtain ⟨g₀⟩ := ‹Nonempty G›; exact ⟨(hs g₀).1, fun g ↦ (hs g).2⟩

/-- Characterization of measurability with respect to `smulInvariants G α` on the domain. -/
theorem measurable_smulInvariants_dom {β : Type*} [SMul G α] [MeasurableSpace α]
    [MeasurableSpace β] {f : α → β} : Measurable[smulInvariants G α] f ↔
      Measurable f ∧ ∀ (g : G) (s : Set β), MeasurableSet s → (f ∘ (g • ·)) ⁻¹' s = f ⁻¹' s :=
  ⟨fun hf ↦ ⟨hf.mono (smulInvariants_le G α) le_rfl, fun g s hs ↦ (hf hs).2 g⟩,
    fun ⟨hf, hinv⟩ s hs ↦ ⟨hf hs, fun g ↦ by simpa only [Set.preimage_comp] using hinv g s hs⟩⟩

/-- Characterization of measurability with respect to `vaddInvariants G` on the domain. -/
theorem measurable_vaddInvariants_dom {β : Type*} [VAdd G α] [MeasurableSpace α]
    [MeasurableSpace β] {f : α → β} : Measurable[vaddInvariants G] f ↔
      Measurable f ∧ ∀ (g : G) (s : Set β), MeasurableSet s → (f ∘ (g +ᵥ ·)) ⁻¹' s = f ⁻¹' s :=
  ⟨fun hf ↦ ⟨hf.mono (vaddInvariants_le G) le_rfl, fun g s hs ↦ (hf hs).2 g⟩,
    fun ⟨hf, hinv⟩ s hs ↦ ⟨hf hs, fun g ↦ by simpa only [Set.preimage_comp] using hinv g s hs⟩⟩

/-- A `vaddInvariants G`-measurable map into a measurable-singleton space is `g +ᵥ ·`-invariant. -/
theorem comp_vadd_eq_of_measurable_vaddInvariants {β : Type*} [VAdd G α] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] {f : α → β}
    (hf : Measurable[vaddInvariants G] f) (g : G) : f ∘ (g +ᵥ ·) = f := by
  ext x; have hmem : x ∈ f ⁻¹' {f x} := rfl
  rw [← (measurable_vaddInvariants_dom.mp hf).2 g {f x} (measurableSet_singleton (f x))] at hmem
  exact hmem

/-- Pointwise invariance of a `smulInvariants G α`-measurable map. -/
theorem smul_eq_of_measurable_smulInvariants {β : Type*} [SMul G α] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] {f : α → β}
    (hf : Measurable[smulInvariants G α] f) (g : G) (x : α) : f (g • x) = f x :=
  comp_smul_eq_of_measurable_smulInvariants hf g x

/-- Pointwise invariance of a `vaddInvariants G`-measurable map to a measurable-singleton space. -/
theorem vadd_eq_of_measurable_vaddInvariants {β : Type*} [VAdd G α] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] {f : α → β}
    (hf : Measurable[vaddInvariants G] f) (g : G) (x : α) : f (g +ᵥ x) = f x :=
  congrFun (comp_vadd_eq_of_measurable_vaddInvariants hf g) x

/-- If every `g : G` acts trivially on `α`, `smulInvariants G α` equals the ambient space. -/
theorem smulInvariants_eq_self_of_forall_smul_eq (G : Type*) [SMul G α] [m : MeasurableSpace α]
    (h : ∀ (g : G) (x : α), g • x = x) : smulInvariants G α = m :=
  le_antisymm (smulInvariants_le G α) fun _ hs ↦ ⟨hs, fun g ↦ by ext x; simp [h g x]⟩

/-- If every `g : G` acts trivially on `α`, `vaddInvariants G` equals the ambient space. -/
theorem vaddInvariants_eq_self_of_forall_vadd_eq (G : Type*) [VAdd G α] [m : MeasurableSpace α]
    (h : ∀ (g : G) (x : α), g +ᵥ x = x) : vaddInvariants G (α := α) = m :=
  le_antisymm (vaddInvariants_le G) fun _ hs ↦ ⟨hs, fun g ↦ by ext x; simp [h g x]⟩

/-- For `T : α → α`, `smulInvariants (IterateMulAct T) α` equals `MeasurableSpace.invariants T`. -/
theorem smulInvariants_iterateMulAct [MeasurableSpace α] (T : α → α) :
    smulInvariants (IterateMulAct T) α = invariants T := by
  ext s; simp only [measurableSet_smulInvariants, measurableSet_invariants]
  refine ⟨fun ⟨hs, h⟩ ↦ ⟨hs, h (IterateMulAct.mk 1)⟩, fun ⟨hs, h⟩ ↦ ⟨hs, fun g ↦ ?_⟩⟩
  change (T^[g.val]) ⁻¹' s = s; rw [Set.preimage_iterate_eq]; exact Function.IsFixedPt.iterate h _

/-- For `T : α → α`, `vaddInvariants (IterateAddAct T)` equals `MeasurableSpace.invariants T`. -/
theorem vaddInvariants_iterateAddAct [MeasurableSpace α] (T : α → α) :
    vaddInvariants (IterateAddAct T) (α := α) = invariants T := by
  ext s; simp only [measurableSet_vaddInvariants, measurableSet_invariants]
  refine ⟨fun ⟨hs, h⟩ ↦ ⟨hs, h (IterateAddAct.mk 1)⟩, fun ⟨hs, h⟩ ↦ ⟨hs, fun g ↦ ?_⟩⟩
  change (T^[g.val]) ⁻¹' s = s; rw [Set.preimage_iterate_eq]; exact Function.IsFixedPt.iterate h _

/-- `vaddInvariants G` coincides with `smulInvariants (Multiplicative G) α`. -/
theorem vaddInvariants_eq_smulInvariants_multiplicative (G : Type*) [VAdd G α] [MeasurableSpace α] :
    vaddInvariants G (α := α) = smulInvariants (Multiplicative G) α := by
  ext s; simp only [measurableSet_vaddInvariants, measurableSet_smulInvariants]; rfl

end Basic

end MeasurableSpace

namespace MeasureTheory

section ActionBridges

variable {G Ω : Type*}

private lemma countable_multiplicative [Countable G] : Countable (Multiplicative G) :=
  Multiplicative.toAdd.injective.countable

/-- Transport `MeasurableConstVAdd` to `MeasurableConstSMul (Multiplicative G)`. -/
theorem measurableConstSMul_multiplicative [AddGroup G] [AddAction G Ω]
    [MeasurableSpace Ω] [MeasurableConstVAdd G Ω] :
    MeasurableConstSMul (Multiplicative G) Ω :=
  ⟨fun g ↦ measurable_const_vadd g.toAdd⟩

/-- Transport `VAddInvariantMeasure` across `Multiplicative`. -/
theorem smulInvariantMeasure_multiplicative_iff [AddGroup G] [AddAction G Ω]
    [MeasurableSpace Ω] {μ : Measure Ω} :
    SMulInvariantMeasure (Multiplicative G) Ω μ ↔ VAddInvariantMeasure G Ω μ :=
  ⟨fun h ↦ ⟨fun g _ hs ↦ h.measure_preimage_smul (Multiplicative.ofAdd g) hs⟩,
   fun h ↦ ⟨fun g _ hs ↦ h.measure_preimage_vadd g.toAdd hs⟩⟩

/-- Transport `ErgodicVAdd` across `Multiplicative`. -/
theorem ergodicSMul_multiplicative_iff [AddGroup G] [AddAction G Ω]
    [MeasurableSpace Ω] {μ : Measure Ω} :
    ErgodicSMul (Multiplicative G) Ω μ ↔ ErgodicVAdd G Ω μ :=
  ⟨fun h ↦
    { toVAddInvariantMeasure := smulInvariantMeasure_multiplicative_iff.mp h.toSMulInvariantMeasure
      aeconst_of_forall_preimage_vadd_ae_eq := fun hs hinv ↦
        h.aeconst_of_forall_preimage_smul_ae_eq hs fun g ↦ hinv g.toAdd },
   fun h ↦
    { toSMulInvariantMeasure := smulInvariantMeasure_multiplicative_iff.mpr h.toVAddInvariantMeasure
      aeconst_of_forall_preimage_smul_ae_eq := fun hs hinv ↦
        h.aeconst_of_forall_preimage_vadd_ae_eq hs fun g ↦ hinv (Multiplicative.ofAdd g) }⟩

end ActionBridges

end MeasureTheory

/-! ### Countable-Group Invariant σ-Algebra Equivalences -/

namespace ErgodicSMul

variable {G Ω : Type*} [Group G] [Countable G] [MeasurableSpace Ω] [MulAction G Ω]
  [MeasurableConstSMul G Ω] {μ : Measure Ω}

/-- **Testing ergodicity on the action-invariant $\sigma$-algebra.** For a countable group
acting measurably and preserving $\mu$, the action is ergodic iff every
`smulInvariants G Ω`-measurable set is null or conull. -/
theorem iff_forall_measurableSet_smulInvariants [SMulInvariantMeasure G Ω μ] :
    ErgodicSMul G Ω μ ↔
      ∀ s : Set Ω, MeasurableSet[MeasurableSpace.smulInvariants G Ω] s →
        EventuallyEmptyOrUniv s (ae μ) :=
  TauCeti.MeasureTheory.ergodicSMul_iff_forall_smul_invariant.trans
    ⟨fun h s hs ↦ h s hs.1 hs.2, fun h s hs hinv ↦ h s ⟨hs, hinv⟩⟩

/-- **Probability zero-one characterization of countable-group ergodicity.** An invariant
probability measure for a countable group action is ergodic iff every
`smulInvariants G Ω`-measurable event has probability $0$ or $1$. -/
theorem iff_forall_measurableSet_smulInvariants_zero_or_one [IsProbabilityMeasure μ]
    [SMulInvariantMeasure G Ω μ] :
    ErgodicSMul G Ω μ ↔
      ∀ s : Set Ω, MeasurableSet[MeasurableSpace.smulInvariants G Ω] s → μ s = 0 ∨ μ s = 1 := by
  rw [iff_forall_measurableSet_smulInvariants]
  refine forall_congr' fun s ↦ imp_congr_right fun hs ↦ ?_
  rw [eventuallyEmptyOrUniv_iff]
  simp only [ae_iff, not_not]
  change μ sᶜ = 0 ∨ μ s = 0 ↔ μ s = 0 ∨ μ s = 1
  rw [measure_compl hs.1 (measure_ne_top μ s), measure_univ]
  constructor
  · rintro (h1 | h0)
    · exact Or.inr (le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp h1))
    · exact Or.inl h0
  · rintro (h0 | h1)
    · exact Or.inr h0
    · left; simp [h1]

end ErgodicSMul

namespace ErgodicVAdd

variable {G Ω : Type*} [AddGroup G] [Countable G] [MeasurableSpace Ω] [AddAction G Ω]
  [MeasurableConstVAdd G Ω] {μ : Measure Ω}

/-- **Testing ergodicity on the additive action-invariant $\sigma$-algebra.** For a countable
additive group acting measurably and preserving $\mu$, the action is ergodic iff every
`vaddInvariants G`-measurable set is null or conull. -/
theorem iff_forall_measurableSet_vaddInvariants [VAddInvariantMeasure G Ω μ] :
    ErgodicVAdd G Ω μ ↔
      ∀ s : Set Ω, MeasurableSet[MeasurableSpace.vaddInvariants G] s →
        EventuallyEmptyOrUniv s (ae μ) := by
  have _ : Countable (Multiplicative G) := countable_multiplicative
  have _ : MeasurableConstSMul (Multiplicative G) Ω := measurableConstSMul_multiplicative
  have _ : SMulInvariantMeasure (Multiplicative G) Ω μ :=
    smulInvariantMeasure_multiplicative_iff.mpr inferInstance
  rw [← ergodicSMul_multiplicative_iff, ErgodicSMul.iff_forall_measurableSet_smulInvariants,
    MeasurableSpace.vaddInvariants_eq_smulInvariants_multiplicative]

/-- **Probability zero-one characterization of countable additive-group ergodicity.** -/
theorem iff_forall_measurableSet_vaddInvariants_zero_or_one [IsProbabilityMeasure μ]
    [VAddInvariantMeasure G Ω μ] :
    ErgodicVAdd G Ω μ ↔
      ∀ s : Set Ω, MeasurableSet[MeasurableSpace.vaddInvariants G] s → μ s = 0 ∨ μ s = 1 := by
  have _ : Countable (Multiplicative G) := countable_multiplicative
  have _ : MeasurableConstSMul (Multiplicative G) Ω := measurableConstSMul_multiplicative
  have _ : SMulInvariantMeasure (Multiplicative G) Ω μ :=
    smulInvariantMeasure_multiplicative_iff.mpr inferInstance
  rw [← ergodicSMul_multiplicative_iff,
    ErgodicSMul.iff_forall_measurableSet_smulInvariants_zero_or_one,
    MeasurableSpace.vaddInvariants_eq_smulInvariants_multiplicative]

end ErgodicVAdd

namespace MeasureTheory

section InvariantFunctionCharacterization

variable {G Ω : Type*} [Group G] [Countable G] [MeasurableSpace Ω] [MulAction G Ω]
  [MeasurableConstSMul G Ω] {μ : Measure Ω}

/-- **Invariant measurable representative of an almost-invariant real observable.** For a countable
group acting measurably on $(\Omega, \mu)$ by measure-preserving maps, a real observable
`f : Ω → ℝ` is a.e. strongly measurable with respect to `smulInvariants G Ω` iff it is a.e. strongly
measurable and satisfies `f ∘ (g • ·) =ᵐ[μ] f` for every `g : G`. -/
theorem aestronglyMeasurable_smulInvariants_iff_forall_comp_ae_eq
    [SMulInvariantMeasure G Ω μ] {f : Ω → ℝ} :
    AEStronglyMeasurable[MeasurableSpace.smulInvariants G Ω] f μ ↔
      AEStronglyMeasurable f μ ∧ ∀ g : G, f ∘ (g • ·) =ᵐ[μ] f := by
  constructor
  · intro hf
    refine ⟨hf.mono (MeasurableSpace.smulInvariants_le G Ω), fun g ↦ ?_⟩
    have hsm : Measurable[MeasurableSpace.smulInvariants G Ω] (hf.mk f) :=
      hf.stronglyMeasurable_mk.measurable
    have hmk_eq : hf.mk f ∘ (g • ·) = hf.mk f :=
      funext fun x ↦ MeasurableSpace.comp_smul_eq_of_measurable_smulInvariants hsm g x
    have hqmp : QuasiMeasurePreserving (fun x : Ω ↦ g • x) μ μ :=
      (measurePreserving_smul g μ).quasiMeasurePreserving
    have hpre : f ∘ (g • ·) =ᵐ[μ] hf.mk f ∘ (g • ·) :=
      hf.ae_eq_mk.comp_tendsto hqmp.tendsto_ae
    exact hpre.trans ((EventuallyEq.of_eq hmk_eq).trans hf.ae_eq_mk.symm)
  · rintro ⟨hf, hinv⟩
    let g0 : Ω → ℝ := hf.mk f
    have hg0_meas : Measurable g0 := hf.stronglyMeasurable_mk.measurable
    have hg0_inv : ∀ γ : G, g0 ∘ (γ • ·) =ᵐ[μ] g0 := fun γ ↦ by
      have hqmp : QuasiMeasurePreserving (fun x : Ω ↦ γ • x) μ μ :=
        (measurePreserving_smul γ μ).quasiMeasurePreserving
      have hcomp := hf.ae_eq_mk.comp_tendsto hqmp.tendsto_ae
      exact hcomp.symm.trans ((hinv γ).trans hf.ae_eq_mk)
    let g' : Ω → ℝ := fun ω ↦ (⨆ γ : G, (g0 (γ • ω) : EReal)).toReal
    have hg'_meas : Measurable g' := by
      refine measurable_ereal_toReal.comp (Measurable.iSup fun γ ↦ ?_)
      exact measurable_coe_real_ereal.comp (hg0_meas.comp (measurable_const_smul γ))
    have hg'_inv : ∀ γ₀ : G, g' ∘ (γ₀ • ·) = g' := fun γ₀ ↦ by
      ext ω
      dsimp only [Function.comp_apply, g']
      congr 1
      have hmul : (fun γ : G ↦ (g0 (γ • (γ₀ • ω)) : EReal)) =
          fun γ : G ↦ (g0 ((γ * γ₀) • ω) : EReal) := by
        funext γ; rw [smul_smul]
      rw [hmul]
      exact (Equiv.mulRight γ₀).iSup_congr fun _ ↦ rfl
    have hg'_smul_meas : Measurable[MeasurableSpace.smulInvariants G Ω] g' := by
      rw [MeasurableSpace.measurable_smulInvariants_dom]
      refine ⟨hg'_meas, fun γ s _ ↦ ?_⟩
      rw [hg'_inv γ]
    have hae : g' =ᵐ[μ] f := by
      have hall : ∀ᵐ ω ∂μ, ∀ γ : G, g0 (γ • ω) = g0 ω := ae_all_iff.mpr hg0_inv
      have hgg0 : g' =ᵐ[μ] g0 := by
        filter_upwards [hall] with ω hω
        dsimp only [g']
        have hconst : (fun γ : G ↦ (g0 (γ • ω) : EReal)) = fun _ : G ↦ (g0 ω : EReal) :=
          funext fun γ ↦ congrArg (fun r : ℝ ↦ (r : EReal)) (hω γ)
        rw [hconst, iSup_const, EReal.toReal_coe]
      exact hgg0.trans hf.ae_eq_mk.symm
    exact hg'_smul_meas.stronglyMeasurable.aestronglyMeasurable.congr hae

end InvariantFunctionCharacterization

section VAddInvariantFunctionCharacterization

variable {G Ω : Type*} [AddGroup G] [Countable G] [MeasurableSpace Ω] [AddAction G Ω]
  [MeasurableConstVAdd G Ω] {μ : Measure Ω}

/-- **Invariant measurable representative of an almost-invariant real observable (additive
version).** -/
theorem aestronglyMeasurable_vaddInvariants_iff_forall_comp_ae_eq
    [VAddInvariantMeasure G Ω μ] {f : Ω → ℝ} :
    AEStronglyMeasurable[MeasurableSpace.vaddInvariants G] f μ ↔
      AEStronglyMeasurable f μ ∧ ∀ g : G, f ∘ (g +ᵥ ·) =ᵐ[μ] f := by
  have _ : Countable (Multiplicative G) := countable_multiplicative
  have _ : MeasurableConstSMul (Multiplicative G) Ω := measurableConstSMul_multiplicative
  have _ : SMulInvariantMeasure (Multiplicative G) Ω μ :=
    smulInvariantMeasure_multiplicative_iff.mpr inferInstance
  rw [MeasurableSpace.vaddInvariants_eq_smulInvariants_multiplicative,
    aestronglyMeasurable_smulInvariants_iff_forall_comp_ae_eq]
  refine and_congr_right fun _ ↦ ⟨fun h g ↦ h (Multiplicative.ofAdd g), fun h g ↦ h g.toAdd⟩

end VAddInvariantFunctionCharacterization

end MeasureTheory

/-! ### Alaoglu–Birkhoff Convex-Hull Projection and Ergodicity Criterion -/

namespace MeasureTheory

section AlaogluBirkhoff

/-- Rational convex combination weights supported on a finite subset of `G`. -/
abbrev RatConvexCoeff (G : Type*) :=
  { c : G →₀ ℚ // (∀ g : G, 0 ≤ c g) ∧ c.sum (fun _ q ↦ q) = 1 }

/-- `RatConvexCoeff G` is nonempty whenever `G` has `1`. -/
lemma nonempty_ratConvexCoeff (G : Type*) [One G] : Nonempty (RatConvexCoeff G) :=
  ⟨⟨Finsupp.single (1 : G) (1 : ℚ),
    fun g ↦ by by_cases hg : g = 1 <;> simp [hg], by simp⟩⟩

/-- Evaluate a rational convex combination of `G`-translates of the indicator of `A`. -/
def convexEval {G Ω : Type*} [SMul G Ω] (A : Set Ω) (c : RatConvexCoeff G) (y : Ω) : ℝ :=
  c.1.sum fun g q ↦ (q : ℝ) * A.indicator (fun _ ↦ (1 : ℝ)) (g • y)

/-- Definitional expansion of `MeasureTheory.convexEval`. -/
theorem convexEval_def {G Ω : Type*} [SMul G Ω] (A : Set Ω) (c : RatConvexCoeff G) (y : Ω) :
    convexEval A c y = ∑ g ∈ c.1.support, (c.1 g : ℝ) * A.indicator (fun _ ↦ (1 : ℝ)) (g • y) :=
  rfl

/-- Measurability of `convexEval A c` for measurable `A`. -/
lemma measurable_convexEval {G Ω : Type*} [MeasurableSpace Ω] [SMul G Ω]
    [MeasurableConstSMul G Ω] {A : Set Ω} (hA : MeasurableSet A) (c : RatConvexCoeff G) :
    Measurable (convexEval A c) := by
  simp_rw [funext (convexEval_def A c)]
  refine Finset.measurable_sum c.1.support fun g _ ↦ ?_
  exact measurable_const.mul ((measurable_const.indicator hA).comp (measurable_const_smul g))

/-- Pointwise `[0, 1]` bounds on `convexEval A c`. -/
lemma convexEval_nonneg_and_le_one {G Ω : Type*} [SMul G Ω] (A : Set Ω)
    (c : RatConvexCoeff G) (y : Ω) :
    0 ≤ convexEval A c y ∧ convexEval A c y ≤ 1 := by
  rw [convexEval_def]
  have hsum_one : ∑ g ∈ c.1.support, (c.1 g : ℝ) = 1 := by
    have hq : ∑ g ∈ c.1.support, c.1 g = 1 := c.2.2
    exact_mod_cast hq
  refine ⟨Finset.sum_nonneg fun g _ ↦ mul_nonneg (Rat.cast_nonneg.mpr (c.2.1 g)) ?_, ?_⟩
  · by_cases hmem : g • y ∈ A <;> simp [hmem]
  · calc
      ∑ g ∈ c.1.support, (c.1 g : ℝ) * A.indicator (fun _ ↦ (1 : ℝ)) (g • y)
          ≤ ∑ g ∈ c.1.support, (c.1 g : ℝ) * 1 := by
            refine Finset.sum_le_sum fun g _ ↦
              mul_le_mul_of_nonneg_left ?_ (Rat.cast_nonneg.mpr (c.2.1 g))
            by_cases hmem : g • y ∈ A <;> simp [hmem]
      _ = 1 := by simp [hsum_one]

/-- Indicator of a measurable set `A` embedded into `Lp ℝ 2 ν`. -/
def indicatorLp {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] {A : Set Ω} (hA : MeasurableSet A) : Lp ℝ 2 ν :=
  (memLp_indicator_const 2 hA.nullMeasurableSet (1 : ℝ) (.inr (measure_ne_top ν A))).toLp
    (A.indicator (fun _ ↦ (1 : ℝ)))

/-- Definitional characterization of `MeasureTheory.indicatorLp`. -/
theorem indicatorLp_def {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] {A : Set Ω} (hA : MeasurableSet A) :
    indicatorLp ν hA =
      (memLp_indicator_const 2 hA.nullMeasurableSet (1 : ℝ) (.inr (measure_ne_top ν A))).toLp
        (A.indicator (fun _ ↦ (1 : ℝ))) :=
  rfl

/-- A.e. formula for `indicatorLp`. -/
lemma coeFn_indicatorLp {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    {A : Set Ω} (hA : MeasurableSet A) :
    (indicatorLp ν hA : Ω → ℝ) =ᵐ[ν] A.indicator (fun _ ↦ (1 : ℝ)) :=
  MemLp.coeFn_toLp _

/-- Fixed-point closed subspace of the Koopman `G`-action on `Lp ℝ 2 ν`. -/
def koopmanFixedSubmodule {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    [MulAction G Ω] [MeasurableConstSMul G Ω] (ν : Measure Ω) [SMulInvariantMeasure G Ω ν] :
    Submodule ℝ (Lp ℝ 2 ν) :=
  ⨅ g : G, LinearMap.eqLocus (Lp.compMeasurePreservingₗ ℝ (fun y : Ω ↦ g • y)
    (measurePreserving_smul g ν)) LinearMap.id

/-- Definitional expansion of `MeasureTheory.koopmanFixedSubmodule`. -/
theorem koopmanFixedSubmodule_def {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    [MulAction G Ω] [MeasurableConstSMul G Ω] (ν : Measure Ω) [SMulInvariantMeasure G Ω ν] :
    koopmanFixedSubmodule (G := G) ν =
      ⨅ g : G, LinearMap.eqLocus (Lp.compMeasurePreservingₗ ℝ (fun y : Ω ↦ g • y)
        (measurePreserving_smul g ν)) LinearMap.id :=
  rfl

/-- Membership characterization for `koopmanFixedSubmodule`. -/
@[simp]
lemma mem_koopmanFixedSubmodule_iff {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    [MulAction G Ω] [MeasurableConstSMul G Ω] {ν : Measure Ω} [SMulInvariantMeasure G Ω ν]
    {u : Lp ℝ 2 ν} :
    u ∈ koopmanFixedSubmodule (G := G) ν ↔
      ∀ g : G, Lp.compMeasurePreserving (fun y : Ω ↦ g • y) (measurePreserving_smul g ν) u = u := by
  simp [koopmanFixedSubmodule_def, Submodule.mem_iInf, LinearMap.mem_eqLocus]

/-- `koopmanFixedSubmodule` is closed in `Lp ℝ 2 ν`. -/
lemma isClosed_koopmanFixedSubmodule {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    [MulAction G Ω] [MeasurableConstSMul G Ω] (ν : Measure Ω) [SMulInvariantMeasure G Ω ν] :
    IsClosed (koopmanFixedSubmodule (G := G) ν : Set (Lp ℝ 2 ν)) := by
  rw [koopmanFixedSubmodule_def, Submodule.coe_iInf]
  refine isClosed_iInter fun g ↦ ?_
  have hcont : Continuous (fun u : Lp ℝ 2 ν ↦
      Lp.compMeasurePreserving (fun y : Ω ↦ g • y) (measurePreserving_smul g ν) u) :=
    (Lp.compMeasurePreservingₗᵢ ℝ (fun y : Ω ↦ g • y) (measurePreserving_smul g ν)).continuous
  exact isClosed_eq hcont continuous_id

/-- `koopmanFixedSubmodule` admits an orthogonal projection in `Lp ℝ 2 ν`. -/
instance instHasOrthogonalProjectionKoopmanFixedSubmodule {G Ω : Type*} [Group G]
    [MeasurableSpace Ω] [MulAction G Ω] [MeasurableConstSMul G Ω] (ν : Measure Ω)
    [SMulInvariantMeasure G Ω ν] :
    (koopmanFixedSubmodule (G := G) ν).HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ (Lp ℝ 2 ν) _ _ _
    (koopmanFixedSubmodule (G := G) ν) (isClosed_koopmanFixedSubmodule (G := G) ν).completeSpace_coe

/-- Constant `Lp` functions belong to `koopmanFixedSubmodule`. -/
lemma const_mem_koopmanFixedSubmodule {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    [MulAction G Ω] [MeasurableConstSMul G Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    [SMulInvariantMeasure G Ω ν] (r : ℝ) :
    Lp.const 2 ν r ∈ koopmanFixedSubmodule (G := G) ν := by
  rw [mem_koopmanFixedSubmodule_iff]
  intro g
  ext1
  refine (Lp.coeFn_compMeasurePreserving _ _).trans ?_
  have h1 : (fun y : Ω ↦ (Lp.const 2 ν r) (g • y)) =ᵐ[ν] Function.const Ω r :=
    (measurePreserving_smul g ν).quasiMeasurePreserving.tendsto_ae.eventually
      (Lp.coeFn_const 2 ν r)
  exact h1.trans (Lp.coeFn_const 2 ν r).symm

/-- `indicatorLp` of a `smulInvariants G Ω`-measurable set belongs to `koopmanFixedSubmodule`. -/
lemma indicatorLp_mem_koopmanFixedSubmodule {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    [MulAction G Ω] [MeasurableConstSMul G Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    [SMulInvariantMeasure G Ω ν] {E : Set Ω}
    (hE : MeasurableSet[MeasurableSpace.smulInvariants G Ω] E) :
    indicatorLp ν ((MeasurableSpace.smulInvariants_le G Ω) _ hE) ∈
      koopmanFixedSubmodule (G := G) ν := by
  let hE_meas : MeasurableSet E := (MeasurableSpace.smulInvariants_le G Ω) _ hE
  rw [mem_koopmanFixedSubmodule_iff]; intro g; ext1
  have hcomp := Lp.coeFn_compMeasurePreserving (indicatorLp ν hE_meas) (measurePreserving_smul g ν)
  have hvE_ae := coeFn_indicatorLp ν hE_meas
  have hinv_pt : ∀ z : Ω, E.indicator (fun _ ↦ (1 : ℝ)) (g • z) = E.indicator (fun _ ↦ (1 : ℝ)) z :=
    fun z ↦ by
      have hmem : g • z ∈ E ↔ z ∈ E := by
        rw [← Set.mem_preimage, (MeasurableSpace.measurableSet_smulInvariants G).mp hE |>.2 g]
      by_cases hz : z ∈ E <;> simp [hz, hmem]
  have hvE_comp :=
    hvE_ae.comp_tendsto (measurePreserving_smul g ν).quasiMeasurePreserving.tendsto_ae
  filter_upwards [hcomp, hvE_comp, hvE_ae] with z hz1 hz2 hz3
  exact hz1.trans (hz2.trans ((hinv_pt z).trans hz3.symm))

/-- Integral of the Koopman orthogonal projection of `indicatorLp ν hA` equals `ν.real A`. -/
lemma integral_starProjection_indicatorLp {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    [MulAction G Ω] [MeasurableConstSMul G Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    [SMulInvariantMeasure G Ω ν] {A : Set Ω} (hA : MeasurableSet A) :
    let K := koopmanFixedSubmodule (G := G) ν
    let _ : K.HasOrthogonalProjection :=
      @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ (Lp ℝ 2 ν) _ _ _ K
        (isClosed_koopmanFixedSubmodule (G := G) ν).completeSpace_coe
    ∫ y, (K.starProjection (indicatorLp ν hA)) y ∂ν = ν.real A := by
  intro K _
  let w : Lp ℝ 2 ν := K.starProjection (indicatorLp ν hA)
  have h1_mem : Lp.const 2 ν (1 : ℝ) ∈ K := const_mem_koopmanFixedSubmodule 1
  have hinner : ⟪Lp.const 2 ν (1 : ℝ), w⟫_ℝ = ⟪Lp.const 2 ν (1 : ℝ), indicatorLp ν hA⟫_ℝ := by
    rw [show w = K.starProjection (indicatorLp ν hA) from rfl,
      ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr h1_mem]
  have hL : ⟪Lp.const 2 ν (1 : ℝ), w⟫_ℝ = ∫ y, w y ∂ν := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 ν (1 : ℝ)] with y hy
    rw [hy, RCLike.inner_apply, conj_trivial, Function.const_apply, mul_one]
  have hR : ⟪Lp.const 2 ν (1 : ℝ), indicatorLp ν hA⟫_ℝ = ν.real A := by
    rw [L2.inner_def]
    have hcongr : (fun y ↦ ⟪(Lp.const 2 ν (1 : ℝ)) y, (indicatorLp ν hA) y⟫_ℝ) =ᵐ[ν]
        A.indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [Lp.coeFn_const 2 ν (1 : ℝ), coeFn_indicatorLp ν hA] with y hy1 hyA
      rw [hy1, hyA, RCLike.inner_apply, conj_trivial, Function.const_apply, mul_one]
    rw [integral_congr_ae hcongr]
    simpa only [smul_eq_mul, mul_one] using integral_indicator_const (1 : ℝ) hA
  exact hL.symm.trans (hinner.trans hR)

/-- `convexEval A c` belongs to `L^2(ν)` for every finite measure `ν` and measurable `A`. -/
lemma memLp_convexEval {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    [MulAction G Ω] [MeasurableConstSMul G Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    {A : Set Ω} (hA : MeasurableSet A) (c : RatConvexCoeff G) :
    MemLp (convexEval A c) 2 ν :=
  MemLp.of_bound (measurable_convexEval hA c).aestronglyMeasurable 1
    (Eventually.of_forall fun y ↦ by
      have hb := convexEval_nonneg_and_le_one A c y
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact hb.2)

/-- Embed `convexEval A c` into `Lp ℝ 2 ν`. -/
def convexEvalLp {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    [MulAction G Ω] [MeasurableConstSMul G Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    {A : Set Ω} (hA : MeasurableSet A) (c : RatConvexCoeff G) : Lp ℝ 2 ν :=
  (memLp_convexEval ν hA c).toLp (convexEval A c)

/-- Definitional characterization of `MeasureTheory.convexEvalLp`. -/
theorem convexEvalLp_def {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    [MulAction G Ω] [MeasurableConstSMul G Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    {A : Set Ω} (hA : MeasurableSet A) (c : RatConvexCoeff G) :
    convexEvalLp ν hA c = (memLp_convexEval ν hA c).toLp (convexEval A c) :=
  rfl

/-- A.e. formula for `convexEvalLp`. -/
lemma coeFn_convexEvalLp {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    [MulAction G Ω] [MeasurableConstSMul G Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    {A : Set Ω} (hA : MeasurableSet A) (c : RatConvexCoeff G) :
    (convexEvalLp ν hA c : Ω → ℝ) =ᵐ[ν] convexEval A c :=
  MemLp.coeFn_toLp _

private lemma convexEvalLp_eq_sum {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    [MulAction G Ω] [MeasurableConstSMul G Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    [SMulInvariantMeasure G Ω ν] {A : Set Ω} (hA : MeasurableSet A) (c : RatConvexCoeff G) :
    convexEvalLp ν hA c =
      ∑ g ∈ c.1.support, (c.1 g : ℝ) •
        Lp.compMeasurePreserving (fun y : Ω ↦ g • y)
          (measurePreserving_smul g ν) (indicatorLp ν hA) := by
  ext1
  have hterm : ∀ g : G, (fun y : Ω ↦ ((c.1 g : ℝ) •
      Lp.compMeasurePreserving (fun y : Ω ↦ g • y)
        (measurePreserving_smul g ν) (indicatorLp ν hA)) y) =ᵐ[ν]
      fun y : Ω ↦ (c.1 g : ℝ) * A.indicator (fun _ ↦ (1 : ℝ)) (g • y) := fun g ↦ by
    have hv0 : (fun y : Ω ↦ (indicatorLp ν hA) (g • y)) =ᵐ[ν]
        fun y : Ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (g • y) :=
      (coeFn_indicatorLp ν hA).comp_tendsto
        (measurePreserving_smul g ν).quasiMeasurePreserving.tendsto_ae
    filter_upwards [Lp.coeFn_smul (c.1 g : ℝ)
        (Lp.compMeasurePreserving (fun y : Ω ↦ g • y)
          (measurePreserving_smul g ν) (indicatorLp ν hA)),
      Lp.coeFn_compMeasurePreserving (indicatorLp ν hA) (measurePreserving_smul g ν),
      hv0] with y h1 h2 h3
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, Function.comp_apply, h3]
  have hall := (ae_ball_iff c.1.support.countable_toSet).mpr fun g _ ↦ hterm g
  filter_upwards [coeFn_convexEvalLp ν hA c,
    Lp.coeFn_finsetSum c.1.support fun g ↦ (c.1 g : ℝ) •
      Lp.compMeasurePreserving (fun y : Ω ↦ g • y) (measurePreserving_smul g ν) (indicatorLp ν hA),
    hall] with y hy0 hy1 hy2
  rw [hy0, hy1, Finset.sum_apply, convexEval_def]
  exact Finset.sum_congr rfl fun g hg ↦ (hy2 g hg).symm

private lemma convexEvalLp_norm_sq_eq {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    [MulAction G Ω] [MeasurableConstSMul G Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    [SMulInvariantMeasure G Ω ν] {A : Set Ω} (hA : MeasurableSet A) (c : RatConvexCoeff G) :
    ‖convexEvalLp ν hA c‖ ^ 2 =
      ‖convexEvalLp ν hA c -
        (koopmanFixedSubmodule (G := G) ν).starProjection (indicatorLp ν hA)‖ ^ 2 +
      ‖(koopmanFixedSubmodule (G := G) ν).starProjection (indicatorLp ν hA)‖ ^ 2 := by
  let K := koopmanFixedSubmodule (G := G) ν
  let v₀ : Lp ℝ 2 ν := indicatorLp ν hA
  let w : Lp ℝ 2 ν := K.starProjection v₀
  let U : G → (Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 ν) :=
    fun g ↦ Lp.compMeasurePreservingₗᵢ ℝ (fun y : Ω ↦ g • y) (measurePreserving_smul g ν)
  have hU_w : ∀ g : G, U g w = w := fun g ↦
    (mem_koopmanFixedSubmodule_iff.mp (Submodule.starProjection_apply_mem K v₀)) g
  have hinner_g : ∀ g : G, ⟪U g v₀, w⟫_ℝ = ‖w‖ ^ 2 := fun g ↦ by
    calc ⟪U g v₀, w⟫_ℝ = ⟪U g v₀, U g w⟫_ℝ := by rw [hU_w g]
      _ = ⟪v₀ - w + w, w⟫_ℝ := by rw [(U g).inner_map_map v₀ w, sub_add_cancel]
      _ = ‖w‖ ^ 2 := by
            rw [inner_add_left, Submodule.starProjection_inner_eq_zero v₀ w
              (Submodule.starProjection_apply_mem K v₀), zero_add, real_inner_self_eq_norm_sq]
  have hinner_c : ⟪convexEvalLp ν hA c, w⟫_ℝ = ‖w‖ ^ 2 := by
    rw [convexEvalLp_eq_sum ν hA c, sum_inner]
    have hsum_one : ∑ g ∈ c.1.support, (c.1 g : ℝ) = 1 := by exact_mod_cast c.2.2
    calc ∑ g ∈ c.1.support, ⟪(c.1 g : ℝ) • U g v₀, w⟫_ℝ
        = (∑ g ∈ c.1.support, (c.1 g : ℝ)) * ‖w‖ ^ 2 := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun g _ ↦ by rw [real_inner_smul_left, hinner_g g]
      _ = ‖w‖ ^ 2 := by rw [hsum_one, one_mul]
  have hortho : ⟪convexEvalLp ν hA c - w, w⟫_ℝ = 0 := by
    rw [inner_sub_left, hinner_c, real_inner_self_eq_norm_sq, sub_self]
  simpa only [sub_add_cancel, sq] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (convexEvalLp ν hA c - w) w hortho

private lemma koopman_mapsTo_closure_convexHull {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    [MulAction G Ω] [MeasurableConstSMul G Ω] (ν : Measure Ω) [SMulInvariantMeasure G Ω ν]
    (v₀ : Lp ℝ 2 ν) (g : G) :
    let U : G → (Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 ν) :=
      fun h ↦ Lp.compMeasurePreservingₗᵢ ℝ (fun y : Ω ↦ h • y) (measurePreserving_smul h ν)
    let C : Set (Lp ℝ 2 ν) := closure (convexHull ℝ (Set.range fun h : G ↦ U h v₀))
    ∀ z ∈ C, U g z ∈ C := by
  intro U C z hz
  let S : Set (Lp ℝ 2 ν) := Set.range fun h : G ↦ U h v₀
  have hU_S : U g '' convexHull ℝ S ⊆ convexHull ℝ S := by
    rw [Set.image_subset_iff]
    refine convexHull_min (fun x ⟨h, hx⟩ ↦ hx ▸ subset_convexHull ℝ S ⟨h * g, ?_⟩)
      ((convex_convexHull ℝ S).linear_preimage (U g).toLinearMap)
    change Lp.compMeasurePreserving (fun y : Ω ↦ (h * g) • y)
        (measurePreserving_smul (h * g) ν) v₀ =
      Lp.compMeasurePreserving (fun y : Ω ↦ g • y) (measurePreserving_smul g ν)
        (Lp.compMeasurePreserving (fun y : Ω ↦ h • y) (measurePreserving_smul h ν) v₀)
    rw [← Lp.compMeasurePreserving_comp_apply]
    have hcomp : ((fun y : Ω ↦ h • y) ∘ (fun y : Ω ↦ g • y)) = fun y : Ω ↦ (h * g) • y :=
      funext fun y ↦ by rw [Function.comp_apply, smul_smul]
    simp_rw [hcomp]
  exact ((image_closure_subset_closure_image (U g).continuous).trans (closure_mono hU_S))
    ⟨z, hz, rfl⟩

private lemma starProjection_mem_closure_convexHull_orbit {G Ω : Type*} [Group G]
    [MeasurableSpace Ω] [MulAction G Ω] [MeasurableConstSMul G Ω] (ν : Measure Ω)
    [SMulInvariantMeasure G Ω ν] (v₀ : Lp ℝ 2 ν) :
    let U : G → (Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 ν) :=
      fun h ↦ Lp.compMeasurePreservingₗᵢ ℝ (fun y : Ω ↦ h • y) (measurePreserving_smul h ν)
    (koopmanFixedSubmodule (G := G) ν).starProjection v₀ ∈
      closure (convexHull ℝ (Set.range fun h : G ↦ U h v₀)) := by
  intro U
  let K := koopmanFixedSubmodule (G := G) ν
  let S : Set (Lp ℝ 2 ν) := Set.range fun h : G ↦ U h v₀
  let C : Set (Lp ℝ 2 ν) := closure (convexHull ℝ S)
  have hC_ne : C.Nonempty := ⟨U 1 v₀, subset_closure (subset_convexHull ℝ S ⟨1, rfl⟩)⟩
  have hC_conv : Convex ℝ C := (convex_convexHull ℝ S).closure
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hC_ne isClosed_closure.isComplete hC_conv 0
  have hw₀_K : w₀ ∈ K := by
    rw [mem_koopmanFixedSubmodule_iff]
    intro g
    let m : Lp ℝ 2 ν := (2 : ℝ)⁻¹ • w₀ + (2 : ℝ)⁻¹ • U g w₀
    have hmid_mem : m ∈ C := hC_conv hw₀_mem
      (koopman_mapsTo_closure_convexHull ν v₀ g w₀ hw₀_mem) (by positivity) (by positivity)
      (by norm_num)
    have hle_mid : ‖w₀‖ ≤ ‖m‖ := by
      have hci := ciInf_le (f := fun x : C ↦ ‖(0 : Lp ℝ 2 ν) - (x : Lp ℝ 2 ν)‖)
        ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ ⟨m, hmid_mem⟩
      rw [← hw₀_min, zero_sub, norm_neg] at hci
      simpa only [zero_sub, norm_neg] using hci
    have hhalf : ‖w₀ + U g w₀‖ = 2 * ‖m‖ := by
      have hm2 : (2 : ℝ) • m = w₀ + U g w₀ := by
        dsimp only [m]; rw [smul_add, smul_smul, smul_smul]; norm_num
      rw [← hm2, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hge : (2 * ‖w₀‖) ^ 2 ≤ ‖w₀ + U g w₀‖ ^ 2 := by
      rw [hhalf]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hpar := parallelogram_law_with_norm ℝ w₀ (U g w₀)
    have hdiff_sq : ‖w₀ - U g w₀‖ ^ 2 ≤ 0 := by
      have hlin : ‖w₀ + U g w₀‖ ^ 2 + ‖w₀ - U g w₀‖ ^ 2 = 2 * (‖w₀‖ ^ 2 + ‖w₀‖ ^ 2) := by
        simpa only [sq, (U g).norm_map w₀] using hpar
      linarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm hdiff_sq (sq_nonneg _))))).symm
  have hw₀_ortho : ∀ z ∈ K, ⟪v₀ - w₀, z⟫_ℝ = 0 := fun z hz ↦ by
    have hz_eq : ∀ g : G, U g z = z := mem_koopmanFixedSubmodule_iff.mp hz
    have h_S : ∀ u ∈ S, ⟪z, u⟫_ℝ = ⟪z, v₀⟫_ℝ := by
      rintro u ⟨g, rfl⟩
      conv_lhs => rw [← hz_eq g]
      exact (U g).inner_map_map z v₀
    have h_hull : ∀ u ∈ convexHull ℝ S, ⟪z, u⟫_ℝ = ⟪z, v₀⟫_ℝ := fun u hu ↦ by
      rw [convexHull_eq] at hu
      rcases hu with ⟨ι, t, wt, pts, _, hwt_sum, hpts_mem, rfl⟩
      rw [Finset.centerMass_eq_of_sum_1 _ _ hwt_sum, inner_sum, ← mul_one ⟪z, v₀⟫_ℝ, ← hwt_sum,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [real_inner_smul_right, h_S (pts i) (hpts_mem i hi), mul_comm]
    have h_C : ∀ u ∈ C, ⟪z, u⟫_ℝ = ⟪z, v₀⟫_ℝ := fun u hu ↦
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const).closure_subset_iff.mpr
        h_hull hu
    rw [real_inner_comm, inner_sub_right, h_C w₀ hw₀_mem, sub_self]
  exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hw₀_K hw₀_ortho) ▸ hw₀_mem

private lemma exists_rat_weights_approx {ι : Type*} [Fintype ι] {wt : ι → ℝ}
    (hwt0 : ∀ i, 0 ≤ wt i) (hwt1 : ∑ i : ι, wt i = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ι → ℚ, (∀ i, 0 ≤ q i) ∧ (∑ i : ι, q i = 1) ∧ ∑ i : ι, |(q i : ℝ) - wt i| ≤ δ := by
  classical
  have hι_ne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    simp [h_empty] at hwt1
  obtain ⟨i₀, _⟩ := hι_ne
  let η : ℝ := δ / (2 * ((Fintype.card ι : ℝ) + 1))
  have hη_pos : 0 < η := div_pos hδ (by positivity)
  have hrat : ∀ i : ι, ∃ r : ℚ, 0 ≤ r ∧ (r : ℝ) ≤ wt i ∧ wt i - (r : ℝ) < η := fun i ↦ by
    by_cases hi : wt i = 0
    · exact ⟨0, le_rfl, by simp [hi], by simpa [hi] using hη_pos⟩
    · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
        (max_lt (by linarith : wt i - η < wt i) (lt_of_le_of_ne (hwt0 i) (Ne.symm hi)))
      exact ⟨r, by exact_mod_cast ((le_max_right (wt i - η) 0).trans hr1.le), hr2.le,
        by linarith [(le_max_left (wt i - η) 0).trans_lt hr1]⟩
  choose r hr0 hr_le hr_diff using hrat
  let q : ι → ℚ := fun i ↦ if i = i₀ then 1 - ∑ j ∈ Finset.univ.erase i₀, r j else r i
  have hq_nonneg : ∀ i : ι, 0 ≤ q i := fun i ↦ by
    dsimp only [q]
    split_ifs with hi
    · rw [sub_nonneg]
      have hsum_le : ∑ j ∈ Finset.univ.erase i₀, (r j : ℝ) ≤ 1 :=
        (Finset.sum_le_sum fun j _ ↦ hr_le j).trans
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun j _ _ ↦ hwt0 j).trans_eq hwt1)
      exact_mod_cast hsum_le
    · exact hr0 i
  have hq_sum : ∑ i : ι, q i = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h2 : ∑ i ∈ Finset.univ.erase i₀, q i = ∑ i ∈ Finset.univ.erase i₀, r i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [q, Finset.ne_of_mem_erase hi]
    simp only [q, ↓reduceIte, h2, sub_add_cancel]
  refine ⟨q, hq_nonneg, hq_sum, ?_⟩
  have hq0_eq : (q i₀ : ℝ) - wt i₀ = ∑ j ∈ Finset.univ.erase i₀, (wt j - (r j : ℝ)) := by
    have h2 : wt i₀ = 1 - ∑ j ∈ Finset.univ.erase i₀, wt j := by
      rw [← hwt1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]; ring
    simp only [q, ↓reduceIte, h2, Rat.cast_sub, Rat.cast_one, Rat.cast_sum,
      Finset.sum_sub_distrib]
    ring
  have herase : ∑ j ∈ Finset.univ.erase i₀, |(q j : ℝ) - wt j| =
      ∑ j ∈ Finset.univ.erase i₀, (wt j - (r j : ℝ)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp only [q, Finset.ne_of_mem_erase hj, ↓reduceIte,
        abs_of_nonpos (sub_nonpos.mpr (hr_le j)), neg_sub]
  have hsum_err : ∑ i : ι, |(q i : ℝ) - wt i| ≤
      2 * ∑ j ∈ Finset.univ.erase i₀, (wt j - (r j : ℝ)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hq0_eq,
      abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hr_le j)), herase]
    linarith
  have hbound : ∑ j ∈ Finset.univ.erase i₀, (wt j - (r j : ℝ)) ≤ (Fintype.card ι : ℝ) * η :=
    (Finset.sum_le_sum fun j _ ↦ (hr_diff j).le).trans
      (by rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_erase_le) hη_pos.le)
  have hden : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
  calc ∑ i : ι, |(q i : ℝ) - wt i|
      ≤ 2 * ((Fintype.card ι : ℝ) * η) := hsum_err.trans (by linarith)
    _ = δ * ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1)) := by dsimp only [η]; field_simp
    _ ≤ δ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hden).mpr (by linarith)) hδ.le
    _ = δ := mul_one δ

private lemma exists_convexEvalLp_dist_le_of_mem_convexHull {G Ω : Type*} [Group G]
    [MeasurableSpace Ω] [MulAction G Ω] [MeasurableConstSMul G Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] [SMulInvariantMeasure G Ω ν] {A : Set Ω} (hA : MeasurableSet A)
    {u : Lp ℝ 2 ν}
    (hu : u ∈ convexHull ℝ (Set.range fun g : G ↦
      Lp.compMeasurePreservingₗᵢ ℝ (fun y : Ω ↦ g • y) (measurePreserving_smul g ν)
        (indicatorLp ν hA)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : RatConvexCoeff G, ‖convexEvalLp ν hA c - u‖ ≤ ε := by
  let v₀ : Lp ℝ 2 ν := indicatorLp ν hA
  let U : G → (Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 ν) :=
    fun g ↦ Lp.compMeasurePreservingₗᵢ ℝ (fun y : Ω ↦ g • y) (measurePreserving_smul g ν)
  rw [mem_convexHull_iff_exists_fintype] at hu
  rcases hu with ⟨ι, _, wt, pts, hwt0, hwt1, hpts, rfl⟩
  classical
  choose g hg using hpts
  have hden : (0 : ℝ) < ‖v₀‖ + 1 := by positivity
  obtain ⟨q, hq0, hq1, hq_err⟩ := exists_rat_weights_approx hwt0 hwt1 (div_pos hε hden)
  let c₀_fun : G →₀ ℚ := (Finsupp.equivFunOnFinite.symm q).mapDomain g
  have hc₀_nonneg : ∀ γ : G, 0 ≤ c₀_fun γ := fun γ ↦ by
    rw [Finsupp.mapDomain_apply]
    refine Finsupp.sum_nonneg fun i _ ↦ ?_
    by_cases h : g i = γ <;> simp [h, hq0 i]
  have hc₀_sum : c₀_fun.sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact hq1
  refine ⟨⟨c₀_fun, hc₀_nonneg, hc₀_sum⟩, ?_⟩
  have hc₀_lp : convexEvalLp ν hA ⟨c₀_fun, hc₀_nonneg, hc₀_sum⟩ =
      ∑ i : ι, (q i : ℝ) • U (g i) v₀ := by
    rw [convexEvalLp_eq_sum ν hA]
    change c₀_fun.sum (fun γ r ↦ (r : ℝ) • U γ v₀) = _
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_smul]),
      Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    rfl
  rw [hc₀_lp, show ∑ i : ι, wt i • pts i = ∑ i : ι, wt i • U (g i) v₀ from
      Finset.sum_congr rfl fun i _ ↦ by dsimp only at hg; rw [← hg i], ← Finset.sum_sub_distrib]
  calc ‖∑ i : ι, ((q i : ℝ) • U (g i) v₀ - wt i • U (g i) v₀)‖
      ≤ ∑ i : ι, ‖((q i : ℝ) - wt i) • U (g i) v₀‖ := by
          simp_rw [← sub_smul]; exact norm_sum_le _ _
    _ = (∑ i : ι, |(q i : ℝ) - wt i|) * ‖v₀‖ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, (U (g i)).norm_map]
    _ ≤ (ε / (‖v₀‖ + 1)) * (‖v₀‖ + 1) :=
          mul_le_mul hq_err (by linarith) (norm_nonneg _) (by positivity)
    _ = ε := div_mul_cancel₀ ε hden.ne'

/-- **Alaoglu–Birkhoff Pythagorean and infimum approximation identity.** For any finite
`G`-invariant measure `ν`, the orthogonal projection `w` of `1_A` onto `koopmanFixedSubmodule ν`
satisfies Pythagoras against every rational convex combination `convexEvalLp ν hA c` and attains
the infimum of `‖convexEvalLp ν hA c‖ ^ 2`. -/
theorem convexEval_approx_starProjection {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    [MulAction G Ω] [MeasurableConstSMul G Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    [SMulInvariantMeasure G Ω ν] {A : Set Ω} (hA : MeasurableSet A) :
    let K := koopmanFixedSubmodule (G := G) ν
    let _ : K.HasOrthogonalProjection :=
      @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ (Lp ℝ 2 ν) _ _ _ K
        (isClosed_koopmanFixedSubmodule (G := G) ν).completeSpace_coe
    let w : Lp ℝ 2 ν := K.starProjection (indicatorLp ν hA)
    (∀ c : RatConvexCoeff G, ‖convexEvalLp ν hA c‖ ^ 2 = ‖convexEvalLp ν hA c - w‖ ^ 2 + ‖w‖ ^ 2) ∧
      ⨅ c : RatConvexCoeff G, ‖convexEvalLp ν hA c‖ ^ 2 = ‖w‖ ^ 2 := by
  intro K _ w
  have hpyth := convexEvalLp_norm_sq_eq (G := G) ν hA
  refine ⟨hpyth, ?_⟩
  have _ : Nonempty (RatConvexCoeff G) := nonempty_ratConvexCoeff G
  refine le_antisymm ?_
    (le_ciInf fun c ↦ by linarith [hpyth c, sq_nonneg ‖convexEvalLp ν hA c - w‖])
  by_contra hlt
  push Not at hlt
  set δ := (⨅ c : RatConvexCoeff G, ‖convexEvalLp ν hA c‖ ^ 2) - ‖w‖ ^ 2 with hδ_def
  have hδ_pos : 0 < δ := sub_pos.mpr hlt
  let ε : ℝ := min 1 (δ / 2)
  have hε_pos : 0 < ε := lt_min one_pos (half_pos hδ_pos)
  obtain ⟨u, hu_hull, hu_dist⟩ := Metric.mem_closure_iff.mp
    (starProjection_mem_closure_convexHull_orbit (G := G) ν (indicatorLp ν hA)) (ε / 2)
    (half_pos hε_pos)
  obtain ⟨c₀, hnorm_diff⟩ :=
    exists_convexEvalLp_dist_le_of_mem_convexHull ν hA hu_hull (half_pos hε_pos)
  have hcw : ‖convexEvalLp ν hA c₀ - w‖ < ε := by
    rw [dist_comm] at hu_dist
    calc ‖convexEvalLp ν hA c₀ - w‖
        ≤ ‖convexEvalLp ν hA c₀ - u‖ + ‖u - w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := by
        rw [← dist_eq_norm u w]
        exact add_lt_add_of_le_of_lt hnorm_diff hu_dist
      _ = ε := add_halves ε
  have hcw_sq : ‖convexEvalLp ν hA c₀ - w‖ ^ 2 < δ := by
    have hε_sq : ε ^ 2 < δ := by
      nlinarith [min_le_left (1 : ℝ) (δ / 2), min_le_right (1 : ℝ) (δ / 2), hε_pos]
    nlinarith [norm_nonneg (convexEvalLp ν hA c₀ - w), hcw]
  have hinf_le : ⨅ c : RatConvexCoeff G, ‖convexEvalLp ν hA c‖ ^ 2 ≤ ‖convexEvalLp ν hA c₀‖ ^ 2 :=
    ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ sq_nonneg _⟩ c₀
  linarith [hpyth c₀, hcw_sq, hinf_le, hδ_def]

end AlaogluBirkhoff

end MeasureTheory

namespace MeasureTheory

section GeneratingProjectionAndNearMin

/-- Norm-squared of `convexEvalLp` equals the Lebesgue integral of `(convexEval A c)^2`. -/
lemma norm_sq_convexEvalLp_eq_lintegral {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    [MulAction G Ω] [MeasurableConstSMul G Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    {A : Set Ω} (hA : MeasurableSet A) (c : RatConvexCoeff G) :
    ENNReal.ofReal (‖convexEvalLp ν hA c‖ ^ 2) =
      ∫⁻ y, ENNReal.ofReal ((convexEval A c y) ^ 2) ∂ν := by
  have hnorm_sq : ‖convexEvalLp ν hA c‖ ^ 2 = ∫ y, (convexEval A c y) ^ 2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_convexEvalLp ν hA c] with y hy
    rw [hy, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq, ofReal_integral_eq_lintegral_ofReal]
  · refine Integrable.of_bound ((measurable_convexEval hA c).pow_const 2).aestronglyMeasurable 1 ?_
    refine Eventually.of_forall fun y ↦ ?_
    have hb := convexEval_nonneg_and_le_one A c y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hb.1, hb.2]
  · exact Eventually.of_forall fun _ ↦ sq_nonneg _

/-- **Generating set-algebra projection criterion for countable-group ergodicity.** If a countable
group acts measurably and preserves a probability measure `ν`, and the Koopman orthogonal projection
of `1_A` is `ν`-a.e. equal to `ν.real A` for every `A` in a generating set algebra `𝒜`, then `ν`
is `G`-ergodic. -/
theorem ergodicSMul_of_forall_starProjection_const {G Ω : Type*} [Group G] [Countable G]
    [MeasurableSpace Ω] [MulAction G Ω] [MeasurableConstSMul G Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] [SMulInvariantMeasure G Ω ν] {𝒜 : Set (Set Ω)} (h𝒜 : IsSetAlgebra 𝒜)
    (hgen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace Ω›)
    (hconst : ∀ A (hA : A ∈ 𝒜), ∀ᵐ y ∂ν,
      let K := koopmanFixedSubmodule (G := G) ν
      let _ : K.HasOrthogonalProjection :=
        @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ (Lp ℝ 2 ν) _ _ _ K
          (isClosed_koopmanFixedSubmodule (G := G) ν).completeSpace_coe
      (K.starProjection (indicatorLp ν (hgen ▸ MeasurableSpace.measurableSet_generateFrom hA))) y =
        ν.real A) :
    ErgodicSMul G Ω ν := by
  rw [ErgodicSMul.iff_forall_measurableSet_smulInvariants_zero_or_one]
  intro E hE
  have h𝒜_meas : ∀ ⦃A : Set Ω⦄, A ∈ 𝒜 → MeasurableSet A := fun A hA ↦
    hgen ▸ MeasurableSpace.measurableSet_generateFrom hA
  have hcov : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ 𝒜 ∧ ν (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, countable_singleton Set.univ, singleton_subset_iff.mpr h𝒜.univ_mem, by simp⟩
  let K := koopmanFixedSubmodule (G := G) ν
  let _ : K.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ (Lp ℝ 2 ν) _ _ _ K
      (isClosed_koopmanFixedSubmodule (G := G) ν).completeSpace_coe
  have hE_meas : MeasurableSet E := (MeasurableSpace.smulInvariants_le G Ω) _ hE
  let vE : Lp ℝ 2 ν := indicatorLp ν hE_meas
  have hvE_K : vE ∈ K := indicatorLp_mem_koopmanFixedSubmodule hE
  have h_eq : (ν.real E) ^ 2 = ν.real E := by
    suffices hzero : |(ν.real E) ^ 2 - ν.real E| ≤ 0 from
      sub_eq_zero.mp (abs_nonpos_iff.mp hzero)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let δ : ℝ := ε / 4
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨A, hA_mem, hAE_lt⟩ :=
      exists_measure_symmDiff_lt_of_generateFrom_isSetRing h𝒜.isSetRing hcov hgen.symm hE_meas
        (ENNReal.ofReal_pos.mpr hδ_pos)
    have hA_meas : MeasurableSet A := h𝒜_meas hA_mem
    have hAE_real : ν.real (symmDiff A E) ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ_pos.le hAE_lt.le
    let vA : Lp ℝ 2 ν := indicatorLp ν hA_meas
    have hinner_eq : ⟪vE, vA⟫_ℝ = ⟪vE, K.starProjection vA⟫_ℝ := by
      rw [← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr hvE_K]
    have hLHS : ⟪vE, vA⟫_ℝ = ν.real (E ∩ A) := by
      rw [L2.inner_def]
      have hcongr : (fun z ↦ ⟪vE z, vA z⟫_ℝ) =ᵐ[ν]
          fun z ↦ (E ∩ A).indicator (fun _ ↦ (1 : ℝ)) z := by
        filter_upwards [coeFn_indicatorLp ν hE_meas, coeFn_indicatorLp ν hA_meas] with z hzE hzA
        rw [hzE, hzA, RCLike.inner_apply, conj_trivial, mul_comm]
        by_cases h1 : z ∈ E <;> by_cases h2 : z ∈ A <;> simp [h1, h2]
      rw [integral_congr_ae hcongr]
      simpa only [smul_eq_mul, mul_one] using
        integral_indicator_const (1 : ℝ) (hE_meas.inter hA_meas)
    have hRHS : ⟪vE, K.starProjection vA⟫_ℝ = ν.real E * ν.real A := by
      rw [L2.inner_def]
      have hcongr : (fun z ↦ ⟪vE z, (K.starProjection vA) z⟫_ℝ) =ᵐ[ν]
          fun z ↦ E.indicator (fun _ ↦ ν.real A) z := by
        filter_upwards [coeFn_indicatorLp ν hE_meas, hconst A hA_mem] with z hzE hproj
        rw [hzE, hproj, RCLike.inner_apply, conj_trivial]
        by_cases h1 : z ∈ E <;> simp [h1]
      rw [integral_congr_ae hcongr]
      simpa only [smul_eq_mul] using integral_indicator_const (ν.real A) hE_meas
    have hmul_eq : ν.real (E ∩ A) = ν.real E * ν.real A := hLHS.symm.trans (hinner_eq.trans hRHS)
    have hEA_sum : ν.real (E ∩ A) + ν.real (E \ A) = ν.real E :=
      measureReal_inter_add_sdiff hA_meas
    have hAE_sum : ν.real (E ∩ A) + ν.real (A \ E) = ν.real A := by
      rw [Set.inter_comm]; exact measureReal_inter_add_sdiff hE_meas
    have hdiff_E_EA : |ν.real (E ∩ A) - ν.real E| ≤ ν.real (symmDiff A E) := by
      rw [abs_sub_comm, show ν.real E - ν.real (E ∩ A) = ν.real (E \ A) by linarith,
        abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono fun z hz ↦ Or.inr hz
    have hdiff_A_E : |ν.real A - ν.real E| ≤ ν.real (symmDiff A E) := by
      have h1 : ν.real (A \ E) ≤ ν.real (symmDiff A E) := measureReal_mono fun z hz ↦ Or.inl hz
      have h2 : ν.real (E \ A) ≤ ν.real (symmDiff A E) := measureReal_mono fun z hz ↦ Or.inr hz
      exact abs_sub_le_iff.mpr ⟨by linarith [measureReal_nonneg (μ := ν) (s := E \ A)],
        by linarith [measureReal_nonneg (μ := ν) (s := A \ E)]⟩
    refine le_of_lt ?_
    calc |(ν.real E) ^ 2 - ν.real E|
        = |ν.real E * (ν.real E - ν.real A) + (ν.real (E ∩ A) - ν.real E)| := by
          rw [hmul_eq]; ring_nf
      _ ≤ |ν.real E * (ν.real E - ν.real A)| + |ν.real (E ∩ A) - ν.real E| := abs_add_le _ _
      _ ≤ 1 * |ν.real A - ν.real E| + ν.real (symmDiff A E) := by
          rw [abs_mul, abs_of_nonneg measureReal_nonneg, abs_sub_comm (ν.real E) (ν.real A)]
          exact add_le_add (mul_le_mul_of_nonneg_right measureReal_le_one (abs_nonneg _)) hdiff_E_EA
      _ ≤ δ + δ := by linarith
      _ < ε := by dsimp only [δ]; linarith
  rcases mul_eq_zero.mp (show ν.real E * (ν.real E - 1) = 0 by linarith) with h0 | h1
  · left; exact (measureReal_eq_zero_iff (measure_ne_top ν E)).mp h0
  · right
    rw [measureReal_def] at h1
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν E), sub_eq_zero.mp h1, ENNReal.ofReal_one]

/-- For an ergodic `G`-invariant probability measure `ν`, the Koopman orthogonal projection of
`indicatorLp ν hA` is `ν`-a.e. equal to the constant `ν.real A`. -/
theorem starProjection_indicatorLp_ae_eq_const_of_ergodicSMul {G Ω : Type*} [Group G]
    [MeasurableSpace Ω] [MulAction G Ω] [MeasurableConstSMul G Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] [ErgodicSMul G Ω ν] {A : Set Ω} (hA : MeasurableSet A) :
    (((koopmanFixedSubmodule (G := G) ν).starProjection
      (indicatorLp ν hA) : Lp ℝ 2 ν) : Ω → ℝ) =ᵐ[ν] fun _ ↦ ν.real A := by
  let w : Lp ℝ 2 ν := (koopmanFixedSubmodule (G := G) ν).starProjection (indicatorLp ν hA)
  have hw_inv : ∀ g : G, (w : Ω → ℝ) ∘ (g • ·) =ᵐ[ν] w := fun g ↦ by
    have h1 : Lp.compMeasurePreserving (fun y : Ω ↦ g • y) (measurePreserving_smul g ν) w = w :=
      (mem_koopmanFixedSubmodule_iff.mp
        (Submodule.starProjection_apply_mem (koopmanFixedSubmodule (G := G) ν) _)) g
    have h2 := Lp.coeFn_compMeasurePreserving w (measurePreserving_smul g ν)
    rw [h1] at h2
    exact h2.symm
  obtain ⟨c, hc⟩ := ErgodicSMul.ae_eq_const_of_forall_ae_eq_comp_smul₀ G
    (Lp.aestronglyMeasurable w).aemeasurable.nullMeasurable hw_inv
  change (w : Ω → ℝ) =ᵐ[ν] fun _ ↦ c at hc
  have hc_eq : c = ν.real A := by
    have hint_c : ∫ y, w y ∂ν = c := by
      rw [integral_congr_ae hc, integral_const, probReal_univ, one_smul]
    exact hint_c.symm.trans (integral_starProjection_indicatorLp (G := G) ν hA)
  simpa only [hc_eq] using hc

/-- **Generating set-algebra projection characterization of countable-group ergodicity.** For a
countable group acting measurably and preserving a probability measure `ν`, the action is ergodic
iff for every set `A` in a generating set algebra `𝒜`, the Koopman orthogonal projection of
`indicatorLp ν hA` is `ν`-a.e. equal to `ν.real A`. -/
theorem ergodicSMul_iff_forall_starProjection_const {G Ω : Type*} [Group G] [Countable G]
    [MeasurableSpace Ω] [MulAction G Ω] [MeasurableConstSMul G Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] [SMulInvariantMeasure G Ω ν] {𝒜 : Set (Set Ω)} (h𝒜 : IsSetAlgebra 𝒜)
    (hgen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace Ω›) :
    ErgodicSMul G Ω ν ↔
      ∀ A (hA : A ∈ 𝒜),
        (((koopmanFixedSubmodule (G := G) ν).starProjection
          (indicatorLp ν (hgen ▸ MeasurableSpace.measurableSet_generateFrom hA)) : Lp ℝ 2 ν) :
            Ω → ℝ) =ᵐ[ν] fun _ ↦ ν.real A := by
  refine ⟨fun hErg A hA ↦ ?_, ergodicSMul_of_forall_starProjection_const h𝒜 hgen⟩
  exact starProjection_indicatorLp_ae_eq_const_of_ergodicSMul
    (hgen ▸ MeasurableSpace.measurableSet_generateFrom hA)

private lemma norm_sq_lp_const {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (c : ℝ) : ‖Lp.const 2 ν c‖ ^ 2 = c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hcongr : (fun y ↦ ⟪(Lp.const 2 ν c) y, (Lp.const 2 ν c) y⟫_ℝ) =ᵐ[ν] fun _ ↦ c ^ 2 := by
    filter_upwards [Lp.coeFn_const 2 ν c] with y hy
    rw [hy, Function.const_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]

private lemma norm_sq_starProjection_indicatorLp_eq {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    [MulAction G Ω] [MeasurableConstSMul G Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    [SMulInvariantMeasure G Ω ν] {A : Set Ω} (hA : MeasurableSet A) :
    ‖(koopmanFixedSubmodule (G := G) ν).starProjection (indicatorLp ν hA)‖ ^ 2 =
      ‖(koopmanFixedSubmodule (G := G) ν).starProjection (indicatorLp ν hA) -
        Lp.const 2 ν (ν.real A)‖ ^ 2 + (ν.real A) ^ 2 := by
  let w : Lp ℝ 2 ν := (koopmanFixedSubmodule (G := G) ν).starProjection (indicatorLp ν hA)
  let cLp : Lp ℝ 2 ν := Lp.const 2 ν (ν.real A)
  have hint_w : ∫ y, w y ∂ν = ν.real A := integral_starProjection_indicatorLp (G := G) ν hA
  have hwc_ortho : ⟪w - cLp, cLp⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have hcongr : (fun y ↦ ⟪(w - cLp) y, cLp y⟫_ℝ) =ᵐ[ν]
        fun y ↦ (w y - ν.real A) * ν.real A := by
      filter_upwards [Lp.coeFn_sub w cLp, Lp.coeFn_const 2 ν (ν.real A)] with y hsub hc
      rw [hsub, Pi.sub_apply, hc, RCLike.inner_apply, conj_trivial, Function.const_apply]
      ring
    rw [integral_congr_ae hcongr, integral_mul_const,
      integral_sub ((Lp.memLp w).integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul, hint_w, sub_self, zero_mul]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (w - cLp) cLp hwc_ortho
  rw [sub_add_cancel] at hpyth
  have hc_norm : ‖cLp‖ ^ 2 = (ν.real A) ^ 2 := norm_sq_lp_const ν (ν.real A)
  simpa only [sq, ← hc_norm] using hpyth

/-- For a `G`-invariant probability measure `ν`, the squared $L^2(\nu)$-norm of the Koopman
orthogonal projection of `indicatorLp ν hA` equals `(ν.real A) ^ 2` iff the projection is
`ν`-a.e. equal to the constant `ν.real A`. -/
theorem norm_sq_starProjection_indicatorLp_eq_iff_ae_const {G Ω : Type*} [Group G]
    [MeasurableSpace Ω] [MulAction G Ω] [MeasurableConstSMul G Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] [SMulInvariantMeasure G Ω ν] {A : Set Ω} (hA : MeasurableSet A) :
    ‖(koopmanFixedSubmodule (G := G) ν).starProjection (indicatorLp ν hA)‖ ^ 2 = (ν.real A) ^ 2 ↔
      (((koopmanFixedSubmodule (G := G) ν).starProjection
        (indicatorLp ν hA) : Lp ℝ 2 ν) : Ω → ℝ) =ᵐ[ν] fun _ ↦ ν.real A := by
  let w : Lp ℝ 2 ν := (koopmanFixedSubmodule (G := G) ν).starProjection (indicatorLp ν hA)
  let cLp : Lp ℝ 2 ν := Lp.const 2 ν (ν.real A)
  have hpyth : ‖w‖ ^ 2 = ‖w - cLp‖ ^ 2 + (ν.real A) ^ 2 :=
    norm_sq_starProjection_indicatorLp_eq (G := G) ν hA
  constructor
  · intro hnorm
    have hwc : w = cLp := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
    filter_upwards [Lp.coeFn_const 2 ν (ν.real A)] with y hy
    change (w : Ω → ℝ) y = ν.real A
    rw [hwc, hy, Function.const_apply]
  · intro hae
    have hwc : w = cLp := Lp.ext (hae.trans (Lp.coeFn_const 2 ν (ν.real A)).symm)
    change ‖w‖ ^ 2 = (ν.real A) ^ 2
    rw [hpyth, hwc, sub_self, norm_zero, sq, zero_mul, zero_add]

/-- **Generating set-algebra $L^2$-norm characterization of countable-group ergodicity.** For a
countable group acting measurably and preserving a probability measure `ν`, the action is ergodic
iff for every set `A` in a generating set algebra `𝒜`,
`‖(koopmanFixedSubmodule (G := G) ν).starProjection (indicatorLp ν hA)‖ ^ 2 = (ν.real A) ^ 2`. -/
theorem ergodicSMul_iff_forall_norm_sq_starProjection_eq {G Ω : Type*} [Group G] [Countable G]
    [MeasurableSpace Ω] [MulAction G Ω] [MeasurableConstSMul G Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] [SMulInvariantMeasure G Ω ν] {𝒜 : Set (Set Ω)} (h𝒜 : IsSetAlgebra 𝒜)
    (hgen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace Ω›) :
    ErgodicSMul G Ω ν ↔
      ∀ A (hA : A ∈ 𝒜),
        ‖(koopmanFixedSubmodule (G := G) ν).starProjection
          (indicatorLp ν (hgen ▸ MeasurableSpace.measurableSet_generateFrom hA))‖ ^ 2 =
          (ν.real A) ^ 2 := by
  rw [ergodicSMul_iff_forall_starProjection_const h𝒜 hgen]
  exact forall₂_congr fun A hA ↦ (norm_sq_starProjection_indicatorLp_eq_iff_ae_const ν
    (hgen ▸ MeasurableSpace.measurableSet_generateFrom hA)).symm

/-- **Rational convex approximation criterion for countable-group ergodicity.** If a countable group
acts measurably and preserves a probability measure `ν`, and for every set `A` in a generating set
algebra `𝒜` the constant `Lp.const 2 ν (ν.real A)` can be approximated arbitrarily closely in
`L^2(ν)` by rational convex combinations `convexEvalLp ν hA c`, then `ν` is `G`-ergodic. -/
theorem ergodicSMul_of_forall_approx_convexEval {G Ω : Type*} [Group G] [Countable G]
    [MeasurableSpace Ω] [MulAction G Ω] [MeasurableConstSMul G Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] [SMulInvariantMeasure G Ω ν] {𝒜 : Set (Set Ω)} (h𝒜 : IsSetAlgebra 𝒜)
    (hgen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace Ω›)
    (happrox : ∀ A (hA : A ∈ 𝒜), ∀ ε : ℝ, 0 < ε → ∃ c : RatConvexCoeff G,
      ‖convexEvalLp ν (hgen ▸ MeasurableSpace.measurableSet_generateFrom hA) c -
        Lp.const 2 ν (ν.real A)‖ < ε) :
    ErgodicSMul G Ω ν := by
  rw [ergodicSMul_iff_forall_norm_sq_starProjection_eq h𝒜 hgen]
  intro A hA
  let hA_meas : MeasurableSet A := hgen ▸ MeasurableSpace.measurableSet_generateFrom hA
  let w : Lp ℝ 2 ν := (koopmanFixedSubmodule (G := G) ν).starProjection (indicatorLp ν hA_meas)
  have hge : (ν.real A) ^ 2 ≤ ‖w‖ ^ 2 := by
    linarith [norm_sq_starProjection_indicatorLp_eq (G := G) ν hA_meas,
      sq_nonneg ‖w - Lp.const 2 ν (ν.real A)‖]
  have hle_norm : ‖w‖ ≤ ν.real A := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨c, hc⟩ := happrox A hA ε hε
    have hc_const : ‖Lp.const 2 ν (ν.real A)‖ = ν.real A := by
      nlinarith [norm_sq_lp_const ν (ν.real A), norm_nonneg (Lp.const 2 ν (ν.real A)),
        measureReal_nonneg (μ := ν) (s := A)]
    have hcw_le : ‖w‖ ≤ ‖convexEvalLp ν hA_meas c‖ := by
      have hsq : ‖w‖ ^ 2 ≤ ‖convexEvalLp ν hA_meas c‖ ^ 2 := by
        linarith [(convexEval_approx_starProjection (G := G) ν hA_meas).1 c,
          sq_nonneg ‖convexEvalLp ν hA_meas c - w‖]
      nlinarith [norm_nonneg w, norm_nonneg (convexEvalLp ν hA_meas c)]
    have htri : ‖convexEvalLp ν hA_meas c‖ ≤
        ‖convexEvalLp ν hA_meas c - Lp.const 2 ν (ν.real A)‖ + ‖Lp.const 2 ν (ν.real A)‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (convexEvalLp ν hA_meas c - Lp.const 2 ν (ν.real A)) (Lp.const 2 ν (ν.real A))
    linarith
  exact le_antisymm (pow_le_pow_left₀ (norm_nonneg w) hle_norm 2) hge

/-- Surjective `ℕ`-enumeration of `RatConvexCoeff G` for a countable group `G`. -/
def ratConvexSeq (G : Type*) [Group G] [Countable G] : ℕ → RatConvexCoeff G :=
  let _ : Nonempty (RatConvexCoeff G) := nonempty_ratConvexCoeff G
  Classical.choose (exists_surjective_nat (RatConvexCoeff G))

/-- Definitional characterization of `ratConvexSeq`. -/
theorem ratConvexSeq_def (G : Type*) [Group G] [Countable G] :
    ratConvexSeq G =
      let _ : Nonempty (RatConvexCoeff G) := nonempty_ratConvexCoeff G
      Classical.choose (exists_surjective_nat (RatConvexCoeff G)) :=
  rfl

/-- `ratConvexSeq G` is surjective onto `RatConvexCoeff G`. -/
lemma ratConvexSeq_surjective (G : Type*) [Group G] [Countable G] :
    Function.Surjective (ratConvexSeq G) :=
  let _ : Nonempty (RatConvexCoeff G) := nonempty_ratConvexCoeff G
  Classical.choose_spec (exists_surjective_nat (RatConvexCoeff G))

/-- Squared $L^2(P)$-energy of the `m`-th rational convex combination of translates of `1_A`. -/
def convexEnergy (G : Type*) [Group G] [Countable G] {Ω : Type*} [MeasurableSpace Ω]
    [MulAction G Ω] (A : Set Ω) (m : ℕ) (P : ProbabilityMeasure Ω) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal ((convexEval A (ratConvexSeq G m) y) ^ 2) ∂(P : Measure Ω)

/-- Definitional expansion of `convexEnergy`. -/
theorem convexEnergy_def (G : Type*) [Group G] [Countable G] {Ω : Type*} [MeasurableSpace Ω]
    [MulAction G Ω] (A : Set Ω) (m : ℕ) (P : ProbabilityMeasure Ω) :
    convexEnergy G A m P =
      ∫⁻ y, ENNReal.ofReal ((convexEval A (ratConvexSeq G m) y) ^ 2) ∂(P : Measure Ω) :=
  rfl

/-- Giry measurability of `P ↦ convexEnergy G A m P`. -/
lemma measurable_convexEnergy (G : Type*) [Group G] [Countable G] {Ω : Type*} [MeasurableSpace Ω]
    [MulAction G Ω] [MeasurableConstSMul G Ω] {A : Set Ω} (hA : MeasurableSet A) (m : ℕ) :
    Measurable (convexEnergy G A m) := by
  simp_rw [funext (convexEnergy_def G A m)]
  refine (Measure.measurable_lintegral ?_).comp measurable_subtype_coe
  exact ENNReal.measurable_ofReal.comp ((measurable_convexEval hA _).pow_const 2)

/-- `convexEnergy G A m P ≤ 1` for every probability measure `P`. -/
lemma convexEnergy_le_one (G : Type*) [Group G] [Countable G] {Ω : Type*} [MeasurableSpace Ω]
    [MulAction G Ω] (A : Set Ω) (m : ℕ) (P : ProbabilityMeasure Ω) :
    convexEnergy G A m P ≤ 1 := by
  rw [convexEnergy_def]
  calc
    ∫⁻ y, ENNReal.ofReal ((convexEval A (ratConvexSeq G m) y) ^ 2) ∂(P : Measure Ω)
        ≤ ∫⁻ _y, (1 : ℝ≥0∞) ∂(P : Measure Ω) := lintegral_mono fun y ↦ by
          have hb := convexEval_nonneg_and_le_one A (ratConvexSeq G m) y
          exact ENNReal.ofReal_le_one.mpr (by nlinarith [hb.1, hb.2])
    _ = 1 := by simp

/-- Infimal squared $L^2(P)$-energy over all rational convex combinations of translates of `1_A`. -/
def infConvexEnergy (G : Type*) [Group G] [Countable G] {Ω : Type*} [MeasurableSpace Ω]
    [MulAction G Ω] (A : Set Ω) (P : ProbabilityMeasure Ω) : ℝ≥0∞ :=
  ⨅ m : ℕ, convexEnergy G A m P

/-- Definitional expansion of `infConvexEnergy`. -/
theorem infConvexEnergy_def (G : Type*) [Group G] [Countable G] {Ω : Type*} [MeasurableSpace Ω]
    [MulAction G Ω] (A : Set Ω) (P : ProbabilityMeasure Ω) :
    infConvexEnergy G A P = ⨅ m : ℕ, convexEnergy G A m P :=
  rfl

/-- Giry measurability of `P ↦ infConvexEnergy G A P`. -/
lemma measurable_infConvexEnergy (G : Type*) [Group G] [Countable G] {Ω : Type*}
    [MeasurableSpace Ω] [MulAction G Ω] [MeasurableConstSMul G Ω] {A : Set Ω}
    (hA : MeasurableSet A) :
    Measurable (infConvexEnergy G A) :=
  Measurable.iInf fun m ↦ measurable_convexEnergy G hA m

/-- `infConvexEnergy G A P` equals `ENNReal.ofReal (‖K.starProjection (1_A)‖ ^ 2)` for every
`G`-invariant probability measure `P`. -/
lemma infConvexEnergy_eq_norm_sq_starProjection {G Ω : Type*} [Group G] [Countable G]
    [MeasurableSpace Ω] [MulAction G Ω] [MeasurableConstSMul G Ω] {A : Set Ω}
    (hA : MeasurableSet A) (P : ProbabilityMeasure Ω)
    [SMulInvariantMeasure G Ω (P : Measure Ω)] :
    let K := koopmanFixedSubmodule (G := G) (P : Measure Ω)
    let _ : K.HasOrthogonalProjection :=
      @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ (Lp ℝ 2 (P : Measure Ω)) _ _ _ K
        (isClosed_koopmanFixedSubmodule (G := G) (P : Measure Ω)).completeSpace_coe
    infConvexEnergy G A P =
      ENNReal.ofReal (‖K.starProjection (indicatorLp (P : Measure Ω) hA)‖ ^ 2) := by
  intro K _
  have happrox := (convexEval_approx_starProjection (G := G) (P : Measure Ω) hA).2
  have hrange : Set.range (fun m : ℕ ↦ convexEnergy G A m P) =
      Set.range (fun c : RatConvexCoeff G ↦
        ENNReal.ofReal (‖convexEvalLp (P : Measure Ω) hA c‖ ^ 2)) := by
    ext r
    simp only [Set.mem_range]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨ratConvexSeq G m, by
        rw [convexEnergy_def, norm_sq_convexEvalLp_eq_lintegral (P : Measure Ω) hA _]⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨m, hm⟩ := ratConvexSeq_surjective G c
      exact ⟨m, by
        rw [convexEnergy_def, hm, norm_sq_convexEvalLp_eq_lintegral (P : Measure Ω) hA _]⟩
  rw [infConvexEnergy_def, iInf, hrange, ← iInf]
  have hcont : Continuous (ENNReal.ofReal : ℝ → ℝ≥0∞) := ENNReal.continuous_ofReal
  have hmono : Monotone ENNReal.ofReal := fun _ _ h ↦ ENNReal.ofReal_le_ofReal h
  have hbdd : BddBelow (Set.range fun c : RatConvexCoeff G ↦
      ‖convexEvalLp (P : Measure Ω) hA c‖ ^ 2) :=
    ⟨0, Set.forall_mem_range.2 fun _ ↦ sq_nonneg _⟩
  have _ : Nonempty (RatConvexCoeff G) := nonempty_ratConvexCoeff G
  rw [← Monotone.map_ciInf_of_continuousAt (f := ENNReal.ofReal) hcont.continuousAt hmono hbdd,
    happrox]

/-- Existence of a near-minimizing convex combination index within `4 ^ (-k)` of the infimum. -/
lemma exists_convexEnergy_lt (G : Type*) [Group G] [Countable G] {Ω : Type*}
    [MeasurableSpace Ω] [MulAction G Ω] (A : Set Ω) (k : ℕ) (P : ProbabilityMeasure Ω) :
    ∃ m : ℕ, convexEnergy G A m P < infConvexEnergy G A P + ((4 : ℝ≥0∞)⁻¹) ^ k := by
  refine iInf_lt_iff.mp ?_
  have hlt : infConvexEnergy G A P < ⊤ :=
    (iInf_le (fun m ↦ convexEnergy G A m P) 0).trans_lt
      ((convexEnergy_le_one G A 0 P).trans_lt ENNReal.one_lt_top)
  have hpos : (0 : ℝ≥0∞) < ((4 : ℝ≥0∞)⁻¹) ^ k :=
    ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) k
  exact ENNReal.lt_add_right hlt.ne hpos.ne'

/-- First index `m : ℕ` achieving `convexEnergy G A m P < infConvexEnergy G A P + 4 ^ (-k)`. -/
def nearMinIdx (G : Type*) [Group G] [Countable G] {Ω : Type*} [MeasurableSpace Ω]
    [MulAction G Ω] (A : Set Ω) (k : ℕ) (P : ProbabilityMeasure Ω) : ℕ :=
  sInf {m : ℕ | convexEnergy G A m P < infConvexEnergy G A P + ((4 : ℝ≥0∞)⁻¹) ^ k}

/-- Definitional expansion of `nearMinIdx`. -/
theorem nearMinIdx_def (G : Type*) [Group G] [Countable G] {Ω : Type*} [MeasurableSpace Ω]
    [MulAction G Ω] (A : Set Ω) (k : ℕ) (P : ProbabilityMeasure Ω) :
    nearMinIdx G A k P =
      sInf {m : ℕ | convexEnergy G A m P < infConvexEnergy G A P + ((4 : ℝ≥0∞)⁻¹) ^ k} :=
  rfl

/-- Giry measurability of the level set `{P | nearMinIdx G A k P = n}`. -/
lemma measurableSet_nearMinIdx_eq (G : Type*) [Group G] [Countable G] {Ω : Type*}
    [MeasurableSpace Ω] [MulAction G Ω] [MeasurableConstSMul G Ω] {A : Set Ω}
    (hA : MeasurableSet A) (k n : ℕ) :
    MeasurableSet {P : ProbabilityMeasure Ω | nearMinIdx G A k P = n} := by
  have hgood : ∀ m : ℕ, MeasurableSet {P : ProbabilityMeasure Ω |
      convexEnergy G A m P < infConvexEnergy G A P + ((4 : ℝ≥0∞)⁻¹) ^ k} := fun m ↦
    measurableSet_lt (measurable_convexEnergy G hA m)
      ((measurable_infConvexEnergy G hA).add measurable_const)
  have hset : {P : ProbabilityMeasure Ω | nearMinIdx G A k P = n} =
      {P : ProbabilityMeasure Ω |
        convexEnergy G A n P < infConvexEnergy G A P + ((4 : ℝ≥0∞)⁻¹) ^ k} ∩
      ⋂ j : ℕ, ⋂ _ : j < n, {P : ProbabilityMeasure Ω |
        ¬ (convexEnergy G A j P < infConvexEnergy G A P + ((4 : ℝ≥0∞)⁻¹) ^ k)} := by
    ext P
    simp only [nearMinIdx_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    have hne :
        {m : ℕ | convexEnergy G A m P < infConvexEnergy G A P + ((4 : ℝ≥0∞)⁻¹) ^ k}.Nonempty :=
      exists_convexEnergy_lt G A k P
    refine ⟨fun h ↦ ⟨h ▸ Nat.sInf_mem hne, fun j hj hjn ↦ (Nat.sInf_le hjn).not_gt (h ▸ hj)⟩,
      fun ⟨hn, hmin⟩ ↦ le_antisymm (Nat.sInf_le hn) ?_⟩
    exact le_csInf hne fun j hj ↦ not_lt.mp fun hlt ↦ hmin j hlt hj
  rw [hset]
  exact (hgood n).inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hgood j).compl)

/-- Giry measurability of the near-minimizing index map `P ↦ nearMinIdx G A k P`. -/
theorem measurable_nearMinIdx (G : Type*) [Group G] [Countable G] {Ω : Type*}
    [MeasurableSpace Ω] [MulAction G Ω] [MeasurableConstSMul G Ω] {A : Set Ω}
    (hA : MeasurableSet A) (k : ℕ) :
    Measurable (nearMinIdx G A k) :=
  measurable_to_countable' fun n ↦ measurableSet_nearMinIdx_eq G hA k n

/-- First index `m` in `nearMinIdx` satisfies `convexEnergy < infConvexEnergy + 4 ^ (-k)`. -/
lemma nearMinIdx_spec (G : Type*) [Group G] [Countable G] {Ω : Type*} [MeasurableSpace Ω]
    [MulAction G Ω] (A : Set Ω) (k : ℕ) (P : ProbabilityMeasure Ω) :
    convexEnergy G A (nearMinIdx G A k P) P < infConvexEnergy G A P + ((4 : ℝ≥0∞)⁻¹) ^ k :=
  Nat.sInf_mem
    (show {m : ℕ | convexEnergy G A m P < infConvexEnergy G A P + ((4 : ℝ≥0∞)⁻¹) ^ k}.Nonempty
      from exists_convexEnergy_lt G A k P)

private lemma norm_sq_convexEvalLp_nearMin_sub_starProjection_le {G Ω : Type*} [Group G]
    [Countable G] [MeasurableSpace Ω] [MulAction G Ω] [MeasurableConstSMul G Ω] {A : Set Ω}
    (hA : MeasurableSet A) (P : ProbabilityMeasure Ω)
    [SMulInvariantMeasure G Ω (P : Measure Ω)] (k : ℕ) :
    ‖convexEvalLp (P : Measure Ω) hA (ratConvexSeq G (nearMinIdx G A k P)) -
      (koopmanFixedSubmodule (G := G) (P : Measure Ω)).starProjection
        (indicatorLp (P : Measure Ω) hA)‖ ^ 2 ≤ ((4 : ℝ)⁻¹) ^ k := by
  let ν : Measure Ω := (P : Measure Ω)
  let w : Lp ℝ 2 ν := (koopmanFixedSubmodule (G := G) ν).starProjection (indicatorLp ν hA)
  let fkLp := convexEvalLp ν hA (ratConvexSeq G (nearMinIdx G A k P))
  have hpyth := (convexEval_approx_starProjection (G := G) ν hA).1
    (ratConvexSeq G (nearMinIdx G A k P))
  have hspec := (infConvexEnergy_eq_norm_sq_starProjection (G := G) hA P) ▸
    nearMinIdx_spec G A k P
  have hpow : ((4 : ℝ≥0∞)⁻¹) ^ k = ENNReal.ofReal (((4 : ℝ)⁻¹) ^ k) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have hspec' : ENNReal.ofReal (‖fkLp‖ ^ 2) < ENNReal.ofReal (‖w‖ ^ 2 + ((4 : ℝ)⁻¹) ^ k) := by
    rw [norm_sq_convexEvalLp_eq_lintegral ν hA _]
    exact hspec.trans_le (by rw [hpow, ENNReal.ofReal_add (sq_nonneg _) (by positivity)])
  have hlt_real : ‖fkLp‖ ^ 2 < ‖w‖ ^ 2 + ((4 : ℝ)⁻¹) ^ k :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hspec'
  linarith [hpyth]

/-- $L^2(P)$ convergence of the near-minimizing rational convex combinations to the Koopman
orthogonal projection of `indicatorLp (P : Measure Ω) hA`. -/
theorem tendsto_convexEvalLp_nearMin_starProjection {G Ω : Type*} [Group G] [Countable G]
    [MeasurableSpace Ω] [MulAction G Ω] [MeasurableConstSMul G Ω] {A : Set Ω}
    (hA : MeasurableSet A) (P : ProbabilityMeasure Ω)
    [SMulInvariantMeasure G Ω (P : Measure Ω)] :
    Tendsto
      (fun k : ℕ ↦ convexEvalLp (P : Measure Ω) hA (ratConvexSeq G (nearMinIdx G A k P)))
      atTop
      (𝓝 ((koopmanFixedSubmodule (G := G) (P : Measure Ω)).starProjection
        (indicatorLp (P : Measure Ω) hA))) := by
  have hsq : Tendsto
      (fun k : ℕ ↦ ‖convexEvalLp (P : Measure Ω) hA (ratConvexSeq G (nearMinIdx G A k P)) -
        (koopmanFixedSubmodule (G := G) (P : Measure Ω)).starProjection
          (indicatorLp (P : Measure Ω) hA)‖ ^ 2)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _)
      (norm_sq_convexEvalLp_nearMin_sub_starProjection_le hA P)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

/-- Almost-everywhere convergence of the near-minimizing rational convex combinations to the
Koopman orthogonal projection `K.starProjection (indicatorLp P hA)`. -/
lemma ae_tendsto_nearMin_starProjection {G Ω : Type*} [Group G] [Countable G]
    [MeasurableSpace Ω] [MulAction G Ω] [MeasurableConstSMul G Ω] {A : Set Ω}
    (hA : MeasurableSet A) (P : ProbabilityMeasure Ω)
    [SMulInvariantMeasure G Ω (P : Measure Ω)] :
    let K := koopmanFixedSubmodule (G := G) (P : Measure Ω)
    let _ : K.HasOrthogonalProjection :=
      @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ (Lp ℝ 2 (P : Measure Ω)) _ _ _ K
        (isClosed_koopmanFixedSubmodule (G := G) (P : Measure Ω)).completeSpace_coe
    let w : Lp ℝ 2 (P : Measure Ω) := K.starProjection (indicatorLp (P : Measure Ω) hA)
    ∀ᵐ y ∂(P : Measure Ω),
      Tendsto (fun k : ℕ ↦ convexEval A (ratConvexSeq G (nearMinIdx G A k P)) y)
        atTop (𝓝 (w y)) := by
  intro K _ w
  let ν : Measure Ω := (P : Measure Ω)
  let f : ℕ → Ω → ℝ := fun k y ↦ convexEval A (ratConvexSeq G (nearMinIdx G A k P)) y
  have hf_meas : ∀ k, Measurable (f k) := fun k ↦ measurable_convexEval hA _
  have hdiff_bound : ∀ k : ℕ,
      ∫⁻ y, ENNReal.ofReal ((f k y - w y) ^ 2) ∂ν ≤ ((4 : ℝ≥0∞)⁻¹) ^ k := fun k ↦ by
    let fkLp := convexEvalLp ν hA (ratConvexSeq G (nearMinIdx G A k P))
    have hsq_eq : ∫ y, (f k y - w y) ^ 2 ∂ν = ‖fkLp - w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub fkLp w,
        coeFn_convexEvalLp ν hA (ratConvexSeq G (nearMinIdx G A k P))] with y hsub hfk
      rw [hsub, Pi.sub_apply, hfk, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have hlint_eq :
        ∫⁻ y, ENNReal.ofReal ((f k y - w y) ^ 2) ∂ν = ENNReal.ofReal (‖fkLp - w‖ ^ 2) := by
      rw [← hsq_eq, ofReal_integral_eq_lintegral_ofReal _ (Eventually.of_forall fun _ ↦
        sq_nonneg _)]
      refine ((Lp.memLp (fkLp - w)).integrable_sq).congr ?_
      filter_upwards [Lp.coeFn_sub fkLp w,
        coeFn_convexEvalLp ν hA (ratConvexSeq G (nearMinIdx G A k P))] with y hsub hfk
      rw [hsub, Pi.sub_apply, hfk]
    rw [hlint_eq]
    refine (ENNReal.ofReal_le_ofReal
      (norm_sq_convexEvalLp_nearMin_sub_starProjection_le hA P k)).trans_eq ?_
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have hae : ∀ k : ℕ, AEMeasurable (fun y ↦ ENNReal.ofReal ((f k y - w y) ^ 2)) ν := fun k ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((hf_meas k).aemeasurable.sub (Lp.aestronglyMeasurable w).aemeasurable).pow_const 2)
  have htsum_lt : ∫⁻ y, ∑' k : ℕ, ENNReal.ofReal ((f k y - w y) ^ 2) ∂ν < ⊤ := by
    rw [lintegral_tsum hae]
    exact (tsum_le_tsum hdiff_bound).trans_lt
      (by rw [ENNReal.tsum_geometric]; exact ENNReal.inv_lt_top.mpr (by norm_num))
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hae) htsum_lt.ne] with y hy
  have h0_real : Tendsto (fun k : ℕ ↦ (f k y - w y) ^ 2) atTop (𝓝 0) := by
    have hto := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy.ne)
    simpa only [Function.comp_def, ENNReal.toReal_zero, ENNReal.toReal_ofReal (sq_nonneg _)]
      using hto
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using h0_real.sqrt

end GeneratingProjectionAndNearMin

end MeasureTheory
