/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.GroupUniqueErgodicity
public import PaperLib.Dynamics.Ergodic.TopologicalModel

import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Full-Measure Action Isomorphism, Product Unique Ergodicity, and Almost-One-to-One Factor Lifting

This module develops full-measure multiplicative group-action isomorphism, Cartesian product
permanence of group unique ergodicity, irrational circle and torus rotations, and the lifting of
unique and strict ergodicity and full-measure isomorphism along measurable almost-one-to-one
equivariant factor maps. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace PaperLib`:

1. **Full-measure multiplicative action isomorphism & discrete continuity**:
   - `PaperLib.MeasureTheory.IsGroupStrictlyErgodic.of_discreteTopology`: discrete-group
     joint-continuity constructor for `MeasureTheory.IsGroupStrictlyErgodic`.
   - `PaperLib.MeasureTheory.IsFullMeasureMulActionIsomorphic`: full-measure subset isomorphism for
     monoid and group actions, proved to be an equivalence relation (`refl`, `symm`, `trans`)
     preserving total mass and specializing at each group element to
     `MeasureTheory.IsFullMeasureIsomorphic`.
2. **Product unique ergodicity & irrational torus rotations**:
   - `PaperLib.MeasureTheory.IsGroupUniquelyErgodic.prod` and
     `PaperLib.MeasureTheory.IsGroupUniquelyErgodic.uniqueInvariantMeasure_prod`: coordinatewise
     products of uniquely ergodic monoid actions are uniquely ergodic with unique invariant measure
     `μ₁.prod μ₂`.
   - `PaperLib.AddCircle.isGroupUniquelyErgodic_iff_of_vadd`,
     `PaperLib.AddCircle.zsmulAddAction`, `PaperLib.AddCircle.isGroupUniquelyErgodic_zsmul`,
     `PaperLib.AddCircle.isGroupStrictlyErgodic_zsmul`, and
     `PaperLib.AddCircle.isGroupUniquelyErgodic_prod_of_vadd`: Kronecker–Weyl unique and strict
     ergodicity of infinite-order `Multiplicative ℤ`-rotations on `AddCircle p` and coordinatewise
     `Multiplicative (ℤ × ℤ)`-rotations on `AddCircle p × AddCircle q`.
3. **Almost-one-to-one factor lifting**:
   - `PaperLib.MeasureTheory.IsGroupUniquelyErgodic.of_almost_injective_factor` and
     `PaperLib.MeasureTheory.IsGroupStrictlyErgodic.of_almost_injective_factor`: if `π : X → Y`
     is a continuous surjective `G`-equivariant map from a compact Hausdorff second-countable Borel
     space `X` onto a Hausdorff Borel space `Y` that is injective outside a Borel singular set
     `Δ ⊆ Y` of zero measure whose complement `Δᶜ` is forward `G`-invariant, then unique ergodicity
     of `(G, Y)` lifts to unique (and strict) ergodicity of `(G, X)`, `π_* μ_X = μ_Y`, and
     `(X, μ_X, G)` is full-measure isomorphic to `(Y, μ_Y, G)`.
4. **Nontrivial realizations & sharpness counterexamples**:
   - `[Nontrivial]` realizations on irrational circle rotations and a sharpness counterexample on
     `UnitAddCircle × Bool → UnitAddCircle` showing that `μ_Y(Δ) = 0` cannot be omitted.

## Main definitions

* `PaperLib.MeasureTheory.IsFullMeasureMulActionIsomorphic`: full-measure forward-invariant subset
  equivalence intertwining `G`-actions.
* `PaperLib.AddCircle.zsmulAddAction`: canonical additive `ℤ`-action `k +ᵥ x = x + k • a` on
  `AddCircle p`.

## Main results

* `PaperLib.MeasureTheory.IsGroupStrictlyErgodic.of_discreteTopology`,
  `PaperLib.MeasureTheory.IsFullMeasureMulActionIsomorphic.of_measurableEquiv`,
  `PaperLib.MeasureTheory.IsFullMeasureMulActionIsomorphic.refl`,
  `PaperLib.MeasureTheory.IsFullMeasureMulActionIsomorphic.symm`,
  `PaperLib.MeasureTheory.IsFullMeasureMulActionIsomorphic.trans`,
  `PaperLib.MeasureTheory.IsFullMeasureMulActionIsomorphic.isFullMeasureIsomorphic_const_smul`,
  `PaperLib.MeasureTheory.IsFullMeasureMulActionIsomorphic.measure_univ_eq`: discrete continuity
  and equivalence-relation properties of full-measure action isomorphism.
* `PaperLib.MeasureTheory.IsGroupUniquelyErgodic.prod`,
  `PaperLib.MeasureTheory.IsGroupUniquelyErgodic.uniqueInvariantMeasure_prod`,
  `PaperLib.AddCircle.isGroupUniquelyErgodic_iff_of_vadd`,
  `PaperLib.AddCircle.isGroupUniquelyErgodic_of_vadd`,
  `PaperLib.AddCircle.uniqueInvariantMeasure_of_vadd`,
  `PaperLib.AddCircle.isGroupUniquelyErgodic_zsmul`,
  `PaperLib.AddCircle.uniqueInvariantMeasure_zsmul`,
  `PaperLib.AddCircle.isGroupStrictlyErgodic_zsmul`,
  `PaperLib.AddCircle.isGroupUniquelyErgodic_prod_of_vadd`,
  `PaperLib.AddCircle.uniqueInvariantMeasure_prod_of_vadd`: product unique ergodicity and
  irrational circle and two-torus rotations.
* Almost-one-to-one factor lifting (`PaperLib.MeasureTheory.IsGroupUniquelyErgodic`):
  `of_almost_injective_factor`, `map_uniqueInvariantMeasure_of_almost_injective_factor`,
  `isFullMeasureMulActionIsomorphic_of_almost_injective_factor`,
  `of_almost_injective_factor_of_mapsTo`, and
  `PaperLib.MeasureTheory.IsGroupStrictlyErgodic.of_almost_injective_factor`.
* Realization and sharpness (`PaperLib.MeasureTheory`):
  `exists_nontrivial_isGroupStrictlyErgodic`, `exists_nontrivial_not_isGroupUniquelyErgodic`,
  `exists_nontrivial_almost_injective_not_isGroupUniquelyErgodic_of_measure_ne_zero`:
  circle realization, non-unique ergodicity, and null-singular-locus sharpness.

## References

* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics **79**,
  Springer-Verlag, New York, 1982, ISBN 0-387-90599-5, doi:10.1007/978-1-4612-5775-2.
* H. Furstenberg, *Recurrence in Ergodic Theory and Combinatorial Number Theory*,
  Princeton University Press, Princeton, NJ, 1981, doi:10.1515/9781400855162.
* E. Glasner, *Ergodic Theory via Joinings*, Mathematical Surveys and Monographs **101**,
  American Mathematical Society, Providence, RI, 2003, doi:10.1090/surv/101.

## Tags

ergodic theory, unique ergodicity, strict ergodicity, almost one-to-one factor, torus rotation
-/

public section

universe w u v

open Filter Function Set TopologicalSpace
open scoped ENNReal Pointwise Topology

namespace PaperLib

namespace MeasureTheory

open _root_.MeasureTheory

/-! ### 1. Discrete Continuity & Full-Measure Multiplicative Action Isomorphism -/

section FullMeasureActionIsomorphism

/-- When `G` has the discrete topology, pointwise continuity `ContinuousConstSMul G X` suffices to
construct `MeasureTheory.IsGroupStrictlyErgodic G X`. -/
theorem IsGroupStrictlyErgodic.of_discreteTopology {G X : Type*} [Monoid G] [TopologicalSpace G]
    [DiscreteTopology G] [TopologicalSpace X] [MeasurableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [MulAction.IsMinimal G X] (h : IsGroupUniquelyErgodic G X) :
    IsGroupStrictlyErgodic G X :=
  ⟨⟨continuous_prod_of_discrete_left.mpr continuous_const_smul⟩, inferInstance, h⟩

/-- Two `G`-spaces `(X, μ)` and `(Y, ν)` are **full-measure action-isomorphic** if there exist
measurable `G`-forward-invariant full-measure subsets `X₀ ⊆ X` (`μ X₀ᶜ = 0`) and `Y₀ ⊆ Y`
(`ν Y₀ᶜ = 0`) together with a measure-preserving measurable equivalence `e : X₀ ≃ᵐ Y₀` with
respect to the subtype pullback measures intertwining the restricted `G`-actions. -/
def IsFullMeasureMulActionIsomorphic (G : Type*) {X Y : Type*} [SMul G X] [SMul G Y]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) : Prop :=
  ∃ (X₀ : Set X) (Y₀ : Set Y),
    MeasurableSet X₀ ∧ MeasurableSet Y₀ ∧ μ X₀ᶜ = 0 ∧ ν Y₀ᶜ = 0 ∧
      ∃ (hX₀ : ∀ g : G, MapsTo (g • ·) X₀ X₀) (_ : ∀ g : G, MapsTo (g • ·) Y₀ Y₀)
        (e : X₀ ≃ᵐ Y₀),
        MeasurePreserving e (Measure.comap Subtype.val μ) (Measure.comap Subtype.val ν) ∧
          ∀ (g : G) (x : X₀), (e ⟨g • x.1, hX₀ g x.2⟩).1 = g • (e x).1

/-- Logical characterization of `PaperLib.MeasureTheory.IsFullMeasureMulActionIsomorphic`. -/
lemma isFullMeasureMulActionIsomorphic_iff {G X Y : Type*} [SMul G X] [SMul G Y]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} :
    IsFullMeasureMulActionIsomorphic G μ ν ↔
      ∃ (X₀ : Set X) (Y₀ : Set Y),
        MeasurableSet X₀ ∧ MeasurableSet Y₀ ∧ μ X₀ᶜ = 0 ∧ ν Y₀ᶜ = 0 ∧
          ∃ (hX₀ : ∀ g : G, MapsTo (g • ·) X₀ X₀) (_ : ∀ g : G, MapsTo (g • ·) Y₀ Y₀)
            (e : X₀ ≃ᵐ Y₀),
            MeasurePreserving e (Measure.comap Subtype.val μ) (Measure.comap Subtype.val ν) ∧
              ∀ (g : G) (x : X₀), (e ⟨g • x.1, hX₀ g x.2⟩).1 = g • (e x).1 :=
  Iff.rfl

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsFullMeasureMulActionIsomorphic`. -/
lemma isFullMeasureMulActionIsomorphic_def (G : Type*) {X Y : Type*} [SMul G X] [SMul G Y]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) :
    IsFullMeasureMulActionIsomorphic G μ ν =
      ∃ (X₀ : Set X) (Y₀ : Set Y),
        MeasurableSet X₀ ∧ MeasurableSet Y₀ ∧ μ X₀ᶜ = 0 ∧ ν Y₀ᶜ = 0 ∧
          ∃ (hX₀ : ∀ g : G, MapsTo (g • ·) X₀ X₀) (_ : ∀ g : G, MapsTo (g • ·) Y₀ Y₀)
            (e : X₀ ≃ᵐ Y₀),
            MeasurePreserving e (Measure.comap Subtype.val μ) (Measure.comap Subtype.val ν) ∧
              ∀ (g : G) (x : X₀), (e ⟨g • x.1, hX₀ g x.2⟩).1 = g • (e x).1 :=
  propext isFullMeasureMulActionIsomorphic_iff

private lemma measurableEmbedding_of_comp_aux {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α → β} {g : β → γ} (hg : MeasurableEmbedding g) (hgf : MeasurableEmbedding (g ∘ f)) :
    MeasurableEmbedding f :=
  ⟨hgf.injective.of_comp, hg.measurable_comp_iff.mp hgf.measurable,
    fun _ hs ↦ hg.measurableSet_image.mp (by rw [← image_comp]; exact hgf.measurableSet_image' hs)⟩

private lemma measurePreserving_comap_of_comp_aux {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α → β} {g : β → γ} {μ : Measure α} {ρ : Measure γ}
    (hf : Measurable f) (hg : MeasurableEmbedding g) (h : MeasurePreserving (g ∘ f) μ ρ) :
    MeasurePreserving f μ (Measure.comap g ρ) :=
  ⟨hf, by rw [← hg.comap_map (μ.map f), Measure.map_map hg.measurable hf, h.map_eq]⟩

private lemma measurePreserving_subtype_coe_of_null_compl {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {s : Set X} (hs : MeasurableSet s) (hμ : μ sᶜ = 0) :
    MeasurePreserving (Subtype.val : s → X) (Measure.comap Subtype.val μ) μ :=
  ⟨measurable_subtype_coe, by
    rw [map_comap_subtype_coe hs, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)]⟩

/-- Every everywhere-defined measure-preserving `G`-equivariant measurable equivalence induces a
full-measure action isomorphism. -/
theorem IsFullMeasureMulActionIsomorphic.of_measurableEquiv {G X Y : Type*}
    [SMul G X] [SMul G Y] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν)
    (heq : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    IsFullMeasureMulActionIsomorphic G μ ν := by
  refine ⟨univ, univ, .univ, .univ, by simp, by simp, fun g ↦ mapsTo_univ (g • ·) univ,
    fun g ↦ mapsTo_univ (g • ·) univ, ?_⟩
  let euX : (univ : Set X) ≃ᵐ X := MeasurableEquiv.Set.univ X
  let euY : (univ : Set Y) ≃ᵐ Y := MeasurableEquiv.Set.univ Y
  refine ⟨(euX.trans e).trans euY.symm, ?_, fun g x ↦ heq g x.1⟩
  exact ((measurePreserving_subtype_coe_of_null_compl ν .univ (by simp)).symm euY).comp
    (he.comp (measurePreserving_subtype_coe_of_null_compl μ .univ (by simp)))

/-- `PaperLib.MeasureTheory.IsFullMeasureMulActionIsomorphic` is reflexive. -/
theorem IsFullMeasureMulActionIsomorphic.refl (G : Type*) {X : Type*} [SMul G X]
    [MeasurableSpace X] (μ : Measure X) : IsFullMeasureMulActionIsomorphic G μ μ :=
  of_measurableEquiv (MeasurableEquiv.refl X) (MeasurePreserving.id μ) fun _ _ ↦ rfl

/-- `PaperLib.MeasureTheory.IsFullMeasureMulActionIsomorphic` is symmetric. -/
theorem IsFullMeasureMulActionIsomorphic.symm {G X Y : Type*} [SMul G X] [SMul G Y]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (h : IsFullMeasureMulActionIsomorphic G μ ν) : IsFullMeasureMulActionIsomorphic G ν μ := by
  rcases h with ⟨X₀, Y₀, hX₀, hY₀, hμ, hν, hGX₀, hGY₀, e, he, hconj⟩
  refine ⟨Y₀, X₀, hY₀, hX₀, hν, hμ, hGY₀, hGX₀, e.symm, he.symm e, fun g y ↦ ?_⟩
  have hconj_val : (e ⟨g • (e.symm y).1, hGX₀ g (e.symm y).2⟩).1 = g • y.1 := by
    simpa only [e.apply_symm_apply] using hconj g (e.symm y)
  have hconj_sub : e ⟨g • (e.symm y).1, hGX₀ g (e.symm y).2⟩ = ⟨g • y.1, hGY₀ g y.2⟩ :=
    Subtype.ext hconj_val
  exact congrArg Subtype.val (e.symm_apply_eq.mpr hconj_sub.symm)

private structure SubtypeActionEmbeddingIso (G : Type*) {X Y : Type*} [SMul G X] [SMul G Y]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) where
  domain : Set X
  measurableSet_domain : MeasurableSet domain
  measure_compl_domain : μ domainᶜ = 0
  mapsTo_domain : ∀ g : G, MapsTo (g • ·) domain domain
  toFun : domain → Y
  measurableEmbedding : MeasurableEmbedding toFun
  measure_compl_range : ν (range toFun)ᶜ = 0
  measurePreserving : MeasurePreserving toFun (Measure.comap Subtype.val μ) ν
  conj (g : G) (x : domain) : toFun ⟨g • x.1, mapsTo_domain g x.2⟩ = g • toFun x

private noncomputable def subtypeActionEmbeddingIsoOfEquiv {G X Y : Type*}
    [SMul G X] [SMul G Y] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {X₀ : Set X} {Y₀ : Set Y}
    (hX₀ : MeasurableSet X₀) (hY₀ : MeasurableSet Y₀)
    (hμ : μ X₀ᶜ = 0) (hν : ν Y₀ᶜ = 0)
    (hGX₀ : ∀ g : G, MapsTo (g • ·) X₀ X₀) (e : X₀ ≃ᵐ Y₀)
    (he : MeasurePreserving e (Measure.comap Subtype.val μ) (Measure.comap Subtype.val ν))
    (hconj : ∀ (g : G) (x : X₀), (e ⟨g • x.1, hGX₀ g x.2⟩).1 = g • (e x).1) :
    SubtypeActionEmbeddingIso G μ ν where
  domain := X₀
  measurableSet_domain := hX₀
  measure_compl_domain := hμ
  mapsTo_domain := hGX₀
  toFun := Subtype.val ∘ e
  measurableEmbedding := (MeasurableEmbedding.subtype_coe hY₀).comp e.measurableEmbedding
  measure_compl_range := by
    have h_range : range (Subtype.val ∘ (e : X₀ → Y₀)) = Y₀ := by
      rw [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]
    rwa [h_range]
  measurePreserving := (measurePreserving_subtype_coe_of_null_compl ν hY₀ hν).comp he
  conj g x := hconj g x

private theorem SubtypeActionEmbeddingIso.isFullMeasureMulActionIsomorphic {G X Y : Type*}
    [SMul G X] [SMul G Y] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (E : SubtypeActionEmbeddingIso G μ ν) :
    IsFullMeasureMulActionIsomorphic G μ ν := by
  have hY₀ : MeasurableSet (range E.toFun) := E.measurableEmbedding.measurableSet_range
  have hGY₀ : ∀ g : G, MapsTo (g • ·) (range E.toFun) (range E.toFun) := fun g ↦ by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨g • x.1, E.mapsTo_domain g x.2⟩, E.conj g x⟩
  refine ⟨E.domain, range E.toFun, E.measurableSet_domain, hY₀, E.measure_compl_domain,
    E.measure_compl_range, E.mapsTo_domain, hGY₀, ?_⟩
  let e : E.domain ≃ᵐ range E.toFun := E.measurableEmbedding.equivRange
  have h_comp : (Subtype.val : range E.toFun → Y) ∘ e = E.toFun := funext fun x ↦ by simp [e]
  exact ⟨e, measurePreserving_comap_of_comp_aux e.measurable
    (MeasurableEmbedding.subtype_coe hY₀) (h_comp.symm ▸ E.measurePreserving),
    fun g x ↦ by simpa [e] using E.conj g x⟩

private noncomputable def SubtypeActionEmbeddingIso.trans {G X Y Z : Type*}
    [SMul G X] [SMul G Y] [SMul G Z] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
    (E₁ : SubtypeActionEmbeddingIso G μ ν) (E₂ : SubtypeActionEmbeddingIso G ν ρ) :
    SubtypeActionEmbeddingIso G μ ρ := by
  -- Step 1: Restrict `E₁.domain` to `X₁ = E₁⁻¹(E₂.domain)` and prove measurability,
  -- nullity of its complement, and forward `G`-invariance.
  let X₁ : Set X := Subtype.val '' (E₁.toFun ⁻¹' E₂.domain)
  have hmem : ∀ {x : X}, x ∈ X₁ ↔ ∃ hx : x ∈ E₁.domain, E₁.toFun ⟨x, hx⟩ ∈ E₂.domain :=
    fun {x} ↦ ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨y.2, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨⟨x, hx⟩, hy, rfl⟩⟩
  have hX₁ : MeasurableSet X₁ :=
    (MeasurableEmbedding.subtype_coe E₁.measurableSet_domain).measurableSet_image.mpr
      (E₁.measurableEmbedding.measurable E₂.measurableSet_domain)
  have hX₁_null : μ X₁ᶜ = 0 := by
    have h_sub : X₁ᶜ ⊆ E₁.domainᶜ ∪ Subtype.val '' (E₁.toFun ⁻¹' E₂.domainᶜ) := fun x hx ↦ by
      by_cases hx₁ : x ∈ E₁.domain
      · exact Or.inr ⟨⟨x, hx₁⟩, fun hx₂ ↦ hx (hmem.mpr ⟨hx₁, hx₂⟩), rfl⟩
      · exact Or.inl hx₁
    have h_img_null : μ (Subtype.val '' (E₁.toFun ⁻¹' E₂.domainᶜ)) = 0 := by
      rw [← comap_subtype_coe_apply E₁.measurableSet_domain,
        E₁.measurePreserving.measure_preimage E₂.measurableSet_domain.compl.nullMeasurableSet]
      exact E₂.measure_compl_domain
    exact measure_mono_null h_sub (measure_union_null E₁.measure_compl_domain h_img_null)
  have hX₁_inv : ∀ g : G, MapsTo (g • ·) X₁ X₁ := fun g x hx ↦ by
    rcases hmem.mp hx with ⟨hx₁, hx₂⟩
    exact hmem.mpr ⟨E₁.mapsTo_domain g hx₁, E₁.conj g ⟨x, hx₁⟩ ▸ E₂.mapsTo_domain g hx₂⟩
  -- Step 2: Factor `X₁ → E₁.domain → E₂.domain` as measure-preserving measurable embeddings.
  let j₁ : X₁ → E₁.domain := fun x ↦ ⟨x.1, (hmem.mp x.2).1⟩
  let j₂ : X₁ → E₂.domain := fun x ↦ ⟨E₁.toFun (j₁ x), (hmem.mp x.2).2⟩
  have hj₁_emb : MeasurableEmbedding j₁ :=
    measurableEmbedding_of_comp_aux (MeasurableEmbedding.subtype_coe E₁.measurableSet_domain)
      (MeasurableEmbedding.subtype_coe hX₁)
  have hj₁_mp : MeasurePreserving j₁ (Measure.comap Subtype.val μ) (Measure.comap Subtype.val μ) :=
    measurePreserving_comap_of_comp_aux hj₁_emb.measurable
      (MeasurableEmbedding.subtype_coe E₁.measurableSet_domain)
      (measurePreserving_subtype_coe_of_null_compl μ hX₁ hX₁_null)
  have hj₂_emb : MeasurableEmbedding j₂ :=
    measurableEmbedding_of_comp_aux (MeasurableEmbedding.subtype_coe E₂.measurableSet_domain)
      (E₁.measurableEmbedding.comp hj₁_emb)
  have hj₂_mp : MeasurePreserving j₂ (Measure.comap Subtype.val μ) (Measure.comap Subtype.val ν) :=
    measurePreserving_comap_of_comp_aux hj₂_emb.measurable
      (MeasurableEmbedding.subtype_coe E₂.measurableSet_domain) (E₁.measurePreserving.comp hj₁_mp)
  -- Step 3: Show the composite range in `Z` is conull and assemble the composite intertwiner.
  have h_range_null : ρ (range (E₂.toFun ∘ j₂))ᶜ = 0 := by
    have h_sub : (range (E₂.toFun ∘ j₂))ᶜ ⊆
        (range E₂.toFun)ᶜ ∪ E₂.toFun '' (Subtype.val ⁻¹' (range E₁.toFun)ᶜ) := fun z hz ↦ by
      by_cases hz₂ : z ∈ range E₂.toFun
      · rcases hz₂ with ⟨y, rfl⟩
        refine Or.inr ⟨y, fun ⟨x, hx⟩ ↦ ?_, rfl⟩
        have hx' : x.1 ∈ X₁ := ⟨x, show E₁.toFun x ∈ E₂.domain from hx.symm ▸ y.2, rfl⟩
        exact hz ⟨⟨x.1, hx'⟩, congrArg E₂.toFun (Subtype.ext hx)⟩
      · exact Or.inl hz₂
    have h_comap : Measure.comap E₂.toFun ρ = Measure.comap Subtype.val ν :=
      (congrArg (Measure.comap E₂.toFun) E₂.measurePreserving.map_eq.symm).trans
        (E₂.measurableEmbedding.comap_map _)
    have h_img_null : ρ (E₂.toFun '' (Subtype.val ⁻¹' (range E₁.toFun)ᶜ)) = 0 := by
      rw [← E₂.measurableEmbedding.comap_apply, h_comap,
        comap_subtype_coe_apply E₂.measurableSet_domain]
      exact measure_mono_null (image_preimage_subset _ _) E₁.measure_compl_range
    exact measure_mono_null h_sub (measure_union_null E₂.measure_compl_range h_img_null)
  exact {
    domain := X₁, measurableSet_domain := hX₁, measure_compl_domain := hX₁_null,
    mapsTo_domain := hX₁_inv, toFun := E₂.toFun ∘ j₂,
    measurableEmbedding := E₂.measurableEmbedding.comp hj₂_emb,
    measure_compl_range := h_range_null,
    measurePreserving := E₂.measurePreserving.comp hj₂_mp,
    conj := fun g x ↦ by
      have hj₂_conj : j₂ ⟨g • x.1, hX₁_inv g x.2⟩ =
          ⟨g • (j₂ x).1, E₂.mapsTo_domain g (j₂ x).2⟩ := Subtype.ext (E₁.conj g (j₁ x))
      change E₂.toFun (j₂ ⟨g • x.1, hX₁_inv g x.2⟩) = g • E₂.toFun (j₂ x)
      rw [hj₂_conj, E₂.conj] }

/-- `PaperLib.MeasureTheory.IsFullMeasureMulActionIsomorphic` is transitive. -/
theorem IsFullMeasureMulActionIsomorphic.trans {G X Y Z : Type*}
    [SMul G X] [SMul G Y] [SMul G Z] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
    (h₁ : IsFullMeasureMulActionIsomorphic G μ ν)
    (h₂ : IsFullMeasureMulActionIsomorphic G ν ρ) :
    IsFullMeasureMulActionIsomorphic G μ ρ := by
  rcases h₁ with ⟨X₀, Y₀, hX₀, hY₀, hμ, hν, hGX₀, _, e₁, he₁, hc₁⟩
  rcases h₂ with ⟨Y₁, Z₁, hY₁, hZ₁, hν₁, hρ, hGY₁, _, e₂, he₂, hc₂⟩
  exact ((subtypeActionEmbeddingIsoOfEquiv hX₀ hY₀ hμ hν hGX₀ e₁ he₁ hc₁).trans
    (subtypeActionEmbeddingIsoOfEquiv hY₁ hZ₁ hν₁ hρ hGY₁ e₂ he₂ hc₂)
    |>.isFullMeasureMulActionIsomorphic)

/-- For every `g : G`, full-measure action isomorphism specializes to single-map full-measure
isomorphism `MeasureTheory.IsFullMeasureIsomorphic (g • ·) μ (g • ·) ν`. -/
theorem IsFullMeasureMulActionIsomorphic.isFullMeasureIsomorphic_const_smul {G X Y : Type*}
    [SMul G X] [SMul G Y] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (h : IsFullMeasureMulActionIsomorphic G μ ν) (g : G) :
    IsFullMeasureIsomorphic (g • ·) μ (g • ·) ν := by
  rcases h with ⟨X₀, Y₀, hX₀, hY₀, hμ, hν, hGX₀, hGY₀, e, he, hconj⟩
  exact ⟨X₀, Y₀, hX₀, hY₀, hμ, hν, hGX₀ g, hGY₀ g, e, he, fun x ↦ Subtype.ext (hconj g x)⟩

/-- Total-mass preservation under `PaperLib.MeasureTheory.IsFullMeasureMulActionIsomorphic`:
`μ Set.univ = ν Set.univ`. -/
theorem IsFullMeasureMulActionIsomorphic.measure_univ_eq {G X Y : Type*}
    [SMul G X] [SMul G Y] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (h : IsFullMeasureMulActionIsomorphic G μ ν) :
    μ Set.univ = ν Set.univ := by
  rcases h with ⟨X₀, Y₀, hX₀, hY₀, hμ, hν, _, _, e, he, _⟩
  have hμ_univ : μ Set.univ = (Measure.comap (Subtype.val : X₀ → X) μ) Set.univ := by
    rw [comap_subtype_coe_apply hX₀, image_univ, Subtype.range_coe,
      ← measure_add_measure_compl hX₀, hμ, add_zero]
  have hν_univ : ν Set.univ = (Measure.comap (Subtype.val : Y₀ → Y) ν) Set.univ := by
    rw [comap_subtype_coe_apply hY₀, image_univ, Subtype.range_coe,
      ← measure_add_measure_compl hY₀, hν, add_zero]
  have hcomap_univ : (Measure.comap (Subtype.val : X₀ → X) μ) Set.univ =
      (Measure.comap (Subtype.val : Y₀ → Y) ν) Set.univ := by
    rw [← he.measure_preimage MeasurableSet.univ.nullMeasurableSet, preimage_univ]
  exact hμ_univ.trans (hcomap_univ.trans hν_univ.symm)

end FullMeasureActionIsomorphism

/-! ### 2. Product Unique Ergodicity -/

section ProductUniqueErgodicity

private lemma smulInvariantMeasure_prod {G₁ G₂ X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂]
    [SMul G₁ X₁] [MeasurableConstSMul G₁ X₁]
    [SMul G₂ X₂] [MeasurableConstSMul G₂ X₂]
    [SMul (G₁ × G₂) (X₁ × X₂)]
    (hsmul : ∀ (g₁ : G₁) (g₂ : G₂) (x₁ : X₁) (x₂ : X₂),
      (g₁, g₂) • (x₁, x₂) = (g₁ • x₁, g₂ • x₂))
    {μ₁ : Measure X₁} {μ₂ : Measure X₂}
    (h₁_inv : SMulInvariantMeasure G₁ X₁ μ₁) (h₂_inv : SMulInvariantMeasure G₂ X₂ μ₂)
    [SFinite μ₁] [SFinite μ₂] :
    SMulInvariantMeasure (G₁ × G₂) (X₁ × X₂) (μ₁.prod μ₂) := ⟨fun g s hs ↦ by
  have heq : (g • · : X₁ × X₂ → X₁ × X₂) = Prod.map (g.1 • ·) (g.2 • ·) :=
    funext fun ⟨x₁, x₂⟩ ↦ hsmul g.1 g.2 x₁ x₂
  rw [heq]
  exact ((measurePreserving_smul g.1 μ₁).prod (measurePreserving_smul g.2 μ₂)).measure_preimage
    hs.nullMeasurableSet⟩

/-- **Product permanence of group unique ergodicity**: if `(G₁, X₁)` and `(G₂, X₂)` are uniquely
ergodic monoid actions with measurable phase maps, then any coordinatewise action of `G₁ × G₂` on
`X₁ × X₂` satisfying `(g₁, g₂) • (x₁, x₂) = (g₁ • x₁, g₂ • x₂)` is uniquely ergodic. -/
theorem IsGroupUniquelyErgodic.prod {G₁ G₂ X₁ X₂ : Type*} [Monoid G₁] [Monoid G₂]
    [MeasurableSpace X₁] [MeasurableSpace X₂]
    [MulAction G₁ X₁] [MeasurableConstSMul G₁ X₁]
    [MulAction G₂ X₂] [MeasurableConstSMul G₂ X₂]
    [SMul (G₁ × G₂) (X₁ × X₂)]
    (hsmul : ∀ (g₁ : G₁) (g₂ : G₂) (x₁ : X₁) (x₂ : X₂),
      (g₁, g₂) • (x₁, x₂) = (g₁ • x₁, g₂ • x₂))
    (h₁ : IsGroupUniquelyErgodic G₁ X₁) (h₂ : IsGroupUniquelyErgodic G₂ X₂) :
    IsGroupUniquelyErgodic (G₁ × G₂) (X₁ × X₂) := by
  -- Step 1: Exhibit the invariant product probability measure `μ₁.prod μ₂`.
  let μ₁ := h₁.uniqueInvariantMeasure
  let μ₂ := h₂.uniqueInvariantMeasure
  have h₁_inv : SMulInvariantMeasure G₁ X₁ μ₁ := h₁.smulInvariantMeasure_uniqueInvariantMeasure
  have _ : IsProbabilityMeasure μ₁ := h₁.isProbabilityMeasure_uniqueInvariantMeasure
  have h₂_inv : SMulInvariantMeasure G₂ X₂ μ₂ := h₂.smulInvariantMeasure_uniqueInvariantMeasure
  have _ : IsProbabilityMeasure μ₂ := h₂.isProbabilityMeasure_uniqueInvariantMeasure
  have hprod_inv := smulInvariantMeasure_prod hsmul h₁_inv h₂_inv
  refine ⟨μ₁.prod μ₂, ⟨hprod_inv, inferInstance⟩, fun ρ ⟨hρ_inv, hρ_prob⟩ ↦ ?_⟩
  -- Step 2: Identify the second marginal `ρ.map Prod.snd = μ₂` using actions of `(1, g₂)`.
  have _ : SMulInvariantMeasure (G₁ × G₂) (X₁ × X₂) ρ := hρ_inv
  have _ : IsProbabilityMeasure ρ := hρ_prob
  have hsnd_inv : SMulInvariantMeasure G₂ X₂ (ρ.map Prod.snd) := ⟨fun g₂ B hB ↦ by
    rw [Measure.map_apply measurable_snd (hB.preimage (measurable_const_smul g₂)),
      Measure.map_apply measurable_snd hB]
    have hpre : Prod.snd ⁻¹' ((g₂ • ·) ⁻¹' B) =
        (((1 : G₁), g₂) • · : X₁ × X₂ → X₁ × X₂) ⁻¹' (Prod.snd ⁻¹' B) := by
      ext ⟨x₁, x₂⟩
      simp [hsmul, one_smul]
    rw [hpre, SMulInvariantMeasure.measure_preimage_smul ((1 : G₁), g₂) (measurable_snd hB)]⟩
  have hsnd_eq : ρ.map Prod.snd = μ₂ :=
    h₂.eq_uniqueInvariantMeasure hsnd_inv
      ⟨by rw [Measure.map_apply measurable_snd .univ, preimage_univ, measure_univ]⟩
  have huniv_prod : ∀ {B : Set X₂}, MeasurableSet B → ρ (Set.univ ×ˢ B) = μ₂ B := fun {B} hB ↦ by
    have hpre : (Set.univ : Set X₁) ×ˢ B = Prod.snd ⁻¹' B := by ext ⟨_, _⟩; simp
    rw [hpre, ← Measure.map_apply measurable_snd hB, hsnd_eq]
  -- Step 3: Normalize each positive-measure vertical fiber `S ↦ ρ (S ×ˢ B)` to match `μ₁`.
  symm
  refine Measure.prod_eq fun A B hA hB ↦ ?_
  by_cases hB0 : μ₂ B = 0
  · have hle : ρ (A ×ˢ B) ≤ ρ (Set.univ ×ˢ B) :=
      measure_mono (Set.prod_mono (subset_univ A) Subset.rfl)
    rw [huniv_prod hB, hB0, nonpos_iff_eq_zero] at hle
    rw [hle, hB0, mul_zero]
  · let slice : Measure X₁ := (ρ.restrict (Set.univ ×ˢ B)).map Prod.fst
    have hslice_apply : ∀ {S : Set X₁}, MeasurableSet S → slice S = ρ (S ×ˢ B) := fun {S} hS ↦ by
      rw [Measure.map_apply measurable_fst hS, Measure.restrict_apply (measurable_fst hS)]
      congr 1; ext ⟨x₁, x₂⟩; simp
    have hslice_inv : SMulInvariantMeasure G₁ X₁ slice := ⟨fun g₁ S hS ↦ by
      rw [hslice_apply (hS.preimage (measurable_const_smul g₁)), hslice_apply hS]
      have hpre : ((g₁ • ·) ⁻¹' S) ×ˢ B =
          ((g₁, (1 : G₂)) • · : X₁ × X₂ → X₁ × X₂) ⁻¹' (S ×ˢ B) := by
        ext ⟨x₁, x₂⟩; simp [hsmul, one_smul]
      rw [hpre, SMulInvariantMeasure.measure_preimage_smul (g₁, (1 : G₂)) (hS.prod hB)]⟩
    let ν : Measure X₁ := (μ₂ B)⁻¹ • slice
    have hν_prob : IsProbabilityMeasure ν := ⟨by
      rw [smul_apply, smul_eq_mul, hslice_apply .univ, huniv_prod hB]
      exact ENNReal.inv_mul_cancel hB0 (measure_ne_top μ₂ B)⟩
    have hν_eq : ν = μ₁ := h₁.eq_uniqueInvariantMeasure (SMulInvariantMeasure.smul _) hν_prob
    have heval : (μ₂ B)⁻¹ * ρ (A ×ˢ B) = μ₁ A := by
      simpa [ν, hslice_apply hA] using congr_arg (fun m : Measure X₁ ↦ m A) hν_eq
    calc
      ρ (A ×ˢ B) = μ₂ B * ((μ₂ B)⁻¹ * ρ (A ×ˢ B)) := by
        rw [ENNReal.mul_inv_cancel_left hB0 (measure_ne_top μ₂ B)]
      _ = μ₁ A * μ₂ B := by rw [heval, mul_comm]

/-- The unique invariant probability measure of a coordinatewise product
`PaperLib.MeasureTheory.IsGroupUniquelyErgodic.prod` equals
`h₁.uniqueInvariantMeasure.prod h₂.uniqueInvariantMeasure`. -/
theorem IsGroupUniquelyErgodic.uniqueInvariantMeasure_prod {G₁ G₂ X₁ X₂ : Type*}
    [Monoid G₁] [Monoid G₂] [MeasurableSpace X₁] [MeasurableSpace X₂]
    [MulAction G₁ X₁] [MeasurableConstSMul G₁ X₁]
    [MulAction G₂ X₂] [MeasurableConstSMul G₂ X₂]
    [SMul (G₁ × G₂) (X₁ × X₂)]
    (hsmul : ∀ (g₁ : G₁) (g₂ : G₂) (x₁ : X₁) (x₂ : X₂),
      (g₁, g₂) • (x₁, x₂) = (g₁ • x₁, g₂ • x₂))
    (h₁ : IsGroupUniquelyErgodic G₁ X₁) (h₂ : IsGroupUniquelyErgodic G₂ X₂) :
    (IsGroupUniquelyErgodic.prod hsmul h₁ h₂).uniqueInvariantMeasure =
      h₁.uniqueInvariantMeasure.prod h₂.uniqueInvariantMeasure := by
  let μ₁ := h₁.uniqueInvariantMeasure
  let μ₂ := h₂.uniqueInvariantMeasure
  have h₁_inv : SMulInvariantMeasure G₁ X₁ μ₁ := h₁.smulInvariantMeasure_uniqueInvariantMeasure
  have _ : IsProbabilityMeasure μ₁ := h₁.isProbabilityMeasure_uniqueInvariantMeasure
  have h₂_inv : SMulInvariantMeasure G₂ X₂ μ₂ := h₂.smulInvariantMeasure_uniqueInvariantMeasure
  have _ : IsProbabilityMeasure μ₂ := h₂.isProbabilityMeasure_uniqueInvariantMeasure
  have hprod_inv := smulInvariantMeasure_prod hsmul h₁_inv h₂_inv
  exact ((IsGroupUniquelyErgodic.prod hsmul h₁ h₂).eq_uniqueInvariantMeasure
    hprod_inv inferInstance).symm

end ProductUniqueErgodicity

end MeasureTheory

/-! ### 3. Irrational Circle and Torus Rotations -/

namespace AddCircle

open _root_.MeasureTheory _root_.AddCircle

section IrrationalRotations

variable {p : ℝ} [Fact (0 < p)]

private lemma smulInvariantMeasure_haarAddCircle_of_vadd {a : AddCircle p}
    {_ : VAdd ℤ (AddCircle p)} (hvadd : ∀ (k : ℤ) (x : AddCircle p), k +ᵥ x = x + k • a) :
    SMulInvariantMeasure (Multiplicative ℤ) (AddCircle p) (@haarAddCircle p _) := ⟨fun k s hs ↦ by
  have hk : (k • · : AddCircle p → AddCircle p) = ((Multiplicative.toAdd k) • a + ·) :=
    funext fun x ↦ by
      change (Multiplicative.toAdd k) +ᵥ x = (Multiplicative.toAdd k) • a + x
      rw [hvadd (Multiplicative.toAdd k) x, add_comm]
  rw [hk]
  exact (measurePreserving_add_left (@haarAddCircle p _)
    ((Multiplicative.toAdd k) • a)).measure_preimage hs.nullMeasurableSet⟩

/-- Any additive `ℤ`-action on `AddCircle p` (`p > 0`) satisfying `k +ᵥ x = x + k • a`
is uniquely ergodic (as a `Multiplicative ℤ`-action) if and only if `a` has infinite additive order
(`addOrderOf a = 0`). -/
theorem isGroupUniquelyErgodic_iff_of_vadd {a : AddCircle p} {_ : VAdd ℤ (AddCircle p)}
    (hvadd : ∀ (k : ℤ) (x : AddCircle p), k +ᵥ x = x + k • a) :
    IsGroupUniquelyErgodic (Multiplicative ℤ) (AddCircle p) ↔ addOrderOf a = 0 := by
  rw [← isUniquelyErgodic_add_left_iff (a := a)]
  have h_iff : ∀ μ : Measure (AddCircle p),
      SMulInvariantMeasure (Multiplicative ℤ) (AddCircle p) μ ↔
        MeasurePreserving (a + ·) μ μ := fun μ ↦ by
    refine ⟨fun hinv ↦ ⟨measurable_const_add a, Measure.ext fun s hs ↦ ?_⟩,
      fun hmp ↦ ⟨fun k s hs ↦ ?_⟩⟩
    · rw [Measure.map_apply (measurable_const_add a) hs]
      have hrot_one : (a + ·) = ((Multiplicative.ofAdd (1 : ℤ)) • · : AddCircle p → AddCircle p) :=
        funext fun x ↦ by
          change a + x = (1 : ℤ) +ᵥ x
          rw [hvadd 1 x, one_smul, add_comm]
      rw [hrot_one]
      exact hinv.measure_preimage_smul (Multiplicative.ofAdd (1 : ℤ)) hs
    · have hmp_neg : MeasurePreserving (-a + ·) μ μ :=
        hmp.symm (Homeomorph.addLeft a).toMeasurableEquiv
      have hmp_zsmul : ∀ m : ℤ, MeasurePreserving (m • a + ·) μ μ := fun m ↦ by
        induction m with
        | zero => exact (by ext x; simp : ((0 : ℤ) • a + ·) = id) ▸ MeasurePreserving.id μ
        | succ n ih =>
          have hcomp : (((n : ℤ) + 1) • a + ·) = (a + ·) ∘ ((n : ℤ) • a + ·) := by
            ext x; simp [add_smul, add_assoc, add_comm a]
          exact hcomp ▸ hmp.comp ih
        | pred n ih =>
          have hcomp : ((-(n : ℤ) - 1) • a + ·) = (-a + ·) ∘ (-(n : ℤ) • a + ·) := by
            ext x; simp [sub_eq_add_neg, add_smul, add_assoc, add_comm (-a)]
          exact hcomp ▸ hmp_neg.comp ih
      have hk : (k • · : AddCircle p → AddCircle p) = ((Multiplicative.toAdd k) • a + ·) :=
        funext fun x ↦ by
          change (Multiplicative.toAdd k) +ᵥ x = (Multiplicative.toAdd k) • a + x
          rw [hvadd (Multiplicative.toAdd k) x, add_comm]
      rw [hk]
      exact (hmp_zsmul (Multiplicative.toAdd k)).measure_preimage hs.nullMeasurableSet
  rw [isGroupUniquelyErgodic_iff, isUniquelyErgodic_iff]
  exact existsUnique_congr fun μ ↦ and_congr_left' (h_iff μ)

/-- If `a : AddCircle p` (`p > 0`) has infinite additive order (`addOrderOf a = 0`),
then any `ℤ`-action satisfying `k +ᵥ x = x + k • a` is uniquely ergodic as a
`Multiplicative ℤ`-action. -/
theorem isGroupUniquelyErgodic_of_vadd {a : AddCircle p} {_ : VAdd ℤ (AddCircle p)}
    (hvadd : ∀ (k : ℤ) (x : AddCircle p), k +ᵥ x = x + k • a) (ha : addOrderOf a = 0) :
    IsGroupUniquelyErgodic (Multiplicative ℤ) (AddCircle p) :=
  (isGroupUniquelyErgodic_iff_of_vadd hvadd).mpr ha

/-- When `k +ᵥ x = x + k • a` is uniquely ergodic on `AddCircle p`, its unique invariant
probability measure is `AddCircle.haarAddCircle`. -/
theorem uniqueInvariantMeasure_of_vadd {a : AddCircle p} {_ : VAdd ℤ (AddCircle p)}
    (hvadd : ∀ (k : ℤ) (x : AddCircle p), k +ᵥ x = x + k • a)
    (h : IsGroupUniquelyErgodic (Multiplicative ℤ) (AddCircle p)) :
    h.uniqueInvariantMeasure = @haarAddCircle p _ :=
  (h.eq_uniqueInvariantMeasure (smulInvariantMeasure_haarAddCircle_of_vadd hvadd)
    inferInstance).symm

/-- Canonical additive `ℤ`-action on `AddCircle p` generated by rotation by `a`:
`k +ᵥ x = x + k • a`. -/
@[expose, instance_reducible]
def zsmulAddAction {p : ℝ} (a : AddCircle p) : AddAction ℤ (AddCircle p) where
  vadd k x := x + k • a
  zero_vadd x := by change x + (0 : ℤ) • a = x; simp
  add_vadd k₁ k₂ x := by change x + (k₁ + k₂) • a = (x + k₂ • a) + k₁ • a; rw [add_zsmul]; abel

/-- Pointwise evaluation of `PaperLib.AddCircle.zsmulAddAction`. -/
theorem zsmulAddAction_vadd {p : ℝ} (a : AddCircle p) (k : ℤ) (x : AddCircle p) :
    @VAdd.vadd ℤ (AddCircle p) (zsmulAddAction a).toVAdd k x = x + k • a := by
  rfl

/-- **Kronecker–Weyl `ℤ`-action unique ergodicity**: for `a : AddCircle p` (`p > 0`) with
`addOrderOf a = 0`, the rotation action `PaperLib.AddCircle.zsmulAddAction a` is uniquely ergodic
as a `Multiplicative ℤ`-action. -/
theorem isGroupUniquelyErgodic_zsmul {a : AddCircle p} (ha : addOrderOf a = 0) :
    let _ : AddAction ℤ (AddCircle p) := zsmulAddAction a
    IsGroupUniquelyErgodic (Multiplicative ℤ) (AddCircle p) := by
  dsimp only
  let _ : AddAction ℤ (AddCircle p) := zsmulAddAction a
  exact isGroupUniquelyErgodic_of_vadd (fun _ _ ↦ rfl) ha

/-- The unique invariant probability measure of `PaperLib.AddCircle.isGroupUniquelyErgodic_zsmul`
is `AddCircle.haarAddCircle`. -/
theorem uniqueInvariantMeasure_zsmul {a : AddCircle p} (ha : addOrderOf a = 0) :
    let _ : AddAction ℤ (AddCircle p) := zsmulAddAction a
    (isGroupUniquelyErgodic_zsmul ha).uniqueInvariantMeasure = @haarAddCircle p _ := by
  dsimp only
  let _ : AddAction ℤ (AddCircle p) := zsmulAddAction a
  exact uniqueInvariantMeasure_of_vadd (fun _ _ ↦ rfl) (isGroupUniquelyErgodic_zsmul ha)

/-- For `a : AddCircle p` (`p > 0`) with `addOrderOf a = 0`, the rotation action
`PaperLib.AddCircle.zsmulAddAction a` is strictly ergodic
(`MeasureTheory.IsGroupStrictlyErgodic (Multiplicative ℤ) (AddCircle p)`). -/
theorem isGroupStrictlyErgodic_zsmul {a : AddCircle p} (ha : addOrderOf a = 0) :
    let _ : AddAction ℤ (AddCircle p) := zsmulAddAction a
    IsGroupStrictlyErgodic (Multiplicative ℤ) (AddCircle p) := by
  dsimp only
  let _ : AddAction ℤ (AddCircle p) := zsmulAddAction a
  have _ : ContinuousConstSMul (Multiplicative ℤ) (AddCircle p) :=
    ⟨fun k ↦ continuous_add_const ((Multiplicative.toAdd k) • a)⟩
  have hd : DenseRange (· • a : ℤ → AddCircle p) := denseRange_zsmul_iff.mpr ha
  have _ : MulAction.IsMinimal (Multiplicative ℤ) (AddCircle p) := ⟨fun x ↦
    dense_iff_inter_open.mpr fun U hUo ⟨y, hyU⟩ ↦ by
      obtain ⟨_, hz, k, rfl⟩ := hd.inter_open_nonempty ((x + ·) ⁻¹' U)
        (hUo.preimage (continuous_const_add x)) ⟨-x + y, by simpa using hyU⟩
      exact ⟨x + k • a, hz, Multiplicative.ofAdd k, rfl⟩⟩
  exact PaperLib.MeasureTheory.IsGroupStrictlyErgodic.of_discreteTopology
    (isGroupUniquelyErgodic_zsmul ha)

/-- **Unique ergodicity of coordinatewise irrational `ℤ × ℤ` torus rotations**: if
`a : AddCircle p` and `b : AddCircle q` (`p, q > 0`) both have infinite additive order, then any
coordinatewise `ℤ × ℤ`-action `(m, n) +ᵥ (x, y) = (x + m • a, y + n • b)` on
`AddCircle p × AddCircle q` is uniquely ergodic as a `Multiplicative (ℤ × ℤ)`-action. -/
theorem isGroupUniquelyErgodic_prod_of_vadd {q : ℝ} [Fact (0 < q)]
    {a : AddCircle p} {b : AddCircle q} {_ : VAdd (ℤ × ℤ) (AddCircle p × AddCircle q)}
    (hvadd : ∀ (m n : ℤ) (x : AddCircle p) (y : AddCircle q),
      (m, n) +ᵥ (x, y) = (x + m • a, y + n • b))
    (ha : addOrderOf a = 0) (hb : addOrderOf b = 0) :
    IsGroupUniquelyErgodic (Multiplicative (ℤ × ℤ)) (AddCircle p × AddCircle q) := by
  let _ : AddAction ℤ (AddCircle p) := zsmulAddAction a
  let _ : AddAction ℤ (AddCircle q) := zsmulAddAction b
  have _ : MeasurableConstSMul (Multiplicative ℤ) (AddCircle p) :=
    ⟨fun k ↦ measurable_add_const ((Multiplicative.toAdd k) • a)⟩
  have _ : MeasurableConstSMul (Multiplicative ℤ) (AddCircle q) :=
    ⟨fun k ↦ measurable_add_const ((Multiplicative.toAdd k) • b)⟩
  let instSMul : SMul (Multiplicative ℤ × Multiplicative ℤ) (AddCircle p × AddCircle q) :=
    ⟨fun g xy ↦ (Multiplicative.toAdd g.1, Multiplicative.toAdd g.2) +ᵥ xy⟩
  have hprod := @PaperLib.MeasureTheory.IsGroupUniquelyErgodic.prod
    (Multiplicative ℤ) (Multiplicative ℤ) (AddCircle p) (AddCircle q)
    _ _ _ _ _ _ _ _ instSMul
    (fun g₁ g₂ x₁ x₂ ↦ hvadd (Multiplicative.toAdd g₁) (Multiplicative.toAdd g₂) x₁ x₂)
    (isGroupUniquelyErgodic_zsmul ha) (isGroupUniquelyErgodic_zsmul hb)
  rcases hprod with ⟨μ, ⟨hμ_inv, hμ_prob⟩, hμ_uniq⟩
  refine ⟨μ, ⟨⟨fun g _ hs ↦ @SMulInvariantMeasure.measure_preimage_smul
      (Multiplicative ℤ × Multiplicative ℤ) (AddCircle p × AddCircle q) instSMul _ μ hμ_inv
      (Multiplicative.ofAdd (Multiplicative.toAdd g).1,
        Multiplicative.ofAdd (Multiplicative.toAdd g).2) _ hs⟩, hμ_prob⟩,
    fun ρ ⟨hρ_inv, hρ_prob⟩ ↦ hμ_uniq ρ
      ⟨⟨fun g _ hs ↦ hρ_inv.measure_preimage_smul
        (Multiplicative.ofAdd (Multiplicative.toAdd g.1, Multiplicative.toAdd g.2)) hs⟩,
        hρ_prob⟩⟩

/-- The unique invariant probability measure of
`PaperLib.AddCircle.isGroupUniquelyErgodic_prod_of_vadd` is the product Haar probability measure
`haarAddCircle.prod haarAddCircle`. -/
theorem uniqueInvariantMeasure_prod_of_vadd {q : ℝ} [Fact (0 < q)]
    {a : AddCircle p} {b : AddCircle q} {_ : VAdd (ℤ × ℤ) (AddCircle p × AddCircle q)}
    (hvadd : ∀ (m n : ℤ) (x : AddCircle p) (y : AddCircle q),
      (m, n) +ᵥ (x, y) = (x + m • a, y + n • b))
    (ha : addOrderOf a = 0) (hb : addOrderOf b = 0) :
    (isGroupUniquelyErgodic_prod_of_vadd hvadd ha hb).uniqueInvariantMeasure =
      (@haarAddCircle p _).prod (@haarAddCircle q _) := by
  have hhaar_inv : SMulInvariantMeasure (Multiplicative (ℤ × ℤ)) (AddCircle p × AddCircle q)
      ((@haarAddCircle p _).prod (@haarAddCircle q _)) := ⟨fun g s hs ↦ by
    have heq : (g • · : AddCircle p × AddCircle q → AddCircle p × AddCircle q) =
        Prod.map (((Multiplicative.toAdd g).1 • a) + ·) (((Multiplicative.toAdd g).2 • b) + ·) :=
      funext fun ⟨x, y⟩ ↦ by
        change (Multiplicative.toAdd g) +ᵥ (x, y) = _
        rw [hvadd (Multiplicative.toAdd g).1 (Multiplicative.toAdd g).2 x y]
        exact Prod.ext (add_comm _ _) (add_comm _ _)
    rw [heq]
    exact ((measurePreserving_add_left (@haarAddCircle p _) _).prod
      (measurePreserving_add_left (@haarAddCircle q _) _)).measure_preimage
        hs.nullMeasurableSet⟩
  exact ((isGroupUniquelyErgodic_prod_of_vadd hvadd ha hb).eq_uniqueInvariantMeasure
    hhaar_inv inferInstance).symm

end IrrationalRotations

end AddCircle

/-! ### 4. Almost-One-to-One Equivariant Factor Lifting Theorem -/

namespace MeasureTheory

open _root_.MeasureTheory

section AlmostOneToOneFactorLifting

/-- Every open subset of a compact Hausdorff second-countable space is a countable union of compact
subsets, so its continuous image in a Hausdorff Borel space is `F_σ` and hence Borel
measurable. -/
private lemma measurableSet_image_isOpen_of_compact_secondCountable {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπc : Continuous π) {U : Set X} (hUo : IsOpen U) :
    MeasurableSet (π '' U) := by
  let B : Set (Set X) := TopologicalSpace.countableBasis X
  have hB_cnt : B.Countable := TopologicalSpace.countable_countableBasis X
  have hB_bas : TopologicalSpace.IsTopologicalBasis B := TopologicalSpace.isBasis_countableBasis X
  let S : Set (Set X) := {V ∈ B | closure V ⊆ U}
  have hS_cnt : S.Countable := hB_cnt.mono fun _ hV ↦ hV.1
  have hU_eq : U = ⋃ V ∈ S, closure V := by
    refine Subset.antisymm (fun x hxU ↦ ?_) (iUnion₂_subset fun V hV ↦ hV.2)
    obtain ⟨C, hC_nhds, hC_cl, hCU⟩ := exists_mem_nhds_isClosed_subset (hUo.mem_nhds hxU)
    obtain ⟨V, hVB, hxV, hVC⟩ := hB_bas.mem_nhds_iff.mp hC_nhds
    exact mem_iUnion₂.mpr ⟨V, ⟨hVB, (closure_minimal hVC hC_cl).trans hCU⟩, subset_closure hxV⟩
  rw [hU_eq, image_iUnion₂]
  exact MeasurableSet.biUnion hS_cnt fun V _ ↦
    (isClosed_closure.isCompact.image hπc).isClosed.measurableSet

/-- Bimeasurable bijection `π ⁻¹' Δᶜ ≃ᵐ Δᶜ` induced by a continuous surjection `π : X → Y` from a
compact Hausdorff second-countable Borel space `X` onto a Hausdorff Borel space `Y` that is
injective on `π ⁻¹' Δᶜ`. -/
private noncomputable def measurableEquivOfInjOnPreimageCompl {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπc : Continuous π) (hπs : Surjective π)
    {Δ : Set Y} (hinj : InjOn π (π ⁻¹' Δᶜ)) :
    ↥(π ⁻¹' Δᶜ) ≃ᵐ ↥Δᶜ := by
  let X₀ : Set X := π ⁻¹' Δᶜ
  let Y₀ : Set Y := Δᶜ
  have hbij : Bijective (fun x : X₀ ↦ (⟨π x.1, x.2⟩ : Y₀)) := by
    refine ⟨fun x₁ x₂ h12 ↦ Subtype.ext (hinj x₁.2 x₂.2 (congrArg Subtype.val h12)), fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := hπs y.1
    exact ⟨⟨x, show π x ∈ Δᶜ from hx ▸ y.2⟩, Subtype.ext hx⟩
  let e : X₀ ≃ Y₀ := Equiv.ofBijective _ hbij
  have he_val : ∀ x : X₀, (e x).1 = π x.1 := fun _ ↦ rfl
  have hmeas_to : Measurable e := (hπc.measurable.comp measurable_subtype_coe).subtype_mk
  have hmeas_inv_val : Measurable (fun y : Y₀ ↦ (e.symm y).1) := by
    rw [BorelSpace.measurable_eq (α := X)]
    refine measurable_generateFrom fun U hUo ↦ ?_
    have hpre : (fun y : Y₀ ↦ (e.symm y).1) ⁻¹' U = (Subtype.val : Y₀ → Y) ⁻¹' (π '' U) := by
      ext y; simp only [mem_preimage, mem_image]
      refine ⟨fun hyU ↦ ⟨(e.symm y).1, hyU, by rw [← he_val (e.symm y), e.apply_symm_apply]⟩, ?_⟩
      rintro ⟨x, hxU, hxy⟩
      have hxX₀ : x ∈ X₀ := show π x ∈ Δᶜ from hxy ▸ y.2
      have hxeq : x = (e.symm y).1 :=
        hinj hxX₀ (e.symm y).2 (by rw [hxy, ← he_val (e.symm y), e.apply_symm_apply])
      rwa [← hxeq]
    rw [hpre]
    exact measurable_subtype_coe (measurableSet_image_isOpen_of_compact_secondCountable hπc hUo)
  exact
    { toEquiv := e, measurable_toFun := hmeas_to, measurable_invFun := hmeas_inv_val.subtype_mk }

/-- Private core construction for almost-one-to-one factor lifting: constructs the lifted
`G`-invariant probability measure `ν` on `X`, proves uniqueness of `ν`, proves `ν.map π = lam`,
and establishes `PaperLib.MeasureTheory.IsFullMeasureMulActionIsomorphic G ν lam`. -/
private lemma exists_unique_lifted_measure_of_almost_injective
    {G : Type w} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    [SMul G X] [MeasurableConstSMul G X] [SMul G Y] [MeasurableConstSMul G Y]
    {π : X → Y} (hπc : Continuous π) (hπs : Surjective π)
    (hπeq : ∀ (g : G) (x : X), π (g • x) = g • π x)
    {Δ : Set Y} (hΔ : MeasurableSet Δ) (hΔc : ∀ g : G, MapsTo (g • ·) Δᶜ Δᶜ)
    (hinj : InjOn π (π ⁻¹' Δᶜ))
    (hY : IsGroupUniquelyErgodic G Y) (hΔ0 : hY.uniqueInvariantMeasure Δ = 0) :
    ∃ ν : Measure X,
      SMulInvariantMeasure G X ν ∧ IsProbabilityMeasure ν ∧
        (∀ μ : Measure X, SMulInvariantMeasure G X μ → IsProbabilityMeasure μ → μ = ν) ∧
        ν.map π = hY.uniqueInvariantMeasure ∧
        IsFullMeasureMulActionIsomorphic G ν hY.uniqueInvariantMeasure := by
  -- Step 1: Set up the full-measure equivariant bimeasurable bijection `e : X₀ ≃ᵐ Y₀` and pull
  -- `lam = hY.uniqueInvariantMeasure` back along `e` to obtain a probability measure `ν` on `X`.
  let lam := hY.uniqueInvariantMeasure
  have _ : SMulInvariantMeasure G Y lam := hY.smulInvariantMeasure_uniqueInvariantMeasure
  have _ : IsProbabilityMeasure lam := hY.isProbabilityMeasure_uniqueInvariantMeasure
  let Y₀ : Set Y := Δᶜ
  let X₀ : Set X := π ⁻¹' Y₀
  have hY₀ : MeasurableSet Y₀ := hΔ.compl
  have hX₀ : MeasurableSet X₀ := hY₀.preimage hπc.measurable
  have hlamY₀c : lam Y₀ᶜ = 0 := by simpa [Y₀] using hΔ0
  have hGX₀ : ∀ g : G, MapsTo (g • ·) X₀ X₀ := fun g x hx ↦ by
    change π (g • x) ∈ Y₀; rw [hπeq g x]; exact hΔc g hx
  let e : X₀ ≃ᵐ Y₀ := measurableEquivOfInjOnPreimageCompl hπc hπs hinj
  let lam₀ : Measure Y₀ := Measure.comap Subtype.val lam
  let ν₀ : Measure X₀ := lam₀.map e.symm
  let ν : Measure X := ν₀.map Subtype.val
  have _ : IsProbabilityMeasure lam₀ := ⟨by
    rw [comap_subtype_coe_apply hY₀, image_univ, Subtype.range_coe,
      ← add_zero (lam Y₀), ← hlamY₀c, measure_add_measure_compl hY₀, measure_univ]⟩
  have _ : IsProbabilityMeasure ν₀ :=
    ⟨by rw [Measure.map_apply e.symm.measurable .univ, preimage_univ, measure_univ]⟩
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply measurable_subtype_coe .univ, preimage_univ, measure_univ]⟩
  have hνX₀c : ν X₀ᶜ = 0 := by
    have hemp : (Subtype.val : X₀ → X) ⁻¹' X₀ᶜ = ∅ :=
      eq_empty_of_forall_notMem fun z hz ↦ hz z.2
    rw [Measure.map_apply measurable_subtype_coe hX₀.compl, hemp, measure_empty]
  -- Step 2: Establish `IsFullMeasureMulActionIsomorphic G ν lam`, whence `G`-invariance of `ν`.
  have hcomap_ν : Measure.comap (Subtype.val : X₀ → X) ν = ν₀ :=
    (MeasurableEmbedding.subtype_coe hX₀).comap_map ν₀
  have he_mp : MeasurePreserving e (Measure.comap Subtype.val ν) lam₀ := by
    rw [hcomap_ν]
    exact ⟨e.measurable, by rw [Measure.map_map e.measurable e.symm.measurable]; simp⟩
  have hiso : IsFullMeasureMulActionIsomorphic G ν lam :=
    ⟨X₀, Y₀, hX₀, hY₀, hνX₀c, hlamY₀c, hGX₀, hΔc, e, he_mp, fun g x ↦ hπeq g x.1⟩
  have hν_inv : SMulInvariantMeasure G X ν := ⟨fun g s hs ↦
    ((hiso.isFullMeasureIsomorphic_const_smul g).measurePreserving_of_measurable
      (measurable_const_smul g) (measurePreserving_smul g lam)).measure_preimage
        hs.nullMeasurableSet⟩
  -- Step 3: Show every `G`-invariant probability measure `μ` pushes forward to `lam` and agrees
  -- with `ν` on all open sets, hence equals `ν` by Dynkin's π-λ theorem.
  have hmap_eq : ∀ (μ : Measure X), SMulInvariantMeasure G X μ → IsProbabilityMeasure μ →
      μ.map π = lam := fun μ hμ_inv hμ_prob ↦ by
    have _ : SMulInvariantMeasure G X μ := hμ_inv
    have _ : IsProbabilityMeasure μ := hμ_prob
    have hmap_inv : SMulInvariantMeasure G Y (μ.map π) := ⟨fun g B hB ↦ by
      rw [Measure.map_apply hπc.measurable (hB.preimage (measurable_const_smul g)),
        Measure.map_apply hπc.measurable hB]
      have hpre : π ⁻¹' ((g • ·) ⁻¹' B) = (g • ·) ⁻¹' (π ⁻¹' B) := by ext x; simp [hπeq]
      rw [hpre, SMulInvariantMeasure.measure_preimage_smul g (hB.preimage hπc.measurable)]⟩
    exact hY.eq_uniqueInvariantMeasure hmap_inv
      ⟨by rw [Measure.map_apply hπc.measurable .univ, preimage_univ, measure_univ]⟩
  have hopen_eq : ∀ (μ : Measure X), SMulInvariantMeasure G X μ → IsProbabilityMeasure μ →
      ∀ {U : Set X}, IsOpen U → μ U = lam ((π '' U) ∩ Y₀) := fun μ hμ_inv hμ_prob {U} hUo ↦ by
    have hμ_map : μ.map π = lam := hmap_eq μ hμ_inv hμ_prob
    have hμX₀c : μ X₀ᶜ = 0 := by
      have hcompl : X₀ᶜ = π ⁻¹' Δ := by simp [X₀, Y₀]
      rw [hcompl, ← Measure.map_apply hπc.measurable hΔ, hμ_map, hΔ0]
    have hU_inter : μ U = μ (U ∩ X₀) := by
      rw [← measure_inter_add_sdiff U hX₀,
        measure_mono_null (fun _ (hz : _ ∈ U \ X₀) ↦ hz.2) hμX₀c, add_zero]
    have hset_eq : U ∩ X₀ = π ⁻¹' ((π '' U) ∩ Y₀) := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_image, X₀]
      refine ⟨fun ⟨hxU, hxY₀⟩ ↦ ⟨⟨x, hxU, rfl⟩, hxY₀⟩, ?_⟩
      rintro ⟨⟨x', hx'U, hx'x⟩, hxY₀⟩
      have hx'X₀ : x' ∈ π ⁻¹' Δᶜ := show π x' ∈ Δᶜ from hx'x ▸ hxY₀
      exact ⟨hinj hx'X₀ hxY₀ hx'x ▸ hx'U, hxY₀⟩
    have hmeas_img : MeasurableSet ((π '' U) ∩ Y₀) :=
      (measurableSet_image_isOpen_of_compact_secondCountable hπc hUo).inter hY₀
    rw [hU_inter, hset_eq, ← Measure.map_apply hπc.measurable hmeas_img, hμ_map]
  refine ⟨ν, hν_inv, hν_prob, fun μ hμ_inv hμ_prob ↦ ?_, hmap_eq ν hν_inv hν_prob, hiso⟩
  have _ : IsProbabilityMeasure μ := hμ_prob
  refine ext_of_generate_finite {U : Set X | IsOpen U} BorelSpace.measurable_eq isPiSystem_isOpen
    (fun U hUo ↦ (hopen_eq μ hμ_inv hμ_prob hUo).trans (hopen_eq ν hν_inv hν_prob hUo).symm) ?_
  rw [measure_univ, measure_univ]

/-- **Almost-one-to-one factor lifting of unique ergodicity**: if `π : X → Y` is a continuous
surjective `G`-equivariant map from a compact Hausdorff second-countable Borel space `X` onto a
Hausdorff Borel space `Y`, and `Δ ⊆ Y` is a measurable singular set with
`hY.uniqueInvariantMeasure Δ = 0`, forward `G`-invariant complement `Δᶜ`, and `π` injective on
`π ⁻¹' Δᶜ`, then unique ergodicity of `(G, Y)` lifts to unique ergodicity of `(G, X)`. -/
theorem IsGroupUniquelyErgodic.of_almost_injective_factor {G : Type w} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] [SMul G X] [MeasurableConstSMul G X]
    [SMul G Y] [MeasurableConstSMul G Y] {π : X → Y} (hπc : Continuous π) (hπs : Surjective π)
    (hπeq : ∀ (g : G) (x : X), π (g • x) = g • π x)
    {Δ : Set Y} (hΔ : MeasurableSet Δ) (hΔc : ∀ g : G, MapsTo (g • ·) Δᶜ Δᶜ)
    (hinj : InjOn π (π ⁻¹' Δᶜ))
    (hY : IsGroupUniquelyErgodic G Y) (hΔ0 : hY.uniqueInvariantMeasure Δ = 0) :
    IsGroupUniquelyErgodic G X := by
  obtain ⟨ν, hν_inv, hν_prob, huniq, -, -⟩ :=
    exists_unique_lifted_measure_of_almost_injective hπc hπs hπeq hΔ hΔc hinj hY hΔ0
  exact ⟨ν, ⟨hν_inv, hν_prob⟩, fun μ ⟨hμ_inv, hμ_prob⟩ ↦ huniq μ hμ_inv hμ_prob⟩

/-- Under `PaperLib.MeasureTheory.IsGroupUniquelyErgodic.of_almost_injective_factor`, pushing
forward the unique invariant probability measure on `X` along `π` recovers
`hY.uniqueInvariantMeasure`. -/
theorem IsGroupUniquelyErgodic.map_uniqueInvariantMeasure_of_almost_injective_factor
    {G : Type w} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] [SMul G X] [MeasurableConstSMul G X]
    [SMul G Y] [MeasurableConstSMul G Y] {π : X → Y} (hπc : Continuous π) (hπs : Surjective π)
    (hπeq : ∀ (g : G) (x : X), π (g • x) = g • π x)
    {Δ : Set Y} (hΔ : MeasurableSet Δ) (hΔc : ∀ g : G, MapsTo (g • ·) Δᶜ Δᶜ)
    (hinj : InjOn π (π ⁻¹' Δᶜ))
    (hY : IsGroupUniquelyErgodic G Y) (hΔ0 : hY.uniqueInvariantMeasure Δ = 0) :
    (IsGroupUniquelyErgodic.of_almost_injective_factor
        hπc hπs hπeq hΔ hΔc hinj hY hΔ0).uniqueInvariantMeasure.map π =
      hY.uniqueInvariantMeasure := by
  obtain ⟨ν, hν_inv, hν_prob, -, hmap, -⟩ :=
    exists_unique_lifted_measure_of_almost_injective hπc hπs hπeq hΔ hΔc hinj hY hΔ0
  rwa [← (IsGroupUniquelyErgodic.of_almost_injective_factor
    hπc hπs hπeq hΔ hΔc hinj hY hΔ0).eq_uniqueInvariantMeasure hν_inv hν_prob]

/-- Under `PaperLib.MeasureTheory.IsGroupUniquelyErgodic.of_almost_injective_factor`,
`(X, μ_X, G)` and `(Y, μ_Y, G)` are full-measure action-isomorphic
(`PaperLib.MeasureTheory.IsFullMeasureMulActionIsomorphic`). -/
theorem IsGroupUniquelyErgodic.isFullMeasureMulActionIsomorphic_of_almost_injective_factor
    {G : Type w} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] [SMul G X] [MeasurableConstSMul G X]
    [SMul G Y] [MeasurableConstSMul G Y] {π : X → Y} (hπc : Continuous π) (hπs : Surjective π)
    (hπeq : ∀ (g : G) (x : X), π (g • x) = g • π x)
    {Δ : Set Y} (hΔ : MeasurableSet Δ) (hΔc : ∀ g : G, MapsTo (g • ·) Δᶜ Δᶜ)
    (hinj : InjOn π (π ⁻¹' Δᶜ))
    (hY : IsGroupUniquelyErgodic G Y) (hΔ0 : hY.uniqueInvariantMeasure Δ = 0) :
    IsFullMeasureMulActionIsomorphic G
      (IsGroupUniquelyErgodic.of_almost_injective_factor
        hπc hπs hπeq hΔ hΔc hinj hY hΔ0).uniqueInvariantMeasure
      hY.uniqueInvariantMeasure := by
  obtain ⟨ν, hν_inv, hν_prob, -, -, hiso⟩ :=
    exists_unique_lifted_measure_of_almost_injective hπc hπs hπeq hΔ hΔc hinj hY hΔ0
  rwa [← (IsGroupUniquelyErgodic.of_almost_injective_factor
    hπc hπs hπeq hΔ hΔc hinj hY hΔ0).eq_uniqueInvariantMeasure hν_inv hν_prob]

/-- Strict ergodicity corollary of
`PaperLib.MeasureTheory.IsGroupUniquelyErgodic.of_almost_injective_factor` when `G` acts
continuously and minimally on `X`. -/
theorem IsGroupStrictlyErgodic.of_almost_injective_factor
    {G : Type w} [Monoid G] [TopologicalSpace G] {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] [MulAction G X] [ContinuousSMul G X]
    [MulAction.IsMinimal G X] [SMul G Y] [MeasurableConstSMul G Y]
    {π : X → Y} (hπc : Continuous π) (hπs : Surjective π)
    (hπeq : ∀ (g : G) (x : X), π (g • x) = g • π x)
    {Δ : Set Y} (hΔ : MeasurableSet Δ) (hΔc : ∀ g : G, MapsTo (g • ·) Δᶜ Δᶜ)
    (hinj : InjOn π (π ⁻¹' Δᶜ))
    (hY : IsGroupUniquelyErgodic G Y) (hΔ0 : hY.uniqueInvariantMeasure Δ = 0) :
    IsGroupStrictlyErgodic G X :=
  have _ : MeasurableConstSMul G X := ⟨fun g ↦ (continuous_const_smul g).measurable⟩
  ⟨inferInstance, inferInstance,
    IsGroupUniquelyErgodic.of_almost_injective_factor hπc hπs hπeq hΔ hΔc hinj hY hΔ0⟩

/-- Group-action specialization of
`PaperLib.MeasureTheory.IsGroupUniquelyErgodic.of_almost_injective_factor`: when `G` is a group,
forward invariance `∀ g : G, MapsTo (g • ·) Δ Δ` of the singular set automatically implies forward
invariance of `Δᶜ`. -/
theorem IsGroupUniquelyErgodic.of_almost_injective_factor_of_mapsTo
    {G : Type w} [Group G] {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] [SMul G X] [MeasurableConstSMul G X]
    [MulAction G Y] [MeasurableConstSMul G Y] {π : X → Y} (hπc : Continuous π) (hπs : Surjective π)
    (hπeq : ∀ (g : G) (x : X), π (g • x) = g • π x)
    {Δ : Set Y} (hΔ : MeasurableSet Δ) (hΔ_inv : ∀ g : G, MapsTo (g • ·) Δ Δ)
    (hinj : InjOn π (π ⁻¹' Δᶜ))
    (hY : IsGroupUniquelyErgodic G Y) (hΔ0 : hY.uniqueInvariantMeasure Δ = 0) :
    IsGroupUniquelyErgodic G X :=
  IsGroupUniquelyErgodic.of_almost_injective_factor hπc hπs hπeq hΔ
    (fun g y hy hgy ↦ hy (by simpa only [inv_smul_smul] using hΔ_inv g⁻¹ hgy)) hinj hY hΔ0

end AlmostOneToOneFactorLifting

/-! ### 5. Concrete `[Nontrivial]` Realizations and Hypothesis-Sharpness Witnesses -/

section ExistentialWitnesses

private lemma infinite_unitAddCircle : Infinite UnitAddCircle :=
  (Equiv.infinite_iff (_root_.AddCircle.equivIco (1 : ℝ) 0)).mpr
    (Set.Ico_infinite (by norm_num : (0 : ℝ) < 0 + 1)).to_subtype

private lemma addOrderOf_sqrt_two_unitAddCircle_eq_zero :
    addOrderOf ((Real.sqrt 2 : ℝ) : UnitAddCircle) = 0 := by
  rw [← _root_.AddCircle.denseRange_zsmul_iff]
  exact (_root_.AddCircle.denseRange_zsmul_coe_iff (a := Real.sqrt 2) (p := 1)).mpr
    (by simpa only [div_one] using irrational_sqrt_two)

@[instance_reducible]
private def trivialBoolAddAction : AddAction ℤ Bool where
  vadd _ b := b
  zero_vadd _ := rfl
  add_vadd _ _ _ := rfl

/-- Positive `[Nontrivial]` (and `Infinite`) non-vacuity witness for
`MeasureTheory.IsGroupStrictlyErgodic` on `UnitAddCircle` under irrational rotation by
`√2`. -/
theorem exists_nontrivial_isGroupStrictlyErgodic :
    ∃ (G X : Type) (_ : CommGroup G) (_ : TopologicalSpace G) (_ : DiscreteTopology G)
      (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X) (_ : Infinite X)
      (_ : Nontrivial X) (_ : MeasurableSpace X) (_ : BorelSpace X) (_ : MulAction G X),
      IsGroupStrictlyErgodic G X := by
  let a : UnitAddCircle := ((Real.sqrt 2 : ℝ) : UnitAddCircle)
  let _ : AddAction ℤ UnitAddCircle := PaperLib.AddCircle.zsmulAddAction a
  let _ : Infinite UnitAddCircle := infinite_unitAddCircle
  exact ⟨Multiplicative ℤ, UnitAddCircle, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    PaperLib.AddCircle.isGroupStrictlyErgodic_zsmul addOrderOf_sqrt_two_unitAddCircle_eq_zero⟩

/-- Negative `[Nontrivial]` non-tautology witness for `MeasureTheory.IsGroupUniquelyErgodic` on
a compact Hausdorff Borel space (`Bool` with the trivial `Multiplicative ℤ`-action). -/
theorem exists_nontrivial_not_isGroupUniquelyErgodic :
    ∃ (G X : Type) (_ : CommGroup G) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : T2Space X) (_ : Nontrivial X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (_ : MulAction G X), ¬ IsGroupUniquelyErgodic G X := by
  let _ : AddAction ℤ Bool := trivialBoolAddAction
  refine ⟨Multiplicative ℤ, Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, fun h ↦ ?_⟩
  have hinv_t : SMulInvariantMeasure (Multiplicative ℤ) Bool (Measure.dirac true) :=
    ⟨fun _ _ _ ↦ rfl⟩
  have hinv_f : SMulInvariantMeasure (Multiplicative ℤ) Bool (Measure.dirac false) :=
    ⟨fun _ _ _ ↦ rfl⟩
  have heq : (Measure.dirac true : Measure Bool) = Measure.dirac false :=
    h.measure_eq hinv_t inferInstance hinv_f inferInstance
  have hval := congr_arg (fun μ : Measure Bool ↦ μ {true}) heq
  simp at hval

/-- **Sharpness of `μ_Y(Δ) = 0` in
`PaperLib.MeasureTheory.IsGroupUniquelyErgodic.of_almost_injective_factor`**:
there exist compact Hausdorff second-countable Borel `Multiplicative ℤ`-spaces `X`
(`UnitAddCircle × Bool` with irrational rotation on the first factor and trivial action on `Bool`)
and `Y` (`UnitAddCircle`), a continuous surjective equivariant projection `π : X → Y`, and an
invariant measurable set `Δ = Y` on whose complement `π` is vacuously injective such that
`(Y, Multiplicative ℤ)` is uniquely ergodic, every hypothesis of
`IsGroupUniquelyErgodic.of_almost_injective_factor` except `μ_Y(Δ) = 0` holds, and
`(X, Multiplicative ℤ)` is **not** uniquely ergodic. -/
theorem exists_nontrivial_almost_injective_not_isGroupUniquelyErgodic_of_measure_ne_zero :
    ∃ (G X Y : Type) (_ : CommGroup G)
      (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X) (_ : SecondCountableTopology X)
      (_ : Nontrivial X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y) (_ : Nontrivial Y)
      (_ : MeasurableSpace Y) (_ : BorelSpace Y)
      (_ : MulAction G X) (_ : MeasurableConstSMul G X)
      (_ : MulAction G Y) (_ : MeasurableConstSMul G Y) (π : X → Y) (Δ : Set Y),
      Continuous π ∧ Surjective π ∧ (∀ (g : G) (x : X), π (g • x) = g • π x) ∧
        MeasurableSet Δ ∧ (∀ g : G, MapsTo (g • ·) Δᶜ Δᶜ) ∧ InjOn π (π ⁻¹' Δᶜ) ∧
        ∃ hY : IsGroupUniquelyErgodic G Y,
          hY.uniqueInvariantMeasure Δ ≠ 0 ∧ ¬ IsGroupUniquelyErgodic G X := by
  let a : UnitAddCircle := ((Real.sqrt 2 : ℝ) : UnitAddCircle)
  let _ : AddAction ℤ UnitAddCircle := PaperLib.AddCircle.zsmulAddAction a
  let _ : AddAction ℤ Bool := trivialBoolAddAction
  have _ : MeasurableConstSMul (Multiplicative ℤ) UnitAddCircle :=
    ⟨fun k ↦ measurable_add_const ((Multiplicative.toAdd k) • a)⟩
  have hmeas_prod : MeasurableConstSMul (Multiplicative ℤ) (UnitAddCircle × Bool) :=
    ⟨fun k ↦ (measurable_const_smul k).prodMap measurable_id⟩
  have hY : IsGroupUniquelyErgodic (Multiplicative ℤ) UnitAddCircle :=
    PaperLib.AddCircle.isGroupUniquelyErgodic_zsmul addOrderOf_sqrt_two_unitAddCircle_eq_zero
  have hΔ_ne_zero : hY.uniqueInvariantMeasure (univ : Set UnitAddCircle) ≠ 0 := by
    have _ : IsProbabilityMeasure hY.uniqueInvariantMeasure :=
      hY.isProbabilityMeasure_uniqueInvariantMeasure
    simp
  have hnotX : ¬ IsGroupUniquelyErgodic (Multiplicative ℤ) (UnitAddCircle × Bool) := fun hX ↦ by
    let lam : Measure UnitAddCircle := @_root_.AddCircle.haarAddCircle 1 _
    have _ : SMulInvariantMeasure (Multiplicative ℤ) UnitAddCircle lam :=
      PaperLib.AddCircle.smulInvariantMeasure_haarAddCircle_of_vadd (fun _ _ ↦ rfl)
    have hinv_b : ∀ b : Bool, SMulInvariantMeasure (Multiplicative ℤ) (UnitAddCircle × Bool)
        (lam.prod (Measure.dirac b)) := fun b ↦ ⟨fun k s hs ↦ by
      have heq : (k • · : UnitAddCircle × Bool → UnitAddCircle × Bool) =
          Prod.map (k • ·) id := rfl
      rw [heq]
      exact ((measurePreserving_smul k lam).prod (MeasurePreserving.id _)).measure_preimage
        hs.nullMeasurableSet⟩
    have heq := hX.measure_eq (hinv_b true) inferInstance (hinv_b false) inferInstance
    have hval := congr_arg (fun μ : Measure (UnitAddCircle × Bool) ↦ μ (univ ×ˢ {true})) heq
    simp [Measure.prod_prod] at hval
  exact ⟨Multiplicative ℤ, UnitAddCircle × Bool, UnitAddCircle, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hmeas_prod, inferInstance, inferInstance, Prod.fst, univ, continuous_fst,
    Prod.fst_surjective, fun _ _ ↦ rfl, .univ,
    fun _ ↦ by simp, fun _ hx ↦ by simp at hx, hY, hΔ_ne_zero, hnotX⟩

end ExistentialWitnesses

end MeasureTheory

end PaperLib

end
