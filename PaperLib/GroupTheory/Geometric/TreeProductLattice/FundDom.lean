/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.AsymptoticRigidity.TreeBoundaryMeasure
public import PaperLib.GroupTheory.AsymptoticRigidity.TreeQuotientMeasure
public import PaperLib.MeasureTheory.Decomposition.CocycleDisintegration

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Group.Quotient
import PaperLib.GroupTheory.AsymptoticRigidity.TreeBoundaryDescent

/-!
# Compact Open Fundamental Domains, Cocycles, and Ergodicity for Tree-Product Lattices

Foundations (under standard Lean axioms) for compact open fundamental domains of discrete
cocompact lattices in `AltTreeGroup X × AltTreeGroup Y` (`3 ≤ |X|`, `3 ≤ |Y|`):

1. Product root stabilizer `treeProdK X Y`, unimodular product Haar measure `treeProdHaar X Y`,
   and product end stabilizer `treeProdEndStab x₀ y₀` with `K · P` factorization.
2. Fundamental domain carrier `TreeProdFundDom` and wrapper `Ω.Dom` with compact Hausdorff
   second-countable Borel structure, jointly continuous action `Ω.fundAction`, locally constant
   cocycle `Ω.cocycle`, normalized invariant probability measure `Ω.quotMeasure`, cocycle-induced
   actions `Ω.inducedSMul`, diamond-free second-factor action `Ω.factor₂MulAction`, and coordinate
   swap `Ω.swap` / `Ω.swapDom`.
3. Existence (`exists_treeProdFundDom_of_compact_cover`, `exists_treeProdFundDom`) for discrete
   cocompact lattices.
4. Injectivity of dense factor projections (`proj_ne_one_of_discrete_dense`), factor ergodicity
   (`ergodicSMul_factor₂`), and Moore ergodicity (`ergodicSMul_noncompact_factor₂`).

## Main definitions

- `PaperLib.GroupTheory.Geometric.treeProdK`, `PaperLib.GroupTheory.Geometric.treeProdHaar`,
  `PaperLib.GroupTheory.Geometric.treeProdEndStab`
- `PaperLib.GroupTheory.Geometric.TreeProdFundDom`,
  `PaperLib.GroupTheory.Geometric.TreeProdFundDom.Dom`,
  `PaperLib.GroupTheory.Geometric.TreeProdFundDom.domHomeomorph`,
  `PaperLib.GroupTheory.Geometric.TreeProdFundDom.fundAction`,
  `PaperLib.GroupTheory.Geometric.TreeProdFundDom.cocycle`,
  `PaperLib.GroupTheory.Geometric.TreeProdFundDom.quotMeasure`
- `PaperLib.GroupTheory.Geometric.TreeProdFundDom.quotCocycle`,
  `PaperLib.GroupTheory.Geometric.TreeProdFundDom.inducedSMul`,
  `PaperLib.GroupTheory.Geometric.TreeProdFundDom.inducedMulAction`,
  `PaperLib.GroupTheory.Geometric.TreeProdFundDom.factor₂MulAction`
- `PaperLib.GroupTheory.Geometric.swapLattice`, `PaperLib.GroupTheory.Geometric.swapLatticeEquiv`,
  `PaperLib.GroupTheory.Geometric.TreeProdFundDom.swap`,
  `PaperLib.GroupTheory.Geometric.TreeProdFundDom.swapDom`

## Main results

- `PaperLib.GroupTheory.Geometric.exists_treeProdFundDom_of_compact_cover`,
  `PaperLib.GroupTheory.Geometric.exists_treeProdFundDom`
- `PaperLib.GroupTheory.Geometric.proj_ne_one_of_discrete_dense`
- `PaperLib.GroupTheory.Geometric.ergodicSMul_factor₂`,
  `PaperLib.GroupTheory.Geometric.ergodicSMul_noncompact_factor₂`

## References

- M. Burger and S. Mozes, *Lattices in product of trees*, Publ. Math. IHÉS **92** (2000),
  151–194, DOI `10.1007/bf02698916`.
- U. Bader and Y. Shalom, *Factor and normal subgroup theorems for lattices in products of
  groups*, Invent. Math. **163** (2006), 415–454, DOI `10.1007/s00222-005-0469-5`.
- B. Bekka, P. de la Harpe, and A. Valette, *Kazhdan's Property (T)*, Cambridge University Press
  (2008), DOI `10.1017/cbo9780511542749`.
-/

public section

open Filter Group.BurgerMozes MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace PaperLib.GroupTheory.Geometric

universe u v

/-! ### 1. Product Compact Open Subgroup, Unimodular Haar Measure, and End Stabilizer -/

section ProductGroup

/-- Product compact open root-stabilizer subgroup `ballStab X 0 × ballStab Y 0`. -/
@[expose] def treeProdK (X Y : Type*) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] :
    Subgroup (AltTreeGroup X × AltTreeGroup Y) :=
  (AltTreeGroup.ballStab X 0).prod (AltTreeGroup.ballStab Y 0)

/-- Membership characterization for `treeProdK`. -/
lemma mem_treeProdK_iff {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {g : AltTreeGroup X × AltTreeGroup Y} :
    g ∈ treeProdK X Y ↔ g.1 1 = 1 ∧ g.2 1 = 1 := by
  change g.1 ∈ AltTreeGroup.ballStab X 0 ∧ g.2 ∈ AltTreeGroup.ballStab Y 0 ↔ _
  rw [AltTreeGroup.mem_ballStab_zero_iff, AltTreeGroup.mem_ballStab_zero_iff]

/-- `treeProdK X Y` is open in `AltTreeGroup X × AltTreeGroup Y`. -/
lemma isOpen_treeProdK (X Y : Type*) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] :
    IsOpen (treeProdK X Y : Set (AltTreeGroup X × AltTreeGroup Y)) :=
  (AltTreeGroup.isOpen_ballStab 0).prod (AltTreeGroup.isOpen_ballStab 0)

/-- `treeProdK X Y` is closed in `AltTreeGroup X × AltTreeGroup Y`. -/
lemma isClosed_treeProdK (X Y : Type*) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] :
    IsClosed (treeProdK X Y : Set (AltTreeGroup X × AltTreeGroup Y)) :=
  (AltTreeGroup.isClosed_ballStab 0).prod (AltTreeGroup.isClosed_ballStab 0)

/-- `treeProdK X Y` is compact in `AltTreeGroup X × AltTreeGroup Y`. -/
lemma isCompact_treeProdK (X Y : Type*) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] :
    IsCompact (treeProdK X Y : Set (AltTreeGroup X × AltTreeGroup Y)) :=
  AltTreeGroup.isCompact_ballStab_zero.prod AltTreeGroup.isCompact_ballStab_zero

/-- Normalized product Haar measure on `AltTreeGroup X × AltTreeGroup Y`, giving mass `1` to
`treeProdK X Y`. -/
noncomputable def treeProdHaar (X Y : Type*) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] : Measure (AltTreeGroup X × AltTreeGroup Y) :=
  (AltTreeGroup.altHaar (X := X)).prod (AltTreeGroup.altHaar (X := Y))

/-- Normalization `treeProdHaar X Y (treeProdK X Y) = 1`. -/
@[simp] lemma treeProdHaar_treeProdK (X Y : Type*) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] :
    treeProdHaar X Y (treeProdK X Y : Set (AltTreeGroup X × AltTreeGroup Y)) = 1 := by
  change ((AltTreeGroup.altHaar (X := X)).prod (AltTreeGroup.altHaar (X := Y)))
    ((AltTreeGroup.ballStab X 0 : Set (AltTreeGroup X)) ×ˢ
      (AltTreeGroup.ballStab Y 0 : Set (AltTreeGroup Y))) = 1
  rw [Measure.prod_prod, AltTreeGroup.altHaar_ballStab_zero, AltTreeGroup.altHaar_ballStab_zero,
    mul_one]

/-- `treeProdHaar X Y` is left-invariant. -/
lemma isMulLeftInvariant_treeProdHaar (X Y : Type*) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] : (treeProdHaar X Y).IsMulLeftInvariant := by
  dsimp only [treeProdHaar]; infer_instance

/-- `treeProdHaar X Y` is right-invariant when `3 ≤ |X|` and `3 ≤ |Y|`. -/
theorem isMulRightInvariant_treeProdHaar {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y) :
    (treeProdHaar X Y).IsMulRightInvariant := by
  have _ := AltTreeGroup.isMulRightInvariant_altHaar hX
  have _ := AltTreeGroup.isMulRightInvariant_altHaar hY
  dsimp only [treeProdHaar]; infer_instance

/-- `treeProdHaar X Y` is inversion-invariant when `3 ≤ |X|` and `3 ≤ |Y|`. -/
theorem isInvInvariant_treeProdHaar {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y) :
    (treeProdHaar X Y).IsInvInvariant := by
  have _ := AltTreeGroup.isInvInvariant_altHaar hX
  have _ := AltTreeGroup.isInvInvariant_altHaar hY
  refine ⟨?_⟩
  rw [treeProdHaar]
  have hinv_eq : (Inv.inv : AltTreeGroup X × AltTreeGroup Y → AltTreeGroup X × AltTreeGroup Y) =
      Prod.map Inv.inv Inv.inv := rfl
  rw [Measure.inv, hinv_eq,
    ← Measure.map_prod_map _ _ continuous_inv.measurable continuous_inv.measurable]
  change (AltTreeGroup.altHaar (X := X)).inv.prod (AltTreeGroup.altHaar (X := Y)).inv = _
  rw [Measure.inv_eq_self, Measure.inv_eq_self]

/-- `treeProdHaar X Y` is a Haar measure. -/
lemma isHaarMeasure_treeProdHaar (X Y : Type*) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] : (treeProdHaar X Y).IsHaarMeasure := by
  dsimp only [treeProdHaar]; infer_instance

/-- `treeProdHaar X Y` is `σ`-finite. -/
lemma sigmaFinite_treeProdHaar (X Y : Type*) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] : SigmaFinite (treeProdHaar X Y) := by
  dsimp only [treeProdHaar]; infer_instance

/-- Product end stabilizer `endStab X x₀ × endStab Y y₀ ≤ AltTreeGroup X × AltTreeGroup Y`. -/
@[expose] def treeProdEndStab {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (x₀ : X) (y₀ : Y) :
    Subgroup (AltTreeGroup X × AltTreeGroup Y) :=
  (TreeBoundary.endStab X x₀).prod (TreeBoundary.endStab Y y₀)

/-- Membership characterization for `treeProdEndStab`. -/
lemma mem_treeProdEndStab_iff {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {x₀ : X} {y₀ : Y} {g : AltTreeGroup X × AltTreeGroup Y} :
    g ∈ treeProdEndStab x₀ y₀ ↔
      g.1 ∈ TreeBoundary.endStab X x₀ ∧ g.2 ∈ TreeBoundary.endStab Y y₀ := Iff.rfl

/-- `treeProdEndStab x₀ y₀` is closed in `AltTreeGroup X × AltTreeGroup Y`. -/
lemma isClosed_treeProdEndStab {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (x₀ : X) (y₀ : Y) :
    IsClosed (treeProdEndStab x₀ y₀ : Set (AltTreeGroup X × AltTreeGroup Y)) :=
  (TreeBoundary.isClosed_endStab x₀).prod (TreeBoundary.isClosed_endStab y₀)

/-- Every element of `AltTreeGroup X × AltTreeGroup Y` factors as `k * p` with
`k ∈ treeProdK X Y` and `p ∈ treeProdEndStab x₀ y₀` when `3 ≤ |X|` and `3 ≤ |Y|`. -/
lemma exists_treeProdK_mul_endStab {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y)
    (x₀ : X) (y₀ : Y) (g : AltTreeGroup X × AltTreeGroup Y) :
    ∃ k ∈ treeProdK X Y, ∃ p ∈ treeProdEndStab x₀ y₀, g = k * p := by
  obtain ⟨k₁, hk₁, p₁, hp₁, hg₁⟩ := exists_ballStab_zero_mul_endStab hX x₀ g.1
  obtain ⟨k₂, hk₂, p₂, hp₂, hg₂⟩ := exists_ballStab_zero_mul_endStab hY y₀ g.2
  refine ⟨(k₁, k₂), mem_treeProdK_iff.mpr
      ⟨AltTreeGroup.mem_ballStab_zero_iff.mp hk₁, AltTreeGroup.mem_ballStab_zero_iff.mp hk₂⟩,
    (p₁, p₂), mem_treeProdEndStab_iff.mpr ⟨hp₁, hp₂⟩, Prod.ext hg₁ hg₂⟩

end ProductGroup

/-! ### 2. Compact Open Fundamental Domains and Wrapper Domain `Dom` -/

/-- A compact open fundamental domain `Ω` for a subgroup `Λ ≤ AltTreeGroup X × AltTreeGroup Y`
under right multiplication by `Λ`. -/
@[ext] structure TreeProdFundDom (X Y : Type*) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)) where
  /-- Underlying compact open subset of `AltTreeGroup X × AltTreeGroup Y`. -/
  carrier : Set (AltTreeGroup X × AltTreeGroup Y)
  /-- Openness of `carrier`. -/
  isOpen : IsOpen carrier
  /-- Compactness of `carrier`. -/
  isCompact : IsCompact carrier
  /-- Unique factorization `g = x * γ` with `x ∈ carrier` and `γ ∈ Λ`. -/
  unique_decomp : ∀ g : AltTreeGroup X × AltTreeGroup Y, ∃! p : carrier × Λ, g = p.1.1 * p.2.1

/-- Wrapper type representing points of a compact open fundamental domain `Ω`, avoiding global
typeclass diamonds with arbitrary subsets of `AltTreeGroup X × AltTreeGroup Y`. -/
@[ext] structure TreeProdFundDom.Dom {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)}
    (Ω : TreeProdFundDom X Y Λ) where
  /-- Underlying element of `AltTreeGroup X × AltTreeGroup Y`. -/
  val : AltTreeGroup X × AltTreeGroup Y
  /-- Proof that `val` lies in `Ω.carrier`. -/
  mem : val ∈ Ω.carrier

namespace TreeProdFundDom

section Core

variable {X : Type u} {Y : Type v} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)}

private lemma mul_right_image_eq_preimage {G : Type*} [Group G] (S : Set G) (g : G) :
    (· * g) '' S = (· * g⁻¹) ⁻¹' S := by
  ext x; simp only [mem_image, mem_preimage]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, mul_inv_cancel_right]; exact hy,
    fun hx ↦ ⟨x * g⁻¹, hx, by simp [mul_assoc]⟩⟩

instance instTopologicalSpaceDom (Ω : TreeProdFundDom X Y Λ) : TopologicalSpace Ω.Dom :=
  TopologicalSpace.induced TreeProdFundDom.Dom.val inferInstance

/-- The coercion `Dom.val : Ω.Dom → AltTreeGroup X × AltTreeGroup Y` is continuous. -/
@[fun_prop] lemma continuous_domVal (Ω : TreeProdFundDom X Y Λ) :
    Continuous (TreeProdFundDom.Dom.val (Ω := Ω)) := continuous_induced_dom

/-- `Dom.val` is a topological inducing map. -/
lemma isInducing_domVal (Ω : TreeProdFundDom X Y Λ) :
    Topology.IsInducing (TreeProdFundDom.Dom.val (Ω := Ω)) := ⟨rfl⟩

/-- `Dom.val` is a topological embedding. -/
lemma isEmbedding_domVal (Ω : TreeProdFundDom X Y Λ) :
    Topology.IsEmbedding (TreeProdFundDom.Dom.val (Ω := Ω)) :=
  ⟨isInducing_domVal Ω, fun _ _ h ↦ Dom.ext h⟩

/-- `Dom.val` is an open topological embedding onto `Ω.carrier`. -/
lemma isOpenEmbedding_domVal (Ω : TreeProdFundDom X Y Λ) :
    Topology.IsOpenEmbedding (TreeProdFundDom.Dom.val (Ω := Ω)) where
  toIsEmbedding := isEmbedding_domVal Ω
  isOpen_range := by
    have hrange : Set.range (TreeProdFundDom.Dom.val (Ω := Ω)) = Ω.carrier := by
      ext g; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.mem, fun hg ↦ ⟨⟨g, hg⟩, rfl⟩⟩
    rw [hrange]; exact Ω.isOpen

/-- Canonical homeomorphism `Ω.Dom ≃ₜ ↥Ω.carrier`. -/
def domHomeomorph (Ω : TreeProdFundDom X Y Λ) : Ω.Dom ≃ₜ ↥Ω.carrier where
  toFun x := ⟨x.val, x.mem⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_domVal Ω).subtype_mk _
  continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val

instance instCompactSpaceDom (Ω : TreeProdFundDom X Y Λ) : CompactSpace Ω.Dom :=
  let _ : CompactSpace ↥Ω.carrier := isCompact_iff_compactSpace.mp Ω.isCompact
  Ω.domHomeomorph.symm.compactSpace

instance instT2SpaceDom (Ω : TreeProdFundDom X Y Λ) : T2Space Ω.Dom :=
  (isEmbedding_domVal Ω).t2Space

instance instSecondCountableTopologyDom (Ω : TreeProdFundDom X Y Λ) :
    SecondCountableTopology Ω.Dom :=
  (isInducing_domVal Ω).secondCountableTopology

instance instMeasurableSpaceDom (Ω : TreeProdFundDom X Y Λ) : MeasurableSpace Ω.Dom :=
  MeasurableSpace.comap TreeProdFundDom.Dom.val inferInstance

instance instBorelSpaceDom (Ω : TreeProdFundDom X Y Λ) : BorelSpace Ω.Dom :=
  ⟨by rw [borel_comap, ← BorelSpace.measurable_eq]; rfl⟩

instance instNonemptyDom (Ω : TreeProdFundDom X Y Λ) : Nonempty Ω.Dom :=
  let ⟨⟨x, _⟩, _⟩ := (Ω.unique_decomp 1).exists; ⟨⟨x.1, x.2⟩⟩

/-- Left action of `AltTreeGroup X × AltTreeGroup Y` on `Ω.Dom` induced by unique
factorization `g * x.val = (Ω.fundAction g x).val * (Ω.cocycle g x).1`. -/
noncomputable def fundAction (Ω : TreeProdFundDom X Y Λ)
    (g : AltTreeGroup X × AltTreeGroup Y) (x : Ω.Dom) : Ω.Dom :=
  let p := (Ω.unique_decomp (g * x.val)).choose.1; ⟨p.1, p.2⟩

/-- Lattice 1-cocycle `(AltTreeGroup X × AltTreeGroup Y) × Ω.Dom → Λ` satisfying
`g * x.val = (Ω.fundAction g x).val * (Ω.cocycle g x).1`. -/
noncomputable def cocycle (Ω : TreeProdFundDom X Y Λ)
    (g : AltTreeGroup X × AltTreeGroup Y) (x : Ω.Dom) : Λ :=
  (Ω.unique_decomp (g * x.val)).choose.2

/-- Fundamental decomposition identity `g * x.val = (Ω.fundAction g x).val * (Ω.cocycle g x).1`. -/
lemma fundAction_mul_cocycle (Ω : TreeProdFundDom X Y Λ)
    (g : AltTreeGroup X × AltTreeGroup Y) (x : Ω.Dom) :
    g * x.val = (Ω.fundAction g x).val * (Ω.cocycle g x).1 :=
  (Ω.unique_decomp (g * x.val)).choose_spec.1

/-- Uniqueness characterization of `Ω.fundAction` and `Ω.cocycle`. -/
lemma eq_fundAction_and_cocycle (Ω : TreeProdFundDom X Y Λ)
    {g : AltTreeGroup X × AltTreeGroup Y} {x y : Ω.Dom} {lam : Λ}
    (h : g * x.val = y.val * lam.1) : y = Ω.fundAction g x ∧ lam = Ω.cocycle g x := by
  have hpair := (Ω.unique_decomp (g * x.val)).choose_spec.2 (⟨y.val, y.mem⟩, lam) h
  exact ⟨Dom.ext (congrArg (fun p ↦ p.1.1) hpair), congrArg Prod.snd hpair⟩

/-- Identity action law for `Ω.fundAction`. -/
lemma fundAction_one (Ω : TreeProdFundDom X Y Λ) (x : Ω.Dom) : Ω.fundAction 1 x = x :=
  (Ω.eq_fundAction_and_cocycle (lam := 1) (by simp)).1.symm

/-- Identity cocycle law for `Ω.cocycle`. -/
lemma cocycle_one (Ω : TreeProdFundDom X Y Λ) (x : Ω.Dom) : Ω.cocycle 1 x = 1 :=
  (Ω.eq_fundAction_and_cocycle (y := x) (lam := 1) (by simp)).2.symm

private lemma fundAction_mul_aux (Ω : TreeProdFundDom X Y Λ)
    (g₁ g₂ : AltTreeGroup X × AltTreeGroup Y) (x : Ω.Dom) :
    (g₁ * g₂) * x.val = (Ω.fundAction g₁ (Ω.fundAction g₂ x)).val *
      (Ω.cocycle g₁ (Ω.fundAction g₂ x) * Ω.cocycle g₂ x).1 := by
  calc (g₁ * g₂) * x.val = g₁ * (g₂ * x.val) := mul_assoc _ _ _
    _ = g₁ * ((Ω.fundAction g₂ x).val * (Ω.cocycle g₂ x).1) := by rw [Ω.fundAction_mul_cocycle]
    _ = (g₁ * (Ω.fundAction g₂ x).val) * (Ω.cocycle g₂ x).1 := (mul_assoc _ _ _).symm
    _ = ((Ω.fundAction g₁ (Ω.fundAction g₂ x)).val *
          (Ω.cocycle g₁ (Ω.fundAction g₂ x)).1) * (Ω.cocycle g₂ x).1 := by
          rw [Ω.fundAction_mul_cocycle]
    _ = _ := by rw [mul_assoc]; rfl

/-- Associativity of `Ω.fundAction`. -/
lemma fundAction_mul (Ω : TreeProdFundDom X Y Λ)
    (g₁ g₂ : AltTreeGroup X × AltTreeGroup Y) (x : Ω.Dom) :
    Ω.fundAction (g₁ * g₂) x = Ω.fundAction g₁ (Ω.fundAction g₂ x) :=
  (Ω.eq_fundAction_and_cocycle (Ω.fundAction_mul_aux g₁ g₂ x)).1.symm

/-- 1-cocycle identity for `Ω.cocycle`. -/
lemma cocycle_mul (Ω : TreeProdFundDom X Y Λ)
    (g₁ g₂ : AltTreeGroup X × AltTreeGroup Y) (x : Ω.Dom) :
    Ω.cocycle (g₁ * g₂) x = Ω.cocycle g₁ (Ω.fundAction g₂ x) * Ω.cocycle g₂ x :=
  (Ω.eq_fundAction_and_cocycle (Ω.fundAction_mul_aux g₁ g₂ x)).2.symm

noncomputable instance instMulActionDom (Ω : TreeProdFundDom X Y Λ) :
    MulAction (AltTreeGroup X × AltTreeGroup Y) Ω.Dom where
  smul := Ω.fundAction
  one_smul := Ω.fundAction_one
  mul_smul := Ω.fundAction_mul

/-- Scalar multiplication on `Ω.Dom` equals `Ω.fundAction`. -/
lemma smul_def (Ω : TreeProdFundDom X Y Λ) (g : AltTreeGroup X × AltTreeGroup Y) (x : Ω.Dom) :
    g • x = Ω.fundAction g x := rfl

/-- `Ω.cocycle` is locally constant on `(AltTreeGroup X × AltTreeGroup Y) × Ω.Dom`. -/
theorem isLocallyConstant_cocycle (Ω : TreeProdFundDom X Y Λ) :
    IsLocallyConstant (fun p : (AltTreeGroup X × AltTreeGroup Y) × Ω.Dom ↦ Ω.cocycle p.1 p.2) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro ⟨g₀, x₀⟩
  let lam₀ := Ω.cocycle g₀ x₀
  let F : (AltTreeGroup X × AltTreeGroup Y) × Ω.Dom → AltTreeGroup X × AltTreeGroup Y :=
    fun p ↦ p.1 * p.2.val * (lam₀.1)⁻¹
  have hmem₀ : F (g₀, x₀) ∈ Ω.carrier := by
    change g₀ * x₀.val * (lam₀.1)⁻¹ ∈ Ω.carrier
    rw [Ω.fundAction_mul_cocycle g₀ x₀, mul_inv_cancel_right]; exact (Ω.fundAction g₀ x₀).mem
  have hF_cont : Continuous F :=
    (continuous_fst.mul ((continuous_domVal Ω).comp continuous_snd)).mul continuous_const
  have hU : F ⁻¹' Ω.carrier ∈ 𝓝 (g₀, x₀) := (Ω.isOpen.preimage hF_cont).mem_nhds hmem₀
  filter_upwards [hU] with ⟨g, x⟩ hgx
  have heq : g * x.val = (⟨F (g, x), hgx⟩ : Ω.Dom).val * lam₀.1 := by
    change g * x.val = g * x.val * (lam₀.1)⁻¹ * lam₀.1; rw [inv_mul_cancel_right]
  exact (Ω.eq_fundAction_and_cocycle heq).2.symm

instance instContinuousSMulDom (Ω : TreeProdFundDom X Y Λ) :
    ContinuousSMul (AltTreeGroup X × AltTreeGroup Y) Ω.Dom where
  continuous_smul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨g₀, x₀⟩
    let lam₀ := Ω.cocycle g₀ x₀
    have hcont_rhs : ContinuousAt
        (fun p : (AltTreeGroup X × AltTreeGroup Y) × Ω.Dom ↦ p.1 * p.2.val * (lam₀.1)⁻¹)
        (g₀, x₀) :=
      ((continuous_fst.mul ((continuous_domVal Ω).comp continuous_snd)).mul
        continuous_const).continuousAt
    refine (isInducing_domVal Ω).continuousAt_iff.mpr (hcont_rhs.congr ?_)
    filter_upwards [Ω.isLocallyConstant_cocycle.eventually_eq (g₀, x₀)] with p hp
    change p.1 * p.2.val * (lam₀.1)⁻¹ = (Ω.fundAction p.1 p.2).val
    rw [Ω.fundAction_mul_cocycle p.1 p.2, hp, mul_inv_cancel_right]

/-- Any subgroup `Λ` admitting a compact open fundamental domain `Ω` is discrete. -/
theorem discreteTopology (Ω : TreeProdFundDom X Y Λ) : DiscreteTopology Λ := by
  obtain ⟨x₀⟩ := instNonemptyDom Ω
  let W : Set (AltTreeGroup X × AltTreeGroup Y) := (x₀.val * ·) ⁻¹' Ω.carrier
  have hpre_one : (Subtype.val : ↥Λ → AltTreeGroup X × AltTreeGroup Y) ⁻¹' W = {(1 : Λ)} := by
    ext γ; simp only [mem_preimage, mem_singleton_iff, W]
    constructor
    · intro hmem
      have hpair := (Ω.unique_decomp x₀.val).unique
        (y₁ := (⟨x₀.val, x₀.mem⟩, (1 : Λ))) (y₂ := (⟨x₀.val * γ.1, hmem⟩, γ⁻¹))
        (by simp) (by simp [mul_assoc])
      exact inv_eq_one.mp (congrArg Prod.snd hpair).symm
    · rintro rfl; simpa using x₀.mem
  exact discreteTopology_iff_isOpen_singleton_one.mpr
    (hpre_one ▸ (Ω.isOpen.preimage (continuous_const_mul x₀.val)).preimage continuous_subtype_val)

/-- Every discrete subgroup of `AltTreeGroup X × AltTreeGroup Y` is countable. -/
lemma countable_of_discrete (Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y))
    [DiscreteTopology Λ] : Countable Λ := by
  obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense Λ
  have hsub : (Set.univ : Set Λ) ⊆ s := fun γ _ ↦ by
    obtain ⟨δ, hδ1, hδs⟩ := hs_dense.inter_open_nonempty {γ} (isOpen_discrete _) ⟨γ, rfl⟩
    rwa [Set.mem_singleton_iff.mp hδ1] at hδs
  exact countable_univ_iff.mp (hs_cnt.mono hsub)

/-- Any lattice `Λ` admitting a compact open fundamental domain `Ω` is countable. -/
lemma countable_lattice (Ω : TreeProdFundDom X Y Λ) : Countable Λ :=
  let _ := Ω.discreteTopology; countable_of_discrete Λ

/-- `Ω.carrier` has positive Haar measure. -/
lemma haar_carrier_ne_zero (Ω : TreeProdFundDom X Y Λ) : treeProdHaar X Y Ω.carrier ≠ 0 := by
  have _ := isHaarMeasure_treeProdHaar X Y
  obtain ⟨x₀⟩ := instNonemptyDom Ω
  exact Ω.isOpen.measure_ne_zero (treeProdHaar X Y) ⟨x₀.val, x₀.mem⟩

/-- `Ω.carrier` has finite Haar measure. -/
lemma haar_carrier_ne_top (Ω : TreeProdFundDom X Y Λ) : treeProdHaar X Y Ω.carrier ≠ ∞ := by
  have _ := isHaarMeasure_treeProdHaar X Y
  exact Ω.isCompact.measure_lt_top.ne

/-- Normalized Borel probability measure on `Ω.Dom` obtained by restricting and rescaling
`treeProdHaar X Y`. -/
noncomputable def quotMeasure (Ω : TreeProdFundDom X Y Λ) : Measure Ω.Dom :=
  (treeProdHaar X Y Ω.carrier)⁻¹ • (treeProdHaar X Y).comap TreeProdFundDom.Dom.val

/-- Evaluation of `Ω.quotMeasure` on measurable sets via `Dom.val '' A`. -/
lemma quotMeasure_apply (Ω : TreeProdFundDom X Y Λ) {A : Set Ω.Dom} (hA : MeasurableSet A) :
    Ω.quotMeasure A =
      (treeProdHaar X Y Ω.carrier)⁻¹ * treeProdHaar X Y (TreeProdFundDom.Dom.val '' A) := by
  have himg : ∀ s : Set Ω.Dom, MeasurableSet s →
      MeasurableSet (TreeProdFundDom.Dom.val '' s) := fun _ hs ↦
    (isOpenEmbedding_domVal Ω).measurableEmbedding.measurableSet_image.mpr hs
  rw [quotMeasure, smul_apply, smul_eq_mul,
    Measure.comap_apply _ (fun _ _ h ↦ Dom.ext h) himg _ hA]

instance instIsProbabilityMeasureQuotMeasure (Ω : TreeProdFundDom X Y Λ) :
    IsProbabilityMeasure Ω.quotMeasure where
  measure_univ := by
    have himg : (TreeProdFundDom.Dom.val (Ω := Ω)) '' Set.univ = Ω.carrier := by
      ext g; exact ⟨fun ⟨x, _, hx⟩ ↦ hx ▸ x.mem, fun hg ↦ ⟨⟨g, hg⟩, mem_univ _, rfl⟩⟩
    rw [Ω.quotMeasure_apply MeasurableSet.univ, himg,
      ENNReal.inv_mul_cancel Ω.haar_carrier_ne_zero Ω.haar_carrier_ne_top]

instance instInnerRegularQuotMeasure (Ω : TreeProdFundDom X Y Λ) :
    Ω.quotMeasure.InnerRegular := by
  have _ := sigmaFinite_treeProdHaar X Y
  have _ : (treeProdHaar X Y).InnerRegular := by dsimp only [treeProdHaar]; infer_instance
  have _ : ((treeProdHaar X Y).comap (TreeProdFundDom.Dom.val (Ω := Ω))).InnerRegular :=
    Measure.InnerRegular.comap' (treeProdHaar X Y) (isOpenEmbedding_domVal Ω)
  dsimp only [quotMeasure]; infer_instance

/-- Left action of `AltTreeGroup X × AltTreeGroup Y` on `Ω.Dom` preserves `Ω.quotMeasure` when
`3 ≤ |X|` and `3 ≤ |Y|`. -/
theorem smulInvariantMeasure_quotMeasure (Ω : TreeProdFundDom X Y Λ)
    (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y) :
    SMulInvariantMeasure (AltTreeGroup X × AltTreeGroup Y) Ω.Dom Ω.quotMeasure := by
  refine ⟨fun g A hA ↦ ?_⟩
  have hsmul_meas : Measurable (fun x : Ω.Dom ↦ g • x) := (continuous_const_smul g).measurable
  rw [Ω.quotMeasure_apply (hsmul_meas hA), Ω.quotMeasure_apply hA]; congr 1
  have _ : Countable Λ := Ω.countable_lattice
  have _ := isMulLeftInvariant_treeProdHaar X Y; have _ := isMulRightInvariant_treeProdHaar hX hY
  let U : Λ → Set Ω.Dom := fun lam ↦ {x | Ω.cocycle g x = lam}
  have hU_meas : ∀ lam : Λ, MeasurableSet (U lam) := fun lam ↦
    ((Ω.isLocallyConstant_cocycle.comp_continuous
      (continuous_const.prodMk continuous_id : Continuous fun x : Ω.Dom ↦ (g, x))).isOpen_fiber
      lam).measurableSet
  have hU_disj : Pairwise fun lam₁ lam₂ ↦ Disjoint (U lam₁) (U lam₂) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hU_cover : (⋃ lam : Λ, U lam) = Set.univ := by ext x; simp [U]
  have himg_smul : ∀ lam : Λ, (g • ·) '' U lam = (g⁻¹ • ·) ⁻¹' U lam := fun lam ↦ by
    ext y; simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, ← mul_smul, inv_mul_cancel, one_smul]; exact hx,
      fun hy ↦ ⟨g⁻¹ • y, hy, by rw [← mul_smul, mul_inv_cancel, one_smul]⟩⟩
  have hpre_eq : Dom.val '' ((g • ·) ⁻¹' A) =
      ⋃ lam : Λ, Dom.val '' (((g • ·) ⁻¹' A) ∩ U lam) := by
    rw [← image_iUnion, ← inter_iUnion, hU_cover, inter_univ]
  have hA_eq : Dom.val '' A = ⋃ lam : Λ, Dom.val '' (A ∩ ((g • ·) '' U lam)) := by
    rw [← image_iUnion, ← inter_iUnion, ← image_iUnion, hU_cover]
    have hsurj : (g • · : Ω.Dom → Ω.Dom) '' Set.univ = Set.univ := by
      ext y; simp only [mem_image, mem_univ, true_and, iff_true]
      exact ⟨g⁻¹ • y, by rw [← mul_smul, mul_inv_cancel, one_smul]⟩
    rw [hsurj, inter_univ]
  have himg_meas : ∀ s : Set Ω.Dom, MeasurableSet s → MeasurableSet (Dom.val '' s) :=
    fun _ hs ↦ (isOpenEmbedding_domVal Ω).measurableEmbedding.measurableSet_image.mpr hs
  have hpiece : ∀ lam : Λ, treeProdHaar X Y (Dom.val '' (((g • ·) ⁻¹' A) ∩ U lam)) =
      treeProdHaar X Y (Dom.val '' (A ∩ ((g • ·) '' U lam))) := fun lam ↦ by
    let φ : AltTreeGroup X × AltTreeGroup Y → AltTreeGroup X × AltTreeGroup Y :=
      fun z ↦ g * z * (lam.1)⁻¹
    have hmp : MeasurePreserving φ (treeProdHaar X Y) (treeProdHaar X Y) :=
      (measurePreserving_mul_right (treeProdHaar X Y) (lam.1)⁻¹).comp
        (measurePreserving_mul_left (treeProdHaar X Y) g)
    have hset : Dom.val '' (((g • ·) ⁻¹' A) ∩ U lam) =
        φ ⁻¹' (Dom.val '' (A ∩ ((g • ·) '' U lam))) := by
      ext z; simp only [mem_image, mem_inter_iff, mem_preimage, φ]
      constructor
      · rintro ⟨x, ⟨hxA, hxU⟩, rfl⟩
        refine ⟨g • x, ⟨hxA, ⟨x, hxU, rfl⟩⟩, ?_⟩
        change (Ω.fundAction g x).val = g * x.val * (lam.1)⁻¹
        rw [Ω.fundAction_mul_cocycle g x, show Ω.cocycle g x = lam from hxU, mul_inv_cancel_right]
      · rintro ⟨y, ⟨hyA, ⟨x, hxU, hyx⟩⟩, hz⟩
        have hyval : y.val = g * x.val * (lam.1)⁻¹ := by
          rw [← hyx]; change (Ω.fundAction g x).val = g * x.val * (lam.1)⁻¹
          rw [Ω.fundAction_mul_cocycle g x, show Ω.cocycle g x = lam from hxU, mul_inv_cancel_right]
        exact ⟨x, ⟨by rwa [hyx], hxU⟩, mul_left_cancel (mul_right_cancel (hyval.symm.trans hz))⟩
    rw [hset]
    exact hmp.measure_preimage (himg_meas _
      (hA.inter (himg_smul lam ▸
        (continuous_const_smul g⁻¹).measurable (hU_meas lam)))).nullMeasurableSet
  rw [hpre_eq, hA_eq, measure_iUnion, measure_iUnion]
  · exact tsum_congr hpiece
  · intro lam₁ lam₂ hne; refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_, ⟨_, ⟨x₁, hx₁, rfl⟩⟩, rfl⟩ ⟨_, ⟨_, ⟨x₂, hx₂, hxy⟩⟩, heq⟩
    have hxeq : x₁ = x₂ := by
      simpa [← mul_smul] using congrArg (g⁻¹ • ·) ((Dom.ext heq.symm).trans hxy.symm)
    exact Set.disjoint_left.mp (hU_disj hne) hx₁ (hxeq ▸ hx₂)
  · intro lam; exact himg_meas _
      (hA.inter (himg_smul lam ▸ (continuous_const_smul g⁻¹).measurable (hU_meas lam)))
  · intro lam₁ lam₂ hne; refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x₁, ⟨_, hx₁⟩, rfl⟩ ⟨x₂, ⟨_, hx₂⟩, heq⟩
    exact Set.disjoint_left.mp (hU_disj hne) hx₁ (Dom.ext heq ▸ hx₂)
  · intro lam; exact himg_meas _ ((hsmul_meas hA).inter (hU_meas lam))

end Core

/-! ### 2a. Cocycle-Induced Actions Modulo Normal Subgroups -/

section CocycleInduced

variable {X : Type u} {Y : Type v} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)}

/-- Quotient lattice 1-cocycle `(AltTreeGroup X × AltTreeGroup Y) → Ω.Dom → Λ ⧸ N`. -/
@[expose] noncomputable def quotCocycle (Ω : TreeProdFundDom X Y Λ) (N : Subgroup Λ)
    (g : AltTreeGroup X × AltTreeGroup Y) (x : Ω.Dom) : Λ ⧸ N :=
  QuotientGroup.mk (Ω.cocycle g x)

/-- Identity law for `Ω.quotCocycle`. -/
lemma quotCocycle_one (Ω : TreeProdFundDom X Y Λ) (N : Subgroup Λ) [N.Normal] (x : Ω.Dom) :
    Ω.quotCocycle N 1 x = 1 := by simp [quotCocycle, Ω.cocycle_one]

/-- 1-cocycle multiplicativity law for `Ω.quotCocycle`. -/
lemma quotCocycle_mul (Ω : TreeProdFundDom X Y Λ) (N : Subgroup Λ) [N.Normal]
    (g₁ g₂ : AltTreeGroup X × AltTreeGroup Y) (x : Ω.Dom) :
    Ω.quotCocycle N (g₁ * g₂) x = Ω.quotCocycle N g₁ (g₂ • x) * Ω.quotCocycle N g₂ x := by
  simp only [quotCocycle, Ω.cocycle_mul, Ω.smul_def]; rfl

/-- `Ω.quotCocycle N` is locally constant on `(AltTreeGroup X × AltTreeGroup Y) × Ω.Dom`. -/
lemma isLocallyConstant_quotCocycle (Ω : TreeProdFundDom X Y Λ) (N : Subgroup Λ) :
    IsLocallyConstant
      (fun p : (AltTreeGroup X × AltTreeGroup Y) × Ω.Dom ↦ Ω.quotCocycle N p.1 p.2) :=
  Ω.isLocallyConstant_cocycle.comp (QuotientGroup.mk : Λ → Λ ⧸ N)

/-- Cocycle-induced left action of `AltTreeGroup X × AltTreeGroup Y` on `Ω.Dom × W`
twisted by `Ω.quotCocycle N`. -/
@[expose] noncomputable def inducedSMul (Ω : TreeProdFundDom X Y Λ) (N : Subgroup Λ)
    [N.Normal] {W : Type*} [MulAction (Λ ⧸ N) W]
    (g : AltTreeGroup X × AltTreeGroup Y) (p : Ω.Dom × W) : Ω.Dom × W :=
  PaperLib.MeasureTheory.cocycleInducedSMul (Ω.quotCocycle N) g p

/-- First coordinate of `Ω.inducedSMul`. -/
@[simp] lemma inducedSMul_fst (Ω : TreeProdFundDom X Y Λ) (N : Subgroup Λ) [N.Normal]
    {W : Type*} [MulAction (Λ ⧸ N) W]
    (g : AltTreeGroup X × AltTreeGroup Y) (p : Ω.Dom × W) :
    (Ω.inducedSMul N g p).1 = g • p.1 :=
  PaperLib.MeasureTheory.cocycleInducedSMul_fst _ _ _

/-- Second coordinate of `Ω.inducedSMul`. -/
@[simp] lemma inducedSMul_snd (Ω : TreeProdFundDom X Y Λ) (N : Subgroup Λ) [N.Normal]
    {W : Type*} [MulAction (Λ ⧸ N) W]
    (g : AltTreeGroup X × AltTreeGroup Y) (p : Ω.Dom × W) :
    (Ω.inducedSMul N g p).2 = (Ω.quotCocycle N g p.1) • p.2 :=
  PaperLib.MeasureTheory.cocycleInducedSMul_snd _ _ _

/-- Identity law for `Ω.inducedSMul`. -/
lemma inducedSMul_one (Ω : TreeProdFundDom X Y Λ) (N : Subgroup Λ) [N.Normal]
    {W : Type*} [MulAction (Λ ⧸ N) W] (p : Ω.Dom × W) : Ω.inducedSMul N 1 p = p :=
  PaperLib.MeasureTheory.cocycleInducedSMul_one (Ω.quotCocycle N) (Ω.quotCocycle_one N) p

/-- Multiplicativity law for `Ω.inducedSMul`. -/
lemma inducedSMul_mul (Ω : TreeProdFundDom X Y Λ) (N : Subgroup Λ) [N.Normal]
    {W : Type*} [MulAction (Λ ⧸ N) W]
    (g₁ g₂ : AltTreeGroup X × AltTreeGroup Y) (p : Ω.Dom × W) :
    Ω.inducedSMul N (g₁ * g₂) p = Ω.inducedSMul N g₁ (Ω.inducedSMul N g₂ p) :=
  PaperLib.MeasureTheory.cocycleInducedSMul_mul (Ω.quotCocycle N) (Ω.quotCocycle_mul N) g₁ g₂ p

/-- `MulAction` structure for `Ω.inducedSMul N` on `Ω.Dom × W`. -/
@[expose, instance_reducible] noncomputable def inducedMulAction (Ω : TreeProdFundDom X Y Λ)
    (N : Subgroup Λ) [N.Normal] {W : Type*} [MulAction (Λ ⧸ N) W] :
    MulAction (AltTreeGroup X × AltTreeGroup Y) (Ω.Dom × W) :=
  PaperLib.MeasureTheory.cocycleInducedMulAction W (Ω.quotCocycle N)
    (Ω.quotCocycle_one N) (Ω.quotCocycle_mul N)

/-- Joint continuity of `Ω.inducedSMul N`. -/
lemma continuous_inducedSMul (Ω : TreeProdFundDom X Y Λ) (N : Subgroup Λ) [N.Normal]
    {W : Type*} [TopologicalSpace W] [MulAction (Λ ⧸ N) W] [ContinuousConstSMul (Λ ⧸ N) W] :
    Continuous (fun p : (AltTreeGroup X × AltTreeGroup Y) × (Ω.Dom × W) ↦
      Ω.inducedSMul N p.1 p.2) := by
  let _ : TopologicalSpace (Λ ⧸ N) := ⊥
  have _ : DiscreteTopology (Λ ⧸ N) := discreteTopology_bot _
  exact PaperLib.MeasureTheory.continuous_cocycleInducedSMul (Ω.quotCocycle N)
    (Ω.isLocallyConstant_quotCocycle N).continuous

/-- Continuity of `Ω.inducedSMul N g` for fixed `g`. -/
lemma continuous_inducedSMul_const (Ω : TreeProdFundDom X Y Λ) (N : Subgroup Λ) [N.Normal]
    {W : Type*} [TopologicalSpace W] [MulAction (Λ ⧸ N) W] [ContinuousConstSMul (Λ ⧸ N) W]
    (g : AltTreeGroup X × AltTreeGroup Y) :
    Continuous (Ω.inducedSMul N g : Ω.Dom × W → Ω.Dom × W) :=
  (Ω.continuous_inducedSMul N).comp (continuous_const.prodMk continuous_id)

end CocycleInduced

/-! ### 2b. Second-Factor Action (Diamond-Free) -/

section FactorTwoAction

variable {X : Type u} {Y : Type v} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)}

/-- Non-instance left action of the second factor `AltTreeGroup Y` on `Ω.Dom` via `(1, g₂) • x`
(kept non-instance to avoid `X = Y` typeclass diamonds). -/
@[expose, instance_reducible] noncomputable def factor₂MulAction (Ω : TreeProdFundDom X Y Λ) :
    MulAction (AltTreeGroup Y) Ω.Dom where
  smul g₂ x := ((1 : AltTreeGroup X), g₂) • x
  one_smul x := by
    change ((1 : AltTreeGroup X), (1 : AltTreeGroup Y)) • x = x
    exact one_smul (AltTreeGroup X × AltTreeGroup Y) x
  mul_smul g₁ g₂ x := by
    have h : ((1 : AltTreeGroup X), g₁ * g₂) =
        ((1 : AltTreeGroup X), g₁) * ((1 : AltTreeGroup X), g₂) := by ext <;> simp
    change ((1 : AltTreeGroup X), g₁ * g₂) • x =
      ((1 : AltTreeGroup X), g₁) • (((1 : AltTreeGroup X), g₂) • x)
    rw [h, mul_smul]

/-- Joint continuity of the second-factor action `Ω.factor₂MulAction`. -/
lemma continuousSMul_factor₂ (Ω : TreeProdFundDom X Y Λ) :
    @ContinuousSMul (AltTreeGroup Y) Ω.Dom Ω.factor₂MulAction.toSMul _ _ :=
  @ContinuousSMul.mk (AltTreeGroup Y) Ω.Dom Ω.factor₂MulAction.toSMul _ _
    ((continuous_smul (M := AltTreeGroup X × AltTreeGroup Y) (X := Ω.Dom)).comp
      ((continuous_const (y := (1 : AltTreeGroup X))).prodMk continuous_fst |>.prodMk
        continuous_snd))

/-- Measure invariance of `Ω.quotMeasure` under the second-factor action `Ω.factor₂MulAction`
when `3 ≤ |X|` and `3 ≤ |Y|`. -/
lemma smulInvariantMeasure_factor₂ (Ω : TreeProdFundDom X Y Λ)
    (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y) :
    @SMulInvariantMeasure (AltTreeGroup Y) Ω.Dom Ω.factor₂MulAction.toSMul _ Ω.quotMeasure :=
  @SMulInvariantMeasure.mk (AltTreeGroup Y) Ω.Dom Ω.factor₂MulAction.toSMul _ Ω.quotMeasure
    fun g₂ _ hA ↦ (Ω.smulInvariantMeasure_quotMeasure hX hY).measure_preimage_smul
      ((1 : AltTreeGroup X), g₂) hA

end FactorTwoAction

/-! ### 2c. Coordinate Swap Symmetry -/

section SwapSymmetry

variable {X : Type u} {Y : Type v} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Image of `Λ ≤ AltTreeGroup X × AltTreeGroup Y` under swapping the two factors. -/
@[expose] def swapLattice (Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)) :
    Subgroup (AltTreeGroup Y × AltTreeGroup X) :=
  Λ.map (MulEquiv.prodComm (M := AltTreeGroup X) (N := AltTreeGroup Y)).toMonoidHom

/-- Membership characterization for `swapLattice Λ`. -/
lemma mem_swapLattice_iff {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)}
    {g : AltTreeGroup Y × AltTreeGroup X} : g ∈ swapLattice Λ ↔ g.swap ∈ Λ := by
  simp only [swapLattice, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulEquiv.coe_prodComm]
  exact ⟨fun ⟨γ, hγ, h⟩ ↦ by simpa [← h] using hγ, fun h ↦ ⟨g.swap, h, Prod.swap_swap g⟩⟩

/-- Group isomorphism `Λ ≃* swapLattice Λ` induced by coordinate swap. -/
@[expose] def swapLatticeEquiv (Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)) :
    Λ ≃* swapLattice Λ where
  toFun γ := ⟨γ.1.swap, mem_swapLattice_iff.mpr (by simp [γ.2])⟩
  invFun δ := ⟨δ.1.swap, mem_swapLattice_iff.mp δ.2⟩
  left_inv γ := Subtype.ext (Prod.swap_swap γ.1)
  right_inv δ := Subtype.ext (Prod.swap_swap δ.1)
  map_mul' _ _ := Subtype.ext (by ext <;> rfl)

/-- Swapping the two coordinates sends a fundamental domain `Ω` for `Λ` to a fundamental domain
`Ω.swap` for `swapLattice Λ`. -/
@[expose] def swap {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (Ω : TreeProdFundDom X Y Λ) :
    TreeProdFundDom Y X (swapLattice Λ) where
  carrier := Prod.swap '' Ω.carrier
  isOpen := (Homeomorph.prodComm (AltTreeGroup X) (AltTreeGroup Y)).isOpenMap _ Ω.isOpen
  isCompact := Ω.isCompact.image continuous_swap
  unique_decomp g := by
    obtain ⟨⟨⟨x, hx⟩, ⟨γ, hγ⟩⟩, hg, huniq⟩ := Ω.unique_decomp g.swap
    refine ⟨(⟨x.swap, ⟨x, hx, rfl⟩⟩, ⟨γ.swap, mem_swapLattice_iff.mpr (by simp [hγ])⟩),
      by simpa using congrArg Prod.swap hg, ?_⟩
    rintro ⟨⟨y, hy⟩, ⟨δ, hδ⟩⟩ heq
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    have hpair := huniq (⟨y₀, hy₀⟩, ⟨δ.swap, mem_swapLattice_iff.mp hδ⟩)
      (by simpa using congrArg Prod.swap heq)
    have hy_eq : y₀ = x := congrArg (fun p ↦ p.1.1) hpair
    have hδ_swap : δ.swap = γ := congrArg (fun p ↦ p.2.1) hpair
    have hδ_eq : δ = γ.swap := by rw [← Prod.swap_swap δ, hδ_swap]
    exact Prod.ext (Subtype.ext (congrArg Prod.swap hy_eq)) (Subtype.ext hδ_eq)

/-- Homeomorphism `Ω.Dom ≃ₜ Ω.swap.Dom` induced by coordinate swap. -/
@[expose] def swapDom {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)}
    (Ω : TreeProdFundDom X Y Λ) : Ω.Dom ≃ₜ Ω.swap.Dom where
  toFun x := ⟨x.val.swap, Set.mem_image_of_mem _ x.mem⟩
  invFun y := ⟨y.val.swap, by rcases y.mem with ⟨x, hx, hxy⟩; simpa [← hxy] using hx⟩
  left_inv x := Dom.ext (Prod.swap_swap x.val)
  right_inv y := Dom.ext (Prod.swap_swap y.val)
  continuous_toFun := continuous_induced_rng.mpr (continuous_swap.comp (continuous_domVal Ω))
  continuous_invFun := continuous_induced_rng.mpr (continuous_swap.comp (continuous_domVal Ω.swap))

/-- Underlying value of `Ω.swapDom x` is `x.val.swap`. -/
@[simp] lemma swapDom_val {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)}
    (Ω : TreeProdFundDom X Y Λ) (x : Ω.Dom) : (Ω.swapDom x).val = x.val.swap := rfl

private lemma swapDom_action_and_cocycle {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)}
    (Ω : TreeProdFundDom X Y Λ) (g : AltTreeGroup X × AltTreeGroup Y) (x : Ω.Dom) :
    Ω.swapDom (g • x) = g.swap • Ω.swapDom x ∧
      swapLatticeEquiv Λ (Ω.cocycle g x) = Ω.swap.cocycle g.swap (Ω.swapDom x) := by
  have hswap : g.swap * (Ω.swapDom x).val =
      (Ω.swapDom (g • x)).val * (swapLatticeEquiv Λ (Ω.cocycle g x)).1 := by
    simpa [Ω.smul_def, swapLatticeEquiv] using congrArg Prod.swap (Ω.fundAction_mul_cocycle g x)
  exact Ω.swap.eq_fundAction_and_cocycle hswap

/-- Equivariance of `Ω.swapDom` with respect to coordinate swap on
`AltTreeGroup X × AltTreeGroup Y`. -/
lemma swapDom_smul {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)}
    (Ω : TreeProdFundDom X Y Λ) (g : AltTreeGroup X × AltTreeGroup Y) (x : Ω.Dom) :
    Ω.swapDom (g • x) = g.swap • Ω.swapDom x :=
  (Ω.swapDom_action_and_cocycle g x).1

/-- Cocycle compatibility under `Ω.swapDom`. -/
lemma swapDom_cocycle {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)}
    (Ω : TreeProdFundDom X Y Λ) (g : AltTreeGroup X × AltTreeGroup Y) (x : Ω.Dom) :
    Ω.swap.cocycle g.swap (Ω.swapDom x) = swapLatticeEquiv Λ (Ω.cocycle g x) :=
  (Ω.swapDom_action_and_cocycle g x).2.symm

/-- `Ω.swapDom` is measure-preserving between `(Ω.Dom, Ω.quotMeasure)` and
`(Ω.swap.Dom, Ω.swap.quotMeasure)`. -/
lemma measurePreserving_swapDom {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)}
    (Ω : TreeProdFundDom X Y Λ) :
    MeasurePreserving Ω.swapDom Ω.quotMeasure Ω.swap.quotMeasure := by
  have _ := sigmaFinite_treeProdHaar X Y
  have hhaar_swap :
      (treeProdHaar X Y).map (Prod.swap : AltTreeGroup X × AltTreeGroup Y →
          AltTreeGroup Y × AltTreeGroup X) = treeProdHaar Y X := by
    dsimp only [treeProdHaar]; exact Measure.measurePreserving_swap.map_eq
  have hcarrier_eq : treeProdHaar Y X Ω.swap.carrier = treeProdHaar X Y Ω.carrier := by
    have himg : Prod.swap ⁻¹' Ω.swap.carrier = Ω.carrier := by
      ext g; simp only [mem_preimage, swap, mem_image]
      exact ⟨fun ⟨x, hx, hgx⟩ ↦ by rw [← Prod.swap_swap g, ← hgx, Prod.swap_swap]; exact hx,
        fun hg ↦ ⟨g, hg, rfl⟩⟩
    rw [← hhaar_swap, Measure.map_apply continuous_swap.measurable Ω.swap.isOpen.measurableSet,
      himg]
  refine ⟨Ω.swapDom.continuous.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply Ω.swapDom.continuous.measurable hA,
    Ω.quotMeasure_apply (Ω.swapDom.continuous.measurable hA), Ω.swap.quotMeasure_apply hA,
    hcarrier_eq]
  congr 1
  have himg_eq : Prod.swap ⁻¹' (Dom.val '' A) = Dom.val '' (Ω.swapDom ⁻¹' A) := by
    ext g; simp only [mem_preimage, mem_image]
    constructor
    · rintro ⟨y, hyA, hy⟩
      refine ⟨Ω.swapDom.symm y, by simpa using hyA, ?_⟩
      change y.val.swap = g; simpa [Prod.swap_swap] using congrArg Prod.swap hy
    · rintro ⟨x, hx, rfl⟩; exact ⟨Ω.swapDom x, hx, rfl⟩
  rw [← hhaar_swap, Measure.map_apply continuous_swap.measurable
    ((isOpenEmbedding_domVal Ω.swap).measurableEmbedding.measurableSet_image.mpr hA), himg_eq]

end SwapSymmetry

end TreeProdFundDom

/-! ### 3. Existence of Compact Open Fundamental Domains -/

section Existence

variable {X : Type u} {Y : Type v} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

private lemma exists_ballStab_pair_sub {W : Set (AltTreeGroup X × AltTreeGroup Y)}
    (hW : W ∈ 𝓝 (1 : AltTreeGroup X × AltTreeGroup Y)) :
    ∃ r : ℕ, ((AltTreeGroup.ballStab X r : Set (AltTreeGroup X)) ×ˢ
      (AltTreeGroup.ballStab Y r : Set (AltTreeGroup Y))) ⊆ W := by
  rw [show (1 : AltTreeGroup X × AltTreeGroup Y) = (1, 1) from rfl, nhds_prod_eq,
    Filter.mem_prod_iff] at hW
  obtain ⟨W₁, hW₁, W₂, hW₂, hsub⟩ := hW
  obtain ⟨r₁, hr₁⟩ := (AltTreeGroup.mem_nhds_one_iff W₁).mp hW₁
  obtain ⟨r₂, hr₂⟩ := (AltTreeGroup.mem_nhds_one_iff W₂).mp hW₂
  exact ⟨max r₁ r₂, fun ⟨_, _⟩ ⟨hg₁, hg₂⟩ ↦ hsub
    ⟨hr₁ (AltTreeGroup.ballStab_antitone (le_max_left r₁ r₂) hg₁),
      hr₂ (AltTreeGroup.ballStab_antitone (le_max_right r₁ r₂) hg₂)⟩⟩

private lemma exists_ballStab_disjoint_lattice
    (Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)) [DiscreteTopology Λ] :
    ∃ r : ℕ, ((AltTreeGroup.ballStab X r).prod (AltTreeGroup.ballStab Y r)) ⊓ Λ = ⊥ := by
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp (isOpen_discrete ({(1 : Λ)}))
  have h1W : (1 : AltTreeGroup X × AltTreeGroup Y) ∈ W := by
    have hmem : (1 : Λ) ∈ (Subtype.val : ↥Λ → AltTreeGroup X × AltTreeGroup Y) ⁻¹' W := by
      simp [hW_eq]
    exact hmem
  obtain ⟨r, hr⟩ := exists_ballStab_pair_sub (X := X) (Y := Y) (hW_open.mem_nhds h1W)
  refine ⟨r, eq_bot_iff.mpr fun γ ⟨hγU, hγΛ⟩ ↦ ?_⟩
  have hmem : (⟨γ, hγΛ⟩ : Λ) ∈ ({(1 : Λ)} : Set Λ) := by rw [← hW_eq]; exact hr hγU
  exact congrArg Subtype.val (Set.mem_singleton_iff.mp hmem)

private lemma isClosed_lattice_of_discrete
    (Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)) [DiscreteTopology Λ] :
    IsClosed (Λ : Set (AltTreeGroup X × AltTreeGroup Y)) := by
  obtain ⟨r, hinf⟩ := exists_ballStab_disjoint_lattice (X := X) (Y := Y) Λ
  rw [inf_comm] at hinf
  exact isClosed_of_inf_open_eq_bot
    ((AltTreeGroup.isOpen_ballStab r).prod (AltTreeGroup.isOpen_ballStab r)) hinf

private lemma isClosed_mul_lattice
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} [DiscreteTopology Λ]
    {A : Set (AltTreeGroup X × AltTreeGroup Y)} (hA : IsCompact A) :
    IsClosed (⋃ γ : Λ, (· * γ.1) '' A) := by
  have hΛ_closed := isClosed_lattice_of_discrete Λ
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro g hg
  have hsub : A ×ˢ {g} ⊆ (fun p : (AltTreeGroup X × AltTreeGroup Y) ×
      (AltTreeGroup X × AltTreeGroup Y) ↦ p.1⁻¹ * p.2) ⁻¹'
      (Λ : Set (AltTreeGroup X × AltTreeGroup Y))ᶜ := by
    rintro ⟨a, g'⟩ ⟨ha, hg'⟩ hmem
    rw [Set.mem_singleton_iff] at hg'; subst hg'
    exact hg (mem_iUnion.mpr ⟨⟨a⁻¹ * g', hmem⟩, a, ha, by simp⟩)
  obtain ⟨U, V, _, hV_open, hAU, hgV, hUV⟩ := generalized_tube_lemma hA isCompact_singleton
    (hΛ_closed.isOpen_compl.preimage (continuous_fst.inv.mul continuous_snd)) hsub
  refine Filter.mem_of_superset (hV_open.mem_nhds (hgV rfl)) fun v hv hmem ↦ ?_
  rcases mem_iUnion.mp hmem with ⟨γ, a, ha, rfl⟩
  have hnot := hUV (Set.mk_mem_prod (hAU ha) hv)
  change a⁻¹ * (a * γ.1) ∉ Λ at hnot; rw [inv_mul_cancel_left] at hnot; exact hnot γ.2

/-- Existence of a compact open fundamental domain for a discrete subgroup `Λ` given a compact
cover `C` with `C * Λ = G`. -/
theorem exists_treeProdFundDom_of_compact_cover
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} [DiscreteTopology Λ]
    {C : Set (AltTreeGroup X × AltTreeGroup Y)} (hC : IsCompact C)
    (hcov : ∀ g : AltTreeGroup X × AltTreeGroup Y, ∃ c ∈ C, ∃ γ ∈ Λ, g = c * γ) :
    Nonempty (TreeProdFundDom X Y Λ) := by
  classical
  let G := AltTreeGroup X × AltTreeGroup Y
  obtain ⟨r₀, hr₀_disj⟩ := exists_ballStab_disjoint_lattice (X := X) (Y := Y) Λ
  let K₀ : Set G := (AltTreeGroup.ballStab X r₀ : Set _) ×ˢ (AltTreeGroup.ballStab Y r₀ : Set _)
  have hK₀_nhds : K₀ ∈ 𝓝 (1 : G) :=
    ((AltTreeGroup.isOpen_ballStab r₀).prod (AltTreeGroup.isOpen_ballStab r₀)).mem_nhds
      ⟨(AltTreeGroup.ballStab X r₀).one_mem, (AltTreeGroup.ballStab Y r₀).one_mem⟩
  have hex_nhd : ∀ g : G, ∃ U : Set G, IsOpen U ∧ IsCompact U ∧ g ∈ U ∧
      ∀ x ∈ U, ∀ y ∈ U, x⁻¹ * y ∈ Λ → x = y := fun g ↦ by
    have hconj_nhds : (fun h : G ↦ g⁻¹ * h * g) ⁻¹' K₀ ∈ 𝓝 (1 : G) := by
      refine ((continuous_const_mul g⁻¹).mul continuous_const).continuousAt.preimage_mem_nhds ?_
      have h1 : g⁻¹ * (1 : G) * g = 1 := by simp
      change K₀ ∈ 𝓝 (g⁻¹ * 1 * g)
      rwa [h1]
    obtain ⟨r, hr⟩ := exists_ballStab_pair_sub (X := X) (Y := Y) hconj_nhds
    let K : Subgroup G := (AltTreeGroup.ballStab X r).prod (AltTreeGroup.ballStab Y r)
    refine ⟨(· * g) '' (K : Set G),
      (Homeomorph.mulRight g).isOpenMap _
        ((AltTreeGroup.isOpen_ballStab r).prod (AltTreeGroup.isOpen_ballStab r)),
      ((AltTreeGroup.isCompact_ballStab r).prod (AltTreeGroup.isCompact_ballStab r)).image
        (continuous_mul_const g),
      ⟨1, K.one_mem, one_mul g⟩, ?_⟩
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hlam
    have hmemK₀ : (u₁ * g)⁻¹ * (u₂ * g) ∈ K₀ := by
      have heq : (u₁ * g)⁻¹ * (u₂ * g) = g⁻¹ * (u₁⁻¹ * u₂) * g := by group
      rw [heq]; exact hr (K.mul_mem (K.inv_mem hu₁) hu₂)
    exact inv_mul_eq_one.mp ((eq_bot_iff.mp hr₀_disj) ⟨hmemK₀, hlam⟩)
  choose S hS_open hS_comp hS_mem hS_inj using hex_nhd
  obtain ⟨t, ht_cov⟩ := hC.elim_finite_subcover S hS_open fun g _ ↦ mem_iUnion.mpr ⟨g, hS_mem g⟩
  let n := t.card; let e : t ≃ Fin n := t.equivFin
  let T : Fin n → Set G := fun i ↦ S (e.symm i).1
  have hC_sub : C ⊆ ⋃ i : Fin n, T i := fun g hg ↦ by
    obtain ⟨a, hat, hga⟩ := mem_iUnion₂.mp (ht_cov hg)
    exact mem_iUnion.mpr ⟨e ⟨a, hat⟩, by simpa [T] using hga⟩
  let V : Fin n → Set G := fun k ↦ T k \ ⋃ j : Fin n, ⋃ (_ : j < k), ⋃ γ : Λ, (· * γ.1) '' T j
  refine ⟨⟨⋃ k : Fin n, V k,
    isOpen_iUnion fun k ↦ (hS_open _).sdiff
      (isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦
        isClosed_mul_lattice (hS_comp _)),
    isCompact_iUnion fun k ↦ (hS_comp _).diff (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦
      isOpen_iUnion fun γ ↦ (Homeomorph.mulRight γ.1).isOpenMap _ (hS_open _)),
    fun g ↦ ?_⟩⟩
  have hex_k : ∃ k : Fin n, ∃ x ∈ T k, ∃ γ ∈ Λ, g = x * γ := by
    obtain ⟨c, hcC, γ, hγΛ, rfl⟩ := hcov g
    obtain ⟨k, hck⟩ := mem_iUnion.mp (hC_sub hcC); exact ⟨k, c, hck, γ, hγΛ, rfl⟩
  let P : ℕ → Prop := fun m ↦ ∃ (hm : m < n), ∃ x ∈ T ⟨m, hm⟩, ∃ γ ∈ Λ, g = x * γ
  have hP : ∃ m, P m := let ⟨k, hk⟩ := hex_k; ⟨k.1, k.2, hk⟩
  obtain ⟨hk₀_lt, x₀, hx₀T, γ₀, hγ₀Λ, hg_eq⟩ := Nat.find_spec hP
  let k : Fin n := ⟨Nat.find hP, hk₀_lt⟩
  have hx₀V : x₀ ∈ V k := ⟨hx₀T, fun hmem ↦ by
    rcases mem_iUnion.mp hmem with ⟨j, hmem'⟩
    rcases mem_iUnion.mp hmem' with ⟨hjk, hmem''⟩
    rcases mem_iUnion.mp hmem'' with ⟨δ, y, hyT, hxy⟩
    dsimp only at hxy
    refine Nat.find_min hP (show j.1 < Nat.find hP from hjk)
      ⟨j.2, y, hyT, δ.1 * γ₀, Λ.mul_mem δ.2 hγ₀Λ, ?_⟩
    rw [← mul_assoc, hxy, hg_eq]⟩
  refine ⟨(⟨x₀, mem_iUnion.mpr ⟨k, hx₀V⟩⟩, ⟨γ₀, hγ₀Λ⟩), hg_eq, ?_⟩
  rintro ⟨⟨x₁, hx₁⟩, ⟨γ₁, hγ₁Λ⟩⟩ heq
  obtain ⟨i, hx₁V⟩ := mem_iUnion.mp hx₁
  have hnot_lt : ∀ {a b : Fin n} {xa xb : G} {γa γb : Λ}, a < b → xa ∈ T a →
      xb ∈ V b → xa * γa.1 = xb * γb.1 → False := by
    rintro a b xa xb γa γb hlt hxa ⟨_, hxb⟩ heq_ab
    apply hxb; refine mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨hlt, mem_iUnion.mpr ⟨⟨γa.1 * (γb.1)⁻¹,
      Λ.mul_mem γa.2 (Λ.inv_mem γb.2)⟩, xa, hxa, ?_⟩⟩⟩
    calc xa * (γa.1 * (γb.1)⁻¹) = (xa * γa.1) * (γb.1)⁻¹ := (mul_assoc _ _ _).symm
      _ = (xb * γb.1) * (γb.1)⁻¹ := by rw [heq_ab]
      _ = xb := mul_inv_cancel_right xb γb.1
  have hgx_eq : x₁ * γ₁ = x₀ * γ₀ := by
    have h1 : g = x₁ * γ₁ := heq
    exact h1.symm.trans hg_eq
  have hx_eq : x₁ = x₀ := by
    rcases lt_trichotomy i k with hlt | rfl | hgt
    · exact False.elim (hnot_lt hlt hx₁V.1 hx₀V (γa := ⟨γ₁, hγ₁Λ⟩) (γb := ⟨γ₀, hγ₀Λ⟩) hgx_eq)
    · refine hS_inj _ x₁ hx₁V.1 x₀ hx₀V.1 ?_
      have heq_inv : x₁⁻¹ * x₀ = γ₁ * γ₀⁻¹ := by
        calc x₁⁻¹ * x₀ = x₁⁻¹ * (x₀ * γ₀) * γ₀⁻¹ := by group
          _ = x₁⁻¹ * (x₁ * γ₁) * γ₀⁻¹ := by rw [← hgx_eq]
          _ = γ₁ * γ₀⁻¹ := by group
      rw [heq_inv]; exact Λ.mul_mem hγ₁Λ (Λ.inv_mem hγ₀Λ)
    · exact False.elim (hnot_lt hgt hx₀V.1 hx₁V (γa := ⟨γ₀, hγ₀Λ⟩) (γb := ⟨γ₁, hγ₁Λ⟩) hgx_eq.symm)
  have hγ_eq : γ₁ = γ₀ := by
    rw [hx_eq] at hgx_eq
    exact mul_left_cancel hgx_eq
  exact Prod.ext (Subtype.ext hx_eq) (Subtype.ext hγ_eq)

/-- Every discrete cocompact subgroup `Λ ≤ AltTreeGroup X × AltTreeGroup Y` admits a compact
open fundamental domain. -/
theorem exists_treeProdFundDom
    (Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)) [DiscreteTopology Λ]
    [CompactSpace ((AltTreeGroup X × AltTreeGroup Y) ⧸ Λ)] :
    Nonempty (TreeProdFundDom X Y Λ) := by
  let G := AltTreeGroup X × AltTreeGroup Y
  let π : G → G ⧸ Λ := QuotientGroup.mk
  have hπ_open : IsOpenMap π := (QuotientGroup.isOpenQuotientMap_mk (N := Λ)).isOpenMap
  let U : G → Set G := fun g ↦ (g * ·) '' (treeProdK X Y : Set G)
  have hcov_Q : (⋃ g : G, π '' U g) = Set.univ := by
    ext q; simp only [mem_iUnion, mem_image, mem_univ, iff_true]
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨g, g, ⟨1, (treeProdK X Y).one_mem, mul_one g⟩, rfl⟩
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover (fun g ↦ π '' U g)
    (fun g ↦ hπ_open _ ((Homeomorph.mulLeft g).isOpenMap _ (isOpen_treeProdK X Y)))
    (hcov_Q ▸ subset_rfl)
  refine exists_treeProdFundDom_of_compact_cover
    (t.isCompact_biUnion fun g _ ↦ (isCompact_treeProdK X Y).image (continuous_const_mul g))
    fun g ↦ ?_
  obtain ⟨i, hi, c, hcU, hcg⟩ := mem_iUnion₂.mp (ht_cov (mem_univ (π g)))
  exact ⟨c, mem_biUnion hi hcU, c⁻¹ * g, QuotientGroup.eq.mp hcg, by simp⟩

end Existence

/-! ### 4. Injectivity of Dense Projections and Factor / Moore Ergodicity -/

section ProjectionsAndErgodicity

variable {X : Type u} {Y : Type v} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

private lemma fst_ne_one_of_discrete_dense (hY : 3 ≤ Fintype.card Y)
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} [DiscreteTopology Λ]
    (hproj₂ : (Λ.map (MonoidHom.snd _ _)).topologicalClosure = ⊤)
    {γ : AltTreeGroup X × AltTreeGroup Y} (hγΛ : γ ∈ Λ) (hγ : γ ≠ 1) : γ.1 ≠ 1 := by
  let L₂ : Subgroup (AltTreeGroup Y) :=
    { carrier := {g₂ | ((1 : AltTreeGroup X), g₂) ∈ Λ}
      one_mem' := Λ.one_mem
      mul_mem' := fun {a b} ha hb ↦ by
        change ((1 : AltTreeGroup X), a * b) ∈ Λ
        have h : (((1 : AltTreeGroup X), a * b) : AltTreeGroup X × AltTreeGroup Y) =
            (1, a) * (1, b) := by ext <;> simp
        rw [h]; exact Λ.mul_mem ha hb
      inv_mem' := fun {a} ha ↦ by
        change ((1 : AltTreeGroup X), a⁻¹) ∈ Λ
        have h : (((1 : AltTreeGroup X), a⁻¹) : AltTreeGroup X × AltTreeGroup Y) = (1, a)⁻¹ := by
          ext <;> simp
        rw [h]; exact Λ.inv_mem ha }
  obtain ⟨r, hr_disj⟩ := exists_ballStab_disjoint_lattice (X := X) (Y := Y) Λ
  have hinf : L₂ ⊓ AltTreeGroup.ballStab Y r = ⊥ := eq_bot_iff.mpr fun g₂ ⟨hg₂L, hg₂B⟩ ↦ by
    have hmem : ((1 : AltTreeGroup X), g₂) ∈
        ((AltTreeGroup.ballStab X r).prod (AltTreeGroup.ballStab Y r)) ⊓ Λ :=
      ⟨⟨(AltTreeGroup.ballStab X r).one_mem, hg₂B⟩, hg₂L⟩
    rw [hr_disj] at hmem; exact congrArg Prod.snd hmem
  have hL₂_closed : IsClosed (L₂ : Set (AltTreeGroup Y)) :=
    isClosed_of_inf_open_eq_bot (AltTreeGroup.isOpen_ballStab r) hinf
  have hL₂_norm_cl : L₂.topologicalClosure.Normal :=
    normal_topologicalClosure_of_dense hproj₂ fun n hn h hh ↦ by
      rcases hh with ⟨δ, hδΛ, rfl⟩
      change ((1 : AltTreeGroup X), δ.2 * n * δ.2⁻¹) ∈ Λ
      have hconj : δ * ((1 : AltTreeGroup X), n) * δ⁻¹ = (1, δ.2 * n * δ.2⁻¹) := by ext <;> simp
      rw [← hconj]; exact Λ.mul_mem (Λ.mul_mem hδΛ hn) (Λ.inv_mem hδΛ)
  have hL₂_norm : L₂.Normal := by
    have hcl : L₂.topologicalClosure = L₂ := by
      ext g; change g ∈ closure (L₂ : Set (AltTreeGroup Y)) ↔ g ∈ L₂
      rw [hL₂_closed.closure_eq]; rfl
    rwa [hcl] at hL₂_norm_cl
  have hL₂_bot : L₂ = ⊥ := by
    refine (AltTreeGroup.isTopologicallySimple hY hL₂_closed hL₂_norm).resolve_right fun htop ↦ ?_
    have hball_bot : AltTreeGroup.ballStab Y r = ⊥ := by
      rw [← inf_eq_left.mpr (htop ▸ le_top : AltTreeGroup.ballStab Y r ≤ L₂), inf_comm, hinf]
    obtain ⟨y₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card Y)
    let u : FreeGroup Y := (FreeGroup.of y₀) ^ (r + 1)
    have hu_norm : FreeGroup.norm u = r + 1 := AltTreeGroup.norm_of_pow y₀ (r + 1)
    have hu_ne : u ≠ 1 := fun h ↦ by rw [h, FreeGroup.norm_one] at hu_norm; omega
    let c₀ := parentColor u hu_ne; let S : Finset (Y × Bool) := Finset.univ.erase c₀
    have hS_card : 3 ≤ S.card := by
      have h6 : 6 ≤ Fintype.card (Y × Bool) := by rw [Fintype.card_prod, Fintype.card_bool]; omega
      rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ]; omega
    obtain ⟨a, haS, b, hbS, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hS2 : (S \ {a, b}).Nonempty := by
      rw [← Finset.card_pos]
      have hle : (S ∩ {a, b}).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
      have hsub := Finset.card_sdiff_add_card_inter S {a, b}; omega
    obtain ⟨c, hc⟩ := hS2
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    let τ : Equiv.Perm (Y × Bool) := threeCycle a b c
    have hτ : τ ∈ alternatingGroup (Y × Bool) := threeCycle_mem_alt hab (Ne.symm hc.2.2)
    have hfix : τ c₀ = c₀ := threeCycle_apply_of_ne (Finset.mem_erase.mp haS).1.symm
      (Finset.mem_erase.mp hbS).1.symm (Finset.mem_erase.mp hc.1).1.symm
    have hg_mem : AltTreeGroup.branchShift u hu_ne τ hτ hfix ∈ AltTreeGroup.ballStab Y r := by
      refine AltTreeGroup.ballStab_antitone (Nat.le_succ r) ?_
      rw [Nat.succ_eq_add_one, ← hu_norm]
      exact AltTreeGroup.branchShift_mem_ballStab hu_ne hτ hfix
    rw [hball_bot] at hg_mem
    have hloc := congrArg (fun k : AltTreeGroup Y ↦ AltTreeGroup.locPerm k u) hg_mem
    rw [AltTreeGroup.locPerm_branchShift, AltTreeGroup.locPerm_one] at hloc
    simp only [inBranch_self (adj_parent hu_ne).symm, ↓reduceIte] at hloc
    have hτa := congrArg (fun σ : Equiv.Perm (Y × Bool) ↦ σ a) hloc
    rw [Equiv.Perm.one_apply, threeCycle_apply_fst hab (Ne.symm hc.2.1)] at hτa; exact hab hτa.symm
  intro hγ1; apply hγ
  have hmemL : γ.2 ∈ L₂ := by
    change ((1 : AltTreeGroup X), γ.2) ∈ Λ
    rwa [show ((1 : AltTreeGroup X), γ.2) = γ from Prod.ext hγ1.symm rfl]
  rw [hL₂_bot] at hmemL; exact Prod.ext hγ1 hmemL

/-- For a discrete subgroup `Λ ≤ AltTreeGroup X × AltTreeGroup Y` (`3 ≤ |X|`, `3 ≤ |Y|`) with
dense coordinate projections, every nontrivial `γ ∈ Λ` has nontrivial projections on both factors.
-/
theorem proj_ne_one_of_discrete_dense (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y)
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} [DiscreteTopology Λ]
    (hproj₁ : (Λ.map (MonoidHom.fst _ _)).topologicalClosure = ⊤)
    (hproj₂ : (Λ.map (MonoidHom.snd _ _)).topologicalClosure = ⊤)
    {γ : AltTreeGroup X × AltTreeGroup Y} (hγΛ : γ ∈ Λ) (hγ : γ ≠ 1) :
    γ.1 ≠ 1 ∧ γ.2 ≠ 1 := by
  refine ⟨fst_ne_one_of_discrete_dense hY hproj₂ hγΛ hγ, ?_⟩
  let e : Λ ≃ₜ TreeProdFundDom.swapLattice Λ :=
    { toFun := fun δ ↦ ⟨δ.1.swap, TreeProdFundDom.mem_swapLattice_iff.mpr (by simp [δ.2])⟩
      invFun := fun δ ↦ ⟨δ.1.swap, TreeProdFundDom.mem_swapLattice_iff.mp δ.2⟩
      left_inv := fun δ ↦ Subtype.ext (Prod.swap_swap δ.1)
      right_inv := fun δ ↦ Subtype.ext (Prod.swap_swap δ.1)
      continuous_toFun := continuous_induced_rng.mpr (continuous_swap.comp continuous_subtype_val)
      continuous_invFun := continuous_induced_rng.mpr
        (continuous_swap.comp continuous_subtype_val) }
  have _ : DiscreteTopology (TreeProdFundDom.swapLattice Λ) := e.discreteTopology
  have hproj_swap :
      ((TreeProdFundDom.swapLattice Λ).map (MonoidHom.snd _ _)).topologicalClosure = ⊤ := by
    have hmap : (TreeProdFundDom.swapLattice Λ).map (MonoidHom.snd _ _) =
        Λ.map (MonoidHom.fst _ _) := by
      ext g₁; simp only [Subgroup.mem_map, MonoidHom.coe_snd, MonoidHom.coe_fst,
        TreeProdFundDom.mem_swapLattice_iff]
      exact ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ.swap, hδ, h⟩,
        fun ⟨δ, hδ, h⟩ ↦ ⟨δ.swap, Prod.swap_swap δ ▸ hδ, h⟩⟩
    rwa [hmap]
  exact fst_ne_one_of_discrete_dense hX hproj_swap
    (TreeProdFundDom.mem_swapLattice_iff.mpr (Prod.swap_swap γ ▸ hγΛ))
    (fun h ↦ hγ (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))

private lemma ae_empty_or_univ_of_right_dense_invariant {Z : Type*} [Fintype Z] [DecidableEq Z]
    (hZ : 3 ≤ Fintype.card Z) {D : Subgroup (AltTreeGroup Z)}
    (hdense : D.topologicalClosure = ⊤) {S : Set (AltTreeGroup Z)} (hS_meas : MeasurableSet S)
    (hS_inv : ∀ d ∈ D, (· * d) ⁻¹' S =ᵐ[AltTreeGroup.altHaar (X := Z)] S) :
    S =ᵐ[AltTreeGroup.altHaar (X := Z)] (∅ : Set (AltTreeGroup Z)) ∨
      S =ᵐ[AltTreeGroup.altHaar (X := Z)] Set.univ := by
  have _ := AltTreeGroup.isMulRightInvariant_altHaar hZ
  let μ := AltTreeGroup.altHaar (X := Z)
  let K₀ : Set (AltTreeGroup Z) := (AltTreeGroup.ballStab Z 0 : Set (AltTreeGroup Z))
  have hall_inv : ∀ h : AltTreeGroup Z, (· * h) ⁻¹' S =ᵐ[μ] S := fun h ↦ by
    have hloc : ∀ C : Set (AltTreeGroup Z), IsCompact C →
        μ (symmDiff ((· * h) ⁻¹' S) S ∩ C) = 0 := fun C hC_comp ↦ by
      let W : Set (AltTreeGroup Z) :=
        (fun p : AltTreeGroup Z × AltTreeGroup Z ↦ p.1 * p.2) '' (C ×ˢ ((h * ·) '' K₀))
      have hW_comp : IsCompact W :=
        (hC_comp.prod (AltTreeGroup.isCompact_ballStab_zero.image
          (continuous_const_mul h))).image continuous_mul
      let t : Set (AltTreeGroup Z) := S ∩ W
      let f : AltTreeGroup Z → C(AltTreeGroup Z, AltTreeGroup Z) :=
        fun k ↦ ⟨(· * k), continuous_mul_const k⟩
      have htend : Tendsto (fun k ↦ μ (symmDiff (f k ⁻¹' t) (f h ⁻¹' t))) (𝓝 h) (𝓝 0) :=
        tendsto_measure_symmDiff_preimage_nhds_zero
          ((ContinuousMap.continuous_of_continuous_uncurry _
            (continuous_snd.mul continuous_fst)).tendsto h)
          (Filter.Eventually.of_forall fun k ↦ measurePreserving_mul_right μ k)
          (measurePreserving_mul_right μ h)
          (hS_meas.inter hW_comp.measurableSet).nullMeasurableSet
          (ne_top_of_le_ne_top hW_comp.measure_lt_top.ne (measure_mono inter_subset_right))
      have hh_cl : h ∈ closure (D : Set (AltTreeGroup Z)) := by
        rw [← Subgroup.topologicalClosure_coe, hdense, Subgroup.coe_top]; trivial
      have hU_nhds : (h * ·) '' K₀ ∈ 𝓝 h :=
        ((Homeomorph.mulLeft h).isOpenMap _ (AltTreeGroup.isOpen_ballStab 0)).mem_nhds
          ⟨1, (AltTreeGroup.ballStab Z 0).one_mem, mul_one h⟩
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
      rw [zero_add]
      obtain ⟨d, ⟨hd_ball, hdU⟩, hdD⟩ := mem_closure_iff_nhds.mp hh_cl _ (Filter.inter_mem
        (htend.eventually (Iio_mem_nhds (ENNReal.coe_pos.mpr hε))) hU_nhds)
      have hhd_null : μ (symmDiff ((· * d) ⁻¹' S) S) = 0 := by
        rw [symmDiff_def, measure_union_null_iff]; exact MeasureTheory.ae_eq_set.mp (hS_inv d hdD)
      have hsub1 : symmDiff ((· * h) ⁻¹' S) S ∩ C ⊆
          (symmDiff ((· * h) ⁻¹' S) ((· * d) ⁻¹' S) ∩ C) ∪ symmDiff ((· * d) ⁻¹' S) S :=
        fun x ⟨hx, hxC⟩ ↦ (symmDiff_triangle ((· * h) ⁻¹' S) ((· * d) ⁻¹' S) S hx).imp
          (fun hL ↦ ⟨hL, hxC⟩) id
      have hsub2 : symmDiff ((· * h) ⁻¹' S) ((· * d) ⁻¹' S) ∩ C ⊆
          symmDiff (f d ⁻¹' t) (f h ⁻¹' t) := fun x ⟨hx, hxC⟩ ↦ by
        have hxW_h : x * h ∈ W :=
          ⟨(x, h), ⟨hxC, ⟨1, (AltTreeGroup.ballStab Z 0).one_mem, mul_one h⟩⟩, rfl⟩
        have hxW_d : x * d ∈ W := ⟨(x, d), ⟨hxC, hdU⟩, rfl⟩
        rw [symmDiff_comm]; simpa [symmDiff, Set.mem_sdiff, f, t, hxW_h, hxW_d] using hx
      calc μ (symmDiff ((· * h) ⁻¹' S) S ∩ C)
          ≤ μ (symmDiff ((· * h) ⁻¹' S) ((· * d) ⁻¹' S) ∩ C) +
              μ (symmDiff ((· * d) ⁻¹' S) S) := (measure_mono hsub1).trans (measure_union_le _ _)
        _ ≤ μ (symmDiff (f d ⁻¹' t) (f h ⁻¹' t)) + 0 := by rw [hhd_null]; gcongr
        _ ≤ (ε : ℝ≥0∞) := by rw [add_zero]; exact le_of_lt hd_ball
    obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense (AltTreeGroup Z)
    have hcover : (⋃ g ∈ s, (g * ·) '' K₀) = Set.univ := by
      ext x; simp only [mem_iUnion, mem_image, mem_univ, iff_true]
      obtain ⟨g, ⟨k, hk, rfl⟩, hgs⟩ := hs_dense.inter_open_nonempty _
        ((Homeomorph.mulLeft x).isOpenMap _ (AltTreeGroup.isOpen_ballStab 0))
        ⟨x, 1, (AltTreeGroup.ballStab Z 0).one_mem, mul_one x⟩
      exact ⟨x * k, hgs, k⁻¹, (AltTreeGroup.ballStab Z 0).inv_mem hk, by group⟩
    rw [MeasureTheory.ae_eq_set, ← measure_union_null_iff, ← symmDiff_def]
    have hsub : symmDiff ((· * h) ⁻¹' S) S ⊆
        ⋃ g ∈ s, symmDiff ((· * h) ⁻¹' S) S ∩ ((g * ·) '' K₀) := fun x hx ↦ by
      rcases mem_iUnion₂.mp (by rw [hcover]; trivial : x ∈ ⋃ g ∈ s, (g * ·) '' K₀) with
        ⟨g, hgs, hgx⟩
      exact mem_iUnion₂.mpr ⟨g, hgs, hx, hgx⟩
    exact measure_mono_null hsub ((measure_biUnion_null_iff hs_cnt).mpr fun g _ ↦
      hloc _ (AltTreeGroup.isCompact_ballStab_zero.image (continuous_const_mul g)))
  let φ : AltTreeGroup Z → ℝ := S.indicator 1
  have hφ_meas : Measurable φ := measurable_const.indicator hS_meas
  have hmeas_prod : Measurable (Function.uncurry fun x h : AltTreeGroup Z ↦
      ENNReal.ofReal |φ (x * h) - φ x|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((hφ_meas.comp continuous_mul.measurable).sub (hφ_meas.comp measurable_fst)))
  have hzero_int : ∫⁻ h, ∫⁻ x, ENNReal.ofReal |φ (x * h) - φ x| ∂μ ∂μ = 0 := by
    have hinner : ∀ h : AltTreeGroup Z, ∫⁻ x, ENNReal.ofReal |φ (x * h) - φ x| ∂μ = 0 := fun h ↦ by
      refine (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        ((hφ_meas.comp (continuous_mul_const h).measurable).sub hφ_meas)))).mpr ?_
      filter_upwards [hall_inv h] with x hx
      have hiff : x * h ∈ S ↔ x ∈ S := by simpa [mem_preimage] using hx
      by_cases hxS : x ∈ S <;> simp [φ, hxS, hiff]
    simp [hinner]
  obtain ⟨x, hx⟩ := ((lintegral_eq_zero_iff hmeas_prod.lintegral_prod_right).mp
    ((lintegral_lintegral_swap hmeas_prod.aemeasurable).trans hzero_int)).exists
  have hmeas_sub : Measurable (fun y : AltTreeGroup Z ↦ ENNReal.ofReal |φ y - φ x|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hφ_meas.sub measurable_const))
  have hae_y : ∀ᵐ y ∂μ, φ y = φ x := by
    have hmul : ∫⁻ y, ENNReal.ofReal |φ y - φ x| ∂μ = 0 := by
      rw [← (measurePreserving_mul_left μ x).lintegral_comp hmeas_sub]; exact hx
    filter_upwards [(lintegral_eq_zero_iff hmeas_sub).mp hmul] with y hy
    exact sub_eq_zero.mp (abs_eq_zero.mp
      (le_antisymm (ENNReal.ofReal_eq_zero.mp hy) (abs_nonneg _)))
  by_cases hxS : x ∈ S
  · right; filter_upwards [hae_y] with y hy
    have h1 : φ y = 1 := by simpa [φ, hxS] using hy
    have hyS : y ∈ S := by by_contra hnot; simp [φ, hnot] at h1
    simp [hyS]
  · left; filter_upwards [hae_y] with y hy
    have h0 : φ y = 0 := by simpa [φ, hxS] using hy
    have hyS : y ∉ S := fun hmem ↦ by simp [φ, hmem] at h0
    simp [hyS]

/-- **Factor ergodicity**: if `3 ≤ |X|`, `3 ≤ |Y|`, and the first-factor projection of `Λ` is
dense in `AltTreeGroup X`, then `AltTreeGroup Y` acts ergodically on `(Ω.Dom, Ω.quotMeasure)`
via `Ω.factor₂MulAction`. -/
theorem ergodicSMul_factor₂ (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y)
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (Ω : TreeProdFundDom X Y Λ)
    (hproj₁ : (Λ.map (MonoidHom.fst _ _)).topologicalClosure = ⊤) :
    @ErgodicSMul (AltTreeGroup Y) Ω.Dom Ω.factor₂MulAction.toSMul _ Ω.quotMeasure := by
  let _ := Ω.factor₂MulAction; have _ := Ω.continuousSMul_factor₂
  have hsmul_inv := Ω.smulInvariantMeasure_factor₂ hX hY
  refine @ErgodicSMul.mk (AltTreeGroup Y) Ω.Dom Ω.factor₂MulAction.toSMul _ Ω.quotMeasure
    hsmul_inv fun {A} hA hinv ↦ ?_
  have _ : Countable Λ := Ω.countable_lattice
  let μ₁ := AltTreeGroup.altHaar (X := X); let μ₂ := AltTreeGroup.altHaar (X := Y)
  have _ := AltTreeGroup.isMulRightInvariant_altHaar hX
  have _ := AltTreeGroup.isMulRightInvariant_altHaar hY
  have _ := isMulRightInvariant_treeProdHaar hX hY; have _ := sigmaFinite_treeProdHaar X Y
  let G := AltTreeGroup X × AltTreeGroup Y
  let B : Set G := ⋃ lam : Λ, (· * lam.1) '' (TreeProdFundDom.Dom.val '' A)
  have hA_val_meas : MeasurableSet (TreeProdFundDom.Dom.val '' A) :=
    (TreeProdFundDom.isOpenEmbedding_domVal Ω).measurableEmbedding.measurableSet_image.mpr hA
  have hB_meas : MeasurableSet B := MeasurableSet.iUnion fun lam ↦ by
    rw [TreeProdFundDom.mul_right_image_eq_preimage]
    exact (continuous_mul_const _).measurable hA_val_meas
  have hB_inter : B ∩ Ω.carrier = TreeProdFundDom.Dom.val '' A := by
    ext g; simp only [mem_inter_iff, mem_iUnion, mem_image, B]
    constructor
    · rintro ⟨⟨lam, _, ⟨x, hxA, rfl⟩, rfl⟩, hgF⟩
      have hpair := (Ω.unique_decomp (x.val * lam.1)).unique
        (y₁ := (⟨x.val, x.mem⟩, lam)) (y₂ := (⟨x.val * lam.1, hgF⟩, 1)) rfl (by simp)
      have hlam1 : lam = 1 := congrArg Prod.snd hpair
      rw [hlam1]; simp only [OneMemClass.coe_one, mul_one]; exact ⟨x, hxA, rfl⟩
    · rintro ⟨x, hxA, rfl⟩; exact ⟨⟨1, x.val, ⟨x, hxA, rfl⟩, by simp⟩, x.mem⟩
  have hB_right : ∀ lam : Λ, (· * lam.1) ⁻¹' B = B := fun lam ↦ by
    ext g; simp only [mem_preimage, mem_iUnion, mem_image, B]
    constructor
    · rintro ⟨lam', x, hx, heq⟩; refine ⟨lam' * lam⁻¹, x, hx, ?_⟩
      change x * (lam'.1 * (lam.1)⁻¹) = g; rw [← mul_assoc, heq, mul_inv_cancel_right]
    · rintro ⟨lam', x, hx, rfl⟩; refine ⟨lam' * lam, x, hx, ?_⟩
      change x * (lam'.1 * lam.1) = x * lam'.1 * lam.1; rw [mul_assoc]
  have hB_left₂ : ∀ h₂ : AltTreeGroup Y, ((1, h₂) * ·) ⁻¹' B =ᵐ[treeProdHaar X Y] B := fun h₂ ↦ by
    have hpre_F : (((1, h₂) * ·) ⁻¹' B) ∩ Ω.carrier =
        TreeProdFundDom.Dom.val '' ((h₂ • ·) ⁻¹' A) := by
      ext g; simp only [mem_inter_iff, mem_preimage, mem_image]
      constructor
      · rintro ⟨hgB, hgF⟩; let x : Ω.Dom := ⟨g, hgF⟩
        have hdecomp := Ω.fundAction_mul_cocycle (1, h₂) x
        change (1, h₂) * x.val = (h₂ • x).val * (Ω.cocycle (1, h₂) x).1 at hdecomp
        have hmemB : (h₂ • x).val ∈ B := by
          rw [← hB_right (Ω.cocycle (1, h₂) x)]
          change (h₂ • x).val * (Ω.cocycle (1, h₂) x).1 ∈ B
          rw [← hdecomp]; exact hgB
        have hmemA : (h₂ • x).val ∈ TreeProdFundDom.Dom.val '' A := by
          rw [← hB_inter]; exact ⟨hmemB, (h₂ • x).mem⟩
        obtain ⟨y, hyA, hyx⟩ := hmemA
        exact ⟨x, TreeProdFundDom.Dom.ext hyx ▸ hyA, rfl⟩
      · rintro ⟨x, hxA, rfl⟩; refine ⟨?_, x.mem⟩
        rw [Ω.fundAction_mul_cocycle (1, h₂) x]
        have hmemB : (h₂ • x).val ∈ B := by
          have hmem : (h₂ • x).val ∈ TreeProdFundDom.Dom.val '' A := ⟨h₂ • x, hxA, rfl⟩
          rw [← hB_inter] at hmem; exact hmem.1
        exact (Set.ext_iff.mp (hB_right (Ω.cocycle (1, h₂) x)) (h₂ • x).val).mpr hmemB
    have hnull_F : treeProdHaar X Y (symmDiff (((1, h₂) * ·) ⁻¹' B) B ∩ Ω.carrier) = 0 := by
      have heq_set : symmDiff (((1, h₂) * ·) ⁻¹' B) B ∩ Ω.carrier =
          TreeProdFundDom.Dom.val '' (symmDiff ((h₂ • ·) ⁻¹' A) A) := by
        rw [Set.inter_symmDiff_distrib_right, hpre_F, hB_inter]
        ext g; simp only [symmDiff, mem_union, Set.mem_sdiff, mem_image]
        constructor
        · rintro (⟨⟨x, hx, rfl⟩, hnot⟩ | ⟨⟨x, hx, rfl⟩, hnot⟩)
          · exact ⟨x, Or.inl ⟨hx, fun hxA ↦ hnot ⟨x, hxA, rfl⟩⟩, rfl⟩
          · exact ⟨x, Or.inr ⟨hx, fun hxA ↦ hnot ⟨x, hxA, rfl⟩⟩, rfl⟩
        · rintro ⟨x, ⟨h1, h2⟩ | ⟨h1, h2⟩, rfl⟩
          · exact Or.inl ⟨⟨x, h1, rfl⟩, fun ⟨y, hyA, hyx⟩ ↦ h2 (TreeProdFundDom.Dom.ext hyx ▸ hyA)⟩
          · exact Or.inr ⟨⟨x, h1, rfl⟩, fun ⟨y, hyA, hyx⟩ ↦ h2 (TreeProdFundDom.Dom.ext hyx ▸ hyA)⟩
      rw [heq_set]
      have h0 : Ω.quotMeasure (symmDiff ((h₂ • ·) ⁻¹' A) A) = 0 := by
        rw [symmDiff_def, measure_union_null_iff]; exact MeasureTheory.ae_eq_set.mp (hinv h₂)
      rw [Ω.quotMeasure_apply (((continuous_const_smul h₂).measurable hA).symmDiff hA),
        mul_eq_zero] at h0
      exact h0.resolve_left (ENNReal.inv_ne_zero.mpr Ω.haar_carrier_ne_top)
    have hcover : (⋃ lam : Λ, (· * lam.1) '' Ω.carrier) = Set.univ := by
      ext g; simp only [mem_iUnion, mem_image, mem_univ, iff_true]
      obtain ⟨⟨x, lam⟩, rfl, _⟩ := Ω.unique_decomp g; exact ⟨lam, x.1, x.2, rfl⟩
    rw [MeasureTheory.ae_eq_set, ← measure_union_null_iff, ← symmDiff_def]
    have hsd_sub : symmDiff (((1, h₂) * ·) ⁻¹' B) B ⊆
        ⋃ lam : Λ, (· * lam.1) '' (symmDiff (((1, h₂) * ·) ⁻¹' B) B ∩ Ω.carrier) := fun g hg ↦ by
      rcases mem_iUnion.mp (by rw [hcover]; trivial : g ∈ ⋃ lam : Λ, (· * lam.1) '' Ω.carrier)
        with ⟨lam, x, hxF, rfl⟩
      have h1 : (1, h₂) * (x * lam.1) ∈ B ↔ (1, h₂) * x ∈ B := by
        rw [← mul_assoc]; exact Set.ext_iff.mp (hB_right lam) ((1, h₂) * x)
      have h2 : x * lam.1 ∈ B ↔ x ∈ B := Set.ext_iff.mp (hB_right lam) x
      exact mem_iUnion.mpr ⟨lam, x,
        ⟨by simpa [symmDiff, Set.mem_sdiff, mem_preimage, h1, h2] using hg, hxF⟩, rfl⟩
    refine measure_mono_null hsd_sub (measure_iUnion_null fun lam ↦ ?_)
    rw [TreeProdFundDom.mul_right_image_eq_preimage, measure_preimage_mul_right, hnull_F]
  let fB : G → ℝ := B.indicator 1
  have hfB_meas : Measurable fB := measurable_const.indicator hB_meas
  let K₂ : Set (AltTreeGroup Y) := (AltTreeGroup.ballStab Y 0 : Set (AltTreeGroup Y))
  let φ : AltTreeGroup X → ℝ := fun x₁ ↦ ∫ y₂ in K₂, fB (x₁, y₂) ∂μ₂
  have hφ_meas : Measurable φ := by
    have hsm : StronglyMeasurable (Function.uncurry fun x₁ y₂ ↦ fB (x₁, y₂)) :=
      (hfB_meas.comp (measurable_fst.prodMk measurable_snd)).stronglyMeasurable
    exact hsm.integral_prod_right.measurable
  have hfB_eq_φ : fB =ᵐ[treeProdHaar X Y] fun p ↦ φ p.1 := by
    have hzero : ∫⁻ h₂, ∫⁻ p, ENNReal.ofReal |fB ((1, h₂) * p) - fB p|
        ∂(treeProdHaar X Y) ∂μ₂ = 0 := by
      have hinner : ∀ h₂, ∫⁻ p, ENNReal.ofReal |fB ((1, h₂) * p) - fB p|
          ∂(treeProdHaar X Y) = 0 := fun h₂ ↦ by
        refine (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
          (continuous_abs.measurable.comp
            ((hfB_meas.comp (continuous_const_mul (1, h₂)).measurable).sub hfB_meas)))).mpr ?_
        filter_upwards [hB_left₂ h₂] with p hp
        have hiff : ((1, h₂) * p ∈ B) ↔ (p ∈ B) := by simpa [mem_preimage] using hp
        by_cases h : p ∈ B <;> simp [fB, h, hiff]
      simp [hinner]
    have hmeas3 : Measurable (Function.uncurry fun (p : G) (h₂ : AltTreeGroup Y) ↦
        ENNReal.ofReal |fB (p.1, h₂ * p.2) - fB p|) :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        ((hfB_meas.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.mul (measurable_snd.comp measurable_fst)))).sub
          (hfB_meas.comp measurable_fst)))
    obtain hae_p : ∀ᵐ p ∂(treeProdHaar X Y),
        ∫⁻ h₂, ENNReal.ofReal |fB (p.1, h₂ * p.2) - fB p| ∂μ₂ = 0 :=
      (lintegral_eq_zero_iff hmeas3.lintegral_prod_right).mp
        ((lintegral_lintegral_swap hmeas3.aemeasurable).trans hzero)
    filter_upwards [hae_p] with ⟨x₁, x₂⟩ hx
    have hmeas_y₂ : Measurable (fun y₂ : AltTreeGroup Y ↦
        ENNReal.ofReal |fB (x₁, y₂) - fB (x₁, x₂)|) :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        ((hfB_meas.comp (measurable_const.prodMk measurable_id)).sub measurable_const))
    have hmul : ∫⁻ y₂, ENNReal.ofReal |fB (x₁, y₂) - fB (x₁, x₂)| ∂μ₂ = 0 := by
      rw [← (measurePreserving_mul_right μ₂ x₂).lintegral_comp hmeas_y₂]; exact hx
    have hae_y₂ : ∀ᵐ y₂ ∂μ₂, fB (x₁, y₂) = fB (x₁, x₂) := by
      filter_upwards [(lintegral_eq_zero_iff hmeas_y₂).mp hmul] with y₂ hy₂
      exact sub_eq_zero.mp (abs_eq_zero.mp
        (le_antisymm (ENNReal.ofReal_eq_zero.mp hy₂) (abs_nonneg _)))
    calc fB (x₁, x₂) = (μ₂ K₂).toReal * fB (x₁, x₂) := by
          rw [AltTreeGroup.altHaar_ballStab_zero]; simp
      _ = ∫ _ in K₂, fB (x₁, x₂) ∂μ₂ := by rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      _ = ∫ y₂ in K₂, fB (x₁, y₂) ∂μ₂ := (integral_congr_ae (ae_restrict_of_ae hae_y₂)).symm
  let S : Set (AltTreeGroup X) := {x₁ | (1 / 2 : ℝ) < φ x₁}
  have hB_eq_S : B =ᵐ[treeProdHaar X Y] Prod.fst ⁻¹' S := by
    filter_upwards [hfB_eq_φ] with p hp
    simp only [mem_preimage, S, Set.mem_ofPred_eq]
    by_cases h : p ∈ B
    · have h1 : (1 : ℝ) = φ p.1 := by simpa [fB, h] using hp
      exact ⟨fun _ ↦ by linarith, fun _ ↦ h⟩
    · have h0 : (0 : ℝ) = φ p.1 := by simpa [fB, h] using hp
      exact ⟨fun hpB ↦ absurd hpB h, fun hgt ↦ by linarith⟩
  have hS_inv : ∀ d ∈ Λ.map (MonoidHom.fst _ _), (· * d) ⁻¹' S =ᵐ[μ₁] S := by
    rintro _ ⟨γ, hγΛ, rfl⟩
    let lam : Λ := ⟨γ, hγΛ⟩
    have hfB_right : (fun p : G ↦ fB (p * lam.1)) = fB := funext fun p ↦ by
      have hiff : p * lam.1 ∈ B ↔ p ∈ B := Set.ext_iff.mp (hB_right lam) p
      by_cases h : p ∈ B <;> simp [fB, h, hiff]
    have hae_prod : (fun p : G ↦ φ (p.1 * γ.1)) =ᵐ[treeProdHaar X Y] fun p ↦ φ p.1 := by
      have h1 : (fun p : G ↦ fB (p * lam.1)) =ᵐ[treeProdHaar X Y]
          fun p ↦ φ (p.1 * γ.1) :=
        (measurePreserving_mul_right (treeProdHaar X Y) lam.1).quasiMeasurePreserving.ae_eq_comp
          hfB_eq_φ
      rw [hfB_right] at h1; exact h1.symm.trans hfB_eq_φ
    obtain ⟨_, hx₂⟩ := (Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hae_prod)).exists
    filter_upwards [hx₂] with x₁ hx₁
    have hx₁' : φ (x₁ * γ.1) = φ x₁ := hx₁
    simp only [mem_preimage, S, Set.mem_ofPred_eq, MonoidHom.coe_fst, hx₁']
  rw [Filter.eventuallyEmptyOrUniv_iff']
  rcases ae_empty_or_univ_of_right_dense_invariant hX hproj₁
      (measurableSet_lt measurable_const hφ_meas) hS_inv with hS0 | hS1
  · left; rw [MeasureTheory.ae_eq_empty, Ω.quotMeasure_apply hA]
    have hB0 : treeProdHaar X Y B = 0 := MeasureTheory.ae_eq_empty.mp
      (hB_eq_S.trans (Measure.quasiMeasurePreserving_fst.preimage_ae_eq hS0))
    have hsub : TreeProdFundDom.Dom.val '' A ⊆ B := by
      rw [← hB_inter]; exact inter_subset_left
    rw [measure_mono_null hsub hB0, mul_zero]
  · right; rw [MeasureTheory.ae_eq_univ, Ω.quotMeasure_apply hA.compl]
    have hB1 : treeProdHaar X Y Bᶜ = 0 := MeasureTheory.ae_eq_univ.mp
      (hB_eq_S.trans (Measure.quasiMeasurePreserving_fst.preimage_ae_eq hS1))
    have hsub : TreeProdFundDom.Dom.val '' Aᶜ ⊆ Bᶜ := by
      rintro _ ⟨x, hxAc, rfl⟩ hxB
      have hmem : x.val ∈ TreeProdFundDom.Dom.val '' A := by
        rw [← hB_inter]; exact ⟨hxB, x.mem⟩
      rcases hmem with ⟨y, hyA, hyx⟩
      exact hxAc (TreeProdFundDom.Dom.ext hyx ▸ hyA)
    rw [measure_mono_null hsub hB1, mul_zero]

/-- **Moore ergodicity on factor 2**: every non-precompact subgroup `H ≤ AltTreeGroup Y` acts
ergodically on `(Ω.Dom, Ω.quotMeasure)` via `Ω.factor₂MulAction`. -/
theorem ergodicSMul_noncompact_factor₂ (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y)
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (Ω : TreeProdFundDom X Y Λ)
    (hproj₁ : (Λ.map (MonoidHom.fst _ _)).topologicalClosure = ⊤)
    {H : Subgroup (AltTreeGroup Y)}
    (hH : ∀ K : Set (AltTreeGroup Y), IsCompact K → ¬ (H : Set (AltTreeGroup Y)) ⊆ K) :
    @ErgodicSMul H Ω.Dom
      (@MulAction.compHom (AltTreeGroup Y) H Ω.Dom _ Ω.factor₂MulAction _ H.subtype).toSMul _
      Ω.quotMeasure := by
  let _ := Ω.factor₂MulAction; have _ := Ω.continuousSMul_factor₂
  have _ := Ω.smulInvariantMeasure_factor₂ hX hY; have _ := ergodicSMul_factor₂ hX hY Ω hproj₁
  have hsc := MeasureTheory.isJointlyContinuous_koopmanRep (AltTreeGroup Y) Ω.quotMeasure ℂ ℂ
  exact (ContRepresentation.HasHoweMooreProperty.hasC0MatrixCoeffs_koopmanMeanZeroRep
    Ω.quotMeasure (AltTreeGroup.hasHoweMooreProperty.{max u v} hY) hsc).ergodicSMul_subgroup hH

end ProjectionsAndErgodicity

end PaperLib.GroupTheory.Geometric
