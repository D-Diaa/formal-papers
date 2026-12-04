/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.ModelTheory.Fraisse.AmalgamationLimit.FraisseAgeUltrahomogeneous
public import PaperLib.ModelTheory.Fraisse.KPT
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic

import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
import PaperLib.Dynamics.Minimal.Universal
import PaperLib.GroupTheory.Amenable.CompactFixedPoint
import PaperLib.GroupTheory.Amenable.PestovOrder
import PaperLib.ModelTheory.LinearOrder.StrictOrder
import PaperLib.ModelTheory.Encoding.LogicAction.OrbitPolish
import PaperLib.ModelTheory.Encoding.LogicAction.StructureSpace
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Hom.Basic
import Mathlib.Order.RelClasses
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Topology.Basic
import Mathlib.Topology.Compactness.Compact
import TauCeti.Topology.Algebra.Group.Perm
import TauCeti.Topology.Algebra.Nonarchimedean.Lattice

/-!
# Kechris–Pestov–Todorčević Correspondence, Nonarchimedean `Aut(M)`, and `Aut(ℚ, <)`

This module develops the Kechris–Pestov–Todorčević (2005) correspondence under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Compact Fixed-Point Property and Nonarchimedean `Aut(M)`:** We bridge
   `HasCompactFixedPointProperty` to `TauCeti.IsExtremelyAmenable`, prove `NonarchimedeanGroup` for
   `M ≃[L] M`, establish `autFraisseLimit_polishNonarchimedean_closed` (Hausdorff topological group,
   nonarchimedean, Polish, closed subgroup of `_root_.Equiv.Perm M`, clopen `fixingSubgroup` basis
   at `1`, and transitivity on age copies), and show the closure of any `G ≤ Equiv.Perm V` equals
   the automorphism group of `subgroupOrbitStructure G`.
2. **Derived Rigidity and Full KPT Correspondence:** Acting continuously on the nonempty compact
   Hausdorff space `strictLinearOrderSet M`, extreme amenability yields an invariant linear order
   and rigidity of `L.age M`; we also derive rigidity from `IsRamseyClass`, prove
   `kptTheorem_extremelyAmenable_iff_rigidRamsey` and `kptTheorem_extremelyAmenable_tfae`, and
   give the non-rigidity separation on `ℕ ≃[Language.empty] ℕ`.
3. **`FinLinOrd` and Pestov's Theorem for `Aut(ℚ, <)`:** Using classical finite Ramsey
   (`Finset.exists_isHypergraphRamsey`), we prove `IsRamseyClass` and `IsFraisseClass` for
   `finiteStrictLinearOrderClass`, identify `(ℚ, <)` as its limit, deduce
   `rationalLinearOrder_autQ_extremelyAmenable` (with `(ℚ ≃[Language.strictOrder] ℚ) ≃ₜ*`
   `(ℚ ≃[Language.order] ℚ)`), and separate `(ℤ, <)` for failure of ultrahomogeneity.

## Main declarations

- `PaperLib.ModelTheory.ScottKPTCooper.HasCompactFixedPointProperty`,
  `PaperLib.ModelTheory.ScottKPTCooper.autFraisseLimit_polishNonarchimedean_closed`,
  `PaperLib.ModelTheory.ScottKPTCooper.exists_relational_ultrahomogeneous_autMulEquiv`,
  `PaperLib.ModelTheory.ScottKPTCooper.isRigid_of_isExtremelyAmenable_aut_embedding`,
  `PaperLib.ModelTheory.ScottKPTCooper.kptTheorem_extremelyAmenable_iff_rigidRamsey`,
  `PaperLib.ModelTheory.ScottKPTCooper.partitionArrow_fin_strictOrder_of_ramsey_fin`,
  `PaperLib.ModelTheory.ScottKPTCooper.rationalLinearOrder_autQ_extremelyAmenable`.
-/

public section

namespace PaperLib.ModelTheory.ScottKPTCooper

universe u v w w'

open CategoryTheory Filter Function Set Topology
open _root_.FirstOrder _root_.FirstOrder.Language _root_.FirstOrder.Language.Structure
open PaperLib.ModelTheory.UltraproductFraisse
open PaperLib.FirstOrder.Language
open scoped PaperLib.FirstOrder.Language.AutTopology PaperLib.FirstOrder.Language.AutGroup

/-! ### 1. Compact Fixed-Point Property, Nonarchimedean `Aut(M)`, and Orbit Closure -/

section CompactFixedPointAndTopology

/-- A topological group `G : Type u` satisfies `HasCompactFixedPointProperty G` if every jointly
continuous action of `G` on a nonempty compact Hausdorff space `X : Type u` has a global fixed
point. -/
def HasCompactFixedPointProperty (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [MulAction G X] [ContinuousSMul G X], ∃ x : X, ∀ g : G, g • x = x

/-- Definitional unfolding of `HasCompactFixedPointProperty`. -/
theorem hasCompactFixedPointProperty_def (G : Type u) [Group G] [TopologicalSpace G] :
    HasCompactFixedPointProperty G =
      ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
        [MulAction G X] [ContinuousSMul G X], ∃ x : X, ∀ g : G, g • x = x := by
  unfold HasCompactFixedPointProperty
  rfl

/-- Characterization of `HasCompactFixedPointProperty`. -/
@[grind =]
theorem hasCompactFixedPointProperty_iff {G : Type u} [Group G] [TopologicalSpace G] :
    HasCompactFixedPointProperty G ↔
      ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
        [MulAction G X] [ContinuousSMul G X], ∃ x : X, ∀ g : G, g • x = x := by
  rw [hasCompactFixedPointProperty_def]

/-- A topological group is extremely amenable if and only if it satisfies the compact Hausdorff
fixed-point property. -/
theorem isExtremelyAmenable_iff_hasCompactFixedPointProperty {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    TauCeti.IsExtremelyAmenable G ↔ HasCompactFixedPointProperty G := by
  rw [hasCompactFixedPointProperty_iff]
  refine ⟨fun hEA {_} _ _ _ _ _ _ ↦ ?_,
    TopologicalGroup.isExtremelyAmenable_of_forall_compact_exists_fixedPoint⟩
  exact MulAction.exists_fixedPoint_of_isExtremelyAmenable hEA

/-- Universe-polymorphic compact fixed-point consequence of `HasCompactFixedPointProperty`. -/
theorem HasCompactFixedPointProperty.exists_fixedPoint {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (hFP : HasCompactFixedPointProperty G)
    {X : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [MulAction G X] [ContinuousSMul G X] :
    ∃ x : X, ∀ g : G, g • x = x :=
  MulAction.exists_fixedPoint_of_isExtremelyAmenable
    (isExtremelyAmenable_iff_hasCompactFixedPointProperty.mpr hFP)

/-- `HasCompactFixedPointProperty` transfers along any topological group isomorphism `G ≃ₜ* H`. -/
theorem HasCompactFixedPointProperty.of_continuousMulEquiv {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (hFP : HasCompactFixedPointProperty G) (e : G ≃ₜ* H) :
    HasCompactFixedPointProperty H := by
  rw [← isExtremelyAmenable_iff_hasCompactFixedPointProperty] at hFP ⊢
  exact TopologicalGroup.IsExtremelyAmenable.of_continuousMulEquiv hFP e

/-- `HasCompactFixedPointProperty` is invariant under topological group isomorphisms. -/
theorem hasCompactFixedPointProperty_iff_of_continuousMulEquiv {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (e : G ≃ₜ* H) :
    HasCompactFixedPointProperty G ↔ HasCompactFixedPointProperty H :=
  ⟨fun h ↦ h.of_continuousMulEquiv e, fun h ↦ h.of_continuousMulEquiv e.symm⟩

/-- Universe-lifting of `M` preserves extreme amenability of `M ≃[L] M`. -/
theorem isExtremelyAmenable_aut_ulift_iff (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    let _ : L.Structure (ULift.{w'} M) :=
      _root_.Equiv.inducedStructure _root_.Equiv.ulift.symm
    TauCeti.IsExtremelyAmenable (ULift.{w'} M ≃[L] ULift.{w'} M) ↔
      TauCeti.IsExtremelyAmenable (M ≃[L] M) := by
  let _ : L.Structure (ULift.{w'} M) :=
    _root_.Equiv.inducedStructure _root_.Equiv.ulift.symm
  let e : ULift.{w'} M ≃[L] M :=
    (_root_.Equiv.inducedStructureEquiv (L := L) (_root_.Equiv.ulift.symm : M ≃ ULift.{w'} M)).symm
  exact TopologicalGroup.isExtremelyAmenable_iff_of_continuousMulEquiv
    (PaperLib.FirstOrder.Language.Equiv.continuousMulEquivCongr e)

/-- The canonical group homomorphism embedding `M ≃[L] M` into `_root_.Equiv.Perm M`. -/
def autToPermHom (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    (M ≃[L] M) →* _root_.Equiv.Perm M where
  toFun g := g.toEquiv
  map_one' := rfl
  map_mul' _ _ := _root_.Equiv.ext fun _ ↦ rfl

/-- Definitional unfolding of `autToPermHom`. -/
theorem autToPermHom_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    (autToPermHom L M : (M ≃[L] M) → _root_.Equiv.Perm M) = fun g ↦ g.toEquiv := by
  unfold autToPermHom
  rfl

/-- Pointwise evaluation of `autToPermHom`. -/
@[simp, grind =]
theorem autToPermHom_apply (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (g : M ≃[L] M) : autToPermHom L M g = g.toEquiv := by
  unfold autToPermHom
  rfl

/-- `autToPermHom L M` is injective. -/
theorem autToPermHom_injective (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    Function.Injective (autToPermHom L M) := fun _ _ h ↦
  FirstOrder.Language.Equiv.ext fun x ↦ _root_.Equiv.congr_fun (by simpa using h) x

/-- The symmetric group `_root_.Equiv.Perm M` on a discrete space `M` is nonarchimedean. -/
theorem permNonarchimedeanGroup (M : Type w) :
    let _ : TopologicalSpace M := ⊥
    NonarchimedeanGroup (_root_.Equiv.Perm M) := by
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  refine { is_nonarchimedean := fun U hU ↦ ?_ }
  obtain ⟨s, hs, hsub⟩ := _root_.Equiv.Perm.hasBasis_nhds_one_fixingSubgroup.mem_iff.mp hU
  exact ⟨⟨_root_.fixingSubgroup (_root_.Equiv.Perm M) s,
    _root_.Equiv.Perm.isOpen_fixingSubgroup hs⟩, hsub⟩

/-- The automorphism group `M ≃[L] M` with the pointwise-convergence topology is a
nonarchimedean topological group. -/
theorem autNonarchimedeanGroup (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    NonarchimedeanGroup (M ≃[L] M) := by
  let _ : TopologicalSpace M := ⊥
  have : NonarchimedeanGroup (_root_.Equiv.Perm M) := permNonarchimedeanGroup M
  exact TauCeti.nonarchimedeanGroup_induced (autToPermHom L M)

/-- Pointwise stabilizers of finite subsets of `M` are clopen in `M ≃[L] M`. -/
theorem isClopen_fixingSubgroup {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {s : Set M} (hs : s.Finite) :
    IsClopen (PaperLib.FirstOrder.Language.Equiv.fixingSubgroup L M s : Set (M ≃[L] M)) :=
  ⟨PaperLib.FirstOrder.Language.Equiv.isClosed_fixingSubgroup s,
    PaperLib.FirstOrder.Language.Equiv.isOpen_fixingSubgroup hs⟩

/-- The image of `M ≃[L] M` in `_root_.Equiv.Perm M` (discrete `M`) is closed. -/
theorem isClosed_range_autToPermHom (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    let _ : TopologicalSpace M := ⊥
    IsClosed (Set.range (autToPermHom L M)) := by
  let _ : TopologicalSpace M := ⊥
  have h : (autToPermHom L M : (M ≃[L] M) → _root_.Equiv.Perm M) = fun g ↦ g.toEquiv :=
    autToPermHom_def L M
  rw [h]
  exact (@PaperLib.FirstOrder.Language.Equiv.isClosedEmbedding_toEquiv L M _).isClosed_range

/-- For every countable first-order structure `M`, `M ≃[L] M` equipped with `AutTopology` is a
Hausdorff nonarchimedean Polish topological group embedding as a closed subgroup of
`_root_.Equiv.Perm M` with a neighborhood basis at `1` of clopen pointwise stabilizers. -/
theorem autStructure_polishNonarchimedean_closed (L : Language.{u, v}) (M : Type w)
    [L.Structure M] [Countable M] :
    T2Space (M ≃[L] M) ∧
      IsTopologicalGroup (M ≃[L] M) ∧
      NonarchimedeanGroup (M ≃[L] M) ∧
      PolishSpace (M ≃[L] M) ∧
      (@Topology.IsClosedEmbedding (M ≃[L] M) (_root_.Equiv.Perm M) _
        (@_root_.Equiv.Perm.instTopologicalSpace M ⊥) (autToPermHom L M)) ∧
      ((𝓝 (1 : M ≃[L] M)).HasBasis (fun s : Set M ↦ s.Finite)
        (fun s ↦ (PaperLib.FirstOrder.Language.Equiv.fixingSubgroup L M s :
          Set (M ≃[L] M)))) ∧
      (∀ s : Set M, s.Finite →
        IsClopen (PaperLib.FirstOrder.Language.Equiv.fixingSubgroup L M s :
          Set (M ≃[L] M))) := by
  refine ⟨PaperLib.FirstOrder.Language.Equiv.instT2Space,
    PaperLib.FirstOrder.Language.Equiv.instIsTopologicalGroup,
    autNonarchimedeanGroup L M,
    PaperLib.FirstOrder.Language.Equiv.instPolishSpace, ?_,
    PaperLib.FirstOrder.Language.Equiv.hasBasis_nhds_one_fixingSubgroup,
    fun _ hs ↦ isClopen_fixingSubgroup hs⟩
  rw [autToPermHom_def]
  exact PaperLib.FirstOrder.Language.Equiv.isClosedEmbedding_toEquiv

/-- **Polish Nonarchimedean Closed-Subgroup Topology on `Aut(M)` for Fraïssé limits**: for any
countable Fraïssé limit `M` of `K`, `M ≃[L] M` under `AutTopology` is Hausdorff, a topological
group, nonarchimedean, Polish, embeds via a closed group embedding into `_root_.Equiv.Perm M`
(with discrete `M`), admits a neighborhood basis at `1` of clopen pointwise stabilizers
`fixingSubgroup`, realizes every `A ∈ K` as a finitely generated substructure, and acts transitively
on embeddings of every `A ∈ K` into `M`. -/
theorem autFraisseLimit_polishNonarchimedean_closed
    {L : Language.{u, v}} {K : Set (Bundled.{w} L.Structure)} {M : Type w} [L.Structure M]
    [Countable (Σ l, L.Functions l)] [Countable M]
    (hF : FirstOrder.Language.IsFraisseLimit K M) :
    T2Space (M ≃[L] M) ∧
      IsTopologicalGroup (M ≃[L] M) ∧
      NonarchimedeanGroup (M ≃[L] M) ∧
      PolishSpace (M ≃[L] M) ∧
      (@Topology.IsClosedEmbedding (M ≃[L] M) (_root_.Equiv.Perm M) _
        (@_root_.Equiv.Perm.instTopologicalSpace M ⊥) (autToPermHom L M)) ∧
      ((𝓝 (1 : M ≃[L] M)).HasBasis (fun s : Set M ↦ s.Finite)
        (fun s ↦ (PaperLib.FirstOrder.Language.Equiv.fixingSubgroup L M s :
          Set (M ≃[L] M)))) ∧
      (∀ s : Set M, s.Finite →
        IsClopen (PaperLib.FirstOrder.Language.Equiv.fixingSubgroup L M s :
          Set (M ≃[L] M))) ∧
      (∀ A ∈ K, ∃ S : L.Substructure M, S.FG ∧ Nonempty (S ≃[L] A)) ∧
      (∀ A ∈ K, ∀ f g : A ↪[L] M, ∃ σ : M ≃[L] M, σ.toEmbedding.comp f = g) := by
  have htop := autStructure_polishNonarchimedean_closed L M
  refine ⟨htop.1, htop.2.1, htop.2.2.1, htop.2.2.2.1, htop.2.2.2.2.1,
    htop.2.2.2.2.2.1, htop.2.2.2.2.2.2, ?_, ?_⟩
  · intro A hA
    have hAge : A ∈ L.age M := hF.age.symm ▸ hA
    obtain ⟨hAfg, ⟨e⟩⟩ := hAge
    exact ⟨e.toHom.range, hAfg.range e.toHom, ⟨e.equivRange.symm⟩⟩
  · intro A hA f g
    have hAge : A ∈ L.age M := hF.age.symm ▸ hA
    exact IsUltrahomogeneous.exists_aut_comp_eq
      ((isUltrahomogeneous_iff_lang L M).mpr hF.ultrahomogeneous) hAge.1 f g

/-! #### Closed-subgroup orbit characterization in `Equiv.Perm V` -/

/-- Setoid of diagonal `G`-orbits on `Fin n → V` for a permutation subgroup `G ≤ Equiv.Perm V`. -/
@[expose]
def subgroupOrbitSetoid {V : Type w} (G : Subgroup (_root_.Equiv.Perm V)) (n : ℕ) :
    Setoid (Fin n → V) where
  r a b := ∃ g ∈ G, (g : V → V) ∘ a = b
  iseqv :=
    ⟨fun _ ↦ ⟨1, G.one_mem, rfl⟩,
     fun ⟨g, hg, hab⟩ ↦ ⟨g⁻¹, G.inv_mem hg, funext fun i ↦ by
       rw [← hab]; exact g.symm_apply_apply _⟩,
     fun {a b c} ⟨g, hg, hab⟩ ⟨h, hh, hbc⟩ ↦ ⟨h * g, G.mul_mem hh hg, funext fun i ↦ by
       change h (g (a i)) = c i
       rw [show g (a i) = b i from congr_fun hab i]
       exact congr_fun hbc i⟩⟩

/-- Orbit equivalence characterization for `subgroupOrbitSetoid`. -/
theorem subgroupOrbitSetoid_rel_iff {V : Type w} (G : Subgroup (_root_.Equiv.Perm V)) (n : ℕ)
    {a b : Fin n → V} :
    (subgroupOrbitSetoid G n).r a b ↔ ∃ g ∈ G, (g : V → V) ∘ a = b := Iff.rfl

/-- Canonical relational orbit language associated with a subgroup `G ≤ Equiv.Perm V`, having no
function symbols and one `n`-ary relation symbol per `G`-orbit on `Fin n → V`. -/
@[expose]
def subgroupOrbitLanguage {V : Type w} (G : Subgroup (_root_.Equiv.Perm V)) :
    Language.{0, w} where
  Functions _ := Empty
  Relations n := Quotient (subgroupOrbitSetoid G n)

/-- Definitional unfolding of `subgroupOrbitLanguage`. -/
theorem subgroupOrbitLanguage_def {V : Type w} (G : Subgroup (_root_.Equiv.Perm V)) :
    subgroupOrbitLanguage G =
      ⟨fun _ ↦ Empty, fun n ↦ Quotient (subgroupOrbitSetoid G n)⟩ := rfl

/-- `subgroupOrbitLanguage G` is purely relational. -/
theorem isRelational_subgroupOrbitLanguage {V : Type w} (G : Subgroup (_root_.Equiv.Perm V)) :
    (subgroupOrbitLanguage G).IsRelational := fun _ ↦ ⟨Empty.elim⟩

/-- Canonical `(subgroupOrbitLanguage G)`-structure on `V` interpreting each orbit relation `q` as
membership of `n`-tuples in the `G`-orbit `q`. -/
@[expose, instance_reducible]
def subgroupOrbitStructure {V : Type w} (G : Subgroup (_root_.Equiv.Perm V)) :
    (subgroupOrbitLanguage G).Structure V where
  funMap f := Empty.elim f
  RelMap {n} q x := Quotient.mk (subgroupOrbitSetoid G n) x = q

/-- Relation evaluation in `subgroupOrbitStructure G`. -/
@[simp, grind =]
theorem subgroupOrbitStructure_relMap_iff {V : Type w} (G : Subgroup (_root_.Equiv.Perm V))
    {n : ℕ} (q : (subgroupOrbitLanguage G).Relations n) (x : Fin n → V) :
    @Structure.RelMap (subgroupOrbitLanguage G) V (subgroupOrbitStructure G) n q x ↔
      Quotient.mk (subgroupOrbitSetoid G n) x = q := Iff.rfl

private noncomputable def subgroupOrbitPermToAut {V : Type w}
    (G : Subgroup (_root_.Equiv.Perm V)) (g : G) :
    @Language.Equiv (subgroupOrbitLanguage G) V V (subgroupOrbitStructure G)
      (subgroupOrbitStructure G) :=
  let _ := subgroupOrbitStructure G
  { toEquiv := g.1
    map_fun' := fun f ↦ Empty.elim f
    map_rel' := fun {n} q x ↦ by
      have horb : Quotient.mk (subgroupOrbitSetoid G n) ((g.1 : V → V) ∘ x) =
          Quotient.mk (subgroupOrbitSetoid G n) x :=
        Quotient.sound ⟨g.1⁻¹, G.inv_mem g.2, funext fun i ↦ g.1.symm_apply_apply (x i)⟩
      change Quotient.mk (subgroupOrbitSetoid G n) ((g.1 : V → V) ∘ x) = q ↔
        Quotient.mk (subgroupOrbitSetoid G n) x = q
      rw [horb] }

/-- Every carrier `V` equipped with `subgroupOrbitStructure G` is ultrahomogeneous. -/
theorem subgroupOrbitStructure_isUltrahomogeneous {V : Type w}
    (G : Subgroup (_root_.Equiv.Perm V)) :
    let _ := subgroupOrbitStructure G
    (subgroupOrbitLanguage G).IsUltrahomogeneous V := by
  let _ := subgroupOrbitStructure G
  rw [PaperLib.FirstOrder.Language.isUltrahomogeneous_iff_sameQFType]
  intro n a b
  refine ⟨fun hqf ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · let q : (subgroupOrbitLanguage G).Relations n := Quotient.mk (subgroupOrbitSetoid G n) a
    let φ : (subgroupOrbitLanguage G).Formula (Fin n) :=
      Relations.boundedFormula q fun i ↦ Term.var (Sum.inl i)
    have ha : φ.Realize a := rfl
    have hb : Quotient.mk (subgroupOrbitSetoid G n) b = q :=
      (hqf φ (BoundedFormula.IsAtomic.rel q _).isQF).mp ha
    obtain ⟨g, hg, hgab⟩ := Quotient.exact hb.symm
    exact ⟨subgroupOrbitPermToAut G ⟨g, hg⟩, hgab⟩
  · rw [← he]
    exact (PaperLib.FirstOrder.Language.Equiv.sameQFType_comp_self e a).symm

/-- **Closed-subgroup orbit characterization**: for any subgroup `G ≤ Equiv.Perm V` (with discrete
topology on `V`), a permutation `σ : Equiv.Perm V` belongs to the closure of `G` if and only if
`σ` is an automorphism of `subgroupOrbitStructure G`. -/
theorem mem_closure_subgroup_perm_iff_exists_aut {V : Type w}
    (G : Subgroup (_root_.Equiv.Perm V)) (σ : _root_.Equiv.Perm V) :
    let _ : TopologicalSpace V := ⊥
    let _ := subgroupOrbitStructure G
    σ ∈ closure (G : Set (_root_.Equiv.Perm V)) ↔
      ∃ e : V ≃[subgroupOrbitLanguage G] V, e.toEquiv = σ := by
  classical
  let _ : TopologicalSpace V := ⊥
  have : DiscreteTopology V := ⟨rfl⟩
  let _ := subgroupOrbitStructure G
  let S : StructureSpace (subgroupOrbitLanguage G) V :=
    StructureSpace.ofStructure (subgroupOrbitLanguage G) V
  have hS_to : S.toStructure = subgroupOrbitStructure G :=
    StructureSpace.toStructure_ofStructure (subgroupOrbitStructure G)
  have htr : ∀ {st₁ st₂ : (subgroupOrbitLanguage G).Structure V}, st₁ = st₂ →
      ∀ (e : @Language.Equiv (subgroupOrbitLanguage G) V V st₁ st₁),
      ∃ e' : @Language.Equiv (subgroupOrbitLanguage G) V V st₂ st₂,
        @Language.Equiv.toEquiv (subgroupOrbitLanguage G) V V st₂ st₂ e' =
          @Language.Equiv.toEquiv (subgroupOrbitLanguage G) V V st₁ st₁ e := by
    rintro st₁ _ rfl e
    exact ⟨e, rfl⟩
  constructor
  · intro hσ
    have hsub : (G : Set (_root_.Equiv.Perm V)) ⊆
        Set.range (autToPermHom (subgroupOrbitLanguage G) V) :=
      fun g hg ↦ ⟨subgroupOrbitPermToAut G ⟨g, hg⟩, rfl⟩
    have hstab_eq : Set.range (autToPermHom (subgroupOrbitLanguage G) V) =
        {τ : _root_.Equiv.Perm V | τ • S = S} := by
      ext τ
      change (τ ∈ Set.range (autToPermHom (subgroupOrbitLanguage G) V)) ↔ τ • S = S
      rw [StructureSpace.smul_eq_self_iff_exists_aut]
      simp only [Set.mem_range, autToPermHom_apply]
      refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
      · obtain ⟨e', he'⟩ := htr hS_to.symm e
        exact ⟨e', he'.trans he⟩
      · obtain ⟨e', he'⟩ := htr hS_to e
        exact ⟨e', he'.trans he⟩
    have hclosed : IsClosed (Set.range (autToPermHom (subgroupOrbitLanguage G) V)) := by
      rw [hstab_eq]
      exact (isClosed_singleton (x := S)).preimage (continuous_id.smul continuous_const)
    exact closure_minimal hsub hclosed hσ
  · rintro ⟨e, rfl⟩
    rw [mem_closure_iff_nhds]
    intro U hU
    have hpre : (fun τ : _root_.Equiv.Perm V ↦ e.toEquiv * τ) ⁻¹' U ∈
        𝓝 (1 : _root_.Equiv.Perm V) :=
      (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU)
    obtain ⟨s, hs, hsU⟩ :=
      _root_.Equiv.Perm.hasBasis_nhds_one_fixingSubgroup.mem_iff.mp hpre
    let sf : Finset V := hs.toFinset
    let a : Fin sf.card → V := fun i ↦ (sf.equivFin.symm i).1
    let q : (subgroupOrbitLanguage G).Relations sf.card :=
      Quotient.mk (subgroupOrbitSetoid G sf.card) a
    have hea_rel : RelMap q ((e.toEquiv : V → V) ∘ a) := (e.map_rel q a).mpr rfl
    obtain ⟨g, hg, hga⟩ := Quotient.exact hea_rel.symm
    have hfix : e.toEquiv⁻¹ * g ∈ _root_.fixingSubgroup (_root_.Equiv.Perm V) s := by
      rw [_root_.mem_fixingSubgroup_iff]
      intro x hx
      let i : Fin sf.card := sf.equivFin ⟨x, hs.mem_toFinset.mpr hx⟩
      have hai : a i = x := by simp [a, i]
      have hgx := congr_fun hga i
      simp only [Function.comp_apply, hai] at hgx
      change (e.toEquiv⁻¹ * g) x = x
      rw [_root_.Equiv.Perm.mul_apply, hgx]
      exact e.toEquiv.symm_apply_apply x
    exact ⟨g, by simpa using hsU hfix, hg⟩

/-- The topological closure of any subgroup `G ≤ Equiv.Perm V` (with discrete `V`) equals the
automorphism group of `subgroupOrbitStructure G`. -/
theorem closure_subgroup_perm_eq_range_aut {V : Type w} (G : Subgroup (_root_.Equiv.Perm V)) :
    let _ : TopologicalSpace V := ⊥
    let _ := subgroupOrbitStructure G
    closure (G : Set (_root_.Equiv.Perm V)) =
      Set.range (autToPermHom (subgroupOrbitLanguage G) V) := by
  let _ : TopologicalSpace V := ⊥
  let _ := subgroupOrbitStructure G
  ext σ; exact mem_closure_subgroup_perm_iff_exists_aut G σ

/-- A subgroup `G ≤ Equiv.Perm V` (with discrete `V`) is closed if and only if it equals the
automorphism group of `subgroupOrbitStructure G`. -/
theorem isClosed_subgroup_perm_iff_eq_aut {V : Type w} (G : Subgroup (_root_.Equiv.Perm V)) :
    let _ : TopologicalSpace V := ⊥
    let _ := subgroupOrbitStructure G
    IsClosed (G : Set (_root_.Equiv.Perm V)) ↔
      (G : Set (_root_.Equiv.Perm V)) = Set.range (autToPermHom (subgroupOrbitLanguage G) V) := by
  dsimp only
  let _ : TopologicalSpace V := ⊥
  let _ := subgroupOrbitStructure G
  have hcl := closure_subgroup_perm_eq_range_aut G
  dsimp only at hcl
  rw [← hcl]
  exact ⟨fun h ↦ h.closure_eq.symm, fun h ↦ h ▸ isClosed_closure⟩

/-- Every first-order structure `M` over `L` shares its exact permutation automorphism group and
topological group isomorphism class with an ultrahomogeneous relational structure on `M`. -/
theorem exists_relational_ultrahomogeneous_autMulEquiv (L : Language.{u, v}) (M : Type w)
    [L.Structure M] :
    ∃ (L' : Language.{0, w}) (_ : L'.IsRelational) (inst' : L'.Structure M),
      let _ := inst'
      L'.IsUltrahomogeneous M ∧ Nonempty ((M ≃[L] M) ≃ₜ* (M ≃[L'] M)) := by
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  let G : Subgroup (_root_.Equiv.Perm M) := (autToPermHom L M).range
  let L' := subgroupOrbitLanguage G
  let inst' := subgroupOrbitStructure G
  let _ := inst'
  have heq : (G : Set (_root_.Equiv.Perm M)) = Set.range (autToPermHom L' M) :=
    (isClosed_subgroup_perm_iff_eq_aut G).mp (isClosed_range_autToPermHom L M)
  have hbij : ∀ g : M ≃[L] M, ∃ h : M ≃[L'] M, h.toEquiv = g.toEquiv := fun g ↦ by
    have hg : g.toEquiv ∈ Set.range (autToPermHom L' M) := by rw [← heq]; exact ⟨g, rfl⟩
    simpa [autToPermHom_apply] using hg
  have hinv : ∀ h : M ≃[L'] M, ∃ g : M ≃[L] M, g.toEquiv = h.toEquiv := fun h ↦ by
    have hh : h.toEquiv ∈ (G : Set (_root_.Equiv.Perm M)) := by rw [heq]; exact ⟨h, rfl⟩
    obtain ⟨g, hg⟩ := hh
    exact ⟨g, by simpa [autToPermHom_apply] using hg⟩
  let iso : (M ≃[L] M) ≃ₜ* (M ≃[L'] M) :=
    { toFun := fun g ↦ (hbij g).choose
      invFun := fun h ↦ (hinv h).choose
      left_inv := fun g ↦ autToPermHom_injective L M
        ((hinv (hbij g).choose).choose_spec.trans (hbij g).choose_spec)
      right_inv := fun h ↦ autToPermHom_injective L' M
        ((hbij (hinv h).choose).choose_spec.trans (hinv h).choose_spec)
      map_mul' := fun g₁ g₂ ↦ autToPermHom_injective L' M <| by
        simp only [autToPermHom_apply]
        rw [(hbij (g₁ * g₂)).choose_spec]
        ext x
        have h2 : (hbij g₂).choose x = g₂ x := _root_.Equiv.congr_fun (hbij g₂).choose_spec x
        change g₁ (g₂ x) = (hbij g₁).choose ((hbij g₂).choose x)
        rw [h2]
        exact (_root_.Equiv.congr_fun (hbij g₁).choose_spec (g₂ x)).symm
      continuous_toFun := PaperLib.FirstOrder.Language.Equiv.continuous_iff_apply.2 fun a ↦ by
        rw [show (fun g : M ≃[L] M ↦ (hbij g).choose a) = fun g ↦ g a from funext fun g ↦
          _root_.Equiv.congr_fun (hbij g).choose_spec a]
        exact PaperLib.FirstOrder.Language.Equiv.continuous_apply a
      continuous_invFun := PaperLib.FirstOrder.Language.Equiv.continuous_iff_apply.2 fun a ↦ by
        rw [show (fun h : M ≃[L'] M ↦ (hinv h).choose a) = fun h ↦ h a from funext fun h ↦
          _root_.Equiv.congr_fun (hinv h).choose_spec a]
        exact PaperLib.FirstOrder.Language.Equiv.continuous_apply a }
  exact ⟨L', isRelational_subgroupOrbitLanguage G, inst',
    subgroupOrbitStructure_isUltrahomogeneous G, ⟨iso⟩⟩

end CompactFixedPointAndTopology

/-! ### 2. Derived Rigidity from Extreme Amenability and Full KPT Correspondence -/

section RigidityAndKPT

/-- Closed subset of `M × M → Bool` consisting of all strict linear orderings of `M`. -/
def strictLinearOrderSet (M : Type w) : Set (M × M → Bool) :=
  {r | (∀ x : M, r (x, x) = false) ∧
       (∀ x y z : M, r (x, y) = true → r (y, z) = true → r (x, z) = true) ∧
       (∀ x y : M, x ≠ y → (r (x, y) = true ↔ r (y, x) = false))}

/-- Definitional unfolding of `strictLinearOrderSet`. -/
theorem strictLinearOrderSet_def (M : Type w) :
    strictLinearOrderSet M =
      {r : M × M → Bool | (∀ x : M, r (x, x) = false) ∧
        (∀ x y z : M, r (x, y) = true → r (y, z) = true → r (x, z) = true) ∧
        (∀ x y : M, x ≠ y → (r (x, y) = true ↔ r (y, x) = false))} := by
  unfold strictLinearOrderSet; rfl

/-- Membership characterization for `strictLinearOrderSet`. -/
@[grind =]
theorem mem_strictLinearOrderSet_iff {M : Type w} {r : M × M → Bool} :
    r ∈ strictLinearOrderSet M ↔
      (∀ x : M, r (x, x) = false) ∧
      (∀ x y z : M, r (x, y) = true → r (y, z) = true → r (x, z) = true) ∧
      (∀ x y : M, x ≠ y → (r (x, y) = true ↔ r (y, x) = false)) := by
  rw [strictLinearOrderSet_def]; rfl

/-- `strictLinearOrderSet M` is closed in the product space `M × M → Bool`. -/
theorem isClosed_strictLinearOrderSet (M : Type w) :
    IsClosed (strictLinearOrderSet M) := by
  classical
  let ev (p : M × M) : Continuous (fun r : M × M → Bool ↦ r p) := _root_.continuous_apply p
  let cf (p : M × M) : IsClosed {r : M × M → Bool | r p = false} :=
    (isClosed_discrete ({false} : Set Bool)).preimage (ev p)
  let ct (p : M × M) : IsClosed {r : M × M → Bool | r p = true} :=
    (isClosed_discrete ({true} : Set Bool)).preimage (ev p)
  rw [strictLinearOrderSet_def]
  have h1 : IsClosed {r : M × M → Bool | ∀ x : M, r (x, x) = false} := by
    simp only [Set.ofPred_forall]; exact isClosed_iInter fun x ↦ cf (x, x)
  have h2 : IsClosed {r : M × M → Bool |
      ∀ x y z : M, r (x, y) = true → r (y, z) = true → r (x, z) = true} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun z ↦ ?_
    have heq : {r : M × M → Bool | r (x, y) = true → r (y, z) = true → r (x, z) = true} =
        {r | r (x, y) = false} ∪ {r | r (y, z) = false} ∪ {r | r (x, z) = true} := by
      ext r; cases hxy : r (x, y) <;> cases hyz : r (y, z) <;> cases hxz : r (x, z) <;>
        simp [hxy, hyz, hxz]
    rw [heq]; exact ((cf (x, y)).union (cf (y, z))).union (ct (x, z))
  have h3 : IsClosed {r : M × M → Bool |
      ∀ x y : M, x ≠ y → (r (x, y) = true ↔ r (y, x) = false)} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ ?_
    have heq : {r : M × M → Bool | r (x, y) = true ↔ r (y, x) = false} =
        ({r | r (x, y) = true} ∩ {r | r (y, x) = false}) ∪
          ({r | r (x, y) = false} ∩ {r | r (y, x) = true}) := by
      ext r; cases hxy : r (x, y) <;> cases hyx : r (y, x) <;> simp [hxy, hyx]
    rw [heq]; exact ((ct (x, y)).inter (cf (y, x))).union ((cf (x, y)).inter (ct (y, x)))
  exact h1.inter (h2.inter h3)

/-- Every type `M : Type w` admits a strict linear order in `strictLinearOrderSet M`. -/
theorem nonempty_strictLinearOrderSet (M : Type w) :
    (strictLinearOrderSet M).Nonempty := by
  classical
  let _ : LinearOrder M := IsWellOrder.linearOrder WellOrderingRel
  refine ⟨fun p ↦ decide (p.1 < p.2), mem_strictLinearOrderSet_iff.mpr
    ⟨fun x ↦ by simp, fun x y z hxy hyz ↦ by
      simp only [decide_eq_true_eq] at hxy hyz ⊢
      exact lt_trans hxy hyz,
    fun x y hne ↦ by
      simp only [decide_eq_true_eq, decide_eq_false_iff_not]
      exact ⟨lt_asymm, (lt_or_gt_of_ne hne).resolve_right⟩⟩⟩

/-- **Derived Rigidity from Extreme Amenability**: if `M` is ultrahomogeneous in `L` and
`M ≃[L] M` is extremely amenable, then every finite structure `A` embedding into `M` is rigid
(`Subsingleton (A ≃[L] A)`). -/
theorem isRigid_of_isExtremelyAmenable_aut_embedding {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (hUH : L.IsUltrahomogeneous M)
    (hEA : TauCeti.IsExtremelyAmenable (M ≃[L] M))
    {A : Type w'} [L.Structure A] [Finite A] (e : A ↪[L] M) :
    Subsingleton (A ≃[L] A) := by
  classical
  let Y₀ := M × M → Bool
  let X := strictLinearOrderSet M
  have hX_compact : CompactSpace X :=
    isCompact_iff_compactSpace.mp (isClosed_strictLinearOrderSet M).isCompact
  have hX_t2 : T2Space X := inferInstance
  have hX_ne : Nonempty X := ⟨⟨_, (nonempty_strictLinearOrderSet M).choose_spec⟩⟩
  let actY : MulAction (M ≃[L] M) Y₀ :=
    { smul := fun g r p ↦ r (g⁻¹ p.1, g⁻¹ p.2)
      one_smul := fun _ ↦ rfl
      mul_smul := fun g₁ g₂ r ↦ by
        funext p
        change r ((g₁ * g₂)⁻¹ p.1, (g₁ * g₂)⁻¹ p.2) = r (g₂⁻¹ (g₁⁻¹ p.1), g₂⁻¹ (g₁⁻¹ p.2))
        simp [mul_inv_rev] }
  have hcont_actY : @ContinuousSMul (M ≃[L] M) Y₀ actY.toSMul _ _ := by
    let _ : SMul (M ≃[L] M) Y₀ := actY.toSMul
    refine ⟨continuous_pi_iff.2 fun p ↦ ?_⟩
    let _ : TopologicalSpace M := ⊥
    have : DiscreteTopology M := ⟨rfl⟩
    have heval : Continuous (fun q : Y₀ × (M × M) ↦ q.1 q.2) :=
      continuous_prod_of_discrete_right.2 fun xy ↦ _root_.continuous_apply xy
    exact heval.comp (continuous_snd.prodMk
      (((PaperLib.FirstOrder.Language.Equiv.continuous_inv_apply p.1).comp
          continuous_fst).prodMk
        ((PaperLib.FirstOrder.Language.Equiv.continuous_inv_apply p.2).comp continuous_fst)))
  have hX_inv : ∀ (g : M ≃[L] M) (r : Y₀), r ∈ X → actY.smul g r ∈ X := fun g r hr ↦ by
    rcases mem_strictLinearOrderSet_iff.mp hr with ⟨hirr, htrans, htri⟩
    exact mem_strictLinearOrderSet_iff.mpr ⟨fun x ↦ hirr (g⁻¹ x),
      fun x y z hxy hyz ↦ htrans (g⁻¹ x) (g⁻¹ y) (g⁻¹ z) hxy hyz,
      fun x y hxy ↦ htri (g⁻¹ x) (g⁻¹ y) fun h ↦ hxy (g⁻¹.injective h)⟩
  let actX : MulAction (M ≃[L] M) X :=
    { smul := fun g r ↦ ⟨actY.smul g r.1, hX_inv g r.1 r.2⟩
      one_smul := fun r ↦ Subtype.ext (actY.one_smul r.1)
      mul_smul := fun g₁ g₂ r ↦ Subtype.ext (actY.mul_smul g₁ g₂ r.1) }
  have hcont_actX : @ContinuousSMul (M ≃[L] M) X actX.toSMul _ _ := by
    let _ : SMul (M ≃[L] M) Y₀ := actY.toSMul
    let _ : SMul (M ≃[L] M) X := actX.toSMul
    exact ⟨Continuous.subtype_mk (hcont_actY.continuous_smul.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _⟩
  obtain ⟨⟨r₀, hr₀X⟩, hr₀_fix⟩ :=
    @MulAction.exists_fixedPoint_of_isExtremelyAmenable (M ≃[L] M) X _ _ _ hEA
      _ hX_compact hX_t2 hX_ne actX hcont_actX
  have hr₀_aut : ∀ (g : M ≃[L] M) (x y : M), r₀ (g x, g y) = r₀ (x, y) := fun g x y ↦ by
    have hfix := congrArg (fun z : X ↦ z.1 (g x, g y)) (hr₀_fix g)
    change r₀ (g⁻¹ (g x), g⁻¹ (g y)) = r₀ (g x, g y) at hfix
    simpa [g.symm_apply_apply] using hfix.symm
  rcases mem_strictLinearOrderSet_iff.mp hr₀X with ⟨hirr, htrans, htri⟩
  let relA : A → A → Prop := fun a b ↦ r₀ (e a, e b) = true
  have hstoA : IsStrictTotalOrder A relA :=
    { irrefl := fun a ha ↦ by simp [relA, hirr (e a)] at ha
      trans := fun a b c hab hbc ↦ htrans (e a) (e b) (e c) hab hbc
      trichotomous := fun a b hab hba ↦ by
        by_contra hne
        exact hab ((htri (e a) (e b) fun h ↦ hne (e.injective h)).mpr (Bool.eq_false_iff.mpr hba)) }
  let _ : LinearOrder A := @linearOrderOfSTO A relA hstoA (Classical.decRel relA)
  let _ : MulAction (A ≃[L] A) A :=
    { smul := fun σ a ↦ σ a
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  have hpres : MulAction.PreservesLinearOrder (A ≃[L] A) A := fun σ a b hab ↦ by
    rcases lt_or_eq_of_le hab with hlt | rfl
    · obtain ⟨g, hg⟩ := IsUltrahomogeneous.exists_aut_comp_eq
        ((isUltrahomogeneous_iff_lang L M).mpr hUH) Structure.FG.of_finite e (e.comp σ.toEmbedding)
      have hga : g (e a) = e (σ a) := DFunLike.congr_fun hg a
      have hgb : g (e b) = e (σ b) := DFunLike.congr_fun hg b
      have hlt' : relA (σ a) (σ b) := by
        change r₀ (e (σ a), e (σ b)) = true
        rw [← hga, ← hgb, hr₀_aut g (e a) (e b)]; exact hlt
      exact le_of_lt hlt'
    · exact le_rfl
  exact ⟨fun σ₁ σ₂ ↦ FirstOrder.Language.Equiv.ext fun a ↦
    (hpres.smul_eq_self_of_finite σ₁ a).trans (hpres.smul_eq_self_of_finite σ₂ a).symm⟩

/-- **Derived Rigidity of the Age**: if `M` is locally finite and ultrahomogeneous and `Aut(M)` is
extremely amenable, then every structure in `L.age M` has trivial automorphism group. -/
theorem isRigidClass_age_of_isExtremelyAmenable_aut {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (hUH : L.IsUltrahomogeneous M)
    (hlf : IsLocallyFiniteStructure L M)
    (hEA : TauCeti.IsExtremelyAmenable (M ≃[L] M)) :
    ∀ A ∈ L.age M, Subsingleton (A ≃[L] A) := fun A hA ↦ by
  have _ : Finite A := hlf.finite_of_mem_age hA
  obtain ⟨e⟩ := hA.2
  exact isRigid_of_isExtremelyAmenable_aut_embedding hUH hEA e

/-- **Direct Rigidity from the Embedding Ramsey Property**: any class `K` of finite structures with
the embedding Ramsey property `IsRamseyClass K` consists solely of rigid structures. -/
theorem isRigidClass_of_isRamseyClass {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} (hfin : ∀ A ∈ K, Finite A)
    (hram : IsRamseyClass K) :
    ∀ A ∈ K, Subsingleton (A ≃[L] A) := by
  classical
  intro A hA
  have _ : Finite A := hfin A hA
  have _ : Finite (A ≃[L] A) :=
    Finite.of_injective (fun σ : A ≃[L] A ↦ (σ : A → A)) DFunLike.coe_injective
  let _ : Fintype (A ≃[L] A) := Fintype.ofFinite (A ≃[L] A)
  let m : ℕ := Fintype.card (A ≃[L] A)
  let r : ℕ := max 2 m
  obtain ⟨C, _, harrow⟩ := (isRamseyClass_iff.mp hram) (le_max_left 2 m) hA hA
  let s : Setoid (A ↪[L] C) :=
    { r := fun f₁ f₂ ↦ ∃ τ : A ≃[L] A, f₁.comp τ.toEmbedding = f₂
      iseqv := ⟨fun _ ↦ ⟨1, FirstOrder.Language.Embedding.ext fun _ ↦ rfl⟩,
        fun ⟨τ, hτ⟩ ↦ ⟨τ⁻¹, FirstOrder.Language.Embedding.ext fun a ↦ by rw [← hτ]; simp⟩,
        fun ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩ ↦ ⟨τ₁ * τ₂, FirstOrder.Language.Embedding.ext fun a ↦ by
          rw [← h₂, ← h₁]; rfl⟩⟩ }
  have hτ_ex : ∀ f : A ↪[L] C, ∃ τ : A ≃[L] A,
      (Quotient.out (Quotient.mk s f)).comp τ.toEmbedding = f := fun f ↦
    Quotient.exact (Quotient.out_eq (Quotient.mk s f))
  let τ_of : (A ↪[L] C) → (A ≃[L] A) := fun f ↦ (hτ_ex f).choose
  have hτ_of : ∀ f : A ↪[L] C,
      (Quotient.out (Quotient.mk s f)).comp (τ_of f).toEmbedding = f :=
        fun f ↦ (hτ_ex f).choose_spec
  let χ : (A ↪[L] C) → Fin r :=
    fun f ↦ Fin.castLE (le_max_right 2 m) (Fintype.equivFin (A ≃[L] A) (τ_of f))
  obtain ⟨β, hβ⟩ := (partitionArrow_iff.mp harrow) χ
  refine ⟨fun σ₁ σ₂ ↦ ?_⟩
  suffices hid : ∀ σ : A ≃[L] A, σ = 1 from (hid σ₁).trans (hid σ₂).symm
  intro σ
  have hcol := hβ (1 : A ≃[L] A).toEmbedding σ.toEmbedding
  have hτ_eq : τ_of (β.comp σ.toEmbedding) = τ_of β * σ := by
    have hs_eq : Quotient.mk s (β.comp σ.toEmbedding) = Quotient.mk s β :=
      Quotient.sound ⟨σ⁻¹, FirstOrder.Language.Embedding.ext fun a ↦ by simp⟩
    have hq_eq : Quotient.out (Quotient.mk s (β.comp σ.toEmbedding)) =
        Quotient.out (Quotient.mk s β) := congrArg Quotient.out hs_eq
    have h1 := hτ_of (β.comp σ.toEmbedding)
    rw [hq_eq] at h1
    have h2 : (Quotient.out (Quotient.mk s β)).comp (τ_of β * σ).toEmbedding =
        β.comp σ.toEmbedding := by
      ext a; exact DFunLike.congr_fun (hτ_of β) (σ a)
    ext a
    exact (Quotient.out (Quotient.mk s β)).injective
      ((DFunLike.congr_fun h1 a).trans (DFunLike.congr_fun h2 a).symm)
  have hτ_id : τ_of (β.comp (1 : A ≃[L] A).toEmbedding) = τ_of β := by
    rw [show β.comp (1 : A ≃[L] A).toEmbedding = β by ext a; rfl]
  have heq_fin : Fintype.equivFin (A ≃[L] A) (τ_of (β.comp (1 : A ≃[L] A).toEmbedding)) =
      Fintype.equivFin (A ≃[L] A) (τ_of (β.comp σ.toEmbedding)) :=
    Fin.castLE_injective (le_max_right 2 m) hcol
  rw [hτ_id, hτ_eq] at heq_fin
  have hmul := congrArg (fun g : A ≃[L] A ↦ (τ_of β)⁻¹ * g)
    ((Fintype.equivFin (A ≃[L] A)).injective heq_fin)
  simpa [mul_assoc] using hmul.symm

/-- Every locally finite Fraïssé class with the embedding Ramsey property consists of rigid
structures (`Subsingleton (A ≃[L] A)`). -/
theorem isRigidClass_of_isRamseyClass_age {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} {M : Type w} [L.Structure M]
    [Countable (Σ l, L.Functions l)] [Countable M]
    (hF : FirstOrder.Language.IsFraisseLimit K M)
    (hlf : IsLocallyFiniteStructure L M) (hram : IsRamseyClass K) :
    ∀ A ∈ K, Subsingleton (A ≃[L] A) :=
  isRigidClass_of_isRamseyClass (fun _ hA ↦ hlf.finite_of_mem_age (hF.age.symm ▸ hA)) hram

open PaperLib.FirstOrder.Language.IsFraisseLimit in
/-- **Full Kechris–Pestov–Todorčević Correspondence (without assuming rigidity)**: for any locally
finite Fraïssé limit `M` of `K`, the automorphism group `M ≃[L] M` (under `AutTopology`) is
extremely amenable if and only if every structure in `K` is rigid and `K` is a substructure Ramsey
class. -/
theorem kptTheorem_extremelyAmenable_iff_rigidRamsey
    {L : Language.{u, v}} {K : Set (Bundled.{w} L.Structure)} {M : Type w} [L.Structure M]
    [Countable (Σ l, L.Functions l)] [Countable M]
    (hF : FirstOrder.Language.IsFraisseLimit K M)
    (hlf : IsLocallyFiniteStructure L M) :
    TauCeti.IsExtremelyAmenable (M ≃[L] M) ↔
      (∀ A ∈ K, Subsingleton (A ≃[L] A)) ∧ IsSubstructureRamseyClass K := by
  constructor
  · intro hEA
    have hrig : ∀ A ∈ K, Subsingleton (A ≃[L] A) := by
      rw [← hF.age]
      exact isRigidClass_age_of_isExtremelyAmenable_aut hF.ultrahomogeneous hlf hEA
    exact ⟨hrig,
      (isExtremelyAmenable_aut_iff_isSubstructureRamseyClass_of_rigid hF hlf hrig).mp hEA⟩
  · rintro ⟨hrig, hsub⟩
    exact (isExtremelyAmenable_aut_iff_isSubstructureRamseyClass_of_rigid hF hlf hrig).mpr hsub

/-- **Four-way KPT equivalence (`List.TFAE`)**: for any locally finite Fraïssé limit `M` of `K`,
the following are equivalent:
1. `TauCeti.IsExtremelyAmenable (M ≃[L] M)`,
2. `HasCompactFixedPointProperty (M ≃[L] M)`,
3. `(∀ A ∈ K, Subsingleton (A ≃[L] A)) ∧ IsSubstructureRamseyClass K`,
4. `IsRamseyClass K`. -/
theorem kptTheorem_extremelyAmenable_tfae
    {L : Language.{u, v}} {K : Set (Bundled.{w} L.Structure)} {M : Type w} [L.Structure M]
    [Countable (Σ l, L.Functions l)] [Countable M]
    (hF : FirstOrder.Language.IsFraisseLimit K M)
    (hlf : IsLocallyFiniteStructure L M) :
    List.TFAE
      [ TauCeti.IsExtremelyAmenable (M ≃[L] M),
        HasCompactFixedPointProperty (M ≃[L] M),
        (∀ A ∈ K, Subsingleton (A ≃[L] A)) ∧ IsSubstructureRamseyClass K,
        IsRamseyClass K ] := by
  tfae_have 1 ↔ 2 := isExtremelyAmenable_iff_hasCompactFixedPointProperty
  tfae_have 1 ↔ 3 := kptTheorem_extremelyAmenable_iff_rigidRamsey hF hlf
  tfae_have 1 ↔ 4 :=
    PaperLib.FirstOrder.Language.IsFraisseLimit.isExtremelyAmenable_aut_iff_isRamseyClass hF hlf
  tfae_finish

/-- Compact fixed-point formulation of the full KPT correspondence. -/
theorem kptTheorem_hasCompactFixedPointProperty_iff_rigidRamsey
    {L : Language.{u, v}} {K : Set (Bundled.{w} L.Structure)} {M : Type w} [L.Structure M]
    [Countable (Σ l, L.Functions l)] [Countable M]
    (hF : FirstOrder.Language.IsFraisseLimit K M)
    (hlf : IsLocallyFiniteStructure L M) :
    HasCompactFixedPointProperty (M ≃[L] M) ↔
      (∀ A ∈ K, Subsingleton (A ≃[L] A)) ∧ IsSubstructureRamseyClass K :=
  (kptTheorem_extremelyAmenable_tfae hF hlf).out 2 3

/-- Derived rigidity obstruction: any locally finite Fraïssé limit whose age contains a non-rigid
structure cannot have an extremely amenable automorphism group. -/
theorem not_isExtremelyAmenable_of_nonRigid_age
    {L : Language.{u, v}} {K : Set (Bundled.{w} L.Structure)} {M : Type w} [L.Structure M]
    [Countable (Σ l, L.Functions l)] [Countable M]
    (hF : FirstOrder.Language.IsFraisseLimit K M)
    (hlf : IsLocallyFiniteStructure L M)
    (hnon : ∃ A ∈ K, ¬ Subsingleton (A ≃[L] A)) :
    ¬ TauCeti.IsExtremelyAmenable (M ≃[L] M) := by
  rw [kptTheorem_extremelyAmenable_iff_rigidRamsey hF hlf]
  rintro ⟨hrig, -⟩
  obtain ⟨A, hA, hnot⟩ := hnon
  exact hnot (hrig A hA)

/-- **Non-rigidity witness on `Fin 2` in `Language.empty`**: the swap automorphism makes
`Fin 2 ≃[Language.empty] Fin 2` nontrivial. -/
theorem fin2_empty_nontrivial_aut :
    let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
    Nontrivial (Fin 2 ≃[Language.empty] Fin 2) ∧
      ¬ Subsingleton (Fin 2 ≃[Language.empty] Fin 2) := by
  let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
  let swap01 : Fin 2 ≃[Language.empty] Fin 2 :=
    ⟨_root_.Equiv.swap 0 1, fun f ↦ Empty.elim f, fun r ↦ Empty.elim r⟩
  have hne : swap01 ≠ 1 := fun h ↦ by
    have h0 := DFunLike.congr_fun h 0
    change _root_.Equiv.swap (0 : Fin 2) 1 0 = 0 at h0
    simp at h0
  exact ⟨⟨⟨swap01, 1, hne⟩⟩, fun hs ↦ hne (hs.elim swap01 1)⟩

/-- **Negative KPT witness from non-rigidity**: `ℕ ≃[Language.empty] ℕ` is not extremely amenable
(and lacks the compact fixed-point property) because `Fin 2` lies in the age of `(ℕ, =)` and is
not rigid. -/
theorem nat_empty_not_extremelyAmenable_of_nonRigid :
    let _ : Language.empty.Structure ℕ := Language.emptyStructure
    ¬ TauCeti.IsExtremelyAmenable (ℕ ≃[Language.empty] ℕ) ∧
      ¬ HasCompactFixedPointProperty (ℕ ≃[Language.empty] ℕ) := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
  have hnot : ¬ TauCeti.IsExtremelyAmenable (ℕ ≃[Language.empty] ℕ) :=
    not_isExtremelyAmenable_of_nonRigid_age
      (Language.empty.isFraisseLimit_of_countable_infinite ℕ)
      (IsLocallyFiniteStructure.of_isRelational Language.empty ℕ)
      ⟨Bundled.mk (Fin 2), show Finite (Fin 2) from inferInstance, fin2_empty_nontrivial_aut.2⟩
  exact ⟨hnot, fun hFP ↦ hnot (isExtremelyAmenable_iff_hasCompactFixedPointProperty.mpr hFP)⟩

end RigidityAndKPT

/-! ### 3. `FinLinOrd` via Classical Finite Ramsey and Extreme Amenability of `Aut(ℚ, <)` -/

section FinLinOrdAndRat

/-- The class `FinLinOrd` of finite strict linear orders in universe `w` as `Language.strictOrder`
structures modeling `strictLinearOrderTheory Language.strictOrder`. -/
def finiteStrictLinearOrderClass : Set (Bundled.{w} Language.strictOrder.Structure) :=
  {M | Finite M ∧ M ⊨ Language.strictLinearOrderTheory Language.strictOrder}

/-- Definitional unfolding of `finiteStrictLinearOrderClass`. -/
theorem finiteStrictLinearOrderClass_def :
    finiteStrictLinearOrderClass.{w} =
      {M : Bundled.{w} Language.strictOrder.Structure |
        Finite M ∧ M ⊨ Language.strictLinearOrderTheory Language.strictOrder} := by
  unfold finiteStrictLinearOrderClass; rfl

/-- Membership characterization for `finiteStrictLinearOrderClass`. -/
@[simp, grind =]
theorem mem_finiteStrictLinearOrderClass_iff
    (M : Bundled.{w} Language.strictOrder.Structure) :
    M ∈ finiteStrictLinearOrderClass.{w} ↔
      Finite M ∧ M ⊨ Language.strictLinearOrderTheory Language.strictOrder := by
  rw [finiteStrictLinearOrderClass_def]; rfl

private theorem strictLinearOrderTheory_of_embedding {N M : Type*}
    [Language.strictOrder.Structure N] [Language.strictOrder.Structure M]
    (hM : M ⊨ Language.strictLinearOrderTheory Language.strictOrder)
    (f : N ↪[Language.strictOrder] M) :
    N ⊨ Language.strictLinearOrderTheory Language.strictOrder := by
  let _ : LT M := Language.ltOfStructure Language.strictOrder M
  let _ : LT N := Language.ltOfStructure Language.strictOrder N
  have hstoM : IsStrictTotalOrder M (· < ·) :=
    (Language.model_strictLinearOrderTheory_iff (L := Language.strictOrder) (M := M)).mp hM
  have hf_lt : ∀ x y : N, x < y ↔ f x < f y := fun x y ↦ by
    change RelMap (IsStrictOrdered.ltSymb : Language.strictOrder.Relations 2) ![x, y] ↔
      RelMap (IsStrictOrdered.ltSymb : Language.strictOrder.Relations 2) ![f x, f y]
    have hcomp : f ∘ ![x, y] = ![f x, f y] := by funext i; fin_cases i <;> rfl
    rw [← hcomp, f.map_rel]
  have h1 := Function.Injective.isStrictTotalOrder_onFun f.injective (r := (· < ·))
  exact (Language.model_strictLinearOrderTheory_iff (L := Language.strictOrder) (M := N)).mpr
    { irrefl := fun x hx ↦ h1.irrefl x ((hf_lt x x).mp hx)
      trans := fun x y z hxy hyz ↦
        (hf_lt x z).mpr (h1.trans x y z ((hf_lt x y).mp hxy) ((hf_lt y z).mp hyz))
      trichotomous := fun x y hxy hyx ↦
        h1.trichotomous x y (fun h ↦ hxy ((hf_lt x y).mpr h))
          (fun h ↦ hyx ((hf_lt y x).mpr h)) }

private theorem strictLinearOrderTheory_of_linearOrder_embedding {N M : Type*}
    [Language.strictOrder.Structure N] [LinearOrder M]
    (f : @Language.Embedding Language.strictOrder N M _ (Language.strictOrderStructure M)) :
    N ⊨ Language.strictLinearOrderTheory Language.strictOrder :=
  let _ := Language.strictOrderStructure M
  strictLinearOrderTheory_of_embedding Language.model_strictLinearOrderTheory f

/-- `finiteStrictLinearOrderClass` is closed under `Language.strictOrder`-isomorphism. -/
theorem isIsoClosed_finiteStrictLinearOrderClass :
    IsIsoClosed Language.strictOrder finiteStrictLinearOrderClass.{w} := by
  rw [isIsoClosed_iff]
  rintro M N hM ⟨e⟩
  obtain ⟨hfin, hmod⟩ := (mem_finiteStrictLinearOrderClass_iff M).mp hM
  let _ : Finite M := hfin
  exact (mem_finiteStrictLinearOrderClass_iff N).mpr
    ⟨Finite.of_equiv M e.toEquiv, strictLinearOrderTheory_of_embedding hmod e.symm.toEmbedding⟩

/-- Base Fraïssé properties of `finiteStrictLinearOrderClass` (nonemptiness, finite generation, and
essential countability). -/
theorem finiteStrictLinearOrderClass_base_properties :
    finiteStrictLinearOrderClass.{w}.Nonempty ∧
      (∀ M ∈ finiteStrictLinearOrderClass.{w}, Structure.FG Language.strictOrder M) ∧
      (Quotient.mk' '' finiteStrictLinearOrderClass.{w}).Countable := by
  classical
  refine ⟨?_, fun M hM ↦ ?_, ?_⟩
  · let _ := Language.strictOrderStructure (ULift.{w} Unit)
    exact ⟨Bundled.mk (ULift.{w} Unit), (mem_finiteStrictLinearOrderClass_iff _).mpr
      ⟨inferInstance, Language.model_strictLinearOrderTheory⟩⟩
  · have _ : Finite M := ((mem_finiteStrictLinearOrderClass_iff M).mp hM).1
    exact Structure.FG.of_finite
  · let rep : ℕ → Quotient (Language.equivSetoid (L := Language.strictOrder)) := fun n ↦
      let _ := Language.strictOrderStructure (ULift.{w} (Fin n))
      ⟦Bundled.mk (ULift.{w} (Fin n))⟧
    refine (Set.countable_range rep).mono ?_
    rintro _ ⟨M, hM, rfl⟩
    obtain ⟨hfin, _⟩ := (mem_finiteStrictLinearOrderClass_iff M).mp hM
    have _ : Fintype M := Fintype.ofFinite M
    let _ : LinearOrder M :=
      Language.linearOrderOfModelStrictLinearOrder Language.strictOrder M
    let isoFin := Fintype.orderIsoFinOfCardEq M rfl
    let e : ULift.{w} (Fin (Fintype.card M)) ≃o M :=
      ⟨_root_.Equiv.ulift.trans isoFin.toEquiv, fun {_ _} ↦ isoFin.map_rel_iff⟩
    let _ := Language.strictOrderStructure (ULift.{w} (Fin (Fintype.card M)))
    have eL : ULift.{w} (Fin (Fintype.card M)) ≃[Language.strictOrder] M :=
      { toEquiv := e.toEquiv
        map_fun' := fun f ↦ Empty.elim f
        map_rel' := fun {k} R x ↦ by
          obtain ⟨rfl, hR⟩ := Language.strictOrder.rel_eq_ltSymb R
          cases hR
          change RelMap (IsStrictOrdered.ltSymb : Language.strictOrder.Relations 2) (e ∘ x) ↔
            RelMap (IsStrictOrdered.ltSymb : Language.strictOrder.Relations 2) x
          rw [Language.relMap_ltSymb, Language.relMap_ltSymb]
          exact e.lt_iff_lt }
    exact ⟨Fintype.card M, Quotient.sound ⟨eL⟩⟩

/-- `finiteStrictLinearOrderClass` satisfies the hereditary property (HP). -/
theorem hasHereditaryProperty_finiteStrictLinearOrderClass :
    HasHereditaryProperty Language.strictOrder finiteStrictLinearOrderClass.{w} := by
  rw [hasHereditaryProperty_iff]
  intro M N hM _ ⟨f⟩
  obtain ⟨hMfin, hMmod⟩ := (mem_finiteStrictLinearOrderClass_iff M).mp hM
  have _ : Finite M := hMfin
  exact (mem_finiteStrictLinearOrderClass_iff N).mpr
    ⟨Finite.of_injective f f.injective, strictLinearOrderTheory_of_embedding hMmod f⟩

/-- Every finite strict linear order in `finiteStrictLinearOrderClass` is rigid. -/
theorem finiteStrictLinearOrderClass_isRigid :
    ∀ A ∈ finiteStrictLinearOrderClass.{w},
      Subsingleton (A ≃[Language.strictOrder] A) := by
  intro A hA
  obtain ⟨hfin, hmod⟩ := (mem_finiteStrictLinearOrderClass_iff A).mp hA
  have _ : Finite A := hfin
  let _ : LT A := Language.ltOfStructure Language.strictOrder A
  have hsto : IsStrictTotalOrder A (· < ·) :=
    (Language.model_strictLinearOrderTheory_iff (L := Language.strictOrder) (M := A)).mp hmod
  have hord : IsLinearlyOrderedRel (IsStrictOrdered.ltSymb : Language.strictOrder.Relations 2) A :=
    (isLinearlyOrderedRel_iff (lt := (IsStrictOrdered.ltSymb : Language.strictOrder.Relations 2))
      (M := A)).mpr ⟨hsto.irrefl, hsto.trans, fun x y hne ↦ by
        by_cases hxy : x < y
        · exact Or.inl hxy
        · by_cases hyx : y < x
          · exact Or.inr hyx
          · exact False.elim (hne (hsto.trichotomous x y hxy hyx))⟩
  exact subsingleton_equiv_of_isLinearlyOrderedRel
    (IsStrictOrdered.ltSymb : Language.strictOrder.Relations 2) A hord

private lemma finStrictOrder_of_orderEmbedding {A B : Type*} [LinearOrder A] [LinearOrder B]
    [Language.strictOrder.Structure A] [Language.strictOrder.Structure B]
    [StrictOrderedStructure Language.strictOrder A]
    [StrictOrderedStructure Language.strictOrder B]
    (f : A ↪[Language.strictOrder] B) : StrictMono f := fun a b hab ↦ by
  have hcomp : f ∘ ![a, b] = ![f a, f b] := by funext i; fin_cases i <;> rfl
  have hrel : RelMap (IsStrictOrdered.ltSymb : Language.strictOrder.Relations 2) ![a, b] :=
    (Language.relMap_ltSymb ![a, b]).mpr hab
  have hrel' := (f.map_rel IsStrictOrdered.ltSymb ![a, b]).mpr hrel
  rw [hcomp, Language.relMap_ltSymb] at hrel'
  exact hrel'

/-- `finiteStrictLinearOrderClass` satisfies the joint embedding property (JEP). -/
theorem hasJointEmbedding_finiteStrictLinearOrderClass :
    HasJointEmbedding Language.strictOrder finiteStrictLinearOrderClass.{w} := by
  classical
  rw [hasJointEmbedding_iff]
  intro M N hM hN
  obtain ⟨hMfin, _⟩ := (mem_finiteStrictLinearOrderClass_iff M).mp hM
  obtain ⟨hNfin, _⟩ := (mem_finiteStrictLinearOrderClass_iff N).mp hN
  have _ : Fintype M := Fintype.ofFinite M
  have _ : Fintype N := Fintype.ofFinite N
  let _ : LinearOrder M := Language.linearOrderOfModelStrictLinearOrder Language.strictOrder M
  let _ : LinearOrder N := Language.linearOrderOfModelStrictLinearOrder Language.strictOrder N
  let k := max (Fintype.card M) (Fintype.card N)
  let P := ULift.{w} (Fin k)
  let strP := Language.strictOrderStructure P
  let _ := strP
  have hP : (⟨P, strP⟩ : Bundled.{w} Language.strictOrder.Structure) ∈
      finiteStrictLinearOrderClass.{w} :=
    (mem_finiteStrictLinearOrderClass_iff _).mpr
      ⟨inferInstance, Language.model_strictLinearOrderTheory⟩
  let castLEOrd {m n : ℕ} (h : m ≤ n) : Fin m ↪o Fin n := ⟨Fin.castLEEmb h, Iff.rfl⟩
  let uliftIso : Fin k ≃o P := ⟨_root_.Equiv.ulift.symm, Iff.rfl⟩
  let eM : M ↪o P := ((Fintype.orderIsoFinOfCardEq M rfl).symm.toOrderEmbedding.trans
    (castLEOrd (le_max_left _ _))).trans uliftIso.toOrderEmbedding
  let eN : N ↪o P := ((Fintype.orderIsoFinOfCardEq N rfl).symm.toOrderEmbedding.trans
    (castLEOrd (le_max_right _ _))).trans uliftIso.toOrderEmbedding
  exact ⟨⟨P, strP⟩, hP, ⟨Language.strictOrder.embeddingOfOrderEmbedding eM⟩,
    ⟨Language.strictOrder.embeddingOfOrderEmbedding eN⟩⟩

/-- **Structural Ramsey Property of `FinLinOrd` from Classical Finite Ramsey**: directly from
`Finset.exists_isHypergraphRamsey`, for any `A, B ∈ finiteStrictLinearOrderClass` and `r : ℕ`,
there exists `C ∈ finiteStrictLinearOrderClass` witnessing
`PartitionArrow Language.strictOrder A B C r`. -/
theorem partitionArrow_fin_strictOrder_of_ramsey_fin
    (A B : Bundled.{w} Language.strictOrder.Structure)
    (hA : A ∈ finiteStrictLinearOrderClass.{w})
    (hB : B ∈ finiteStrictLinearOrderClass.{w})
    {r : ℕ} :
    ∃ C ∈ finiteStrictLinearOrderClass.{w},
      PartitionArrow Language.strictOrder A B C r := by
  classical
  obtain ⟨hAfin, _⟩ := (mem_finiteStrictLinearOrderClass_iff A).mp hA
  obtain ⟨hBfin, _⟩ := (mem_finiteStrictLinearOrderClass_iff B).mp hB
  have _ : Fintype A := Fintype.ofFinite A
  have _ : Fintype B := Fintype.ofFinite B
  let _ : LinearOrder A := Language.linearOrderOfModelStrictLinearOrder Language.strictOrder A
  let _ : LinearOrder B := Language.linearOrderOfModelStrictLinearOrder Language.strictOrder B
  let a : ℕ := Fintype.card A
  let b : ℕ := Fintype.card B
  obtain ⟨R, hR⟩ := Finset.exists_isHypergraphRamsey a (fun _ : Fin r ↦ b)
  let Ccarrier := ULift.{w} (Fin R)
  let strC := Language.strictOrderStructure Ccarrier
  let _ := strC
  let C : Bundled.{w} Language.strictOrder.Structure := ⟨Ccarrier, strC⟩
  have hC : C ∈ finiteStrictLinearOrderClass.{w} :=
    (mem_finiteStrictLinearOrderClass_iff _).mpr
      ⟨inferInstance, Language.model_strictLinearOrderTheory⟩
  refine ⟨C, hC, fun χ ↦ ?_⟩
  let eA : A ≃o Fin a := (Fintype.orderIsoFinOfCardEq A rfl).symm
  let eB : B ≃o Fin b := (Fintype.orderIsoFinOfCardEq B rfl).symm
  let uliftIso : Fin R ≃o Ccarrier := ⟨_root_.Equiv.ulift.symm, Iff.rfl⟩
  let embOfSubset (s : Finset (Fin R)) (hs : s.card = a) : A ↪[Language.strictOrder] C :=
    Language.strictOrder.embeddingOfOrderEmbedding
      ((eA.toOrderEmbedding.trans (s.orderEmbOfFin hs)).trans uliftIso.toOrderEmbedding)
  let f : {s : Finset (Fin R) // s.card = a} → Fin r := fun s ↦ χ (embOfSubset s.1 s.2)
  obtain ⟨col, H, hH_card, hH_mono⟩ := Finset.isHypergraphRamsey_iff.mp hR f
  let βOrd : B ↪o Ccarrier :=
    (eB.toOrderEmbedding.trans (H.orderEmbOfFin hH_card)).trans uliftIso.toOrderEmbedding
  let β : B ↪[Language.strictOrder] C := Language.strictOrder.embeddingOfOrderEmbedding βOrd
  refine ⟨β, fun α₁ α₂ ↦ ?_⟩
  have hcol_eq : ∀ α : A ↪[Language.strictOrder] B, χ (β.comp α) = col := fun α ↦ by
    let g : A ↪[Language.strictOrder] C := β.comp α
    let s : Finset (Fin R) := Finset.univ.image fun x : A ↦ (g x).down
    have hs_inj : Function.Injective (fun x : A ↦ (g x).down) :=
      ULift.down_injective.comp g.injective
    have hs_card : s.card = a := by
      rw [Finset.card_image_of_injective _ hs_inj, Finset.card_univ]
    have hs_sub : s ⊆ H := by
      rintro z hz
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.orderEmbOfFin_mem H hH_card (eB (α x))
    have hg_strict : StrictMono g := finStrictOrder_of_orderEmbedding g
    have hcomp_eq : (fun i : Fin a ↦ (g (eA.symm i)).down) = s.orderEmbOfFin hs_card :=
      Finset.orderEmbOfFin_unique hs_card
        (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
        (fun i j hij ↦ hg_strict (eA.symm.strictMono hij))
    have hemb_eq : g = embOfSubset s hs_card := FirstOrder.Language.Embedding.ext fun x ↦ by
      have hval := congrFun hcomp_eq (eA x)
      simp only [eA.symm_apply_apply] at hval
      exact ULift.down_injective hval
    rw [show β.comp α = embOfSubset s hs_card from hemb_eq]
    exact Finset.isUniformMono_iff.mp hH_mono s hs_card hs_sub
  exact (hcol_eq α₁).trans (hcol_eq α₂).symm

/-- `finiteStrictLinearOrderClass` is a Ramsey class (`IsRamseyClass`). -/
theorem finiteStrictLinearOrderClass_isRamseyClass :
    IsRamseyClass finiteStrictLinearOrderClass.{w} :=
  fun _ _ _ hA _ hB ↦ partitionArrow_fin_strictOrder_of_ramsey_fin _ _ hA hB

/-- `finiteStrictLinearOrderClass` is a substructure Ramsey class (`IsSubstructureRamseyClass`). -/
theorem finiteStrictLinearOrderClass_isSubstructureRamseyClass :
    IsSubstructureRamseyClass finiteStrictLinearOrderClass.{w} :=
  (isSubstructureRamseyClass_iff_isRamseyClass_of_rigid
    finiteStrictLinearOrderClass_isRigid).mpr finiteStrictLinearOrderClass_isRamseyClass

/-- `finiteStrictLinearOrderClass` satisfies the amalgamation property (AP) via Nešetřil's
theorem. -/
theorem hasAmalgamationProperty_finiteStrictLinearOrderClass :
    HasAmalgamationProperty Language.strictOrder finiteStrictLinearOrderClass.{w} := by
  rw [hasAmalgamationProperty_iff_amalgamation]
  exact IsRamseyClass.amalgamation_of_jointEmbedding
    ((hasJointEmbedding_iff_jointEmbedding _ _).mp hasJointEmbedding_finiteStrictLinearOrderClass)
    finiteStrictLinearOrderClass_isRamseyClass

/-- `finiteStrictLinearOrderClass` is a Fraïssé class (`IsFraisseClass`). -/
theorem isFraisseClass_finiteStrictLinearOrderClass :
    IsFraisseClass Language.strictOrder finiteStrictLinearOrderClass.{w} := by
  rw [isFraisseClass_iff]
  exact ⟨finiteStrictLinearOrderClass_base_properties.1,
    finiteStrictLinearOrderClass_base_properties.2.1,
    finiteStrictLinearOrderClass_base_properties.2.2,
    hasHereditaryProperty_finiteStrictLinearOrderClass,
    hasJointEmbedding_finiteStrictLinearOrderClass,
    hasAmalgamationProperty_finiteStrictLinearOrderClass⟩

/-- The age of `(ℚ, <)` in `Language.strictOrder` equals `finiteStrictLinearOrderClass.{0}`. -/
theorem rat_strictOrder_age_eq :
    let _ : Language.strictOrder.Structure ℚ := Language.strictOrderStructure ℚ
    Language.strictOrder.age ℚ = finiteStrictLinearOrderClass.{0} := by
  let _ : Language.strictOrder.Structure ℚ := Language.strictOrderStructure ℚ
  ext A
  rw [mem_finiteStrictLinearOrderClass_iff]
  constructor
  · rintro ⟨hAfg, ⟨e⟩⟩
    have _ : Finite A :=
      (IsLocallyFiniteStructure.of_isRelational Language.strictOrder ℚ).finite_of_mem_age
        ⟨hAfg, ⟨e⟩⟩
    exact ⟨‹Finite A›, strictLinearOrderTheory_of_linearOrder_embedding e⟩
  · rintro ⟨hAfin, _⟩
    have _ : Fintype A := Fintype.ofFinite A
    let _ : LinearOrder A := Language.linearOrderOfModelStrictLinearOrder Language.strictOrder A
    let eA : A ≃o Fin (Fintype.card A) := (Fintype.orderIsoFinOfCardEq A rfl).symm
    let finNat : Fin (Fintype.card A) ↪o ℕ := ⟨⟨Fin.val, Fin.val_injective⟩, Iff.rfl⟩
    let natRat : ℕ ↪o ℚ := ⟨⟨Nat.cast, Nat.cast_injective⟩, Nat.cast_le⟩
    exact ⟨Structure.FG.of_finite, ⟨Language.strictOrder.embeddingOfOrderEmbedding
      ((eA.toOrderEmbedding.trans finNat).trans natRat)⟩⟩

/-- `(ℚ, <)` (`Language.strictOrderStructure ℚ`) is locally finite, ultrahomogeneous, and the
Fraïssé limit of `finiteStrictLinearOrderClass.{0}`. -/
theorem rat_strictOrder_isFraisseLimit :
    let _ : Language.strictOrder.Structure ℚ := Language.strictOrderStructure ℚ
    IsLocallyFiniteStructure Language.strictOrder ℚ ∧
      Language.strictOrder.IsUltrahomogeneous ℚ ∧
      Language.IsFraisseLimit finiteStrictLinearOrderClass.{0} ℚ := by
  let _ : Language.strictOrder.Structure ℚ := Language.strictOrderStructure ℚ
  have hlf : IsLocallyFiniteStructure Language.strictOrder ℚ :=
    IsLocallyFiniteStructure.of_isRelational Language.strictOrder ℚ
  have hUH : Language.strictOrder.IsUltrahomogeneous ℚ :=
    (isUltrahomogeneous_iff_lang Language.strictOrder ℚ).mp
      rat_strictOrder_ultrahomogeneous_and_unique.{0}.1
  exact ⟨hlf, hUH, ⟨hUH, rat_strictOrder_age_eq⟩⟩

/-- Canonical topological group isomorphism `(M ≃[Language.strictOrder] M) ≃ₜ*
(M ≃[Language.order] M)` for any linear order `M`. -/
noncomputable def linearOrderStrictAutEquivOrderAut (M : Type w) [LinearOrder M] :
    let _ : Language.strictOrder.Structure M := Language.strictOrderStructure M
    let _ : Language.order.Structure M := Language.orderStructure M
    (M ≃[Language.strictOrder] M) ≃ₜ* (M ≃[Language.order] M) :=
  let _ : Language.strictOrder.Structure M := Language.strictOrderStructure M
  let _ : Language.order.Structure M := Language.orderStructure M
  { toFun := fun g ↦
      { toEquiv := g.toEquiv
        map_fun' := fun f ↦ Empty.elim f
        map_rel' := fun {n} r x ↦ by
          obtain rfl : n = 2 := by cases r; rfl
          obtain rfl : r = leSymb := Language.order.relation_eq_leSymb r
          have hlt : ∀ a b : M, g a < g b ↔ a < b := fun a b ↦ by
            have hcomp : g ∘ ![a, b] = ![g a, g b] := by funext i; fin_cases i <;> rfl
            change RelMap (IsStrictOrdered.ltSymb : Language.strictOrder.Relations 2) ![g a, g b] ↔
              RelMap (IsStrictOrdered.ltSymb : Language.strictOrder.Relations 2) ![a, b]
            rw [← hcomp]; exact g.map_rel IsStrictOrdered.ltSymb ![a, b]
          change g (x 0) ≤ g (x 1) ↔ x 0 ≤ x 1
          rw [← not_lt, ← not_lt, hlt (x 1) (x 0)] }
    invFun := fun h ↦
      { toEquiv := h.toEquiv
        map_fun' := fun f ↦ Empty.elim f
        map_rel' := fun {n} r x ↦ by
          obtain ⟨rfl, hr⟩ := Language.strictOrder.rel_eq_ltSymb r; cases hr
          have hle : ∀ a b : M, h a ≤ h b ↔ a ≤ b := fun a b ↦ by
            have hcomp : h ∘ ![a, b] = ![h a, h b] := by funext i; fin_cases i <;> rfl
            change RelMap (leSymb : Language.order.Relations 2) ![h a, h b] ↔
              RelMap (leSymb : Language.order.Relations 2) ![a, b]
            rw [← hcomp]; exact h.map_rel leSymb ![a, b]
          change h (x 0) < h (x 1) ↔ x 0 < x 1
          rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hle (x 0) (x 1), hle (x 1) (x 0)] }
    left_inv := fun _ ↦ FirstOrder.Language.Equiv.ext fun _ ↦ rfl
    right_inv := fun _ ↦ FirstOrder.Language.Equiv.ext fun _ ↦ rfl
    map_mul' := fun _ _ ↦ FirstOrder.Language.Equiv.ext fun _ ↦ rfl
    continuous_toFun := PaperLib.FirstOrder.Language.Equiv.continuous_iff_apply.2 fun a ↦
      PaperLib.FirstOrder.Language.Equiv.continuous_apply a
    continuous_invFun := PaperLib.FirstOrder.Language.Equiv.continuous_iff_apply.2 fun a ↦
      PaperLib.FirstOrder.Language.Equiv.continuous_apply a }

/-- Pointwise forward evaluation of `linearOrderStrictAutEquivOrderAut`. -/
@[simp, grind =]
theorem linearOrderStrictAutEquivOrderAut_apply (M : Type w) [LinearOrder M]
    (g : @Language.Equiv Language.strictOrder M M
      (Language.strictOrderStructure M) (Language.strictOrderStructure M)) (x : M) :
    linearOrderStrictAutEquivOrderAut M g x = g x := by
  unfold linearOrderStrictAutEquivOrderAut; rfl

/-- Pointwise inverse evaluation of `linearOrderStrictAutEquivOrderAut`. -/
@[simp, grind =]
theorem linearOrderStrictAutEquivOrderAut_symm_apply (M : Type w) [LinearOrder M]
    (h : @Language.Equiv Language.order M M
      (Language.orderStructure M) (Language.orderStructure M)) (x : M) :
    (linearOrderStrictAutEquivOrderAut M).symm h x = h x := by
  unfold linearOrderStrictAutEquivOrderAut; rfl

/-- Canonical topological group isomorphism `(ℚ ≃[Language.strictOrder] ℚ) ≃ₜ*
(ℚ ≃[Language.order] ℚ)`. -/
noncomputable def ratStrictOrderAutEquivOrderAut :
    let _ : Language.strictOrder.Structure ℚ := Language.strictOrderStructure ℚ
    let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
    (ℚ ≃[Language.strictOrder] ℚ) ≃ₜ* (ℚ ≃[Language.order] ℚ) :=
  linearOrderStrictAutEquivOrderAut ℚ

/-- Pointwise forward evaluation of `ratStrictOrderAutEquivOrderAut`. -/
@[simp, grind =]
theorem ratStrictOrderAutEquivOrderAut_apply
    (g : @Language.Equiv Language.strictOrder ℚ ℚ
      (Language.strictOrderStructure ℚ) (Language.strictOrderStructure ℚ)) (x : ℚ) :
    ratStrictOrderAutEquivOrderAut g x = g x := by
  unfold ratStrictOrderAutEquivOrderAut; exact linearOrderStrictAutEquivOrderAut_apply ℚ g x

/-- Pointwise inverse evaluation of `ratStrictOrderAutEquivOrderAut`. -/
@[simp, grind =]
theorem ratStrictOrderAutEquivOrderAut_symm_apply
    (h : @Language.Equiv Language.order ℚ ℚ
      (Language.orderStructure ℚ) (Language.orderStructure ℚ)) (x : ℚ) :
    ratStrictOrderAutEquivOrderAut.symm h x = h x := by
  unfold ratStrictOrderAutEquivOrderAut
  exact linearOrderStrictAutEquivOrderAut_symm_apply ℚ h x

/-- **Pestov's Extreme Amenability Theorem for `Aut(ℚ, <)`**: `ℚ ≃[Language.strictOrder] ℚ`
(equipped with `AutTopology`) is extremely amenable, satisfies the compact Hausdorff fixed-point
property, and is isomorphic as a topological group to `ℚ ≃[Language.order] ℚ` (which is likewise
extremely amenable), deduced directly from classical finite Ramsey's theorem and the full KPT
correspondence. -/
theorem rationalLinearOrder_autQ_extremelyAmenable :
    let _ : Language.strictOrder.Structure ℚ := Language.strictOrderStructure ℚ
    let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
    TauCeti.IsExtremelyAmenable (ℚ ≃[Language.strictOrder] ℚ) ∧
      HasCompactFixedPointProperty (ℚ ≃[Language.strictOrder] ℚ) ∧
      TauCeti.IsExtremelyAmenable (ℚ ≃[Language.order] ℚ) ∧
      Nonempty ((ℚ ≃[Language.strictOrder] ℚ) ≃ₜ* (ℚ ≃[Language.order] ℚ)) := by
  let _ : Language.strictOrder.Structure ℚ := Language.strictOrderStructure ℚ
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  obtain ⟨hlf, _, hF⟩ := rat_strictOrder_isFraisseLimit
  have hEA : TauCeti.IsExtremelyAmenable (ℚ ≃[Language.strictOrder] ℚ) :=
    (kptTheorem_extremelyAmenable_iff_rigidRamsey hF hlf).mpr
      ⟨finiteStrictLinearOrderClass_isRigid,
        finiteStrictLinearOrderClass_isSubstructureRamseyClass⟩
  exact ⟨hEA, isExtremelyAmenable_iff_hasCompactFixedPointProperty.mp hEA,
    TopologicalGroup.IsExtremelyAmenable.of_continuousMulEquiv hEA ratStrictOrderAutEquivOrderAut,
    ⟨ratStrictOrderAutEquivOrderAut⟩⟩

/-- Direct single-statement form of extreme amenability for `(ℚ, <)`. -/
theorem isExtremelyAmenable_aut_rat_strictOrder :
    let _ : Language.strictOrder.Structure ℚ := Language.strictOrderStructure ℚ
    TauCeti.IsExtremelyAmenable (ℚ ≃[Language.strictOrder] ℚ) :=
  rationalLinearOrder_autQ_extremelyAmenable.1

/-- **Ultrahomogeneity separation witness on `(ℤ, <)`**: `(ℤ, <)` is locally finite with age
equal to `finiteStrictLinearOrderClass.{0}` (a rigid Ramsey class), yet `(ℤ, <)` is neither
ultrahomogeneous nor extremely amenable (indeed `Aut(ℤ, <)` acts continuously and fixed-point-freely
on `Bool`). -/
theorem int_strictOrder_not_ultrahomogeneous_and_not_extremelyAmenable :
    let _ : Language.strictOrder.Structure ℤ := Language.strictOrderStructure ℤ
    Language.strictOrder.age ℤ = finiteStrictLinearOrderClass.{0} ∧
      ¬ Language.strictOrder.IsUltrahomogeneous ℤ ∧
      ¬ TauCeti.IsExtremelyAmenable (ℤ ≃[Language.strictOrder] ℤ) := by
  let _ : Language.strictOrder.Structure ℤ := Language.strictOrderStructure ℤ
  have hage : Language.strictOrder.age ℤ = finiteStrictLinearOrderClass.{0} := by
    ext A
    rw [mem_finiteStrictLinearOrderClass_iff]
    constructor
    · rintro ⟨hAfg, ⟨e⟩⟩
      have _ : Finite A :=
        (IsLocallyFiniteStructure.of_isRelational Language.strictOrder ℤ).finite_of_mem_age
          ⟨hAfg, ⟨e⟩⟩
      exact ⟨‹Finite A›, strictLinearOrderTheory_of_linearOrder_embedding e⟩
    · rintro ⟨hAfin, _⟩
      have _ : Fintype A := Fintype.ofFinite A
      let _ : LinearOrder A := Language.linearOrderOfModelStrictLinearOrder Language.strictOrder A
      let eA : A ≃o Fin (Fintype.card A) := (Fintype.orderIsoFinOfCardEq A rfl).symm
      let finInt : Fin (Fintype.card A) ↪o ℤ :=
        ⟨⟨fun i ↦ (i : ℤ), fun _ _ h ↦ Fin.ext (Int.ofNat.inj h)⟩,
          fun {i j} ↦ Int.ofNat_le.trans Fin.le_def.symm⟩
      exact ⟨Structure.FG.of_finite,
        ⟨Language.strictOrder.embeddingOfOrderEmbedding (eA.toOrderEmbedding.trans finInt)⟩⟩
  have hnotUH : ¬ Language.strictOrder.IsUltrahomogeneous ℤ := by
    intro hUH
    let S : Language.strictOrder.Substructure ℤ :=
      Substructure.closure Language.strictOrder ({0, 1} : Set ℤ)
    have hS_mem : ∀ x ∈ S, x = (0 : ℤ) ∨ x = (1 : ℤ) := fun x hx ↦ by
      change x ∈ (Substructure.closure Language.strictOrder ({0, 1} : Set ℤ) : Set ℤ) at hx
      rw [Substructure.closure_eq_of_isRelational] at hx
      simpa using hx
    let fFun : S → ℤ := fun x ↦ if x.1 = 0 then 0 else 2
    let f : S ↪[Language.strictOrder] ℤ :=
      { toFun := fFun
        inj' := fun x y h ↦ by
          rcases hS_mem x.1 x.2 with hx | hx <;> rcases hS_mem y.1 y.2 with hy | hy <;>
            simp_all [fFun, Subtype.ext_iff]
        map_fun' := fun fn ↦ Empty.elim fn
        map_rel' := fun {k} R xs ↦ by
          obtain ⟨rfl, hr⟩ := Language.strictOrder.rel_eq_ltSymb R; cases hr
          change fFun (xs 0) < fFun (xs 1) ↔ (xs 0).1 < (xs 1).1
          rcases hS_mem (xs 0).1 (xs 0).2 with hx | hx <;>
            rcases hS_mem (xs 1).1 (xs 1).2 with hy | hy <;> simp [fFun, hx, hy] }
    obtain ⟨g, hg⟩ := hUH S (Substructure.fg_closure (Set.toFinite _)) f
    have hg0 : g 0 = 0 := (DFunLike.congr_fun hg ⟨0, Substructure.subset_closure (by simp)⟩).symm
    have hg1 : g 1 = 2 := (DFunLike.congr_fun hg ⟨1, Substructure.subset_closure (by simp)⟩).symm
    have hg_strict : StrictMono g := fun a b hab ↦ by
      have hcomp : g ∘ ![a, b] = ![g a, g b] := by funext i; fin_cases i <;> rfl
      have hrel := (g.map_rel IsStrictOrdered.ltSymb ![a, b]).mpr
        ((Language.relMap_ltSymb ![a, b]).mpr hab)
      rw [hcomp, Language.relMap_ltSymb] at hrel; exact hrel
    obtain ⟨z, hz⟩ := g.surjective (1 : ℤ)
    rcases lt_trichotomy z 0 with hz0 | rfl | hz0
    · have := hg_strict hz0; rw [hz, hg0] at this; omega
    · rw [hg0] at hz; omega
    · rcases lt_trichotomy z 1 with hz1 | rfl | hz1
      · omega
      · rw [hg1] at hz; omega
      · have := hg_strict hz1; rw [hz, hg1] at this; omega
  have hnotEA : ¬ TauCeti.IsExtremelyAmenable (ℤ ≃[Language.strictOrder] ℤ) := by
    have hshift : ∀ (g : ℤ ≃[Language.strictOrder] ℤ) (x : ℤ), g x = x + g 0 := fun g ↦ by
      have hg_strict : StrictMono g := fun a b hab ↦ by
        have hcomp : g ∘ ![a, b] = ![g a, g b] := by funext i; fin_cases i <;> rfl
        have hrel := (g.map_rel IsStrictOrdered.ltSymb ![a, b]).mpr
          ((Language.relMap_ltSymb ![a, b]).mpr hab)
        rw [hcomp, Language.relMap_ltSymb] at hrel; exact hrel
      have hsucc : ∀ x : ℤ, g (x + 1) = g x + 1 := fun x ↦ by
        have h1 : g x + 1 ≤ g (x + 1) := Int.add_one_le_of_lt (hg_strict (Int.lt_succ x))
        by_contra hne
        obtain ⟨y, hy⟩ := g.surjective (g x + 1)
        have hxy : x < y := by
          rcases lt_trichotomy x y with h | rfl | h
          · exact h
          · omega
          · have := hg_strict h; omega
        have hyx1 : y < x + 1 := by
          rcases lt_trichotomy y (x + 1) with h | h | h
          · exact h
          · rw [h] at hy; omega
          · have := hg_strict h; omega
        omega
      intro x
      induction x using Int.induction_on with
      | zero => simp
      | succ n ih => have := hsucc n; omega
      | pred n ih =>
        have h := hsucc (-n - 1)
        simp only [sub_add_cancel] at h
        omega
    let act : MulAction (ℤ ≃[Language.strictOrder] ℤ) Bool :=
      { smul := fun g b ↦ if g 0 % 2 = 0 then b else !b
        one_smul := fun b ↦ by
          change (if (1 : ℤ ≃[Language.strictOrder] ℤ) 0 % 2 = 0 then b else !b) = b
          simp
        mul_smul := fun g₁ g₂ b ↦ by
          have hm : (g₁ * g₂) 0 = g₂ 0 + g₁ 0 := hshift g₁ (g₂ 0)
          change (if (g₁ * g₂) 0 % 2 = 0 then b else !b) =
            (if g₁ 0 % 2 = 0 then (if g₂ 0 % 2 = 0 then b else !b)
              else !(if g₂ 0 % 2 = 0 then b else !b))
          rw [hm]
          rcases Int.emod_two_eq_zero_or_one (g₁ 0) with h1 | h1 <;>
            rcases Int.emod_two_eq_zero_or_one (g₂ 0) with h2 | h2 <;>
            simp [Int.add_emod, h1, h2] }
    have hcont : @ContinuousSMul (ℤ ≃[Language.strictOrder] ℤ) Bool act.toSMul _ _ := by
      let _ : SMul (ℤ ≃[Language.strictOrder] ℤ) Bool := act.toSMul
      refine ⟨continuous_prod_of_discrete_right.2 fun b ↦ ?_⟩
      let _ : TopologicalSpace ℤ := ⊥
      have : DiscreteTopology ℤ := ⟨rfl⟩
      have hfac : (fun g : ℤ ≃[Language.strictOrder] ℤ ↦ act.smul g b) =
          (fun z : ℤ ↦ if z % 2 = 0 then b else !b) ∘ fun g ↦ g 0 := rfl
      change Continuous (fun g : ℤ ≃[Language.strictOrder] ℤ ↦ act.smul g b)
      rw [hfac]
      exact continuous_of_discreteTopology.comp
        (PaperLib.FirstOrder.Language.Equiv.continuous_apply 0)
    let sh : ℤ ≃[Language.strictOrder] ℤ :=
      { toEquiv := _root_.Equiv.addRight (1 : ℤ)
        map_fun' := fun f ↦ Empty.elim f
        map_rel' := fun {k} R x ↦ by
          obtain ⟨rfl, hr⟩ := Language.strictOrder.rel_eq_ltSymb R; cases hr
          change (x 0 + 1 < x 1 + 1) ↔ (x 0 < x 1); omega }
    exact @TopologicalGroup.not_isExtremelyAmenable_of_continuousAction_no_fixedPoint
      (ℤ ≃[Language.strictOrder] ℤ) _ _ _ Bool _ _ _ _ act hcont fun b ↦
      ⟨sh, by change (if (1 : ℤ) % 2 = 0 then b else !b) ≠ b; cases b <;> decide⟩
  exact ⟨hage, hnotUH, hnotEA⟩

end FinLinOrdAndRat

end PaperLib.ModelTheory.ScottKPTCooper
