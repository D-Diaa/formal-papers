/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Tree
public import Mathlib.ModelTheory.Graph

/-!
# Relational Structures: Homomorphic Equivalence, Cores, Trees, and Duality Pairs

This module develops foundational combinatorics and model-theoretic primitives for first-order
relational structures over arbitrary languages `L : FirstOrder.Language.{u, v}`:

1. **Homomorphism preorder and homomorphic equivalence**: `NonemptyHom L A B`
   (`Nonempty (A →[L] B)`) and `HomEquiv L A B` (`NonemptyHom L A B ∧ NonemptyHom L B A`),
   together with preorder and equivalence laws, universal characterizations (`A` and `B` admit
   homomorphisms from/to the same structures across universes), and congruence along `A ≃[L] B`.
2. **Cores and endomorphisms**: `IsCore L A` (`∀ S : L.Substructure A, HomEquiv L A S → S = ⊤`),
   characterization via surjectivity of all self-homomorphisms
   (`isCore_iff_forall_hom_self_surjective`), the finite-core automorphism theorem
   `IsCore.equiv_of_hom_self` / `IsCore.equivOfHomSelf` via periodic iteration `f^[m] = id`,
   isomorphism invariance `Equiv.isCore_iff`, and uniqueness of homomorphically equivalent finite
   cores up to isomorphism (`HomEquiv.nonempty_equiv_of_isCore`).
3. **Incidence multigraphs and tree structures**: `incidenceGraph L A` as a bipartite multigraph on
   `A ⊕ Σ (n : ℕ) (R : L.Relations n), { x : Fin n → A // RelMap R x }` with one edge per
   coordinate occurrence `(t, i)` (retaining repeated-coordinate edge multiplicities), bipartiteness
   `incidenceGraph_isBipartite`, isomorphism transport `Equiv.incidenceGraphIso`, and
   `IsTreeStructure L A` (`Nonempty A ∧ (incidenceGraph L A).IsTree`), together with
   tuple-injectivity (`IsTreeStructure.injective_of_relMap`) and failure for nonempty symmetric
   graphs.
4. **Small tree structures and duality pairs**: `vertexOne L` (one-vertex edgeless structure `V₁`)
   and `singletonRel S` (single-tuple structure `S₁` on `Fin k`), both proved to be cores and
   (for `k ≥ 1`) tree structures, together with `IsDualityPair L T D`, `IsDual L D T`, congruence
   under `HomEquiv`, strict separation witnesses, and the `(singletonRel adj, vertexOne graph)`
   duality pair.

## Main declarations

- `PaperLib.FirstOrder.Language.NonemptyHom`, `PaperLib.FirstOrder.Language.HomEquiv`:
  homomorphism preorder and homomorphic equivalence of `L`-structures across arbitrary carrier
  universes.
- `PaperLib.FirstOrder.Language.Hom.iterate`: iterated self-homomorphism on `A →[L] A`.
- `PaperLib.FirstOrder.Language.IsCore`, `PaperLib.FirstOrder.Language.IsCore.equivOfHomSelf`,
  `PaperLib.FirstOrder.Language.IsCore.equiv_of_hom_self`,
  `PaperLib.FirstOrder.Language.HomEquiv.nonempty_equiv_of_isCore`,
  `PaperLib.FirstOrder.Language.exists_isCore_substructure_of_finite`: cores, finite-core
  endomorphisms as automorphisms, uniqueness of finite cores up to isomorphism, and core retracts
  of finite structures.
- `PaperLib.FirstOrder.Language.incidenceGraph`,
  `PaperLib.FirstOrder.Language.incidenceGraph_isBipartite`,
  `PaperLib.FirstOrder.Language.Equiv.incidenceGraphIso`,
  `PaperLib.FirstOrder.Language.IsTreeStructure`,
  `PaperLib.FirstOrder.Language.IsTreeStructure.injective_of_relMap`,
  `PaperLib.FirstOrder.Language.not_isTreeStructure_graph_of_symm`: incidence multigraphs and tree
  structures.
- `PaperLib.FirstOrder.Language.vertexOne`, `PaperLib.FirstOrder.Language.singletonRel`,
  `PaperLib.FirstOrder.Language.isTreeStructure_vertexOne`,
  `PaperLib.FirstOrder.Language.isTreeStructure_singletonRel`: one-vertex and single-relation
  structures.
- `PaperLib.FirstOrder.Language.IsDualityPair`, `PaperLib.FirstOrder.Language.IsDual`,
  `PaperLib.FirstOrder.Language.isDualityPair_singletonRel_vertexOne`: duality pairs, duals, and
  witnesses.
-/

public section

universe w w' u v w₁ w₂ w₃ w₁' w₂'

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language Structure CategoryTheory
open scoped Graph

/-! ### 1. Homomorphism Preorder and Homomorphic Equivalence -/

section HomPreorder

variable (L : Language.{u, v})

/-- Existence of a first-order homomorphism `A →[L] B` between `L`-structures. -/
def NonemptyHom (A : Type w₁) (B : Type w₂) [L.Structure A] [L.Structure B] : Prop :=
  Nonempty (A →[L] B)

/-- Definitional equality for `PaperLib.FirstOrder.Language.NonemptyHom`. -/
theorem nonemptyHom_def (A : Type w₁) (B : Type w₂) [L.Structure A] [L.Structure B] :
    NonemptyHom L A B = Nonempty (A →[L] B) := by
  rfl

/-- Unfolding equivalence for `PaperLib.FirstOrder.Language.NonemptyHom`. -/
@[simp, grind =]
theorem nonemptyHom_iff (A : Type w₁) (B : Type w₂) [L.Structure A] [L.Structure B] :
    NonemptyHom L A B ↔ Nonempty (A →[L] B) :=
  Iff.rfl

/-- Every `L`-homomorphism witnesses `NonemptyHom`. -/
theorem Hom.nonemptyHom {L : Language.{u, v}} {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] (f : A →[L] B) : NonemptyHom L A B :=
  ⟨f⟩

/-- Every `L`-embedding witnesses `NonemptyHom`. -/
theorem Embedding.nonemptyHom {L : Language.{u, v}} {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] (f : A ↪[L] B) : NonemptyHom L A B :=
  ⟨f.toHom⟩

/-- Every `L`-isomorphism witnesses `NonemptyHom`. -/
theorem Equiv.nonemptyHom {L : Language.{u, v}} {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] (f : A ≃[L] B) : NonemptyHom L A B :=
  ⟨f.toHom⟩

/-- `NonemptyHom L` is reflexive. -/
theorem NonemptyHom.refl (A : Type w₁) [L.Structure A] : NonemptyHom L A A :=
  ⟨Hom.id L A⟩

variable {L}

/-- `NonemptyHom L` is transitive. -/
theorem NonemptyHom.trans {A : Type w₁} {B : Type w₂} {C : Type w₃}
    [L.Structure A] [L.Structure B] [L.Structure C]
    (hab : NonemptyHom L A B) (hbc : NonemptyHom L B C) : NonemptyHom L A C :=
  Nonempty.map2 (fun f g ↦ g.comp f) hab hbc

/-- Every substructure admits a homomorphism into its ambient structure via inclusion. -/
theorem Substructure.nonemptyHom_subtype {A : Type w₁} [L.Structure A] (S : L.Substructure A) :
    NonemptyHom L S A :=
  ⟨S.subtype.toHom⟩

/-- Every inclusion `S ≤ T` of substructures yields `NonemptyHom L S T`. -/
theorem Substructure.nonemptyHom_inclusion {A : Type w₁} [L.Structure A]
    {S T : L.Substructure A} (h : S ≤ T) : NonemptyHom L S T :=
  ⟨(Substructure.inclusion h).toHom⟩

/-- Transporting the domain of `NonemptyHom` along an `L`-isomorphism preserves `NonemptyHom`. -/
theorem NonemptyHom.congr_left {A : Type w₁} {B : Type w₂} {C : Type w₃}
    [L.Structure A] [L.Structure B] [L.Structure C] (e : A ≃[L] B) :
    NonemptyHom L A C ↔ NonemptyHom L B C :=
  ⟨fun h ↦ (Equiv.nonemptyHom e.symm).trans h, fun h ↦ (Equiv.nonemptyHom e).trans h⟩

/-- Transporting the codomain of `NonemptyHom` along an `L`-isomorphism preserves `NonemptyHom`. -/
theorem NonemptyHom.congr_right {A : Type w₁} {B : Type w₂} {C : Type w₃}
    [L.Structure A] [L.Structure B] [L.Structure C] (e : B ≃[L] C) :
    NonemptyHom L A B ↔ NonemptyHom L A C :=
  ⟨fun h ↦ h.trans (Equiv.nonemptyHom e), fun h ↦ h.trans (Equiv.nonemptyHom e.symm)⟩

variable (L)

/-- Two `L`-structures are homomorphically equivalent if each admits a homomorphism into the
other. -/
def HomEquiv (A : Type w₁) (B : Type w₂) [L.Structure A] [L.Structure B] : Prop :=
  NonemptyHom L A B ∧ NonemptyHom L B A

/-- Definitional equality for `PaperLib.FirstOrder.Language.HomEquiv`. -/
theorem homEquiv_def (A : Type w₁) (B : Type w₂) [L.Structure A] [L.Structure B] :
    HomEquiv L A B = (NonemptyHom L A B ∧ NonemptyHom L B A) := by
  rfl

/-- Unfolding equivalence for `PaperLib.FirstOrder.Language.HomEquiv`. -/
@[simp, grind =]
theorem homEquiv_iff (A : Type w₁) (B : Type w₂) [L.Structure A] [L.Structure B] :
    HomEquiv L A B ↔ NonemptyHom L A B ∧ NonemptyHom L B A :=
  Iff.rfl

/-- `HomEquiv L` is reflexive. -/
theorem HomEquiv.refl (A : Type w₁) [L.Structure A] : HomEquiv L A A :=
  ⟨NonemptyHom.refl L A, NonemptyHom.refl L A⟩

variable {L}

/-- `HomEquiv L` is symmetric. -/
theorem HomEquiv.symm {A : Type w₁} {B : Type w₂} [L.Structure A] [L.Structure B]
    (h : HomEquiv L A B) : HomEquiv L B A :=
  ⟨h.2, h.1⟩

/-- Symmetry equivalence for `HomEquiv`. -/
theorem homEquiv_comm {A : Type w₁} {B : Type w₂} [L.Structure A] [L.Structure B] :
    HomEquiv L A B ↔ HomEquiv L B A :=
  ⟨HomEquiv.symm, HomEquiv.symm⟩

/-- `HomEquiv L` is transitive. -/
theorem HomEquiv.trans {A : Type w₁} {B : Type w₂} {C : Type w₃}
    [L.Structure A] [L.Structure B] [L.Structure C]
    (hab : HomEquiv L A B) (hbc : HomEquiv L B C) : HomEquiv L A C :=
  ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩

/-- Isomorphic `L`-structures are homomorphically equivalent. -/
theorem Equiv.homEquiv {A : Type w₁} {B : Type w₂} [L.Structure A] [L.Structure B]
    (e : A ≃[L] B) : HomEquiv L A B :=
  ⟨Equiv.nonemptyHom e, Equiv.nonemptyHom e.symm⟩

/-- Transporting the left argument of `HomEquiv` along an `L`-isomorphism preserves `HomEquiv`. -/
theorem HomEquiv.congr_left {A : Type w₁} {B : Type w₂} {C : Type w₃}
    [L.Structure A] [L.Structure B] [L.Structure C] (e : A ≃[L] B) :
    HomEquiv L A C ↔ HomEquiv L B C :=
  and_congr (NonemptyHom.congr_left e) (NonemptyHom.congr_right e)

/-- Transporting the right argument of `HomEquiv` along an `L`-isomorphism preserves `HomEquiv`. -/
theorem HomEquiv.congr_right {A : Type w₁} {B : Type w₂} {C : Type w₃}
    [L.Structure A] [L.Structure B] [L.Structure C] (e : B ≃[L] C) :
    HomEquiv L A B ↔ HomEquiv L A C :=
  and_congr (NonemptyHom.congr_right e) (NonemptyHom.congr_left e)

/-- Homomorphic equivalence preserves incoming homomorphisms from any structure `C`. -/
theorem HomEquiv.nonemptyHom_left_congr {A : Type w₁} {B : Type w₂} (C : Type w₃)
    [L.Structure A] [L.Structure B] [L.Structure C] (h : HomEquiv L A B) :
    NonemptyHom L C A ↔ NonemptyHom L C B :=
  ⟨fun hca ↦ hca.trans h.1, fun hcb ↦ hcb.trans h.2⟩

/-- Homomorphic equivalence preserves outgoing homomorphisms to any structure `C`. -/
theorem HomEquiv.nonemptyHom_right_congr {A : Type w₁} {B : Type w₂} (C : Type w₃)
    [L.Structure A] [L.Structure B] [L.Structure C] (h : HomEquiv L A B) :
    NonemptyHom L A C ↔ NonemptyHom L B C :=
  ⟨fun hac ↦ h.2.trans hac, fun hbc ↦ h.1.trans hbc⟩

/-- Two structures are homomorphically equivalent iff they admit homomorphisms from the same
structures (living in the join universe `max w₁ w₂`). -/
theorem homEquiv_iff_forall_nonemptyHom_left {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] :
    HomEquiv L A B ↔
      ∀ (C : Type (max w₁ w₂)) [L.Structure C], NonemptyHom L C A ↔ NonemptyHom L C B := by
  refine ⟨fun h C _ ↦ h.nonemptyHom_left_congr C, fun h ↦ ?_⟩
  let uA := (_root_.Equiv.ulift.{w₂, w₁} (α := A)).symm.bundledInduced L
  let uB := (_root_.Equiv.ulift.{w₁, w₂} (α := B)).symm.bundledInduced L
  let eA : A ≃[L] uA := (_root_.Equiv.ulift.{w₂, w₁} (α := A)).symm.bundledInducedEquiv L
  let eB : B ≃[L] uB := (_root_.Equiv.ulift.{w₁, w₂} (α := B)).symm.bundledInducedEquiv L
  have hAB : NonemptyHom L A B :=
    (Equiv.nonemptyHom eA).trans ((@h uA uA.str).mp (Equiv.nonemptyHom eA.symm))
  have hBA : NonemptyHom L B A :=
    (Equiv.nonemptyHom eB).trans ((@h uB uB.str).mpr (Equiv.nonemptyHom eB.symm))
  exact ⟨hAB, hBA⟩

/-- Two structures are homomorphically equivalent iff they admit homomorphisms into the same
structures (living in the join universe `max w₁ w₂`). -/
theorem homEquiv_iff_forall_nonemptyHom_right {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] :
    HomEquiv L A B ↔
      ∀ (C : Type (max w₁ w₂)) [L.Structure C], NonemptyHom L A C ↔ NonemptyHom L B C := by
  refine ⟨fun h C _ ↦ h.nonemptyHom_right_congr C, fun h ↦ ?_⟩
  let uA := (_root_.Equiv.ulift.{w₂, w₁} (α := A)).symm.bundledInduced L
  let uB := (_root_.Equiv.ulift.{w₁, w₂} (α := B)).symm.bundledInduced L
  let eA : A ≃[L] uA := (_root_.Equiv.ulift.{w₂, w₁} (α := A)).symm.bundledInducedEquiv L
  let eB : B ≃[L] uB := (_root_.Equiv.ulift.{w₁, w₂} (α := B)).symm.bundledInducedEquiv L
  have hBA : NonemptyHom L B A :=
    ((@h uA uA.str).mp (Equiv.nonemptyHom eA)).trans (Equiv.nonemptyHom eA.symm)
  have hAB : NonemptyHom L A B :=
    ((@h uB uB.str).mpr (Equiv.nonemptyHom eB)).trans (Equiv.nonemptyHom eB.symm)
  exact ⟨hAB, hBA⟩

/-- Homomorphic equivalence as a `Setoid` on bundled `L`-structures in a fixed universe `w`. -/
@[expose]
def homEquivSetoid (L : Language.{u, v}) : Setoid (Bundled.{w} L.Structure) where
  r A B := HomEquiv L A B
  iseqv := ⟨fun A ↦ HomEquiv.refl L A, HomEquiv.symm, HomEquiv.trans⟩

end HomPreorder

/-! ### 2. Iterated Endomorphisms and Cores -/

section Core

/-- Iterate an `L`-endomorphism `f : A →[L] A` `k` times. -/
def Hom.iterate {L : Language.{u, v}} {A : Type w₁} [L.Structure A]
    (f : A →[L] A) : ℕ → A →[L] A
  | 0 => Hom.id L A
  | k + 1 => f.comp (Hom.iterate f k)

/-- Zero iterations of an endomorphism is the identity homomorphism. -/
@[simp]
theorem Hom.iterate_zero {L : Language.{u, v}} {A : Type w₁} [L.Structure A]
    (f : A →[L] A) : Hom.iterate f 0 = Hom.id L A := by
  rfl

/-- Iterating an endomorphism `k + 1` times composes `f` with the `k`-fold iterate. -/
@[simp]
theorem Hom.iterate_succ {L : Language.{u, v}} {A : Type w₁} [L.Structure A]
    (f : A →[L] A) (k : ℕ) : Hom.iterate f (k + 1) = f.comp (Hom.iterate f k) := by
  rfl

/-- Coercing an iterated endomorphism to a function recovers `Function.iterate`. -/
@[simp]
theorem Hom.coe_iterate {L : Language.{u, v}} {A : Type w₁} [L.Structure A]
    (f : A →[L] A) (k : ℕ) : (Hom.iterate f k : A → A) = (f : A → A)^[k] := by
  induction k with
  | zero => rfl
  | succ k ih =>
      ext x
      rw [Hom.iterate_succ, Hom.comp_apply, ih, Function.iterate_succ_apply']

/-- Applying an iterated endomorphism evaluates `Function.iterate`. -/
@[simp]
theorem Hom.iterate_apply {L : Language.{u, v}} {A : Type w₁} [L.Structure A]
    (f : A →[L] A) (k : ℕ) (x : A) : Hom.iterate f k x = (f : A → A)^[k] x := by
  rw [← Hom.coe_iterate]

variable (L : Language.{u, v})

/-- An `L`-structure `A` is a *core* if it is not homomorphically equivalent to any proper
substructure (equivalently, any substructure homomorphically equivalent to `A` equals `⊤`). -/
def IsCore (A : Type w₁) [L.Structure A] : Prop :=
  ∀ S : L.Substructure A, HomEquiv L A S → S = ⊤

/-- Definitional equality for `PaperLib.FirstOrder.Language.IsCore`. -/
theorem isCore_def (A : Type w₁) [L.Structure A] :
    IsCore L A = (∀ S : L.Substructure A, HomEquiv L A S → S = ⊤) := by
  rfl

/-- Unfolding equivalence for `PaperLib.FirstOrder.Language.IsCore`. -/
@[grind =]
theorem isCore_iff (A : Type w₁) [L.Structure A] :
    IsCore L A ↔ ∀ S : L.Substructure A, HomEquiv L A S → S = ⊤ :=
  Iff.rfl

variable {L}

/-- Since every substructure `S` embeds into `A`, `A` is a core iff no proper substructure admits
a homomorphism from `A`. -/
theorem isCore_iff_forall_nonemptyHom (A : Type w₁) [L.Structure A] :
    IsCore L A ↔ ∀ S : L.Substructure A, NonemptyHom L A S → S = ⊤ :=
  ⟨fun h S hAS ↦ h S ⟨hAS, Substructure.nonemptyHom_subtype S⟩, fun h S hAS ↦ h S hAS.1⟩

/-- Every endomorphism of a core is surjective. -/
theorem IsCore.surjective_of_hom_self {A : Type w₁} [L.Structure A]
    (hA : IsCore L A) (f : A →[L] A) : Function.Surjective f := by
  rw [← Hom.range_eq_top]
  apply (isCore_iff_forall_nonemptyHom A).mp hA f.range
  exact ⟨f.codRestrict f.range f.mem_range_self⟩

/-- An `L`-structure is a core if and only if every endomorphism `A →[L] A` is surjective. -/
theorem isCore_iff_forall_hom_self_surjective (A : Type w₁) [L.Structure A] :
    IsCore L A ↔ ∀ f : A →[L] A, Function.Surjective f := by
  refine ⟨fun h ↦ h.surjective_of_hom_self, fun h S hAS ↦ ?_⟩
  obtain ⟨⟨g⟩, -⟩ := hAS
  have hsurj := h (S.subtype.toHom.comp g)
  rw [eq_top_iff]
  intro a _
  obtain ⟨x, hx⟩ := hsurj a
  rw [Hom.comp_apply, Embedding.coe_toHom, Substructure.coe_subtype] at hx
  exact hx ▸ (g x).2

/-- Every endomorphism of a finite core is bijective. -/
theorem IsCore.bijective_of_hom_self {A : Type w₁} [L.Structure A] [Finite A]
    (hA : IsCore L A) (f : A →[L] A) : Function.Bijective f :=
  (hA.surjective_of_hom_self f).bijective_of_finite

/-- A finite `L`-structure is a core if and only if every endomorphism is bijective. -/
theorem isCore_iff_forall_hom_self_bijective (A : Type w₁) [L.Structure A] [Finite A] :
    IsCore L A ↔ ∀ f : A →[L] A, Function.Bijective f :=
  (isCore_iff_forall_hom_self_surjective A).trans
    ⟨fun h f ↦ (h f).bijective_of_finite, fun h f ↦ (h f).surjective⟩

/-- Every endomorphism of a finite core promotes canonically to an automorphism `A ≃[L] A`. -/
noncomputable def IsCore.equivOfHomSelf {A : Type w₁} [L.Structure A] [Finite A]
    (hA : IsCore L A) (f : A →[L] A) : A ≃[L] A where
  toEquiv := _root_.Equiv.ofBijective f (hA.bijective_of_hom_self f)
  map_fun' fn x := f.map_fun fn x
  map_rel' {n} R x := by
    classical
    refine ⟨fun hx ↦ ?_, fun hx ↦ f.map_rel R x hx⟩
    have hbij : Function.Bijective f := hA.bijective_of_hom_self f
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (f : A → A)^[k])
    have hper : ∃ k : ℕ, (f : A → A)^[k + 1] = id := by
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hlt
        refine ⟨m, (hbij.injective.iterate i).comp_left ?_⟩
        dsimp only
        rw [Function.comp_id, ← Function.iterate_add]
        have hsum : i + (m + 1) = j := by omega
        rw [hsum, heq]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hlt
        refine ⟨m, (hbij.injective.iterate j).comp_left ?_⟩
        dsimp only
        rw [Function.comp_id, ← Function.iterate_add]
        have hsum : j + (m + 1) = i := by omega
        rw [hsum, heq]
    obtain ⟨k, hk⟩ := hper
    have hrel := (Hom.iterate f k).map_rel R (f ∘ x) hx
    have hid : (Hom.iterate f k : A → A) ∘ (f ∘ x) = x := by
      ext r
      have hr := congrFun hk (x r)
      simpa [Function.comp_apply, Function.iterate_succ_apply] using hr
    rwa [hid] at hrel

/-- Coercing `IsCore.equivOfHomSelf` to a function recovers `f`. -/
@[simp, grind =]
theorem IsCore.coe_equivOfHomSelf {A : Type w₁} [L.Structure A] [Finite A]
    (hA : IsCore L A) (f : A →[L] A) : (hA.equivOfHomSelf f : A → A) = f := by
  ext x
  rfl

/-- Applying `IsCore.equivOfHomSelf` evaluates `f`. -/
@[simp, grind =]
theorem IsCore.equivOfHomSelf_apply {A : Type w₁} [L.Structure A] [Finite A]
    (hA : IsCore L A) (f : A →[L] A) (x : A) : hA.equivOfHomSelf f x = f x := by
  rfl

/-- Converting `IsCore.equivOfHomSelf` back to a homomorphism recovers `f`. -/
@[simp]
theorem IsCore.equivOfHomSelf_toHom {A : Type w₁} [L.Structure A] [Finite A]
    (hA : IsCore L A) (f : A →[L] A) : (hA.equivOfHomSelf f).toHom = f := by
  ext x
  rfl

/-- Every endomorphism of a finite core is an automorphism. -/
theorem IsCore.equiv_of_hom_self {A : Type w₁} [L.Structure A] [Finite A]
    (hA : IsCore L A) (f : A →[L] A) : ∃ e : A ≃[L] A, e.toHom = f :=
  ⟨hA.equivOfHomSelf f, hA.equivOfHomSelf_toHom f⟩

/-- A finite `L`-structure is a core if and only if every endomorphism is an automorphism. -/
theorem isCore_iff_forall_hom_self_equiv (A : Type w₁) [L.Structure A] [Finite A] :
    IsCore L A ↔ ∀ f : A →[L] A, ∃ e : A ≃[L] A, e.toHom = f := by
  refine ⟨fun h f ↦ h.equiv_of_hom_self f, fun h ↦ ?_⟩
  rw [isCore_iff_forall_hom_self_surjective]
  intro f
  obtain ⟨e, rfl⟩ := h f
  exact e.surjective

/-- Being a core is invariant under first-order isomorphism. -/
theorem Equiv.isCore_iff {A : Type w₁} {B : Type w₂} [L.Structure A] [L.Structure B]
    (e : A ≃[L] B) : IsCore L A ↔ IsCore L B := by
  simp only [isCore_iff_forall_hom_self_surjective]
  constructor
  · intro hA g b
    obtain ⟨a, ha⟩ := hA (e.symm.toHom.comp (g.comp e.toHom)) (e.symm b)
    refine ⟨e a, ?_⟩
    have := congrArg e ha
    simpa using this
  · intro hB f a
    obtain ⟨b, hb⟩ := hB (e.toHom.comp (f.comp e.symm.toHom)) (e a)
    refine ⟨e.symm b, ?_⟩
    have := congrArg e.symm hb
    simpa using this

/-- Any two homomorphically equivalent finite cores are isomorphic. -/
theorem HomEquiv.nonempty_equiv_of_isCore {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] [Finite A] [Finite B]
    (hA : IsCore L A) (hB : IsCore L B) (hab : HomEquiv L A B) : Nonempty (A ≃[L] B) := by
  classical
  obtain ⟨⟨f⟩, ⟨g⟩⟩ := hab
  have heA : (hA.equivOfHomSelf (g.comp f) : A → A) = g ∘ f :=
    hA.coe_equivOfHomSelf (g.comp f)
  have heB : (hB.equivOfHomSelf (f.comp g) : B → B) = f ∘ g :=
    hB.coe_equivOfHomSelf (f.comp g)
  have hgf_inj : Function.Injective (g ∘ f) := by
    rw [← heA]
    exact (hA.equivOfHomSelf (g.comp f)).injective
  have hfg_surj : Function.Surjective (f ∘ g) := by
    rw [← heB]
    exact (hB.equivOfHomSelf (f.comp g)).surjective
  have hf_bij : Function.Bijective f :=
    ⟨Function.Injective.of_comp hgf_inj, Function.Surjective.of_comp hfg_surj⟩
  refine ⟨⟨_root_.Equiv.ofBijective f hf_bij, fun fn x ↦ f.map_fun fn x, fun R x ↦ ?_⟩⟩
  refine ⟨fun hx ↦ ?_, fun hx ↦ f.map_rel R x hx⟩
  have hgfx : RelMap R ((g.comp f) ∘ x) := g.map_rel R (f ∘ x) hx
  change RelMap R ((hA.equivOfHomSelf (g.comp f)) ∘ x) at hgfx
  exact ((hA.equivOfHomSelf (g.comp f)).map_rel R x).mp hgfx

/-- Every finite `L`-structure `A` contains an induced substructure `C` that is a finite core,
homomorphically equivalent to `A`, and a retract of `A`. -/
theorem exists_isCore_substructure_of_finite (A : Type w₁) [L.Structure A] [Finite A] :
    ∃ (C : L.Substructure A) (r : A →[L] C),
      IsCore L C ∧ HomEquiv L A C ∧ ∀ x : C, r x = x := by
  classical
  have hex : ∃ n : ℕ, ∃ S : L.Substructure A, NonemptyHom L A S ∧ (S : Set A).ncard = n :=
    ⟨((⊤ : L.Substructure A) : Set A).ncard, ⊤,
      ⟨(Substructure.topEquiv (L := L) (M := A)).symm.toHom⟩, rfl⟩
  obtain ⟨C, hAC, hcard⟩ := Nat.find_spec hex
  have hcore : IsCore L C := by
    rw [isCore_iff_forall_nonemptyHom]
    intro S ⟨g⟩
    by_contra hne
    rw [SetLike.ext_iff] at hne
    simp only [Substructure.mem_top, iff_true] at hne
    push Not at hne
    obtain ⟨c, hcS⟩ := hne
    obtain ⟨h⟩ := hAC
    let ψ : A →[L] A := C.subtype.toHom.comp (S.subtype.toHom.comp (g.comp h))
    let T : L.Substructure A := ψ.range
    have hAT : NonemptyHom L A T := ⟨ψ.codRestrict T ψ.mem_range_self⟩
    have hTsub : (T : Set A) ⊂ (C : Set A) := by
      refine ⟨?_, fun hsub ↦ ?_⟩
      · rintro _ ⟨a, rfl⟩
        exact (S.subtype (g (h a))).2
      · obtain ⟨a, ha⟩ := hsub c.2
        have heq : C.subtype (S.subtype (g (h a))) = C.subtype c := by
          simpa [ψ, Hom.comp_apply, Embedding.coe_toHom] using ha
        have hcin : S.subtype (g (h a)) = c := C.subtype.injective heq
        exact hcS (hcin ▸ (g (h a)).2)
    exact Nat.find_min hex (hcard ▸ Set.ncard_lt_ncard hTsub (Set.toFinite _)) ⟨T, hAT, rfl⟩
  obtain ⟨h⟩ := hAC
  let e : C ≃[L] C := hcore.equivOfHomSelf (h.comp C.subtype.toHom)
  let r : A →[L] C := e.symm.toHom.comp h
  refine ⟨C, r, hcore, ⟨Hom.nonemptyHom h, Substructure.nonemptyHom_subtype C⟩, fun x ↦ ?_⟩
  have heq : (e.symm : C → C) (e x) = x := e.symm_apply_apply x
  simpa [r, e, Hom.comp_apply, IsCore.equivOfHomSelf_apply] using heq

end Core

/-! ### 3. Incidence Multigraph and Tree Structures -/

section IncidenceGraph

variable (L : Language.{u, v})

/-- The bipartite incidence multigraph of an `L`-structure `A`. Its vertex set is the disjoint union
of domain elements `Sum.inl a` and true relation tuples `Sum.inr ⟨n, R, x, hx⟩`, and each coordinate
occurrence `(⟨n, R, x, hx⟩, i)` is an edge linking `Sum.inl (x i)` and `Sum.inr ⟨n, R, x, hx⟩`
with multiplicity. -/
@[expose]
def incidenceGraph (A : Type w₁) [L.Structure A] :
    Graph (A ⊕ Σ (n : ℕ) (R : L.Relations n), { x : Fin n → A // RelMap R x })
      (Σ (n : ℕ) (R : L.Relations n), { x : Fin n → A // RelMap R x } × Fin n) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v :=
    s(u, v) = s(Sum.inl (e.2.2.1.1 e.2.2.2), Sum.inr ⟨e.1, e.2.1, e.2.2.1⟩)
  isLink_symm _ _ := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    have h := h₁.trans h₂.symm
    rw [Sym2.eq_iff] at h
    exact h.imp And.left And.left
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]
    exact ⟨Sum.inl (e.2.2.1.1 e.2.2.2), Sum.inr ⟨e.1, e.2.1, e.2.2.1⟩, rfl⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

variable {L}

/-- Every element of the vertex type is an actual vertex of `incidenceGraph L A`. -/
@[simp]
theorem vertexSet_incidenceGraph (A : Type w₁) [L.Structure A] :
    V(incidenceGraph L A) = Set.univ :=
  rfl

/-- Every element of the edge type is an actual edge of `incidenceGraph L A`. -/
@[simp]
theorem edgeSet_incidenceGraph (A : Type w₁) [L.Structure A] :
    E(incidenceGraph L A) = Set.univ :=
  rfl

/-- Characterization of links in `incidenceGraph L A` via unordered pairs. -/
theorem incidenceGraph_isLink_iff {A : Type w₁} [L.Structure A]
    (e : Σ (n : ℕ) (R : L.Relations n), { x : Fin n → A // RelMap R x } × Fin n)
    (u v : A ⊕ Σ (n : ℕ) (R : L.Relations n), { x : Fin n → A // RelMap R x }) :
    (incidenceGraph L A).IsLink e u v ↔
      s(u, v) = s(Sum.inl (e.2.2.1.1 e.2.2.2), Sum.inr ⟨e.1, e.2.1, e.2.2.1⟩) :=
  Iff.rfl

/-- No edge in `incidenceGraph L A` joins two domain vertices. -/
@[simp]
theorem incidenceGraph_isLink_inl_inl {A : Type w₁} [L.Structure A]
    (e : Σ (n : ℕ) (R : L.Relations n), { x : Fin n → A // RelMap R x } × Fin n)
    (a b : A) : ¬ (incidenceGraph L A).IsLink e (Sum.inl a) (Sum.inl b) := by
  simp [incidenceGraph_isLink_iff]

/-- No edge in `incidenceGraph L A` joins two relation-tuple vertices. -/
@[simp]
theorem incidenceGraph_isLink_inr_inr {A : Type w₁} [L.Structure A]
    (e : Σ (n : ℕ) (R : L.Relations n), { x : Fin n → A // RelMap R x } × Fin n)
    (t₁ t₂ : Σ (n : ℕ) (R : L.Relations n), { x : Fin n → A // RelMap R x }) :
    ¬ (incidenceGraph L A).IsLink e (Sum.inr t₁) (Sum.inr t₂) := by
  simp [incidenceGraph_isLink_iff]

/-- An edge joins domain vertex `Sum.inl a` and tuple vertex `Sum.inr t` iff its underlying tuple
is `t` and its selected coordinate evaluates to `a`. -/
@[simp]
theorem incidenceGraph_isLink_inl_inr {A : Type w₁} [L.Structure A]
    (e : Σ (n : ℕ) (R : L.Relations n), { x : Fin n → A // RelMap R x } × Fin n)
    (a : A) (t : Σ (n : ℕ) (R : L.Relations n), { x : Fin n → A // RelMap R x }) :
    (incidenceGraph L A).IsLink e (Sum.inl a) (Sum.inr t) ↔
      e.2.2.1.1 e.2.2.2 = a ∧ (⟨e.1, e.2.1, e.2.2.1⟩ :
        Σ (n : ℕ) (R : L.Relations n), { x : Fin n → A // RelMap R x }) = t := by
  simp [incidenceGraph_isLink_iff, eq_comm]

/-- Symmetric form of `incidenceGraph_isLink_inl_inr`. -/
@[simp]
theorem incidenceGraph_isLink_inr_inl {A : Type w₁} [L.Structure A]
    (e : Σ (n : ℕ) (R : L.Relations n), { x : Fin n → A // RelMap R x } × Fin n)
    (t : Σ (n : ℕ) (R : L.Relations n), { x : Fin n → A // RelMap R x }) (a : A) :
    (incidenceGraph L A).IsLink e (Sum.inr t) (Sum.inl a) ↔
      e.2.2.1.1 e.2.2.2 = a ∧ (⟨e.1, e.2.1, e.2.2.1⟩ :
        Σ (n : ℕ) (R : L.Relations n), { x : Fin n → A // RelMap R x }) = t := by
  simp [incidenceGraph_isLink_iff, and_comm, eq_comm]

/-- Canonical edge link between coordinate `x i` and relation tuple `⟨n, R, ⟨x, hx⟩⟩`. -/
theorem incidenceGraph_isLink_mk {A : Type w₁} [L.Structure A]
    {n : ℕ} (R : L.Relations n) (x : Fin n → A) (hx : RelMap R x) (i : Fin n) :
    (incidenceGraph L A).IsLink ⟨n, R, ⟨x, hx⟩, i⟩
      (Sum.inl (x i)) (Sum.inr ⟨n, R, ⟨x, hx⟩⟩) := by
  simp

/-- The domain side and relation-tuple side form a displayed bipartition of `incidenceGraph L A`. -/
theorem incidenceGraph_isBipartiteWith (A : Type w₁) [L.Structure A] :
    (incidenceGraph L A).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨t, ht⟩
    cases ht
  vertexSet_subset v _ := by
    rcases v with a | t
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨t, rfl⟩
  mem_of_isLink e u v h := by
    rcases u with a | t <;> rcases v with b | s
    · exact (incidenceGraph_isLink_inl_inl e a b h).elim
    · exact Or.inl ⟨⟨a, rfl⟩, ⟨s, rfl⟩⟩
    · exact Or.inr ⟨⟨t, rfl⟩, ⟨b, rfl⟩⟩
    · exact (incidenceGraph_isLink_inr_inr e t s h).elim

/-- The incidence graph of any `L`-structure is bipartite. -/
theorem incidenceGraph_isBipartite (A : Type w₁) [L.Structure A] :
    (incidenceGraph L A).IsBipartite :=
  (incidenceGraph_isBipartiteWith A).isBipartite

/-- A first-order isomorphism `A ≃[L] B` induces a multigraph isomorphism between the incidence
graphs of `A` and `B`. -/
def Equiv.incidenceGraphIso {A : Type w₁} {B : Type w₂} [L.Structure A] [L.Structure B]
    (e : A ≃[L] B) : (incidenceGraph L A).Iso (incidenceGraph L B) where
  vertexEquiv :=
    { toFun := fun v ↦
        ⟨Sum.map e (fun t ↦ ⟨t.1, t.2.1, ⟨e ∘ t.2.2.1, (e.map_rel t.2.1 t.2.2.1).mpr t.2.2.2⟩⟩)
          v.1, Set.mem_univ _⟩
      invFun := fun v ↦
        ⟨Sum.map e.symm (fun t ↦
          ⟨t.1, t.2.1, ⟨e.symm ∘ t.2.2.1, (e.symm.map_rel t.2.1 t.2.2.1).mpr t.2.2.2⟩⟩)
          v.1, Set.mem_univ _⟩
      left_inv := fun v ↦ by
        rcases v with ⟨a | ⟨n, R, ⟨x, hx⟩⟩, _⟩
        · simp
        · apply Subtype.ext
          dsimp only [Sum.map_inr]
          congr 1
          refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))))
          ext i
          simp
      right_inv := fun v ↦ by
        rcases v with ⟨b | ⟨n, R, ⟨x, hx⟩⟩, _⟩
        · simp
        · apply Subtype.ext
          dsimp only [Sum.map_inr]
          congr 1
          refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))))
          ext i
          simp }
  edgeEquiv :=
    { toFun := fun f ↦
        ⟨⟨f.1.1, f.1.2.1, ⟨e ∘ f.1.2.2.1.1, (e.map_rel f.1.2.1 f.1.2.2.1.1).mpr f.1.2.2.1.2⟩,
          f.1.2.2.2⟩, Set.mem_univ _⟩
      invFun := fun f ↦
        ⟨⟨f.1.1, f.1.2.1, ⟨e.symm ∘ f.1.2.2.1.1,
          (e.symm.map_rel f.1.2.1 f.1.2.2.1.1).mpr f.1.2.2.1.2⟩, f.1.2.2.2⟩, Set.mem_univ _⟩
      left_inv := fun f ↦ by
        rcases f with ⟨⟨n, R, ⟨x, hx⟩, i⟩, _⟩
        apply Subtype.ext
        dsimp only
        refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext ?_) rfl))))
        ext j
        simp
      right_inv := fun f ↦ by
        rcases f with ⟨⟨n, R, ⟨x, hx⟩, i⟩, _⟩
        apply Subtype.ext
        dsimp only
        refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext ?_) rfl))))
        ext j
        simp }
  map_isLink_iff := fun ⟨⟨n, R, ⟨x, hx⟩, i⟩, _⟩ ⟨u, _⟩ ⟨v, _⟩ ↦ by
    let φ : (A ⊕ Σ (m : ℕ) (R : L.Relations m), { y : Fin m → A // RelMap R y }) →
        (B ⊕ Σ (m : ℕ) (R : L.Relations m), { y : Fin m → B // RelMap R y }) :=
      Sum.map e (fun t ↦ ⟨t.1, t.2.1, ⟨e ∘ t.2.2.1, (e.map_rel t.2.1 t.2.2.1).mpr t.2.2.2⟩⟩)
    have hφ : Function.Injective φ := by
      refine Function.Injective.sumMap e.injective ?_
      rintro ⟨m₁, R₁, ⟨y₁, hy₁⟩⟩ ⟨m₂, R₂, ⟨y₂, hy₂⟩⟩ h
      simp only [Sigma.mk.injEq] at h
      rcases h with ⟨rfl, h⟩
      simp only [heq_eq_eq, Sigma.mk.injEq] at h
      rcases h with ⟨rfl, h⟩
      simp only [heq_eq_eq, Subtype.mk.injEq] at h
      refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))))
      ext j
      exact e.injective (congrFun h j)
    change Sym2.map φ s(u, v) = Sym2.map φ s(Sum.inl (x i), Sum.inr ⟨n, R, ⟨x, hx⟩⟩) ↔
      s(u, v) = s(Sum.inl (x i), Sum.inr ⟨n, R, ⟨x, hx⟩⟩)
    exact (Sym2.map.injective hφ).eq_iff

variable (L)

/-- An `L`-structure `A` is a *tree structure* if its domain is nonempty and its incidence
multigraph is a tree. -/
def IsTreeStructure (A : Type w₁) [L.Structure A] : Prop :=
  Nonempty A ∧ (incidenceGraph L A).IsTree

/-- Definitional equality for `PaperLib.FirstOrder.Language.IsTreeStructure`. -/
theorem isTreeStructure_def (A : Type w₁) [L.Structure A] :
    IsTreeStructure L A = (Nonempty A ∧ (incidenceGraph L A).IsTree) := by
  rfl

/-- Unfolding equivalence for `PaperLib.FirstOrder.Language.IsTreeStructure`. -/
@[simp, grind =]
theorem isTreeStructure_iff (A : Type w₁) [L.Structure A] :
    IsTreeStructure L A ↔ Nonempty A ∧ (incidenceGraph L A).IsTree :=
  Iff.rfl

variable {L}

/-- Every tree structure has a nonempty carrier. -/
theorem IsTreeStructure.nonempty {A : Type w₁} [L.Structure A] (h : IsTreeStructure L A) :
    Nonempty A :=
  h.1

/-- Every tree structure has a tree incidence multigraph. -/
theorem IsTreeStructure.isTree {A : Type w₁} [L.Structure A] (h : IsTreeStructure L A) :
    (incidenceGraph L A).IsTree :=
  h.2

/-- When `L` has no nullary relation symbols, `IsTreeStructure L A` coincides with
`(incidenceGraph L A).IsTree`. -/
theorem isTreeStructure_iff_isTree_of_isEmpty_zero {A : Type w₁} [L.Structure A]
    [IsEmpty (L.Relations 0)] : IsTreeStructure L A ↔ (incidenceGraph L A).IsTree := by
  refine ⟨IsTreeStructure.isTree, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨v, _⟩ := h.nonempty
  rcases v with a | ⟨n, R, x, _⟩
  · exact ⟨a⟩
  · cases n with
    | zero => exact (IsEmpty.false R).elim
    | succ k => exact ⟨x 0⟩

/-- No nullary relation tuple can hold in a tree structure, since such a tuple would be an isolated
vertex in `incidenceGraph L A`. -/
theorem IsTreeStructure.not_relMap_zero {A : Type w₁} [L.Structure A]
    (h : IsTreeStructure L A) (R : L.Relations 0) (x : Fin 0 → A) : ¬ RelMap R x := by
  intro hx
  obtain ⟨a⟩ := h.nonempty
  have hreach := h.isTree.connected.reachable (x := Sum.inr ⟨0, R, ⟨x, hx⟩⟩) (y := Sum.inl a)
    (Set.mem_univ _) (Set.mem_univ _)
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hreach
  cases p with
  | @cons _ y _ e he _ =>
      rcases e with ⟨n, R', t', i⟩
      rcases y with a' | t'
      · have he' := (incidenceGraph_isLink_inr_inl _ _ _).mp he
        have hn : n = 0 := congrArg Sigma.fst he'.2
        exact Fin.elim0 (hn ▸ i)
      · exact (incidenceGraph_isLink_inr_inr _ _ _ he).elim

/-- Every true relation tuple in a tree structure has strictly positive arity. -/
theorem IsTreeStructure.relMap_pos {A : Type w₁} [L.Structure A]
    (h : IsTreeStructure L A) {n : ℕ} (R : L.Relations n) (x : Fin n → A)
    (hx : RelMap R x) : 0 < n := by
  cases n with
  | zero => exact (h.not_relMap_zero R x hx).elim
  | succ k => exact Nat.succ_pos k

/-- Every true tuple in a tree structure has pairwise distinct coordinates (no repeated entries),
because a repeated entry creates parallel edges in `incidenceGraph L A`. -/
theorem IsTreeStructure.injective_of_relMap {A : Type w₁} [L.Structure A]
    (h : IsTreeStructure L A) {n : ℕ} (R : L.Relations n) {x : Fin n → A}
    (hx : RelMap R x) : Function.Injective x := by
  intro i j hij
  have hsim : (incidenceGraph L A).Simple := h.isTree.simple
  have h1 : (incidenceGraph L A).IsLink ⟨n, R, ⟨x, hx⟩, i⟩
      (Sum.inl (x i)) (Sum.inr ⟨n, R, ⟨x, hx⟩⟩) :=
    incidenceGraph_isLink_mk R x hx i
  have h2 : (incidenceGraph L A).IsLink ⟨n, R, ⟨x, hx⟩, j⟩
      (Sum.inl (x i)) (Sum.inr ⟨n, R, ⟨x, hx⟩⟩) := by
    rw [hij]
    exact incidenceGraph_isLink_mk R x hx j
  have heq := hsim.eq_of_isLink h1 h2
  simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at heq
  exact heq

/-- Being a tree structure is invariant under first-order isomorphism. -/
theorem Equiv.isTreeStructure_iff {A : Type w₁} {B : Type w₂} [L.Structure A] [L.Structure B]
    (e : A ≃[L] B) : IsTreeStructure L A ↔ IsTreeStructure L B :=
  and_congr e.toEquiv.nonempty_congr (Equiv.incidenceGraphIso e).isTree_iff

/-- **No nonempty symmetric graph is a tree structure**: if `A` is a `Language.graph`-structure
whose adjacency relation is symmetric and nonempty, then `A` is not a tree structure (any loop gives
a 2-cycle and any nonloop edge gives a 4-cycle in `incidenceGraph`). -/
theorem not_isTreeStructure_graph_of_symm (A : Type w₁) [Language.graph.Structure A]
    (hsym : ∀ u v : A, RelMap adj ![u, v] → RelMap adj ![v, u])
    (hedge : ∃ u v : A, RelMap adj ![u, v]) : ¬ IsTreeStructure Language.graph A := by
  intro htree
  obtain ⟨u, v, huv⟩ := hedge
  by_cases huv_eq : u = v
  · subst huv_eq
    have hinj := htree.injective_of_relMap adj huv
    have h01 : (0 : Fin 2) = 1 := hinj rfl
    exact absurd h01 (by decide)
  · have hvu : RelMap adj ![v, u] := hsym u v huv
    let t₁ : Σ (n : ℕ) (R : Language.graph.Relations n), { x : Fin n → A // RelMap R x } :=
      ⟨2, adj, ⟨![u, v], huv⟩⟩
    let t₂ : Σ (n : ℕ) (R : Language.graph.Relations n), { x : Fin n → A // RelMap R x } :=
      ⟨2, adj, ⟨![v, u], hvu⟩⟩
    have hl₁₀ : (incidenceGraph Language.graph A).IsLink ⟨2, adj, ⟨![u, v], huv⟩, 0⟩
        (Sum.inl u) (Sum.inr t₁) :=
      incidenceGraph_isLink_mk adj ![u, v] huv 0
    have hl₁₁ : (incidenceGraph Language.graph A).IsLink ⟨2, adj, ⟨![u, v], huv⟩, 1⟩
        (Sum.inr t₁) (Sum.inl v) :=
      (incidenceGraph_isLink_mk adj ![u, v] huv 1).symm
    have hl₂₀ : (incidenceGraph Language.graph A).IsLink ⟨2, adj, ⟨![v, u], hvu⟩, 0⟩
        (Sum.inl v) (Sum.inr t₂) :=
      incidenceGraph_isLink_mk adj ![v, u] hvu 0
    have hl₂₁ : (incidenceGraph Language.graph A).IsLink ⟨2, adj, ⟨![v, u], hvu⟩, 1⟩
        (Sum.inr t₂) (Sum.inl u) :=
      (incidenceGraph_isLink_mk adj ![v, u] hvu 1).symm
    let p₁ : (incidenceGraph Language.graph A).Walk (Sum.inl u) (Sum.inl v) :=
      Graph.Walk.cons _ hl₁₀ (Graph.Walk.cons _ hl₁₁ .nil)
    let p₂ : (incidenceGraph Language.graph A).Walk (Sum.inl u) (Sum.inl v) :=
      Graph.Walk.cons _ hl₂₁.symm (Graph.Walk.cons _ hl₂₀.symm .nil)
    have hp₁ : p₁.IsPath := by simp [p₁, huv_eq]
    have hp₂ : p₂.IsPath := by simp [p₂, huv_eq]
    have heq : p₁ = p₂ :=
      (htree.isTree.existsUnique_isPath (Set.mem_univ _) (Set.mem_univ _)).unique hp₁ hp₂
    have hsup := congrArg Graph.Walk.support heq
    simp only [p₁, p₂, Graph.Walk.support_cons, List.cons.injEq, Sum.inr.injEq, true_and] at hsup
    have ht : t₁ = t₂ := hsup.1
    simp only [t₁, t₂, Sigma.mk.injEq, heq_eq_eq, Subtype.mk.injEq, true_and] at ht
    exact huv_eq (congrFun ht 0)

end IncidenceGraph

/-! ### 4. Small Tree Structures and Duality Pairs -/

section SmallStructures

/-- The one-vertex relational `L`-structure `V₁` on `Unit`, in which all relations are empty. -/
@[expose]
def vertexOne (L : Language.{u, v}) : Bundled.{0} L.Structure :=
  ⟨Unit, ⟨fun _ _ ↦ (), fun _ _ ↦ False⟩⟩

/-- The underlying carrier type of `vertexOne L` is `Unit`. -/
@[simp]
theorem coe_vertexOne (L : Language.{u, v}) : (vertexOne L : Type) = Unit :=
  rfl

/-- `vertexOne L` is uniquely inhabited. -/
instance instUniqueVertexOne (L : Language.{u, v}) : Unique (vertexOne L) :=
  inferInstanceAs (Unique Unit)

/-- `vertexOne L` has a canonical `Fintype` instance inherited from `Unit`. -/
instance instFintypeVertexOne (L : Language.{u, v}) : Fintype (vertexOne L) :=
  inferInstanceAs (Fintype Unit)

/-- Every relation on `vertexOne L` is empty. -/
@[simp]
theorem vertexOne_relMap {L : Language.{u, v}} {n : ℕ} (R : L.Relations n)
    (x : Fin n → vertexOne L) : ¬ RelMap R x :=
  id

/-- A structure `A` admits a homomorphism into `vertexOne L` iff all relations on `A` are
empty. -/
theorem nonemptyHom_vertexOne_iff {L : Language.{u, v}} (A : Type w₁) [L.Structure A] :
    NonemptyHom L A (vertexOne L) ↔
      ∀ {n : ℕ} (R : L.Relations n) (x : Fin n → A), ¬ RelMap R x := by
  refine ⟨fun ⟨f⟩ _ R x hx ↦ vertexOne_relMap R (f ∘ x) (f.map_rel R x hx), fun h ↦ ?_⟩
  refine ⟨⟨fun _ ↦ (), fun _ _ ↦ rfl, fun R x hx ↦ (h R x hx).elim⟩⟩

/-- In a relational language, `vertexOne L` admits a homomorphism into `A` iff `A` is nonempty. -/
theorem vertexOne_nonemptyHom_iff {L : Language.{u, v}} [L.IsRelational]
    (A : Type w₁) [L.Structure A] : NonemptyHom L (vertexOne L) A ↔ Nonempty A := by
  refine ⟨fun ⟨f⟩ ↦ ⟨f ()⟩, fun ⟨a⟩ ↦ ?_⟩
  exact ⟨⟨fun _ ↦ a, fun {_} f ↦ isEmptyElim f, fun R x hx ↦ hx.elim⟩⟩

/-- `vertexOne L` is a core for every language `L`. -/
theorem isCore_vertexOne (L : Language.{u, v}) : IsCore L (vertexOne L) := by
  rw [isCore_iff_forall_nonemptyHom]
  intro S ⟨f⟩
  rw [eq_top_iff]
  rintro ⟨⟩ _
  exact (f ()).2

/-- `vertexOne L` is a tree structure for every language `L`. -/
theorem isTreeStructure_vertexOne (L : Language.{u, v}) : IsTreeStructure L (vertexOne L) := by
  refine ⟨⟨()⟩, ?_⟩
  let v₀ : vertexOne L ⊕ Σ (n : ℕ) (R : L.Relations n),
      { x : Fin n → vertexOne L // RelMap R x } := Sum.inl ()
  let β := Σ (n : ℕ) (R : L.Relations n), { x : Fin n → vertexOne L // RelMap R x } × Fin n
  have heq : incidenceGraph L (vertexOne L) = Graph.noEdge {v₀} β := by
    refine Graph.ext ?_ fun e u v ↦ ?_
    · ext w
      rcases w with a | ⟨n, R, x, hx⟩
      · simp only [vertexSet_incidenceGraph, Graph.vertexSet_noEdge, Set.mem_univ,
          Set.mem_singleton_iff, true_iff, v₀]
        exact congrArg Sum.inl (Subsingleton.elim a ())
      · exact False.elim (vertexOne_relMap R x hx)
    · rcases e with ⟨n, R, ⟨x, hx⟩, i⟩
      exact False.elim (vertexOne_relMap R x hx)
  rw [heq]
  exact Graph.isTree_noEdge_singleton v₀

/-- The single-tuple relational `L`-structure `S₁` associated to `S : L.Relations k` on `Fin k`,
whose sole true relation tuple is `id : Fin k → Fin k` in `S`. -/
@[expose]
def singletonRel {L : Language.{u, v}} [L.IsRelational] {k : ℕ} (S : L.Relations k) :
    Bundled.{0} L.Structure :=
  ⟨Fin k,
    ⟨fun {_} ↦ isEmptyElim,
      fun {n} R x ↦ ∃ h : n = k, h ▸ R = S ∧ ∀ i : Fin n, x i = Fin.cast h i⟩⟩

/-- The underlying carrier type of `singletonRel S` is `Fin k`. -/
@[simp]
theorem coe_singletonRel {L : Language.{u, v}} [L.IsRelational] {k : ℕ} (S : L.Relations k) :
    (singletonRel S : Type) = Fin k :=
  rfl

/-- `singletonRel S` has a canonical `Fintype` instance inherited from `Fin k`. -/
instance instFintypeSingletonRel {L : Language.{u, v}} [L.IsRelational] {k : ℕ}
    (S : L.Relations k) : Fintype (singletonRel S) :=
  inferInstanceAs (Fintype (Fin k))

/-- Unfolding characterization of `RelMap` in `singletonRel S`. -/
theorem singletonRel_relMap_iff {L : Language.{u, v}} [L.IsRelational] {k : ℕ}
    (S : L.Relations k) {n : ℕ} (R : L.Relations n) (x : Fin n → singletonRel S) :
    RelMap R x ↔ ∃ h : n = k, h ▸ R = S ∧ ∀ i : Fin n, x i = Fin.cast h i :=
  Iff.rfl

/-- Characterization of `RelMap` in `singletonRel S` at the matching arity `k`. -/
@[simp]
theorem singletonRel_relMap_same {L : Language.{u, v}} [L.IsRelational] {k : ℕ}
    (S : L.Relations k) (R : L.Relations k) (x : Fin k → singletonRel S) :
    RelMap R x ↔ R = S ∧ x = id := by
  rw [singletonRel_relMap_iff]
  refine ⟨fun ⟨_, hR, hx⟩ ↦ ⟨hR, funext fun i ↦ ?_⟩, fun ⟨hR, hx⟩ ↦ ⟨rfl, hR, fun i ↦ ?_⟩⟩
  · simpa using hx i
  · simp [hx]

/-- The distinguished tuple `id : singletonRel S → singletonRel S` holds in `S`. -/
@[simp]
theorem singletonRel_relMap_self {L : Language.{u, v}} [L.IsRelational] {k : ℕ}
    (S : L.Relations k) : RelMap S (id : singletonRel S → singletonRel S) :=
  (singletonRel_relMap_same S S id).mpr ⟨rfl, rfl⟩

/-- Every relation of arity `n ≠ k` is empty in `singletonRel S`. -/
@[simp]
theorem singletonRel_relMap_ne {L : Language.{u, v}} [L.IsRelational] {k : ℕ}
    (S : L.Relations k) {n : ℕ} (hn : n ≠ k) (R : L.Relations n)
    (x : Fin n → singletonRel S) : ¬ RelMap R x :=
  fun ⟨h, _⟩ ↦ hn h

/-- A homomorphism `singletonRel S →[L] A` exists iff `S` is nonempty in `A`. -/
theorem nonemptyHom_singletonRel_iff {L : Language.{u, v}} [L.IsRelational] {k : ℕ}
    (S : L.Relations k) (A : Type w₁) [L.Structure A] :
    NonemptyHom L (singletonRel S) A ↔ ∃ x : Fin k → A, RelMap S x := by
  refine ⟨fun ⟨f⟩ ↦ ⟨f, f.map_rel S id (singletonRel_relMap_self S)⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  refine ⟨⟨x, fun {_} f ↦ isEmptyElim f, fun {n} R y hy ↦ ?_⟩⟩
  obtain ⟨rfl, rfl, hy'⟩ := (singletonRel_relMap_iff S R y).mp hy
  have hyid : y = id := funext fun i ↦ by simpa using hy' i
  simpa [hyid] using hx

/-- Every `singletonRel S` is a core (in fact rigid: its only endomorphism is `Hom.id`). -/
theorem isCore_singletonRel {L : Language.{u, v}} [L.IsRelational] {k : ℕ}
    (S : L.Relations k) : IsCore L (singletonRel S) := by
  rw [isCore_iff_forall_hom_self_surjective]
  intro f i
  have hrel : RelMap S (f ∘ (id : singletonRel S → singletonRel S)) :=
    f.map_rel S id (singletonRel_relMap_self S)
  have hid : (f : singletonRel S → singletonRel S) = id :=
    ((singletonRel_relMap_same S S _).mp hrel).2
  exact ⟨i, congrFun hid i⟩

/-- For any positive-arity relation symbol `S : L.Relations k` (`0 < k`), `singletonRel S` is a
tree structure. -/
theorem isTreeStructure_singletonRel {L : Language.{u, v}} [L.IsRelational] {k : ℕ}
    (S : L.Relations k) (hk : 0 < k) : IsTreeStructure L (singletonRel S) := by
  let G := incidenceGraph L (singletonRel S)
  let t₀ : Σ (n : ℕ) (R : L.Relations n), { x : Fin n → singletonRel S // RelMap R x } :=
    ⟨k, S, ⟨(id : singletonRel S → singletonRel S), singletonRel_relMap_self S⟩⟩
  have ht_eq : ∀ t : Σ (n : ℕ) (R : L.Relations n),
      { x : Fin n → singletonRel S // RelMap R x }, t = t₀ := by
    rintro ⟨n, R, ⟨x, hx⟩⟩
    obtain ⟨hn, hR, hx'⟩ := (singletonRel_relMap_iff S R x).mp hx
    subst n
    have hR' : R = S := hR
    subst R
    have hxid : x = (id : singletonRel S → singletonRel S) :=
      funext fun i ↦ by simpa using hx' i
    subst hxid
    rfl
  refine ⟨⟨(⟨0, hk⟩ : Fin k)⟩,
    Graph.isTree_iff_connected_and_forall_not_connected_deleteEdges.mpr ⟨?_, ?_⟩⟩
  · rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨Sum.inr t₀, Set.mem_univ _⟩, fun u v _ _ ↦ ?_⟩
    have hreach : ∀ w, G.Reachable w (Sum.inr t₀) := by
      intro w
      rcases w with i | t
      · exact (incidenceGraph_isLink_mk S (id : singletonRel S → singletonRel S)
          (singletonRel_relMap_self S) i).reachable
      · rw [ht_eq t]
        exact Graph.Reachable.refl (Set.mem_univ _)
    exact (hreach u).trans (hreach v).symm
  · rintro ⟨n, R, ⟨x, hx⟩, i⟩ _ hconn
    obtain ⟨hn, hR, hx'⟩ := (singletonRel_relMap_iff S R x).mp hx
    subst n
    have hR' : R = S := hR
    subst R
    have hxid : x = (id : singletonRel S → singletonRel S) :=
      funext fun j ↦ by simpa using hx' j
    subst hxid
    have hreach : (G.deleteEdges {⟨k, S, ⟨id, hx⟩, i⟩}).Reachable (Sum.inl i) (Sum.inr t₀) :=
      hconn.reachable (Set.mem_univ _) (Set.mem_univ _)
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hreach
    cases p with
    | @cons _ y _ f hf _ =>
        rw [Graph.deleteEdges_isLink, Set.mem_singleton_iff] at hf
        rcases f with ⟨nf, Rf, ⟨xf, hxf⟩, jf⟩
        rcases y with _ | t'
        · exact (incidenceGraph_isLink_inl_inl _ _ _ hf.1).elim
        · have hlink := (incidenceGraph_isLink_inl_inr _ _ _).mp hf.1
          obtain ⟨hnf, hRf, hxf'⟩ := (singletonRel_relMap_iff S Rf xf).mp hxf
          subst nf
          have hRf' : Rf = S := hRf
          subst Rf
          have hxfid : xf = (id : singletonRel S → singletonRel S) :=
            funext fun j ↦ by simpa using hxf' j
          subst hxfid
          have hjf : jf = i := by simpa using hlink.1
          subst hjf
          exact hf.2 rfl

/-- When `k = 0`, `singletonRel S` has an empty domain and is therefore not a tree structure. -/
theorem not_isTreeStructure_singletonRel_zero {L : Language.{u, v}} [L.IsRelational]
    (S : L.Relations 0) : ¬ IsTreeStructure L (singletonRel S) := by
  intro h
  obtain ⟨a⟩ := h.nonempty
  exact Fin.elim0 a

end SmallStructures

/-! ### 5. Duality Pairs and Duals -/

section Duality

/-- A pair `(T, D)` of `L`-structures is a *duality pair* (at target universe `w`) if `T` does not
map homomorphically to `D` and for every `L`-structure `A : Type w`, either `T →[L] A` or
`A →[L] D` (equivalently, `A →[L] D ↔ ¬ (T →[L] A)` for all `A : Type w`). -/
def IsDualityPair (L : Language.{u, v}) (T : Type w₁) (D : Type w₂)
    [L.Structure T] [L.Structure D] : Prop :=
  ¬ NonemptyHom L T D ∧ ∀ (A : Type w) [L.Structure A], NonemptyHom L T A ∨ NonemptyHom L A D

/-- Definitional equality for `PaperLib.FirstOrder.Language.IsDualityPair`. -/
theorem isDualityPair_def (L : Language.{u, v}) (T : Type w₁) (D : Type w₂)
    [L.Structure T] [L.Structure D] :
    IsDualityPair.{w} L T D =
      (¬ NonemptyHom L T D ∧
        ∀ (A : Type w) [L.Structure A], NonemptyHom L T A ∨ NonemptyHom L A D) := by
  rfl

/-- Unfolding equivalence for `PaperLib.FirstOrder.Language.IsDualityPair`. -/
@[grind =]
theorem isDualityPair_iff (L : Language.{u, v}) (T : Type w₁) (D : Type w₂)
    [L.Structure T] [L.Structure D] :
    IsDualityPair.{w} L T D ↔
      ¬ NonemptyHom L T D ∧
        ∀ (A : Type w) [L.Structure A], NonemptyHom L T A ∨ NonemptyHom L A D :=
  Iff.rfl

/-- `D` is a *dual* of `T` (at target universe `w`) when `(T, D)` is a duality pair. -/
def IsDual (L : Language.{u, v}) (D : Type w₂) (T : Type w₁)
    [L.Structure D] [L.Structure T] : Prop :=
  IsDualityPair.{w} L T D

/-- Definitional equality for `PaperLib.FirstOrder.Language.IsDual`. -/
theorem isDual_def (L : Language.{u, v}) (D : Type w₂) (T : Type w₁)
    [L.Structure D] [L.Structure T] :
    IsDual.{w} L D T = IsDualityPair.{w} L T D := by
  rfl

/-- Unfolding equivalence for `PaperLib.FirstOrder.Language.IsDual`. -/
@[simp, grind =]
theorem isDual_iff (L : Language.{u, v}) (D : Type w₂) (T : Type w₁)
    [L.Structure D] [L.Structure T] :
    IsDual.{w} L D T ↔ IsDualityPair.{w} L T D :=
  Iff.rfl

/-- Extracting `IsDual` from a duality pair. -/
theorem IsDualityPair.isDual {L : Language.{u, v}} {T : Type w₁} {D : Type w₂}
    [L.Structure T] [L.Structure D] (h : IsDualityPair.{w} L T D) : IsDual.{w} L D T :=
  h

/-- Extracting `IsDualityPair` from `IsDual`. -/
theorem IsDual.isDualityPair {L : Language.{u, v}} {D : Type w₂} {T : Type w₁}
    [L.Structure D] [L.Structure T] (h : IsDual.{w} L D T) : IsDualityPair.{w} L T D :=
  h

/-- Extracting the exclusivity `¬ NonemptyHom L T D` from a duality pair. -/
theorem IsDualityPair.not_nonemptyHom {L : Language.{u, v}} {T : Type w₁} {D : Type w₂}
    [L.Structure T] [L.Structure D] (h : IsDualityPair.{w} L T D) : ¬ NonemptyHom L T D :=
  h.1

/-- Extracting the homomorphism dichotomy from a duality pair. -/
theorem IsDualityPair.dichotomy {L : Language.{u, v}} {T : Type w₁} {D : Type w₂}
    [L.Structure T] [L.Structure D] (h : IsDualityPair.{w} L T D)
    (A : Type w) [L.Structure A] : NonemptyHom L T A ∨ NonemptyHom L A D :=
  h.2 A

/-- A duality pair `(T, D)` characterizes `A → D` precisely as the obstruction `¬ (T → A)`. -/
theorem IsDualityPair.nonemptyHom_right_iff_not_nonemptyHom_left {L : Language.{u, v}}
    {T : Type w₁} {D : Type w₂} [L.Structure T] [L.Structure D]
    (h : IsDualityPair.{w} L T D)
    (A : Type w) [L.Structure A] : NonemptyHom L A D ↔ ¬ NonemptyHom L T A :=
  ⟨fun hAD hTA ↦ h.1 (hTA.trans hAD), fun hnTA ↦ (h.2 A).resolve_left hnTA⟩

/-- Homomorphic equivalence in the left coordinate preserves duality pairs. -/
theorem IsDualityPair.congr_left {L : Language.{u, v}} {T : Type w₁} {T' : Type w₁'}
    {D : Type w₂} [L.Structure T] [L.Structure T'] [L.Structure D] (hTT' : HomEquiv L T T') :
    IsDualityPair.{w} L T D ↔ IsDualityPair.{w} L T' D := by
  refine ⟨fun ⟨hTD, h⟩ ↦ ⟨fun hT'D ↦ hTD (hTT'.1.trans hT'D), fun A _ ↦
      (h A).imp (fun hTA ↦ hTT'.2.trans hTA) id⟩,
    fun ⟨hT'D, h⟩ ↦ ⟨fun hTD ↦ hT'D (hTT'.2.trans hTD), fun A _ ↦
      (h A).imp (fun hT'A ↦ hTT'.1.trans hT'A) id⟩⟩

/-- Homomorphic equivalence in the right coordinate preserves duality pairs. -/
theorem IsDualityPair.congr_right {L : Language.{u, v}} {T : Type w₁}
    {D : Type w₂} {D' : Type w₂'} [L.Structure T] [L.Structure D] [L.Structure D']
    (hDD' : HomEquiv L D D') : IsDualityPair.{w} L T D ↔ IsDualityPair.{w} L T D' := by
  refine ⟨fun ⟨hTD, h⟩ ↦ ⟨fun hTD' ↦ hTD (hTD'.trans hDD'.2), fun A _ ↦
      (h A).imp id (fun hAD ↦ hAD.trans hDD'.1)⟩,
    fun ⟨hTD', h⟩ ↦ ⟨fun hTD ↦ hTD' (hTD.trans hDD'.1), fun A _ ↦
      (h A).imp id (fun hAD' ↦ hAD'.trans hDD'.2)⟩⟩

/-- Homomorphic equivalence in both arguments preserves duality pairs. -/
theorem IsDualityPair.congr {L : Language.{u, v}} {T : Type w₁} {T' : Type w₁'}
    {D : Type w₂} {D' : Type w₂'} [L.Structure T] [L.Structure T']
    [L.Structure D] [L.Structure D'] (hTT' : HomEquiv L T T') (hDD' : HomEquiv L D D') :
    IsDualityPair.{w} L T D ↔ IsDualityPair.{w} L T' D' :=
  (IsDualityPair.congr_left hTT').trans (IsDualityPair.congr_right hDD')

/-- Homomorphic equivalence in both arguments preserves `IsDual`. -/
theorem IsDual.congr {L : Language.{u, v}} {D : Type w₂} {D' : Type w₂'}
    {T : Type w₁} {T' : Type w₁'} [L.Structure D] [L.Structure D']
    [L.Structure T] [L.Structure T'] (hDD' : HomEquiv L D D') (hTT' : HomEquiv L T T') :
    IsDual.{w} L D T ↔ IsDual.{w} L D' T' :=
  IsDualityPair.congr hTT' hDD'

/-- Lowering the target universe of a duality pair via `ULift`. -/
theorem IsDualityPair.down {L : Language.{u, v}} {T : Type w₁} {D : Type w₂}
    [L.Structure T] [L.Structure D] (h : IsDualityPair.{max w w'} L T D) :
    IsDualityPair.{w} L T D := by
  refine ⟨h.1, fun A _ ↦ ?_⟩
  let uA := (_root_.Equiv.ulift.{w', w} (α := A)).symm.bundledInduced L
  let eA : A ≃[L] uA := (_root_.Equiv.ulift.{w', w} (α := A)).symm.bundledInducedEquiv L
  rcases @h.2 uA uA.str with hTA | hAD
  · exact Or.inl (hTA.trans (Equiv.nonemptyHom eA.symm))
  · exact Or.inr ((Equiv.nonemptyHom eA).trans hAD)

end Duality

/-! ### 6. Non-Vacuity, Duality, and Separation Witnesses -/

section Witnesses

/-- There is no homomorphism from the single directed edge `singletonRel adj` into the edgeless
one-vertex structure `vertexOne graph`. -/
theorem not_nonemptyHom_singletonRel_vertexOne :
    ¬ NonemptyHom Language.graph (singletonRel Language.adj) (vertexOne Language.graph) := by
  rw [nonemptyHom_singletonRel_iff]
  rintro ⟨x, hx⟩
  exact vertexOne_relMap adj x hx

/-- Over `FirstOrder.Language.graph`, the single directed edge `singletonRel adj` and the
one-vertex edgeless structure `vertexOne graph` form a duality pair across all universes:
`singletonRel adj` does not map to `vertexOne graph`, and every graph either has an edge (admitting
a homomorphism from `singletonRel adj`) or has no edges (admitting a homomorphism into
`vertexOne graph`). -/
theorem isDualityPair_singletonRel_vertexOne :
    IsDualityPair.{w} Language.graph (singletonRel Language.adj) (vertexOne Language.graph) := by
  refine ⟨not_nonemptyHom_singletonRel_vertexOne, fun A _ ↦ ?_⟩
  by_cases hex : ∃ x : Fin 2 → A, RelMap adj x
  · exact Or.inl ((nonemptyHom_singletonRel_iff adj A).mpr hex)
  · rw [nonemptyHom_vertexOne_iff]
    refine Or.inr fun {n} R x hx ↦ ?_
    cases R
    exact hex ⟨x, hx⟩

/-- Homomorphic equivalence does not imply isomorphism, and `IsCore` distinguishes a 1-vertex
edgeless graph from a 2-vertex edgeless graph. -/
theorem exists_homEquiv_and_not_equiv :
    ∃ A B : Bundled.{0} Language.graph.Structure,
      HomEquiv Language.graph A B ∧ IsEmpty (A ≃[Language.graph] B) ∧
        IsCore Language.graph A ∧ ¬ IsCore Language.graph B := by
  let s : Language.graph.Structure (Fin 2) := SimpleGraph.structure (⊥ : SimpleGraph (Fin 2))
  have hBA : @NonemptyHom Language.graph (Fin 2) (vertexOne Language.graph) s _ := by
    rw [@nonemptyHom_vertexOne_iff Language.graph (Fin 2) s]
    intro n R x hx
    cases R
    exact hx
  have hAB : @NonemptyHom Language.graph (vertexOne Language.graph) (Fin 2) _ s :=
    (@vertexOne_nonemptyHom_iff Language.graph _ (Fin 2) s).mpr ⟨0⟩
  have hniso : IsEmpty (vertexOne Language.graph ≃[Language.graph] (⟨Fin 2, s⟩ :
      Bundled.{0} Language.graph.Structure)) := ⟨fun e ↦ by
    have hcard := Fintype.card_congr e.toEquiv
    have hunit : Fintype.card (vertexOne Language.graph) = 1 := by decide
    have hfin2 : Fintype.card (Bundled.mk (Fin 2) s) = 2 := by
      change Fintype.card (Fin 2) = 2
      decide
    omega⟩
  have hnCore : ¬ @IsCore Language.graph (Fin 2) s := by
    rw [@isCore_iff_forall_hom_self_surjective Language.graph (Fin 2) s]
    intro hsurj
    let f : @Hom Language.graph (Fin 2) (Fin 2) s s :=
      ⟨fun _ ↦ 0, fun {_} f ↦ isEmptyElim f, fun {n} R x hx ↦ by
        cases R
        exact hx⟩
    obtain ⟨_, hi⟩ := hsurj f 1
    have h01 : (0 : Fin 2) = 1 := hi
    exact absurd h01 (by decide)
  exact ⟨vertexOne Language.graph, ⟨Fin 2, s⟩, ⟨hAB, hBA⟩, hniso,
    isCore_vertexOne Language.graph, hnCore⟩

/-- `K₂` in `Language.graph` is a finite core with a non-identity automorphism (showing
`IsCore.equiv_of_hom_self` applies nontrivially beyond `Hom.id`), yet is not a tree structure
since it is nonempty and symmetric. -/
theorem exists_isCore_with_nontrivial_aut_and_not_isTreeStructure :
    ∃ A : Bundled.{0} Language.graph.Structure,
      Finite A ∧ IsCore Language.graph A ∧
        (∃ f : A →[Language.graph] A, f ≠ Hom.id Language.graph A ∧ ∃ e : A ≃[Language.graph] A,
          e.toHom = f) ∧ ¬ IsTreeStructure Language.graph A := by
  let s : Language.graph.Structure (Fin 2) := SimpleGraph.structure (⊤ : SimpleGraph (Fin 2))
  have hcore : @IsCore Language.graph (Fin 2) s := by
    rw [@isCore_iff_forall_hom_self_surjective Language.graph (Fin 2) s]
    intro f
    have h01 : @RelMap Language.graph (Fin 2) s 2 adj ![0, 1] := by
      change (⊤ : SimpleGraph (Fin 2)).Adj 0 1
      decide
    have hf01 : @RelMap Language.graph (Fin 2) s 2 adj (f ∘ ![0, 1]) :=
      @Hom.map_rel Language.graph (Fin 2) (Fin 2) s s f 2 adj ![0, 1] h01
    have hne : f 0 ≠ f 1 := hf01
    have hinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij hne
      · exact absurd hij.symm hne
      · rfl
    exact hinj.bijective_of_finite.surjective
  let swapHom : @Hom Language.graph (Fin 2) (Fin 2) s s :=
    ⟨_root_.Equiv.swap (0 : Fin 2) 1, fun {_} f ↦ isEmptyElim f, fun {n} R x hx ↦ by
      cases R
      exact (_root_.Equiv.swap (0 : Fin 2) 1).injective.ne hx⟩
  have hswap_ne : swapHom ≠ @Hom.id Language.graph (Fin 2) s := by
    intro heq
    have h0 : swapHom 0 = (@Hom.id Language.graph (Fin 2) s) 0 :=
      congrArg (fun φ : @Hom Language.graph (Fin 2) (Fin 2) s s ↦ φ 0) heq
    exact absurd h0 (by decide)
  have hnTree : ¬ @IsTreeStructure Language.graph (Fin 2) s := by
    apply @not_isTreeStructure_graph_of_symm (Fin 2) s
    · intro u v huv
      exact Ne.symm huv
    · refine ⟨0, 1, ?_⟩
      change (⊤ : SimpleGraph (Fin 2)).Adj 0 1
      decide
  exact ⟨⟨Fin 2, s⟩, inferInstanceAs (Finite (Fin 2)), hcore,
    ⟨swapHom, hswap_ne, @IsCore.equiv_of_hom_self Language.graph (Fin 2) s _ hcore swapHom⟩,
    hnTree⟩

/-- A structure with a repeated coordinate in a relation tuple (here a self-loop on `Fin 1`) is not
a tree structure, witnessing the necessity of tuple injectivity. -/
theorem exists_not_isTreeStructure_of_repeated_tuple :
    ∃ A : Bundled.{0} Language.graph.Structure,
      Nonempty A ∧ ¬ IsTreeStructure Language.graph A := by
  let s : Language.graph.Structure (Fin 1) :=
    ⟨fun {_} ↦ isEmptyElim, fun {n} R _ ↦ match n, R with | 2, .adj => True⟩
  refine ⟨⟨Fin 1, s⟩, ⟨(0 : Fin 1)⟩, fun htree ↦ ?_⟩
  have hrel : @RelMap Language.graph (Fin 1) s 2 adj ![0, 0] := trivial
  have h01 : (0 : Fin 2) = 1 :=
    (@IsTreeStructure.injective_of_relMap Language.graph (Fin 1) s htree 2 adj ![0, 0] hrel) rfl
  exact absurd h01 (by decide)

/-- Non-tautology witness for `IsDualityPair`: `(K₂, vertexOne graph)` is not a duality pair,
witnessed by the single directed edge `singletonRel adj`. -/
theorem exists_not_isDualityPair_nonempty :
    ∃ (T D : Bundled.{0} Language.graph.Structure),
      Nonempty T ∧ Nonempty D ∧ ¬ IsDualityPair.{0} Language.graph T D := by
  let s : Language.graph.Structure (Fin 2) := SimpleGraph.structure (⊤ : SimpleGraph (Fin 2))
  refine ⟨⟨Fin 2, s⟩, vertexOne Language.graph, ⟨(0 : Fin 2)⟩, ⟨()⟩, fun h ↦ ?_⟩
  rcases h.2 (singletonRel adj) with ⟨⟨f⟩⟩ | hSV
  · have h01 : @RelMap Language.graph (Fin 2) s 2 adj ![0, 1] := by
      change (⊤ : SimpleGraph (Fin 2)).Adj 0 1
      decide
    have h10 : @RelMap Language.graph (Fin 2) s 2 adj ![1, 0] := by
      change (⊤ : SimpleGraph (Fin 2)).Adj 1 0
      decide
    have hf01 : f ∘ ![0, 1] = id :=
      ((singletonRel_relMap_same adj adj _).mp
        (@Hom.map_rel Language.graph (Fin 2) (singletonRel adj) s _ f 2 adj ![0, 1] h01)).2
    have hf10 : f ∘ ![1, 0] = id :=
      ((singletonRel_relMap_same adj adj _).mp
        (@Hom.map_rel Language.graph (Fin 2) (singletonRel adj) s _ f 2 adj ![1, 0] h10)).2
    have e0 := congrFun hf01 (0 : Fin 2)
    have e1 := congrFun hf10 (1 : Fin 2)
    have h01 : (0 : Fin 2) = (1 : Fin 2) := e0.symm.trans e1
    exact absurd h01 (by decide)
  · exact not_nonemptyHom_singletonRel_vertexOne hSV

end Witnesses

end PaperLib.FirstOrder.Language
