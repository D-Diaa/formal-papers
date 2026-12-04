module

public import PaperLib.Order.Betweenness.MedianAlgebra.Separation
public import PaperLib.Combinatorics.SimpleGraph.SquareComplex.Median
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.Combinatorics.SimpleGraph.CubePolynomial
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Count
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# Roller Duality, Pocsets, and Finite Median Graph Cube Embeddings

Develops Kakutani–Chepoi half-space separation, abstract pocsets and Sageev–Roller duality,
the $\mathrm{CAT}(0)$ four-cycle square complex and median algebra equivalence for median graphs,
Helly gated convexity, canonical isometric hypercube embeddings into `{0, 1}^{|ℋ|/2}`, and a
concrete $5$-vertex tree witness under standard Lean axioms.

## Main declarations

- **Separation**:
  `PaperLib.Order.PreorderRollerMacNeille.medianAlgebra_primeConvexHalfspace_separation`,
  `separates_point_convex`, `isConvex_iff_eq_iInter_halfSpace`.
- **Pocsets & duality**: `Pocset`, `PocsetHom`, `PocsetEquiv`, `halfSpacePocset`,
  `PocsetUltrafilter`, `exists_pocsetUltrafilter_of_consistent`,
  `evalHalfSpace_surjective_of_finite`, `pocsetUltrafilter_sageevRoller_medianDualEquiv`.
- **CAT(0) & embeddings**: `fourCycleSquareComplex`,
  `isMedianGraph_iff_isCATZero_fourCycleSquareComplex`, `medianAlgebraOfIsMedianGraph`,
  `isGateConvex_of_isConvex_of_finite`, `isGateConvex_iInter_of_pairwise_nonempty_inter`,
  `finiteMedianGraph_isometricEmbed_hypercube`.
- **Witness**: `fiveTreeGraph`.
-/

universe u v w z

namespace PaperLib.Order.PreorderRollerMacNeille

public section

open PaperLib PaperLib.MedianAlgebra

/-! ### 1. Kakutani–Chepoi Halfspace Separation & Hulls -/

section KakutaniChepoiSeparation

variable {M : Type*} [MedianAlgebra M]

/-- **Point-convex separation**: any point `x` outside a nonempty convex set `C` in a median
algebra is separated from `C` by a half-space containing `C` and avoiding `x`. -/
theorem separates_point_convex {C : Set M} (hC : IsConvex C) (hCne : C.Nonempty) {x : M}
    (hx : x ∉ C) : ∃ h : HalfSpace M, C ⊆ (h : Set M) ∧ x ∉ h := by
  obtain ⟨h, hh⟩ := nonempty_sepHalfSpaces_of_disjoint hC (isConvex_singleton x) hCne
    (Set.singleton_nonempty x) (Set.disjoint_singleton_right.mpr hx)
  rw [mem_sepHalfSpaces_iff, separates_iff] at hh; exact ⟨h, hh.1, hh.2 (Set.mem_singleton x)⟩

private theorem isConvex_iInter_halfSpace_containing (C : Set M) :
    IsConvex (⋂ (h : HalfSpace M) (_ : C ⊆ (h : Set M)), (h : Set M)) := fun _ hx _ hy _ hz ↦ by
  simp only [Set.mem_iInter, SetLike.mem_coe] at hx hy ⊢
  exact fun h hsub ↦ h.isConvex (hx h hsub) (hy h hsub) hz

/-- **Nonempty half-space hull characterization**: a nonempty subset `C` of any median algebra is
convex if and only if it equals the intersection of all half-spaces containing it. -/
theorem isConvex_iff_eq_iInter_halfSpace_of_nonempty {C : Set M} (hCne : C.Nonempty) :
    IsConvex C ↔ C = ⋂ (h : HalfSpace M) (_ : C ⊆ (h : Set M)), (h : Set M) := by
  refine ⟨fun hC ↦ Set.Subset.antisymm (fun x hx ↦ Set.mem_iInter₂.mpr fun _ hsub ↦ hsub hx)
    (fun x hx ↦ by_contra fun hxC ↦ ?_), fun heq ↦ heq ▸ isConvex_iInter_halfSpace_containing C⟩
  obtain ⟨h, hsub, hnx⟩ := separates_point_convex hC hCne hxC
  exact hnx (Set.mem_iInter₂.mp hx h hsub)

/-- **Half-space hull characterization**: in a nontrivial median algebra, a subset `C` (possibly
empty) is convex if and only if it equals the intersection of all half-spaces containing it. -/
theorem isConvex_iff_eq_iInter_halfSpace [Nontrivial M] (C : Set M) :
    IsConvex C ↔ C = ⋂ (h : HalfSpace M) (_ : C ⊆ (h : Set M)), (h : Set M) := by
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · refine ⟨fun _ ↦ (Set.eq_empty_of_forall_notMem fun x hx ↦ ?_).symm,
      fun heq ↦ heq ▸ isConvex_iInter_halfSpace_containing ∅⟩
    obtain ⟨y, hyx⟩ := exists_ne x
    obtain ⟨h, _, hnx⟩ := separates_point_convex (isConvex_singleton y) ⟨y, rfl⟩ (x := x) hyx.symm
    exact hnx (Set.mem_iInter₂.mp hx h (Set.empty_subset _))
  · exact isConvex_iff_eq_iInter_halfSpace_of_nonempty hCne

/-- **Prime convex characterization**: a subset `C` of a median algebra is a half-space if and
only if both `C` and `Cᶜ` are nonempty and convex. -/
theorem isPrimeConvex_iff_isHalfSpace (C : Set M) :
    (IsConvex C ∧ IsConvex Cᶜ ∧ C.Nonempty ∧ Cᶜ.Nonempty) ↔ IsHalfSpace C := by
  rw [isHalfSpace_iff]; tauto

end KakutaniChepoiSeparation

/-- **Kakutani–Chepoi half-space separation and hull theorem**: bundles convex-convex
separation, point-convex separation, half-space hull intersections, and prime convex sets. -/
theorem medianAlgebra_primeConvexHalfspace_separation (M : Type*) [MedianAlgebra M] :
    (∀ {C₁ C₂ : Set M}, IsConvex C₁ → IsConvex C₂ → C₁.Nonempty → C₂.Nonempty →
      Disjoint C₁ C₂ → ∃ h : HalfSpace M, Separates h C₁ C₂) ∧
    (∀ {C : Set M} {x : M}, IsConvex C → C.Nonempty → x ∉ C →
      ∃ h : HalfSpace M, C ⊆ (h : Set M) ∧ x ∉ h) ∧
    (∀ {C : Set M}, C.Nonempty →
      (IsConvex C ↔ C = ⋂ (h : HalfSpace M) (_ : C ⊆ (h : Set M)), (h : Set M))) ∧
    (Nontrivial M → ∀ C : Set M,
      IsConvex C ↔ C = ⋂ (h : HalfSpace M) (_ : C ⊆ (h : Set M)), (h : Set M)) ∧
    (∀ C : Set M, (IsConvex C ∧ IsConvex Cᶜ ∧ C.Nonempty ∧ Cᶜ.Nonempty) ↔ IsHalfSpace C) :=
  ⟨fun h₁ h₂ hne₁ hne₂ hd ↦ nonempty_sepHalfSpaces_of_disjoint h₁ h₂ hne₁ hne₂ hd,
   fun hC hne hx ↦ separates_point_convex hC hne hx,
   fun hne ↦ isConvex_iff_eq_iInter_halfSpace_of_nonempty hne,
   fun _ ↦ isConvex_iff_eq_iInter_halfSpace, isPrimeConvex_iff_isHalfSpace⟩

/-! ### 2. Pocsets & Roller–Isbell–Sageev Duality -/

section PocsetClass

/-- A **pocset** (partially ordered set with complementation) is a partial order equipped with
an involutive order-reversing complement `ᶜ` satisfying `¬ (a ≤ aᶜ)` for all `a`. -/
class Pocset (P : Type*) [PartialOrder P] [Compl P] : Prop where
  /-- Complementation is an involution. -/
  compl_compl : ∀ a : P, aᶜᶜ = a
  /-- Complementation reverses order. -/
  compl_anti : ∀ {a b : P}, a ≤ b → bᶜ ≤ aᶜ
  /-- No element is comparable below its own complement. -/
  not_le_compl : ∀ a : P, ¬ (a ≤ aᶜ)

namespace Pocset
variable {P : Type*} [PartialOrder P] [Compl P] [Pocset P]
attribute [simp] Pocset.compl_compl
/-- Order reversal equivalence for pocset complementation. -/
@[simp] theorem compl_le_compl_iff {a b : P} : bᶜ ≤ aᶜ ↔ a ≤ b :=
  ⟨fun h ↦ by simpa only [compl_compl] using compl_anti h, compl_anti⟩
/-- `a ≤ bᶜ ↔ b ≤ aᶜ` in any pocset. -/
theorem le_compl_iff {a b : P} : a ≤ bᶜ ↔ b ≤ aᶜ :=
  compl_le_compl_iff.symm.trans (by rw [compl_compl])
/-- `aᶜ ≤ b ↔ bᶜ ≤ a` in any pocset. -/
theorem compl_le_iff {a b : P} : aᶜ ≤ b ↔ bᶜ ≤ a :=
  compl_le_compl_iff.symm.trans (by rw [compl_compl])
/-- Strict order reversal equivalence for pocset complementation. -/
@[simp] theorem compl_lt_compl_iff {a b : P} : bᶜ < aᶜ ↔ a < b := by simp [lt_iff_le_not_ge]
/-- Injectivity of pocset complementation. -/
@[simp] theorem compl_inj {a b : P} : aᶜ = bᶜ ↔ a = b :=
  ⟨fun h ↦ by simpa only [compl_compl] using congrArg compl h, congrArg compl⟩
/-- No element of a pocset equals its complement. -/
theorem compl_ne_self (a : P) : aᶜ ≠ a := fun h ↦ not_le_compl a (by rw [h])
/-- No element of a pocset equals its complement (symmetric orientation). -/
theorem self_ne_compl (a : P) : a ≠ aᶜ := (compl_ne_self a).symm
/-- No complement is below its element in a pocset. -/
theorem not_compl_le (a : P) : ¬ (aᶜ ≤ a) := fun h ↦ not_le_compl aᶜ (by simpa using h)
/-- An element of a pocset cannot lie below both `b` and `bᶜ`. -/
theorem not_le_and_le_compl {a b : P} (h₁ : a ≤ b) (h₂ : a ≤ bᶜ) : False :=
  not_le_compl a (h₂.trans (compl_anti h₁))
/-- An element of a pocset cannot lie above both `b` and `bᶜ`. -/
theorem not_le_and_compl_le {a b : P} (h₁ : b ≤ a) (h₂ : bᶜ ≤ a) : False :=
  not_compl_le a ((compl_anti h₁).trans h₂)
end Pocset

/-- A morphism of pocsets `P → Q` is an order homomorphism preserving complementation. -/
structure PocsetHom (P Q : Type*) [PartialOrder P] [Compl P] [Pocset P]
    [PartialOrder Q] [Compl Q] [Pocset Q] extends P →o Q where
  /-- Preservation of complementation. -/
  map_compl' : ∀ a : P, toFun aᶜ = (toFun a)ᶜ

namespace PocsetHom
variable {P Q R S : Type*} [PartialOrder P] [Compl P] [Pocset P]
  [PartialOrder Q] [Compl Q] [Pocset Q] [PartialOrder R] [Compl R] [Pocset R]
  [PartialOrder S] [Compl S] [Pocset S]
/-- Function-like coercion instance for `PocsetHom P Q`. -/
instance instFunLike : FunLike (PocsetHom P Q) P Q where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h
/-- Two pocset homomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {f g : PocsetHom P Q} (h : ∀ a : P, f a = g a) : f = g := DFunLike.ext f g h
@[simp] lemma coe_toOrderHom (f : PocsetHom P Q) : ⇑f.toOrderHom = f := rfl
@[simp] lemma coe_mk (f : P →o Q) (hf : ∀ a : P, f aᶜ = (f a)ᶜ) : ⇑(mk f hf) = f := rfl
/-- Pocset homomorphisms are monotone. -/
theorem map_mono (f : PocsetHom P Q) : Monotone f := f.monotone'
/-- Pocset homomorphisms preserve complementation. -/
@[simp, grind =] theorem map_compl (f : PocsetHom P Q) (a : P) : f aᶜ = (f a)ᶜ := f.map_compl' a
variable (P) in
/-- Identity pocset homomorphism on `P`. -/
@[expose] protected def id : PocsetHom P P := ⟨OrderHom.id, fun _ ↦ rfl⟩
lemma id_def : ⇑(PocsetHom.id P) = _root_.id := rfl
@[simp, grind =] lemma id_apply (a : P) : PocsetHom.id P a = a := rfl
/-- Composition of pocset homomorphisms. -/
@[expose] def comp (g : PocsetHom Q R) (f : PocsetHom P Q) : PocsetHom P R :=
  ⟨g.toOrderHom.comp f.toOrderHom, fun a ↦ by simp⟩
lemma comp_def (g : PocsetHom Q R) (f : PocsetHom P Q) : ⇑(g.comp f) = g ∘ f := rfl
@[simp, grind =] lemma comp_apply (g : PocsetHom Q R) (f : PocsetHom P Q) (a : P) :
    g.comp f a = g (f a) := rfl
@[simp] lemma comp_id (f : PocsetHom P Q) : f.comp (PocsetHom.id P) = f := ext fun _ ↦ rfl
@[simp] lemma id_comp (f : PocsetHom P Q) : (PocsetHom.id Q).comp f = f := ext fun _ ↦ rfl
lemma comp_assoc (h : PocsetHom R S) (g : PocsetHom Q R) (f : PocsetHom P Q) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl
end PocsetHom

/-- An isomorphism of pocsets `P ≃ Q` is an order isomorphism preserving complementation. -/
structure PocsetEquiv (P Q : Type*) [PartialOrder P] [Compl P] [Pocset P]
    [PartialOrder Q] [Compl Q] [Pocset Q] extends P ≃o Q where
  /-- Preservation of complementation. -/
  map_compl' : ∀ a : P, toFun aᶜ = (toFun a)ᶜ

namespace PocsetEquiv
variable {P Q R : Type*} [PartialOrder P] [Compl P] [Pocset P]
  [PartialOrder Q] [Compl Q] [Pocset Q] [PartialOrder R] [Compl R] [Pocset R]
/-- Equivalence-like coercion instance for `PocsetEquiv P Q`. -/
instance instEquivLike : EquivLike (PocsetEquiv P Q) P Q where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h₁
/-- Two pocset equivalences are equal iff they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : PocsetEquiv P Q} (h : ∀ a : P, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
/-- Underlying `OrderIso` of a `PocsetEquiv`. -/
@[expose] def toOrderIso (e : PocsetEquiv P Q) : P ≃o Q := e.toRelIso
@[simp] lemma coe_toOrderIso (e : PocsetEquiv P Q) : ⇑e.toOrderIso = e := rfl
@[simp] lemma coe_mk (e : P ≃o Q) (he : ∀ a : P, e aᶜ = (e a)ᶜ) : ⇑(mk e he) = e := rfl
/-- Pocset equivalences preserve and reflect the order. -/
@[simp, grind =] theorem map_le_map_iff (e : PocsetEquiv P Q) {a b : P} : e a ≤ e b ↔ a ≤ b :=
  e.toRelIso.map_rel_iff
/-- Pocset equivalences preserve complementation. -/
@[simp, grind =] theorem map_compl (e : PocsetEquiv P Q) (a : P) : e aᶜ = (e a)ᶜ := e.map_compl' a
/-- Underlying `PocsetHom` of a `PocsetEquiv`. -/
@[expose] def toPocsetHom (e : PocsetEquiv P Q) : PocsetHom P Q :=
  ⟨⟨e.toFun, fun _ _ h ↦ e.map_le_map_iff.mpr h⟩, e.map_compl'⟩
@[simp] lemma coe_toPocsetHom (e : PocsetEquiv P Q) : ⇑e.toPocsetHom = e := rfl
/-- Every pocset equivalence is bijective. -/
protected theorem bijective (e : PocsetEquiv P Q) : Function.Bijective e := EquivLike.bijective e
/-- Every pocset equivalence is injective. -/
protected theorem injective (e : PocsetEquiv P Q) : Function.Injective e := EquivLike.injective e
/-- Every pocset equivalence is surjective. -/
protected theorem surjective (e : PocsetEquiv P Q) : Function.Surjective e := EquivLike.surjective e
variable (P) in
/-- Identity pocset equivalence on `P`. -/
@[expose] def refl : PocsetEquiv P P := ⟨OrderIso.refl P, fun _ ↦ rfl⟩
@[simp] lemma refl_apply (a : P) : refl P a = a := rfl
/-- Inverse of a pocset equivalence. -/
@[expose, symm] def symm (e : PocsetEquiv P Q) : PocsetEquiv Q P :=
  ⟨e.toRelIso.symm, fun b ↦ e.injective <| by
    have hr (y : Q) : e (e.toRelIso.symm y) = y := e.toRelIso.apply_symm_apply y
    change e (e.toRelIso.symm bᶜ) = e (e.toRelIso.symm b)ᶜ; rw [hr bᶜ, e.map_compl, hr b]⟩
@[simp] lemma symm_apply_apply (e : PocsetEquiv P Q) (a : P) : e.symm (e a) = a :=
  e.toRelIso.symm_apply_apply a
@[simp] lemma apply_symm_apply (e : PocsetEquiv P Q) (b : Q) : e (e.symm b) = b :=
  e.toRelIso.apply_symm_apply b
/-- Composition of pocset equivalences in diagram order. -/
@[expose, trans] def trans (e₁ : PocsetEquiv P Q) (e₂ : PocsetEquiv Q R) : PocsetEquiv P R :=
  ⟨e₁.toRelIso.trans e₂.toRelIso, fun a ↦ by change e₂ (e₁ aᶜ) = (e₂ (e₁ a))ᶜ; simp⟩
@[simp] lemma trans_apply (e₁ : PocsetEquiv P Q) (e₂ : PocsetEquiv Q R) (a : P) :
    (e₁.trans e₂) a = e₂ (e₁ a) := rfl
end PocsetEquiv

end PocsetClass

section HalfSpacePocsetSection

/-- Scoped partial-order instance on `HalfSpace M` by subset inclusion. -/
scoped instance instPartialOrderHalfSpace (M : Type*) [MedianAlgebra M] :
    PartialOrder (HalfSpace M) where
  le h₁ h₂ := (h₁ : Set M) ⊆ (h₂ : Set M)
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h₁₂ h₂₃ := h₁₂.trans h₂₃
  le_antisymm _ _ h₁₂ h₂₁ := SetLike.coe_injective (Set.Subset.antisymm h₁₂ h₂₁)

/-- Scoped complementation instance on `HalfSpace M`. -/
scoped instance instComplHalfSpace (M : Type*) [MedianAlgebra M] :
    Compl (HalfSpace M) :=
  ⟨HalfSpace.compl⟩

/-- The canonical pocset structure on `HalfSpace M` ordered by set inclusion with
complementation `HalfSpace.compl`. Registered only as a `scoped instance`. -/
theorem halfSpacePocset (M : Type*) [MedianAlgebra M] : Pocset (HalfSpace M) where
  compl_compl := HalfSpace.compl_compl
  compl_anti {_ _} h := Set.compl_subset_compl.mpr h
  not_le_compl h hle := let ⟨_, hx⟩ := h.nonempty; hle hx hx

/-- Scoped pocset instance on `HalfSpace M`. -/
scoped instance instPocsetHalfSpace (M : Type*) [MedianAlgebra M] : Pocset (HalfSpace M) :=
  halfSpacePocset M

@[scoped simp] lemma halfSpacePocset_le_iff {M : Type*} [MedianAlgebra M]
    {h₁ h₂ : HalfSpace M} : h₁ ≤ h₂ ↔ (h₁ : Set M) ⊆ (h₂ : Set M) := Iff.rfl
@[scoped simp] lemma halfSpacePocset_compl {M : Type*} [MedianAlgebra M] (h : HalfSpace M) :
    hᶜ = h.compl := rfl

end HalfSpacePocsetSection

section PocsetUltrafilterSection

/-- A **pocset ultrafilter** on a pocset `P` is an upward-closed subset `carrier : Set P` that
selects exactly one element from each complementary pair `{a, aᶜ}`. -/
structure PocsetUltrafilter (P : Type*) [PartialOrder P] [Compl P] [Pocset P] where
  /-- Underlying subset of `P`. -/
  carrier : Set P
  /-- Upward closure in `P`. -/
  upper' : ∀ ⦃a b : P⦄, a ∈ carrier → a ≤ b → b ∈ carrier
  /-- Complement selection: `aᶜ ∈ carrier ↔ a ∉ carrier`. -/
  compl_mem_iff' : ∀ a : P, aᶜ ∈ carrier ↔ a ∉ carrier

namespace PocsetUltrafilter

section
variable {P : Type*} [PartialOrder P] [Compl P] [Pocset P]

/-- `SetLike` instance viewing a `PocsetUltrafilter P` as a subset of `P`. -/
instance instSetLike : SetLike (PocsetUltrafilter P) P where
  coe U := U.carrier; coe_injective U V h := by cases U; cases V; congr

/-- Two pocset ultrafilters are equal iff they contain the same elements of `P`. -/
@[ext] theorem ext {U V : PocsetUltrafilter P} (h : ∀ a : P, a ∈ U ↔ a ∈ V) : U = V := SetLike.ext h
@[simp] lemma coe_mk (s : Set P) (hu : ∀ ⦃a b⦄, a ∈ s → a ≤ b → b ∈ s)
    (hc : ∀ a, aᶜ ∈ s ↔ a ∉ s) : ((⟨s, hu, hc⟩ : PocsetUltrafilter P) : Set P) = s := rfl
@[simp, grind =] lemma mem_mk {s : Set P} (hu : ∀ ⦃a b⦄, a ∈ s → a ≤ b → b ∈ s)
    (hc : ∀ a, aᶜ ∈ s ↔ a ∉ s) {a : P} : a ∈ (⟨s, hu, hc⟩ : PocsetUltrafilter P) ↔ a ∈ s := Iff.rfl
/-- Upward closure of a pocset ultrafilter. -/
theorem upper (U : PocsetUltrafilter P) {a b : P} (ha : a ∈ U) (hab : a ≤ b) : b ∈ U :=
  U.upper' ha hab
/-- Complement membership equivalence in a pocset ultrafilter. -/
@[simp, grind =] theorem compl_mem_iff (U : PocsetUltrafilter P) (a : P) : aᶜ ∈ U ↔ a ∉ U :=
  U.compl_mem_iff' a
/-- No pocset ultrafilter contains both `a` and its complement `aᶜ`. -/
theorem not_mem_and_compl_mem (U : PocsetUltrafilter P) (a : P) : ¬ (a ∈ U ∧ aᶜ ∈ U) :=
  fun ⟨ha, hca⟩ ↦ (U.compl_mem_iff a).mp hca ha
/-- Every pocset ultrafilter contains either `a` or its complement `aᶜ`. -/
theorem mem_or_compl_mem (U : PocsetUltrafilter P) (a : P) : a ∈ U ∨ aᶜ ∈ U :=
  (em (a ∈ U)).elim Or.inl fun h ↦ Or.inr ((U.compl_mem_iff a).mpr h)

/-- Majority `MedianAlgebra` structure on `PocsetUltrafilter P`. -/
instance instMedianAlgebra : MedianAlgebra (PocsetUltrafilter P) where
  median U V W :=
    { carrier := { a : P | (a ∈ U ∧ a ∈ V) ∨ (a ∈ V ∧ a ∈ W) ∨ (a ∈ W ∧ a ∈ U) }
      upper' := fun _ _ h hab ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨U.upper h1 hab, V.upper h2 hab⟩)
        (fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr (Or.inl ⟨V.upper h1 hab, W.upper h2 hab⟩))
          fun ⟨h1, h2⟩ ↦ Or.inr (Or.inr ⟨W.upper h1 hab, U.upper h2 hab⟩))
      compl_mem_iff' := fun a ↦ by simp only [Set.mem_ofPred_eq, compl_mem_iff]; tauto }
  median_comm_right _ _ _ := by ext; simp only [mem_mk, Set.mem_ofPred_eq]; tauto
  median_comm_left _ _ _ := by ext; simp only [mem_mk, Set.mem_ofPred_eq]; tauto
  median_self_left _ _ := by ext; simp only [mem_mk, Set.mem_ofPred_eq]; tauto
  median_distrib _ _ _ _ _ := by ext; simp only [mem_mk, Set.mem_ofPred_eq]; tauto

@[simp, grind =] theorem mem_median_iff (U V W : PocsetUltrafilter P) (a : P) :
    a ∈ median U V W ↔ (a ∈ U ∧ a ∈ V) ∨ (a ∈ V ∧ a ∈ W) ∨ (a ∈ W ∧ a ∈ U) := Iff.rfl
end

/-- Canonical injective median embedding `PocsetUltrafilter P → (P → Bool)`. -/
@[expose] noncomputable def toBoolHom (P : Type*) [PartialOrder P] [Compl P] [Pocset P] :
    MedianHom (PocsetUltrafilter P) (P → Bool) where
  toFun U a := @decide (a ∈ U) (Classical.propDecidable _)
  map_median' U V W := by
    classical
    ext a; apply Bool.eq_iff_iff.mpr
    simp only [Pi.median_apply, Bool.median_eq_true_iff, decide_eq_true_eq, mem_median_iff]

lemma toBoolHom_def (P : Type*) [PartialOrder P] [Compl P] [Pocset P] :
    ⇑(toBoolHom P) = fun U a ↦ @decide (a ∈ U) (Classical.propDecidable _) := rfl
@[simp, grind =] lemma toBoolHom_apply {P : Type*} [PartialOrder P] [Compl P] [Pocset P]
    (U : PocsetUltrafilter P) (a : P) [Decidable (a ∈ U)] :
    toBoolHom P U a = decide (a ∈ U) := by
  classical exact Bool.eq_iff_iff.mpr (by simp [toBoolHom])
/-- `toBoolHom P` is injective on `PocsetUltrafilter P`. -/
theorem toBoolHom_injective (P : Type*) [PartialOrder P] [Compl P] [Pocset P] :
    Function.Injective (toBoolHom P) := by
  intro U V h; ext a; have ha := congrFun h a
  classical simpa only [toBoolHom_apply, decide_eq_decide] using ha
/-- The range of `toBoolHom P` is a median subalgebra of `P → Bool`. -/
theorem isMedianSubalgebra_range_toBoolHom (P : Type*) [PartialOrder P] [Compl P] [Pocset P] :
    IsMedianSubalgebra (Set.range (toBoolHom P)) := IsMedianSubalgebra.range (toBoolHom P)

end PocsetUltrafilter

/-- **Roller–Zorn ultrafilter extension**: any consistent subset `S : Set P` of a pocset
(meaning `∀ a ∈ S, ∀ b ∈ S, ¬ (a ≤ bᶜ)`) extends to a `PocsetUltrafilter P`. -/
theorem exists_pocsetUltrafilter_of_consistent {P : Type*} [PartialOrder P] [Compl P] [Pocset P]
    {S : Set P} (hS : ∀ ⦃a : P⦄, a ∈ S → ∀ ⦃b : P⦄, b ∈ S → ¬ (a ≤ bᶜ)) :
    ∃ U : PocsetUltrafilter P, S ⊆ (U : Set P) := by
  let F₀ : Set P := { x : P | ∃ a ∈ S, a ≤ x }
  let 𝔓 : Set (Set P) :=
    { F : Set P | F₀ ⊆ F ∧ (∀ ⦃a b : P⦄, a ∈ F → a ≤ b → b ∈ F) ∧ (∀ x ∈ F, xᶜ ∉ F) }
  obtain ⟨U, -, hUmax⟩ := zorn_subset_nonempty 𝔓 (fun c hc hchain ⟨F₁, hF₁⟩ ↦
    ⟨⋃₀ c, ⟨(hc hF₁).1.trans (Set.subset_sUnion_of_mem hF₁),
      fun _ _ ⟨F, hF, haF⟩ hab ↦ Set.subset_sUnion_of_mem hF ((hc hF).2.1 haF hab),
      fun x ⟨F₁', hF₁', hx₁⟩ ⟨F₂', hF₂', hx₂⟩ ↦ (hchain.total hF₁' hF₂').elim
        (fun h12 ↦ (hc hF₂').2.2 x (h12 hx₁) hx₂) (fun h21 ↦ (hc hF₁').2.2 x hx₁ (h21 hx₂))⟩,
      fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩) F₀ ⟨Set.Subset.rfl,
      fun _ _ ⟨s, hs, hsa⟩ hab ↦ ⟨s, hs, hsa.trans hab⟩,
      fun x ⟨a, ha, hax⟩ ⟨b, hb, hbx⟩ ↦ hS ha hb (hax.trans (Pocset.le_compl_iff.mp hbx))⟩
  obtain ⟨hF₀U, hU_up, hU_cons⟩ := hUmax.prop
  have hU_tot : ∀ a : P, aᶜ ∈ U ↔ a ∉ U := fun a ↦ ⟨fun hca ha ↦ hU_cons a ha hca, fun ha ↦ by
    by_contra hca; let U' : Set P := { x : P | x ∈ U ∨ a ≤ x }
    have hUU' : U ⊆ U' := fun _ hx ↦ Or.inl hx
    refine ha (hUmax.eq_of_le ⟨hF₀U.trans hUU', fun _ _ hx hxy ↦
      hx.elim (fun h ↦ Or.inl (hU_up h hxy)) (fun h ↦ Or.inr (h.trans hxy)), ?_⟩
      hUU' ▸ Or.inr le_rfl)
    rintro x (hx | hx) (hcx | hcx)
    exacts [hU_cons x hx hcx, hca (hU_up hx (Pocset.le_compl_iff.mp hcx)),
      hca (hU_up hcx (Pocset.compl_anti hx)), Pocset.not_le_and_le_compl hx hcx]⟩
  exact ⟨⟨U, hU_up, hU_tot⟩, fun a ha ↦ hF₀U ⟨a, ha, le_rfl⟩⟩

/-- Every pocset (including `Empty`) admits at least one pocset ultrafilter. -/
instance instNonemptyPocsetUltrafilter (P : Type*) [PartialOrder P] [Compl P] [Pocset P] :
    Nonempty (PocsetUltrafilter P) :=
  let ⟨U, _⟩ := exists_pocsetUltrafilter_of_consistent (P := P) (S := ∅) fun _ ha ↦ ha.elim
  ⟨U⟩

/-- **Order separation by pocset ultrafilters**: if `¬ (a ≤ b)` in a pocset, then some
pocset ultrafilter contains `a` and `bᶜ` (hence avoids `b`). -/
theorem exists_pocsetUltrafilter_mem_and_compl_mem_of_not_le {P : Type*}
    [PartialOrder P] [Compl P] [Pocset P] {a b : P} (hab : ¬ (a ≤ b)) :
    ∃ U : PocsetUltrafilter P, a ∈ U ∧ bᶜ ∈ U := by
  obtain ⟨U, hU⟩ := exists_pocsetUltrafilter_of_consistent (S := {a, bᶜ}) fun x hx y hy ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [Pocset.not_le_compl _, by simpa only [Pocset.compl_compl] using hab,
      fun h ↦ hab (Pocset.compl_le_compl_iff.mp h), Pocset.not_le_compl _]
  exact ⟨U, hU (Set.mem_insert a _), hU (Set.mem_insert_of_mem a (Set.mem_singleton bᶜ))⟩

/-- Evaluation half-space `{ U : PocsetUltrafilter P | a ∈ U }` for an element `a : P`. -/
@[expose] def evalHalfSpace {P : Type*} [PartialOrder P] [Compl P] [Pocset P] (a : P) :
    HalfSpace (PocsetUltrafilter P) where
  carrier := { U : PocsetUltrafilter P | a ∈ U }
  isHalfSpace' := by
    have hsing (x : P) : ∃ U : PocsetUltrafilter P, x ∈ U := by
      simpa using exists_pocsetUltrafilter_of_consistent (P := P) (S := {x}) fun _ hx _ hy ↦ by
        rw [Set.mem_singleton_iff] at hx hy; rw [hx, hy]; exact Pocset.not_le_compl _
    obtain ⟨U₁, hU₁⟩ := hsing a; obtain ⟨U₂, hU₂⟩ := hsing aᶜ
    refine isHalfSpace_iff.mpr ⟨⟨U₁, hU₁⟩,
      ⟨U₂, fun ha ↦ U₂.not_mem_and_compl_mem a ⟨ha, hU₂⟩⟩, ?_, ?_⟩
    · intro U hU V hV W hW
      rw [mem_interval_iff] at hW; change a ∈ W; rw [← hW]; exact Or.inl ⟨hU, hV⟩
    · intro U hU V hV W hW haW
      rw [mem_interval_iff] at hW; refine W.not_mem_and_compl_mem a ⟨haW, ?_⟩
      rw [← hW]; exact Or.inl ⟨(U.compl_mem_iff a).mpr hU, (V.compl_mem_iff a).mpr hV⟩

@[simp, grind =] theorem mem_evalHalfSpace_iff {P : Type*} [PartialOrder P] [Compl P] [Pocset P]
    {a : P} {U : PocsetUltrafilter P} : U ∈ evalHalfSpace a ↔ a ∈ U := Iff.rfl

/-- Principal ultrafilter `{ h : HalfSpace M | x ∈ h }` associated to `x : M`. -/
@[expose] def principalUltrafilter {M : Type*} [MedianAlgebra M] (x : M) :
    PocsetUltrafilter (HalfSpace M) where
  carrier := { h : HalfSpace M | x ∈ h }
  upper' _ _ hx hsub := hsub hx
  compl_mem_iff' h := h.mem_compl_iff x

@[simp, grind =] theorem mem_principalUltrafilter_iff {M : Type*} [MedianAlgebra M] {x : M}
    {h : HalfSpace M} : h ∈ principalUltrafilter x ↔ x ∈ h := Iff.rfl

/-- Principal ultrafilter map `M → PocsetUltrafilter (HalfSpace M)` as a `MedianHom`. -/
@[expose] def principalUltrafilterHom (M : Type*) [MedianAlgebra M] :
    MedianHom M (PocsetUltrafilter (HalfSpace M)) where
  toFun := principalUltrafilter
  map_median' x y z := by
    ext h; simp only [mem_principalUltrafilter_iff, PocsetUltrafilter.mem_median_iff]
    rw [← h.toMedianHom_eq_true_iff, h.toMedianHom.map_median, Bool.median_eq_true_iff]
    simp only [h.toMedianHom_eq_true_iff]

@[simp, grind =] lemma principalUltrafilterHom_apply {M : Type*} [MedianAlgebra M] (x : M) :
    principalUltrafilterHom M x = principalUltrafilter x := rfl

/-- `principalUltrafilter` is injective by point-separation in median algebras. -/
theorem principalUltrafilter_injective {M : Type*} [MedianAlgebra M] :
    Function.Injective (principalUltrafilter (M := M)) := fun x y hxy ↦ by_contra fun hne ↦ by
  obtain ⟨h, hsep⟩ := nonempty_sepHalfSpaces_of_disjoint (isConvex_singleton x)
    (isConvex_singleton y) (Set.singleton_nonempty x) (Set.singleton_nonempty y)
    (Set.disjoint_singleton.mpr hne)
  simp only [mem_sepHalfSpaces_iff, separates_iff, Set.singleton_subset_iff] at hsep
  have hx : h ∈ principalUltrafilter x := hsep.1; rw [hxy] at hx; exact hsep.2 hx

/-- On a finite nonempty median algebra, every pocset ultrafilter on `HalfSpace M` is principal. -/
theorem principalUltrafilter_surjective_of_finite {M : Type*} [MedianAlgebra M] [Finite M]
    [Nonempty M] : Function.Surjective (principalUltrafilter (M := M)) := fun U ↦ by
  by_cases hsub : Subsingleton M
  · obtain ⟨x₀⟩ := ‹Nonempty M›
    exact ⟨x₀, SetLike.ext fun h ↦ let ⟨a, ha⟩ := h.nonempty; let ⟨b, hb⟩ := h.compl_nonempty
      absurd (Subsingleton.elim a b ▸ ha) hb⟩
  rw [not_subsingleton_iff_nontrivial] at hsub; obtain ⟨a, b, hab⟩ := exists_pair_ne M
  obtain ⟨h₀, _⟩ := nonempty_sepHalfSpaces_of_disjoint (isConvex_singleton a)
    (isConvex_singleton b) (Set.singleton_nonempty a) (Set.singleton_nonempty b)
    (Set.disjoint_singleton.mpr hab)
  have hUne : (U : Set (HalfSpace M)).Nonempty :=
    (U.mem_or_compl_mem h₀).elim (fun h1 ↦ ⟨h₀, h1⟩) (fun h2 ↦ ⟨h₀.compl, h2⟩)
  let _ : Finite (HalfSpace M) := Finite.of_injective (fun h ↦ (h : Set M)) SetLike.coe_injective
  let _ : Finite { h : HalfSpace M // h ∈ U } := Subtype.finite
  let _ : Nonempty { h : HalfSpace M // h ∈ U } := hUne.to_subtype
  obtain ⟨x, hx⟩ := iInter_nonempty_of_pairwise_nonempty_inter
    (fun h : { h : HalfSpace M // h ∈ U } ↦ h.1.isConvex) fun h₁ h₂ ↦ by_contra fun hemp ↦
      U.not_mem_and_compl_mem h₂.1 ⟨h₂.2, U.upper h₁.2 (Set.subset_compl_iff_disjoint_right.mpr
        (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hemp)))⟩
  exact ⟨x, SetLike.ext fun h ↦ ⟨fun xh ↦ by_contra fun hnot ↦
    (Set.mem_iInter.mp hx ⟨h.compl, (U.compl_mem_iff h).mpr hnot⟩) xh,
    fun hh ↦ Set.mem_iInter.mp hx ⟨h, hh⟩⟩⟩

/-- **Forward Sageev–Roller duality** for finite nonempty median algebras: canonical isomorphism
`M ≃ PocsetUltrafilter (HalfSpace M)`. -/
@[expose] noncomputable def sageevRollerForwardEquiv (M : Type*) [MedianAlgebra M] [Finite M]
    [Nonempty M] : MedianEquiv M (PocsetUltrafilter (HalfSpace M)) :=
  MedianEquiv.ofBijective (principalUltrafilterHom M)
    ⟨principalUltrafilter_injective, principalUltrafilter_surjective_of_finite⟩

@[simp, grind =] lemma sageevRollerForwardEquiv_apply {M : Type*} [MedianAlgebra M] [Finite M]
    [Nonempty M] (x : M) : sageevRollerForwardEquiv M x = principalUltrafilter x := rfl

/-- **Sharpness boundary** for `[Nonempty M]`: `Empty` cannot be equivalent to
`PocsetUltrafilter (HalfSpace Empty)` because `PocsetUltrafilter` is always nonempty. -/
theorem sageevRoller_empty_sharpness (inst : MedianAlgebra Empty) :
    let _ := inst
    ¬ Nonempty (MedianEquiv Empty (PocsetUltrafilter (HalfSpace Empty))) := by
  intro _; rintro ⟨e⟩; exact Empty.elim (e.symm (Classical.arbitrary _))

private lemma ultrafilter_eq_of_subset {P : Type*} [PartialOrder P] [Compl P] [Pocset P]
    {U V : PocsetUltrafilter P} (hUV : (U : Set P) ⊆ (V : Set P)) : U = V := by
  ext a; refine ⟨fun ha ↦ hUV ha, fun ha ↦ by_contra fun hna ↦
    V.not_mem_and_compl_mem a ⟨ha, hUV ((U.compl_mem_iff a).mpr hna)⟩⟩

/-- On any finite pocset `P`, every half-space of `PocsetUltrafilter P` is an evaluation
half-space `evalHalfSpace m` for some `m : P`. -/
theorem evalHalfSpace_surjective_of_finite {P : Type*} [PartialOrder P] [Compl P] [Pocset P]
    [Finite P] (H : HalfSpace (PocsetUltrafilter P)) : ∃ m : P, evalHalfSpace m = H := by
  classical
  let _ := Fintype.ofFinite P
  let diffFin (U V : PocsetUltrafilter P) : Finset P := Finset.univ.filter fun a ↦ a ∈ U ∧ a ∉ V
  have hEx : ∃ k : ℕ, ∃ U ∈ H, ∃ V ∉ H, (diffFin U V).card = k :=
    let ⟨U₀, hU₀⟩ := H.nonempty; let ⟨V₀, hV₀⟩ := H.compl_nonempty; ⟨_, U₀, hU₀, V₀, hV₀, rfl⟩
  let k₀ := Nat.find hEx; obtain ⟨U₁, hU₁H, V₁, hV₁H, hk₀⟩ := Nat.find_spec hEx
  have hdiff_ne : (diffFin U₁ V₁).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp; apply hV₁H
    suffices (U₁ : Set P) ⊆ (V₁ : Set P) by rwa [ultrafilter_eq_of_subset this] at hU₁H
    exact fun a haU ↦ by_contra fun haV ↦
      Finset.notMem_empty a (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, haU, haV⟩)
  obtain ⟨m, hm_diff, hm_min⟩ := Finset.exists_min_image (diffFin U₁ V₁)
    (fun x : P ↦ (Finset.univ.filter fun y : P ↦ y ≤ x).card) hdiff_ne
  obtain ⟨-, hmU₁, hmV₁⟩ := Finset.mem_filter.mp hm_diff
  have hm_min_U₁ : ∀ x ∈ U₁, ¬ (x < m) := fun x hxU₁ hxm ↦ by
    have hsub : (Finset.univ.filter fun y : P ↦ y ≤ x) ⊂ Finset.univ.filter fun y : P ↦ y ≤ m := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2.trans hxm.le⟩, fun heq ↦ ?_⟩
      have hm_mem : m ∈ Finset.univ.filter fun y : P ↦ y ≤ m :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ m, le_rfl⟩
      rw [← heq] at hm_mem; exact hxm.not_ge (Finset.mem_filter.mp hm_mem).2
    exact (Finset.card_lt_card hsub).not_ge (hm_min x (Finset.mem_filter.mpr
      ⟨Finset.mem_univ x, hxU₁, fun hxV₁ ↦ hmV₁ (V₁.upper hxV₁ hxm.le)⟩))
  let S' : Set P := { a : P | (a ∈ U₁ ∧ a ≠ m) ∨ a = mᶜ }
  have hS'_up : ∀ ⦃a b : P⦄, a ∈ S' → a ≤ b → b ∈ S' := by
    rintro a b (⟨haU₁, ham⟩ | rfl) hab
    · by_cases hbm : b = m
      · exact absurd (lt_of_le_of_ne (hbm ▸ hab) ham) (hm_min_U₁ a haU₁)
      · exact Or.inl ⟨U₁.upper haU₁ hab, hbm⟩
    · by_cases hbm : b = mᶜ; · exact Or.inr hbm
      have hlt' : bᶜ < m := by simpa only [Pocset.compl_compl] using
        Pocset.compl_lt_compl_iff.mpr (lt_of_le_of_ne hab (Ne.symm hbm))
      exact Or.inl ⟨by_contra fun hb ↦ hm_min_U₁ bᶜ ((U₁.compl_mem_iff b).mpr hb) hlt',
        fun heq ↦ Pocset.not_compl_le m (heq ▸ hab)⟩
  have hS'_compl : ∀ a : P, aᶜ ∈ S' ↔ a ∉ S' := fun a ↦ by
    change ((aᶜ ∈ U₁ ∧ aᶜ ≠ m) ∨ aᶜ = mᶜ) ↔ ¬ ((a ∈ U₁ ∧ a ≠ m) ∨ a = mᶜ)
    by_cases ham : a = m; · subst ham; simp [Pocset.self_ne_compl, Pocset.compl_ne_self]
    by_cases hamc : a = mᶜ; · subst hamc; simp [Pocset.self_ne_compl, Pocset.compl_ne_self]
    have hacm : aᶜ ≠ m := fun h ↦ hamc (by simpa using congrArg compl h)
    simp [ham, hamc, hacm, mt Pocset.compl_inj.mp ham, U₁.compl_mem_iff a]
  let U₁' : PocsetUltrafilter P := ⟨S', hS'_up, hS'_compl⟩
  have hU₁'_notH : U₁' ∉ H := fun hU₁'H ↦ by
    have hsub : diffFin U₁' V₁ ⊆ (diffFin U₁ V₁).erase m := fun a ha ↦ by
      obtain ⟨-, haU₁', haV₁⟩ := Finset.mem_filter.mp ha
      rcases (show (a ∈ U₁ ∧ a ≠ m) ∨ a = mᶜ from haU₁') with ⟨haU₁, ham⟩ | rfl
      · exact Finset.mem_erase.mpr ⟨ham, Finset.mem_filter.mpr ⟨Finset.mem_univ a, haU₁, haV₁⟩⟩
      · exact absurd ((V₁.compl_mem_iff m).mpr hmV₁) haV₁
    exact Nat.find_min hEx ((Finset.card_le_card hsub).trans_lt (hk₀ ▸ Finset.card_erase_lt_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmU₁, hmV₁⟩))) ⟨U₁', hU₁'H, V₁, hV₁H, rfl⟩
  have hmed_eq : ∀ W : PocsetUltrafilter P,
      (m ∈ W → median U₁ U₁' W = U₁) ∧ (m ∉ W → median U₁ U₁' W = U₁') := fun W ↦ by
    have hm'U₁ : mᶜ ∉ U₁ := fun hc ↦ U₁.not_mem_and_compl_mem m ⟨hmU₁, hc⟩
    refine ⟨fun hmW ↦ ?_, fun hnmW ↦ ?_⟩ <;> ext a <;>
      simp only [PocsetUltrafilter.mem_median_iff, U₁', PocsetUltrafilter.mem_mk, S',
        Set.mem_ofPred_eq] <;> by_cases ham : a = m
    · subst ham; simp [hmU₁, hmW]
    · by_cases hamc : a = mᶜ <;>
        [(subst hamc; simp [hm'U₁, W.compl_mem_iff, hmW]); (simp [ham, hamc]; tauto)]
    · subst ham; simp [hmU₁, hnmW, Pocset.self_ne_compl a]
    · by_cases hamc : a = mᶜ <;>
        [(subst hamc; simp [hm'U₁, (W.compl_mem_iff m).mpr hnmW]); (simp [ham, hamc]; tauto)]
  refine ⟨m, SetLike.ext fun W ↦ ?_⟩; rw [mem_evalHalfSpace_iff]
  refine ⟨fun hmW ↦ by_contra fun hWH ↦ ?_, fun hWH ↦ by_contra fun hnmW ↦ ?_⟩
  · exact ((hmed_eq W).1 hmW ▸ median_rotate U₁ U₁' W ▸
      H.compl_isConvex hU₁'_notH hWH (median_mem_interval U₁' W U₁)) hU₁H
  · exact hU₁'_notH ((hmed_eq W).2 hnmW ▸ median_comm_right U₁ U₁' W ▸
      H.isConvex hU₁H hWH (median_mem_interval U₁ W U₁'))

/-- **Reverse Sageev–Roller duality** for finite pocsets: canonical pocset isomorphism
`P ≃ HalfSpace (PocsetUltrafilter P)` given by `a ↦ { U | a ∈ U }`. -/
@[expose] noncomputable def sageevRollerReverseEquiv (P : Type*) [PartialOrder P] [Compl P]
    [Pocset P] [Finite P] : PocsetEquiv P (HalfSpace (PocsetUltrafilter P)) where
  toFun := evalHalfSpace
  invFun H := (evalHalfSpace_surjective_of_finite H).choose
  left_inv a := by
    have heq := (evalHalfSpace_surjective_of_finite (evalHalfSpace a)).choose_spec
    apply le_antisymm <;> by_contra hnot <;>
      obtain ⟨U, hU⟩ := exists_pocsetUltrafilter_mem_and_compl_mem_of_not_le hnot <;>
      have h1 : U ∈ evalHalfSpace (evalHalfSpace_surjective_of_finite (evalHalfSpace a)).choose ↔
          U ∈ evalHalfSpace a := by rw [heq]
    exacts [(U.compl_mem_iff a).mp hU.2 (h1.mp hU.1), (U.compl_mem_iff _).mp hU.2 (h1.mpr hU.1)]
  right_inv H := (evalHalfSpace_surjective_of_finite H).choose_spec
  map_rel_iff' {a b} := by
    change (∀ U : PocsetUltrafilter P, a ∈ U → b ∈ U) ↔ a ≤ b
    refine ⟨fun h ↦ by_contra fun hnot ↦ ?_, fun hab U ha ↦ U.upper ha hab⟩
    obtain ⟨U, haU, hbU⟩ := exists_pocsetUltrafilter_mem_and_compl_mem_of_not_le hnot
    exact (U.compl_mem_iff b).mp hbU (h U haU)
  map_compl' a := by ext U; simp [HalfSpace.mem_compl_iff]

@[simp, grind =] lemma sageevRollerReverseEquiv_apply {P : Type*} [PartialOrder P] [Compl P]
    [Pocset P] [Finite P] (a : P) : sageevRollerReverseEquiv P a = evalHalfSpace a := rfl

/-- Contravariant functoriality of `PocsetUltrafilter` on pocset homomorphisms. -/
@[expose] def PocsetHom.dual {P Q : Type*} [PartialOrder P] [Compl P] [Pocset P]
    [PartialOrder Q] [Compl Q] [Pocset Q] (f : PocsetHom P Q) :
    MedianHom (PocsetUltrafilter Q) (PocsetUltrafilter P) where
  toFun U := ⟨f ⁻¹' (U : Set Q), fun _ _ ha hab ↦ U.upper ha (f.map_mono hab),
    fun a ↦ by simp only [Set.mem_preimage, f.map_compl]; exact U.compl_mem_iff _⟩
  map_median' _ _ _ := by ext; rfl

@[simp, grind =] lemma PocsetHom.mem_dual_iff {P Q : Type*} [PartialOrder P] [Compl P] [Pocset P]
    [PartialOrder Q] [Compl Q] [Pocset Q] (f : PocsetHom P Q) (U : PocsetUltrafilter Q) (a : P) :
    a ∈ f.dual U ↔ f a ∈ U := Iff.rfl
@[simp] lemma PocsetHom.dual_id (P : Type*) [PartialOrder P] [Compl P] [Pocset P] :
    (PocsetHom.id P).dual = MedianHom.id (PocsetUltrafilter P) := by ext; rfl
@[simp] lemma PocsetHom.dual_comp {P Q R : Type*} [PartialOrder P] [Compl P] [Pocset P]
    [PartialOrder Q] [Compl Q] [Pocset Q] [PartialOrder R] [Compl R] [Pocset R]
    (g : PocsetHom Q R) (f : PocsetHom P Q) : (g.comp f).dual = f.dual.comp g.dual := by ext; rfl

/-- Contravariant functoriality of `HalfSpace` along surjective median homomorphisms. -/
@[expose] def MedianHom.dualHalfSpace {M N : Type*} [MedianAlgebra M] [MedianAlgebra N]
    {f : MedianHom M N} (hf : Function.Surjective f) :
    PocsetHom (HalfSpace N) (HalfSpace M) where
  toFun h := ⟨f ⁻¹' (h : Set N), h.isHalfSpace.preimage_of_surjective hf⟩
  monotone' _ _ hsub _ hx := hsub hx
  map_compl' h := by ext; simp [HalfSpace.mem_compl_iff]

@[simp, grind =] lemma MedianHom.mem_dualHalfSpace_iff {M N : Type*} [MedianAlgebra M]
    [MedianAlgebra N] {f : MedianHom M N} (hf : Function.Surjective f) (h : HalfSpace N) (x : M) :
    x ∈ MedianHom.dualHalfSpace hf h ↔ f x ∈ h := Iff.rfl
@[simp] lemma MedianHom.dualHalfSpace_id (M : Type*) [MedianAlgebra M] :
    MedianHom.dualHalfSpace (f := MedianHom.id M) Function.surjective_id =
      PocsetHom.id (HalfSpace M) := by ext; rfl
@[simp] lemma MedianHom.dualHalfSpace_comp {M N K : Type*} [MedianAlgebra M] [MedianAlgebra N]
    [MedianAlgebra K] {g : MedianHom N K} {f : MedianHom M N}
    (hg : Function.Surjective g) (hf : Function.Surjective f) :
    MedianHom.dualHalfSpace (f := g.comp f) (hg.comp hf) =
      (MedianHom.dualHalfSpace hf).comp (MedianHom.dualHalfSpace hg) := by ext; rfl

/-- **Sageev–Roller duality theorem**: bundles finite median algebra duality, the `Empty`
sharpness boundary, finite pocset reverse duality via `evalHalfSpace`, and contravariant
functoriality on morphisms. -/
theorem pocsetUltrafilter_sageevRoller_medianDualEquiv :
    (∀ (M : Type u) [MedianAlgebra M] [Finite M] [Nonempty M],
      ∃ e : MedianEquiv M (PocsetUltrafilter (HalfSpace M)), ⇑e = principalUltrafilter) ∧
    (∀ (inst : MedianAlgebra Empty), let _ := inst
      ¬ Nonempty (MedianEquiv Empty (PocsetUltrafilter (HalfSpace Empty)))) ∧
    (∀ (P : Type v) [PartialOrder P] [Compl P] [Pocset P] [Finite P],
      ∃ e : PocsetEquiv P (HalfSpace (PocsetUltrafilter P)), ⇑e = evalHalfSpace) ∧
    (∀ {P : Type v} {Q : Type w} {R : Type z} [PartialOrder P] [Compl P] [Pocset P]
      [PartialOrder Q] [Compl Q] [Pocset Q] [PartialOrder R] [Compl R] [Pocset R]
      (g : PocsetHom Q R) (f : PocsetHom P Q),
      (PocsetHom.id P).dual = MedianHom.id (PocsetUltrafilter P) ∧
      (g.comp f).dual = f.dual.comp g.dual) ∧
    (∀ {M : Type u} {N : Type z} {K : Type w} [MedianAlgebra M] [MedianAlgebra N]
      [MedianAlgebra K] (g : MedianHom N K) (f : MedianHom M N)
      (hg : Function.Surjective g) (hf : Function.Surjective f),
      MedianHom.dualHalfSpace (f := MedianHom.id M) Function.surjective_id =
        PocsetHom.id (HalfSpace M) ∧
      MedianHom.dualHalfSpace (f := g.comp f) (hg.comp hf) =
        (MedianHom.dualHalfSpace hf).comp (MedianHom.dualHalfSpace hg)) :=
  ⟨fun M _ _ _ ↦ ⟨sageevRollerForwardEquiv M, rfl⟩,
   fun inst ↦ sageevRoller_empty_sharpness inst,
   fun P _ _ _ _ ↦ ⟨sageevRollerReverseEquiv P, rfl⟩,
   fun g f ↦ ⟨PocsetHom.dual_id _, PocsetHom.dual_comp g f⟩,
   fun _g _f hg hf ↦ ⟨MedianHom.dualHalfSpace_id _, MedianHom.dualHalfSpace_comp hg hf⟩⟩

end PocsetUltrafilterSection

/-! ### 3. CAT(0) Four-Cycle Square Complex & Median Algebra of a Median Graph -/

section FourCycleComplexAndCATZero

/-- Oriented edges of a simple graph `G` used as $1$-cells of `fourCycleSquareComplex G`. -/
@[ext] structure FourCycleEdge {V : Type*} (G : SimpleGraph V) where
  /-- Source vertex of the oriented edge. -/
  src : V
  /-- Target vertex of the oriented edge. -/
  dst : V
  /-- Proof that `src` and `dst` are adjacent in `G`. -/
  adj : G.Adj src dst

/-- The canonical combinatorial square complex attached to a simple graph `G` by filling every
simple $4$-cycle in `G` with a square $2$-cell. -/
@[expose] def fourCycleSquareComplex {V : Type*} (G : SimpleGraph V) :
    PaperLib.SquareComplex V (FourCycleEdge G) where
  src e := e.src; tgt e := e.dst; opp e := ⟨e.dst, e.src, e.adj.symm⟩
  opp_opp _ := rfl; src_opp _ := rfl; src_ne_tgt e := e.adj.ne
  eq_of_src_tgt h₁ h₂ := FourCycleEdge.ext h₁ h₂
  squares := { q |
    q.1.dst = q.2.1.src ∧ q.2.1.dst = q.2.2.1.src ∧ q.2.2.1.dst = q.2.2.2.src ∧
      q.2.2.2.dst = q.1.src ∧ q.1.src ≠ q.2.2.1.src ∧ q.2.1.src ≠ q.2.2.2.src }
  tgt_eq_src_of_mem_squares h := h.1
  rot_mem_squares h := ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.1, h.2.2.2.2.2, h.2.2.2.2.1.symm⟩
  rev_mem_squares {e₁ e₂ e₃ e₄} h := let ⟨h1, h2, h3, h4, h13, h24⟩ := h
    ⟨h3.symm, h2.symm, h1.symm, h4.symm,
      by change e₄.dst ≠ e₂.dst; rw [h4, h2]; exact h13,
      by change e₃.dst ≠ e₁.dst; rw [h3, h1]; exact h24.symm⟩

@[simp] lemma mem_fourCycleSquareComplex_squares {V : Type*} (G : SimpleGraph V)
    (e₁ e₂ e₃ e₄ : FourCycleEdge G) :
    (e₁, e₂, e₃, e₄) ∈ (fourCycleSquareComplex G).squares ↔
      e₁.dst = e₂.src ∧ e₂.dst = e₃.src ∧ e₃.dst = e₄.src ∧ e₄.dst = e₁.src ∧
        e₁.src ≠ e₃.src ∧ e₂.src ≠ e₄.src := Iff.rfl

lemma fourCycleSquareComplex_isSquare_iff {V : Type*} (G : SimpleGraph V)
    (e₁ e₂ e₃ e₄ : FourCycleEdge G) :
    (fourCycleSquareComplex G).isSquare e₁ e₂ e₃ e₄ ↔
      e₁.dst = e₂.src ∧ e₂.dst = e₃.src ∧ e₃.dst = e₄.src ∧ e₄.dst = e₁.src ∧
        e₁.src ≠ e₃.src ∧ e₂.src ≠ e₄.src := Iff.rfl

/-- The $1$-skeleton of `fourCycleSquareComplex G` equals `G`. -/
@[simp] theorem oneSkeleton_fourCycleSquareComplex {V : Type*} (G : SimpleGraph V) :
    (fourCycleSquareComplex G).oneSkeleton = G := by
  ext u v; simp only [PaperLib.SquareComplex.oneSkeleton_adj]
  exact ⟨fun ⟨e, h1, h2⟩ ↦ h1 ▸ h2 ▸ e.adj, fun huv ↦ ⟨⟨u, v, huv⟩, rfl, rfl⟩⟩

private lemma dist_ne_of_adj {V : Type*} {G : SimpleGraph V}
    (hG : PaperLib.SimpleGraph.IsMedianGraph G) (u₀ : V)
    {a b : V} (hab : G.Adj a b) : G.dist u₀ a ≠ G.dist u₀ b := by
  intro heq; have hm := hG.isMedian_median u₀ a b
  have h1 := hm.1; have h2 := hm.2.1; have h3 := hm.2.2
  rw [G.dist_eq_one_iff_adj.mpr hab, G.dist_comm (u := a)] at h2
  rw [G.dist_comm (u := b) (v := u₀), G.dist_comm (u := b) (v := hG.median u₀ a b),
    G.dist_comm (u := hG.median u₀ a b) (v := u₀)] at h3; omega

private lemma noSharedConsecutiveEdges_fourCycleSquareComplex {V : Type*} {G : SimpleGraph V}
    (hG : PaperLib.SimpleGraph.IsMedianGraph G) :
    (fourCycleSquareComplex G).NoSharedConsecutiveEdges := by
  rw [PaperLib.SquareComplex.noSharedConsecutiveEdges_iff_corner_eq]
  intro e₁ e₂ e₃ e₄ e₃' e₄' h1 h2; dsimp only [fourCycleSquareComplex] at h1 h2
  change e₄.src = e₄'.src; by_contra hne
  exact hG.no_k23 h1.2.2.2.2.1 h1.2.2.2.2.2 hne h2.2.2.2.2.2.symm
    (h1.1 ▸ e₁.adj) (h1.2.2.2.1 ▸ e₄.adj.symm) (h2.2.2.2.1 ▸ e₄'.adj.symm)
    (h1.2.1 ▸ e₂.adj.symm) (h1.2.2.1 ▸ e₃.adj) ((h1.2.1.symm.trans h2.2.1) ▸ h2.2.2.1 ▸ e₃'.adj)

private lemma threeSquareCyclesSpanCube_fourCycleSquareComplex {V : Type*} {G : SimpleGraph V}
    (hG : PaperLib.SimpleGraph.IsMedianGraph G) :
    (fourCycleSquareComplex G).ThreeSquareCyclesSpanCube := by
  intro e₁ e₂ e₃ f₁₂ f₂₁ f₂₃ f₃₂ f₁₃ f₃₁ hs12 hs23 hs13
  dsimp only [fourCycleSquareComplex] at hs12 hs23 hs13
  let u := e₁.src; let v₁ := e₁.dst; let v₂ := e₂.dst; let v₃ := e₃.dst
  let w₁₂ := f₁₂.dst; let w₂₃ := f₂₃.dst; let w₁₃ := f₁₃.dst
  have hv12 : v₁ ≠ v₂ := by dsimp [v₁, v₂]; rw [hs12.1]; exact hs12.2.2.2.2.2
  have hv23 : v₂ ≠ v₃ := by dsimp [v₂, v₃]; rw [hs23.1]; exact hs23.2.2.2.2.2
  have hv31 : v₃ ≠ v₁ := (by dsimp [v₁, v₃]; rw [hs13.1]; exact hs13.2.2.2.2.2 : v₁ ≠ v₃).symm
  have he2 : e₂.src = u := hs12.2.2.2.1; have he3 : e₃.src = u := hs13.2.2.2.1
  have hv12a : v₁ = f₁₂.src := hs12.1; have hw12a : w₁₂ = f₂₁.dst := hs12.2.1
  have hv2a : f₂₁.src = v₂ := hs12.2.2.1; have hv2b : v₂ = f₂₃.src := hs23.1
  have hw23a : w₂₃ = f₃₂.dst := hs23.2.1; have hv3a : f₃₂.src = v₃ := hs23.2.2.1
  have hv1b : v₁ = f₁₃.src := hs13.1; have hw13a : w₁₃ = f₃₁.dst := hs13.2.1
  have hv3b : f₃₁.src = v₃ := hs13.2.2.1
  have huv1 : G.Adj u v₁ := e₁.adj; have huv2 : G.Adj u v₂ := he2 ▸ e₂.adj
  have huv3 : G.Adj u v₃ := he3 ▸ e₃.adj
  have hv1w12 : G.Adj v₁ w₁₂ := hv12a ▸ f₁₂.adj; have hv2w23 : G.Adj v₂ w₂₃ := hv2b ▸ f₂₃.adj
  have hv2w12 : G.Adj v₂ w₁₂ := hv2a ▸ hw12a.symm ▸ f₂₁.adj
  have hv3w23 : G.Adj v₃ w₂₃ := hv3a ▸ hw23a.symm ▸ f₃₂.adj
  have hv1w13 : G.Adj v₁ w₁₃ := hv1b ▸ f₁₃.adj
  have hv3w13 : G.Adj v₃ w₁₃ := hv3b ▸ hw13a.symm ▸ f₃₁.adj
  have huw12 : u ≠ w₁₂ := by dsimp [u, w₁₂]; rw [hs12.2.1]; exact hs12.2.2.2.2.1
  have huw23 : u ≠ w₂₃ := by dsimp [u, w₂₃]; rw [← hs12.2.2.2.1, hs23.2.1]; exact hs23.2.2.2.2.1
  have huw13 : u ≠ w₁₃ := by dsimp [u, w₁₃]; rw [hs13.2.1]; exact hs13.2.2.2.2.1
  have hk23 {w : V} (hw : u ≠ w) (ha : G.Adj v₁ w) (hb : G.Adj v₂ w) (hc : G.Adj v₃ w) : False :=
    hG.no_k23 hw hv12 hv23 hv31 huv1 huv2 huv3 ha.symm hb.symm hc.symm
  have hw12_23 : w₁₂ ≠ w₂₃ := fun h ↦ hk23 huw12 hv1w12 hv2w12 (h ▸ hv3w23)
  have hw23_13 : w₂₃ ≠ w₁₃ := fun h ↦ hk23 huw23 (h ▸ hv1w13) hv2w23 hv3w23
  have hw13_12 : w₁₃ ≠ w₁₂ := fun h ↦ hk23 huw12 hv1w12 hv2w12 (h ▸ hv3w13)
  have dist_two {a b c : V} (hab : a ≠ b) (hac : G.Adj a c) (hcb : G.Adj c b) : G.dist a b = 2 := by
    have hle := (hG.connected.dist_triangle (u := a) (v := c) (w := b)).trans_eq
      (by rw [G.dist_eq_one_iff_adj.mpr hac, G.dist_eq_one_iff_adj.mpr hcb])
    have h0 : G.dist a b ≠ 0 := fun h ↦ hab (hG.connected.dist_eq_zero_iff.mp h)
    have h1 : G.dist a b ≠ 1 := fun h ↦ hG.triangle_free hac hcb (G.dist_eq_one_iff_adj.mp h).symm
    omega
  set z := hG.median w₁₂ w₂₃ w₁₃; have hm := hG.isMedian_median w₁₂ w₂₃ w₁₃
  have h1 : 2 = G.dist w₁₂ z + G.dist w₂₃ z := by
    rw [G.dist_comm (u := w₂₃)]; exact (dist_two hw12_23 hv2w12.symm hv2w23).symm.trans hm.1
  have h2 : 2 = G.dist w₂₃ z + G.dist w₁₃ z := by
    rw [G.dist_comm (u := w₁₃)]; exact (dist_two hw23_13 hv3w23.symm hv3w13).symm.trans hm.2.1
  have h3 : 2 = G.dist w₁₃ z + G.dist w₁₂ z := by
    rw [G.dist_comm (u := w₁₂)]; exact (dist_two hw13_12 hv1w13.symm hv1w12).symm.trans hm.2.2
  have hz_12 : G.Adj w₁₂ z := G.dist_eq_one_iff_adj.mp (by omega)
  have hz_23 : G.Adj w₂₃ z := G.dist_eq_one_iff_adj.mp (by omega)
  have hz_13 : G.Adj w₁₃ z := G.dist_eq_one_iff_adj.mp (by omega)
  have hzv1 : v₁ ≠ z := fun h ↦ hk23 huw23 (h ▸ hz_23.symm) hv2w23 hv3w23
  have hzv2 : v₂ ≠ z := fun h ↦ hk23 huw13 hv1w13 (h ▸ hz_13.symm) hv3w13
  have hzv3 : v₃ ≠ z := fun h ↦ hk23 huw12 hv1w12 hv2w12 (h ▸ hz_12.symm)
  refine ⟨⟨w₂₃, z, hz_23⟩, ⟨w₁₃, z, hz_13⟩, ⟨w₁₂, z, hz_12⟩, ?_, ?_, ?_⟩ <;>
    rw [fourCycleSquareComplex_isSquare_iff]
  · exact ⟨rfl, rfl, rfl, hs13.1.symm.trans hs12.1,
      by change f₁₂.src ≠ z; rw [← hs12.1]; exact hzv1, hw13_12.symm⟩
  · exact ⟨hs12.2.1.symm, rfl, rfl, hs23.1.symm.trans hs12.2.2.1.symm, hv2a ▸ hzv2, hw12_23⟩
  · exact ⟨hs13.2.1.symm, rfl, hs23.2.1, hs23.2.2.1.trans hs13.2.2.1.symm,
      hv3b ▸ hzv3, by change w₁₃ ≠ f₃₂.dst; rw [← hw23a]; exact hw23_13.symm⟩

private noncomputable def loopMaxDist {V : Type*} (G : SimpleGraph V) (u₀ : V) :
    List (FourCycleEdge G) → ℕ
  | [] => 0 | e :: w => max (G.dist u₀ e.dst) (loopMaxDist G u₀ w)
private lemma dist_le_loopMaxDist {V : Type*} (G : SimpleGraph V) (u₀ : V) :
    ∀ {w : List (FourCycleEdge G)} {e : FourCycleEdge G},
      e ∈ w → G.dist u₀ e.dst ≤ loopMaxDist G u₀ w
  | _ :: _, _, .head _ => le_max_left _ _
  | _ :: _, _, .tail _ h => (dist_le_loopMaxDist G u₀ h).trans (le_max_right _ _)
private lemma exists_mem_loopMaxDist {V : Type*} (G : SimpleGraph V) (u₀ : V) :
    ∀ {w : List (FourCycleEdge G)}, w ≠ [] → ∃ e ∈ w, G.dist u₀ e.dst = loopMaxDist G u₀ w
  | [], hne => absurd rfl hne
  | a :: t, _ => by
    by_cases ht : t = []; · subst ht; exact ⟨a, List.mem_cons_self, by simp [loopMaxDist]⟩
    obtain ⟨b, hb_mem, hb_eq⟩ := exists_mem_loopMaxDist G u₀ ht
    rcases le_total (G.dist u₀ a.dst) (loopMaxDist G u₀ t) with hle | hle
    · exact ⟨b, List.mem_cons_of_mem a hb_mem, by simp [loopMaxDist, hb_eq, max_eq_right hle]⟩
    · exact ⟨a, List.mem_cons_self, by simp [loopMaxDist, max_eq_left hle]⟩
private lemma loopMaxDist_le_of_forall {V : Type*} (G : SimpleGraph V) (u₀ : V) :
    ∀ {w₁ : List (FourCycleEdge G)} {M : ℕ},
      (∀ e ∈ w₁, G.dist u₀ e.dst ≤ M) → loopMaxDist G u₀ w₁ ≤ M
  | [], _, _ => Nat.zero_le _
  | a :: _, _, h => max_le (h a List.mem_cons_self)
      (loopMaxDist_le_of_forall G u₀ fun e he ↦ h e (by simp [he]))
private noncomputable def loopMeasure {V : Type*} (G : SimpleGraph V) (u₀ : V)
    (w : List (FourCycleEdge G)) : ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (loopMaxDist G u₀ w,
    toLex (w.countP fun e ↦ decide (G.dist u₀ e.dst = loopMaxDist G u₀ w), w.length))

private lemma dist_pred_of_adj_max {V : Type*} {G : SimpleGraph V}
    (hG : PaperLib.SimpleGraph.IsMedianGraph G)
    (u₀ : V) {a b : V} (M : ℕ) (hadj : G.Adj a b) (hb : G.dist u₀ b = M)
    (ha_le : G.dist u₀ a ≤ M) : G.dist u₀ a = M - 1 ∧ 1 ≤ M := by
  have htri1 := hG.connected.dist_triangle (u := u₀) (v := b) (w := a)
  have htri2 := hG.connected.dist_triangle (u := u₀) (v := a) (w := b)
  rw [G.dist_eq_one_iff_adj.mpr hadj.symm, hb] at htri1
  rw [G.dist_eq_one_iff_adj.mpr hadj, hb] at htri2
  have hne := dist_ne_of_adj hG u₀ hadj; omega

private lemma isSimplyConnected_fourCycleSquareComplex {V : Type*} {G : SimpleGraph V}
    (hG : PaperLib.SimpleGraph.IsMedianGraph G) : (fourCycleSquareComplex G).IsSimplyConnected := by
  let X := fourCycleSquareComplex G; obtain ⟨u₀⟩ := hG.connected.nonempty
  refine PaperLib.SquareComplex.isSimplyConnected_of_connected_basepoint
    ((oneSkeleton_fourCycleSquareComplex G).symm ▸ hG.connected) u₀ fun w hw ↦ ?_
  induction hmeas : loopMeasure G u₀ w using WellFoundedLT.induction generalizing w with
  | ind n ih =>
    by_cases hnil : w = []; · subst hnil; exact PaperLib.SquareComplex.Homotopic.refl _
    obtain ⟨e₁, he₁_mem, he₁_max⟩ := exists_mem_loopMaxDist G u₀ hnil
    let M := loopMaxDist G u₀ w
    have hM_pos : 1 ≤ M := by
      rcases w with _ | ⟨e₀, t₀⟩; · exact absurd rfl hnil
      have hd0 : G.dist u₀ e₀.dst = 1 := G.dist_eq_one_iff_adj.mpr
        ((show e₀.src = u₀ from (PaperLib.SquareComplex.isPath_cons.mp hw).1) ▸ e₀.adj)
      have hle := dist_le_loopMaxDist G u₀ (w := e₀ :: t₀) List.mem_cons_self; omega
    obtain ⟨p, r, rfl⟩ := List.append_of_mem he₁_mem
    obtain ⟨x, hp, hm₂⟩ := PaperLib.SquareComplex.isPath_append.mp hw
    obtain ⟨hs1, hm₂'⟩ := PaperLib.SquareComplex.isPath_cons.mp hm₂
    dsimp only [X, fourCycleSquareComplex] at hs1
    rcases r with _ | ⟨e₂, s⟩
    · have h_eq : e₁.dst = u₀ := PaperLib.SquareComplex.isPath_nil.mp hm₂'
      rw [h_eq, G.dist_self] at he₁_max; omega
    obtain ⟨hs2, _⟩ := PaperLib.SquareComplex.isPath_cons.mp hm₂'
    dsimp only [X, fourCycleSquareComplex] at hs2
    have hxv : G.Adj e₁.src e₁.dst := e₁.adj; have hvy : G.Adj e₁.dst e₂.dst := hs2 ▸ e₂.adj
    have hx_le : G.dist u₀ e₁.src ≤ M := by
      rcases p.eq_nil_or_concat with rfl | ⟨_, a, rfl⟩
      · rw [hs1, ← PaperLib.SquareComplex.isPath_nil.mp hp, G.dist_self]; omega
      obtain ⟨_, _, ha⟩ :=
        PaperLib.SquareComplex.isPath_append.mp (List.concat_eq_append ▸ hp)
      exact (PaperLib.SquareComplex.isPath_nil.mp
          (PaperLib.SquareComplex.isPath_cons.mp ha).2).trans
        hs1.symm ▸ dist_le_loopMaxDist G u₀ (by simp)
    have hy_le : G.dist u₀ e₂.dst ≤ M := dist_le_loopMaxDist G u₀ (by simp)
    obtain ⟨hdx, _⟩ := dist_pred_of_adj_max hG u₀ M hxv he₁_max hx_le
    obtain ⟨hdy, _⟩ := dist_pred_of_adj_max hG u₀ M hvy.symm he₁_max hy_le
    have hM' : loopMaxDist G u₀ (p ++ e₁ :: e₂ :: s) = M := rfl
    have h1 : decide (G.dist u₀ e₁.dst = M) = true := decide_eq_true he₁_max
    have hstep {w' : List (FourCycleEdge G)} (hw' : X.Homotopic u₀ u₀ (p ++ e₁ :: e₂ :: s) w')
        (hle : loopMaxDist G u₀ w' ≤ M) (hcnt : loopMaxDist G u₀ w' = M →
          w'.countP (fun e ↦ decide (G.dist u₀ e.dst = M)) <
            (p ++ e₁ :: e₂ :: s).countP (fun e ↦ decide (G.dist u₀ e.dst = M))) :
        X.Homotopic u₀ u₀ (p ++ e₁ :: e₂ :: s) [] := by
      refine hw'.trans (ih (loopMeasure G u₀ w') ?_ w' (hw'.isPath_iff.mp hw) rfl)
      rw [← hmeas, loopMeasure, loopMeasure, Prod.Lex.toLex_lt_toLex]
      exact (lt_or_eq_of_le hle).elim Or.inl fun heq ↦ Or.inr
        ⟨heq, Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by simpa [heq, hM'] using hcnt heq))⟩
    by_cases hxy : e₁.src = e₂.dst
    · have hopp : e₂ = X.opp e₁ := X.eq_opp_of_src_tgt hs2 hxy.symm
      exact hstep (hopp ▸ PaperLib.SquareComplex.Homotopic.of_reducesTo
          (PaperLib.SquareComplex.ReducesTo.delete_of_isPath (hopp ▸ hw)))
        (loopMaxDist_le_of_forall G u₀ fun e he ↦ dist_le_loopMaxDist G u₀
          (by simp only [List.mem_append, List.mem_cons] at he ⊢; tauto)) fun _ ↦ by
        simp only [List.countP_append, List.countP_cons, h1, ↓reduceIte]; split_ifs <;> omega
    · obtain ⟨m, hmx, hmy, hdm⟩ := hG.quadrangle_condition hxy hxv.symm hvy hdx hdy
      let f₁ : FourCycleEdge G := ⟨e₁.src, m, hmx.symm⟩
      let f₂ : FourCycleEdge G := ⟨m, e₂.dst, hmy⟩
      have hmv : m ≠ e₁.dst := fun heq ↦ by rw [heq, he₁_max] at hdm; omega
      have hsq : X.isSquare e₁ e₂ (X.opp f₂) (X.opp f₁) :=
        ⟨hs2.symm, rfl, rfl, rfl, hxy, hs2.symm ▸ hmv.symm⟩
      have hf1 : decide (G.dist u₀ f₁.dst = M) = false := decide_eq_false (by dsimp [f₁]; omega)
      have hf2 : decide (G.dist u₀ f₂.dst = M) = false := decide_eq_false (by dsimp [f₂]; omega)
      refine hstep (PaperLib.SquareComplex.Homotopic.of_reducesTo (Relation.ReflTransGen.single
        (.squareFlip hw (by simpa only [X.opp_opp] using
          PaperLib.SquareComplex.SquareFlipStep.flip (X := X) p s hsq))))
        (loopMaxDist_le_of_forall G u₀ fun e he ↦ by
          simp only [List.mem_append, List.mem_cons] at he
          rcases he with hp_mem | rfl | rfl | hs_mem
          exacts [dist_le_loopMaxDist G u₀ (by simp [hp_mem]),
            by change G.dist u₀ m ≤ M; omega, hy_le,
            dist_le_loopMaxDist G u₀ (by simp [hs_mem])]) fun _ ↦ by
        simp only [List.countP_append, List.countP_cons, hf1, hf2, h1,
          Bool.false_eq_true, ↓reduceIte]; omega

/-- **CAT(0) equivalence for median graphs**: a simple graph `G` is a median graph if and only
if its canonical four-cycle square complex `fourCycleSquareComplex G` is combinatorial CAT(0). -/
theorem isMedianGraph_iff_isCATZero_fourCycleSquareComplex {V : Type*} (G : SimpleGraph V) :
    PaperLib.SimpleGraph.IsMedianGraph G ↔ (fourCycleSquareComplex G).IsCATZero := by
  refine ⟨fun hG ↦ ⟨isSimplyConnected_fourCycleSquareComplex hG,
    (PaperLib.SquareComplex.isEmbeddedSquares_iff_diag_ne _).mpr fun _ _ _ _ h ↦ h.2.2.2.2.1,
    noSharedConsecutiveEdges_fourCycleSquareComplex hG,
    threeSquareCyclesSpanCube_fourCycleSquareComplex hG⟩, fun ⟨hSC, hEmb, hNoSh, hCube⟩ ↦ ?_⟩
  have hm := PaperLib.SquareComplex.isMedianGraph_oneSkeleton hSC hEmb hNoSh hCube
  rwa [oneSkeleton_fourCycleSquareComplex] at hm

end FourCycleComplexAndCATZero

section MedianAlgebraOfGraph

/-- Distributivity of the metric median operation on any median graph, proved via the
hyperplane parity embedding of `fourCycleSquareComplex G`. -/
theorem isMedianGraph_median_distrib {V : Type*} {G : SimpleGraph V}
    (hG : PaperLib.SimpleGraph.IsMedianGraph G) (x y z u v : V) :
    hG.median (hG.median x y z) u v = hG.median x (hG.median y u v) (hG.median z u v) := by
  let X := fourCycleSquareComplex G
  obtain ⟨hSC, hEmb, hNoSh, hCube⟩ := (isMedianGraph_iff_isCATZero_fourCycleSquareComplex G).mp hG
  obtain ⟨v₀⟩ := hG.connected.nonempty; apply X.hyperplaneEmbed_injective hSC hEmb hNoSh hCube v₀
  ext H
  have hmed_eq : ∀ a b c : V, X.hyperplaneEmbed v₀ (hG.median a b c) H = Bool.median3
      (X.hyperplaneEmbed v₀ a H) (X.hyperplaneEmbed v₀ b H) (X.hyperplaneEmbed v₀ c H) :=
    fun a b c ↦ X.hyperplaneEmbed_eq_median3_of_isMedian hSC hEmb hNoSh hCube v₀
      ((oneSkeleton_fourCycleSquareComplex G).symm ▸ hG.isMedian_median a b c) H
  simp only [hmed_eq]
  cases X.hyperplaneEmbed v₀ x H <;> cases X.hyperplaneEmbed v₀ y H <;>
    cases X.hyperplaneEmbed v₀ z H <;>
    cases X.hyperplaneEmbed v₀ u H <;> cases X.hyperplaneEmbed v₀ v H <;> decide

/-- Canonical `MedianAlgebra` structure on the vertex type of a median graph `G`. Registered as
`@[instance_reducible]` rather than a global `instance` because distinct graphs may share `V`. -/
@[expose, instance_reducible]
noncomputable def medianAlgebraOfIsMedianGraph {V : Type*} {G : SimpleGraph V}
    (hG : PaperLib.SimpleGraph.IsMedianGraph G) : MedianAlgebra V where
  median := hG.median; median_comm_right := hG.median_comm_right
  median_comm_left := hG.median_comm_left; median_self_left := hG.median_self_left
  median_distrib := isMedianGraph_median_distrib hG

@[simp] lemma medianAlgebraOfIsMedianGraph_median {V : Type*} {G : SimpleGraph V}
    (hG : PaperLib.SimpleGraph.IsMedianGraph G) (x y z : V) :
    @MedianAlgebra.median V (medianAlgebraOfIsMedianGraph hG) x y z = hG.median x y z := rfl
/-- In `medianAlgebraOfIsMedianGraph hG`, `PaperLib.SimpleGraph.IsMedian G x y z m` holds iff
`m = median x y z`. -/
theorem isMedian_iff_eq_median {V : Type*} {G : SimpleGraph V}
    (hG : PaperLib.SimpleGraph.IsMedianGraph G) {x y z m : V} :
    PaperLib.SimpleGraph.IsMedian G x y z m ↔
      m = @MedianAlgebra.median V (medianAlgebraOfIsMedianGraph hG) x y z :=
  ⟨fun hm ↦ (hG.median_eq_of_isMedian hm).symm, fun hm ↦ hm ▸ hG.isMedian_median x y z⟩
/-- Every median graph has nonempty vertex type. -/
theorem nonempty_of_isMedianGraph {V : Type*} {G : SimpleGraph V}
    (hG : PaperLib.SimpleGraph.IsMedianGraph G) : Nonempty V := hG.connected.nonempty
/-- In `medianAlgebraOfIsMedianGraph hG`, the median interval `interval u v` coincides with the
metric interval `{ w | G.dist u v = G.dist u w + G.dist w v }`. -/
theorem mem_interval_iff_dist_add {V : Type*} {G : SimpleGraph V}
    (hG : PaperLib.SimpleGraph.IsMedianGraph G) {u v w : V} :
    w ∈ @MedianAlgebra.interval V (medianAlgebraOfIsMedianGraph hG) u v ↔
      G.dist u v = G.dist u w + G.dist w v := by
  rw [@mem_interval_iff V (medianAlgebraOfIsMedianGraph hG), medianAlgebraOfIsMedianGraph_median]
  exact ⟨fun hw ↦ (hw ▸ hG.isMedian_median u v w).1,
    fun hdist ↦ hG.median_eq_of_isMedian ⟨hdist, by simp, by simp [G.dist_comm]⟩⟩
/-- Along an edge `G.Adj u v`, the median interval `interval u v` equals `{u, v}`. -/
theorem interval_eq_pair_of_adj {V : Type*} {G : SimpleGraph V}
    (hG : PaperLib.SimpleGraph.IsMedianGraph G) {u v : V} (huv : G.Adj u v) :
    @MedianAlgebra.interval V (medianAlgebraOfIsMedianGraph hG) u v = {u, v} := by
  ext w; rw [mem_interval_iff_dist_add hG, G.dist_eq_one_iff_adj.mpr huv]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ (show G.dist u w = 0 ∨ G.dist w v = 0 by omega).elim
    (fun h0 ↦ Or.inl (hG.connected.dist_eq_zero_iff.mp h0).symm)
    (fun h0 ↦ Or.inr (hG.connected.dist_eq_zero_iff.mp h0)), ?_⟩
  rintro (rfl | rfl) <;> simp [G.dist_eq_one_iff_adj.mpr huv]
/-- **Unique separating half-space for each edge**: in a median graph, every oriented edge
`G.Adj u v` determines a unique half-space `h` containing `u` and avoiding `v`. -/
theorem existsUnique_halfSpace_of_adj {V : Type*} {G : SimpleGraph V}
    (hG : PaperLib.SimpleGraph.IsMedianGraph G) {u v : V} (huv : G.Adj u v) :
    ∃! h : @HalfSpace V (medianAlgebraOfIsMedianGraph hG), u ∈ h ∧ v ∉ h := by
  let _ := medianAlgebraOfIsMedianGraph hG
  obtain ⟨h, hsep⟩ := nonempty_sepHalfSpaces_of_disjoint (isConvex_singleton u)
    (isConvex_singleton v) ⟨u, rfl⟩ ⟨v, rfl⟩ (Set.disjoint_singleton.mpr huv.ne)
  simp only [mem_sepHalfSpaces_iff, separates_iff, Set.singleton_subset_iff] at hsep
  refine ⟨h, hsep, fun h' ⟨hu', hv'⟩ ↦ ?_⟩; ext x
  have hm_mem : median u v x ∈ ({u, v} : Set V) := by
    rw [← interval_eq_pair_of_adj hG huv]; exact median_mem_interval u v x
  have hcheck (k : HalfSpace V) (huk : u ∈ k) (hvk : v ∉ k) : x ∈ k ↔ median u v x = u := by
    refine ⟨fun hxk ↦ hm_mem.elim id fun hm ↦ False.elim (hvk (k.isConvex huk hxk ?_)),
      fun hmu ↦ by_contra fun hnx ↦ k.compl_isConvex hvk hnx ?_ huk⟩
    · exact hm ▸ (median_comm_right u v x ▸ median_mem_interval u x v)
    · exact ((median_rotate u v x).symm.trans hmu) ▸ median_mem_interval v x u
  rw [hcheck h hsep.1 hsep.2, hcheck h' hu' hv']
end MedianAlgebraOfGraph

/-! ### 4. Helly Gated Convexity, Hypercube Embedding `{0, 1}^{|ℋ|/2}` & 5-Tree Witness -/

section HellyGatedAndHypercube
/-- In any finite median algebra, every nonempty convex subset is gate-convex. -/
theorem isGateConvex_of_isConvex_of_finite {M : Type*} [MedianAlgebra M] [Finite M]
    {C : Set M} (hC : IsConvex C) (hCne : C.Nonempty) : IsGateConvex C := by
  classical
  let _ := Fintype.ofFinite M; intro x; obtain ⟨y₀, hy₀⟩ := hCne
  obtain ⟨y, hy_mem, hy_min⟩ := Finset.exists_min_image (Finset.univ.filter (· ∈ C))
    (fun z ↦ (Finset.univ.filter (· ∈ interval x z)).card)
    ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, hy₀⟩⟩
  have hyC : y ∈ C := (Finset.mem_filter.mp hy_mem).2
  refine ⟨y, hyC, fun z hz ↦ ?_⟩; let m := median x y z
  have hmC : m ∈ C := hC hyC hz
    (by rw [show m = median y z x from median_rotate x y z]; exact median_mem_interval y z x)
  have hm_sub : Finset.univ.filter (· ∈ interval x m) ⊆
      Finset.univ.filter (· ∈ interval x y) :=
    fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ w,
      interval_subset_of_mem (median_mem_interval x y z) (Finset.mem_filter.mp hw).2⟩
  have hcard_eq : (Finset.univ.filter (· ∈ interval x m)).card =
      (Finset.univ.filter (· ∈ interval x y)).card := le_antisymm (Finset.card_le_card hm_sub)
    (hy_min m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmC⟩))
  have hy_int_m : y ∈ interval x m := (Finset.mem_filter.mp (Finset.eq_of_subset_of_card_le
    hm_sub hcard_eq.ge ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ y, right_mem_interval x y⟩)).2
  have hm_eq_y : y = m := (mem_interval_iff.mp hy_int_m).symm.trans ((median_comm_left x m y).trans
    ((median_rotate m x y).trans (mem_interval_iff.mp (median_mem_interval x y z))))
  rw [hm_eq_y, show m = median x z y from median_comm_right x y z]
  exact median_mem_interval x z y
/-- In a finite nonempty median algebra, gate-convexity is equivalent to nonempty convexity. -/
theorem isGateConvex_iff_isConvex_nonempty_of_finite {M : Type*} [MedianAlgebra M]
    [Finite M] [Nonempty M] (C : Set M) : IsGateConvex C ↔ IsConvex C ∧ C.Nonempty :=
  ⟨fun h ↦ ⟨h.isConvex, h.nonempty⟩, fun ⟨h1, h2⟩ ↦ isGateConvex_of_isConvex_of_finite h1 h2⟩
/-- **Helly's theorem for gate-convex sets (Finset form)**: any nonempty finite family of
pairwise-intersecting gate-convex sets in a median algebra has nonempty gate-convex intersection. -/
theorem isGateConvex_sInter_of_pairwise_nonempty_inter {M : Type*} [MedianAlgebra M] {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) {C : ι → Set M} (hgate : ∀ i ∈ s, IsGateConvex (C i))
    (hpw : ∀ i ∈ s, ∀ j ∈ s, (C i ∩ C j).Nonempty) :
    (⋂ i ∈ s, C i).Nonempty ∧ IsGateConvex (⋂ i ∈ s, C i) := by
  classical
  have hne : (⋂ i ∈ s, C i).Nonempty :=
    sInter_finset_nonempty_of_pairwise_nonempty_inter hs (fun i hi ↦ (hgate i hi).isConvex) hpw
  refine ⟨hne, ?_⟩
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t _ ih =>
    by_cases ht : t.Nonempty
    · have hg i (hi : i ∈ t) := hgate i (Finset.mem_insert_of_mem hi)
      have hp := fun i hi j hj ↦
        hpw i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
      have hne_t := sInter_finset_nonempty_of_pairwise_nonempty_inter ht
        (fun i hi ↦ (hg i hi).isConvex) hp
      have heq : (⋂ i ∈ insert a t, C i) = C a ∩ ⋂ i ∈ t, C i := by ext x; simp
      rw [heq]
      exact (hgate a (Finset.mem_insert_self a t)).inter (ih ht hg hp hne_t) (heq ▸ hne)
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      simpa using hgate a (Finset.mem_insert_self a t)
/-- **Helly's theorem for gate-convex sets (finite indexed form)**: any nonempty finite indexed
family of pairwise-intersecting gate-convex sets has nonempty gate-convex intersection. -/
theorem isGateConvex_iInter_of_pairwise_nonempty_inter {M : Type*} [MedianAlgebra M] {ι : Type*}
    [Finite ι] [Nonempty ι] {C : ι → Set M} (hgate : ∀ i, IsGateConvex (C i))
    (hpw : ∀ i j, (C i ∩ C j).Nonempty) :
    (⋂ i, C i).Nonempty ∧ IsGateConvex (⋂ i, C i) := by
  classical cases nonempty_fintype ι
  rw [show (⋂ i, C i) = ⋂ i ∈ (Finset.univ : Finset ι), C i by ext x; simp]
  exact isGateConvex_sInter_of_pairwise_nonempty_inter Finset.univ_nonempty
    (fun i _ ↦ hgate i) (fun i _ j _ ↦ hpw i j)
/-- Bijection `HalfSpace M ≃ Wall M × Bool` induced by a wall section on a median algebra. -/
@[expose] noncomputable def halfSpaceEquivWallProdBool (M : Type*) [MedianAlgebra M] :
    HalfSpace M ≃ Wall M × Bool := by
  classical
  let σ : Wall M → HalfSpace M := fun w ↦ w.exists_rep.choose
  have hσ : ∀ w, (σ w).toWall = w := fun w ↦ w.exists_rep.choose_spec
  refine ⟨fun h ↦ (h.toWall, decide (h = σ h.toWall)),
    fun p ↦ if p.2 then σ p.1 else (σ p.1).compl, fun h ↦ ?_, fun ⟨w, b⟩ ↦ ?_⟩
  · dsimp only; by_cases heq : h = σ h.toWall
    · simp only [decide_eq_true heq, ↓reduceIte]; exact heq.symm
    simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact (Wall.mk_eq_mk_iff.mp (hσ h.toWall)).elim (fun h1 ↦ absurd h1.symm heq)
      fun h1 ↦ by rw [h1, HalfSpace.compl_compl]
  · cases b <;> dsimp only
    · have hne : (σ w).compl ≠ σ ((σ w).compl.toWall) := by
        rw [HalfSpace.toWall_compl, hσ w]; intro hc
        obtain ⟨x, hx⟩ := (σ w).nonempty; exact ((SetLike.ext_iff.mp hc x).mpr hx) hx
      simpa [HalfSpace.toWall_compl, hσ w] using hne
    · simp [hσ w]
@[simp] theorem halfSpaceEquivWallProdBool_apply {M : Type*} [MedianAlgebra M]
    (h : HalfSpace M) : (halfSpaceEquivWallProdBool M h).1 = h.toWall := rfl
/-- Every median algebra satisfies `Nat.card (HalfSpace M) = 2 * Nat.card (Wall M)`. -/
theorem natCard_halfSpace_eq_two_mul_natCard_wall (M : Type*) [MedianAlgebra M] :
    Nat.card (HalfSpace M) = 2 * Nat.card (Wall M) := by
  rw [Nat.card_congr (halfSpaceEquivWallProdBool M), Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]
/-- In any median algebra, `Nat.card (Wall M) = Nat.card (HalfSpace M) / 2`. -/
theorem natCard_wall_eq_natCard_halfSpace_div_two (M : Type*) [MedianAlgebra M] :
    Nat.card (Wall M) = Nat.card (HalfSpace M) / 2 := by
  rw [natCard_halfSpace_eq_two_mul_natCard_wall M]; omega

private lemma halfSpace_mem_range_adj {V : Type*} {G : SimpleGraph V}
    (hG : PaperLib.SimpleGraph.IsMedianGraph G)
    (h : @HalfSpace V (medianAlgebraOfIsMedianGraph hG)) :
    ∃ u v : V, G.Adj u v ∧ u ∈ h ∧ v ∉ h := by
  classical
  let _ := medianAlgebraOfIsMedianGraph hG
  obtain ⟨a, ha⟩ := h.nonempty; obtain ⟨b, hb⟩ := h.compl_nonempty; obtain ⟨p⟩ := hG.connected a b
  induction p with
  | nil => exact absurd ha hb
  | @cons u v _ huv _ ih => exact if hv : v ∈ h then ih hv hb else ⟨u, v, huv, ha, hv⟩

/-- For any median graph `G` with finite wall set and any wall section `σ`, the wall-evaluation
map into `Wall V → Bool` preserves shortest-path distances as Hamming distances. -/
theorem wallSectionEval_dist_eq_hammingDist {V : Type*} {G : SimpleGraph V}
    (hG : PaperLib.SimpleGraph.IsMedianGraph G)
    [instFinW : Fintype (@Wall V (medianAlgebraOfIsMedianGraph hG))]
    (σ : @Wall V (medianAlgebraOfIsMedianGraph hG) →
      @HalfSpace V (medianAlgebraOfIsMedianGraph hG))
    (hσ : ∀ w, @HalfSpace.toWall V (medianAlgebraOfIsMedianGraph hG) (σ w) = w) (u v : V) :
    let _ := medianAlgebraOfIsMedianGraph hG
    G.dist u v = hammingDist (fun w ↦ (σ w).toMedianHom u) (fun w ↦ (σ w).toMedianHom v) := by
  classical
  intro _; let φ : V → Wall V → Bool := fun x w ↦ (σ w).toMedianHom x
  suffices hmain : ∀ (k : ℕ) (u v : V), G.dist u v = k → G.dist u v = hammingDist (φ u) (φ v) from
    hmain (G.dist u v) u v rfl
  intro k; induction k with
  | zero => intro u v hk; obtain rfl := hG.connected.dist_eq_zero_iff.mp hk; simp
  | succ n ih =>
    intro u v hk; obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist u v
    rw [hk] at hp; cases p with
    | nil => simp at hp
    | @cons _ u' _ huu' p' =>
      have hdist_u'v : G.dist u' v = n := by
        have h1 : G.dist u' v ≤ n := (by simpa using hp : p'.length = n) ▸ G.dist_le p'
        have htri := hG.connected.dist_triangle (u := u) (v := u') (w := v)
        rw [G.dist_eq_one_iff_adj.mpr huu', hk] at htri; omega
      have hu'_int : u' ∈ interval u v := (mem_interval_iff_dist_add hG).mpr
        (by rw [hk, G.dist_eq_one_iff_adj.mpr huu', hdist_u'v]; omega)
      obtain ⟨h₀, ⟨hu_h₀, hu'_nh₀⟩, huniq⟩ := existsUnique_halfSpace_of_adj hG huu'
      let w₀ : Wall V := h₀.toWall
      have hv_nh₀ : v ∉ h₀ := fun hv ↦ hu'_nh₀ (h₀.isConvex hu_h₀ hv hu'_int)
      have hside : φ u w₀ ≠ φ v w₀ ∧ φ u' w₀ = φ v w₀ := by
        rcases Wall.mk_eq_mk_iff.mp (hσ w₀) with h_eq | h_eq <;> simp [φ, h_eq,
          HalfSpace.toMedianHom_compl, (h₀.toMedianHom_eq_true_iff u).mpr hu_h₀,
          (h₀.toMedianHom_eq_false_iff u').mpr hu'_nh₀,
          (h₀.toMedianHom_eq_false_iff v).mpr hv_nh₀]
      have hother : ∀ w : Wall V, w ≠ w₀ → φ u w = φ u' w := fun w hne ↦ by_contra fun hnv ↦ by
        by_cases hu : u ∈ σ w <;> by_cases hu' : u' ∈ σ w
        · simp [φ, (σ w).toMedianHom_eq_true_iff _ |>.mpr hu,
            (σ w).toMedianHom_eq_true_iff _ |>.mpr hu'] at hnv
        · exact hne ((hσ w).symm.trans (congrArg HalfSpace.toWall (huniq (σ w) ⟨hu, hu'⟩)))
        · exact hne ((hσ w).symm.trans ((HalfSpace.toWall_compl (σ w)).symm.trans
            (congrArg HalfSpace.toWall (huniq (σ w).compl ⟨hu, fun h ↦ h hu'⟩))))
        · simp [φ, (σ w).toMedianHom_eq_false_iff _ |>.mpr hu,
            (σ w).toMedianHom_eq_false_iff _ |>.mpr hu'] at hnv
      have hfilt : (Finset.univ.filter fun w : Wall V ↦ φ u w ≠ φ v w) =
          insert w₀ (Finset.univ.filter fun w : Wall V ↦ φ u' w ≠ φ v w) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hw : w = w₀ <;> [(subst hw; simp [hside.1]); simp [hw, hother w hw]]
      rw [hammingDist, hfilt, Finset.card_insert_of_notMem (by simp [hside.2]),
        ← hammingDist, ← ih u' v hdist_u'v, hdist_u'v, hk]

/-- Canonical wall-section induced graph embedding `G ↪g indexedHypercubeGraph (Wall V)` for a
finite median graph `G`. -/
@[expose] noncomputable def wallSectionEvalEmbedding {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : PaperLib.SimpleGraph.IsMedianGraph G) :
    G ↪g SimpleGraph.indexedHypercubeGraph (@Wall V (medianAlgebraOfIsMedianGraph hG)) :=
  let _ := medianAlgebraOfIsMedianGraph hG
  let _ : Fintype (Wall V) :=
    @Fintype.ofFinite _ (Finite.of_surjective HalfSpace.toWall Wall.exists_rep)
  let σ : Wall V → HalfSpace V := fun w ↦ w.exists_rep.choose
  let φ : V → Wall V → Bool := fun x w ↦ (σ w).toMedianHom x
  have hdist := wallSectionEval_dist_eq_hammingDist hG σ fun w ↦ w.exists_rep.choose_spec
  { toFun := φ
    inj' := fun u v heq ↦ hG.connected.dist_eq_zero_iff.mp <| by
      have hfeq : (fun w ↦ (σ w).toMedianHom u) = fun w ↦ (σ w).toMedianHom v := heq
      rw [hdist u v, hfeq, hammingDist_self]
    map_rel_iff' := fun {u v} ↦ by
      change (SimpleGraph.indexedHypercubeGraph (Wall V)).Adj (φ u) (φ v) ↔ G.Adj u v
      rw [SimpleGraph.indexedHypercubeGraph_eq_hammingGraph,
        SimpleGraph.hammingGraph_adj_iff_hammingDist_eq_one, ← hdist u v, G.dist_eq_one_iff_adj] }

/-- **Finite median graph hypercube embedding and Helly gated convexity theorem**: every finite
median graph `G` admits an isometric, median-preserving induced graph embedding into the hypercube
`hypercubeGraph (|ℋ(V)| / 2)` (`= hypercubeGraph |Wall V|`) with median-closed range, and every
nonempty convex set is gate-convex with the Helly finite-intersection property. -/
theorem finiteMedianGraph_isometricEmbed_hypercube {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : PaperLib.SimpleGraph.IsMedianGraph G) :
    let _ := medianAlgebraOfIsMedianGraph hG
    let m := Nat.card (HalfSpace V) / 2
    m = Nat.card (Wall V) ∧
      (∃ e : G ↪g SimpleGraph.hypercubeGraph m,
        (∀ u v : V, G.dist u v = (SimpleGraph.hypercubeGraph m).dist (e u) (e v)) ∧
        (∀ u v : V, G.edist u v = (SimpleGraph.hypercubeGraph m).edist (e u) (e v)) ∧
        (∀ x y z : V, e (hG.median x y z) = median (e x) (e y) (e z)) ∧
        IsMedianSubalgebra (Set.range e)) ∧
      (∀ C : Set V, IsGateConvex C ↔ IsConvex C ∧ C.Nonempty) ∧
      (∀ {ι : Type v} [Finite ι] [Nonempty ι] {C : ι → Set V},
        (∀ i, IsGateConvex (C i)) → (∀ i j, (C i ∩ C j).Nonempty) →
        (⋂ i, C i).Nonempty ∧ IsGateConvex (⋂ i, C i)) := by
  let _ := medianAlgebraOfIsMedianGraph hG; let _ : Nonempty V := nonempty_of_isMedianGraph hG
  let _ : Fintype (Wall V) :=
    @Fintype.ofFinite _ (Finite.of_surjective HalfSpace.toWall Wall.exists_rep)
  have hm_eq : Nat.card (HalfSpace V) / 2 = Nat.card (Wall V) :=
    (natCard_wall_eq_natCard_halfSpace_div_two V).symm
  let eqv : Wall V ≃ Fin (Nat.card (HalfSpace V) / 2) := Fintype.equivFinOfCardEq
    (by rw [Nat.card_eq_fintype_card (α := Wall V)] at hm_eq; exact hm_eq.symm)
  let σ : Wall V → HalfSpace V := fun w ↦ w.exists_rep.choose
  let φ : V → Wall V → Bool := fun x w ↦ (σ w).toMedianHom x
  have hdistW := wallSectionEval_dist_eq_hammingDist hG σ fun w ↦ w.exists_rep.choose_spec
  let ψ : MedianHom V (Fin (Nat.card (HalfSpace V) / 2) → Bool) :=
    Pi.medianHomPi fun i ↦ (σ (eqv.symm i)).toMedianHom
  have hhamm : ∀ u v : V, hammingDist (ψ u) (ψ v) = hammingDist (φ u) (φ v) := fun u v ↦ by
    classical
    simp only [hammingDist, ψ, φ, Pi.medianHomPi_apply]
    refine Finset.card_bij (fun i _ ↦ eqv.symm i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ eqv.symm.injective h) fun w hw ↦ ⟨eqv w,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hw).2⟩,
        eqv.symm_apply_apply w⟩
  have hdist : ∀ u v : V,
      G.dist u v = (SimpleGraph.hypercubeGraph (Nat.card (HalfSpace V) / 2)).dist (ψ u) (ψ v) :=
    fun u v ↦ by rw [SimpleGraph.dist_hypercubeGraph, hhamm u v]; exact hdistW u v
  let e : G ↪g SimpleGraph.hypercubeGraph (Nat.card (HalfSpace V) / 2) :=
    { toFun := ψ
      inj' := fun u v heq ↦ hG.connected.dist_eq_zero_iff.mp (by rw [hdist u v, heq]; simp)
      map_rel_iff' := fun {u v} ↦ by
        change (SimpleGraph.hypercubeGraph _).Adj (ψ u) (ψ v) ↔ G.Adj u v
        rw [SimpleGraph.hypercubeGraph_eq_hammingGraph,
          SimpleGraph.hammingGraph_adj_iff_hammingDist_eq_one,
          ← SimpleGraph.dist_hypercubeGraph, ← hdist u v, G.dist_eq_one_iff_adj] }
  refine ⟨hm_eq, ⟨e, hdist, fun u v ↦ ?_, fun x y z ↦ ψ.map_median x y z,
    IsMedianSubalgebra.range ψ⟩, fun C ↦ isGateConvex_iff_isConvex_nonempty_of_finite C,
    fun hgate hpw ↦ isGateConvex_iInter_of_pairwise_nonempty_inter hgate hpw⟩
  rw [← (hG.connected u v).coe_dist_eq_edist, hdist u v]
  exact ((SimpleGraph.connected_hypercubeGraph _) (e u) (e v)).coe_dist_eq_edist

/-- Explicit 5-vertex branching tree `0 - 1 - 2 - {3, 4}` on `Fin 5`. -/
@[expose] def fiveTreeGraph : SimpleGraph (Fin 5) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h | h | h | h <;> tauto⟩
  loopless := ⟨fun x h ↦ by fin_cases x <;> simp at h⟩

@[simp] lemma fiveTreeGraph_adj {u v : Fin 5} : fiveTreeGraph.Adj u v ↔
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) := Iff.rfl

/-- `fiveTreeGraph` is connected. -/
theorem fiveTreeGraph_connected : fiveTreeGraph.Connected := by
  obtain ⟨h01, h12⟩ : fiveTreeGraph.Adj 0 1 ∧ fiveTreeGraph.Adj 1 2 := by simp
  have hr : ∀ v : Fin 5, fiveTreeGraph.Reachable 0 v := fun
    | 0 => .refl 0 | 1 => h01.reachable | 2 => h01.reachable.trans h12.reachable
    | 3 => (h01.reachable.trans h12.reachable).trans (by simp : fiveTreeGraph.Adj 2 3).reachable
    | 4 => (h01.reachable.trans h12.reachable).trans (by simp : fiveTreeGraph.Adj 2 4).reachable
  exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩

private def fiveTreeEdgeEquiv : Fin 4 ≃ fiveTreeGraph.edgeSet where
  toFun | 0 => ⟨s(0, 1), by simp⟩ | 1 => ⟨s(1, 2), by simp⟩
        | 2 => ⟨s(2, 3), by simp⟩ | 3 => ⟨s(2, 4), by simp⟩
  invFun e := Sym2.lift ⟨fun a b ↦
    if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 0 else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 1
    else if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 2 else 3,
    fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl⟩ e.1
  left_inv i := by fin_cases i <;> rfl
  right_inv e := by
    rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
    apply Subtype.ext; fin_cases a <;> fin_cases b <;>
      first | { simp [fiveTreeGraph_adj] at he; done } | rfl | exact Sym2.eq_swap

/-- `fiveTreeGraph` is a tree. -/
theorem fiveTreeGraph_isTree : fiveTreeGraph.IsTree :=
  SimpleGraph.isTree_iff_connected_and_card.mpr ⟨fiveTreeGraph_connected,
    by rw [← Nat.card_congr fiveTreeEdgeEquiv, Nat.card_fin, Nat.card_fin]⟩

private def fiveTreeEmbed : Fin 5 → Fin 4 → Bool
  | 0 => ![false, false, false, false] | 1 => ![true, false, false, false]
  | 2 => ![true, true, false, false] | 3 => ![true, true, true, false]
  | 4 => ![true, true, false, true]

private def fiveTreeMed (u v w : Fin 5) : Fin 5 :=
  if u = v ∨ u = w then u else if v = w then v
  else if (u = 0 ∨ v = 0 ∨ w = 0) ∧ (u = 1 ∨ v = 1 ∨ w = 1) then 1 else 2

private def fiveTreeDistVal : Fin 5 → Fin 5 → ℕ
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => 0
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 | 2, 4 | 4, 2 => 1
  | 0, 2 | 2, 0 | 1, 3 | 3, 1 | 1, 4 | 4, 1 | 3, 4 | 4, 3 => 2 | _, _ => 3

private lemma fiveTreeEmbed_dist (u v : Fin 5) :
    fiveTreeGraph.dist u v =
      (SimpleGraph.hypercubeGraph 4).dist (fiveTreeEmbed u) (fiveTreeEmbed v) := by
  let hhom : fiveTreeGraph →g SimpleGraph.hypercubeGraph 4 := ⟨fiveTreeEmbed, fun {a b} hab ↦ by
    rw [SimpleGraph.hypercubeGraph_eq_hammingGraph,
      SimpleGraph.hammingGraph_adj_iff_hammingDist_eq_one]
    simp only [fiveTreeGraph_adj] at hab
    fin_cases a <;> fin_cases b <;> first | { simp at hab; done } | decide⟩
  refine le_antisymm ?_ (by
    obtain ⟨p, hp⟩ := fiveTreeGraph_connected.exists_walk_length_eq_dist u v
    exact (SimpleGraph.dist_le (p.map hhom)).trans_eq (by rw [SimpleGraph.Walk.length_map, hp]))
  have hh : hammingDist (fiveTreeEmbed u) (fiveTreeEmbed v) = fiveTreeDistVal u v := by
    fin_cases u <;> fin_cases v <;> decide
  rw [SimpleGraph.dist_hypercubeGraph, hh]
  have ha (a b : Fin 5) (h : fiveTreeGraph.Adj a b) := fiveTreeGraph.dist_eq_one_iff_adj.mpr h
  have h01 := ha 0 1 (by simp); have h12 := ha 1 2 (by simp)
  have h23 := ha 2 3 (by simp); have h24 := ha 2 4 (by simp)
  have htri (a b c : Fin 5) := fiveTreeGraph_connected.dist_triangle (u := a) (v := b) (w := c)
  have hsym {a b : Fin 5} := fiveTreeGraph.dist_comm (u := a) (v := b)
  have h2 (a b c : Fin 5) (h₁ : fiveTreeGraph.dist a b = 1) (h₂ : fiveTreeGraph.dist b c = 1) :
      fiveTreeGraph.dist a c ≤ 2 := (htri a b c).trans (by rw [h₁, h₂])
  have h02 := h2 0 1 2 h01 h12; have h13 := h2 1 2 3 h12 h23
  have h14 := h2 1 2 4 h12 h24; have h34 := h2 3 2 4 (hsym.trans h23) h24
  have h03 : fiveTreeGraph.dist 0 3 ≤ 3 := (htri 0 2 3).trans (by omega)
  have h04 : fiveTreeGraph.dist 0 4 ≤ 3 := (htri 0 2 4).trans (by omega)
  fin_cases u <;> fin_cases v <;> first
    | { rw [fiveTreeGraph.dist_self]; exact Nat.zero_le _ } | exact hsym.le.trans h04
    | exact h01.le | exact h12.le | exact h23.le | exact h24.le | exact (hsym.trans h01).le
    | exact (hsym.trans h12).le | exact (hsym.trans h23).le | exact (hsym.trans h24).le
    | exact h02 | exact h13 | exact h14 | exact h34 | exact hsym.le.trans h02 | exact h03
    | exact h04 | exact hsym.le.trans h13 | exact hsym.le.trans h14 | exact hsym.le.trans h34
    | exact hsym.le.trans h03

/-- `fiveTreeGraph` is a median graph. -/
theorem fiveTreeGraph_isMedianGraph : PaperLib.SimpleGraph.IsMedianGraph fiveTreeGraph := by
  refine fiveTreeGraph_connected.isMedianGraph_of_dist_hypercubeGraph fiveTreeEmbed
    fiveTreeEmbed_dist fun u v w ↦ ⟨fiveTreeMed u v w, fun i ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases i <;> decide

private def fiveTreeOrientedEdgeEquiv : Fin 8 ≃ FourCycleEdge fiveTreeGraph where
  toFun | 0 => ⟨0, 1, by simp⟩ | 1 => ⟨1, 0, by simp⟩ | 2 => ⟨1, 2, by simp⟩
        | 3 => ⟨2, 1, by simp⟩ | 4 => ⟨2, 3, by simp⟩ | 5 => ⟨3, 2, by simp⟩
        | 6 => ⟨2, 4, by simp⟩ | 7 => ⟨4, 2, by simp⟩
  invFun | ⟨0, 1, _⟩ => 0 | ⟨1, 0, _⟩ => 1 | ⟨1, 2, _⟩ => 2 | ⟨2, 1, _⟩ => 3
         | ⟨2, 3, _⟩ => 4 | ⟨3, 2, _⟩ => 5 | ⟨2, 4, _⟩ => 6 | _ => 7
  left_inv i := by fin_cases i <;> rfl
  right_inv e := by
    rcases e with ⟨a, b, hab⟩
    fin_cases a <;> fin_cases b <;> first | { simp [fiveTreeGraph_adj] at hab; done } | rfl

private def fiveTreeHSBit : Fin 8 → Fin 5 → Bool
  | 0, x => !fiveTreeEmbed x 0 | 1, x => !fiveTreeEmbed x 1 | 2, x => !fiveTreeEmbed x 3
  | 3, x => !fiveTreeEmbed x 2 | 4, x => fiveTreeEmbed x 0  | 5, x => fiveTreeEmbed x 1
  | 6, x => fiveTreeEmbed x 3  | 7, x => fiveTreeEmbed x 2

/-- **Concrete 5-tree witness**: `fiveTreeGraph` is a 5-vertex, 4-edge tree and median graph
whose half-space pocset has 8 half-spaces (`4` walls), contains a strict 3-chain and an
incomparable pair, realizes Sageev–Roller duality, and embeds isometrically into
`hypercubeGraph 4`. -/
private theorem fiveTreeMedian_pocsetFourWalls_witness :
    let _ := medianAlgebraOfIsMedianGraph fiveTreeGraph_isMedianGraph
    fiveTreeGraph.IsTree ∧ PaperLib.SimpleGraph.IsMedianGraph fiveTreeGraph ∧
      Fintype.card (Fin 5) = 5 ∧ Nat.card fiveTreeGraph.edgeSet = 4 ∧
      Nat.card (HalfSpace (Fin 5)) = 8 ∧ Nat.card (Wall (Fin 5)) = 4 ∧
      (∃ H₀ H₁ H₂ H₃ : HalfSpace (Fin 5), H₀ < H₁ ∧ H₁ < H₂ ∧
        ¬ (H₂.compl ≤ H₃.compl) ∧ ¬ (H₃.compl ≤ H₂.compl)) ∧
      Nonempty (MedianEquiv (Fin 5) (PocsetUltrafilter (HalfSpace (Fin 5)))) ∧
      (∃ e : fiveTreeGraph ↪g SimpleGraph.hypercubeGraph 4, ∀ u v : Fin 5,
        fiveTreeGraph.dist u v = (SimpleGraph.hypercubeGraph 4).dist (e u) (e v)) := by
  let _ := medianAlgebraOfIsMedianGraph fiveTreeGraph_isMedianGraph
  have hmed (x y z : Fin 5) (i : Fin 4) : fiveTreeEmbed (median x y z) i =
      Bool.median3 (fiveTreeEmbed x i) (fiveTreeEmbed y i) (fiveTreeEmbed z i) := by
    have hm := fiveTreeGraph_isMedianGraph.isMedian_median x y z
    simp only [SimpleGraph.isMedian_iff, fiveTreeEmbed_dist, SimpleGraph.dist_hypercubeGraph] at hm
    exact congrFun ((Subcube.mem_hammingInterval_inter_iff_eq_median _ _ _ _).mp hm) i
  let mkHS (i : Fin 4) (a b : Fin 5) (ha : fiveTreeEmbed a i = false)
      (hb : fiveTreeEmbed b i = true) : HalfSpace (Fin 5) :=
    ⟨{ x | fiveTreeEmbed x i = false }, isHalfSpace_iff.mpr ⟨⟨a, ha⟩, ⟨b, by simp [hb]⟩,
      fun u hu v hv w hw ↦ by
        have h := hmed u v w i
        rw [mem_interval_iff.mp hw, hu, hv, Bool.median3_self_left] at h; exact h,
      fun u hu v hv w hw hmem ↦ by
        have h := hmed u v w i
        rw [mem_interval_iff.mp hw, Bool.eq_true_of_not_eq_false hu,
          Bool.eq_true_of_not_eq_false hv, Bool.median3_self_left, hmem] at h
        exact absurd h (by decide)⟩⟩
  let H₀ := mkHS 0 0 1 rfl rfl; let H₁ := mkHS 1 0 2 rfl rfl
  let H₂ := mkHS 3 0 4 rfl rfl; let H₃ := mkHS 2 0 3 rfl rfl
  let f : Fin 8 → HalfSpace (Fin 5) := ![H₀, H₁, H₂, H₃, H₀.compl, H₁.compl, H₂.compl, H₃.compl]
  have hmem (a : Fin 8) (x : Fin 5) : x ∈ f a ↔ fiveTreeHSBit a x = true := by
    fin_cases a <;> simp [f, mkHS, H₀, H₁, H₂, H₃, fiveTreeHSBit, HalfSpace.mem_compl_iff]
  have h8 : 8 ≤ Nat.card (HalfSpace (Fin 5)) := by
    have _ : Finite (HalfSpace (Fin 5)) :=
      Finite.of_injective (fun h : HalfSpace (Fin 5) ↦ (h : Set (Fin 5))) SetLike.coe_injective
    have hbit : ∀ a b : Fin 8, (∀ x, fiveTreeHSBit a x = fiveTreeHSBit b x) → a = b := by decide
    rw [← Nat.card_fin 8]; exact Nat.card_le_card_of_injective f fun a b hab ↦ hbit a b fun x ↦
      Bool.eq_iff_iff.mpr ((hmem a x).symm.trans ((SetLike.ext_iff.mp hab x).trans (hmem b x)))
  have hle8 : Nat.card (HalfSpace (Fin 5)) ≤ 8 := by
    let g : FourCycleEdge fiveTreeGraph → HalfSpace (Fin 5) := fun e ↦
      (existsUnique_halfSpace_of_adj fiveTreeGraph_isMedianGraph e.adj).choose
    have _ : Finite (FourCycleEdge fiveTreeGraph) := Finite.of_equiv _ fiveTreeOrientedEdgeEquiv
    refine ((Nat.card_congr fiveTreeOrientedEdgeEquiv).symm.trans (Nat.card_fin 8)) ▸
      Nat.card_le_card_of_surjective g fun h ↦ ?_
    obtain ⟨u, v, huv, hu, hv⟩ := halfSpace_mem_range_adj fiveTreeGraph_isMedianGraph h
    exact ⟨⟨u, v, huv⟩, ((existsUnique_halfSpace_of_adj
      fiveTreeGraph_isMedianGraph huv).choose_spec.2 h ⟨hu, hv⟩).symm⟩
  have hHS : Nat.card (HalfSpace (Fin 5)) = 8 := le_antisymm hle8 h8
  obtain ⟨_, ⟨e, hdist, _⟩, _⟩ :=
    finiteMedianGraph_isometricEmbed_hypercube.{0, 0} fiveTreeGraph_isMedianGraph
  generalize hm : Nat.card (HalfSpace (Fin 5)) / 2 = m at e hdist
  have hm4 : m = 4 := (by rw [← hm, hHS]); subst hm4
  have hlt {a b : Fin 8} (h : ∀ x, fiveTreeHSBit a x = true → fiveTreeHSBit b x = true)
      (k : Fin 5) (hb : fiveTreeHSBit b k = true) (ha : fiveTreeHSBit a k = false) : f a < f b :=
    lt_of_le_of_ne (fun x hx ↦ (hmem b x).mpr (h x ((hmem a x).mp hx)))
      fun heq ↦ Bool.false_ne_true (ha ▸ (hmem a k).mp (heq ▸ (hmem b k).mpr hb))
  have hnle {a b : Fin 8} {k : Fin 5} (ha : fiveTreeHSBit a k = true)
      (hb : fiveTreeHSBit b k = false) : ¬ (f a ≤ f b) :=
    fun hle ↦ Bool.false_ne_true (hb ▸ (hmem b k).mp (hle ((hmem a k).mpr ha)))
  refine ⟨fiveTreeGraph_isTree, fiveTreeGraph_isMedianGraph, Fintype.card_fin 5,
    by rw [← Nat.card_congr fiveTreeEdgeEquiv, Nat.card_fin], hHS,
    by rw [natCard_wall_eq_natCard_halfSpace_div_two, hHS], ⟨H₀, H₁, H₂, H₃,
      hlt (a := 0) (b := 1) (by decide) 1 rfl rfl, hlt (a := 1) (b := 2) (by decide) 2 rfl rfl,
      hnle (a := 6) (b := 7) (k := 4) rfl rfl, hnle (a := 7) (b := 6) (k := 3) rfl rfl⟩,
    ⟨sageevRollerForwardEquiv (Fin 5)⟩, ⟨e, hdist⟩⟩
end HellyGatedAndHypercube
end
end PaperLib.Order.PreorderRollerMacNeille
