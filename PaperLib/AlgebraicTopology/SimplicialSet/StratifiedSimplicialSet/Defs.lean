module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition

import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting

/-!
# Stratified Simplicial Sets

This module defines stratifications on simplicial sets, their complete lattice structure and
Galois connections, the category `StratSSet` of stratified simplicial sets, the forgetful functor
`StratSSet.forget : StratSSet ⥤ SSet`, the minimal (`flat`) and maximal (`sharp`) stratification
functors together with their adjunctions `flatAdj` and `sharpAdj`, the classes of regular and
entire morphisms in `StratSSet`, the cellular boundary and top-marking simplex inclusions, and
weakly saturated morphism closures.

## Main declarations

- `PaperLib.SSet.IsStratification`, `PaperLib.SSet.Stratification`,
  `PaperLib.SSet.Stratification.equivNonDegenerate`,
  `PaperLib.SSet.Stratification.galoisConnection_map_comap`: stratifications on a simplicial set,
  their complete lattice structure, order isomorphism with subsets of positive-dimensional
  non-degenerate simplices, and pushforward–pullback Galois connection.
- `PaperLib.StratSSet`, `PaperLib.StratSSet.IsMarked`, `PaperLib.StratSSet.forget`,
  `PaperLib.StratSSet.flat`, `PaperLib.StratSSet.sharp`, `PaperLib.StratSSet.flatAdj`,
  `PaperLib.StratSSet.sharpAdj`: category of stratified simplicial sets and its minimal and
  maximal stratification adjunctions.
- `PaperLib.StratSSet.IsRegular`, `PaperLib.StratSSet.IsEntire`,
  `PaperLib.StratSSet.regularMorphisms`, `PaperLib.StratSSet.entireMorphisms`: regular and entire
  morphisms of stratified simplicial sets and characterization of isomorphisms as regular entire
  morphisms.
- `PaperLib.StratSSet.topMarkedSimplex`, `PaperLib.StratSSet.boundaryFlatInclusion`,
  `PaperLib.StratSSet.flatToTopMarkedInclusion`, `PaperLib.StratSSet.saturatedClosure`:
  top-marked simplices, generating cellular inclusions, and weakly saturated morphism closure in
  `StratSSet`.

## References

* [D. R. B. Verity, *Weak complicial sets I. Basic homotopy theory*][verity_2008_weak] (2008),
  Adv. Math. 219(4), 1081--1149, doi:10.1016/j.aim.2008.06.003.
* [P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*][goerss-jardine-2009] (2009),
  Birkhäuser Verlag, Basel, doi:10.1007/978-3-0346-0189-4.
-/

public section

universe u

open CategoryTheory Opposite
open scoped Simplicial

namespace PaperLib

namespace SSet

/-- A graded family `S : (n : ℕ) → Set (X _⦋n⦌)` of subsets of simplices of a simplicial set `X` is
a *stratification* if no `0`-simplices are marked (`S 0 = ∅`) and every degenerate simplex of
positive dimension `n ≥ 1` belongs to `S n`. -/
@[expose]
def IsStratification {X : SSet.{u}} (S : (n : ℕ) → Set (X _⦋n⦌)) : Prop :=
  S 0 = ∅ ∧ ∀ n : ℕ, 1 ≤ n → X.degenerate n ⊆ S n

/-- A graded family `S` of subsets of simplices of `X` is a stratification iff `S 0 = ∅` and
`X.degenerate n ⊆ S n` for every `n ≥ 1`. -/
@[grind =]
lemma isStratification_iff {X : SSet.{u}} (S : (n : ℕ) → Set (X _⦋n⦌)) :
    IsStratification S ↔ S 0 = ∅ ∧ ∀ n : ℕ, 1 ≤ n → X.degenerate n ⊆ S n := Iff.rfl

/-- A stratification marks no `0`-simplices. -/
lemma IsStratification.zero_eq_empty {X : SSet.{u}} {S : (n : ℕ) → Set (X _⦋n⦌)}
    (hS : IsStratification S) : S 0 = ∅ := hS.1

/-- Every degenerate `n`-simplex belongs to any stratification at degree `n`. -/
lemma IsStratification.degenerate_subset {X : SSet.{u}} {S : (n : ℕ) → Set (X _⦋n⦌)}
    (hS : IsStratification S) (n : ℕ) : X.degenerate n ⊆ S n := by
  cases n with
  | zero => simp
  | succ n => exact hS.2 (n + 1) (Nat.succ_pos n)

/-- No `0`-simplex belongs to a stratification. -/
lemma IsStratification.notMem_zero {X : SSet.{u}} {S : (n : ℕ) → Set (X _⦋n⦌)}
    (hS : IsStratification S) (x : X _⦋0⦌) : x ∉ S 0 := by simp [hS.zero_eq_empty]

/-- The degenerate simplices of any simplicial set `X` form a stratification on `X`. -/
lemma isStratification_degenerate (X : SSet.{u}) : IsStratification X.degenerate :=
  ⟨X.degenerate_zero, fun _ _ ↦ Set.Subset.rfl⟩

/-- On any simplicial set `X` with at least one `0`-simplex, the degreewise universal family is not
a stratification. -/
lemma not_isStratification_univ {X : SSet.{u}} [Nonempty (X _⦋0⦌)] :
    ¬ IsStratification (fun (n : ℕ) ↦ (Set.univ : Set (X _⦋n⦌))) :=
  fun h ↦ Set.univ_nonempty.ne_empty h.zero_eq_empty

/-- The type of stratifications on a simplicial set `X`, consisting of graded families of marked
positive-dimensional simplices containing all degenerate simplices. -/
@[expose]
def Stratification (X : SSet.{u}) : Type u :=
  { S : (n : ℕ) → Set (X _⦋n⦌) // IsStratification S }

namespace Stratification

variable {X : SSet.{u}}

/-- Membership of an `n`-simplex `x : X _⦋n⦌` in a stratification `S` at degree `n`. -/
@[expose]
def Mem (S : Stratification X) {n : ℕ} (x : X _⦋n⦌) : Prop := x ∈ S.val n

/-- Definitional unfolding of `S.Mem x` as `x ∈ S.val n`. -/
lemma mem_def (S : Stratification X) {n : ℕ} (x : X _⦋n⦌) : S.Mem x = (x ∈ S.val n) := rfl

/-- Membership `S.Mem x` holds iff `x ∈ S.val n`. -/
@[simp, grind =]
lemma mem_iff (S : Stratification X) {n : ℕ} (x : X _⦋n⦌) : S.Mem x ↔ x ∈ S.val n := Iff.rfl

/-- Two stratifications on `X` are equal iff they mark the same simplices in every degree. -/
@[ext]
lemma ext {S T : Stratification X} (h : ∀ (n : ℕ) (x : X _⦋n⦌), S.Mem x ↔ T.Mem x) : S = T :=
  Subtype.ext (funext fun n ↦ Set.ext (h n))

/-- The underlying graded family of `S : Stratification X` satisfies `IsStratification`. -/
lemma isStratification (S : Stratification X) : IsStratification S.val := S.property

/-- A stratification has no marked `0`-simplices (`S.val 0 = ∅`). -/
@[simp, grind =]
lemma val_zero (S : Stratification X) : S.val 0 = ∅ := S.property.zero_eq_empty

/-- No `0`-simplex is marked in `S`. -/
lemma not_mem_zero (S : Stratification X) (x : X _⦋0⦌) : ¬ S.Mem x := S.property.notMem_zero x

/-- Every degenerate `n`-simplex lies in `S.val n`. -/
lemma degenerate_subset (S : Stratification X) (n : ℕ) : X.degenerate n ⊆ S.val n :=
  S.property.degenerate_subset n

/-- Every degenerate `n`-simplex is marked in `S`. -/
lemma mem_of_mem_degenerate (S : Stratification X) {n : ℕ} {x : X _⦋n⦌}
    (hx : x ∈ X.degenerate n) : S.Mem x := S.degenerate_subset n hx

/-- Every image of a degeneracy operator `X.σ i` is marked in `S`. -/
lemma σ_mem (S : Stratification X) {n : ℕ} (i : Fin (n + 1)) (x : X _⦋n⦌) : S.Mem (X.σ i x) :=
  S.mem_of_mem_degenerate (X.σ_mem_degenerate i x)

/-- Any simplex marked in `S` has positive dimension `1 ≤ n`. -/
lemma pos_of_mem {S : Stratification X} {n : ℕ} {x : X _⦋n⦌} (hx : S.Mem x) : 1 ≤ n := by
  cases n with
  | zero => exact absurd hx (S.not_mem_zero x)
  | succ n => exact Nat.succ_pos n

/-- Construct a stratification on `X` from an arbitrary family `M : (n : ℕ) → Set (X _⦋n⦌)` by
taking `∅` in dimension `0` and adjoining `X.degenerate n` in positive dimensions. -/
@[expose]
def ofSets (M : (n : ℕ) → Set (X _⦋n⦌)) : Stratification X :=
  ⟨fun n ↦ if n = 0 then ∅ else X.degenerate n ∪ M n,
    ⟨by simp, fun n hn ↦ by dsimp; simp [Nat.ne_of_gt hn]⟩⟩

/-- Definitional unfolding of `ofSets M`. -/
lemma ofSets_def (M : (n : ℕ) → Set (X _⦋n⦌)) :
    ofSets M = ⟨fun n ↦ if n = 0 then ∅ else X.degenerate n ∪ M n, (ofSets M).property⟩ := rfl

/-- An `n`-simplex belongs to `ofSets M` iff `1 ≤ n` and it is either degenerate or in `M n`. -/
@[grind =]
lemma mem_ofSets_iff (M : (n : ℕ) → Set (X _⦋n⦌)) {n : ℕ} (x : X _⦋n⦌) :
    (ofSets M).Mem x ↔ 1 ≤ n ∧ (x ∈ X.degenerate n ∨ x ∈ M n) := by
  rw [mem_iff]
  change x ∈ (if n = 0 then ∅ else X.degenerate n ∪ M n) ↔ _
  split_ifs with h
  · subst h; simp
  · simp [Nat.one_le_iff_ne_zero, h]

/-- Construct a stratification on `X` from a predicate on positive-dimensional non-degenerate
simplices: an `n`-simplex is marked iff `1 ≤ n` and either it is degenerate or it belongs to
`X.nonDegenerate n` and satisfies `P`. -/
@[expose]
def ofNonDegenerate (P : ∀ n : ℕ, X.nonDegenerate n → Prop) : Stratification X :=
  ofSets fun n ↦ {x : X _⦋n⦌ | ∃ hx : x ∈ X.nonDegenerate n, P n ⟨x, hx⟩}

/-- Definitional unfolding of `ofNonDegenerate P`. -/
lemma ofNonDegenerate_def (P : ∀ n : ℕ, X.nonDegenerate n → Prop) :
    ofNonDegenerate P = ofSets fun n ↦ {x : X _⦋n⦌ | ∃ hx : x ∈ X.nonDegenerate n, P n ⟨x, hx⟩} :=
  rfl

/-- An `n`-simplex belongs to `ofNonDegenerate P` iff `1 ≤ n` and it is either degenerate or
non-degenerate satisfying `P`. -/
@[grind =]
lemma mem_ofNonDegenerate_iff (P : ∀ n : ℕ, X.nonDegenerate n → Prop) {n : ℕ} (x : X _⦋n⦌) :
    (ofNonDegenerate P).Mem x ↔
      1 ≤ n ∧ (x ∈ X.degenerate n ∨ ∃ hx : x ∈ X.nonDegenerate n, P n ⟨x, hx⟩) := by
  rw [ofNonDegenerate_def, mem_ofSets_iff]; simp

/-- A non-degenerate `n`-simplex belongs to `ofNonDegenerate P` iff `1 ≤ n` and `P n x` holds. -/
@[grind =]
lemma nonDegenerate_mem_ofNonDegenerate_iff (P : ∀ n : ℕ, X.nonDegenerate n → Prop)
    {n : ℕ} (x : X.nonDegenerate n) :
    (ofNonDegenerate P).Mem x.val ↔ 1 ≤ n ∧ P n x := by
  have hx : x.val ∉ X.degenerate n :=
    (X.mem_nonDegenerate_iff_notMem_degenerate x.val).mp x.property
  rw [mem_ofNonDegenerate_iff]
  simp [hx, x.property]

/-- Two stratifications on `X` are equal when they mark the same non-degenerate simplices in every
positive dimension `n ≥ 1`. -/
lemma ext_nonDegenerate {S T : Stratification X}
    (h : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ x : X.nonDegenerate n, S.Mem x.val ↔ T.Mem x.val) : S = T := by
  ext n x
  cases n with
  | zero => exact ⟨fun hx ↦ absurd hx (S.not_mem_zero x), fun hx ↦ absurd hx (T.not_mem_zero x)⟩
  | succ m =>
    by_cases hdeg : x ∈ X.degenerate (m + 1)
    · exact ⟨fun _ ↦ T.mem_of_mem_degenerate hdeg, fun _ ↦ S.mem_of_mem_degenerate hdeg⟩
    · exact h (Nat.succ_pos m) ⟨x, (X.mem_nonDegenerate_iff_notMem_degenerate x).mpr hdeg⟩

/-- Degreewise inclusion partial order on stratifications of `X`. -/
instance instPartialOrder : PartialOrder (Stratification X) :=
  PartialOrder.lift Subtype.val fun _ _ ↦ Subtype.ext

/-- Order relation `S ≤ T` on stratifications holds iff every simplex marked in `S` is marked in
`T`. -/
@[grind =]
lemma le_iff {S T : Stratification X} : S ≤ T ↔ ∀ (n : ℕ) {x : X _⦋n⦌}, S.Mem x → T.Mem x :=
  ⟨fun h n _ hx ↦ h n hx, fun h n _ hx ↦ h n hx⟩

/-- `ofSets M` is the smallest stratification on `X` containing `M n` in every positive dimension
`n ≥ 1`. -/
lemma ofSets_le_iff (M : (n : ℕ) → Set (X _⦋n⦌)) (S : Stratification X) :
    ofSets M ≤ S ↔ ∀ ⦃n : ℕ⦄, 1 ≤ n → M n ⊆ S.val n := by
  rw [le_iff]
  refine ⟨fun h n hn x hx ↦ h n ((mem_ofSets_iff M x).mpr ⟨hn, Or.inr hx⟩), fun h n x hx ↦ ?_⟩
  rcases (mem_ofSets_iff M x).mp hx with ⟨hn, hdeg | hxM⟩
  · exact S.mem_of_mem_degenerate hdeg
  · exact h hn hxM

/-- Order isomorphism between stratifications on `X` and families of subsets of
positive-dimensional non-degenerate simplices of `X`. -/
@[expose]
def equivNonDegenerate (X : SSet.{u}) :
    Stratification X ≃o ((n : {n : ℕ // 1 ≤ n}) → Set (X.nonDegenerate n.val)) where
  toFun S n := {x : X.nonDegenerate n.val | S.Mem x.val}
  invFun P := ofNonDegenerate fun n x ↦ ∃ hn : 1 ≤ n, x ∈ P ⟨n, hn⟩
  left_inv S := ext_nonDegenerate fun ⦃n⦄ hn x ↦ by
    change (ofNonDegenerate fun m y ↦ ∃ hm : 1 ≤ m, S.Mem y.val).Mem x.val ↔ S.Mem x.val
    rw [nonDegenerate_mem_ofNonDegenerate_iff]
    exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ⟨hn, hn, hx⟩⟩
  right_inv P := funext fun ⟨n, hn⟩ ↦ Set.ext fun x ↦ by
    change (ofNonDegenerate fun m y ↦ ∃ hm : 1 ≤ m, y ∈ P ⟨m, hm⟩).Mem x.val ↔ x ∈ P ⟨n, hn⟩
    rw [nonDegenerate_mem_ofNonDegenerate_iff]
    exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ⟨hn, hn, hx⟩⟩
  map_rel_iff' {S T} :=
    ⟨fun h n x hx ↦ by
      cases n with
      | zero => exact absurd hx (S.not_mem_zero x)
      | succ m =>
        by_cases hdeg : x ∈ X.degenerate (m + 1)
        · exact T.mem_of_mem_degenerate hdeg
        · exact h ⟨m + 1, Nat.succ_pos m⟩
            (a := ⟨x, (X.mem_nonDegenerate_iff_notMem_degenerate x).mpr hdeg⟩) hx,
     fun h i ⦃_⦄ hx ↦ h i.1 hx⟩

/-- Evaluation of `equivNonDegenerate X` on a stratification `S` at positive degree `n`. -/
@[simp, grind =]
lemma equivNonDegenerate_apply (S : Stratification X) (n : {n : ℕ // 1 ≤ n}) :
    equivNonDegenerate X S n = {x : X.nonDegenerate n.val | S.Mem x.val} := rfl

/-- Evaluation of `(equivNonDegenerate X).symm` on a family of non-degenerate simplex subsets. -/
@[simp, grind =]
lemma equivNonDegenerate_symm_apply
    (P : (n : {n : ℕ // 1 ≤ n}) → Set (X.nonDegenerate n.val)) :
    (equivNonDegenerate X).symm P = ofNonDegenerate fun n x ↦ ∃ hn : 1 ≤ n, x ∈ P ⟨n, hn⟩ := rfl

/-- The minimal stratification on `X`, in which only degenerate simplices are marked. -/
@[expose]
def minimal (X : SSet.{u}) : Stratification X := ⟨X.degenerate, isStratification_degenerate X⟩

/-- Definitional unfolding of `minimal X`. -/
lemma minimal_def (X : SSet.{u}) : minimal X = ⟨X.degenerate, isStratification_degenerate X⟩ := rfl

/-- An `n`-simplex belongs to `minimal X` iff it is degenerate in `X`. -/
@[grind =]
lemma mem_minimal_iff {n : ℕ} (x : X _⦋n⦌) : (minimal X).Mem x ↔ x ∈ X.degenerate n := Iff.rfl

/-- The maximal stratification on `X`, in which all positive-dimensional simplices are marked. -/
@[expose]
def maximal (X : SSet.{u}) : Stratification X :=
  ⟨fun n ↦ if n = 0 then ∅ else Set.univ, ⟨by simp, fun n hn ↦ by dsimp; simp [Nat.ne_of_gt hn]⟩⟩

/-- Definitional unfolding of `maximal X`. -/
lemma maximal_def (X : SSet.{u}) :
    maximal X = ⟨fun n ↦ if n = 0 then ∅ else Set.univ, (maximal X).property⟩ := rfl

/-- An `n`-simplex belongs to `maximal X` iff `1 ≤ n`. -/
@[grind =]
lemma mem_maximal_iff {n : ℕ} (x : X _⦋n⦌) : (maximal X).Mem x ↔ 1 ≤ n := by
  rw [mem_iff]
  change x ∈ (if n = 0 then ∅ else Set.univ) ↔ _
  split_ifs with h
  · subst h; simp
  · simp [Nat.one_le_iff_ne_zero, h]

/-- Bounded order on `Stratification X` with bottom `minimal X` and top `maximal X`. -/
instance instBoundedOrder : BoundedOrder (Stratification X) where
  bot := minimal X
  bot_le S n _ hx := S.degenerate_subset n hx
  top := maximal X
  le_top S _ x hx := (mem_maximal_iff x).mpr (S.pos_of_mem hx)

/-- The bottom element of `Stratification X` is `minimal X`. -/
@[simp]
lemma bot_eq_minimal : (⊥ : Stratification X) = minimal X := rfl

/-- The top element of `Stratification X` is `maximal X`. -/
@[simp]
lemma top_eq_maximal : (⊤ : Stratification X) = maximal X := rfl

/-- Complete lattice structure on `Stratification X` given by degreewise unions (adjoined with
degeneracies) and intersections in positive dimensions. -/
instance instCompleteLattice : CompleteLattice (Stratification X) where
  sup S T := ⟨fun n ↦ S.val n ∪ T.val n,
    ⟨by simp, fun n _ ↦ (S.degenerate_subset n).trans Set.subset_union_left⟩⟩
  le_sup_left _ _ _ _ := Or.inl
  le_sup_right _ _ _ _ := Or.inr
  sup_le _ _ _ h1 h2 n _ hx := hx.elim (fun h ↦ h1 n h) (fun h ↦ h2 n h)
  inf S T := ⟨fun n ↦ S.val n ∩ T.val n,
    ⟨by simp, fun n _ ↦ Set.subset_inter (S.degenerate_subset n) (T.degenerate_subset n)⟩⟩
  inf_le_left _ _ _ _ hx := (Set.mem_inter_iff _ _ _).mp hx |>.1
  inf_le_right _ _ _ _ hx := (Set.mem_inter_iff _ _ _).mp hx |>.2
  le_inf _ _ _ h1 h2 n _ hx := Set.mem_inter (h1 n hx) (h2 n hx)
  sSup 𝒜 := ⟨fun n ↦ X.degenerate n ∪ ⋃ S ∈ 𝒜, S.val n,
    ⟨by simp, fun _ _ ↦ Set.subset_union_left⟩⟩
  isLUB_sSup 𝒜 :=
    ⟨fun S hS _ _ hx ↦ Or.inr (Set.mem_biUnion hS hx),
     fun T hT n _ hx ↦ hx.elim (fun hdeg ↦ T.degenerate_subset n hdeg) fun hx' ↦ by
       rcases Set.mem_iUnion₂.mp hx' with ⟨S, hS, hxS⟩
       exact hT hS n hxS⟩
  sInf 𝒜 := ⟨fun n ↦ if n = 0 then ∅ else ⋂ S ∈ 𝒜, S.val n,
    ⟨by simp, fun n hn ↦ by
      have hne : n ≠ 0 := Nat.ne_of_gt hn
      change X.degenerate n ⊆ if n = 0 then ∅ else ⋂ S ∈ 𝒜, S.val n
      rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne]
      exact Set.subset_iInter₂ fun S _ ↦ S.degenerate_subset n⟩⟩
  isGLB_sInf 𝒜 :=
    ⟨fun S hS n _ hx ↦ by
       change _ ∈ (if n = 0 then ∅ else ⋂ T ∈ 𝒜, T.val n) at hx
       split_ifs at hx with h0
       · exact False.elim hx
       · exact Set.mem_iInter₂.mp hx S hS,
     fun S hS n x hx ↦ by
       change x ∈ if n = 0 then ∅ else ⋂ T ∈ 𝒜, T.val n
       split_ifs with h0
       · subst h0; exact False.elim (S.not_mem_zero x hx)
       · exact Set.mem_iInter₂.mpr fun T hT ↦ hS hT n hx⟩
  toBoundedOrder := instBoundedOrder

/-- A simplex belongs to `S ⊔ T` iff it belongs to `S` or to `T`. -/
@[grind =]
lemma mem_sup_iff (S T : Stratification X) {n : ℕ} (x : X _⦋n⦌) :
    (S ⊔ T).Mem x ↔ S.Mem x ∨ T.Mem x := Iff.rfl

/-- A simplex belongs to `S ⊓ T` iff it belongs to both `S` and `T`. -/
@[grind =]
lemma mem_inf_iff (S T : Stratification X) {n : ℕ} (x : X _⦋n⦌) :
    (S ⊓ T).Mem x ↔ S.Mem x ∧ T.Mem x := Iff.rfl

/-- A simplex belongs to `sSup 𝒜` iff it is degenerate or belongs to some `S ∈ 𝒜`. -/
@[grind =]
lemma mem_sSup_iff (𝒜 : Set (Stratification X)) {n : ℕ} (x : X _⦋n⦌) :
    (sSup 𝒜).Mem x ↔ x ∈ X.degenerate n ∨ ∃ S ∈ 𝒜, S.Mem x := by
  change x ∈ X.degenerate n ∪ (⋃ S ∈ 𝒜, S.val n) ↔ _
  simp [Mem]

/-- A simplex belongs to `⨆ i, f i` iff it is degenerate or belongs to `f i` for some `i`. -/
@[grind =]
lemma mem_iSup_iff {ι : Sort*} (f : ι → Stratification X) {n : ℕ} (x : X _⦋n⦌) :
    (⨆ i, f i).Mem x ↔ x ∈ X.degenerate n ∨ ∃ i, (f i).Mem x := by
  change (sSup (Set.range f)).Mem x ↔ _; rw [mem_sSup_iff]; simp

/-- An `n`-simplex belongs to `sInf 𝒜` iff `1 ≤ n` and it belongs to every `S ∈ 𝒜`. -/
@[grind =]
lemma mem_sInf_iff (𝒜 : Set (Stratification X)) {n : ℕ} (x : X _⦋n⦌) :
    (sInf 𝒜).Mem x ↔ 1 ≤ n ∧ ∀ S ∈ 𝒜, S.Mem x := by
  change x ∈ (if n = 0 then ∅ else ⋂ S ∈ 𝒜, S.val n) ↔ _
  split_ifs with h0
  · subst h0; simp
  · simp [Nat.one_le_iff_ne_zero, h0, Mem]

/-- An `n`-simplex belongs to `⨅ i, f i` iff `1 ≤ n` and it belongs to `f i` for every `i`. -/
@[grind =]
lemma mem_iInf_iff {ι : Sort*} (f : ι → Stratification X) {n : ℕ} (x : X _⦋n⦌) :
    (⨅ i, f i).Mem x ↔ 1 ≤ n ∧ ∀ i, (f i).Mem x := by
  change (sInf (Set.range f)).Mem x ↔ _; rw [mem_sInf_iff]; simp

/-- Pullback (inverse image) of a stratification on `Y` along a simplicial map `f : X ⟶ Y`. -/
@[expose]
def comap {Y : SSet.{u}} (f : X ⟶ Y) (S : Stratification Y) : Stratification X :=
  ⟨fun n ↦ f.app (op ⦋n⦌) ⁻¹' (S.val n),
    ⟨by simp, fun n _ _ hx ↦ S.degenerate_subset n (SSet.degenerate_app_apply hx f)⟩⟩

/-- Definitional unfolding of `S.comap f`. -/
lemma comap_def {Y : SSet.{u}} (f : X ⟶ Y) (S : Stratification Y) :
    S.comap f = ⟨fun n ↦ f.app (op ⦋n⦌) ⁻¹' (S.val n), (S.comap f).property⟩ := rfl

/-- A simplex belongs to `S.comap f` iff its image under `f` belongs to `S`. -/
@[grind =]
lemma mem_comap_iff {Y : SSet.{u}} (f : X ⟶ Y) (S : Stratification Y) {n : ℕ} (x : X _⦋n⦌) :
    (S.comap f).Mem x ↔ S.Mem (f.app (op ⦋n⦌) x) := Iff.rfl

/-- Pullback of a stratification along the identity simplicial map is the identity. -/
@[simp]
lemma comap_id (S : Stratification X) : S.comap (𝟙 X) = S := ext fun _ _ ↦ Iff.rfl

/-- Contravariant functoriality of stratification pullback along composition of simplicial maps. -/
lemma comap_comp {Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (S : Stratification Z) :
    S.comap (f ≫ g) = (S.comap g).comap f := ext fun _ _ ↦ Iff.rfl

/-- Pushforward (direct image adjoined with degeneracies) of a stratification on `X` along a
simplicial map `f : X ⟶ Y`. -/
@[expose]
def map {Y : SSet.{u}} (f : X ⟶ Y) (S : Stratification X) : Stratification Y :=
  ofSets fun n ↦ f.app (op ⦋n⦌) '' (S.val n)

/-- Definitional unfolding of `S.map f`. -/
lemma map_def {Y : SSet.{u}} (f : X ⟶ Y) (S : Stratification X) :
    S.map f = ofSets fun n ↦ f.app (op ⦋n⦌) '' (S.val n) := rfl

/-- An `n`-simplex `y` of `Y` belongs to `S.map f` iff `1 ≤ n` and either `y` is degenerate or `y`
is the image under `f` of a marked simplex of `S`. -/
@[grind =]
lemma mem_map_iff {Y : SSet.{u}} (f : X ⟶ Y) (S : Stratification X) {n : ℕ} (y : Y _⦋n⦌) :
    (S.map f).Mem y ↔
      1 ≤ n ∧ (y ∈ Y.degenerate n ∨ ∃ x : X _⦋n⦌, S.Mem x ∧ f.app (op ⦋n⦌) x = y) := by
  rw [map_def, mem_ofSets_iff]; simp [Mem]

/-- Pushforward `S.map f` is below `T` if and only if `S` is below pullback `T.comap f`. -/
lemma map_le_iff_le_comap {Y : SSet.{u}} (f : X ⟶ Y) (S : Stratification X)
    (T : Stratification Y) : S.map f ≤ T ↔ S ≤ T.comap f := by
  rw [le_iff, le_iff]
  refine ⟨fun h n x hx ↦ h n ((mem_map_iff f S _).mpr ⟨S.pos_of_mem hx, Or.inr ⟨x, hx, rfl⟩⟩),
    fun h n y hy ↦ ?_⟩
  rcases (mem_map_iff f S y).mp hy with ⟨_, hdeg | ⟨x, hx, rfl⟩⟩
  · exact T.mem_of_mem_degenerate hdeg
  · exact h n hx

/-- Pushforward of a stratification along the identity simplicial map is the identity. -/
@[simp]
lemma map_id (S : Stratification X) : S.map (𝟙 X) = S :=
  le_antisymm ((map_le_iff_le_comap (𝟙 X) S S).mpr (comap_id S).ge)
    (((map_le_iff_le_comap (𝟙 X) S _).mp le_rfl).trans (comap_id _).le)

/-- Covariant functoriality of stratification pushforward along composition of simplicial maps. -/
lemma map_comp {Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (S : Stratification X) :
    S.map (f ≫ g) = (S.map f).map g := by
  apply le_antisymm
  · rw [map_le_iff_le_comap, comap_comp, ← map_le_iff_le_comap, ← map_le_iff_le_comap]
  · rw [map_le_iff_le_comap, map_le_iff_le_comap, ← comap_comp, ← map_le_iff_le_comap]

/-- Pushforward `map f` and pullback `comap f` form a Galois connection between `Stratification X`
and `Stratification Y`. -/
lemma galoisConnection_map_comap {Y : SSet.{u}} (f : X ⟶ Y) :
    GaloisConnection (map f) (comap f) := map_le_iff_le_comap f

end Stratification

end SSet

/-- A *stratified simplicial set* consists of an underlying simplicial set `obj` together with a
stratification `strat` specifying marked positive-dimensional simplices containing all
degeneracies. -/
@[ext]
structure StratSSet : Type (u + 1) where
  /-- The underlying simplicial set. -/
  obj : SSet.{u}
  /-- The stratification on `obj`. -/
  strat : SSet.Stratification obj

namespace StratSSet

/-- The underlying simplicial set of `StratSSet.mk X S` is `X`. -/
@[simp]
lemma mk_obj (X : SSet.{u}) (S : SSet.Stratification X) : (StratSSet.mk X S).obj = X := rfl

/-- The stratification of `StratSSet.mk X S` is `S`. -/
@[simp]
lemma mk_strat (X : SSet.{u}) (S : SSet.Stratification X) : (StratSSet.mk X S).strat = S := rfl

/-- Whether an `n`-simplex `x : X.obj _⦋n⦌` is marked (thin) in a stratified simplicial set `X`. -/
@[expose]
def IsMarked (X : StratSSet.{u}) {n : ℕ} (x : X.obj _⦋n⦌) : Prop := X.strat.Mem x

/-- Definitional unfolding of `X.IsMarked x` as `X.strat.Mem x`. -/
lemma isMarked_def (X : StratSSet.{u}) {n : ℕ} (x : X.obj _⦋n⦌) : X.IsMarked x = X.strat.Mem x :=
  rfl

/-- An `n`-simplex `x` is marked in `X` iff it belongs to `X.strat`. -/
@[simp, grind =]
lemma isMarked_iff (X : StratSSet.{u}) {n : ℕ} (x : X.obj _⦋n⦌) : X.IsMarked x ↔ X.strat.Mem x :=
  Iff.rfl

/-- No `0`-simplex is marked in a stratified simplicial set. -/
lemma not_isMarked_zero (X : StratSSet.{u}) (x : X.obj _⦋0⦌) : ¬ X.IsMarked x :=
  X.strat.not_mem_zero x

/-- Every degenerate `n`-simplex of `X.obj` is marked in `X`. -/
lemma isMarked_of_mem_degenerate (X : StratSSet.{u}) {n : ℕ} {x : X.obj _⦋n⦌}
    (hx : x ∈ X.obj.degenerate n) : X.IsMarked x := X.strat.mem_of_mem_degenerate hx

/-- Every image of a degeneracy operator `X.obj.σ i` is marked in `X`. -/
lemma isMarked_σ (X : StratSSet.{u}) {n : ℕ} (i : Fin (n + 1)) (x : X.obj _⦋n⦌) :
    X.IsMarked (X.obj.σ i x) := X.strat.σ_mem i x

/-- A simplicial map `f : X.obj ⟶ Y.obj` preserves stratifications if `X.strat ≤ Y.strat.comap f`,
meaning every marked simplex in `X` maps to a marked simplex in `Y`. -/
@[expose]
def IsStratifiedMap (X Y : StratSSet.{u}) (f : X.obj ⟶ Y.obj) : Prop :=
  X.strat ≤ Y.strat.comap f

/-- A simplicial map `f : X.obj ⟶ Y.obj` is stratified iff it sends every marked simplex of `X` to a
marked simplex of `Y`. -/
@[grind =]
lemma isStratifiedMap_iff (X Y : StratSSet.{u}) (f : X.obj ⟶ Y.obj) :
    IsStratifiedMap X Y f ↔
      ∀ (n : ℕ) {x : X.obj _⦋n⦌}, X.IsMarked x → Y.IsMarked (f.app (op ⦋n⦌) x) :=
  SSet.Stratification.le_iff

/-- A simplicial map `f : X.obj ⟶ Y.obj` is stratified from `X` to `Y` if and only if `X.strat` is
bounded above by the pullback stratification `Y.strat.comap f`. -/
lemma isStratifiedMap_iff_le_comap (X Y : StratSSet.{u}) (f : X.obj ⟶ Y.obj) :
    IsStratifiedMap X Y f ↔ X.strat ≤ Y.strat.comap f := Iff.rfl

/-- A simplicial map `f : X.obj ⟶ Y.obj` is stratified from `X` to `Y` if and only if the
pushforward stratification `X.strat.map f` is bounded above by `Y.strat`. -/
lemma isStratifiedMap_iff_map_le (X Y : StratSSet.{u}) (f : X.obj ⟶ Y.obj) :
    IsStratifiedMap X Y f ↔ X.strat.map f ≤ Y.strat :=
  (SSet.Stratification.map_le_iff_le_comap f X.strat Y.strat).symm

/-- The identity simplicial map on `X.obj` is a stratified map `X → X`. -/
lemma isStratifiedMap_id (X : StratSSet.{u}) : IsStratifiedMap X X (𝟙 X.obj) :=
  (SSet.Stratification.comap_id X.strat).ge

/-- Stratified simplicial maps are closed under composition. -/
lemma IsStratifiedMap.comp {X Y Z : StratSSet.{u}} {f : X.obj ⟶ Y.obj} {g : Y.obj ⟶ Z.obj}
    (hf : IsStratifiedMap X Y f) (hg : IsStratifiedMap Y Z g) : IsStratifiedMap X Z (f ≫ g) :=
  fun n _ hx ↦ hg n (hf n hx)

/-- Morphisms of stratified simplicial sets are underlying simplicial maps that send marked
simplices to marked simplices. -/
@[expose]
def Hom (X Y : StratSSet.{u}) : Type u :=
  { f : X.obj ⟶ Y.obj // IsStratifiedMap X Y f }

namespace Hom

variable {X Y Z : StratSSet.{u}}

/-- Underlying simplicial map of a stratified morphism. -/
@[expose]
def map (f : Hom X Y) : X.obj ⟶ Y.obj := f.val

/-- Definitional unfolding of `f.map` as `f.val`. -/
lemma map_def (f : Hom X Y) : f.map = f.val := rfl

/-- The underlying simplicial map of `f : Hom X Y` satisfies `IsStratifiedMap`. -/
lemma isStratifiedMap (f : Hom X Y) : IsStratifiedMap X Y f.map := f.property

/-- A stratified morphism maps marked simplices to marked simplices. -/
lemma map_marked (f : Hom X Y) {n : ℕ} {x : X.obj _⦋n⦌} (hx : X.IsMarked x) :
    Y.IsMarked (f.map.app (op ⦋n⦌) x) :=
  (isStratifiedMap_iff X Y f.map).mp f.property n hx

/-- Pullback inequality `X.strat ≤ Y.strat.comap f.map` for a stratified morphism `f`. -/
lemma strat_le_comap (f : Hom X Y) : X.strat ≤ Y.strat.comap f.map := f.property

/-- Pushforward inequality `X.strat.map f.map ≤ Y.strat` for a stratified morphism `f`. -/
lemma map_strat_le (f : Hom X Y) : X.strat.map f.map ≤ Y.strat :=
  (SSet.Stratification.map_le_iff_le_comap f.map X.strat Y.strat).mpr f.property

/-- Two stratified morphisms with equal underlying simplicial maps are equal. -/
@[ext]
lemma ext {f g : Hom X Y} (h : f.map = g.map) : f = g := Subtype.ext h

/-- Construct a stratified morphism from a simplicial map and a marking-preservation proof. -/
@[expose]
def mk (f : X.obj ⟶ Y.obj)
    (hf : ∀ (n : ℕ) {x : X.obj _⦋n⦌}, X.IsMarked x → Y.IsMarked (f.app (op ⦋n⦌) x)) : Hom X Y :=
  ⟨f, (isStratifiedMap_iff X Y f).mpr hf⟩

/-- The underlying simplicial map of `Hom.mk f hf` is `f`. -/
@[simp, grind =]
lemma mk_map (f : X.obj ⟶ Y.obj)
    (hf : ∀ (n : ℕ) {x : X.obj _⦋n⦌}, X.IsMarked x → Y.IsMarked (f.app (op ⦋n⦌) x)) :
    (mk f hf).map = f := rfl

/-- Identity morphism of a stratified simplicial set. -/
@[expose]
def id (X : StratSSet.{u}) : Hom X X := ⟨𝟙 X.obj, isStratifiedMap_id X⟩

/-- The underlying simplicial map of `Hom.id X` is `𝟙 X.obj`. -/
@[simp, grind =]
lemma id_map (X : StratSSet.{u}) : (id X).map = 𝟙 X.obj := rfl

/-- Composition of morphisms of stratified simplicial sets. -/
@[expose]
def comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ⟨f.map ≫ g.map, f.isStratifiedMap.comp g.isStratifiedMap⟩

/-- The underlying simplicial map of `Hom.comp f g` is `f.map ≫ g.map`. -/
@[simp, grind =]
lemma comp_map (f : Hom X Y) (g : Hom Y Z) : (comp f g).map = f.map ≫ g.map := rfl

end Hom

/-- Category structure on stratified simplicial sets `StratSSet` with marking-preserving
morphisms. -/
instance instCategory : Category.{u} StratSSet.{u} where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := Hom.ext (Category.id_comp f.map)
  comp_id f := Hom.ext (Category.comp_id f.map)
  assoc f g h := Hom.ext (Category.assoc f.map g.map h.map)

/-- Two morphisms in `StratSSet` with equal underlying simplicial maps are equal. -/
@[ext]
lemma hom_ext {X Y : StratSSet.{u}} {f g : X ⟶ Y} (h : f.map = g.map) : f = g := Hom.ext h

/-- The underlying simplicial map of `𝟙 X` in `StratSSet` is `𝟙 X.obj`. -/
@[simp, grind =]
lemma id_map (X : StratSSet.{u}) : (𝟙 X : X ⟶ X).map = 𝟙 X.obj := rfl

/-- The underlying simplicial map of `f ≫ g` in `StratSSet` is `f.map ≫ g.map`. -/
@[simp, grind =, reassoc]
lemma comp_map {X Y Z : StratSSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).map = f.map ≫ g.map :=
  rfl

/-- Construct an isomorphism in `StratSSet` from an underlying isomorphism in `SSet` that identifies
the two stratifications via pullback. -/
@[expose]
def isoMk {X Y : StratSSet.{u}} (e : X.obj ≅ Y.obj) (he : X.strat = Y.strat.comap e.hom) :
    X ≅ Y where
  hom := ⟨e.hom, he.le⟩
  inv := ⟨e.inv, by
    change Y.strat ≤ X.strat.comap e.inv
    rw [he, ← SSet.Stratification.comap_comp, e.inv_hom_id, SSet.Stratification.comap_id]⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-- The underlying simplicial map of `(isoMk e he).hom` is `e.hom`. -/
@[simp, grind =]
lemma isoMk_hom_map {X Y : StratSSet.{u}} (e : X.obj ≅ Y.obj)
    (he : X.strat = Y.strat.comap e.hom) : (isoMk e he).hom.map = e.hom := rfl

/-- The underlying simplicial map of `(isoMk e he).inv` is `e.inv`. -/
@[simp, grind =]
lemma isoMk_inv_map {X Y : StratSSet.{u}} (e : X.obj ≅ Y.obj)
    (he : X.strat = Y.strat.comap e.hom) : (isoMk e he).inv.map = e.inv := rfl

/-- The forgetful functor `StratSSet ⥤ SSet` sending `(X, S)` to its underlying simplicial set
`X`. -/
@[expose, simps]
def forget : StratSSet.{u} ⥤ SSet.{u} where
  obj X := X.obj
  map f := f.map

/-- The forgetful functor `StratSSet.forget` is faithful. -/
instance faithful_forget : (forget.{u}).Faithful where
  map_injective h := hom_ext h

/-- The minimal stratification functor `(-)^♭ : SSet ⥤ StratSSet`, equipping a simplicial set with
only its degenerate simplices marked. -/
@[expose, simps]
def flat : SSet.{u} ⥤ StratSSet.{u} where
  obj X := ⟨X, ⊥⟩
  map f := ⟨f, bot_le⟩

/-- Definitional unfolding of `flat.obj X` as `⟨X, ⊥⟩`. -/
lemma flat_obj_def (X : SSet.{u}) : flat.{u}.obj X = ⟨X, ⊥⟩ := rfl

/-- The maximal stratification functor `(-)^♯ : SSet ⥤ StratSSet`, equipping a simplicial set with
all positive-dimensional simplices marked. -/
@[expose, simps]
def sharp : SSet.{u} ⥤ StratSSet.{u} where
  obj X := ⟨X, ⊤⟩
  map f := Hom.mk f fun _ _ hx ↦
    (SSet.Stratification.mem_maximal_iff _).mpr ((SSet.Stratification.mem_maximal_iff _).mp hx)

/-- Definitional unfolding of `sharp.obj X` as `⟨X, ⊤⟩`. -/
lemma sharp_obj_def (X : SSet.{u}) : sharp.{u}.obj X = ⟨X, ⊤⟩ := rfl

/-- Equivalence of hom-sets `(flat.obj X ⟶ Y) ≃ (X ⟶ forget.obj Y)` witnessing `flat ⊣ forget`. -/
@[expose, simps]
def flatHomEquiv (X : SSet.{u}) (Y : StratSSet.{u}) :
    (flat.obj X ⟶ Y) ≃ (X ⟶ forget.obj Y) where
  toFun f := f.map
  invFun g := ⟨g, bot_le⟩
  left_inv _ := hom_ext rfl
  right_inv _ := rfl

/-- The minimal stratification functor `flat` is left adjoint to `forget`. -/
@[expose]
def flatAdj : flat.{u} ⊣ forget.{u} :=
  Adjunction.mkOfHomEquiv {
    homEquiv := flatHomEquiv
    homEquiv_naturality_left_symm := fun _ _ ↦ hom_ext rfl
    homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- The unit of `flatAdj` at `X` is the identity `𝟙 X`. -/
@[simp]
lemma flatAdj_unit_app (X : SSet.{u}) : flatAdj.unit.app X = 𝟙 X := rfl

/-- The underlying simplicial map of the counit of `flatAdj` at `Y` is `𝟙 Y.obj`. -/
@[simp]
lemma flatAdj_counit_app_map (Y : StratSSet.{u}) : (flatAdj.counit.app Y).map = 𝟙 Y.obj := rfl

/-- Equivalence of hom-sets `(forget.obj X ⟶ Y) ≃ (X ⟶ sharp.obj Y)` witnessing `forget ⊣ sharp`. -/
@[expose, simps]
def sharpHomEquiv (X : StratSSet.{u}) (Y : SSet.{u}) :
    (forget.obj X ⟶ Y) ≃ (X ⟶ sharp.obj Y) where
  toFun g := Hom.mk g fun _ _ hx ↦
    (SSet.Stratification.mem_maximal_iff _).mpr (X.strat.pos_of_mem hx)
  invFun f := f.map
  left_inv _ := rfl
  right_inv _ := hom_ext rfl

/-- The forgetful functor `forget` is left adjoint to the maximal stratification functor `sharp`. -/
@[expose]
def sharpAdj : forget.{u} ⊣ sharp.{u} :=
  Adjunction.mkOfHomEquiv {
    homEquiv := sharpHomEquiv
    homEquiv_naturality_left_symm := fun _ _ ↦ rfl
    homEquiv_naturality_right := fun _ _ ↦ hom_ext rfl }

/-- The underlying simplicial map of the unit of `sharpAdj` at `X` is `𝟙 X.obj`. -/
@[simp]
lemma sharpAdj_unit_app_map (X : StratSSet.{u}) : (sharpAdj.unit.app X).map = 𝟙 X.obj := rfl

/-- The counit of `sharpAdj` at `Y` is the identity `𝟙 Y`. -/
@[simp]
lemma sharpAdj_counit_app (Y : SSet.{u}) : sharpAdj.counit.app Y = 𝟙 Y := rfl

/-- The minimal stratification functor `flat` is full. -/
instance full_flat : (flat.{u}).Full where
  map_surjective f := ⟨f.map, hom_ext rfl⟩

/-- The minimal stratification functor `flat` is faithful. -/
instance faithful_flat : (flat.{u}).Faithful where
  map_injective h := congr_arg Hom.map h

/-- The maximal stratification functor `sharp` is full. -/
instance full_sharp : (sharp.{u}).Full where
  map_surjective f := ⟨f.map, hom_ext rfl⟩

/-- The maximal stratification functor `sharp` is faithful. -/
instance faithful_sharp : (sharp.{u}).Faithful where
  map_injective h := congr_arg Hom.map h

/-- An `n`-simplex of `X` is marked in `flat.obj X` iff it is degenerate in `X`. -/
@[simp, grind =]
lemma isMarked_flat_iff (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) :
    (flat.{u}.obj X).IsMarked x ↔ x ∈ X.degenerate n := Iff.rfl

/-- An `n`-simplex of `X` is marked in `sharp.obj X` iff `1 ≤ n`. -/
@[simp, grind =]
lemma isMarked_sharp_iff (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) :
    (sharp.{u}.obj X).IsMarked x ↔ 1 ≤ n := SSet.Stratification.mem_maximal_iff x

/-- On `Δ[0]`, the minimal and maximal stratified simplicial sets coincide (`Δ[0]^♭ = Δ[0]^♯`),
since `Δ[0]` has no non-degenerate simplices of positive dimension. -/
lemma flat_obj_stdSimplex_zero_eq_sharp : flat.{u}.obj Δ[0] = sharp.{u}.obj Δ[0] := by
  apply congr_arg (StratSSet.mk Δ[0])
  ext n x
  cases n with
  | zero => simp
  | succ n =>
    rw [SSet.Stratification.bot_eq_minimal, SSet.Stratification.mem_minimal_iff,
      SSet.Stratification.top_eq_maximal, SSet.Stratification.mem_maximal_iff]
    refine ⟨fun _ ↦ Nat.succ_pos n, fun _ ↦ (SSet.mem_degenerate_iff Δ[0] x).mpr
      ⟨0, Nat.succ_pos n, SimplexCategory.const ⦋n + 1⦌ ⦋0⦌ 0,
        SimplexCategory.epi_iff_surjective.mpr fun i ↦ ⟨0, (Fin.eq_zero i).symm⟩,
        SSet.stdSimplex.obj₀Equiv.symm 0,
        SSet.stdSimplex.ext _ _ fun k ↦ (Fin.eq_zero _).trans (Fin.eq_zero (x k)).symm⟩⟩

/-- Canonical isomorphism `Δ[0]^♭ ≅ Δ[0]^♯` with identity underlying simplicial maps. -/
@[expose]
def stdSimplexZeroFlatIsoSharp : flat.{u}.obj Δ[0] ≅ sharp.{u}.obj Δ[0] :=
  isoMk (Iso.refl Δ[0]) (by
    change (⊥ : SSet.Stratification Δ[0]) = (⊤ : SSet.Stratification Δ[0]).comap (𝟙 Δ[0])
    rw [SSet.Stratification.comap_id]
    exact eq_of_heq (StratSSet.mk.inj flat_obj_stdSimplex_zero_eq_sharp).2)

/-- The forward underlying simplicial map of `stdSimplexZeroFlatIsoSharp` is `𝟙 Δ[0]`. -/
@[simp, grind =]
lemma stdSimplexZeroFlatIsoSharp_hom_map : stdSimplexZeroFlatIsoSharp.{u}.hom.map = 𝟙 Δ[0] := rfl

/-- The inverse underlying simplicial map of `stdSimplexZeroFlatIsoSharp` is `𝟙 Δ[0]`. -/
@[simp, grind =]
lemma stdSimplexZeroFlatIsoSharp_inv_map : stdSimplexZeroFlatIsoSharp.{u}.inv.map = 𝟙 Δ[0] := rfl

/-- The `0`-simplices of `Δ[1]` form a nontrivial type with two distinct vertices `0` and `1`. -/
scoped instance instNontrivialStdSimplexOneObjZero : Nontrivial ((Δ[1] : SSet.{u}) _⦋0⦌) :=
  ⟨SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 1,
    fun h ↦ Fin.zero_ne_one (congr_arg SSet.stdSimplex.obj₀Equiv h)⟩

/-- The top `1`-simplex `𝟙 ⦋1⦌` of `Δ[1]` is non-degenerate. -/
lemma stdSimplex_one_id_notMem_degenerate :
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) : Δ[1] _⦋1⦌) ∉ (Δ[1] : SSet.{u}).degenerate 1 := by
  let id1 : Δ[1] _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  intro hdeg
  rcases (SSet.mem_degenerate_iff Δ[1] id1).mp hdeg with ⟨m, hm, g, _, y, hy⟩
  obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
  have h0 : id1 0 = id1 1 := by
    rw [← hy, SSet.stdSimplex.map_apply]
    change (g ≫ SSet.stdSimplex.objEquiv y).toOrderHom 0 =
      (g ≫ SSet.stdSimplex.objEquiv y).toOrderHom 1
    exact congr_arg (SSet.stdSimplex.objEquiv y).toOrderHom
      ((Fin.eq_zero (g.toOrderHom 0)).trans (Fin.eq_zero (g.toOrderHom 1)).symm)
  exact Fin.zero_ne_one h0

/-- On `Δ[1]`, the identity simplicial map `𝟙 Δ[1]` is not stratified from `Δ[1]^♯` to `Δ[1]^♭`. -/
lemma not_isStratifiedMap_id_sharp_flat_stdSimplex_one :
    ¬ IsStratifiedMap (sharp.{u}.obj Δ[1]) (flat.{u}.obj Δ[1]) (𝟙 (Δ[1] : SSet.{u})) := by
  intro h
  let id1 : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  have h1 := (isStratifiedMap_iff (sharp.{u}.obj Δ[1]) (flat.{u}.obj Δ[1]) _).mp h 1
    ((isMarked_sharp_iff Δ[1] id1).mpr le_rfl)
  exact stdSimplex_one_id_notMem_degenerate ((isMarked_flat_iff Δ[1] id1).mp h1)

/-- A morphism `f : X ⟶ Y` in `StratSSet` is *regular* if `X.strat = Y.strat.comap f.map`, i.e., a
simplex of `X` is marked in `X` if and only if its image under `f` is marked in `Y`. -/
@[expose]
def IsRegular {X Y : StratSSet.{u}} (f : X ⟶ Y) : Prop :=
  X.strat = Y.strat.comap f.map

/-- A stratified morphism `f : X ⟶ Y` is regular iff it preserves and reflects marked simplices in
every degree. -/
@[grind =]
lemma isRegular_iff {X Y : StratSSet.{u}} (f : X ⟶ Y) :
    IsRegular f ↔ ∀ (n : ℕ) (x : X.obj _⦋n⦌), X.IsMarked x ↔ Y.IsMarked (f.map.app (op ⦋n⦌) x) :=
  SSet.Stratification.ext_iff

/-- Every identity morphism in `StratSSet` is regular. -/
lemma isRegular_id (X : StratSSet.{u}) : IsRegular (𝟙 X) := by simp [IsRegular]

/-- Regular morphisms in `StratSSet` are closed under composition. -/
lemma IsRegular.comp {X Y Z : StratSSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsRegular f) (hg : IsRegular g) : IsRegular (f ≫ g) := by
  rw [IsRegular, comp_map, SSet.Stratification.comap_comp, ← hg, ← hf]

/-- Left cancellation for regular morphisms: if `f ≫ g` is regular, then `f` is regular. -/
lemma isRegular_of_comp {X Y Z : StratSSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hfg : IsRegular (f ≫ g)) : IsRegular f := by
  apply le_antisymm f.strat_le_comap
  rw [hfg, comp_map, SSet.Stratification.comap_comp]
  exact fun n _ hx ↦ g.strat_le_comap n hx

/-- Every isomorphism in `StratSSet` is a regular morphism. -/
lemma isRegular_of_isIso {X Y : StratSSet.{u}} (f : X ⟶ Y) [IsIso f] : IsRegular f :=
  isRegular_of_comp (g := inv f) (by rw [IsIso.hom_inv_id]; exact isRegular_id X)

/-- A morphism `f` in `StratSSet` is an isomorphism iff `f.map` is an isomorphism and `f` is
regular. -/
lemma isIso_iff_isIso_map_and_isRegular {X Y : StratSSet.{u}} (f : X ⟶ Y) :
    IsIso f ↔ IsIso f.map ∧ IsRegular f :=
  ⟨fun _ ↦ ⟨forget.map_isIso f, isRegular_of_isIso f⟩, fun ⟨_, hreg⟩ ↦ by
    rw [show f = (isoMk (asIso f.map) hreg).hom from hom_ext rfl]; infer_instance⟩

/-- The `MorphismProperty` of regular morphisms in `StratSSet`. -/
@[expose]
def regularMorphisms : MorphismProperty StratSSet.{u} := fun _ _ f ↦ IsRegular f

/-- Membership in `regularMorphisms` is equivalent to `IsRegular`. -/
@[simp, grind =]
lemma regularMorphisms_iff {X Y : StratSSet.{u}} (f : X ⟶ Y) :
    regularMorphisms f ↔ IsRegular f := Iff.rfl

/-- Regular morphisms in `StratSSet` contain identities and are closed under composition. -/
instance isMultiplicative_regularMorphisms : regularMorphisms.{u}.IsMultiplicative where
  id_mem := isRegular_id
  comp_mem _ _ hf hg := hf.comp hg

/-- A morphism `f : X ⟶ Y` in `StratSSet` is *entire* if its underlying simplicial map `f.map` is
an isomorphism (`IsIso f.map`). -/
@[expose]
def IsEntire {X Y : StratSSet.{u}} (f : X ⟶ Y) : Prop := IsIso f.map

/-- A stratified morphism `f` is entire iff its underlying simplicial map `f.map` is an
isomorphism. -/
@[simp, grind =]
lemma isEntire_iff {X Y : StratSSet.{u}} (f : X ⟶ Y) : IsEntire f ↔ IsIso f.map := Iff.rfl

/-- Every identity morphism in `StratSSet` is entire. -/
lemma isEntire_id (X : StratSSet.{u}) : IsEntire (𝟙 X) :=
  (isEntire_iff (𝟙 X)).mpr (inferInstanceAs (IsIso (𝟙 X.obj)))

/-- Entire morphisms in `StratSSet` are closed under composition. -/
lemma IsEntire.comp {X Y Z : StratSSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsEntire f) (hg : IsEntire g) : IsEntire (f ≫ g) := by
  rw [isEntire_iff] at hf hg ⊢; rw [comp_map]; infer_instance

/-- Every entire morphism in `StratSSet` is a monomorphism. -/
lemma IsEntire.mono {X Y : StratSSet.{u}} {f : X ⟶ Y} (hf : IsEntire f) : Mono f :=
  have : IsIso (forget.map f) := hf
  forget.mono_of_mono_map inferInstance

/-- Every isomorphism in `StratSSet` is an entire morphism. -/
lemma isEntire_of_isIso {X Y : StratSSet.{u}} (f : X ⟶ Y) [IsIso f] : IsEntire f :=
  forget.map_isIso f

/-- The counit `(X.obj)^♭ ⟶ X` of `flatAdj` is an entire morphism. -/
lemma isEntire_counit_flatAdj (X : StratSSet.{u}) : IsEntire (flatAdj.counit.app X) :=
  (isEntire_iff _).mpr (inferInstanceAs (IsIso (𝟙 X.obj)))

/-- The unit `X ⟶ (X.obj)^♯` of `sharpAdj` is an entire morphism. -/
lemma isEntire_unit_sharpAdj (X : StratSSet.{u}) : IsEntire (sharpAdj.unit.app X) :=
  (isEntire_iff _).mpr (inferInstanceAs (IsIso (𝟙 X.obj)))

/-- The unit `Δ[1]^♭ ⟶ Δ[1]^♯` of `sharpAdj` at `Δ[1]^♭` is entire but not regular. -/
lemma not_isRegular_unit_sharpAdj_flat_stdSimplex_one :
    ¬ IsRegular (sharpAdj.unit.app (flat.{u}.obj Δ[1])) := by
  intro hreg
  let id1 : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  have h1 := ((isRegular_iff _).mp hreg 1 id1).mpr ((isMarked_sharp_iff Δ[1] id1).mpr le_rfl)
  exact stdSimplex_one_id_notMem_degenerate ((isMarked_flat_iff Δ[1] id1).mp h1)

/-- A morphism in `StratSSet` is an isomorphism if and only if it is both regular and entire. -/
lemma isIso_iff_isRegular_and_isEntire {X Y : StratSSet.{u}} (f : X ⟶ Y) :
    IsIso f ↔ IsRegular f ∧ IsEntire f :=
  (isIso_iff_isIso_map_and_isRegular f).trans and_comm

/-- The `MorphismProperty` of entire morphisms in `StratSSet`. -/
@[expose]
def entireMorphisms : MorphismProperty StratSSet.{u} := fun _ _ f ↦ IsEntire f

/-- Membership in `entireMorphisms` is equivalent to `IsEntire`. -/
@[simp, grind =]
lemma entireMorphisms_iff {X Y : StratSSet.{u}} (f : X ⟶ Y) :
    entireMorphisms f ↔ IsEntire f := Iff.rfl

/-- Entire morphisms in `StratSSet` contain identities and are closed under composition. -/
instance isMultiplicative_entireMorphisms : entireMorphisms.{u}.IsMultiplicative where
  id_mem := isEntire_id
  comp_mem _ _ hf hg := hf.comp hg

/-- The face inclusion `Δ[0]^♯ ⟶ Δ[1]^♯` induced by `δ 0` is regular but not entire. -/
lemma not_isEntire_sharp_map_δ_zero :
    ¬ IsEntire (sharp.{u}.map (SSet.stdSimplex.δ (0 : Fin 2))) := by
  intro (h : IsIso (SSet.stdSimplex.δ (0 : Fin 2)))
  obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso
    ((SSet.stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌))).2 (SSet.stdSimplex.obj₀Equiv.symm 0)
  have hx' : x = SSet.stdSimplex.obj₀Equiv.symm 0 :=
    SSet.stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
  rw [hx'] at hx
  exact Fin.zero_ne_one (congr_arg SSet.stdSimplex.obj₀Equiv hx).symm

/-- Stratification on `Δ[n]` in which only the top non-degenerate `n`-simplex (for `n ≥ 1`) and all
degenerate positive-dimensional simplices are marked. -/
@[expose]
def topSimplexStratification (n : ℕ) : SSet.Stratification (Δ[n] : SSet.{u}) :=
  SSet.Stratification.ofSets fun m ↦
    {α : Δ[n] _⦋m⦌ | Function.Bijective (SSet.stdSimplex.asOrderHom α)}

/-- Definitional unfolding of `topSimplexStratification n`. -/
lemma topSimplexStratification_def (n : ℕ) :
    topSimplexStratification.{u} n =
      SSet.Stratification.ofSets fun m ↦
        {α : Δ[n] _⦋m⦌ | Function.Bijective (SSet.stdSimplex.asOrderHom α)} := rfl

/-- An `m`-simplex of `Δ[n]` belongs to `topSimplexStratification n` iff `1 ≤ m` and it is either
degenerate or bijective as an order homomorphism. -/
@[grind =]
lemma mem_topSimplexStratification_iff {n m : ℕ} (α : Δ[n] _⦋m⦌) :
    (topSimplexStratification.{u} n).Mem α ↔
      1 ≤ m ∧ (α ∈ Δ[n].degenerate m ∨ Function.Bijective (SSet.stdSimplex.asOrderHom α)) :=
  SSet.Stratification.mem_ofSets_iff _ α

/-- The `n`-simplex `Δ[n]_t` with only its top non-degenerate `n`-simplex (and degeneracies, when
`n ≥ 1`) marked; for `n = 0`, no `0`-simplices are marked (`Δ[0]_t = Δ[0]^♭`). -/
@[expose, simps]
def topMarkedSimplex (n : ℕ) : StratSSet.{u} where
  obj := Δ[n]
  strat := topSimplexStratification n

/-- An `m`-simplex of `Δ[n]` is marked in `topMarkedSimplex n` iff `1 ≤ m` and it is either
degenerate or bijective as an order homomorphism. -/
@[grind =]
lemma isMarked_topMarkedSimplex_iff (n : ℕ) {m : ℕ} (α : Δ[n] _⦋m⦌) :
    (topMarkedSimplex.{u} n).IsMarked α ↔
      1 ≤ m ∧ (α ∈ Δ[n].degenerate m ∨ Function.Bijective (SSet.stdSimplex.asOrderHom α)) :=
  mem_topSimplexStratification_iff α

/-- Regular boundary inclusion `(∂Δ[n])^♭ ⟶ Δ[n]^♭` on minimally stratified simplices. -/
@[expose]
def boundaryFlatInclusion (n : ℕ) : flat.{u}.obj ∂Δ[n] ⟶ flat.{u}.obj Δ[n] :=
  flat.map ∂Δ[n].ι

/-- The underlying simplicial map of `boundaryFlatInclusion n` is the boundary inclusion `∂Δ[n].ι`.
-/
@[simp, grind =]
lemma boundaryFlatInclusion_map (n : ℕ) : (boundaryFlatInclusion.{u} n).map = ∂Δ[n].ι := rfl

/-- For every `n : ℕ`, the boundary inclusion `boundaryFlatInclusion n` is a regular morphism. -/
lemma isRegular_boundaryFlatInclusion (n : ℕ) : IsRegular (boundaryFlatInclusion.{u} n) :=
  (isRegular_iff _).mpr fun _ x ↦
    (isMarked_flat_iff (∂Δ[n] : SSet.{u}) x).trans
      ((∂Δ[n].mem_degenerate_iff x).trans (isMarked_flat_iff Δ[n] _).symm)

/-- For every `n : ℕ`, the boundary inclusion `boundaryFlatInclusion n` is a monomorphism. -/
instance mono_boundaryFlatInclusion (n : ℕ) : Mono (boundaryFlatInclusion.{u} n) :=
  forget.mono_of_mono_map (inferInstanceAs (Mono ∂Δ[n].ι))

/-- Entire top-face marking extension `Δ[n]^♭ ⟶ Δ[n]_t` for `n : ℕ`. -/
@[expose]
def flatToTopMarkedInclusion (n : ℕ) : flat.{u}.obj Δ[n] ⟶ topMarkedSimplex.{u} n :=
  ⟨𝟙 Δ[n], bot_le⟩

/-- The underlying simplicial map of `flatToTopMarkedInclusion n` is `𝟙 Δ[n]`. -/
@[simp, grind =]
lemma flatToTopMarkedInclusion_map (n : ℕ) : (flatToTopMarkedInclusion.{u} n).map = 𝟙 Δ[n] := rfl

/-- For every `n : ℕ`, the top-marking inclusion `flatToTopMarkedInclusion n` is an entire
morphism. -/
lemma isEntire_flatToTopMarkedInclusion (n : ℕ) : IsEntire (flatToTopMarkedInclusion.{u} n) :=
  (isEntire_iff _).mpr (inferInstanceAs (IsIso (𝟙 (Δ[n] : SSet.{u}))))

/-- For every `n : ℕ`, the top-marking inclusion `flatToTopMarkedInclusion n` is a monomorphism. -/
instance mono_flatToTopMarkedInclusion (n : ℕ) : Mono (flatToTopMarkedInclusion.{u} n) :=
  (isEntire_flatToTopMarkedInclusion n).mono

/-- Weakly saturated closure of a morphism property `I` in `StratSSet`: retracts of transfinite
compositions of pushouts of coproducts of morphisms in `I`. -/
@[expose]
def saturatedClosure (I : MorphismProperty StratSSet.{u}) : MorphismProperty StratSSet.{u} :=
  (MorphismProperty.transfiniteCompositions.{u}
    (MorphismProperty.coproducts.{u} I).pushouts).retracts

/-- Definitional unfolding of `saturatedClosure I`. -/
lemma saturatedClosure_def (I : MorphismProperty StratSSet.{u}) :
    saturatedClosure.{u} I =
      (MorphismProperty.transfiniteCompositions.{u}
        (MorphismProperty.coproducts.{u} I).pushouts).retracts := rfl

/-- Membership characterization of `saturatedClosure I`. -/
@[grind =]
lemma mem_saturatedClosure_iff {I : MorphismProperty StratSSet.{u}}
    {X Y : StratSSet.{u}} (f : X ⟶ Y) :
    saturatedClosure.{u} I f ↔
      (MorphismProperty.transfiniteCompositions.{u}
        (MorphismProperty.coproducts.{u} I).pushouts).retracts f := Iff.rfl

/-- Any morphism property `I` is contained in its weakly saturated closure `saturatedClosure I`. -/
lemma le_saturatedClosure (I : MorphismProperty StratSSet.{u}) : I ≤ saturatedClosure.{u} I :=
  ((MorphismProperty.le_coproducts.{u} I).trans
    ((MorphismProperty.coproducts.{u} I).le_pushouts.trans
      (MorphismProperty.le_transfiniteCompositions.{u} _))).trans
    (MorphismProperty.le_retracts _)

/-- Weakly saturated closure is contained in the left lifting closure of `I.rlp`. -/
lemma saturatedClosure_le_llp_rlp (I : MorphismProperty StratSSet.{u}) :
    saturatedClosure.{u} I ≤ I.rlp.llp :=
  MorphismProperty.retracts_transfiniteComposition_pushouts_coproducts_le_llp_rlp.{u} I

/-- Taking `rlp` against `saturatedClosure I` coincides with taking `rlp` against `I`. -/
@[simp]
lemma rlp_saturatedClosure (I : MorphismProperty StratSSet.{u}) :
    (saturatedClosure.{u} I).rlp = I.rlp := by
  refine le_antisymm (MorphismProperty.antitone_rlp (le_saturatedClosure I)) ?_
  rw [← MorphismProperty.le_llp_iff_le_rlp]
  exact saturatedClosure_le_llp_rlp I

end StratSSet

end PaperLib
