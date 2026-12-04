module

public import PaperLib.Computability.FormalLanguage.StarFreeRegex.GeneralizedExpressions
public import PaperLib.GroupTheory.Monoid.SyntacticVarietyEilenberg.AperiodicSyntacticVariety
public import PaperLib.Logic.SecondOrder.BuchiElgotTrakhtenbrot.WordMSOAutomata

import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Group.Subsemigroup.Basic
import Mathlib.Computability.Language
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.TakeWhile
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Tactic.Tauto

/-!
# Aperiodic Syntactic Monoids and Schützenberger's Star-Free Theorem

This module proves the equivalence between recognition by a finite aperiodic monoid and finiteness
plus aperiodicity of the syntactic monoid, and establishes Schützenberger's theorem (backward
direction) showing that every formal language over a finite alphabet recognized by a finite
aperiodic monoid is star-free, via elementary induction on semigroup and alphabet cardinality
under standard Lean axioms.

## Main results

* `PaperLib.Logic.KripkeJoyalGentzenBuchi.aperiodicMonoidRecognizable_iff_aperiodicSyntacticMonoid`:
  recognition by a finite aperiodic monoid iff the syntactic monoid is finite and aperiodic.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.isStarFree_of_aperiodicMonoidRecognizable`:
  Schützenberger's theorem (aperiodic recognition implies star-freeness).
-/

public section

universe u

open scoped Computability
open GroupTheory.SteinbergEilenbergWreath

namespace PaperLib.Logic.KripkeJoyalGentzenBuchi

/-! ## Section 1: Aperiodic Recognition and Syntactic Monoids -/

/-- A formal language `L` over `α` is recognized by a finite aperiodic monoid if and only if its
syntactic monoid is finite and aperiodic. -/
theorem aperiodicMonoidRecognizable_iff_aperiodicSyntacticMonoid {α : Type u} (L : Language α) :
    AperiodicMonoidRecognizable L ↔
      Finite (SyntacticMonoid (FreeMonoid.toList ⁻¹' L)) ∧
        Semigroup.IsAperiodic (SyntacticMonoid (FreeMonoid.toList ⁻¹' L)) := by
  rw [aperiodicMonoidRecognizable_def]
  constructor
  · rintro ⟨M, _, _, hAp, h, F, hnil, hmul, rfl⟩
    let φ : FreeMonoid α →* M :=
      { toFun := fun w => h w.toList
        map_one' := hnil
        map_mul' := fun x y => hmul x.toList y.toList }
    have hdiv : MonoidDivides (SyntacticMonoid (FreeMonoid.toList ⁻¹' (h ⁻¹' F))) M :=
      monoidDivides_syntacticMonoid_of_recognizes φ F rfl
    exact (mem_aperiodicPseudovariety_iff).mp
      (aperiodicPseudovariety.divides hdiv ((mem_aperiodicPseudovariety_iff).mpr ⟨‹_›, hAp⟩))
  · rintro ⟨hfin, hAp⟩
    let L' : Set (FreeMonoid α) := FreeMonoid.toList ⁻¹' L
    refine ⟨SyntacticMonoid L', inferInstance, hfin, hAp,
      fun w => syntacticHom L' (FreeMonoid.ofList w), syntacticHom L' '' L',
      by simp, fun u v => ?_, ?_⟩
    · change syntacticHom L' (FreeMonoid.ofList (u ++ v)) =
        syntacticHom L' (FreeMonoid.ofList u) * syntacticHom L' (FreeMonoid.ofList v)
      rw [FreeMonoid.ofList_append, map_mul]
    · ext w
      change w ∈ L ↔ syntacticHom L' (FreeMonoid.ofList w) ∈ syntacticHom L' '' L'
      exact mem_iff_syntacticHom_mem L' (FreeMonoid.ofList w)

/-! ## Section 2: Closure Helpers for Star-Free Languages -/

private lemma isStarFree_univ {α : Type u} : Language.IsStarFree (Set.univ : Language α) := by
  have h : (Set.univ : Language α) = (0 : Language α)ᶜ := by
    ext w; change w ∈ (Set.univ : Set (List α)) ↔ w ∉ (∅ : Set (List α)); simp
  rw [h]; exact Language.isStarFree_zero.compl

private lemma isStarFree_finset_biUnion {α : Type u} {ι : Type*} (s : Finset ι)
    (F : ι → Language α) (hF : ∀ i ∈ s, Language.IsStarFree (F i)) :
    Language.IsStarFree ((⋃ i ∈ s, (F i : Set (List α)) : Set (List α)) : Language α) := by
  classical
  let G : ι → Set (List α) := fun i => F i
  change Language.IsStarFree ((⋃ i ∈ s, G i : Set (List α)) : Language α)
  induction s using Finset.induction with
  | empty =>
    have h0 : ((⋃ i ∈ (∅ : Finset ι), G i : Set (List α)) : Language α) = (0 : Language α) := by
      ext w; change (w ∈ ⋃ i ∈ (∅ : Finset ι), G i) ↔ w ∈ (∅ : Set (List α))
      simp only [Set.mem_iUnion, Finset.notMem_empty, Set.mem_empty_iff_false, exists_prop,
        false_and, exists_false]
    rw [h0]; exact Language.isStarFree_zero
  | @insert a s _ ih =>
    let tail : Language α := (⋃ i ∈ s, G i : Set (List α))
    have hEq : ((⋃ i ∈ insert a s, G i : Set (List α)) : Language α) = F a + tail := by
      ext w
      change (w ∈ ⋃ i ∈ insert a s, G i) ↔ w ∈ F a + tail
      rw [Language.mem_add]
      change (w ∈ ⋃ i ∈ insert a s, G i) ↔ w ∈ G a ∨ w ∈ (⋃ i ∈ s, G i)
      simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop, or_and_right, exists_or,
        exists_eq_left]
    rw [hEq]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma isStarFree_reverse {α : Type u} {L : Language α} (hL : Language.IsStarFree L) :
    Language.IsStarFree ({w : List α | w.reverse ∈ L} : Language α) := by
  obtain ⟨R, hR, rfl⟩ := (Language.isStarFree_def L).mp hL
  clear hL
  induction R with
  | zero =>
    rw [GeneralizedRegularExpression.zero_eq, GeneralizedRegularExpression.matches'_zero]
    exact (show ({w : List α | w.reverse ∈ (0 : Language α)} : Language α) = (0 : Language α) from
      by ext w; change w.reverse ∈ (∅ : Set _) ↔ w ∈ (∅ : Set _); simp).symm ▸
        Language.isStarFree_zero
  | epsilon =>
    rw [GeneralizedRegularExpression.epsilon_eq, GeneralizedRegularExpression.matches'_one]
    exact (show ({w : List α | w.reverse ∈ (1 : Language α)} : Language α) = (1 : Language α) from
      by ext w; change w.reverse ∈ (1 : Language α) ↔ w ∈ (1 : Language α)
         simp [Language.mem_one]).symm ▸ Language.isStarFree_one
  | char a =>
    rw [GeneralizedRegularExpression.matches'_char]
    have hc : ({w : List α | w.reverse ∈ ({[a]} : Language α)} : Language α) = {[a]} := by
      ext w; change w.reverse ∈ ({[a]} : Set _) ↔ w ∈ ({[a]} : Set _)
      simp only [Set.mem_singleton_iff]
      exact ⟨fun h => by simpa using congrArg List.reverse h, fun h => by simp [h]⟩
    rw [hc]; exact Language.isStarFree_singleton_char a
  | plus P Q ihP ihQ =>
    rw [GeneralizedRegularExpression.plus_eq] at hR ⊢
    obtain ⟨hP, hQ⟩ := GeneralizedRegularExpression.isStarFree_add.mp hR
    rw [GeneralizedRegularExpression.matches'_add]
    let LP : Language α := {w : List α | w.reverse ∈ P.matches'}
    let LQ : Language α := {w : List α | w.reverse ∈ Q.matches'}
    exact (show ({w : List α | w.reverse ∈ P.matches' + Q.matches'} : Language α) = LP + LQ from
      by ext w; change w.reverse ∈ P.matches' + Q.matches' ↔ w ∈ LP + LQ
         rw [Language.mem_add, Language.mem_add]; rfl).symm ▸ (ihP hP).add (ihQ hQ)
  | comp P Q ihP ihQ =>
    rw [GeneralizedRegularExpression.comp_eq] at hR ⊢
    obtain ⟨hP, hQ⟩ := GeneralizedRegularExpression.isStarFree_mul.mp hR
    rw [GeneralizedRegularExpression.matches'_mul]
    let LP : Language α := {w : List α | w.reverse ∈ P.matches'}
    let LQ : Language α := {w : List α | w.reverse ∈ Q.matches'}
    have hmul : ({w : List α | w.reverse ∈ P.matches' * Q.matches'} : Language α) = LQ * LP := by
      ext w; change w.reverse ∈ P.matches' * Q.matches' ↔ w ∈ LQ * LP
      simp only [Language.mem_mul, LP, LQ]
      exact ⟨fun ⟨u, hu, v, hv, huv⟩ => ⟨v.reverse, by simpa using hv, u.reverse, by simpa using hu,
        by simpa [List.reverse_append] using congrArg List.reverse huv⟩,
        fun ⟨v, hv, u, hu, hvu⟩ =>
          ⟨u.reverse, hu, v.reverse, hv, by rw [← List.reverse_append, ← hvu]⟩⟩
    rw [hmul]; exact (ihQ hQ).mul (ihP hP)
  | star P => exact absurd hR (GeneralizedRegularExpression.isStarFree_star P)
  | neg P ihP =>
    rw [GeneralizedRegularExpression.matches'_neg]
    exact (ihP (GeneralizedRegularExpression.isStarFree_neg.mp hR)).compl

private lemma isStarFree_replicate {α : Type u} (a : α) :
    ∀ k : ℕ, Language.IsStarFree ({List.replicate k a} : Language α)
  | 0 => by
      have h1 : ({List.replicate 0 a} : Language α) = (1 : Language α) := by
        ext w; change w ∈ ({[]} : Set (List α)) ↔ w = []; simp
      rw [h1]; exact Language.isStarFree_one
  | k + 1 => by
      have hm : ({List.replicate (k + 1) a} : Language α) =
          ({[a]} : Language α) * ({List.replicate k a} : Language α) := by
        ext w
        change w ∈ ({a :: List.replicate k a} : Set (List α)) ↔
          w ∈ ({[a]} : Language α) * ({List.replicate k a} : Language α)
        rw [Language.mem_mul]
        simp only [Set.mem_singleton_iff]
        exact ⟨fun h => ⟨[a], rfl, List.replicate k a, rfl, h.symm⟩,
          fun ⟨u, hu, v, hv, huv⟩ => by rw [← huv, hu, hv]; rfl⟩
      rw [hm]; exact (Language.isStarFree_singleton_char a).mul (isStarFree_replicate a k)

private lemma isStarFree_all_eq {α : Type u} [Finite α] (a : α) :
    Language.IsStarFree ({w : List α | ∀ x ∈ w, x = a} : Language α) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let U : Language α := Set.univ
  let S : α → Set (List α) := fun b => U * ({[b]} : Language α) * U
  have hEq : ({w : List α | ∀ x ∈ w, x = a} : Language α) =
      ((⋃ b ∈ (Finset.univ.filter fun b : α => b ≠ a), S b : Set (List α)) : Language α)ᶜ := by
    ext w
    change (∀ x ∈ w, x = a) ↔ w ∉ (⋃ b ∈ (Finset.univ.filter fun b : α => b ≠ a), S b)
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro h ⟨b, hne, hb⟩
      have hb' : w ∈ U * ({[b]} : Language α) * U := hb
      rw [Language.mem_mul] at hb'
      obtain ⟨_, h1, v, _, rfl⟩ := hb'
      rw [Language.mem_mul] at h1
      obtain ⟨u, _, x, hx, rfl⟩ := h1
      have hxb : x = [b] := hx
      subst hxb; exact hne (h b (by simp))
    · intro h x hx
      by_contra hne
      obtain ⟨u, v, rfl⟩ := List.append_of_mem hx
      refine h ⟨x, hne, ?_⟩
      change u ++ x :: v ∈ U * ({[x]} : Language α) * U
      rw [Language.mem_mul]
      refine ⟨u ++ [x], ?_, v, trivial, by simp⟩
      rw [Language.mem_mul]
      exact ⟨u, trivial, [x], rfl, rfl⟩
  rw [hEq]
  refine (isStarFree_finset_biUnion _ (fun b => U * ({[b]} : Language α) * U) fun b _ => ?_).compl
  exact (isStarFree_univ.mul (Language.isStarFree_singleton_char b)).mul isStarFree_univ

private lemma isStarFree_no_char {α : Type u} (a : α) :
    Language.IsStarFree ({w : List α | ∀ x ∈ w, x ≠ a} : Language α) := by
  let U : Language α := Set.univ
  have hEq : ({w : List α | ∀ x ∈ w, x ≠ a} : Language α) =
      (U * ({[a]} : Language α) * U)ᶜ := by
    ext w
    change (∀ x ∈ w, x ≠ a) ↔ w ∉ U * ({[a]} : Language α) * U
    constructor
    · intro h hm
      rw [Language.mem_mul] at hm
      obtain ⟨_, h1, v, _, rfl⟩ := hm
      rw [Language.mem_mul] at h1
      obtain ⟨u, _, x, hx, rfl⟩ := h1
      have hxa : x = [a] := hx
      subst hxa; exact h a (by simp) rfl
    · intro h x hx hxa
      subst hxa
      obtain ⟨u, v, rfl⟩ := List.append_of_mem hx
      refine h ?_
      rw [Language.mem_mul]
      refine ⟨u ++ [x], ?_, v, trivial, by simp⟩
      rw [Language.mem_mul]
      exact ⟨u, trivial, [x], rfl, rfl⟩
  rw [hEq]
  exact ((isStarFree_univ.mul (Language.isStarFree_singleton_char a)).mul isStarFree_univ).compl

private lemma isStarFree_embedSubtype {α : Type u} (a : α) {L : Language {x : α // x ≠ a}}
    (hL : Language.IsStarFree L) :
    Language.IsStarFree ({w : List α | ∃ u ∈ L, u.map Subtype.val = w} : Language α) := by
  obtain ⟨R, hR, rfl⟩ := (Language.isStarFree_def L).mp hL
  clear hL
  induction R with
  | zero =>
    rw [GeneralizedRegularExpression.zero_eq, GeneralizedRegularExpression.matches'_zero]
    have h0 : ({w : List α | ∃ u ∈ (0 : Language {x : α // x ≠ a}),
        u.map Subtype.val = w} : Language α) = (0 : Language α) := by
      ext w
      change (∃ u : List {x : α // x ≠ a}, u ∈ (∅ : Set _) ∧ u.map Subtype.val = w) ↔
        w ∈ (∅ : Set _)
      simp
    rw [h0]; exact Language.isStarFree_zero
  | epsilon =>
    rw [GeneralizedRegularExpression.epsilon_eq, GeneralizedRegularExpression.matches'_one]
    have h1 : ({w : List α | ∃ u ∈ (1 : Language {x : α // x ≠ a}),
        u.map Subtype.val = w} : Language α) = (1 : Language α) := by
      ext w
      change (∃ u ∈ (1 : Language _), u.map Subtype.val = w) ↔ w ∈ (1 : Language α)
      simp [Language.mem_one, eq_comm]
    rw [h1]; exact Language.isStarFree_one
  | char b =>
    rw [GeneralizedRegularExpression.matches'_char]
    have hc : ({w : List α | ∃ u ∈ ({[b]} : Language {x : α // x ≠ a}),
        u.map Subtype.val = w} : Language α) = ({[b.1]} : Language α) := by
      ext w
      change (∃ u ∈ ({[b]} : Set _), u.map Subtype.val = w) ↔ w ∈ ({[b.1]} : Set _)
      simp [eq_comm]
    rw [hc]; exact Language.isStarFree_singleton_char b.1
  | plus P Q ihP ihQ =>
    rw [GeneralizedRegularExpression.plus_eq] at hR ⊢
    obtain ⟨hP, hQ⟩ := GeneralizedRegularExpression.isStarFree_add.mp hR
    rw [GeneralizedRegularExpression.matches'_add]
    let LP : Language α := {w : List α | ∃ u ∈ P.matches', u.map Subtype.val = w}
    let LQ : Language α := {w : List α | ∃ u ∈ Q.matches', u.map Subtype.val = w}
    have hadd : ({w : List α | ∃ u ∈ P.matches' + Q.matches', u.map Subtype.val = w} :
        Language α) = LP + LQ := by
      ext w
      change (∃ u ∈ P.matches' + Q.matches', u.map Subtype.val = w) ↔ w ∈ LP + LQ
      simp only [Language.mem_add, LP, LQ]
      constructor
      · rintro ⟨u, hu | hu, rfl⟩
        · exact Or.inl ⟨u, hu, rfl⟩
        · exact Or.inr ⟨u, hu, rfl⟩
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
        · exact ⟨u, Or.inl hu, rfl⟩
        · exact ⟨u, Or.inr hu, rfl⟩
    rw [hadd]; exact (ihP hP).add (ihQ hQ)
  | comp P Q ihP ihQ =>
    rw [GeneralizedRegularExpression.comp_eq] at hR ⊢
    obtain ⟨hP, hQ⟩ := GeneralizedRegularExpression.isStarFree_mul.mp hR
    rw [GeneralizedRegularExpression.matches'_mul]
    let LP : Language α := {w : List α | ∃ u ∈ P.matches', u.map Subtype.val = w}
    let LQ : Language α := {w : List α | ∃ u ∈ Q.matches', u.map Subtype.val = w}
    have hmul : ({w : List α | ∃ u ∈ P.matches' * Q.matches', u.map Subtype.val = w} :
        Language α) = LP * LQ := by
      ext w
      change (∃ u ∈ P.matches' * Q.matches', u.map Subtype.val = w) ↔ w ∈ LP * LQ
      simp only [Language.mem_mul, LP, LQ]
      constructor
      · rintro ⟨u, ⟨u₁, h1, u₂, h2, rfl⟩, rfl⟩
        exact ⟨u₁.map Subtype.val, ⟨u₁, h1, rfl⟩, u₂.map Subtype.val, ⟨u₂, h2, rfl⟩,
          (List.map_append).symm⟩
      · rintro ⟨w₁, ⟨u₁, h1, rfl⟩, w₂, ⟨u₂, h2, rfl⟩, rfl⟩
        exact ⟨u₁ ++ u₂, ⟨u₁, h1, u₂, h2, rfl⟩, List.map_append⟩
    rw [hmul]; exact (ihP hP).mul (ihQ hQ)
  | star P => exact absurd hR (GeneralizedRegularExpression.isStarFree_star P)
  | neg P ihP =>
    let Lno : Language α := {w : List α | ∀ x ∈ w, x ≠ a}
    let LP : Language α := {w : List α | ∃ u ∈ P.matches', u.map Subtype.val = w}
    have hEq : ({w : List α | ∃ u ∈ P.neg.matches', u.map Subtype.val = w} : Language α) =
        Lno ⊓ LPᶜ := by
      ext w
      simp only [GeneralizedRegularExpression.matches'_neg, Lno, LP, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨fun x hx => let ⟨b, _, hb⟩ := List.mem_map.mp hx; hb ▸ b.2, ?_⟩
        rintro ⟨u', hu', heq⟩
        have : u' = u := List.map_injective_iff.mpr Subtype.val_injective heq
        exact hu (this ▸ hu')
      · rintro ⟨hno, hnot⟩
        let u : List {x : α // x ≠ a} := w.pmap (fun x hx => ⟨x, hx⟩) (fun x hx => hno x hx)
        have hu : u.map Subtype.val = w := by
          dsimp [u]; rw [List.map_pmap]; simp
        exact ⟨u, fun hmem => hnot ⟨u, hmem, hu⟩, hu⟩
    rw [hEq]
    exact (isStarFree_no_char a).inf (ihP (GeneralizedRegularExpression.isStarFree_neg.mp hR)).compl

private def eraseChar {α : Type u} [DecidableEq α] (a : α) : List α → List {x : α // x ≠ a}
  | [] => []
  | x :: xs => if hx : x = a then eraseChar a xs else ⟨x, hx⟩ :: eraseChar a xs

private lemma eraseChar_append {α : Type u} [DecidableEq α] (a : α) (u v : List α) :
    eraseChar a (u ++ v) = eraseChar a u ++ eraseChar a v := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, eraseChar]; split_ifs <;> simp [ih]

private lemma eraseChar_eq_nil_iff {α : Type u} [DecidableEq α] (a : α) (w : List α) :
    eraseChar a w = [] ↔ ∀ x ∈ w, x = a := by
  induction w with
  | nil => simp [eraseChar]
  | cons x xs ih =>
    simp only [eraseChar, List.mem_cons, forall_eq_or_imp]
    split_ifs with hx <;> simp [hx, ih]

private lemma eraseChar_split {α : Type u} [DecidableEq α] (a : α) :
    ∀ (w : List α) (u₁ u₂ : List {x : α // x ≠ a}),
      eraseChar a w = u₁ ++ u₂ →
      ∃ w₁ w₂ : List α, w = w₁ ++ w₂ ∧ eraseChar a w₁ = u₁ ∧ eraseChar a w₂ = u₂
  | [], u₁, u₂, h => by
      simp only [eraseChar, eq_comm, List.append_eq_nil_iff] at h
      exact ⟨[], [], rfl, h.1.symm, h.2.symm⟩
  | x :: xs, u₁, u₂, h => by
      simp only [eraseChar] at h
      split_ifs at h with hx
      · obtain ⟨w₁, w₂, rfl, h1, h2⟩ := eraseChar_split a xs u₁ u₂ h
        exact ⟨x :: w₁, w₂, rfl, by simp [eraseChar, hx, h1], h2⟩
      · cases u₁ with
        | nil => exact ⟨[], x :: xs, rfl, rfl, by simpa [eraseChar, hx] using h⟩
        | cons b u₁' =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨w₁, w₂, rfl, h1, h2⟩ := eraseChar_split a xs u₁' u₂ h.2
          exact ⟨x :: w₁, w₂, rfl, by simp [eraseChar, hx, h.1, h1], h2⟩

private lemma isStarFree_preimage_eraseChar {α : Type u} [Finite α] [DecidableEq α] (a : α)
    {L : Language {x : α // x ≠ a}} (hL : Language.IsStarFree L) :
    Language.IsStarFree ({w : List α | eraseChar a w ∈ L} : Language α) := by
  obtain ⟨R, hR, rfl⟩ := (Language.isStarFree_def L).mp hL
  clear hL
  induction R with
  | zero =>
    rw [GeneralizedRegularExpression.zero_eq, GeneralizedRegularExpression.matches'_zero]
    have h0 : ({w : List α | eraseChar a w ∈ (0 : Language {x : α // x ≠ a})} : Language α) =
        (0 : Language α) := by
      ext w; change eraseChar a w ∈ (∅ : Set _) ↔ w ∈ (∅ : Set _); simp
    rw [h0]; exact Language.isStarFree_zero
  | epsilon =>
    rw [GeneralizedRegularExpression.epsilon_eq, GeneralizedRegularExpression.matches'_one]
    have h1 : ({w : List α | eraseChar a w ∈ (1 : Language {x : α // x ≠ a})} : Language α) =
        ({w : List α | ∀ x ∈ w, x = a} : Language α) := by
      ext w; change eraseChar a w ∈ (1 : Language _) ↔ ∀ x ∈ w, x = a
      rw [Language.mem_one, eraseChar_eq_nil_iff]
    rw [h1]; exact isStarFree_all_eq a
  | char b =>
    rw [GeneralizedRegularExpression.matches'_char]
    let allA : Language α := {w : List α | ∀ x ∈ w, x = a}
    have hc : ({w : List α | eraseChar a w ∈ ({[b]} : Language {x : α // x ≠ a})} :
        Language α) = allA * ({[b.1]} : Language α) * allA := by
      ext w
      change eraseChar a w ∈ ({[b]} : Set _) ↔ w ∈ allA * ({[b.1]} : Language α) * allA
      simp only [Set.mem_singleton_iff, allA]
      constructor
      · intro h
        induction w with
        | nil => simp [eraseChar] at h
        | cons x xs ih =>
          simp only [eraseChar] at h
          split_ifs at h with hx
          · obtain ⟨_, ⟨u, hu, _, rfl, rfl⟩, v, hv, rfl⟩ := ih h
            have hu' : ∀ y ∈ u, y = a := hu
            exact ⟨(x :: u) ++ [b.1], ⟨x :: u, fun y hy => by
              rcases List.mem_cons.mp hy with rfl | hy' <;> [exact hx; exact hu' y hy'],
              [b.1], rfl, rfl⟩, v, hv, by simp⟩
          · simp only [List.cons.injEq] at h
            have hxb : x = b.1 := congrArg Subtype.val h.1
            refine ⟨[] ++ [b.1], ⟨[], by simp, [b.1], rfl, rfl⟩, xs,
              (eraseChar_eq_nil_iff a xs).mp h.2, by simp [hxb]⟩
      · rintro ⟨_, ⟨u, hu, _, rfl, rfl⟩, v, hv, rfl⟩
        rw [eraseChar_append, eraseChar_append, (eraseChar_eq_nil_iff a u).mpr hu,
          (eraseChar_eq_nil_iff a v).mpr hv]
        simp [eraseChar, b.2]
    rw [hc]
    exact ((isStarFree_all_eq a).mul
      (Language.isStarFree_singleton_char b.1)).mul (isStarFree_all_eq a)
  | plus P Q ihP ihQ =>
    rw [GeneralizedRegularExpression.plus_eq] at hR ⊢
    obtain ⟨hP, hQ⟩ := GeneralizedRegularExpression.isStarFree_add.mp hR
    rw [GeneralizedRegularExpression.matches'_add]
    let LP : Language α := {w : List α | eraseChar a w ∈ P.matches'}
    let LQ : Language α := {w : List α | eraseChar a w ∈ Q.matches'}
    have hadd : ({w : List α | eraseChar a w ∈ P.matches' + Q.matches'} : Language α) =
        LP + LQ := by
      ext w; change eraseChar a w ∈ P.matches' + Q.matches' ↔ w ∈ LP + LQ
      rw [Language.mem_add, Language.mem_add]; rfl
    rw [hadd]; exact (ihP hP).add (ihQ hQ)
  | comp P Q ihP ihQ =>
    rw [GeneralizedRegularExpression.comp_eq] at hR ⊢
    obtain ⟨hP, hQ⟩ := GeneralizedRegularExpression.isStarFree_mul.mp hR
    rw [GeneralizedRegularExpression.matches'_mul]
    let LP : Language α := {w : List α | eraseChar a w ∈ P.matches'}
    let LQ : Language α := {w : List α | eraseChar a w ∈ Q.matches'}
    have hmul : ({w : List α | eraseChar a w ∈ P.matches' * Q.matches'} : Language α) =
        LP * LQ := by
      ext w
      change eraseChar a w ∈ P.matches' * Q.matches' ↔ w ∈ LP * LQ
      simp only [Language.mem_mul, LP, LQ]
      constructor
      · rintro ⟨u₁, h1, u₂, h2, heq⟩
        obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := eraseChar_split a w u₁ u₂ heq.symm
        exact ⟨w₁, show eraseChar a w₁ ∈ P.matches' by rwa [hw₁],
          w₂, show eraseChar a w₂ ∈ Q.matches' by rwa [hw₂], rfl⟩
      · rintro ⟨w₁, h1, w₂, h2, rfl⟩
        exact ⟨eraseChar a w₁, h1, eraseChar a w₂, h2, (eraseChar_append a w₁ w₂).symm⟩
    rw [hmul]; exact (ihP hP).mul (ihQ hQ)
  | star P => exact absurd hR (GeneralizedRegularExpression.isStarFree_star P)
  | neg P ihP =>
    rw [GeneralizedRegularExpression.matches'_neg]
    let LP : Language α := {w : List α | eraseChar a w ∈ P.matches'}
    have hneg : ({w : List α | eraseChar a w ∈ P.matches'ᶜ} : Language α) = LPᶜ := by
      ext w; rfl
    rw [hneg]; exact (ihP (GeneralizedRegularExpression.isStarFree_neg.mp hR)).compl

/-! ## Section 3: Semigroup Evaluation and Alternating Block Decomposition -/

private def evalList {A : Type u} {S : Type u} [Semigroup S] (h : A → S) : List A → Option S
  | [] => none
  | a :: w => some (match evalList h w with | none => h a | some s => h a * s)

private lemma evalList_append {A : Type u} {S : Type u} [Semigroup S] (h : A → S)
    (u v : List A) :
    evalList h (u ++ v) =
      match evalList h u, evalList h v with
      | none, y => y
      | x, none => x
      | some s₁, some s₂ => some (s₁ * s₂) := by
  induction u with
  | nil => simp [evalList]
  | cons a u ih =>
    simp only [List.cons_append, evalList, ih]
    cases hu : evalList h u <;> cases hv : evalList h v <;> simp [mul_assoc]

private lemma evalList_eq_none_iff {A : Type u} {S : Type u} [Semigroup S] (h : A → S)
    (w : List A) : evalList h w = none ↔ w = [] := by
  cases w <;> simp [evalList]

private lemma evalList_replicate {A : Type u} {S : Type u} [Semigroup S] (h : A → S)
    (a : A) (k : ℕ) :
    evalList h (List.replicate (k + 1) a) = some (Semigroup.ppow (h a) k.succPNat) := by
  induction k with
  | zero =>
    have h1 : (0 : ℕ).succPNat = 1 := rfl
    rw [h1, Semigroup.ppow_one]; rfl
  | succ k ih =>
    rw [List.replicate_succ, evalList, ih]
    congr 1
    have h1 : (k + 1).succPNat = 1 + k.succPNat := PNat.eq (by simp [Nat.add_comm])
    rw [h1, Semigroup.ppow_add, Semigroup.ppow_one]

private lemma evalList_reverse_op {A : Type u} {S : Type u} [Semigroup S] (h : A → S)
    (w : List A) :
    evalList (fun x => MulOpposite.op (h x)) w.reverse = (evalList h w).map MulOpposite.op := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.reverse_cons, evalList_append, ih, evalList]
    cases h0 : evalList h w with
    | none => simp [evalList, h0]
    | some s => simp [evalList, h0]

private lemma evalList_eraseChar_of_id {A : Type u} [DecidableEq A] {S : Type u} [Semigroup S]
    (h : A → S) (a : A) (hl : ∀ x : S, h a * x = x) (hr : ∀ x : S, x * h a = x)
    (w : List A) (hne : eraseChar a w ≠ []) :
    evalList h w = evalList (h ∘ Subtype.val) (eraseChar a w) := by
  induction w with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    by_cases hx : x = a
    · subst hx
      have hxs : eraseChar x xs ≠ [] := by simpa [eraseChar] using hne
      have heq := ih hxs
      have hne' : xs ≠ [] := fun h0 => hxs (by simp [h0, eraseChar])
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp (mt (evalList_eq_none_iff h xs).mp hne')
      simp [eraseChar, evalList, hs, ← heq, hl]
    · simp only [eraseChar, hx, ↓reduceDIte, evalList, Function.comp_apply]
      by_cases hxs : eraseChar a xs = []
      · rw [hxs]; simp only [evalList]
        cases h0 : evalList h xs with
        | none => rfl
        | some s =>
          have hall := (eraseChar_eq_nil_iff a xs).mp hxs
          have hxs_ne : xs ≠ [] := fun h => by simp [h, evalList] at h0
          have hrep : xs = List.replicate xs.length a := List.eq_replicate_iff.mpr ⟨rfl, hall⟩
          have hlen : 0 < xs.length := List.length_pos_of_ne_nil hxs_ne
          have hpow : evalList h xs = some (h a) := by
            conv_lhs => rw [hrep, show xs.length = (xs.length - 1) + 1 by omega]
            rw [evalList_replicate]
            congr 1; exact Semigroup.IsIdempotentElem.ppow_eq (hl (h a)) _
          rw [hpow] at h0; cases h0; simp [hr]
      · rw [ih hxs]

private lemma leftMul_not_surjective {S : Type u} [Semigroup S] [Finite S]
    (hAp : Semigroup.IsAperiodic S) {s : S} (hnot : ∃ x : S, s * x ≠ x) :
    ¬ Function.Surjective (fun x : S => s * x) := by
  intro hsurj
  have hinj : Function.Injective (fun x : S => s * x) :=
    Finite.injective_iff_surjective.mpr hsurj
  obtain ⟨n, hn⟩ := (Semigroup.isPeriodic_and_isAperiodic_iff.mp
    ⟨Semigroup.IsPeriodic.of_finite S, hAp⟩) s
  have hiter : ∀ (k : ℕ) (x : S), (fun y : S => s * y)^[k + 1] x =
      Semigroup.ppow s k.succPNat * x := by
    intro k
    induction k with
    | zero =>
      intro x
      have h1 : (0 : ℕ).succPNat = 1 := rfl
      rw [h1, Semigroup.ppow_one]; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', ih, ← mul_assoc]
      congr 1
      have h1 : (k + 1).succPNat = 1 + k.succPNat := PNat.eq (by simp [Nat.add_comm])
      rw [h1, Semigroup.ppow_add, Semigroup.ppow_one]
  obtain ⟨x, hx⟩ := hnot
  have h1 : (fun y : S => s * y)^[(n : ℕ)] (s * x) = (fun y : S => s * y)^[(n : ℕ)] x := by
    have hnpos : (n : ℕ) = ((n : ℕ) - 1) + 1 := (Nat.succ_pred_eq_of_pos n.2).symm
    have hne : ((n : ℕ) - 1).succPNat = n :=
      PNat.eq (by simp only [Nat.succPNat_coe, Nat.succ_eq_add_one]; exact hnpos.symm)
    conv_lhs => rw [hnpos, hiter, hne]
    conv_rhs => rw [hnpos, hiter, hne]
    rw [← mul_assoc, ← Semigroup.ppow_succ, hn]
  exact hx ((hinj.iterate (n : ℕ)) h1)

private lemma ppow_eq_of_ge {S : Type u} [Semigroup S] {s : S} {N : ℕ+}
    (hN : Semigroup.ppow s (N + 1) = Semigroup.ppow s N) :
    ∀ k : ℕ+, N ≤ k → Semigroup.ppow s k = Semigroup.ppow s N := by
  intro k hk
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (k : ℕ) = (N : ℕ) + d := Nat.exists_eq_add_of_le hk
  induction d generalizing k with
  | zero =>
    have : k = N := PNat.eq (by omega)
    rw [this]
  | succ d ih =>
    let k' : ℕ+ := ((N : ℕ) + d - 1).succPNat
    have hk'val : (k' : ℕ) = (N : ℕ) + d := by
      have hNpos : 0 < (N : ℕ) := N.2
      simp only [k', Nat.succPNat_coe]; omega
    have hkd : k = k' + 1 := PNat.eq (by simp [hk'val]; omega)
    rw [hkd, Semigroup.ppow_succ, ih k' (by change (N : ℕ) ≤ (k' : ℕ); omega) hk'val,
      ← Semigroup.ppow_succ, hN]

private lemma mem_takeWhile_true {α : Type*} (p : α → Bool) {l : List α} {x : α}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons hd tl ih =>
    rw [List.takeWhile_cons] at hx
    cases hp : p hd
    · simp [hp] at hx
    · simp only [hp, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hp
      · exact ih hx

private lemma head_dropWhile_false {α : Type*} (p : α → Bool) {l : List α} {c : α} {r : List α}
    (h : l.dropWhile p = c :: r) : p c = false := by
  induction l with
  | nil => simp at h
  | cons hd tl ih =>
    rw [List.dropWhile_cons] at h
    cases hp : p hd
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
      exact h.1 ▸ hp
    · simp only [hp, ↓reduceIte] at h
      exact ih h

private def splitAlt {A : Type u} [DecidableEq A] (a : A) : List A → List (ℕ × List A)
  | [] => []
  | w =>
    if _h : w.takeWhile (· == a) ≠ [] ∧ (w.dropWhile (· == a)).takeWhile (· != a) ≠ [] then
      ((w.takeWhile (· == a)).length, (w.dropWhile (· == a)).takeWhile (· != a)) ::
        splitAlt a ((w.dropWhile (· == a)).dropWhile (· != a))
    else []
termination_by w => w.length
decreasing_by
  have h1 : (w.takeWhile (· == a)).length + (w.dropWhile (· == a)).length = w.length := by
    rw [← List.length_append, List.takeWhile_append_dropWhile]
  have h2 : ((w.dropWhile (· == a)).takeWhile (· != a)).length +
      ((w.dropWhile (· == a)).dropWhile (· != a)).length = (w.dropWhile (· == a)).length := by
    rw [← List.length_append, List.takeWhile_append_dropWhile]
  have hpos : 0 < (w.takeWhile (· == a)).length := List.length_pos_of_ne_nil _h.1
  omega

private def isAltWord {A : Type u} (a : A) (w : List A) : Prop :=
  w = [] ∨ (∃ w', w = a :: w') ∧ (∃ w' b, b ≠ a ∧ w = w' ++ [b])

private lemma isAltWord_isStarFree {A : Type u} [Finite A] (a : A) :
    Language.IsStarFree ({w : List A | isAltWord a w} : Language A) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let U : Language A := Set.univ
  let nonA : Language A :=
    ((⋃ b ∈ (Finset.univ.filter fun b : A => b ≠ a), ({[b]} : Language A) : Set (List A)) :
      Language A)
  have hEq : ({w : List A | isAltWord a w} : Language A) =
      (1 : Language A) + ((({[a]} : Language A) * U) ⊓ (U * nonA)) := by
    ext w
    change isAltWord a w ↔ w ∈ (1 : Language A) + ((({[a]} : Language A) * U) ⊓ (U * nonA))
    rw [Language.mem_add, Language.mem_one, Language.mem_inf, Language.mem_mul, Language.mem_mul]
    simp only [isAltWord]
    refine or_congr_right (and_congr ?_ ?_)
    · constructor
      · rintro ⟨w', rfl⟩; exact ⟨[a], rfl, w', trivial, rfl⟩
      · rintro ⟨u, hu, w', _, rfl⟩
        have hua : u = [a] := hu
        subst hua; exact ⟨w', rfl⟩
    · constructor
      · rintro ⟨w', b, hb, rfl⟩
        refine ⟨w', trivial, [b], ?_, rfl⟩
        change [b] ∈ ⋃ c ∈ (Finset.univ.filter fun c : A => c ≠ a), ({[c]} : Set (List A))
        simp [hb]
      · rintro ⟨w', _, u, hu, rfl⟩
        have hu' : u ∈ ⋃ c ∈ (Finset.univ.filter fun c : A => c ≠ a), ({[c]} : Set (List A)) := hu
        simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_singleton_iff] at hu'
        obtain ⟨b, hb, rfl⟩ := hu'
        exact ⟨w', b, hb, rfl⟩
  rw [hEq]
  refine Language.isStarFree_one.add
    (((Language.isStarFree_singleton_char a).mul isStarFree_univ).inf
      (isStarFree_univ.mul (isStarFree_finset_biUnion _ _ fun b _ =>
        Language.isStarFree_singleton_char b)))

private lemma splitAlt_step {A : Type u} [DecidableEq A] (a : A) (u v rest : List A)
    (hu : u ≠ []) (hua : ∀ x ∈ u, x = a) (hv : v ≠ []) (hvb : ∀ x ∈ v, x ≠ a)
    (hrest : rest = [] ∨ ∃ r', rest = a :: r') :
    splitAlt a (u ++ v ++ rest) = (u.length, v) :: splitAlt a rest := by
  have htw1 : (u ++ v ++ rest).takeWhile (· == a) = u := by
    rw [List.append_assoc, List.takeWhile_append]
    have h1 : u.takeWhile (· == a) = u :=
      List.takeWhile_eq_self_iff.mpr fun x hx => beq_iff_eq.mpr (hua x hx)
    have h2 : (v ++ rest).takeWhile (· == a) = [] := by
      cases hv_eq : v with
      | nil => exact absurd hv_eq hv
      | cons b v' =>
        have hb : b ≠ a := hvb b (hv_eq ▸ List.mem_cons_self)
        simp [beq_eq_false_iff_ne.mpr hb]
    rw [h1, h2]; split_ifs <;> simp
  have hdw1 : (u ++ v ++ rest).dropWhile (· == a) = v ++ rest := by
    rw [List.append_assoc, List.dropWhile_append]
    have h1 : u.dropWhile (· == a) = [] :=
      List.dropWhile_eq_nil_iff.mpr fun x hx => beq_iff_eq.mpr (hua x hx)
    rw [h1]; simp only [List.isEmpty_nil, ↓reduceIte]
    cases hv_eq : v with
    | nil => exact absurd hv_eq hv
    | cons b v' =>
      have hb : b ≠ a := hvb b (hv_eq ▸ List.mem_cons_self)
      simp [beq_eq_false_iff_ne.mpr hb]
  have htw2 : (v ++ rest).takeWhile (· != a) = v := by
    rw [List.takeWhile_append]
    have h1 : v.takeWhile (· != a) = v :=
      List.takeWhile_eq_self_iff.mpr fun x hx => bne_iff_ne.mpr (hvb x hx)
    have h2 : rest.takeWhile (· != a) = [] := by
      rcases hrest with rfl | ⟨r', rfl⟩ <;> simp
    rw [h1, h2]; split_ifs <;> simp
  have hdw2 : (v ++ rest).dropWhile (· != a) = rest := by
    rw [List.dropWhile_append]
    have h1 : v.dropWhile (· != a) = [] :=
      List.dropWhile_eq_nil_iff.mpr fun x hx => bne_iff_ne.mpr (hvb x hx)
    rw [h1]; simp only [List.isEmpty_nil, ↓reduceIte]
    rcases hrest with rfl | ⟨r', rfl⟩ <;> simp
  have hne : u ++ v ++ rest ≠ [] := by simp [hu]
  cases hlist : u ++ v ++ rest with
  | nil => exact absurd hlist hne
  | cons hd tl =>
    rw [splitAlt]
    · rw [← hlist, htw1, hdw1, htw2, hdw2]
      simp [hu, hv]
    · exact List.cons_ne_nil _ _

private lemma splitAlt_concat {A : Type u} [DecidableEq A] (a : A) (w : List A)
    (halt : isAltWord a w) :
    (splitAlt a w).flatMap (fun p => List.replicate p.1 a ++ p.2) = w ∧
    ∀ p ∈ splitAlt a w, 0 < p.1 ∧ p.2 ≠ [] ∧ ∀ x ∈ p.2, x ≠ a := by
  induction hw : w.length using Nat.strong_induction_on generalizing w with
  | ind len ih =>
    rcases halt with rfl | ⟨⟨w', rfl⟩, ⟨w'', b, hb, hlast⟩⟩
    · simp [splitAlt]
    · set w0 := a :: w'
      let as := w0.takeWhile (· == a)
      let rest1 := w0.dropWhile (· == a)
      let bs := rest1.takeWhile (· != a)
      let rest2 := rest1.dropWhile (· != a)
      have has_ne : as ≠ [] := by simp [as, w0]
      have has_eq : ∀ x ∈ as, x = a := fun x hx => beq_iff_eq.mp (mem_takeWhile_true (· == a) hx)
      have has_rep : as = List.replicate as.length a := List.eq_replicate_iff.mpr ⟨rfl, has_eq⟩
      have hrest1_ne : rest1 ≠ [] := by
        intro hnil
        have hall : ∀ x ∈ w0, x = a := fun x hx =>
          beq_iff_eq.mp (List.dropWhile_eq_nil_iff.mp hnil x hx)
        exact hb (hall b (by rw [hlast]; simp))
      have hrest1_hd : ∃ c r', rest1 = c :: r' ∧ c ≠ a := by
        cases hr1 : rest1 with
        | nil => exact absurd hr1 hrest1_ne
        | cons c r' =>
          have hc : (c == a) = false := head_dropWhile_false (· == a) hr1
          exact ⟨c, r', rfl, beq_eq_false_iff_ne.mp hc⟩
      obtain ⟨c, r', hr1, hcne⟩ := hrest1_hd
      have hbs_ne : bs ≠ [] := by simp [bs, hr1, bne_iff_ne.mpr hcne]
      have hbs_ne_a : ∀ x ∈ bs, x ≠ a := fun x hx =>
        bne_iff_ne.mp (mem_takeWhile_true (· != a) hx)
      have hsplit_w : as ++ bs ++ rest2 = w0 := by
        rw [List.append_assoc, List.takeWhile_append_dropWhile, List.takeWhile_append_dropWhile]
      have hrest2_alt : isAltWord a rest2 := by
        cases hr2 : rest2 with
        | nil => left; rfl
        | cons d r2' =>
          right
          have hda : d = a := by
            have hfalse : (d != a) = false := head_dropWhile_false (· != a) hr2
            by_contra hne; exact absurd hfalse (by simp [bne_iff_ne.mpr hne])
          subst hda
          refine ⟨⟨r2', rfl⟩, ?_⟩
          have hlast' : as ++ bs ++ (d :: r2') = w'' ++ [b] := by
            rw [← hr2, hsplit_w, hlast]
          have hne2 : d :: r2' ≠ [] := List.cons_ne_nil _ _
          have hgl1 : (as ++ bs ++ (d :: r2')).getLast? = (d :: r2').getLast? :=
            List.getLast?_append_of_ne_nil _ hne2
          have hgl2 : (w'' ++ [b]).getLast? = some b := by simp
          rw [hlast', hgl2] at hgl1
          have hi := List.dropLast_append_getLast hne2
          have hgb : (d :: r2').getLast hne2 = b := by
            have hgl3 := List.getLast?_eq_some_getLast hne2
            rw [← hgl1] at hgl3; exact Option.some.inj hgl3.symm
          exact ⟨(d :: r2').dropLast, b, hb, by rw [← hgb]; exact hi.symm⟩
      have hrest2_hd : rest2 = [] ∨ ∃ r', rest2 = a :: r' := by
        rcases hrest2_alt with h | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
      have hstep : splitAlt a w0 = (as.length, bs) :: splitAlt a rest2 := by
        conv_lhs => rw [← hsplit_w]
        exact splitAlt_step a as bs rest2 has_ne has_eq hbs_ne hbs_ne_a hrest2_hd
      have hlt : rest2.length < len := by
        rw [← hw, ← hsplit_w]; simp only [List.length_append]
        have := List.length_pos_of_ne_nil has_ne; omega
      obtain ⟨ih1, ih2⟩ := ih rest2.length hlt rest2 hrest2_alt rfl
      rw [hstep]
      refine ⟨by simp [ih1, ← has_rep, hsplit_w], ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨List.length_pos_of_ne_nil has_ne, hbs_ne, hbs_ne_a⟩
      · exact ih2 p hp'

private lemma splitAlt_append {A : Type u} [DecidableEq A] (a : A) {w₁ w₂ : List A}
    (h1 : isAltWord a w₁) (h2 : isAltWord a w₂) :
    isAltWord a (w₁ ++ w₂) ∧ splitAlt a (w₁ ++ w₂) = splitAlt a w₁ ++ splitAlt a w₂ := by
  have halt : isAltWord a (w₁ ++ w₂) := by
    rcases h1 with rfl | ⟨⟨u, rfl⟩, h1r⟩
    · simpa using h2
    · rcases h2 with rfl | ⟨_, ⟨v, b, hb, hv⟩⟩
      · rw [List.append_nil]; exact Or.inr ⟨⟨u, rfl⟩, h1r⟩
      · right; exact ⟨⟨u ++ w₂, rfl⟩, ⟨(a :: u) ++ v, b, hb, by rw [hv, List.append_assoc]⟩⟩
  refine ⟨halt, ?_⟩
  obtain ⟨hc1, hp1⟩ := splitAlt_concat a w₁ h1
  have h2hd : w₂ = [] ∨ ∃ r', w₂ = a :: r' := by
    rcases h2 with h | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
  have hgen : ∀ (ps : List (ℕ × List A)),
      (∀ p ∈ ps, 0 < p.1 ∧ p.2 ≠ [] ∧ ∀ x ∈ p.2, x ≠ a) →
      splitAlt a (ps.flatMap (fun p => List.replicate p.1 a ++ p.2) ++ w₂) =
        ps ++ splitAlt a w₂ := by
    intro ps hps
    induction ps with
    | nil => simp
    | cons p ps ih =>
      obtain ⟨hpos, hne, hno⟩ := hps p List.mem_cons_self
      have hps' : ∀ q ∈ ps, 0 < q.1 ∧ q.2 ≠ [] ∧ ∀ x ∈ q.2, x ≠ a :=
        fun q hq => hps q (List.mem_cons_of_mem p hq)
      have hrest_hd : ps.flatMap (fun q => List.replicate q.1 a ++ q.2) ++ w₂ = [] ∨
          ∃ r', ps.flatMap (fun q => List.replicate q.1 a ++ q.2) ++ w₂ = a :: r' := by
        cases ps with
        | nil => simpa using h2hd
        | cons q ps' =>
          right
          obtain ⟨hqpos, _, _⟩ := hps' q List.mem_cons_self
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hqpos)
          rw [List.flatMap_cons, hk, List.replicate_succ]; exact ⟨_, rfl⟩
      rw [List.flatMap_cons, List.append_assoc,
        splitAlt_step a (List.replicate p.1 a) p.2 _ (by simp [Nat.pos_iff_ne_zero.mp hpos])
          (fun x hx => (List.mem_replicate.mp hx).2) hne hno hrest_hd,
        List.length_replicate, ih hps', List.cons_append]
  conv_lhs => rw [← hc1]
  exact hgen (splitAlt a w₁) hp1

private lemma splitAlt_split {A : Type u} [DecidableEq A] (a : A) {w : List A}
    (h : isAltWord a w) {ps₁ ps₂ : List (ℕ × List A)} (heq : splitAlt a w = ps₁ ++ ps₂) :
    ∃ w₁ w₂ : List A, w = w₁ ++ w₂ ∧ isAltWord a w₁ ∧ isAltWord a w₂ ∧
      splitAlt a w₁ = ps₁ ∧ splitAlt a w₂ = ps₂ := by
  obtain ⟨hcat, hprops⟩ := splitAlt_concat a w h
  let w₁ := ps₁.flatMap (fun p => List.replicate p.1 a ++ p.2)
  let w₂ := ps₂.flatMap (fun p => List.replicate p.1 a ++ p.2)
  have hall : ∀ (ps : List (ℕ × List A)),
      (∀ p ∈ ps, 0 < p.1 ∧ p.2 ≠ [] ∧ ∀ x ∈ p.2, x ≠ a) →
      isAltWord a (ps.flatMap (fun p => List.replicate p.1 a ++ p.2)) ∧
      splitAlt a (ps.flatMap (fun p => List.replicate p.1 a ++ p.2)) = ps := by
    intro ps hps
    induction ps with
    | nil => exact ⟨Or.inl rfl, by simp [splitAlt]⟩
    | cons p ps ih =>
      obtain ⟨hpos, hne, hno⟩ := hps p List.mem_cons_self
      obtain ⟨halt', hsp'⟩ := ih fun q hq => hps q (List.mem_cons_of_mem p hq)
      have hp_alt : isAltWord a (List.replicate p.1 a ++ p.2) := by
        right
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
        have hlast := List.dropLast_append_getLast hne
        refine ⟨⟨List.replicate k a ++ p.2, by rw [hk, List.replicate_succ]; rfl⟩,
          ⟨List.replicate p.1 a ++ p.2.dropLast, p.2.getLast hne,
            hno _ (List.getLast_mem hne), by rw [List.append_assoc, hlast]⟩⟩
      have hp_sp : splitAlt a (List.replicate p.1 a ++ p.2) = [p] := by
        have hstep := splitAlt_step a (List.replicate p.1 a) p.2 []
          (by simp [Nat.pos_iff_ne_zero.mp hpos]) (fun x hx => (List.mem_replicate.mp hx).2)
          hne hno (Or.inl rfl)
        rw [List.append_nil, List.length_replicate] at hstep
        simpa [splitAlt] using hstep
      rw [List.flatMap_cons]
      obtain ⟨hA, hS⟩ := splitAlt_append a hp_alt halt'
      exact ⟨hA, by rw [hS, hp_sp, hsp']; rfl⟩
  have hp1 : ∀ p ∈ ps₁, 0 < p.1 ∧ p.2 ≠ [] ∧ ∀ x ∈ p.2, x ≠ a :=
    fun p hp => hprops p (heq ▸ List.mem_append_left ps₂ hp)
  have hp2 : ∀ p ∈ ps₂, 0 < p.1 ∧ p.2 ≠ [] ∧ ∀ x ∈ p.2, x ≠ a :=
    fun p hp => hprops p (heq ▸ List.mem_append_right ps₁ hp)
  obtain ⟨ha1, hs1⟩ := hall ps₁ hp1
  obtain ⟨ha2, hs2⟩ := hall ps₂ hp2
  exact ⟨w₁, w₂, by rw [← hcat, heq, List.flatMap_append], ha1, ha2, hs1, hs2⟩

/-! ## Section 4: Semigroup Induction and Schützenberger's Theorem -/

private lemma fiber_isStarFree_of_left_ne
    {A : Type u} [Finite A] {S : Type u} [Semigroup S] [Fintype S]
    (hAp : Semigroup.IsAperiodic S) (h : A → S) (a : A) (hnot : ∃ x : S, h a * x ≠ x)
    (ihS : ∀ {C : Type u} [Finite C] {T : Type u} [Semigroup T] [Fintype T],
      Fintype.card T < Fintype.card S → Semigroup.IsAperiodic T →
      ∀ (g : C → T) (t : T), Language.IsStarFree ({w : List C | evalList g w =
        some t} : Language C))
    (ihB : ∀ (t : S), Language.IsStarFree ({w : List {x : A // x ≠ a} |
      evalList (h ∘ Subtype.val) w = some t} : Language {x : A // x ≠ a}))
    (m : S) :
    Language.IsStarFree ({w : List A | evalList h w = some m} : Language A) := by
  classical
  let s := h a
  let Tsub : Subsemigroup S :=
    { carrier := {y : S | ∃ x : S, s * x = y}
      mul_mem' := fun {y₁ y₂} ⟨x₁, hx₁⟩ _ => ⟨x₁ * y₂, by rw [← mul_assoc, hx₁]⟩ }
  have hTlt : Fintype.card Tsub < Fintype.card S := by
    have hns := leftMul_not_surjective hAp hnot
    rw [Function.Surjective] at hns; push Not at hns
    obtain ⟨y₀, hy₀⟩ := hns
    have hny : y₀ ∉ (Tsub : Set S) := fun ⟨x, hx⟩ => hy₀ x hx
    exact Fintype.card_subtype_lt hny
  have hTAp : Semigroup.IsAperiodic Tsub := hAp.subsemigroup Tsub
  obtain ⟨N, hN⟩ := (Semigroup.isPeriodic_and_isAperiodic_iff.mp
    ⟨Semigroup.IsPeriodic.of_finite S, hAp⟩) s
  let allA : Language A := {w : List A | ∀ x ∈ w, x = a}
  let runLang : Fin (N : ℕ) → Language A := fun r =>
    if r.1 + 1 < (N : ℕ) then ({List.replicate (r.1 + 1) a} : Language A)
    else ({List.replicate (N : ℕ) a} : Language A) * allA
  have hrunSF : ∀ r : Fin (N : ℕ), Language.IsStarFree (runLang r) := fun r => by
    dsimp [runLang]; split_ifs
    · exact isStarFree_replicate a (r.1 + 1)
    · exact (isStarFree_replicate a N).mul (isStarFree_all_eq a)
  have hrunEval : ∀ (r : Fin (N : ℕ)) (w : List A), w ∈ runLang r →
      evalList h w = some (Semigroup.ppow s r.1.succPNat) := by
    intro r w hw
    dsimp [runLang] at hw; split_ifs at hw with hlt
    · have hw' : w = List.replicate (r.1 + 1) a := hw
      subst hw'; exact evalList_replicate h a r.1
    · rw [Language.mem_mul] at hw
      obtain ⟨u, hu, v, hv, rfl⟩ := hw
      have hu' : u = List.replicate (N : ℕ) a := hu
      subst hu'
      have hv_rep : v = List.replicate v.length a := List.eq_replicate_iff.mpr ⟨rfl, hv⟩
      rw [hv_rep, ← List.replicate_add]
      have hpos : (N : ℕ) + v.length = ((N : ℕ) - 1 + v.length) + 1 := by have := N.2; omega
      rw [hpos, evalList_replicate]
      congr 1
      have hreq : r.1.succPNat = N := PNat.eq (by simp; have := r.2; omega)
      rw [hreq]
      exact ppow_eq_of_ge hN _ (show (N : ℕ) ≤ (((N : ℕ) - 1 + v.length).succPNat : ℕ) by
        rw [Nat.succPNat_coe]; have := N.2; omega)
  let B_lang : S → Language A := fun t =>
    {w : List A | (∀ x ∈ w, x ≠ a) ∧ evalList h w = some t}
  have hB_SF : ∀ t : S, Language.IsStarFree (B_lang t) := fun t => by
    have hEq : B_lang t = {w : List A | ∃ u ∈ ({u : List {x : A // x ≠ a} |
        evalList (h ∘ Subtype.val) u = some t} : Language {x : A // x ≠ a}),
        u.map Subtype.val = w} := by
      ext w; simp only [B_lang, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hno, hev⟩
        let u : List {x : A // x ≠ a} := w.pmap (fun x hx => ⟨x, hx⟩) (fun x hx => hno x hx)
        have hu : u.map Subtype.val = w := by dsimp [u]; rw [List.map_pmap]; simp
        refine ⟨u, ?_, hu⟩
        have heq : ∀ l : List {x : A // x ≠ a},
            evalList (h ∘ Subtype.val) l = evalList h (l.map Subtype.val) := by
          intro l; induction l with | nil => rfl | cons x xs ih => simp [evalList, ih]
        rw [heq, hu]; exact hev
      · rintro ⟨u, hu, rfl⟩
        refine ⟨fun x hx => let ⟨b, _, hb⟩ := List.mem_map.mp hx; hb ▸ b.2, ?_⟩
        have heq : ∀ l : List {x : A // x ≠ a},
            evalList (h ∘ Subtype.val) l = evalList h (l.map Subtype.val) := by
          intro l; induction l with | nil => rfl | cons x xs ih => simp [evalList, ih]
        rw [← heq]; exact hu
    rw [hEq]; exact isStarFree_embedSubtype a (ihB t)
  let C := Fin (N : ℕ) × S
  let g : C → Tsub := fun ⟨r, t⟩ =>
    ⟨Semigroup.ppow s r.1.succPNat * t, by
      cases hr : r.1 with
      | zero =>
        have h1 : (0 : ℕ).succPNat = 1 := rfl
        rw [h1, Semigroup.ppow_one]; exact ⟨t, rfl⟩
      | succ k =>
        have h1 : (k + 1).succPNat = 1 + k.succPNat := PNat.eq (by simp [Nat.add_comm])
        rw [h1, Semigroup.ppow_add, Semigroup.ppow_one, mul_assoc]
        exact ⟨_, rfl⟩⟩
  let encodeBlock : ℕ × List A → Option C := fun ⟨k, u⟩ =>
    (evalList h u).map fun t =>
      (⟨min (k - 1) ((N : ℕ) - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
        (Nat.sub_lt N.2 Nat.one_pos)⟩, t)
  let encodeAlt (w : List A) : List C := (splitAlt a w).filterMap encodeBlock
  let Φ (L : Language C) : Language A := {w : List A | isAltWord a w ∧ encodeAlt w ∈ L}
  have hΦ_SF : ∀ {L : Language C}, Language.IsStarFree L → Language.IsStarFree (Φ L) := by
    intro L hL
    obtain ⟨R, hR, rfl⟩ := (Language.isStarFree_def L).mp hL
    clear hL
    induction R with
    | zero =>
      rw [GeneralizedRegularExpression.zero_eq, GeneralizedRegularExpression.matches'_zero]
      have h0 : Φ (0 : Language C) = (0 : Language A) := by
        ext w; change (isAltWord a w ∧ encodeAlt w ∈ (∅ : Set (List C))) ↔ w ∈ (∅ : Set (List A))
        simp
      rw [h0]; exact Language.isStarFree_zero
    | epsilon =>
      rw [GeneralizedRegularExpression.epsilon_eq, GeneralizedRegularExpression.matches'_one]
      have h1 : Φ (1 : Language C) = (1 : Language A) := by
        ext w
        change (isAltWord a w ∧ encodeAlt w ∈ (1 : Language C)) ↔ w ∈ (1 : Language A)
        simp only [Language.mem_one, encodeAlt]
        constructor
        · rintro ⟨halt, hnil⟩
          obtain ⟨hcat, hprops⟩ := splitAlt_concat a w halt
          cases hsp : splitAlt a w with
          | nil => rw [hsp] at hcat; exact hcat.symm
          | cons p ps =>
            obtain ⟨_, hne, _⟩ := hprops p (hsp ▸ List.mem_cons_self)
            obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (mt (evalList_eq_none_iff h p.2).mp hne)
            rw [hsp, List.filterMap_cons] at hnil
            simp [encodeBlock, ht] at hnil
        · rintro rfl; exact ⟨Or.inl rfl, by simp [splitAlt]⟩
      rw [h1]; exact Language.isStarFree_one
    | char c =>
      rw [GeneralizedRegularExpression.matches'_char]
      have hEq : Φ ({[c]} : Language C) = runLang c.1 * B_lang c.2 := by
        ext w
        change (isAltWord a w ∧ encodeAlt w ∈ ({[c]} : Set (List C))) ↔
          w ∈ runLang c.1 * B_lang c.2
        simp only [Set.mem_singleton_iff, encodeAlt, Language.mem_mul]
        constructor
        · rintro ⟨halt, h1⟩
          obtain ⟨hcat, hprops⟩ := splitAlt_concat a w halt
          have hsome : ∀ p ∈ splitAlt a w, ∃ c', encodeBlock p = some c' := fun p hp => by
            obtain ⟨_, hne, _⟩ := hprops p hp
            obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (mt (evalList_eq_none_iff h p.2).mp hne)
            refine ⟨(⟨min (p.1 - 1) ((N : ℕ) - 1),
              Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt N.2 Nat.one_pos)⟩, t), ?_⟩
            simp [encodeBlock, ht]
          cases hsp : splitAlt a w with
          | nil => rw [hsp] at h1; simp at h1
          | cons p ps =>
            cases ps with
            | cons q qs =>
              obtain ⟨c1, hc1⟩ := hsome p (hsp ▸ List.mem_cons_self)
              obtain ⟨c2, hc2⟩ := hsome q (hsp ▸ List.mem_cons_of_mem _ List.mem_cons_self)
              rw [hsp, List.filterMap_cons, hc1, List.filterMap_cons, hc2] at h1
              simp at h1
            | nil =>
              obtain ⟨hpos, hne, hno⟩ := hprops p (hsp ▸ List.mem_cons_self)
              obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp
                (mt (evalList_eq_none_iff h p.2).mp hne)
              rw [hsp, List.filterMap_cons] at h1
              simp only [encodeBlock, ht, Option.map_some, List.filterMap_nil,
                List.cons.injEq, and_true] at h1
              rw [hsp, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hcat
              refine ⟨List.replicate p.1 a, ?_, p.2,
                ⟨hno, by rw [ht]; exact congrArg some (congrArg Prod.snd h1)⟩, hcat⟩
              have hr : min (p.1 - 1) ((N : ℕ) - 1) = c.1.1 :=
                congrArg Fin.val (congrArg Prod.fst h1)
              dsimp [runLang]; split_ifs with hlt
              · change List.replicate p.1 a = List.replicate (c.1.1 + 1) a; congr 1; omega
              · rw [Language.mem_mul]
                refine ⟨List.replicate (N : ℕ) a, rfl, List.replicate (p.1 - (N : ℕ)) a,
                  fun x hx => (List.mem_replicate.mp hx).2, ?_⟩
                rw [← List.replicate_add]; congr 1; have := c.1.2; omega
        · rintro ⟨u, hu, v, ⟨hno, hev⟩, rfl⟩
          have hu_ne : u ≠ [] ∧ ∀ x ∈ u, x = a := by
            dsimp [runLang] at hu; split_ifs at hu with hlt
            · have hu' : u = List.replicate (c.1.1 + 1) a := hu
              subst hu'; exact ⟨by simp, fun x hx => (List.mem_replicate.mp hx).2⟩
            · rw [Language.mem_mul] at hu
              obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := hu
              have hu₁' : u₁ = List.replicate (N : ℕ) a := hu₁
              subst hu₁'
              refine ⟨by simp, fun x hx => ?_⟩
              rcases List.mem_append.mp hx with hx | hx
              · exact (List.mem_replicate.mp hx).2
              · exact hu₂ x hx
          have hv_ne : v ≠ [] := fun h0 => by simp [h0, evalList] at hev
          have halt : isAltWord a (u ++ v) := by
            right
            obtain ⟨x, u', rfl⟩ := List.exists_cons_of_ne_nil hu_ne.1
            have hxa : x = a := hu_ne.2 x List.mem_cons_self
            have hlast := List.dropLast_append_getLast hv_ne
            exact ⟨⟨u' ++ v, by rw [hxa]; rfl⟩,
              ⟨(x :: u') ++ v.dropLast, v.getLast hv_ne,
                hno _ (List.getLast_mem hv_ne), by rw [List.append_assoc, hlast]⟩⟩
          have hsp : splitAlt a (u ++ v) = [(u.length, v)] := by
            have hstep := splitAlt_step a u v [] hu_ne.1 hu_ne.2 hv_ne hno (Or.inl rfl)
            rw [List.append_nil] at hstep
            simpa [splitAlt] using hstep
          refine ⟨halt, ?_⟩
          rw [hsp, List.filterMap_cons, List.filterMap_nil]
          simp only [encodeBlock, hev, Option.map_some, List.cons.injEq, and_true]
          refine Prod.ext (Fin.ext ?_) rfl
          dsimp [runLang] at hu; split_ifs at hu with hlt
          · have hu' : u = List.replicate (c.1.1 + 1) a := hu
            subst hu'; simp; omega
          · rw [Language.mem_mul] at hu
            obtain ⟨u₁, hu₁, u₂, _, rfl⟩ := hu
            have hu₁' : u₁ = List.replicate (N : ℕ) a := hu₁
            subst hu₁'
            simp only [List.length_append, List.length_replicate]
            have := c.1.2; omega
      rw [hEq]; exact (hrunSF c.1).mul (hB_SF c.2)
    | plus P Q ihP ihQ =>
      rw [GeneralizedRegularExpression.plus_eq] at hR ⊢
      obtain ⟨hP, hQ⟩ := GeneralizedRegularExpression.isStarFree_add.mp hR
      rw [GeneralizedRegularExpression.matches'_add]
      have hadd : Φ (P.matches' + Q.matches') = Φ P.matches' + Φ Q.matches' := by
        ext w
        change (isAltWord a w ∧ encodeAlt w ∈ P.matches' + Q.matches') ↔
          w ∈ Φ P.matches' + Φ Q.matches'
        rw [Language.mem_add, Language.mem_add]
        change (isAltWord a w ∧ (encodeAlt w ∈ P.matches' ∨ encodeAlt w ∈ Q.matches')) ↔
          (isAltWord a w ∧ encodeAlt w ∈ P.matches') ∨ (isAltWord a w ∧ encodeAlt w ∈ Q.matches')
        tauto
      rw [hadd]; exact (ihP hP).add (ihQ hQ)
    | comp P Q ihP ihQ =>
      rw [GeneralizedRegularExpression.comp_eq] at hR ⊢
      obtain ⟨hP, hQ⟩ := GeneralizedRegularExpression.isStarFree_mul.mp hR
      rw [GeneralizedRegularExpression.matches'_mul]
      have hmul : Φ (P.matches' * Q.matches') = Φ P.matches' * Φ Q.matches' := by
        ext w
        change (isAltWord a w ∧ encodeAlt w ∈ P.matches' * Q.matches') ↔
          w ∈ Φ P.matches' * Φ Q.matches'
        simp only [Language.mem_mul, Φ, encodeAlt]
        constructor
        · rintro ⟨halt, cs₁, h1, cs₂, h2, hcs⟩
          obtain ⟨_, hprops⟩ := splitAlt_concat a w halt
          have hfm : ∀ ps : List (ℕ × List A),
              (∀ p ∈ ps, ∃ c, encodeBlock p = some c) →
              (ps.filterMap encodeBlock).length = ps.length := by
            intro ps hps; induction ps with
            | nil => rfl
            | cons p ps ih =>
              obtain ⟨c, hc⟩ := hps p List.mem_cons_self
              simp [hc, ih fun q hq => hps q (List.mem_cons_of_mem p hq)]
          have hlen_eq : (splitAlt a w).length = ((splitAlt a w).filterMap encodeBlock).length :=
            (hfm _ fun p hp => by
              obtain ⟨_, hne, _⟩ := hprops p hp
              obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp
                (mt (evalList_eq_none_iff h p.2).mp hne)
              exact ⟨(⟨min (p.1 - 1) ((N : ℕ) - 1), by have hNpos : 0 < (N : ℕ) := N.2; omega⟩, t),
                by simp [encodeBlock, ht]⟩).symm
          let ps₁ := (splitAlt a w).take cs₁.length
          let ps₂ := (splitAlt a w).drop cs₁.length
          have hps_eq : splitAlt a w = ps₁ ++ ps₂ := (List.take_append_drop cs₁.length _).symm
          obtain ⟨w₁, w₂, rfl, ha1, ha2, hs1, hs2⟩ := splitAlt_split a halt hps_eq
          have hlen1 : (ps₁.filterMap encodeBlock).length = cs₁.length := by
            rw [hfm ps₁ (fun p hp => by
              obtain ⟨_, hne, _⟩ := hprops p (hps_eq ▸ List.mem_append_left ps₂ hp)
              obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp
                (mt (evalList_eq_none_iff h p.2).mp hne)
              exact ⟨(⟨min (p.1 - 1) ((N : ℕ) - 1), by have hNpos : 0 < (N : ℕ) := N.2; omega⟩, t),
                by simp [encodeBlock, ht]⟩)]
            have : cs₁.length ≤ (splitAlt a (w₁ ++ w₂)).length := by
              rw [hlen_eq, ← hcs]; simp
            exact List.length_take_of_le this
          have hcat_fm : ps₁.filterMap encodeBlock ++ ps₂.filterMap encodeBlock = cs₁ ++ cs₂ := by
            rw [← List.filterMap_append, ← hps_eq, hcs]
          obtain ⟨hc1, hc2⟩ := List.append_inj hcat_fm hlen1
          exact ⟨w₁, ⟨ha1, by rw [hs1, hc1]; exact h1⟩, w₂, ⟨ha2, by rw [hs2, hc2]; exact h2⟩, rfl⟩
        · rintro ⟨w₁, ⟨ha1, h1⟩, w₂, ⟨ha2, h2⟩, rfl⟩
          obtain ⟨ha, hsp⟩ := splitAlt_append a ha1 ha2
          exact ⟨ha, encodeAlt w₁, h1, encodeAlt w₂, h2, by
            simp [encodeAlt, hsp, List.filterMap_append]⟩
      rw [hmul]; exact (ihP hP).mul (ihQ hQ)
    | star P => exact absurd hR (GeneralizedRegularExpression.isStarFree_star P)
    | neg P ihP =>
      rw [GeneralizedRegularExpression.matches'_neg]
      let altL : Language A := {w : List A | isAltWord a w}
      have hEq : Φ P.matches'ᶜ = altL ⊓ (Φ P.matches')ᶜ := by
        ext w
        change (isAltWord a w ∧ encodeAlt w ∉ P.matches') ↔
          w ∈ altL ⊓ (Φ P.matches')ᶜ
        rw [Language.mem_inf]
        change (isAltWord a w ∧ encodeAlt w ∉ P.matches') ↔
          isAltWord a w ∧ ¬(isAltWord a w ∧ encodeAlt w ∈ P.matches')
        tauto
      rw [hEq]
      exact (isAltWord_isStarFree a).inf
        (ihP (GeneralizedRegularExpression.isStarFree_neg.mp hR)).compl
  have heval_alt : ∀ w : List A, isAltWord a w →
      evalList h w = (evalList g (encodeAlt w)).map Subtype.val := by
    intro w halt
    obtain ⟨hcat, hprops⟩ := splitAlt_concat a w halt
    have hgen : ∀ ps : List (ℕ × List A),
        (∀ p ∈ ps, 0 < p.1 ∧ p.2 ≠ [] ∧ ∀ x ∈ p.2, x ≠ a) →
        evalList h (ps.flatMap (fun p => List.replicate p.1 a ++ p.2)) =
          (evalList g (ps.filterMap encodeBlock)).map Subtype.val := by
      intro ps hps
      induction ps with
      | nil => simp [evalList]
      | cons p ps ih =>
        obtain ⟨hpos, hne, _⟩ := hps p List.mem_cons_self
        obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (mt (evalList_eq_none_iff h p.2).mp hne)
        have hNpos : 0 < (N : ℕ) := N.2
        let r : Fin (N : ℕ) := ⟨min (p.1 - 1) ((N : ℕ) - 1), by omega⟩
        have hblock : evalList h (List.replicate p.1 a) =
            some (Semigroup.ppow s r.1.succPNat) := by
          have hp : p.1 = (p.1 - 1) + 1 := (Nat.succ_pred_eq_of_pos hpos).symm
          conv_lhs => rw [hp, evalList_replicate]
          congr 1
          by_cases hlt : p.1 - 1 ≤ (N : ℕ) - 1
          · congr 1; exact PNat.eq (by simp [r, Nat.min_eq_left hlt])
          · have hge : N ≤ (p.1 - 1).succPNat := by
              change (N : ℕ) ≤ ((p.1 - 1).succPNat : ℕ)
              rw [Nat.succPNat_coe]; omega
            have hrN : r.1.succPNat = N :=
              PNat.eq (by rw [Nat.succPNat_coe]; simp only [r,
                Nat.min_eq_right (le_of_not_ge hlt)]; omega)
            rw [hrN]; exact ppow_eq_of_ge hN _ hge
        have hrest := ih fun q hq => hps q (List.mem_cons_of_mem p hq)
        rw [List.flatMap_cons, evalList_append, evalList_append, hblock, ht, hrest,
          List.filterMap_cons]
        simp only [encodeBlock, ht, Option.map_some, evalList]
        cases evalList g (ps.filterMap encodeBlock) <;> rfl
    conv_lhs => rw [← hcat]
    exact hgen (splitAlt a w) hprops
  let combineOpts : Option S → Option Tsub → Option (Fin (N : ℕ)) → Option S := fun o1 o2 o3 =>
    let o12 : Option S := match o1, o2 with
      | none, none => none
      | some x, none => some x
      | none, some y => some y.1
      | some x, some y => some (x * y.1)
    let o3' : Option S := o3.map fun r => Semigroup.ppow s r.1.succPNat
    match o12, o3' with
    | none, y => y
    | x, none => x
    | some x, some y => some (x * y)
  let piece1 : Option S → Language A | none => 1 | some t => B_lang t
  let piece2 : Option Tsub → Language A
    | none => 1 | some y => Φ {cs : List C | evalList g cs = some y}
  let piece3 : Option (Fin (N : ℕ)) → Language A | none => 1 | some r => runLang r
  let idxFin : Finset (Option S × Option Tsub × Option (Fin (N : ℕ))) :=
    Finset.univ.filter fun p => combineOpts p.1 p.2.1 p.2.2 = some m
  let pieceSet : (Option S × Option Tsub × Option (Fin (N : ℕ))) → Set (List A) :=
    fun x => piece1 x.1 * piece2 x.2.1 * piece3 x.2.2
  have hEq : ({w : List A | evalList h w = some m} : Language A) =
      ((⋃ x ∈ idxFin, pieceSet x : Set (List A)) : Language A) := by
    ext w
    change evalList h w = some m ↔ w ∈ (⋃ x ∈ idxFin, pieceSet x)
    simp only [Set.mem_iUnion, exists_prop, idxFin, Finset.mem_filter, Finset.mem_univ,
      true_and, Prod.exists]
    constructor
    · intro hw
      let u1 := w.takeWhile (· != a)
      let rest := w.dropWhile (· != a)
      let u3 := (rest.reverse.takeWhile (· == a)).reverse
      let u2 := (rest.reverse.dropWhile (· == a)).reverse
      have h12 : u1 ++ u2 ++ u3 = w := by
        have h23 : u2 ++ u3 = rest := by
          rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
        rw [List.append_assoc, h23, List.takeWhile_append_dropWhile]
      have hu1_no : ∀ x ∈ u1, x ≠ a := fun x hx => bne_iff_ne.mp (mem_takeWhile_true (· != a) hx)
      have hu3_eq : ∀ x ∈ u3, x = a := fun x hx =>
        beq_iff_eq.mp (mem_takeWhile_true (· == a) (List.mem_reverse.mp hx))
      have hu2_alt : isAltWord a u2 := by
        cases h2 : u2 with
        | nil => left; rfl
        | cons hd tl =>
          right
          have hhd : hd = a := by
            have hrest_hd : ∀ c r', rest = c :: r' → c = a := by
              intro c r' hr
              have hfalse : (c != a) = false := head_dropWhile_false (· != a) hr
              by_contra hne; exact absurd hfalse (by simp [bne_iff_ne.mpr hne])
            have h23 : u2 ++ u3 = rest := by
              rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
            rw [h2, List.cons_append] at h23
            exact hrest_hd hd (tl ++ u3) h23.symm
          refine ⟨⟨tl, hhd ▸ rfl⟩, ?_⟩
          have hrev_ne : rest.reverse.dropWhile (· == a) ≠ [] := by
            intro h0; simp [u2, h0] at h2
          cases hrv : rest.reverse.dropWhile (· == a) with
          | nil => exact absurd hrv hrev_ne
          | cons b bs =>
            have hbne : b ≠ a := beq_eq_false_iff_ne.mp (head_dropWhile_false (· == a) hrv)
            exact ⟨bs.reverse, b, hbne, by
              have : u2 = bs.reverse ++ [b] := by simp [u2, hrv]
              rw [← h2]; exact this⟩
      have hNpos : 0 < (N : ℕ) := N.2
      let o1 : Option S := evalList h u1
      let o2 : Option Tsub := evalList g (encodeAlt u2)
      let o3 : Option (Fin (N : ℕ)) :=
        if u3 = [] then none else some ⟨min (u3.length - 1) ((N : ℕ) - 1), by omega⟩
      have ho1 : u1 ∈ piece1 o1 := by
        dsimp [o1]
        cases h0 : evalList h u1 with
        | none => exact (evalList_eq_none_iff h u1).mp h0
        | some t => exact ⟨hu1_no, h0⟩
      have ho2 : u2 ∈ piece2 o2 := by
        dsimp [o2]
        cases h0 : evalList g (encodeAlt u2) with
        | none =>
          have h1 := heval_alt u2 hu2_alt
          rw [h0] at h1; exact (evalList_eq_none_iff h u2).mp h1
        | some y => exact ⟨hu2_alt, h0⟩
      have ho3 : u3 ∈ piece3 o3 := by
        dsimp [o3]; split_ifs with hnil
        · exact hnil
        · dsimp [piece3, runLang]
          have hrep : u3 = List.replicate u3.length a := List.eq_replicate_iff.mpr ⟨rfl, hu3_eq⟩
          have hpos : 0 < u3.length := List.length_pos_of_ne_nil hnil
          split_ifs with hlt
          · change u3 = List.replicate _ a
            have hmin : min (u3.length - 1) ((N : ℕ) - 1) + 1 = u3.length := by omega
            rw [hmin]; exact hrep
          · rw [Language.mem_mul]
            refine ⟨List.replicate (N : ℕ) a, rfl, List.replicate (u3.length - (N : ℕ)) a,
              fun x hx => (List.mem_replicate.mp hx).2, ?_⟩
            rw [← List.replicate_add]
            have hsum : (N : ℕ) + (u3.length - (N : ℕ)) = u3.length := by omega
            rw [hsum]; exact hrep.symm
      have hcomb : combineOpts o1 o2 o3 = some m := by
        rw [← hw, ← h12, evalList_append, evalList_append]
        have he2 : evalList h u2 = o2.map Subtype.val := heval_alt u2 hu2_alt
        have he3 : evalList h u3 = o3.map fun r => Semigroup.ppow s r.1.succPNat := by
          dsimp [o3]; split_ifs with hnil
          · simp [hnil, evalList]
          · exact hrunEval _ u3 (by simpa [o3, hnil, piece3] using ho3)
        rw [he2, he3]; dsimp [combineOpts, o1]
        cases evalList h u1 <;> cases o2 <;> cases o3 <;> rfl
      refine ⟨o1, o2, o3, hcomb, ?_⟩
      change w ∈ piece1 o1 * piece2 o2 * piece3 o3
      rw [Language.mem_mul]
      refine ⟨u1 ++ u2, ?_, u3, ho3, h12⟩
      rw [Language.mem_mul]
      exact ⟨u1, ho1, u2, ho2, rfl⟩
    · rintro ⟨o1, o2, o3, hcomb, hw⟩
      have hw' : w ∈ piece1 o1 * piece2 o2 * piece3 o3 := hw
      rw [Language.mem_mul] at hw'
      obtain ⟨u12, hu12, u3, hu3, rfl⟩ := hw'
      rw [Language.mem_mul] at hu12
      obtain ⟨u1, hu1, u2, hu2, rfl⟩ := hu12
      rw [evalList_append, evalList_append, ← hcomb]
      have he1 : evalList h u1 = o1 := by
        cases o1 with
        | none => rw [(Language.mem_one u1).mp hu1]; rfl
        | some t => exact hu1.2
      have he2 : evalList h u2 = o2.map Subtype.val := by
        cases o2 with
        | none => rw [(Language.mem_one u2).mp hu2]; rfl
        | some y => rw [heval_alt u2 hu2.1, hu2.2]
      have he3 : evalList h u3 = o3.map fun r => Semigroup.ppow s r.1.succPNat := by
        cases o3 with
        | none => rw [(Language.mem_one u3).mp hu3]; rfl
        | some r => exact hrunEval r u3 hu3
      rw [he1, he2, he3]; dsimp [combineOpts]
      cases o1 <;> cases o2 <;> cases o3 <;> rfl
  rw [hEq]
  refine isStarFree_finset_biUnion _ _ fun p _ => ?_
  have hp1 : Language.IsStarFree (piece1 p.1) := by
    cases p.1 with | none => exact Language.isStarFree_one | some t => exact hB_SF t
  have hp2 : Language.IsStarFree (piece2 p.2.1) := by
    cases p.2.1 with
    | none => exact Language.isStarFree_one
    | some y => exact hΦ_SF (ihS hTlt hTAp g y)
  have hp3 : Language.IsStarFree (piece3 p.2.2) := by
    cases p.2.2 with | none => exact Language.isStarFree_one | some r => exact hrunSF r
  exact (hp1.mul hp2).mul hp3

private theorem fiber_isStarFree_aux (nS : ℕ) :
    ∀ (nA : ℕ) {A : Type u} [Fintype A] {S : Type u} [Semigroup S] [Fintype S],
      Fintype.card S = nS → Fintype.card A = nA →
      Semigroup.IsAperiodic S → ∀ (h : A → S) (m : S),
        Language.IsStarFree ({w : List A | evalList h w = some m} : Language A) := by
  induction nS using Nat.strong_induction_on with
  | ind nS ihS =>
    intro nA
    induction nA using Nat.strong_induction_on with
    | ind nA ihA =>
      intro A _ S _ _ hcardS hcardA hAp h m
      classical
      by_cases hne : Nonempty A
      · obtain ⟨a⟩ := hne
        have hBcard : Fintype.card {x : A // x ≠ a} < nA := by
          rw [← hcardA]; exact Fintype.card_subtype_lt (not_not.mpr rfl)
        have ihB : ∀ (t : S), Language.IsStarFree ({w : List {x : A // x ≠ a} |
            evalList (h ∘ Subtype.val) w = some t} : Language {x : A // x ≠ a}) :=
          fun t => ihA _ hBcard hcardS rfl hAp (h ∘ Subtype.val) t
        have ihS' : ∀ {C : Type u} [Finite C] {T : Type u} [Semigroup T] [Fintype T],
            Fintype.card T < Fintype.card S → Semigroup.IsAperiodic T →
            ∀ (g : C → T) (t : T),
              Language.IsStarFree ({w : List C | evalList g w = some t} : Language C) := by
          intro C _ T _ _ hlt hTAp g t
          let _ : Fintype C := Fintype.ofFinite C
          exact ihS _ (hcardS ▸ hlt) (Fintype.card C) rfl rfl hTAp g t
        by_cases hl : ∃ x : S, h a * x ≠ x
        · exact fiber_isStarFree_of_left_ne hAp h a hl ihS' ihB m
        · push Not at hl
          by_cases hr : ∃ x : S, x * h a ≠ x
          · let _ : Fintype Sᵐᵒᵖ := Fintype.ofEquiv S MulOpposite.opEquiv
            have hApOp : Semigroup.IsAperiodic Sᵐᵒᵖ :=
              Semigroup.isAperiodic_mulOpposite_iff.mpr hAp
            have hcardOp : Fintype.card Sᵐᵒᵖ = Fintype.card S :=
              Fintype.card_congr MulOpposite.opEquiv.symm
            have ihSOp : ∀ {C : Type u} [Finite C] {T : Type u} [Semigroup T] [Fintype T],
                Fintype.card T < Fintype.card Sᵐᵒᵖ → Semigroup.IsAperiodic T →
                ∀ (g : C → T) (t : T),
                  Language.IsStarFree ({w : List C | evalList g w = some t} : Language C) :=
              fun hlt hTAp g t => ihS' (hcardOp ▸ hlt) hTAp g t
            have ihBOp : ∀ (t : Sᵐᵒᵖ), Language.IsStarFree ({w : List {x : A // x ≠ a} |
                evalList ((fun x => MulOpposite.op (h x)) ∘ Subtype.val) w = some t} :
                  Language {x : A // x ≠ a}) :=
              fun t => ihA _ hBcard (hcardOp.trans hcardS) rfl hApOp _ t
            have hlOp : ∃ x : Sᵐᵒᵖ, MulOpposite.op (h a) * x ≠ x := by
              obtain ⟨x, hx⟩ := hr
              exact ⟨MulOpposite.op x, fun heq => hx (MulOpposite.op_injective heq)⟩
            have hOpSF := fiber_isStarFree_of_left_ne hApOp (fun x => MulOpposite.op (h x))
              a hlOp ihSOp ihBOp (MulOpposite.op m)
            have hEq : ({w : List A | evalList h w = some m} : Language A) =
                {w : List A | w.reverse ∈ ({u : List A |
                  evalList (fun x => MulOpposite.op (h x)) u = some (MulOpposite.op m)} :
                    Language A)} := by
              ext w
              simp only [Set.mem_ofPred_eq, evalList_reverse_op]
              cases evalList h w with
              | none => simp
              | some y => simp [MulOpposite.op_inj]
            rw [hEq]; exact isStarFree_reverse hOpSF
          · push Not at hr
            let L1 : Language A :=
              if m = h a then ({w : List A | ∀ x ∈ w, x = a} : Language A) \ (1 : Language A)
              else (0 : Language A)
            let L2 : Language A :=
              {w : List A | eraseChar a w ∈
                ({u : List {x : A // x ≠ a} | evalList (h ∘ Subtype.val) u = some m} :
                  Language {x : A // x ≠ a})}
            have hEq : ({w : List A | evalList h w = some m} : Language A) = L1 + L2 := by
              ext w
              change evalList h w = some m ↔ w ∈ L1 + L2
              rw [Language.mem_add]
              by_cases hnil : eraseChar a w = []
              · have hall := (eraseChar_eq_nil_iff a w).mp hnil
                have hR : w ∉ L2 := by
                  change evalList (h ∘ Subtype.val) (eraseChar a w) ≠ some m
                  rw [hnil]; simp [evalList]
                simp only [hR, or_false]
                cases w with
                | nil =>
                  simp only [evalList, reduceCtorEq, false_iff, L1]
                  split_ifs
                  · intro hmem; exact hmem.2 ((Language.mem_one []).mpr rfl)
                  · exact Set.notMem_empty _
                | cons x xs =>
                  have hrep : x :: xs = List.replicate (xs.length + 1) a :=
                    List.eq_replicate_iff.mpr ⟨rfl, hall⟩
                  have hev : evalList h (x :: xs) = some (h a) := by
                    rw [hrep, evalList_replicate]
                    congr 1; exact Semigroup.IsIdempotentElem.ppow_eq (hl (h a)) _
                  rw [hev]
                  dsimp [L1]
                  split_ifs with hm
                  · subst hm
                    simp only [true_iff]
                    exact ⟨hall, fun h1 =>
                      List.cons_ne_nil _ _ ((Language.mem_one (x :: xs)).mp h1)⟩
                  · simp only [Option.some.injEq]
                    exact ⟨fun h => absurd h.symm hm, fun h => absurd h (Set.notMem_empty _)⟩
              · have h1 : evalList h w = evalList (h ∘ Subtype.val) (eraseChar a w) :=
                  evalList_eraseChar_of_id h a hl hr w hnil
                have hnotall : ¬ ∀ x ∈ w, x = a :=
                  fun h0 => hnil ((eraseChar_eq_nil_iff a w).mpr h0)
                have hL1 : w ∉ L1 := by
                  dsimp [L1]; split_ifs with hm
                  · exact fun hmem => hnotall hmem.1
                  · exact Set.notMem_empty _
                simp only [hL1, false_or, L2, h1]
                exact Iff.rfl
            rw [hEq]
            refine Language.IsStarFree.add ?_ (isStarFree_preimage_eraseChar a (ihB m))
            dsimp [L1]; split_ifs
            · exact (isStarFree_all_eq a).sdiff Language.isStarFree_one
            · exact Language.isStarFree_zero
      · have hEq : ({w : List A | evalList h w = some m} : Language A) = (0 : Language A) := by
          ext w; cases w with
          | nil =>
            simp only [Set.mem_ofPred_eq, evalList, reduceCtorEq, false_iff]
            exact Set.notMem_empty _
          | cons x _ => exact absurd ⟨x⟩ hne
        rw [hEq]; exact Language.isStarFree_zero

/-- **Schützenberger's Theorem (backward direction)**: every language over a finite alphabet
recognized by a finite aperiodic monoid is star-free. -/
theorem isStarFree_of_aperiodicMonoidRecognizable {α : Type u} [Finite α] {L : Language α}
    (hL : AperiodicMonoidRecognizable L) : Language.IsStarFree L := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  obtain ⟨M, _, _, hAp, h, F, hnil, hmul, rfl⟩ := (aperiodicMonoidRecognizable_def L).mp hL
  let _ : Fintype M := Fintype.ofFinite M
  have heval : ∀ w : List α, w ≠ [] → evalList (fun a => h [a]) w = some (h w) := by
    intro w; induction w with
    | nil => intro h0; exact absurd rfl h0
    | cons a w ih =>
      intro _; cases w with
      | nil => simp [evalList]
      | cons b w' =>
        rw [evalList, ih (List.cons_ne_nil _ _)]; exact congrArg some (hmul [a] (b :: w')).symm
  let Ffin : Finset M := Finset.univ.filter fun m => m ∈ F
  let Lnil : Language α := if (1 : M) ∈ F then (1 : Language α) else (0 : Language α)
  let Lpos : Language α :=
    ((⋃ m ∈ Ffin, ({w : List α | evalList (fun a => h [a]) w = some m} : Set (List α)) :
      Set (List α)) : Language α)
  have hEq : (h ⁻¹' F : Language α) = Lnil + Lpos := by
    ext w; change h w ∈ F ↔ w ∈ Lnil + Lpos; rw [Language.mem_add]
    have hpos_iff : w ∈ Lpos ↔ ∃ m ∈ F, evalList (fun a => h [a]) w = some m := by
      change (w ∈ ⋃ m ∈ Ffin, ({u : List α | evalList (fun a => h [a]) u =
        some m} : Set (List α))) ↔ _
      simp only [Set.mem_iUnion, exists_prop, Ffin, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq]
    rw [hpos_iff]
    cases w with
    | nil =>
      simp only [hnil, evalList, reduceCtorEq, and_false, exists_false, or_false, Lnil]
      split_ifs with h1
      · simp [h1, Language.mem_one]
      · exact ⟨fun h => absurd h h1, fun h => absurd h (Set.notMem_empty _)⟩
    | cons a w' =>
      rw [heval (a :: w') (List.cons_ne_nil _ _)]
      have hleft : a :: w' ∉ Lnil := by
        dsimp [Lnil]; split_ifs
        · simp [Language.mem_one]
        · exact Set.notMem_empty _
      simp [hleft]
  rw [hEq]
  have hnilSF : Language.IsStarFree Lnil := by
    dsimp [Lnil]; split_ifs <;> [exact Language.isStarFree_one; exact Language.isStarFree_zero]
  exact hnilSF.add (isStarFree_finset_biUnion Ffin _ fun m _ =>
    fiber_isStarFree_aux (Fintype.card M) (Fintype.card α) rfl rfl hAp (fun a => h [a]) m)

end PaperLib.Logic.KripkeJoyalGentzenBuchi
