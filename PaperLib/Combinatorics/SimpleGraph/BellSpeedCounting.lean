module

public import PaperLib.Combinatorics.SimpleGraph.HereditarySpeedCounting
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bell-Number Counting and Bounded-Component-Flip Upper Bounds

This module proves the exact bijection between labeled equivalence graphs on `Fin n` and set
partitions counted by `Nat.bell n`, the bounded-component-flip speed upper bound strictly below
`Nat.bell n`, hereditariness of the five base Bell-jump families, and the super-Bell speed lower
bound for the three chain families.

## Main results

* `PaperLib.SimpleGraph.card_isEquivalenceGraph_eq_bell`: labeled equivalence graphs on `Fin n` are
  counted exactly by `Nat.bell n`.
* `PaperLib.SimpleGraph.pow_le_factorial_mul_bell`: `m ^ n ≤ m ! * Nat.bell n`.
* `PaperLib.SimpleGraph.card_isEquivalenceGraph_bounded_pow_le`: bounded-component equivalence
  graphs satisfy `a_n(s) ^ s ≤ s ^ (s * n) * n ^ (n * (s - 1))`.
* `PaperLib.SimpleGraph.isBelowBellNumbers_of_bounded_component_flips`: bounded-color flips of
  graphs with bounded component sizes lie strictly below the Bell numbers.
* `PaperLib.SimpleGraph.isHereditary_bellJumpBaseFamily`,
  `PaperLib.SimpleGraph.isHereditary_complGraphFamily`,
  `PaperLib.SimpleGraph.speed_complGraphFamily`: hereditariness and complement symmetry.
* `PaperLib.SimpleGraph.not_isBelowBellNumbers_chainFamily`: none of the three chain families lies
  below the Bell numbers.

## References

* J. Balogh, B. Bollobás, and D. Weinreich, "A Jump to the Bell Number for Hereditary Graph
  Properties", *J. Combin. Theory Ser. B* **95**:1 (2005), 29–48,
  `doi:10.1016/j.jctb.2005.02.005`.
* A. Atminas, A. Collins, J. Foniok, and V. V. Lozin, "Deciding the Bell Number for Hereditary
  Graph Properties", *SIAM J. Discrete Math.* **30**:1 (2016), 322–338,
  `doi:10.1137/15M1009992`.
-/

public section

namespace PaperLib.SimpleGraph

open Finset
open scoped BigOperators Nat

/-! ### 3. Bell-Number Equivalence-Graph Bijection and Bounded-Block Upper Bound -/

/-- Exact count of equivalence graphs on `Fin n` equals the `n`-th Bell number `Nat.bell n`. -/
theorem card_isEquivalenceGraph_eq_bell :
    ∀ n : ℕ, Nat.card {G : SimpleGraph (Fin n) // IsEquivalenceGraph G} = Nat.bell n := by
  classical
  intro n
  rw [Nat.card_eq_fintype_card]
  revert n
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      have hsub : Subsingleton {G : SimpleGraph (Fin 0) // IsEquivalenceGraph G} :=
        ⟨fun a b ↦ Subtype.ext (by ext i; exact i.elim0)⟩
      have : Unique {G : SimpleGraph (Fin 0) // IsEquivalenceGraph G} :=
        uniqueOfSubsingleton ⟨⊥, isEquivalenceGraph_bot⟩
      rw [Nat.bell_zero]
      exact Fintype.card_unique
    | succ n =>
      let E (m : ℕ) := {G : SimpleGraph (Fin m) // IsEquivalenceGraph G}
      let nbrLast (G : E (n + 1)) : Finset (Fin n) :=
        Finset.univ.filter fun i : Fin n ↦ G.1.Adj i.castSucc (Fin.last n)
      -- Bijection `E (n + 1) ≃ Σ S : Finset (Fin n), E (n - S.card)`
      have hfib : ∀ S : Finset (Fin n),
          (Finset.univ.filter fun G : E (n + 1) ↦ nbrLast G = S).card = Nat.bell (n - S.card) := by
        intro S
        let Sc : Finset (Fin n) := Finset.univ \ S
        have hSc_card : Sc.card = n - S.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
            Fintype.card_fin]
        let eSc : Fin (n - S.card) ≃ Sc := (Fintype.equivFinOfCardEq (by simp [hSc_card])).symm
        let restrict (G : E (n + 1)) : E (n - S.card) :=
          ⟨{ Adj := fun a b ↦ G.1.Adj (eSc a).1.castSucc (eSc b).1.castSucc
             symm := ⟨fun _ _ h ↦ h.symm⟩
             loopless := ⟨fun a h ↦ G.1.loopless.irrefl _ h⟩ },
           fun a b c hab hbc hac ↦
             G.2 hab hbc
               (Fin.castSucc_injective n |>.ne (Subtype.val_injective.ne (eSc.injective.ne hac)))⟩
        have hbij : (Finset.univ.filter fun G : E (n + 1) ↦ nbrLast G = S).card =
            Fintype.card (E (n - S.card)) := by
          rw [← Finset.card_univ]
          refine Finset.card_bij (fun G _ ↦ restrict G) (fun _ _ ↦ Finset.mem_univ _)
            (fun G₁ hG₁ G₂ hG₂ hreq ↦ ?_) (fun H _ ↦ ?_)
          · have hS1 : nbrLast G₁ = S := (Finset.mem_filter.mp hG₁).2
            have hS2 : nbrLast G₂ = S := (Finset.mem_filter.mp hG₂).2
            have hlast : ∀ (G : E (n + 1)), nbrLast G = S → ∀ u v : Fin (n + 1),
                u ≠ v → (G.1.Adj u v ↔
                  (u = Fin.last n ∧ ∃ i ∈ S, v = i.castSucc) ∨
                  (v = Fin.last n ∧ ∃ i ∈ S, u = i.castSucc) ∨
                  (∃ i ∈ S, ∃ j ∈ S, u = i.castSucc ∧ v = j.castSucc) ∨
                  (∃ a b : Fin (n - S.card), u = (eSc a).1.castSucc ∧ v = (eSc b).1.castSucc ∧
                    (restrict G).1.Adj a b)) := by
              intro G hGS u v
              have hmemS : ∀ i : Fin n, i ∈ S ↔ G.1.Adj i.castSucc (Fin.last n) := fun i ↦ by
                rw [← hGS]; simp [nbrLast]
              refine Fin.lastCases ?_ (fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) v) u
              · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j _ ↦ ?_) v
                rw [G.1.adj_comm, ← hmemS j]
                constructor
                · intro hj; exact Or.inl ⟨rfl, j, hj, rfl⟩
                · rintro (⟨_, j', hj', heq⟩ | ⟨h0, _⟩ | ⟨_, _, _, _, h0, _⟩ | ⟨_, _, h0, _, _⟩)
                  · exact (Fin.castSucc_injective n heq) ▸ hj'
                  · exact (Fin.castSucc_ne_last j h0).elim
                  · exact (Fin.castSucc_ne_last _ h0.symm).elim
                  · exact (Fin.castSucc_ne_last _ h0.symm).elim
              · intro _
                rw [← hmemS i]
                constructor
                · intro hi; exact Or.inr (Or.inl ⟨rfl, i, hi, rfl⟩)
                · rintro (⟨h0, _⟩ | ⟨_, i', hi', heq⟩ | ⟨_, _, _, _, _, h0⟩ | ⟨_, _, _, h0, _⟩)
                  · exact (Fin.castSucc_ne_last i h0).elim
                  · exact (Fin.castSucc_injective n heq) ▸ hi'
                  · exact (Fin.castSucc_ne_last _ h0.symm).elim
                  · exact (Fin.castSucc_ne_last _ h0.symm).elim
              · intro huv
                have hij : i ≠ j := fun h ↦ huv (by rw [h])
                by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S
                · have hadj : G.1.Adj i.castSucc j.castSucc :=
                    G.2 ((hmemS i).mp hiS) ((hmemS j).mp hjS).symm huv
                  simp only [hadj, true_iff]
                  exact Or.inr (Or.inr (Or.inl ⟨i, hiS, j, hjS, rfl, rfl⟩))
                · have hnadj : ¬G.1.Adj i.castSucc j.castSucc := fun h ↦
                    hjS ((hmemS j).mpr (G.2 h.symm ((hmemS i).mp hiS) (Fin.castSucc_ne_last j)))
                  simp only [hnadj, false_iff]
                  rintro (⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, j', hj', _, heq⟩ | ⟨a, _, heq, _⟩)
                  · exact Fin.castSucc_ne_last i h0
                  · exact Fin.castSucc_ne_last j h0
                  · exact hjS ((Fin.castSucc_injective n heq) ▸ hj')
                  · exact (Finset.mem_sdiff.mp (eSc a).2).2 ((Fin.castSucc_injective n heq) ▸ hiS)
                · have hnadj : ¬G.1.Adj i.castSucc j.castSucc := fun h ↦
                    hiS ((hmemS i).mpr (G.2 h ((hmemS j).mp hjS) (Fin.castSucc_ne_last i)))
                  simp only [hnadj, false_iff]
                  rintro (⟨h0, _⟩ | ⟨h0, _⟩ | ⟨i', hi', _, _, heq, _⟩ | ⟨_, b, _, heq, _⟩)
                  · exact Fin.castSucc_ne_last i h0
                  · exact Fin.castSucc_ne_last j h0
                  · exact hiS ((Fin.castSucc_injective n heq) ▸ hi')
                  · exact (Finset.mem_sdiff.mp (eSc b).2).2 ((Fin.castSucc_injective n heq) ▸ hjS)
                · let a := eSc.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiS⟩⟩
                  let b := eSc.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjS⟩⟩
                  have ha : (eSc a).1 = i := congrArg Subtype.val (eSc.apply_symm_apply _)
                  have hb : (eSc b).1 = j := congrArg Subtype.val (eSc.apply_symm_apply _)
                  constructor
                  · intro h; exact Or.inr (Or.inr (Or.inr ⟨a, b, by rw [ha], by rw [hb],
                    by simpa [restrict, ha, hb] using h⟩))
                  · rintro (⟨h0, _⟩ | ⟨h0, _⟩ | ⟨i', hi', _, _, heq, _⟩ | ⟨a', b', ha', hb', hr⟩)
                    · exact (Fin.castSucc_ne_last i h0).elim
                    · exact (Fin.castSucc_ne_last j h0).elim
                    · exact (hiS ((Fin.castSucc_injective n heq) ▸ hi')).elim
                    · rw [ha', hb']; exact hr
            apply Subtype.ext; ext u v
            by_cases huv : u = v
            · subst huv; simp
            · rw [hlast G₁ hS1 u v huv, hlast G₂ hS2 u v huv, hreq]
          · -- Surjectivity: build `G : E (n + 1)` from `H : E (n - S.card)`
            let toG : SimpleGraph (Fin (n + 1)) :=
              { Adj := fun u v ↦ u ≠ v ∧
                  ((u = Fin.last n ∧ ∃ i ∈ S, v = i.castSucc) ∨
                   (v = Fin.last n ∧ ∃ i ∈ S, u = i.castSucc) ∨
                   (∃ i ∈ S, ∃ j ∈ S, u = i.castSucc ∧ v = j.castSucc) ∨
                   (∃ a b : Fin (n - S.card), u = (eSc a).1.castSucc ∧ v = (eSc b).1.castSucc ∧
                     H.1.Adj a b))
                symm := ⟨fun u v ⟨hne, h⟩ ↦ ⟨hne.symm, by
                  rcases h with h1 | h2 | ⟨i, hi, j, hj, rfl, rfl⟩ | ⟨a, b, rfl, rfl, hab⟩
                  · exact Or.inr (Or.inl h1)
                  · exact Or.inl h2
                  · exact Or.inr (Or.inr (Or.inl ⟨j, hj, i, hi, rfl, rfl⟩))
                  · exact Or.inr (Or.inr (Or.inr ⟨b, a, rfl, rfl, hab.symm⟩))⟩⟩
                loopless := ⟨fun u ⟨h, _⟩ ↦ h rfl⟩ }
            have hEqG : IsEquivalenceGraph toG := by
              intro u v w ⟨_, huv⟩ ⟨_, hvw⟩ huw
              refine ⟨huw, ?_⟩
              have hdisjS : ∀ (i : Fin n) (a : Fin (n - S.card)), i ∈ S →
                i.castSucc ≠ (eSc a).1.castSucc :=
                fun i a hi heq ↦ (Finset.mem_sdiff.mp (eSc a).2).2
                  (Fin.castSucc_injective n heq ▸ hi)
              rcases huv with ⟨rfl, i, hi, rfl⟩ | ⟨rfl, i, hi, rfl⟩ | ⟨i, hi, j, hj, rfl, rfl⟩ | ⟨a,
                b, rfl, rfl, hab⟩ <;>
                rcases hvw with ⟨h0, k, hk, rfl⟩ | ⟨rfl, k, hk, h0⟩ | ⟨k, hk, l, hl, h0, rfl⟩ | ⟨c,
                  d, h0, rfl, hcd⟩
              all_goals first
                | exact (Fin.castSucc_ne_last _ h0).elim
                | exact (Fin.castSucc_ne_last _ h0.symm).elim
                | exact (huw rfl).elim
                | exact (hdisjS _ _ (by assumption) h0).elim
                | exact (hdisjS _ _ (by assumption) h0.symm).elim
                | exact Or.inl ⟨rfl, _, by assumption, rfl⟩
                | exact Or.inr (Or.inl ⟨rfl, _, by assumption, rfl⟩)
                | exact Or.inr (Or.inr (Or.inl ⟨_, by assumption, _, by assumption, rfl, rfl⟩))
                | (have hbc : b = c := eSc.injective (Subtype.ext (Fin.castSucc_injective n h0))
                   subst hbc
                   have had : a ≠ d := fun h ↦ huw (by rw [h])
                   exact Or.inr (Or.inr (Or.inr ⟨a, d, rfl, rfl, H.2 hab hcd had⟩)))
            refine ⟨⟨toG, hEqG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · ext i
              rw [show (i ∈ nbrLast ⟨toG, hEqG⟩) ↔ toG.Adj i.castSucc (Fin.last n) by
                simp [nbrLast]]
              constructor
              · rintro ⟨_, h⟩
                rcases h with ⟨h0, _⟩ | ⟨_, j, hj, heq⟩ | ⟨_, _, _, _, _, h0⟩ | ⟨_, _, _, h0, _⟩
                · exact (Fin.castSucc_ne_last i h0).elim
                · exact (Fin.castSucc_injective n heq) ▸ hj
                · exact (Fin.castSucc_ne_last _ h0.symm).elim
                · exact (Fin.castSucc_ne_last _ h0.symm).elim
              · intro hi
                exact ⟨Fin.castSucc_ne_last i, Or.inr (Or.inl ⟨rfl, i, hi, rfl⟩)⟩
            · apply Subtype.ext; ext a b
              change toG.Adj (eSc a).1.castSucc (eSc b).1.castSucc ↔ H.1.Adj a b
              constructor
              · rintro ⟨_, h⟩
                rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨i, hi, _, _, heq, _⟩ | ⟨a', b', ha', hb', hab⟩
                · exact (Fin.castSucc_ne_last _ h0).elim
                · exact (Fin.castSucc_ne_last _ h0).elim
                · exact ((Finset.mem_sdiff.mp (eSc a).2).2 (Fin.castSucc_injective n heq ▸ hi)).elim
                · have ha : a = a' := eSc.injective (Subtype.ext (Fin.castSucc_injective n ha'))
                  have hb : b = b' := eSc.injective (Subtype.ext (Fin.castSucc_injective n hb'))
                  rwa [ha, hb]
              · intro hab
                exact ⟨Fin.castSucc_injective n |>.ne
                  (Subtype.val_injective.ne (eSc.injective.ne hab.ne)),
                  Or.inr (Or.inr (Or.inr ⟨a, b, rfl, rfl, hab⟩))⟩
        rw [hbij, ih (n - S.card) (by omega)]
      have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (E (n + 1))))
        (t := (Finset.univ : Finset (Finset (Fin n)))) (f := nbrLast) (fun _ _ ↦ Finset.mem_univ _)
      rw [Finset.card_univ] at hsum
      rw [hsum, Nat.bell_succ, ← Nat.range_succ_eq_Iic]
      have hgroup : (∑ S : Finset (Fin n), (Finset.univ.filter fun G : E (n + 1) ↦ nbrLast G =
        S).card) =
          ∑ k ∈ Finset.range (n + 1), ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            Nat.bell (n - k) := by
        rw [Finset.sum_congr rfl fun S _ ↦ hfib S]
        have huniv : (Finset.univ : Finset (Finset (Fin n))) =
            (Finset.range (n + 1)).biUnion
              (fun k ↦ (Finset.univ : Finset (Fin n)).powersetCard k) := by
          ext S; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range,
            Finset.mem_powersetCard, Finset.subset_univ, true_and, true_iff]
          exact ⟨S.card, Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (by simp)), rfl⟩
        conv_lhs => rw [huniv]
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun S hS ↦ ?_
          rw [(Finset.mem_powersetCard.mp hS).2]
        · intro k₁ _ k₂ _ hne
          exact Finset.disjoint_left.mpr fun S h1 h2 ↦
            hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
      rw [hgroup]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]

/-- Elementary lower bound on Bell numbers: `m ^ n ≤ m ! * Nat.bell n` for all `m, n : ℕ`. -/
theorem pow_le_factorial_mul_bell (m n : ℕ) : m ^ n ≤ m ! * Nat.bell n := by
  classical
  let E := {G : SimpleGraph (Fin n) // IsEquivalenceGraph G}
  let toEq (f : Fin n → Fin m) : E :=
    ⟨{ Adj := fun u v ↦ u ≠ v ∧ f u = f v
       symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
       loopless := ⟨fun _ h ↦ h.1 rfl⟩ },
     fun _ _ _ h1 h2 hne ↦ ⟨hne, h1.2.trans h2.2⟩⟩
  have hfib : ∀ G : E, (Finset.univ.filter fun f : Fin n → Fin m ↦ toEq f = G).card ≤ m ! := by
    intro G
    let rep (v : Fin n) : Fin n :=
      (Finset.univ.filter fun w : Fin n ↦ w = v ∨ G.1.Adj v w).min'
        ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
    let reps : Finset (Fin n) := Finset.univ.image rep
    have hrep_eq : ∀ u v : Fin n, rep u = rep v ↔ u = v ∨ G.1.Adj u v := by
      intro u v
      have hset : ∀ a b : Fin n, a = b ∨ G.1.Adj a b →
          (Finset.univ.filter fun w : Fin n ↦ w = a ∨ G.1.Adj a w) =
          (Finset.univ.filter fun w : Fin n ↦ w = b ∨ G.1.Adj b w) := by
        intro a b hab; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hab with rfl | hab
        · rfl
        · constructor
          · rintro (rfl | haw)
            · exact Or.inr hab.symm
            · by_cases hwb : w = b
              · exact Or.inl hwb
              · exact Or.inr (G.2 hab.symm haw (Ne.symm hwb))
          · rintro (rfl | hbw)
            · exact Or.inr hab
            · by_cases hwa : w = a
              · exact Or.inl hwa
              · exact Or.inr (G.2 hab hbw (Ne.symm hwa))
      constructor
      · intro heq
        have hmem : rep u ∈ Finset.univ.filter fun w : Fin n ↦ w = u ∨ G.1.Adj u w :=
          Finset.min'_mem _ _
        have hmem2 : rep u ∈ Finset.univ.filter fun w : Fin n ↦ w = v ∨ G.1.Adj v w := by
          rw [heq]; exact Finset.min'_mem _ _
        rcases (Finset.mem_filter.mp hmem).2 with h1 | h1 <;>
          rcases (Finset.mem_filter.mp hmem2).2 with h2 | h2
        · exact Or.inl (h1.symm.trans h2)
        · exact Or.inr (h1 ▸ h2.symm)
        · exact Or.inr (h2 ▸ h1)
        · by_cases huv : u = v
          · exact Or.inl huv
          · exact Or.inr (G.2 h1 h2.symm huv)
      · intro h; dsimp only [rep]; congr 1; exact hset u v h
    by_cases hcard_le : reps.card ≤ m
    · -- Inject fiber into `reps ↪ Fin m`, whose cardinality is `m! / (m - reps.card)! ≤ m!`
      let fib := Finset.univ.filter fun f : Fin n → Fin m ↦ toEq f = G
      let toEmb : {f : Fin n → Fin m // f ∈ fib} → (reps ↪ Fin m) := fun ⟨f, hf⟩ ↦
        have hGeq : toEq f = G := (Finset.mem_filter.mp hf).2
        { toFun := fun r ↦ f r.1
          inj' := fun r₁ r₂ heq ↦ by
            apply Subtype.ext
            by_contra hne
            have hadj : G.1.Adj r₁.1 r₂.1 := by
              rw [← hGeq]; exact ⟨hne, heq⟩
            obtain ⟨u₁, _, hu₁⟩ := Finset.mem_image.mp r₁.2
            obtain ⟨u₂, _, hu₂⟩ := Finset.mem_image.mp r₂.2
            have h1 : rep r₁.1 = r₁.1 := by
              have hmem : rep u₁ ∈ Finset.univ.filter fun w : Fin n ↦ w = u₁ ∨ G.1.Adj u₁ w :=
                Finset.min'_mem _ _
              rw [hu₁] at hmem
              have hdisj : r₁.1 = u₁ ∨ G.1.Adj u₁ r₁.1 := (Finset.mem_filter.mp hmem).2
              exact ((hrep_eq r₁.1 u₁).mpr (hdisj.imp id fun h ↦ h.symm)).trans hu₁
            have h2 : rep r₂.1 = r₂.1 := by
              have hmem : rep u₂ ∈ Finset.univ.filter fun w : Fin n ↦ w = u₂ ∨ G.1.Adj u₂ w :=
                Finset.min'_mem _ _
              rw [hu₂] at hmem
              have hdisj : r₂.1 = u₂ ∨ G.1.Adj u₂ r₂.1 := (Finset.mem_filter.mp hmem).2
              exact ((hrep_eq r₂.1 u₂).mpr (hdisj.imp id fun h ↦ h.symm)).trans hu₂
            exact hne (h1.symm.trans (((hrep_eq r₁.1 r₂.1).mpr (Or.inr hadj)).trans h2)) }
      have hinj : Function.Injective toEmb := by
        rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq
        apply Subtype.ext; funext v
        have h1 : toEq f₁ = G := (Finset.mem_filter.mp hf₁).2
        have h2 : toEq f₂ = G := (Finset.mem_filter.mp hf₂).2
        have hmemv : rep v ∈ Finset.univ.filter fun w : Fin n ↦ w = v ∨ G.1.Adj v w :=
          Finset.min'_mem _ _
        have hrv : rep v = v ∨ G.1.Adj v (rep v) := (Finset.mem_filter.mp hmemv).2
        have hf1v : f₁ v = f₁ (rep v) := by
          rcases hrv with h | h
          · rw [h]
          · rw [← h1] at h; exact h.2
        have hf2v : f₂ v = f₂ (rep v) := by
          rcases hrv with h | h
          · rw [h]
          · rw [← h2] at h; exact h.2
        dsimp only
        rw [hf1v, hf2v]
        exact congrArg (fun e : reps ↪ Fin m ↦ e ⟨rep v,
          Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩) heq
      have hcard := Fintype.card_le_of_injective toEmb hinj
      rw [Fintype.card_coe, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin] at hcard
      have hdf : m.descFactorial reps.card ≤ m ! := by
        rw [Nat.descFactorial_eq_div hcard_le]
        exact Nat.div_le_self _ _
      exact hcard.trans hdf
    · -- Impossible for any `f` to induce `G` when `m < reps.card`
      have hemp : (Finset.univ.filter fun f : Fin n → Fin m ↦ toEq f = G) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun f hf ↦ by
          have hGeq : toEq f = G := (Finset.mem_filter.mp hf).2
          have hinj : Set.InjOn f (reps : Set (Fin n)) := fun r₁ hr₁ r₂ hr₂ heq ↦ by
            by_contra hne
            have hadj : G.1.Adj r₁ r₂ := by rw [← hGeq]; exact ⟨hne, heq⟩
            obtain ⟨u₁, _, hu₁⟩ := Finset.mem_image.mp hr₁
            obtain ⟨u₂, _, hu₂⟩ := Finset.mem_image.mp hr₂
            have h1 : rep r₁ = r₁ := by
              have hmem : rep u₁ ∈ Finset.univ.filter fun w : Fin n ↦ w = u₁ ∨ G.1.Adj u₁ w :=
                Finset.min'_mem _ _
              rw [hu₁] at hmem
              have hdisj : r₁ = u₁ ∨ G.1.Adj u₁ r₁ := (Finset.mem_filter.mp hmem).2
              exact ((hrep_eq r₁ u₁).mpr (hdisj.imp id fun h ↦ h.symm)).trans hu₁
            have h2 : rep r₂ = r₂ := by
              have hmem : rep u₂ ∈ Finset.univ.filter fun w : Fin n ↦ w = u₂ ∨ G.1.Adj u₂ w :=
                Finset.min'_mem _ _
              rw [hu₂] at hmem
              have hdisj : r₂ = u₂ ∨ G.1.Adj u₂ r₂ := (Finset.mem_filter.mp hmem).2
              exact ((hrep_eq r₂ u₂).mpr (hdisj.imp id fun h ↦ h.symm)).trans hu₂
            exact hne (h1.symm.trans (((hrep_eq r₁ r₂).mpr (Or.inr hadj)).trans h2))
          have hcard := Finset.card_image_of_injOn hinj
          have hle : (reps.image f).card ≤ m := (Finset.card_le_univ _).trans_eq (by simp)
          omega
      simp [hemp]
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n → Fin m)))
    (t := (Finset.univ : Finset E)) (f := toEq) (fun _ _ ↦ Finset.mem_univ _)
  calc m ^ n = (Finset.univ : Finset (Fin n → Fin m)).card := by simp
    _ = ∑ G : E, (Finset.univ.filter fun f ↦ toEq f = G).card := hsum
    _ ≤ ∑ _G : E, m ! := Finset.sum_le_sum fun G _ ↦ hfib G
    _ = Fintype.card E * m ! := by simp
    _ = m ! * Nat.bell n := by
        rw [← Nat.card_eq_fintype_card, card_isEquivalenceGraph_eq_bell n, mul_comm]

/-- Pure-`ℕ` upper bound on the number of equivalence graphs on `Fin n` with every clique of size at
most `s` (`s ≥ 1`): `a_n ^ s ≤ s ^ (s * n) * n ^ (n * (s - 1))`. -/
theorem card_isEquivalenceGraph_bounded_pow_le (s : ℕ) (hs : 1 ≤ s) :
    ∀ n : ℕ, ({G : SimpleGraph (Fin n) |
      IsEquivalenceGraph G ∧
        ∀ v : Fin n, {w : Fin n | G.Adj v w}.ncard < s}).ncard ^ s ≤
      s ^ (s * n) * n ^ (n * (s - 1)) := by
  classical
  suffices hfin : ∀ n : ℕ, (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦
      IsEquivalenceGraph G ∧
        ∀ v : Fin n, (Finset.univ.filter fun w ↦ G.Adj v w).card < s).card ^ s ≤
      s ^ (s * n) * n ^ (n * (s - 1)) by
    intro n
    have hnc : ({G : SimpleGraph (Fin n) |
        IsEquivalenceGraph G ∧ ∀ v : Fin n, {w : Fin n | G.Adj v w}.ncard < s}).ncard =
        (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦
          IsEquivalenceGraph G ∧
            ∀ v : Fin n, (Finset.univ.filter fun w ↦ G.Adj v w).card < s).card := by
      rw [← Set.ncard_coe_finset]
      congr 1; ext G
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
      have hv : {w : Fin n | G.Adj v w} =
          ((Finset.univ.filter fun w ↦ G.Adj v w : Finset (Fin n)) : Set (Fin n)) := by
        ext w; simp
      rw [hv, Set.ncard_coe_finset]
    rw [hnc]; exact hfin n
  let a (m : ℕ) : ℕ := (Finset.univ.filter fun G : SimpleGraph (Fin m) ↦
    IsEquivalenceGraph G ∧ ∀ v : Fin m, (Finset.univ.filter fun w ↦ G.Adj v w).card < s).card
  change ∀ n, a n ^ s ≤ s ^ (s * n) * n ^ (n * (s - 1))
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      have ha0 : a 0 ≤ 1 := by
        have hsub : Subsingleton (SimpleGraph (Fin 0)) := ⟨fun G₁ G₂ ↦ by ext i; exact i.elim0⟩
        exact (Finset.card_le_univ _).trans (by simp)
      calc a 0 ^ s ≤ 1 ^ s := Nat.pow_le_pow_left ha0 s
        _ = 1 := one_pow s
        _ ≤ s ^ (s * 0) * 0 ^ (0 * (s - 1)) := by simp
    | succ n =>
      -- Bound `a (n + 1) ≤ ∑ k ∈ range (min (n + 1) s), choose n k * a (n - k)`
      let B (m : ℕ) := Finset.univ.filter fun G : SimpleGraph (Fin m) ↦
        IsEquivalenceGraph G ∧ ∀ v : Fin m, (Finset.univ.filter fun w ↦ G.Adj v w).card < s
      let nbrLast (G : SimpleGraph (Fin (n + 1))) : Finset (Fin n) :=
        Finset.univ.filter fun i : Fin n ↦ G.Adj i.castSucc (Fin.last n)
      have hfib : ∀ S : Finset (Fin n),
          ((B (n + 1)).filter fun G ↦ nbrLast G = S).card ≤ a (n - S.card) := by
        intro S
        let Sc : Finset (Fin n) := Finset.univ \ S
        have hSc_card : Sc.card = n - S.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
            Fintype.card_fin]
        let eSc : Fin (n - S.card) ≃ Sc := (Fintype.equivFinOfCardEq (by simp [hSc_card])).symm
        let rest (G : SimpleGraph (Fin (n + 1))) : SimpleGraph (Fin (n - S.card)) :=
          { Adj := fun x y ↦ G.Adj (eSc x).1.castSucc (eSc y).1.castSucc
            symm := ⟨fun _ _ h ↦ h.symm⟩
            loopless := ⟨fun x h ↦ G.loopless.irrefl _ h⟩ }
        refine Finset.card_le_card_of_injOn rest (fun G hG ↦ ?_) (fun G₁ hG₁ G₂ hG₂ hreq ↦ ?_)
        · have ⟨hEq, hdeg⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hG).1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun x y z h1 h2 hxz ↦ hEq h1 h2
              (Fin.castSucc_injective n |>.ne (Subtype.val_injective.ne (eSc.injective.ne hxz))),
            fun x ↦ lt_of_le_of_lt ?_ (hdeg (eSc x).1.castSucc)⟩
          exact Finset.card_le_card_of_injOn (fun y ↦ (eSc y).1.castSucc)
            (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
            (fun _ _ _ _ h ↦ eSc.injective (Subtype.ext (Fin.castSucc_injective n h)))
        · have hEq1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hG₁).1).2.1
          have hEq2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hG₂).1).2.1
          have hS1 : nbrLast G₁ = S := (Finset.mem_filter.mp hG₁).2
          have hS2 : nbrLast G₂ = S := (Finset.mem_filter.mp hG₂).2
          ext u v
          by_cases huv : u = v
          · subst huv; simp
          · have hmemS : ∀ (G : SimpleGraph (Fin (n + 1))), nbrLast G = S →
                ∀ i : Fin n, i ∈ S ↔ G.Adj i.castSucc (Fin.last n) := fun G hGS i ↦ by
              rw [← hGS]; simp [nbrLast]
            revert huv
            refine Fin.lastCases ?_ (fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) v) u
            · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j _ ↦ ?_) v
              rw [G₁.adj_comm, G₂.adj_comm, ← hmemS G₁ hS1 j, ← hmemS G₂ hS2 j]
            · intro _
              rw [← hmemS G₁ hS1 i, ← hmemS G₂ hS2 i]
            · intro huv
              by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S
              · exact iff_of_true
                  (hEq1 ((hmemS G₁ hS1 i).mp hiS) ((hmemS G₁ hS1 j).mp hjS).symm huv)
                  (hEq2 ((hmemS G₂ hS2 i).mp hiS) ((hmemS G₂ hS2 j).mp hjS).symm huv)
              · exact iff_of_false
                  (fun h ↦ hjS ((hmemS G₁ hS1 j).mpr
                    (hEq1 h.symm ((hmemS G₁ hS1 i).mp hiS) (Fin.castSucc_ne_last j))))
                  (fun h ↦ hjS ((hmemS G₂ hS2 j).mpr
                    (hEq2 h.symm ((hmemS G₂ hS2 i).mp hiS) (Fin.castSucc_ne_last j))))
              · exact iff_of_false
                  (fun h ↦ hiS ((hmemS G₁ hS1 i).mpr
                    (hEq1 h ((hmemS G₁ hS1 j).mp hjS) (Fin.castSucc_ne_last i))))
                  (fun h ↦ hiS ((hmemS G₂ hS2 i).mpr
                    (hEq2 h ((hmemS G₂ hS2 j).mp hjS) (Fin.castSucc_ne_last i))))
              · let x := eSc.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiS⟩⟩
                let y := eSc.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjS⟩⟩
                have hx : (eSc x).1 = i := congrArg Subtype.val (eSc.apply_symm_apply _)
                have hy : (eSc y).1 = j := congrArg Subtype.val (eSc.apply_symm_apply _)
                have hadj := congrArg (fun H : SimpleGraph (Fin (n - S.card)) ↦ H.Adj x y) hreq
                simpa [rest, hx, hy] using eq_iff_iff.mp hadj
      have hrec : a (n + 1) ≤ ∑ k ∈ Finset.range (min (n + 1) s), Nat.choose n k * a (n - k) := by
        let T := (Finset.univ : Finset (Finset (Fin n))).filter fun S ↦ S.card < s
        have hmap : ∀ G ∈ B (n + 1), nbrLast G ∈ T := fun G hG ↦ by
          have hdeg := (Finset.mem_filter.mp hG).2.2 (Fin.last n)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt ?_ hdeg⟩
          exact Finset.card_le_card_of_injOn Fin.castSucc
            (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.symm⟩)
            (fun _ _ _ _ h ↦ Fin.castSucc_injective n h)
        have hsum := Finset.card_eq_sum_card_fiberwise (s := B (n + 1)) (t := T) (f := nbrLast) hmap
        have hle1 : a (n + 1) ≤ ∑ S ∈ T, a (n - S.card) :=
          hsum.le.trans (Finset.sum_le_sum fun S _ ↦ hfib S)
        have hT_eq : T = (Finset.range (min (n + 1) s)).biUnion
            (fun k ↦ (Finset.univ : Finset (Fin n)).powersetCard k) := by
          ext S; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, lt_min_iff]
          exact ⟨fun h ↦ ⟨S.card, ⟨Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (by simp)),
            h⟩, rfl⟩,
            fun ⟨k, ⟨_, hks⟩, hk⟩ ↦ hk ▸ hks⟩
        rw [hT_eq, Finset.sum_biUnion] at hle1
        · refine hle1.trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
          have : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, a (n - S.card) =
              ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, a (n - k) :=
            Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]
          rw [this, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
        · intro k₁ _ k₂ _ hne
          exact Finset.disjoint_left.mpr fun S h1 h2 ↦
            hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
      -- Each term `choose n k * a (n - k)` satisfies `(term) ^ s ≤ s ^ (s * n) * (n + 1) ^ ((n + 1)
      -- * (s - 1))`
      have hterm : ∀ k ∈ Finset.range (min (n + 1) s),
          (Nat.choose n k * a (n - k)) ^ s ≤ s ^ (s * n) * (n + 1) ^ ((n + 1) * (s - 1)) := by
        intro k hk
        have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
        have hks : k ≤ s - 1 := by have := Finset.mem_range.mp hk; omega
        have hch : Nat.choose n k ≤ (n + 1) ^ k := by
          have h1 : k ! * n.choose k = n.descFactorial k :=
            (Nat.descFactorial_eq_factorial_mul_choose n k).symm
          have h2 : n.choose k ≤ n.descFactorial k := by
            calc n.choose k = 1 * n.choose k := (one_mul _).symm
              _ ≤ k ! * n.choose k := Nat.mul_le_mul_right _ (Nat.factorial_pos k)
              _ = n.descFactorial k := h1
          exact h2.trans
            ((Nat.descFactorial_le_pow n k).trans (Nat.pow_le_pow_left (Nat.le_succ n) k))
        have hih := ih (n - k) (by omega)
        calc (Nat.choose n k * a (n - k)) ^ s
            = Nat.choose n k ^ s * a (n - k) ^ s := Nat.mul_pow _ _ _
          _ ≤ ((n + 1) ^ k) ^ s * (s ^ (s * (n - k)) * (n - k) ^ ((n - k) * (s - 1))) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hch s) hih
          _ ≤ (n + 1) ^ (k * s) * (s ^ (s * n) * (n + 1) ^ ((n - k) * (s - 1))) := by
              rw [← Nat.pow_mul]
              exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
                (Nat.pow_le_pow_right hs (Nat.mul_le_mul_left s (Nat.sub_le n k)))
                (Nat.pow_le_pow_left (by omega) _))
          _ = s ^ (s * n) * (n + 1) ^ (k * s + (n - k) * (s - 1)) := by
              rw [← mul_assoc, mul_comm ((n + 1) ^ (k * s)), mul_assoc, ← Nat.pow_add]
          _ ≤ s ^ (s * n) * (n + 1) ^ ((n + 1) * (s - 1)) := by
              refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ?_)
              have hexp : k * s + (n - k) * (s - 1) = n * (s - 1) + k := by
                have h1 : k * s = k * (s - 1) + k := by
                  have : s = (s - 1) + 1 := by omega
                  conv_lhs => rw [this]; rw [Nat.mul_add, Nat.mul_one]
                rw [h1, add_right_comm, ← Nat.add_mul, Nat.add_sub_cancel' hkn]
              rw [hexp, Nat.add_mul, one_mul]; omega
      -- Since `|range (min (n + 1) s)| ≤ s`, `(∑ term) ^ s ≤ s ^ s * max_term ^ s`
      by_cases hne : (Finset.range (min (n + 1) s)).Nonempty
      · let f := fun k ↦ Nat.choose n k * a (n - k)
        let k₀ := (Finset.range (min (n + 1) s)).sup' hne f
        have hk₀_le : ∀ k ∈ Finset.range (min (n + 1) s), f k ≤ k₀ :=
          fun k hk ↦ Finset.le_sup' f hk
        have hk₀_pow : k₀ ^ s ≤ s ^ (s * n) * (n + 1) ^ ((n + 1) * (s - 1)) := by
          obtain ⟨k, hk, hfk⟩ := Finset.exists_mem_eq_sup' hne f
          dsimp only [k₀]; rw [hfk]; exact hterm k hk
        have hsum_le : a (n + 1) ≤ s * k₀ :=
          hrec.trans ((Finset.sum_le_sum hk₀_le).trans (by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
            exact Nat.mul_le_mul_right k₀ (min_le_right _ _)))
        calc a (n + 1) ^ s ≤ (s * k₀) ^ s := Nat.pow_le_pow_left hsum_le s
          _ = s ^ s * k₀ ^ s := Nat.mul_pow s k₀ s
          _ ≤ s ^ s * (s ^ (s * n) * (n + 1) ^ ((n + 1) * (s - 1))) :=
              Nat.mul_le_mul_left _ hk₀_pow
          _ = s ^ (s * (n + 1)) * (n + 1) ^ ((n + 1) * (s - 1)) := by
              rw [← mul_assoc, ← Nat.pow_add, show s + s * n = s * (n + 1) by ring]
      · exfalso; exact hne ⟨0, Finset.mem_range.mpr (lt_min (Nat.zero_lt_succ n) hs)⟩

/-! ### 4. Speed Bounds Across the Bell Threshold -/

/-- Any graph family whose members all admit a `K`-coloring and symmetric flip to a graph of
connected-component size at most `s` lies strictly below the Bell numbers (`IsBelowBellNumbers`). -/
theorem isBelowBellNumbers_of_bounded_component_flips {ℱ : GraphFamily} {K s : ℕ}
    (hK : 1 ≤ K) (hs : 1 ≤ s)
    (hstruct : ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)), G ∈ ℱ.slice n →
      ∃ (col : Fin n → Fin K) (M : Fin K → Fin K → Bool) (E : SimpleGraph (Fin n)),
        IsEquivalenceGraph E ∧
        (∀ v : Fin n, {w : Fin n | E.Adj v w}.ncard < s) ∧
        ∀ u v : Fin n, u ≠ v → ¬E.Adj u v → (G.Adj u v ↔ M (col u) (col v) = true)) :
    ℱ.IsBelowBellNumbers := by
  classical
  -- Count `ℱ.speed n ≤ 2^(K^2) * (K * 2^s)^n * a_n(s)`
  let A : ℕ := 2 ^ (K * K)
  let B : ℕ := K * 2 ^ s
  have hspeed_le : ∀ n : ℕ, ℱ.speed n ≤ A * B ^ n *
      (Finset.univ.filter fun E : SimpleGraph (Fin n) ↦
        IsEquivalenceGraph E ∧
          ∀ v : Fin n, (Finset.univ.filter fun w ↦ E.Adj v w).card < s).card := by
    intro n
    let S := Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ G ∈ ℱ.slice n
    let EqS := Finset.univ.filter fun E : SimpleGraph (Fin n) ↦
      IsEquivalenceGraph E ∧ ∀ v : Fin n, (Finset.univ.filter fun w ↦ E.Adj v w).card < s
    let Code := (Fin K → Fin K → Bool) × (Fin n → Fin K) × (Fin n → Fin s → Bool) × {E // E ∈ EqS}
    have hex_code : ∀ G : {G : SimpleGraph (Fin n) // G ∈ S}, ∃ c : Code,
        ∀ u v : Fin n, u ≠ v →
          (G.1.Adj u v ↔
            if hE : c.2.2.2.1.Adj u v then
              let cls := Finset.univ.filter fun w : Fin n ↦ w = u ∨ c.2.2.2.1.Adj u w
              have hcl_lt : cls.card ≤ s := by
                have hsub : cls ⊆ insert u (Finset.univ.filter fun w ↦ c.2.2.2.1.Adj u w) := by
                  intro w hw; simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_insert] at hw ⊢; exact hw
                have hlt := (Finset.mem_filter.mp c.2.2.2.2).2.2 u
                have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
                omega
              let rk : Fin s := ⟨(cls.filter fun w ↦ w < v).card, by
                have hss : (cls.filter fun w ↦ w < v) ⊂ cls := by
                  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
                  exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hE⟩,
                    fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩
                exact lt_of_lt_of_le (Finset.card_lt_card hss) hcl_lt⟩
              c.2.2.1 u rk = true
            else c.1 (c.2.1 u) (c.2.1 v) = true) := by
      rintro ⟨G, hG⟩
      obtain ⟨col, M, E, hEq, hdeg, hflip⟩ := hstruct G (Finset.mem_filter.mp hG).2
      have hdeg_card : ∀ u : Fin n, (Finset.univ.filter fun w ↦ E.Adj u w).card < s := fun u ↦ by
        have hv : {w : Fin n | E.Adj u w} =
            ((Finset.univ.filter fun w ↦ E.Adj u w : Finset (Fin n)) : Set (Fin n)) := by
          ext w; simp
        have hdu := hdeg u
        rwa [hv, Set.ncard_coe_finset] at hdu
      let cls (u : Fin n) : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦ w = u ∨ E.Adj u w
      have hcl_le : ∀ u, (cls u).card ≤ s := fun u ↦ by
        have hsub : cls u ⊆ insert u (Finset.univ.filter fun w ↦ E.Adj u w) := by
          intro w hw; simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert] at hw ⊢
          exact hw
        have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have := hdeg_card u; omega
      let adjTable (u : Fin n) (r : Fin s) : Bool :=
        if hr : r.1 < (cls u).card then decide (G.Adj u ((cls u).orderEmbOfFin rfl ⟨r.1, hr⟩))
        else false
      refine ⟨(M, col, adjTable, ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq, hdeg_card⟩⟩),
        fun u v huv ↦ ?_⟩
      by_cases hE : E.Adj u v
      · dsimp only
        simp only [hE, ↓reduceDIte]
        have hv_cls : v ∈ cls u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hE⟩
        have hlt_card : ((cls u).filter fun w ↦ w < v).card < (cls u).card := by
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
          exact ⟨v, hv_cls, fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩
        have hord_eq : (cls u).orderEmbOfFin rfl ⟨((cls u).filter fun w ↦ w < v).card, hlt_card⟩ =
          v := by
          let eO := (cls u).orderEmbOfFin rfl
          have hsurj : Finset.univ.image eO = cls u := Finset.eq_of_subset_of_card_le
            (fun w hw ↦ by obtain ⟨q, _, rfl⟩ :=
              Finset.mem_image.mp hw; exact (cls u).orderEmbOfFin_mem rfl q)
            (by rw [Finset.card_image_of_injective _ eO.injective, Finset.card_univ,
              Fintype.card_fin])
          obtain ⟨q, _, hq⟩ := Finset.mem_image.mp (hsurj.symm ▸ hv_cls)
          have hqval : q.1 = ((cls u).filter fun w ↦ w < v).card := by
            have hbij : (Finset.univ.filter fun r : Fin (cls u).card ↦ r < q).card =
                ((cls u).filter fun w ↦ w < v).card := by
              refine Finset.card_bij (fun r _ ↦ eO r)
                (fun r hr ↦ Finset.mem_filter.mpr ⟨(cls u).orderEmbOfFin_mem rfl r,
                  hq ▸ eO.strictMono (Finset.mem_filter.mp hr).2⟩)
                (fun _ _ _ _ h ↦ eO.injective h)
                (fun w hw ↦ by
                  obtain ⟨r, _, rfl⟩ :=
                    Finset.mem_image.mp (hsurj.symm ▸ (Finset.mem_filter.mp hw).1)
                  exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    eO.lt_iff_lt.mp (hq.symm ▸ (Finset.mem_filter.mp hw).2)⟩, rfl⟩)
            rw [← hbij]
            have hfin : (Finset.univ.filter fun r : Fin (cls u).card ↦ r < q).card =
              (Finset.range q.1).card :=
              Finset.card_bij (fun r _ ↦ r.1)
                (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
                (fun _ _ _ _ h ↦ Fin.ext h)
                (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) q.2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
            rw [hfin, Finset.card_range]
          have hidx : (⟨((cls u).filter fun w ↦ w < v).card, hlt_card⟩ : Fin (cls u).card) = q :=
            Fin.ext hqval.symm
          rw [hidx]; exact hq
        change G.Adj u v ↔ adjTable u ⟨((cls u).filter fun w ↦ w < v).card, _⟩ = true
        dsimp only [adjTable]
        simp only [hlt_card, ↓reduceDIte, hord_eq, decide_eq_true_eq]
      · dsimp only; simp only [hE, ↓reduceDIte]; exact hflip u v huv hE
    choose f hf using hex_code
    have hinj : Function.Injective f := fun G₁ G₂ heq ↦ by
      apply Subtype.ext; ext u v
      by_cases huv : u = v
      · subst huv; simp
      · rw [hf G₁ u v huv, hf G₂ u v huv, heq]
    have hcard := Fintype.card_le_of_injective f hinj
    have hcode_card : Fintype.card Code = A * B ^ n * EqS.card := by
      simp only [Code, A, B, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, Fintype.card_coe]
      rw [← Nat.pow_mul, ← Nat.pow_mul, mul_pow, ← Nat.pow_mul, mul_comm s n]
      ring
    rw [GraphFamily.speed_eq_card]
    simpa [S, hcode_card] using hcard
  -- Pure-`ℕ` comparison `(speed n)^(2*s) < (Nat.bell n)^(2*s)` for `n ≥ N`
  let C0 : ℕ := (4 * s) ^ (2 * s) * B ^ (2 * s) * s ^ (2 * s)
  let N : ℕ := C0 * A ^ (2 * s) + 4 * s + 1
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  let m : ℕ := n / (2 * s)
  have hm_ge : 1 ≤ m := Nat.div_pos (by omega) (by omega)
  have hm_mul : 2 * s * m ≤ n := Nat.mul_div_le n (2 * s)
  have hm_4 : n ≤ 4 * s * m := by
    have h1 : n < 2 * s * (m + 1) := by
      rw [mul_comm]; exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by omega)
    nlinarith
  -- `m ^ (n - m) ≤ Nat.bell n` since `m^n ≤ m! * B_n ≤ m^m * B_n`
  have hbell_lb : m ^ (n - m) ≤ Nat.bell n := by
    have h1 := pow_le_factorial_mul_bell m n
    have h2 : m ! ≤ m ^ m := Nat.factorial_le_pow m
    have h3 : m ^ n ≤ m ^ m * Nat.bell n := h1.trans (Nat.mul_le_mul_right _ h2)
    have h4 : m ^ m * m ^ (n - m) ≤ m ^ m * Nat.bell n := by
      rwa [← Nat.pow_add, Nat.add_sub_cancel' (Nat.div_le_self n (2 * s))]
    exact Nat.le_of_mul_le_mul_left h4 (Nat.pow_pos hm_ge)
  -- Raise both sides to `2 * s`
  suffices (ℱ.speed n) ^ (2 * s) < (Nat.bell n) ^ (2 * s) by
    by_contra hge; push Not at hge
    have := Nat.pow_le_pow_left hge (2 * s); omega
  have hLHS : (ℱ.speed n) ^ (2 * s) ≤ A ^ (2 * s) * (B ^ (2 * s) * s ^ (2 * s)) ^ n *
      n ^ (n * (2 * s - 2)) := by
    have h1 := Nat.pow_le_pow_left (hspeed_le n) (2 * s)
    have h2_nc := card_isEquivalenceGraph_bounded_pow_le s hs n
    have h2 : (Finset.univ.filter fun E : SimpleGraph (Fin n) ↦
        IsEquivalenceGraph E ∧
          ∀ v : Fin n, (Finset.univ.filter fun w ↦ E.Adj v w).card < s).card ^ s ≤
        s ^ (s * n) * n ^ (n * (s - 1)) := by
      have hnc : ({G : SimpleGraph (Fin n) |
          IsEquivalenceGraph G ∧ ∀ v : Fin n, {w : Fin n | G.Adj v w}.ncard < s}).ncard =
          (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦
            IsEquivalenceGraph G ∧
              ∀ v : Fin n, (Finset.univ.filter fun w ↦ G.Adj v w).card < s).card := by
        rw [← Set.ncard_coe_finset]
        congr 1; ext G
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
        have hv : {w : Fin n | G.Adj v w} =
            ((Finset.univ.filter fun w ↦ G.Adj v w : Finset (Fin n)) : Set (Fin n)) := by
          ext w; simp
        rw [hv, Set.ncard_coe_finset]
      rwa [hnc] at h2_nc
    have h2sq : ((Finset.univ.filter fun E : SimpleGraph (Fin n) ↦
        IsEquivalenceGraph E ∧
          ∀ v : Fin n, (Finset.univ.filter fun w ↦ E.Adj v w).card < s).card ^ s) ^ 2 ≤
        (s ^ (s * n) * n ^ (n * (s - 1))) ^ 2 := Nat.pow_le_pow_left h2 2
    rw [← Nat.pow_mul, mul_comm s 2, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h2sq
    calc (ℱ.speed n) ^ (2 * s)
        ≤ (A * B ^ n) ^ (2 * s) *
            (Finset.univ.filter fun E : SimpleGraph (Fin n) ↦
              IsEquivalenceGraph E ∧
                ∀ v : Fin n, (Finset.univ.filter fun w ↦ E.Adj v w).card < s).card ^ (2 * s) := by
          rwa [Nat.mul_pow] at h1
      _ ≤ (A * B ^ n) ^ (2 * s) * (s ^ (s * n * 2) * n ^ (n * (s - 1) * 2)) :=
          Nat.mul_le_mul_left _ h2sq
      _ = A ^ (2 * s) * (B ^ (2 * s) * s ^ (2 * s)) ^ n * n ^ (n * (2 * s - 2)) := by
          simp only [Nat.mul_pow, ← Nat.pow_mul]
          have hsub : n * (s - 1) * 2 = n * (2 * s - 2) := by
            have : 2 * s - 2 = (s - 1) * 2 := by omega
            rw [this, mul_assoc]
          rw [hsub, show s * n * 2 = 2 * s * n by ring, show n * (2 * s) = 2 * s * n by ring]
          ring
  have hRHS : n ^ (n * (2 * s - 1)) ≤ (4 * s) ^ (2 * s * n) * (Nat.bell n) ^ (2 * s) := by
    have h1 : m ^ (2 * s * (n - m)) ≤ (Nat.bell n) ^ (2 * s) := by
      rw [mul_comm, Nat.pow_mul]; exact Nat.pow_le_pow_left hbell_lb (2 * s)
    have hexp_ge : n * (2 * s - 1) ≤ 2 * s * (n - m) := by
      have : 2 * s * m ≤ n := hm_mul
      have hdist : 2 * s * (n - m) = 2 * s * n - 2 * s * m := Nat.mul_sub_left_distrib _ _ _
      have h2 : n * (2 * s - 1) = 2 * s * n - n := by
        rw [Nat.mul_sub_left_distrib, mul_one, mul_comm]
      omega
    have h2 : m ^ (n * (2 * s - 1)) ≤ (Nat.bell n) ^ (2 * s) :=
      (Nat.pow_le_pow_right hm_ge hexp_ge).trans h1
    have h3 : n ^ (n * (2 * s - 1)) ≤ (4 * s) ^ (n * (2 * s - 1)) * m ^ (n * (2 * s - 1)) := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hm_4 _
    have h4 : (4 * s) ^ (n * (2 * s - 1)) ≤ (4 * s) ^ (2 * s * n) :=
      Nat.pow_le_pow_right (by omega)
        (by rw [mul_comm (2 * s) n]; exact Nat.mul_le_mul_left n (by omega))
    exact h3.trans (Nat.mul_le_mul h4 h2)
  have hstrict : (4 * s) ^ (2 * s * n) * (A ^ (2 * s) * (B ^ (2 * s) * s ^ (2 * s)) ^ n *
      n ^ (n * (2 * s - 2))) < n ^ (n * (2 * s - 1)) := by
    have hpow_split : n ^ (n * (2 * s - 1)) = n ^ n * n ^ (n * (2 * s - 2)) := by
      rw [← Nat.pow_add]
      congr 1
      have : 2 * s - 1 = 1 + (2 * s - 2) := by omega
      rw [this, Nat.mul_add, mul_one]
    rw [hpow_split]
    have h4s : (4 * s) ^ (2 * s * n) = ((4 * s) ^ (2 * s)) ^ n := by rw [← Nat.pow_mul]
    have hcomb : (4 * s) ^ (2 * s * n) * (A ^ (2 * s) * (B ^ (2 * s) * s ^ (2 * s)) ^ n) =
        A ^ (2 * s) * C0 ^ n := by
      rw [h4s]; dsimp [C0]; rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]; ring
    rw [← mul_assoc, hcomb]
    refine Nat.mul_lt_mul_of_pos_right ?_ (Nat.pow_pos hn_pos)
    have hC0_pos : 1 ≤ C0 := by
      dsimp [C0, B]; exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega))
        (Nat.pow_pos (Nat.mul_pos hK (Nat.pow_pos (by decide))))) (Nat.pow_pos (by omega))
    have hA_pos : 1 ≤ A ^ (2 * s) := Nat.pow_pos (Nat.pow_pos (by decide))
    have h1 : A ^ (2 * s) * C0 ^ n ≤ (C0 * A ^ (2 * s)) ^ n := by
      calc A ^ (2 * s) * C0 ^ n
          ≤ (A ^ (2 * s)) ^ n * C0 ^ n :=
            Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
        _ = (C0 * A ^ (2 * s)) ^ n := by rw [← Nat.mul_pow, mul_comm]
    have h2 : (C0 * A ^ (2 * s)) ^ n < n ^ n :=
      Nat.pow_lt_pow_left (by omega : C0 * A ^ (2 * s) < n) (by omega)
    exact lt_of_le_of_lt h1 h2
  have hmul_lt : (4 * s) ^ (2 * s * n) * (ℱ.speed n) ^ (2 * s) <
      (4 * s) ^ (2 * s * n) * (Nat.bell n) ^ (2 * s) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hLHS) (lt_of_lt_of_le hstrict hRHS)
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

/-! ### 5. The Thirteen Minimal-Above-Bell Families Are Hereditary and Above Bell -/

/-- Each of the five base Bell-jump families `bellJumpBaseFamily i` is hereditary. -/
theorem isHereditary_bellJumpBaseFamily (i : Fin 5) : (bellJumpBaseFamily i).IsHereditary := by
  classical
  fin_cases i
  · -- `K_1`: equivalence graphs
    rintro m n H G ⟨f⟩ hG u v w huv hvw huw
    exact f.map_adj_iff.mp (hG (f.map_adj_iff.mpr huv) (f.map_adj_iff.mpr hvw) (f.injective.ne huw))
  · -- `K_2`: star forests
    rintro m n H G ⟨f⟩ ⟨hacyc, hnoP4⟩
    refine ⟨fun _ c hc ↦ hacyc (c.map f.toHom) (hc.map f.injective),
      fun a b c d hac hbd had hab hbc hcd ↦
        hnoP4 (f a) (f b) (f c) (f d) (f.injective.ne hac) (f.injective.ne hbd) (f.injective.ne had)
          (f.map_adj_iff.mpr hab) (f.map_adj_iff.mpr hbc) (f.map_adj_iff.mpr hcd)⟩
  · -- `K_3`: split graphs `(I, Q)`, each `q ∈ Q` has `≤ 1` neighbor in `I`
    rintro m n H G ⟨f⟩ ⟨side, hI, hQ, hdeg⟩
    refine ⟨fun u ↦ side (f u),
      fun u v huv hu hv h ↦ hI _ _ (f.injective.ne huv) hu hv (f.map_adj_iff.mpr h),
      fun u v huv hu hv ↦ f.map_adj_iff.mp (hQ _ _ (f.injective.ne huv) hu hv),
      fun q hq ↦ (Finset.card_le_card_of_injOn f (fun x hx ↦ ?_)
        (fun _ _ _ _ h ↦ f.injective h)).trans (hdeg (f q) hq)⟩
    have hx' := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'.1, f.map_adj_iff.mpr hx'.2⟩
  · -- `K_4`: split graphs `(I, Q)`, each `i ∈ I` has `≤ 1` neighbor in `Q`
    rintro m n H G ⟨f⟩ ⟨side, hI, hQ, hdeg⟩
    refine ⟨fun u ↦ side (f u),
      fun u v huv hu hv h ↦ hI _ _ (f.injective.ne huv) hu hv (f.map_adj_iff.mpr h),
      fun u v huv hu hv ↦ f.map_adj_iff.mp (hQ _ _ (f.injective.ne huv) hu hv),
      fun x hx ↦ (Finset.card_le_card_of_injOn f (fun q hq ↦ ?_)
        (fun _ _ _ _ h ↦ f.injective h)).trans (hdeg (f x) hx)⟩
    have hq' := (Finset.mem_filter.mp hq).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'.1, f.map_adj_iff.mpr hq'.2⟩
  · -- `K_5`: co-bipartite `(Q₁, Q₂)`, each `q ∈ Q₂` has `≤ 1` neighbor in `Q₁`
    rintro m n H G ⟨f⟩ ⟨side, hQ1, hQ2, hdeg⟩
    refine ⟨fun u ↦ side (f u),
      fun u v huv hu hv ↦ f.map_adj_iff.mp (hQ1 _ _ (f.injective.ne huv) hu hv),
      fun u v huv hu hv ↦ f.map_adj_iff.mp (hQ2 _ _ (f.injective.ne huv) hu hv),
      fun q hq ↦ (Finset.card_le_card_of_injOn f (fun p hp ↦ ?_)
        (fun _ _ _ _ h ↦ f.injective h)).trans (hdeg (f q) hq)⟩
    have hp' := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.1, f.map_adj_iff.mpr hp'.2⟩

/-- Graph complementation preserves `IsHereditary` and exact `speed`. -/
theorem isHereditary_complGraphFamily {ℱ : GraphFamily} (hher : ℱ.IsHereditary) :
    (complGraphFamily ℱ).IsHereditary := by
  rintro m n H G ⟨f⟩ hG
  refine hher ⟨{ toFun := f, inj' := f.injective, map_rel_iff' := fun {u v} ↦ ?_ }⟩ hG
  simp [SimpleGraph.compl_adj, f.injective.eq_iff, f.map_adj_iff]

theorem speed_complGraphFamily (ℱ : GraphFamily) (n : ℕ) :
    (complGraphFamily ℱ).speed n = ℱ.speed n := by
  classical
  rw [GraphFamily.speed_eq_card, GraphFamily.speed_eq_card]
  refine Finset.card_bij (fun G _ ↦ Gᶜ)
    (fun G hG ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hG).2⟩)
    (fun G₁ _ G₂ _ h ↦ by simpa using congrArg Compl.compl h)
    (fun H hH ↦ ⟨Hᶜ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [mem_complGraphFamily_slice] using (Finset.mem_filter.mp hH).2⟩, compl_compl H⟩)


/-- None of the three chain families (`chainBipartite`, `chainThreshold`, `chainCobipartite`) is
below the Bell numbers. -/
theorem not_isBelowBellNumbers_chainFamily (kind : MinimalFactorialKind)
    (hkind : kind = .chainBipartite ∨ kind = .chainThreshold ∨ kind = .chainCobipartite) :
    ¬(minimalFactorialFamily kind).IsBelowBellNumbers := by
  classical
  rintro ⟨N, hN⟩
  obtain ⟨N₀, hN₀⟩ := exists_bell_mul_pow_lt_factorial 1
  let m := max N N₀ + 2
  have hlt := hN (2 * m) (by omega)
  have hbell := hN₀ (2 * m) (by omega)
  simp only [one_pow, mul_one] at hbell
  -- On `Fin (2 * m)`, each of `halfGraph m`, `thresholdChainGraph m`, `coHalfGraph m` has
  -- `|Aut| ≤ 2`, so its labeled isomorphism class has size `≥ (2 * m)! / 2 > Nat.bell (2 * m)`!
  let e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
    { toFun := fun s ↦ match s with
        | Sum.inl i => ⟨i.1, by have := i.2; omega⟩
        | Sum.inr j => ⟨m + j.1, by have := j.2; omega⟩
      invFun := fun u ↦ if h : u.1 < m then Sum.inl ⟨u.1, h⟩
        else Sum.inr ⟨u.1 - m, by have := u.2; omega⟩
      left_inv := by
        rintro (i | j)
        · simp [i.2]
        · simp [show ¬(m + j.1 < m) by omega]
      right_inv := by
        intro u
        apply Fin.ext
        dsimp
        split_ifs with h
        · rfl
        · dsimp; omega }
  have horbit_lb : ∀ (G₀ : SimpleGraph (Fin (2 * m))),
      G₀ ∈ (minimalFactorialFamily kind).slice (2 * m) →
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * m)) ↦ G₀.comap σ = G₀).card ≤ 2 →
      False := by
    intro G₀ hG₀ haut2
    let S := Finset.univ.filter fun G : SimpleGraph (Fin (2 * m)) ↦
      G ∈ (minimalFactorialFamily kind).slice (2 * m)
    have hmap : ∀ σ : Equiv.Perm (Fin (2 * m)), G₀.comap σ ∈ S := fun σ ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((minimalFactorialFamily kind).iso_closed ?_).mp hG₀⟩
      exact ⟨{ toEquiv := σ.symm, map_rel_iff' := fun {u v} ↦ by simp }⟩
    have hfib : ∀ G ∈ S, (Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * m)) ↦ G₀.comap σ =
      G).card ≤ 2 := by
      intro G _
      by_cases hne : (Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * m)) ↦ G₀.comap σ = G).Nonempty
      · obtain ⟨σ₀, hσ₀⟩ := hne
        have hGeq : G₀.comap σ₀ = G := (Finset.mem_filter.mp hσ₀).2
        refine (Finset.card_le_card_of_injOn (fun σ ↦ σ₀.symm.trans σ) (fun σ hσ ↦ ?_)
          (fun σ₁ _ σ₂ _ h ↦ by
            apply Equiv.ext; intro x
            have hx := congrArg (fun τ : Equiv.Perm (Fin (2 * m)) ↦ τ (σ₀ x)) h
            simpa using hx)).trans haut2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        ext u v
        have h1 : G₀.comap σ = G₀.comap σ₀ := (Finset.mem_filter.mp hσ).2.trans hGeq.symm
        have h2 := congrArg (fun H : SimpleGraph (Fin (2 * m)) ↦ H.Adj (σ₀.symm u) (σ₀.symm v)) h1
        simpa using h2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    have hsum := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Equiv.Perm (Fin (2 * m)))))
      (t := S) (f := fun σ : Equiv.Perm (Fin (2 * m)) ↦ G₀.comap σ) (fun σ _ ↦ hmap σ)
    have hle : (2 * m)! ≤ 2 * S.card := by
      calc (2 * m)! = (Finset.univ : Finset (Equiv.Perm (Fin (2 * m)))).card := by
            simp [Fintype.card_perm]
        _ = ∑ G ∈ S, (Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * m)) ↦
              G₀.comap σ = G).card := hsum
        _ ≤ ∑ _G ∈ S, 2 := Finset.sum_le_sum hfib
        _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    change S.card < Nat.bell (2 * m) at hlt
    omega
  -- Prove `|Aut(G)| ≤ 2` on `Fin m ⊕ Fin m` and transport via `e`
  have haut_transport : ∀ (H : SimpleGraph (Fin m ⊕ Fin m)),
      (H.comap e.symm) ∈ (minimalFactorialFamily kind).slice (2 * m) →
      (Finset.univ.filter fun τ : Equiv.Perm (Fin m ⊕ Fin m) ↦ H.comap τ = H).card ≤ 2 →
      False := fun H hH hautH ↦ by
    refine horbit_lb (H.comap e.symm) hH ?_
    refine (Finset.card_le_card_of_injOn (fun σ ↦ (e.trans σ).trans e.symm) (fun σ hσ ↦ ?_)
      (fun σ₁ _ σ₂ _ heq ↦ by
        apply Equiv.ext; intro x
        have hx := congrArg (fun τ : Equiv.Perm (Fin m ⊕ Fin m) ↦ e (τ (e.symm x))) heq
        simpa using hx)).trans hautH
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    ext u v
    have h1 := congrArg (fun K : SimpleGraph (Fin (2 * m)) ↦ K.Adj (e u) (e v))
      (Finset.mem_filter.mp hσ).2
    simpa using h1
  -- Degree-counting proof that `|Aut(halfGraph m)| ≤ 2`, `|Aut(thresholdChainGraph m)| ≤ 2`,
  -- `|Aut(coHalfGraph m)| ≤ 2`
  have hdeg_half : ∀ u : Fin m ⊕ Fin m,
      (Finset.univ.filter fun v ↦ (halfGraph m).Adj u v).card =
        match u with | Sum.inl i => m - i.1 | Sum.inr j => j.1 + 1 := by
    rintro (i | j)
    · have hbij : (Finset.univ.filter fun v : Fin m ⊕ Fin m ↦
          (halfGraph m).Adj (Sum.inl i) v).card =
          (Finset.Ico i.1 m).card :=
        Finset.card_bij (fun v _ ↦ match v with | Sum.inl _ => 0 | Sum.inr k => k.1)
          (fun v hv ↦ by
            rcases v with k | k
            · exact False.elim (Finset.mem_filter.mp hv).2
            · exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hv).2, k.2⟩)
          (fun v₁ hv₁ v₂ hv₂ h ↦ by
            rcases v₁ with k₁ | k₁
            · exact False.elim (Finset.mem_filter.mp hv₁).2
            rcases v₂ with k₂ | k₂
            · exact False.elim (Finset.mem_filter.mp hv₂).2
            exact congrArg Sum.inr (Fin.ext h))
          (fun k hk ↦ ⟨Sum.inr ⟨k, (Finset.mem_Ico.mp hk).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
      rw [hbij, Nat.card_Ico]
    · have hbij : (Finset.univ.filter fun v : Fin m ⊕ Fin m ↦
          (halfGraph m).Adj (Sum.inr j) v).card =
          (Finset.range (j.1 + 1)).card :=
        Finset.card_bij (fun v _ ↦ match v with | Sum.inl k => k.1 | Sum.inr _ => 0)
          (fun v hv ↦ by
            rcases v with k | k
            · have h : k ≤ j := (Finset.mem_filter.mp hv).2
              exact Finset.mem_range.mpr (Nat.lt_succ_of_le h)
            · exact False.elim (Finset.mem_filter.mp hv).2)
          (fun v₁ hv₁ v₂ hv₂ h ↦ by
            rcases v₁ with k₁ | k₁
            · rcases v₂ with k₂ | k₂
              · exact congrArg Sum.inl (Fin.ext h)
              · exact False.elim (Finset.mem_filter.mp hv₂).2
            · exact False.elim (Finset.mem_filter.mp hv₁).2)
          (fun k hk ↦ ⟨Sum.inl ⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) j.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change k ≤ j.1
              have hk' := Finset.mem_range.mp hk; omega⟩, rfl⟩)
      rw [hbij, Finset.card_range]
  have haut_half : (Finset.univ.filter fun τ : Equiv.Perm (Fin m ⊕ Fin m) ↦
      (halfGraph m).comap τ = halfGraph m).card ≤ 2 := by
    let swapRev : Equiv.Perm (Fin m ⊕ Fin m) :=
      { toFun := fun u ↦ match u with
          | Sum.inl i => Sum.inr ⟨m - 1 - i.1, by have := i.2; omega⟩
          | Sum.inr j => Sum.inl ⟨m - 1 - j.1, by have := j.2; omega⟩
        invFun := fun u ↦ match u with
          | Sum.inl i => Sum.inr ⟨m - 1 - i.1, by have := i.2; omega⟩
          | Sum.inr j => Sum.inl ⟨m - 1 - j.1, by have := j.2; omega⟩
        left_inv := by
          rintro (i | j)
          · dsimp only; apply congrArg; apply Fin.ext; dsimp; have := i.2; omega
          · dsimp only; apply congrArg; apply Fin.ext; dsimp; have := j.2; omega
        right_inv := by
          rintro (i | j)
          · dsimp only; apply congrArg; apply Fin.ext; dsimp; have := i.2; omega
          · dsimp only; apply congrArg; apply Fin.ext; dsimp; have := j.2; omega }
    have hsub : (Finset.univ.filter fun τ : Equiv.Perm (Fin m ⊕ Fin m) ↦
        (halfGraph m).comap τ = halfGraph m) ⊆ {Equiv.refl _, swapRev} := by
      intro τ hτ
      have hcomap : (halfGraph m).comap τ = halfGraph m := (Finset.mem_filter.mp hτ).2
      have hdeg_pres : ∀ u : Fin m ⊕ Fin m,
          (Finset.univ.filter fun v ↦ (halfGraph m).Adj (τ u) v).card =
          (Finset.univ.filter fun v ↦ (halfGraph m).Adj u v).card := fun u ↦ by
        refine Finset.card_bij (fun v _ ↦ τ.symm v)
          (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hadj := (Finset.mem_filter.mp hv).2
            have h := congrArg (fun K : SimpleGraph (Fin m ⊕ Fin m) ↦ K.Adj u (τ.symm v)) hcomap
            simp only [SimpleGraph.comap_adj, Equiv.apply_symm_apply] at h
            exact h.mp hadj⟩)
          (fun _ _ _ _ h ↦ τ.symm.injective h)
          (fun v hv ↦ ⟨τ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h := congrArg (fun K : SimpleGraph (Fin m ⊕ Fin m) ↦ K.Adj u v) hcomap
            exact h.mpr (Finset.mem_filter.mp hv).2⟩, τ.symm_apply_apply v⟩)
      have h0deg := hdeg_pres (Sum.inl ⟨0, by omega⟩)
      rw [hdeg_half, hdeg_half] at h0deg
      simp only [Finset.mem_insert, Finset.mem_singleton]
      -- `τ (inl 0)` has degree `m`, so it is either `inl 0` (fixes sides → `τ = refl`) or `inr (m -
      -- 1)` (`τ = swapRev`)
      cases h0 : τ (Sum.inl ⟨0, by omega⟩) with
      | inl i₀ =>
        left; ext u
        have hi0 : i₀.1 = 0 := by rw [h0] at h0deg; dsimp at h0deg; omega
        -- Every `inr j` is adjacent to `inl 0`, so `τ (inr j)` is adjacent to `inl 0`, hence in
        -- `inr`!
        have hr_inr : ∀ j : Fin m, ∃ j' : Fin m, τ (Sum.inr j) = Sum.inr j' := fun j ↦ by
          have hadj : (halfGraph m).Adj (τ (Sum.inl ⟨0, by omega⟩)) (τ (Sum.inr j)) := by
            have h := congrArg (fun K : SimpleGraph (Fin m ⊕ Fin m) ↦ K.Adj (Sum.inl ⟨0,
              by omega⟩) (Sum.inr j)) hcomap
            exact h.mpr (Fin.zero_le j)
          rw [h0] at hadj
          cases hj : τ (Sum.inr j) with
          | inl _ => rw [hj] at hadj; exact False.elim hadj
          | inr j' => exact ⟨j', rfl⟩
        cases u with
        | inr j =>
          obtain ⟨j', hj'⟩ := hr_inr j
          have hd := hdeg_pres (Sum.inr j); rw [hj', hdeg_half, hdeg_half] at hd
          dsimp only at hd
          rw [hj']; exact congrArg Sum.inr (Fin.ext (by omega))
        | inl i =>
          cases hi : τ (Sum.inl i) with
          | inl i' =>
            have hd := hdeg_pres (Sum.inl i); rw [hi, hdeg_half, hdeg_half] at hd
            dsimp only at hd
            have := i.2; have := i'.2
            exact congrArg Sum.inl (Fin.ext (by omega))
          | inr j' =>
            exfalso
            have hadj : (halfGraph m).Adj (τ (Sum.inl i)) (τ (Sum.inr ⟨m - 1, by omega⟩)) := by
              have h := congrArg (fun K : SimpleGraph (Fin m ⊕ Fin m) ↦
                K.Adj (Sum.inl i) (Sum.inr ⟨m - 1, by omega⟩)) hcomap
              exact h.mpr (by change i.1 ≤ m - 1; have := i.2; omega)
            obtain ⟨j'', hj''⟩ := hr_inr ⟨m - 1, by omega⟩
            rw [hi, hj''] at hadj; exact hadj
      | inr j₀ =>
        right; ext u
        have hr_inl : ∀ j : Fin m, ∃ i' : Fin m, τ (Sum.inr j) = Sum.inl i' := fun j ↦ by
          have hadj : (halfGraph m).Adj (τ (Sum.inl ⟨0, by omega⟩)) (τ (Sum.inr j)) := by
            have h := congrArg (fun K : SimpleGraph (Fin m ⊕ Fin m) ↦ K.Adj (Sum.inl ⟨0,
              by omega⟩) (Sum.inr j)) hcomap
            exact h.mpr (Fin.zero_le j)
          rw [h0] at hadj
          cases hj : τ (Sum.inr j) with
          | inl i' => exact ⟨i', rfl⟩
          | inr _ => rw [hj] at hadj; exact False.elim hadj
        cases u with
        | inr j =>
          obtain ⟨i', hi'⟩ := hr_inl j
          have hd := hdeg_pres (Sum.inr j); rw [hi', hdeg_half, hdeg_half] at hd
          dsimp only at hd
          rw [hi']; dsimp only [swapRev, Equiv.coe_fn_mk]; have := i'.2; have := j.2
          exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
        | inl i =>
          cases hi : τ (Sum.inl i) with
          | inr j' =>
            have hd := hdeg_pres (Sum.inl i); rw [hi, hdeg_half, hdeg_half] at hd
            dsimp only at hd
            dsimp only [swapRev, Equiv.coe_fn_mk]; have := i.2; have := j'.2
            exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
          | inl i' =>
            exfalso
            have hadj : (halfGraph m).Adj (τ (Sum.inl i)) (τ (Sum.inr ⟨m - 1, by omega⟩)) := by
              have h := congrArg (fun K : SimpleGraph (Fin m ⊕ Fin m) ↦
                K.Adj (Sum.inl i) (Sum.inr ⟨m - 1, by omega⟩)) hcomap
              exact h.mpr (by change i.1 ≤ m - 1; have := i.2; omega)
            obtain ⟨i'', hi''⟩ := hr_inl ⟨m - 1, by omega⟩
            rw [hi, hi''] at hadj; exact hadj
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _ |>.trans (by simp))
  rcases hkind with rfl | rfl | rfl
  · refine haut_transport (halfGraph m) ?_ haut_half
    let embH : (halfGraph m).comap e.symm ↪g halfGraph m :=
      { toFun := e.symm
        inj' := e.symm.injective
        map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    exact ⟨2 * m, (halfGraph m).comap e.symm, ⟨m, ⟨embH⟩⟩, ⟨SimpleGraph.Embedding.refl⟩⟩
  · -- `thresholdChainGraph m`: degrees `2*m - 1 - i` on `inl i` and `j + 1` on `inr j`
    -- (`1 .. m`). Every vertex EXCEPT `inl (m - 1)` and `inr (m - 1)` has a UNIQUE degree!
    have hm_ge2 : 2 ≤ m := by dsimp [m]; omega
    have hdeg_th : ∀ u : Fin m ⊕ Fin m,
        (Finset.univ.filter fun v ↦ (thresholdChainGraph m).Adj u v).card =
          match u with | Sum.inl i => 2 * m - 1 - i.1 | Sum.inr j => j.1 + 1 := by
      rintro (i | j)
      · have hpart : (Finset.univ.filter fun v : Fin m ⊕ Fin m ↦
            (thresholdChainGraph m).Adj (Sum.inl i) v) =
            (Finset.univ.filter fun k : Fin m ↦ k ≠ i).image Sum.inl ∪
            (Finset.univ.filter fun k : Fin m ↦ i ≤ k).image Sum.inr := by
          ext (k | k)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_image, Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false,
              exists_eq_right]
            change i ≠ k ↔ k ≠ i
            exact ne_comm
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_image, Sum.inr.injEq, reduceCtorEq, and_false, exists_false, false_or,
              exists_eq_right]
            rfl
        rw [hpart, Finset.card_union_of_disjoint,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective]
        · have h1 : (Finset.univ.filter fun k : Fin m ↦ k ≠ i).card = m - 1 := by
            have : (Finset.univ.filter fun k : Fin m ↦ k ≠ i) = Finset.univ.erase i := by
              ext k; simp [Finset.mem_erase]
            rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
              Fintype.card_fin]
          have h2 : (Finset.univ.filter fun k : Fin m ↦ i ≤ k).card = m - i.1 := by
            have hbij : (Finset.univ.filter fun k : Fin m ↦ i ≤ k).card = (Finset.Ico i.1 m).card :=
              Finset.card_bij (fun k _ ↦ k.1)
                (fun k hk ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, k.2⟩)
                (fun _ _ _ _ h ↦ Fin.ext h)
                (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
            rw [hbij, Nat.card_Ico]
          rw [h1, h2]; dsimp only; have := i.2; omega
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx2; cases h
      · have hbij : (Finset.univ.filter fun v : Fin m ⊕ Fin m ↦
            (thresholdChainGraph m).Adj (Sum.inr j) v).card =
            (Finset.range (j.1 + 1)).card :=
          Finset.card_bij (fun v _ ↦ match v with | Sum.inl k => k.1 | Sum.inr _ => 0)
            (fun v hv ↦ by
              rcases v with k | k
              · have h : k ≤ j := (Finset.mem_filter.mp hv).2
                exact Finset.mem_range.mpr (Nat.lt_succ_of_le h)
              · exact False.elim (Finset.mem_filter.mp hv).2)
            (fun v₁ hv₁ v₂ hv₂ h ↦ by
              rcases v₁ with k₁ | k₁
              · rcases v₂ with k₂ | k₂
                · exact congrArg Sum.inl (Fin.ext h)
                · exact False.elim (Finset.mem_filter.mp hv₂).2
              · exact False.elim (Finset.mem_filter.mp hv₁).2)
            (fun k hk ↦ ⟨Sum.inl ⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) j.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                change k ≤ j.1
                have hk' := Finset.mem_range.mp hk; omega⟩, rfl⟩)
        rw [hbij, Finset.card_range]
    have haut_th : (Finset.univ.filter fun τ : Equiv.Perm (Fin m ⊕ Fin m) ↦
        (thresholdChainGraph m).comap τ = thresholdChainGraph m).card ≤ 2 := by
      let swapLast : Equiv.Perm (Fin m ⊕ Fin m) :=
        Equiv.swap (Sum.inl ⟨m - 1, by omega⟩) (Sum.inr ⟨m - 1, by omega⟩)
      have hsub : (Finset.univ.filter fun τ : Equiv.Perm (Fin m ⊕ Fin m) ↦
          (thresholdChainGraph m).comap τ = thresholdChainGraph m) ⊆ {Equiv.refl _, swapLast} := by
        intro τ hτ
        have hcomap := (Finset.mem_filter.mp hτ).2
        have hdeg_pres : ∀ u : Fin m ⊕ Fin m,
            (Finset.univ.filter fun v ↦ (thresholdChainGraph m).Adj (τ u) v).card =
            (Finset.univ.filter fun v ↦ (thresholdChainGraph m).Adj u v).card := fun u ↦ by
          refine Finset.card_bij (fun v _ ↦ τ.symm v)
            (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hadj := (Finset.mem_filter.mp hv).2
              have h := congrArg (fun K : SimpleGraph (Fin m ⊕ Fin m) ↦ K.Adj u (τ.symm v)) hcomap
              simp only [SimpleGraph.comap_adj, Equiv.apply_symm_apply] at h
              exact h.mp hadj⟩)
            (fun _ _ _ _ h ↦ τ.symm.injective h)
            (fun v hv ↦ ⟨τ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have h := congrArg (fun K : SimpleGraph (Fin m ⊕ Fin m) ↦ K.Adj u v) hcomap
              exact h.mpr (Finset.mem_filter.mp hv).2⟩, τ.symm_apply_apply v⟩)
        have hfix : ∀ u : Fin m ⊕ Fin m, u ≠ Sum.inl ⟨m - 1, by omega⟩ →
            u ≠ Sum.inr ⟨m - 1, by omega⟩ → τ u = u := fun u hu1 hu2 ↦ by
          have hd := hdeg_pres u; rw [hdeg_th, hdeg_th] at hd
          cases u with
          | inl i =>
            have hilt : i.1 < m - 1 := by
              have := i.2; by_contra hge
              exact hu1 (congrArg Sum.inl (Fin.ext (by dsimp only; omega)))
            cases htu : τ (Sum.inl i) with
            | inl i' =>
              rw [htu] at hd; dsimp at hd; have hi' := i'.2
              exact congrArg Sum.inl (Fin.ext (by omega))
            | inr j' => rw [htu] at hd; dsimp at hd; have := j'.2; omega
          | inr j =>
            have hjlt : j.1 < m - 1 := by
              have := j.2; by_contra hge
              exact hu2 (congrArg Sum.inr (Fin.ext (by dsimp only; omega)))
            cases htu : τ (Sum.inr j) with
            | inl i' => rw [htu] at hd; dsimp at hd; have := i'.2; omega
            | inr j' => rw [htu] at hd; dsimp at hd; exact congrArg Sum.inr (Fin.ext (by omega))
        have hlast_cases : ∀ u ∈ ({Sum.inl ⟨m - 1, by omega⟩, Sum.inr ⟨m -
          1, by omega⟩} : Finset (Fin m ⊕ Fin m)),
            τ u = Sum.inl ⟨m - 1, by omega⟩ ∨ τ u = Sum.inr ⟨m - 1, by omega⟩ := fun u hu ↦ by
          have hd := hdeg_pres u; rw [hdeg_th, hdeg_th] at hd
          have hdm : (match τ u with | Sum.inl i => 2 * m - 1 - i.1 | Sum.inr j => j.1 + 1) =
            m := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · rw [hd]; dsimp only; omega
            · rw [hd]; dsimp only; omega
          cases htu : τ u with
          | inl i' =>
            rw [htu] at hdm; simp only at hdm; have hi' := i'.2
            exact Or.inl (congrArg Sum.inl (Fin.ext (by dsimp only; omega)))
          | inr j' =>
            rw [htu] at hdm; simp only at hdm; have hj' := j'.2
            exact Or.inr (congrArg Sum.inr (Fin.ext (by dsimp only; omega)))
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hlast_cases _ (Finset.mem_insert_self _ _) with hl | hl
        · left; ext u
          by_cases h1 : u = Sum.inl ⟨m - 1, by omega⟩
          · rw [h1, hl]; rfl
          by_cases h2 : u = Sum.inr ⟨m - 1, by omega⟩
          · rw [h2]
            rcases hlast_cases _
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) with hr | hr
            · exact (by simp : (Sum.inl ⟨m - 1, by omega⟩ : Fin m ⊕ Fin m) ≠
              Sum.inr ⟨m - 1, by omega⟩)
                (τ.injective (hl.trans hr.symm)) |>.elim
            · exact hr
          · exact hfix u h1 h2
        · right; ext u
          by_cases h1 : u = Sum.inl ⟨m - 1, by omega⟩
          · rw [h1, hl]; simp [swapLast]
          by_cases h2 : u = Sum.inr ⟨m - 1, by omega⟩
          · rw [h2]; simp only [swapLast, Equiv.swap_apply_right]
            rcases hlast_cases _
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) with hr | hr
            · exact hr
            · exact (by simp : (Sum.inl ⟨m - 1, by omega⟩ : Fin m ⊕ Fin m) ≠
              Sum.inr ⟨m - 1, by omega⟩)
                (τ.injective (hl.trans hr.symm)) |>.elim
          · rw [hfix u h1 h2]; simp [swapLast, Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _ |>.trans (by simp))
    refine haut_transport (thresholdChainGraph m) ?_ haut_th
    let embT : (thresholdChainGraph m).comap e.symm ↪g thresholdChainGraph m :=
      { toFun := e.symm
        inj' := e.symm.injective
        map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    exact ⟨2 * m, (thresholdChainGraph m).comap e.symm, ⟨m, ⟨embT⟩⟩,
      ⟨SimpleGraph.Embedding.refl⟩⟩
  · -- `(halfGraph m)ᶜ` embeds into `coHalfGraph (m + 1)` and has `|Aut((halfGraph m)ᶜ)| ≤ 2`
    have haut_co : (Finset.univ.filter fun τ : Equiv.Perm (Fin m ⊕ Fin m) ↦
        (halfGraph m)ᶜ.comap τ = (halfGraph m)ᶜ).card ≤ 2 := by
      have hsub : (Finset.univ.filter fun τ : Equiv.Perm (Fin m ⊕ Fin m) ↦
          (halfGraph m)ᶜ.comap τ = (halfGraph m)ᶜ) ⊆
          (Finset.univ.filter fun τ : Equiv.Perm (Fin m ⊕ Fin m) ↦
            (halfGraph m).comap τ = halfGraph m) := by
        intro τ hτ
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hcomap := (Finset.mem_filter.mp hτ).2
        ext u v
        by_cases huv : u = v
        · subst huv; simp
        · have h := congrArg (fun K : SimpleGraph (Fin m ⊕ Fin m) ↦ K.Adj u v) hcomap
          simp only [SimpleGraph.comap_adj, SimpleGraph.compl_adj,
            τ.injective.ne huv, huv, ne_eq, not_false_eq_true, true_and] at h
          tauto
      exact (Finset.card_le_card hsub).trans haut_half
    refine haut_transport (halfGraph m)ᶜ ?_ haut_co
    let embCo : (halfGraph m)ᶜ ↪g coHalfGraph (m + 1) :=
      { toFun := fun u ↦ match u with
          | Sum.inl i => Sum.inl ⟨m - i.1, by have := i.2; omega⟩
          | Sum.inr j => Sum.inr ⟨m - 1 - j.1, by have := j.2; omega⟩
        inj' := by
          rintro (i | j) (i' | j') h
          · have hv := congrArg Fin.val (Sum.inl.inj h)
            dsimp at hv; have := i.2; have := i'.2
            exact congrArg Sum.inl (Fin.ext (by omega))
          · cases h
          · cases h
          · have hv := congrArg Fin.val (Sum.inr.inj h)
            dsimp at hv; have := j.2; have := j'.2
            exact congrArg Sum.inr (Fin.ext (by omega))
        map_rel_iff' := by
          rintro (i | j) (i' | j')
          · change (⟨m - i.1, by have := i.2; omega⟩ : Fin (m + 1)) ≠
                ⟨m - i'.1, by have := i'.2; omega⟩ ↔
              (Sum.inl i ≠ Sum.inl i' ∧ ¬False)
            simp only [not_false_eq_true, and_true, ne_eq, Sum.inl.injEq, Fin.ext_iff]
            have := i.2; have := i'.2; constructor <;> intro h <;> omega
          · change (⟨m - i.1, by have := i.2; omega⟩ : Fin (m + 1)) ≤
                ⟨m - 1 - j'.1, by have := j'.2; omega⟩ ↔
              (Sum.inl i ≠ Sum.inr j' ∧ ¬(i ≤ j'))
            simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, Fin.le_def]
            have := i.2; have := j'.2; omega
          · change (⟨m - i'.1, by have := i'.2; omega⟩ : Fin (m + 1)) ≤
                ⟨m - 1 - j.1, by have := j.2; omega⟩ ↔
              (Sum.inr j ≠ Sum.inl i' ∧ ¬(i' ≤ j))
            simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, Fin.le_def]
            have := j.2; have := i'.2; omega
          · change (⟨m - 1 - j.1, by have := j.2; omega⟩ : Fin (m + 1)) ≠
                ⟨m - 1 - j'.1, by have := j'.2; omega⟩ ↔
              (Sum.inr j ≠ Sum.inr j' ∧ ¬False)
            simp only [not_false_eq_true, and_true, ne_eq, Sum.inr.injEq, Fin.ext_iff]
            have := j.2; have := j'.2; constructor <;> intro h <;> omega }
    refine ⟨2 * m, (halfGraph m)ᶜ.comap e.symm, ⟨m + 1, ⟨{
      toFun := fun x ↦ embCo (e.symm x)
      inj' := embCo.injective.comp e.symm.injective
      map_rel_iff' := fun {u v} ↦ embCo.map_adj_iff }⟩⟩, ⟨SimpleGraph.Embedding.refl⟩⟩

end PaperLib.SimpleGraph
