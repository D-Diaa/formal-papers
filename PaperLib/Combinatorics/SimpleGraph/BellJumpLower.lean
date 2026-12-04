module

public import PaperLib.Combinatorics.SimpleGraph.BellSpeedCounting
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Super-Bell Speed Lower Bounds for the Five Base Bell-Jump Families

This module proves that none of the five base families `bellJumpBaseFamily i` (`i : Fin 5` —
equivalence graphs, star forests, split-to-clique-1 graphs, split-to-indep-1 graphs, and
co-bipartite-1 graphs) lies strictly below the Bell numbers `Nat.bell n`.

## Main results

* `PaperLib.SimpleGraph.not_isBelowBellNumbers_bellJumpBaseFamily`: for every `i : Fin 5`,
  `¬(bellJumpBaseFamily i).IsBelowBellNumbers`.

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

/-- Helper: `2 ^ (n + 2) ≤ Nat.bell n` for all `n ≥ 8`. -/
private lemma two_pow_add_two_le_bell {n : ℕ} (hn : 8 ≤ n) : 2 ^ (n + 2) ≤ Nat.bell n := by
  have hpow : 6 * 2 ^ (n + 2) ≤ 3 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      calc 6 * 2 ^ (k + 1 + 2) = 2 * (6 * 2 ^ (k + 2)) := by
            rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]; ring
        _ ≤ 2 * 3 ^ k := Nat.mul_le_mul_left 2 ih
        _ ≤ 3 * 3 ^ k := Nat.mul_le_mul_right _ (by decide)
        _ = 3 ^ (k + 1) := by rw [pow_succ, mul_comm]
  have h3 := pow_le_factorial_mul_bell 3 n
  have hf3 : 3 ! = 6 := by decide
  rw [hf3] at h3
  omega

/-- None of the five base families `bellJumpBaseFamily i` is below the Bell numbers. -/
theorem not_isBelowBellNumbers_bellJumpBaseFamily (i : Fin 5) :
    ¬(bellJumpBaseFamily i).IsBelowBellNumbers := by
  classical
  rintro ⟨N, hN⟩
  let n := max N 8
  have hnN : N ≤ n := le_max_left _ _
  have hn8 : 8 ≤ n := le_max_right _ _
  have hlt := hN n hnN
  -- Helper: canonical block minimum of an equivalence graph `E`
  let blockMin (E : SimpleGraph (Fin n)) (v : Fin n) : Fin n :=
    (Finset.univ.filter fun w : Fin n ↦ w = v ∨ E.Adj v w).min'
      ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
  have hmin_eq : ∀ {E : SimpleGraph (Fin n)}, IsEquivalenceGraph E →
      ∀ u v : Fin n, blockMin E u = blockMin E v ↔ u = v ∨ E.Adj u v := by
    intro E hE u v
    have hset : ∀ a b : Fin n, a = b ∨ E.Adj a b →
        (Finset.univ.filter fun w : Fin n ↦ w = a ∨ E.Adj a w) =
        (Finset.univ.filter fun w : Fin n ↦ w = b ∨ E.Adj b w) := by
      intro a b hab; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hab with rfl | hab
      · rfl
      · constructor
        · rintro (rfl | haw)
          · exact Or.inr hab.symm
          · by_cases hwb : w = b
            · exact Or.inl hwb
            · exact Or.inr (hE hab.symm haw (Ne.symm hwb))
        · rintro (rfl | hbw)
          · exact Or.inr hab
          · by_cases hwa : w = a
            · exact Or.inl hwa
            · exact Or.inr (hE hab hbw (Ne.symm hwa))
    constructor
    · intro heq
      have h1 : blockMin E u ∈ Finset.univ.filter fun w ↦ w = u ∨ E.Adj u w := Finset.min'_mem _ _
      have h2 : blockMin E u ∈ Finset.univ.filter fun w ↦ w = v ∨ E.Adj v w := by
        rw [heq]; exact Finset.min'_mem _ _
      rcases (Finset.mem_filter.mp h1).2 with a | a <;>
        rcases (Finset.mem_filter.mp h2).2 with b | b
      · exact Or.inl (a.symm.trans b)
      · exact Or.inr (a ▸ b.symm)
      · exact Or.inr (b ▸ a)
      · by_cases huv : u = v
        · exact Or.inl huv
        · exact Or.inr (hE a b.symm huv)
    · intro h; dsimp only [blockMin]; congr 1; exact hset u v h
  have hmin_idem : ∀ {E : SimpleGraph (Fin n)}, IsEquivalenceGraph E →
      ∀ v : Fin n, blockMin E (blockMin E v) = blockMin E v := fun {E} hE v ↦ by
    have h1 := (Finset.mem_filter.mp (Finset.min'_mem
      (Finset.univ.filter fun w : Fin n ↦ w = v ∨ E.Adj v w)
      ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inl rfl⟩⟩)).2
    exact (hmin_eq hE (blockMin E v) v).mpr (h1.imp id (fun h ↦ h.symm))
  let EqAll : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter fun E : SimpleGraph (Fin n) ↦ IsEquivalenceGraph E
  have hEqAll_card : EqAll.card = Nat.bell n := by
    have := card_isEquivalenceGraph_eq_bell n
    rw [Nat.card_eq_fintype_card] at this
    simpa [EqAll, Fintype.card_subtype] using this
  fin_cases i
  · -- `K_1`: `speed n = Nat.bell n`
    change (bellJumpBaseFamily 0).speed n < Nat.bell n at hlt
    have heq : (bellJumpBaseFamily 0).speed n = EqAll.card := rfl
    omega
  · -- `K_2`: star forests (`E ↦` connect each vertex `v ≠ blockMin E v` to `blockMin E v`)
    change (bellJumpBaseFamily 1).speed n < Nat.bell n at hlt
    let mkStar (E : SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
      { Adj := fun u v ↦ u ≠ v ∧ (u = blockMin E v ∨ v = blockMin E u)
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
    have hsub : EqAll.image mkStar ⊆
        Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ G ∈ (bellJumpBaseFamily 1).slice n := by
      intro G hG; obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hG
      have hEq : IsEquivalenceGraph E := (Finset.mem_filter.mp hE).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · -- Acyclic: in `mkStar E`, every edge has one endpoint `blockMin` and one non-`blockMin`,
        -- and every non-`blockMin` vertex has degree `1` (`blockMin E u` is its ONLY neighbor!)
        have hdeg1 : ∀ u v w : Fin n, (mkStar E).Adj u v → (mkStar E).Adj v w → u ≠ w →
            v = blockMin E v := by
          intro u v w ⟨huv, h1⟩ ⟨hvw, h2⟩ huw
          by_contra hvnot
          have h1' : u = blockMin E v := h1.resolve_right fun h ↦ by
            have := congrArg (blockMin E) h; rw [hmin_idem hEq] at this
            exact hvnot (h.trans this.symm)
          have h2' : w = blockMin E v := h2.resolve_left fun h ↦ by
            have := congrArg (blockMin E) h; rw [hmin_idem hEq] at this
            exact hvnot (h.trans this.symm)
          exact huw (h1'.trans h2'.symm)
        have hnoP3 : ∀ a b c d : Fin n, a ≠ c → b ≠ d → a ≠ d →
            (mkStar E).Adj a b → (mkStar E).Adj b c → ¬(mkStar E).Adj c d := by
          intro a b c d hac hbd _ hab hbc hcd
          have hb : b = blockMin E b := hdeg1 a b c hab hbc hac
          have hc : c = blockMin E c := hdeg1 b c d hbc hcd hbd
          rcases hbc.2 with h1 | h2
          · have : blockMin E c = c := hc.symm
            exact hbc.1 (h1.trans this)
          · exact hbc.1 (h2.trans hb.symm).symm
        intro v c hc
        have hlen3 : 3 ≤ c.length := hc.three_le_length
        rcases c with _ | ⟨hab, _ | ⟨hbc, _ | ⟨hcd, rest⟩⟩⟩
        · simp at hlen3
        · simp at hlen3
        · simp at hlen3
        · rename_i b c' d'
          have hnodup := hc.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons, List.mem_cons,
            not_or] at hnodup
          have hbd : b ≠ d' := fun h ↦ hnodup.1.2 (h ▸ SimpleGraph.Walk.start_mem_support rest)
          have hac : v ≠ c' := by
            intro hvc; subst hvc
            exact hnodup.2.1 (SimpleGraph.Walk.end_mem_support rest)
          -- Check if `d' = v`: then `v - b - c' - v` is a triangle, impossible since `b` and `c'`
          -- are both blockMin!
          by_cases hdv : v = d'
          · subst hdv
            have hb : b = blockMin E b := hdeg1 v b c' hab hbc hac
            have hc' : c' = blockMin E c' := hdeg1 b c' v hbc hcd hbd
            rcases hbc.2 with h1 | h2
            · exact hbc.1 (h1.trans hc'.symm)
            · exact hbc.1 (h2.trans hb.symm).symm
          · exact hnoP3 v b c' d' hac hbd hdv hab hbc hcd
      · intro a b c d hac hbd _ hab hbc hcd
        have hdeg1 : ∀ u v w : Fin n, (mkStar E).Adj u v → (mkStar E).Adj v w → u ≠ w →
            v = blockMin E v := by
          intro u v w ⟨_, h1⟩ ⟨_, h2⟩ huw
          by_contra hvnot
          have h1' : u = blockMin E v := h1.resolve_right fun h ↦ by
            have := congrArg (blockMin E) h; rw [hmin_idem hEq] at this
            exact hvnot (h.trans this.symm)
          have h2' : w = blockMin E v := h2.resolve_left fun h ↦ by
            have := congrArg (blockMin E) h; rw [hmin_idem hEq] at this
            exact hvnot (h.trans this.symm)
          exact huw (h1'.trans h2'.symm)
        have hb := hdeg1 a b c hab hbc hac
        have hc := hdeg1 b c d hbc hcd hbd
        rcases hbc.2 with h1 | h2
        · exact hbc.1 (h1.trans hc.symm)
        · exact hbc.1 (h2.trans hb.symm).symm
    have hinj : Set.InjOn mkStar (EqAll : Set (SimpleGraph (Fin n))) := by
      intro E₁ hE₁ E₂ hE₂ heq
      have h1 : IsEquivalenceGraph E₁ := (Finset.mem_filter.mp hE₁).2
      have h2 : IsEquivalenceGraph E₂ := (Finset.mem_filter.mp hE₂).2
      have hreach : ∀ {E : SimpleGraph (Fin n)}, IsEquivalenceGraph E →
          ∀ u v : Fin n, (mkStar E).Reachable u v ↔ u = v ∨ E.Adj u v := by
        intro E hE u v
        constructor
        · rintro ⟨w⟩
          induction w with
          | nil => exact Or.inl rfl
          | @cons x y z hxy _ ih =>
            have hxyE : x = y ∨ E.Adj x y := by
              rcases hxy.2 with h | h
              · exact ((hmin_eq hE x y).mp (by rw [h, hmin_idem hE]))
              · exact ((hmin_eq hE x y).mp (by rw [h, hmin_idem hE]))
            rcases hxyE with rfl | hxyE <;> rcases ih with rfl | hyzE
            · exact Or.inl rfl
            · exact Or.inr hyzE
            · exact Or.inr hxyE
            · by_cases hxz : x = z
              · exact Or.inl hxz
              · exact Or.inr (hE hxyE hyzE hxz)
        · intro huv
          have hbm : blockMin E u = blockMin E v := (hmin_eq hE u v).mpr huv
          have hu : (mkStar E).Reachable u (blockMin E u) := by
            by_cases h : u = blockMin E u
            · rw [← h]
            · exact SimpleGraph.Adj.reachable ⟨h, Or.inr rfl⟩
          have hv : (mkStar E).Reachable v (blockMin E v) := by
            by_cases h : v = blockMin E v
            · rw [← h]
            · exact SimpleGraph.Adj.reachable ⟨h, Or.inr rfl⟩
          exact hu.trans (hbm ▸ hv.symm)
      ext u v
      by_cases huv : u = v
      · subst huv; simp
      · have hiff : (mkStar E₁).Reachable u v ↔ (mkStar E₂).Reachable u v := by rw [heq]
        rw [hreach h1, hreach h2] at hiff
        simpa [huv] using hiff
    have hcard : Nat.bell n ≤ (bellJumpBaseFamily 1).speed n := by
      calc Nat.bell n = EqAll.card := hEqAll_card.symm
        _ = (EqAll.image mkStar).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (bellJumpBaseFamily 1).speed n := Finset.card_le_card hsub
    omega
  · -- `K_3`: `I = {blockMin E v}`, `Q = Iᶜ` (clique), each `q ∈ Q` adj only to `blockMin E q`
    change (bellJumpBaseFamily 2).speed n < Nat.bell n at hlt
    let mkK3 (E : SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
      { Adj := fun u v ↦ u ≠ v ∧
          ((u ≠ blockMin E u ∧ v ≠ blockMin E v) ∨
           (u ≠ blockMin E u ∧ v = blockMin E u) ∨
           (v ≠ blockMin E v ∧ u = blockMin E v))
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
    have hsub : EqAll.image mkK3 ⊆
        Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ G ∈ (bellJumpBaseFamily 2).slice n := by
      intro G hG; obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hG
      have hEq : IsEquivalenceGraph E := (Finset.mem_filter.mp hE).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v ↦ decide (v ≠
        blockMin E v), ?_, ?_, ?_⟩
      · intro u v huv hu hv ⟨_, h⟩
        simp only [decide_eq_false_iff_not, not_not] at hu hv
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1 hu
        · exact h1 hu
        · exact h1 hv
      · intro u v huv hu hv
        simp only [decide_eq_true_eq] at hu hv
        exact ⟨huv, Or.inl ⟨hu, hv⟩⟩
      · intro q hq
        simp only [decide_eq_true_eq] at hq
        have hsub1 : (Finset.univ.filter fun x : Fin n ↦
            decide (x ≠ blockMin E x) = false ∧ (mkK3 E).Adj q x) ⊆ {blockMin E q} := by
          intro x hx
          have ⟨hxI, _, h⟩ := (Finset.mem_filter.mp hx).2
          simp only [decide_eq_false_iff_not, not_not] at hxI
          simp only [Finset.mem_singleton]
          rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact (h2 hxI).elim
          · exact h2
          · exact (h1 hxI).elim
        exact (congrArg Finset.card (Finset.ext fun _ ↦ by simp)).trans_le
          ((Finset.card_le_card hsub1).trans (by simp))
    have hinj : Set.InjOn mkK3 (EqAll : Set (SimpleGraph (Fin n))) := by
      intro E₁ hE₁ E₂ hE₂ heq
      have h1 : IsEquivalenceGraph E₁ := (Finset.mem_filter.mp hE₁).2
      have h2 : IsEquivalenceGraph E₂ := (Finset.mem_filter.mp hE₂).2
      -- Recover `E` from `mkK3 E` via degree maximum!
      let deg (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
        (Finset.univ.filter fun w : Fin n ↦ G.Adj v w).card
      have hdeg_Q : ∀ {E : SimpleGraph (Fin n)}, IsEquivalenceGraph E →
          let Q := Finset.univ.filter fun v : Fin n ↦ v ≠ blockMin E v
          ∀ q ∈ Q, deg (mkK3 E) q = Q.card := by
        intro E hE Q q hq
        have hqQ : q ≠ blockMin E q := (Finset.mem_filter.mp hq).2
        have hbm_notQ : blockMin E q ∉ Q :=
          fun hm ↦ (Finset.mem_filter.mp hm).2 (hmin_idem hE q).symm
        have hcard_eq : deg (mkK3 E) q = (insert (blockMin E q) (Q.erase q)).card := by
          dsimp only [deg]; congr 1; ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_erase, Q, mkK3]
          constructor
          · rintro ⟨hqw, ⟨_, hwQ⟩ | ⟨_, rfl⟩ | ⟨hwQ, _⟩⟩
            · exact Or.inr ⟨hqw.symm, hwQ⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hqw.symm, hwQ⟩
          · rintro (rfl | ⟨hwq, hwQ⟩)
            · exact ⟨hqQ, Or.inr (Or.inl ⟨hqQ, rfl⟩)⟩
            · exact ⟨hwq.symm, Or.inl ⟨hqQ, hwQ⟩⟩
        rw [hcard_eq, Finset.card_insert_of_notMem (fun hm ↦ hbm_notQ (Finset.mem_of_mem_erase hm)),
          Finset.card_erase_of_mem hq]
        have hpos : 0 < Q.card := Finset.card_pos.mpr ⟨q, hq⟩
        omega
      have hdeg_I_mem : ∀ {E : SimpleGraph (Fin n)}, IsEquivalenceGraph E →
          let Q := Finset.univ.filter fun v : Fin n ↦ v ≠ blockMin E v
          ∀ x ∉ Q, ∀ w : Fin n, (mkK3 E).Adj x w ↔ w ∈ Q ∧ blockMin E w = x := by
        intro E _ Q x hx w
        have hxI : x = blockMin E x := by
          by_contra hne; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q, mkK3]
        constructor
        · rintro ⟨_, ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨hwQ, hxeq⟩⟩
          · exact (h1' hxI).elim
          · exact (h1' hxI).elim
          · exact ⟨hwQ, hxeq.symm⟩
        · rintro ⟨hwQ, hxeq⟩
          exact ⟨fun h ↦ hwQ (h ▸ hxeq.symm), Or.inr (Or.inr ⟨hwQ, hxeq.symm⟩)⟩
      have hdeg_I : ∀ {E : SimpleGraph (Fin n)}, IsEquivalenceGraph E →
          let Q := Finset.univ.filter fun v : Fin n ↦ v ≠ blockMin E v
          ∀ x ∉ Q, deg (mkK3 E) x = (Q.filter fun q ↦ blockMin E q = x).card := by
        intro E hE Q x hx
        dsimp only [deg]; congr 1; ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hdeg_I_mem hE x hx w
      -- Check: either `G` is a clique + isolated vertices (`|Q| = 0` or `≤ 1` non-singleton block),
      -- or `Q` is uniquely `{v | deg v = max_deg}`!
      have hQ_recover : ∀ {E : SimpleGraph (Fin n)}, IsEquivalenceGraph E →
          ∀ u v : Fin n, u ≠ v →
            (E.Adj u v ↔
              (∃ w, 0 < deg (mkK3 E) w ∧ deg (mkK3 E) w < (Finset.univ.sup (deg (mkK3 E)))) ∧
                (let Q := Finset.univ.filter fun z ↦ deg (mkK3 E) z = Finset.univ.sup (deg (mkK3 E))
                 (u ∈ Q ∧ v ∈ Q ∧ ∃ x ∉ Q, (mkK3 E).Adj u x ∧ (mkK3 E).Adj v x) ∨
                 (u ∈ Q ∧ v ∉ Q ∧ (mkK3 E).Adj u v) ∨
                 (u ∉ Q ∧ v ∈ Q ∧ (mkK3 E).Adj u v)) ∨
              (¬∃ w, 0 < deg (mkK3 E) w ∧ deg (mkK3 E) w < (Finset.univ.sup (deg (mkK3 E)))) ∧
                (mkK3 E).Adj u v) := by
        intro E hE u v huv
        let Q := Finset.univ.filter fun z : Fin n ↦ z ≠ blockMin E z
        have hI_le : ∀ x ∉ Q, deg (mkK3 E) x ≤ Q.card := fun x hx ↦ by
          rw [hdeg_I hE x hx]
          exact Finset.card_le_card (Finset.filter_subset _ _)
        by_cases hmult : ∃ x ∉ Q, 0 < deg (mkK3 E) x ∧ deg (mkK3 E) x < Q.card
        · -- Multiple non-singleton blocks: `sup deg = Q.card`, and `Q = {z | deg z = Q.card}`!
          have hQne : Q.Nonempty := by
            obtain ⟨x, hx, hpos, _⟩ := hmult
            have hle := hI_le x hx; exact Finset.card_pos.mp (by omega)
          have hsup : Finset.univ.sup (deg (mkK3 E)) = Q.card := by
            refine le_antisymm (Finset.sup_le fun z _ ↦ ?_) ?_
            · by_cases hz : z ∈ Q
              · exact (hdeg_Q hE z hz).le
              · exact hI_le z hz
            · obtain ⟨q, hq⟩ := hQne
              exact (hdeg_Q hE q hq).symm.trans_le
                (Finset.le_sup (f := deg (mkK3 E)) (Finset.mem_univ q))
          have hQeq : (Finset.univ.filter fun z ↦ deg (mkK3 E) z = Finset.univ.sup (deg (mkK3 E))) =
            Q := by
            ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsup]
            constructor
            · intro hdz; by_contra hzQ
              -- If `deg z = Q.card`, then ALL of `Q` has `blockMin = z`, contradicting `hmult`!
              have hall : Q.filter (fun q ↦ blockMin E q = z) = Q :=
                Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
                  rw [← hdeg_I hE z hzQ]; exact hdz.ge)
              obtain ⟨x, hxQ, hpos, hltQ⟩ := hmult
              have hne : (Q.filter fun q ↦ blockMin E q = x).Nonempty :=
                Finset.card_pos.mp (by rw [← hdeg_I hE x hxQ]; exact hpos)
              obtain ⟨q, hq⟩ := hne
              have hqx : blockMin E q = x := (Finset.mem_filter.mp hq).2
              have hqz_mem : q ∈ Q.filter (fun q ↦ blockMin E q = z) := by
                rw [hall]; exact (Finset.mem_filter.mp hq).1
              have hqz : blockMin E q = z := (Finset.mem_filter.mp hqz_mem).2
              have hxz : x = z := hqx.symm.trans hqz
              rw [hxz] at hltQ; omega
            · exact hdeg_Q hE z
          have hex : ∃ w, 0 < deg (mkK3 E) w ∧ deg (mkK3 E) w < Finset.univ.sup (deg (mkK3 E)) := by
            obtain ⟨x, _, h1', h2'⟩ := hmult; exact ⟨x, h1', hsup.symm ▸ h2'⟩
          simp only [hex, true_and, not_true_eq_false, false_and, or_false, hQeq]
          have hbm_adj : ∀ q ∈ Q, ∀ x ∉ Q, (mkK3 E).Adj q x ↔ blockMin E q = x := fun q hq x hx ↦ by
            rw [(mkK3 E).adj_comm, hdeg_I_mem hE x hx q]
            exact ⟨And.right, fun h ↦ ⟨hq, h⟩⟩
          have hE_bm : E.Adj u v ↔ blockMin E u = blockMin E v := by
            have := (hmin_eq hE u v).symm; simpa [huv] using this
          rw [hE_bm]
          by_cases hu : u ∈ Q <;> by_cases hv : v ∈ Q
          · simp only [hu, hv, not_true_eq_false, and_false, false_and, or_false, true_and]
            constructor
            · intro hbm
              have hnotQ : blockMin E u ∉ Q := fun hm ↦
                (Finset.mem_filter.mp hm).2 (hmin_idem hE u).symm
              exact ⟨blockMin E u, hnotQ, (hbm_adj u hu _ hnotQ).mpr rfl,
                (hbm_adj v hv _ hnotQ).mpr hbm.symm⟩
            · rintro ⟨x, hxQ, hux, hvx⟩
              exact ((hbm_adj u hu x hxQ).mp hux).trans ((hbm_adj v hv x hxQ).mp hvx).symm
          · have hvI : v = blockMin E v := by
              by_contra h; exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp only [hu, hv, not_false_eq_true, not_true_eq_false, and_false, false_and,
              or_false, false_or, true_and]
            rw [hbm_adj u hu v hv, ← hvI]
          · have huI : u = blockMin E u := by
              by_contra h; exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp only [hu, hv, not_false_eq_true, not_true_eq_false, and_false, false_and,
              false_or, true_and]
            rw [(mkK3 E).adj_comm, hbm_adj v hv u hu, ← huI, eq_comm]
          · have huI : u = blockMin E u := by
              by_contra h; exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hvI : v = blockMin E v := by
              by_contra h; exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp only [hu, hv, false_and, not_false_eq_true, true_and, and_false, or_self,
              iff_false]
            rw [← huI, ← hvI]; exact huv
        · -- `≤ 1` non-singleton block: `mkK3 E = E`!
          push Not at hmult
          have hno : ¬∃ w, 0 < deg (mkK3 E) w ∧
            deg (mkK3 E) w < Finset.univ.sup (deg (mkK3 E)) := by
            rintro ⟨w, hwpos, hwlt⟩
            have hQne : Q.Nonempty := by
              by_contra hemp
              have hQe : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
              have hwI : w ∉ Q := by simp [hQe]
              have := hI_le w hwI; simp [hQe] at this; omega
            have hsup : Finset.univ.sup (deg (mkK3 E)) = Q.card := by
              refine le_antisymm (Finset.sup_le fun z _ ↦ ?_) ?_
              · by_cases hz : z ∈ Q
                · exact (hdeg_Q hE z hz).le
                · exact hI_le z hz
              · obtain ⟨q, hq⟩ := hQne
                exact (hdeg_Q hE q hq).symm.trans_le
                  (Finset.le_sup (f := deg (mkK3 E)) (Finset.mem_univ q))
            rw [hsup] at hwlt
            by_cases hwQ : w ∈ Q
            · have hdw := hdeg_Q hE w hwQ; change deg (mkK3 E) w = Q.card at hdw; omega
            · have := hmult w hwQ hwpos; omega
          simp only [hno, false_and, not_false_eq_true, true_and, false_or]
          -- Show `E.Adj u v ↔ (mkK3 E).Adj u v` when all of `Q` shares a single `blockMin`!
          have hall_same : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, blockMin E q₁ = blockMin E q₂ := by
            intro q₁ hq₁ q₂ hq₂
            let x₁ := blockMin E q₁
            have hx₁Q : x₁ ∉ Q := fun hm ↦ (Finset.mem_filter.mp hm).2 (hmin_idem hE q₁).symm
            have hx₁pos : 0 < deg (mkK3 E) x₁ := by
              rw [hdeg_I hE x₁ hx₁Q]
              exact Finset.card_pos.mpr ⟨q₁, Finset.mem_filter.mpr ⟨hq₁, rfl⟩⟩
            have hx₁eq : Q.filter (fun q ↦ blockMin E q = x₁) = Q :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
                rw [← hdeg_I hE x₁ hx₁Q]; exact hmult x₁ hx₁Q hx₁pos)
            have hq2_mem : q₂ ∈ Q.filter (fun q ↦ blockMin E q = x₁) := by rw [hx₁eq]; exact hq₂
            exact (Finset.mem_filter.mp hq2_mem).2.symm
          have hE_bm : E.Adj u v ↔ blockMin E u = blockMin E v := by
            have := (hmin_eq hE u v).symm; simpa [huv] using this
          rw [hE_bm]
          change blockMin E u = blockMin E v ↔ u ≠ v ∧
            ((u ≠ blockMin E u ∧ v ≠ blockMin E v) ∨
             (u ≠ blockMin E u ∧ v = blockMin E u) ∨
             (v ≠ blockMin E v ∧ u = blockMin E v))
          simp only [huv, ne_eq, not_false_eq_true, true_and]
          constructor
          · intro hbm
            by_cases hu : u = blockMin E u <;> by_cases hv : v = blockMin E v
            · exact (huv (hu.trans (hbm.trans hv.symm))).elim
            · exact Or.inr (Or.inr ⟨hv, hu.trans hbm⟩)
            · exact Or.inr (Or.inl ⟨hu, hv.trans hbm.symm⟩)
            · exact Or.inl ⟨hu, hv⟩
          · rintro (⟨hu, hv⟩ | ⟨_, h2⟩ | ⟨_, h2⟩)
            · exact hall_same u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
                v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
            · rw [h2, hmin_idem hE]
            · rw [h2, hmin_idem hE]
      ext u v
      by_cases huv : u = v
      · subst huv; simp
      · rw [hQ_recover h1 u v huv, hQ_recover h2 u v huv, heq]
    have hcard : Nat.bell n ≤ (bellJumpBaseFamily 2).speed n := by
      calc Nat.bell n = EqAll.card := hEqAll_card.symm
        _ = (EqAll.image mkK3).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (bellJumpBaseFamily 2).speed n := Finset.card_le_card hsub
    omega
  · -- `K_4`: on partitions with `≥ 3` blocks and `≥ 1` non-singleton block, choosing `min` or
    -- `max` of the first non-singleton block as the clique representative yields 2 distinct `K_4`
    -- graphs!
    change (bellJumpBaseFamily 3).speed n < Nat.bell n at hlt
    let Good := EqAll.filter fun E ↦
      3 ≤ (Finset.univ.image (blockMin E)).card ∧ (Finset.univ.image (blockMin E)).card < n
    -- Bound bad partitions `|EqAll \ Good| ≤ 2^(n - 1) + 1`
    have hbad_le : (EqAll \ Good).card ≤ 2 ^ n + 1 := by
      let B2 := EqAll.filter fun E ↦ (Finset.univ.image (blockMin E)).card ≤ 2
      let Bn := EqAll.filter fun E ↦ (Finset.univ.image (blockMin E)).card = n
      have hsub_bad : EqAll \ Good ⊆ B2 ∪ Bn := fun E hE ↦ by
        have ⟨hEq, hnG⟩ := Finset.mem_sdiff.mp hE
        have hle_n : (Finset.univ.image (blockMin E)).card ≤ n :=
          (Finset.card_image_le).trans (by simp)
        simp only [Good, B2, Bn, Finset.mem_union, Finset.mem_filter, hEq, true_and] at hnG ⊢
        omega
      have hB2_le : B2.card ≤ 2 ^ n := by
        -- Each `E ∈ B2` has `≤ 2` blocks, so determined by `{v | blockMin E v = 0} : Finset (Fin
        -- n)`
        let f (E : SimpleGraph (Fin n)) : Finset (Fin n) :=
          Finset.univ.filter fun v : Fin n ↦ blockMin E v = ⟨0, by omega⟩
        have hinjB : Set.InjOn f (B2 : Set (SimpleGraph (Fin n))) := by
          intro E₁ hE₁ E₂ hE₂ hfeq
          have h1 : IsEquivalenceGraph E₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hE₁).1).2
          have h2 : IsEquivalenceGraph E₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hE₂).1).2
          have hc1 : (Finset.univ.image (blockMin E₁)).card ≤ 2 := (Finset.mem_filter.mp hE₁).2
          have hc2 : (Finset.univ.image (blockMin E₂)).card ≤ 2 := (Finset.mem_filter.mp hE₂).2
          have hzero : ∀ {E : SimpleGraph (Fin n)}, IsEquivalenceGraph E →
              blockMin E ⟨0, by omega⟩ = ⟨0, by omega⟩ := fun {E} _ ↦ by
            apply Fin.ext; dsimp
            have hle := Finset.min'_le
              (Finset.univ.filter fun w : Fin n ↦
                w = (⟨0, by omega⟩ : Fin n) ∨ E.Adj ⟨0, by omega⟩ w)
              (⟨0, by omega⟩ : Fin n)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
            exact Nat.eq_zero_of_le_zero hle
          have hsame2 : ∀ {E : SimpleGraph (Fin n)}, IsEquivalenceGraph E →
              (Finset.univ.image (blockMin E)).card ≤ 2 →
              ∀ u v : Fin n, blockMin E u = blockMin E v ↔ (u ∈ f E ↔ v ∈ f E) := by
            intro E hE hc u v
            constructor
            · intro h; simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, h]
            · intro hiff
              by_cases hu : u ∈ f E
              · have hv : v ∈ f E := hiff.mp hu
                exact (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
              · have hv : v ∉ f E := fun h ↦ hu (hiff.mpr h)
                have hu0 : blockMin E u ≠ ⟨0, by omega⟩ :=
                  fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                have hv0 : blockMin E v ≠ ⟨0, by omega⟩ :=
                  fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                have h0mem : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ.image (blockMin E) :=
                  Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, hzero hE⟩
                by_contra hne
                have hsub3 : ({⟨0, by omega⟩, blockMin E u, blockMin E v} : Finset (Fin n)) ⊆
                    Finset.univ.image (blockMin E) := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl
                  · exact h0mem
                  · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
                  · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
                have hc3 : ({⟨0, by omega⟩, blockMin E u, blockMin E v} : Finset (Fin n)).card =
                  3 := by
                  rw [Finset.card_insert_of_notMem (by simp [hu0.symm, hv0.symm]),
                    Finset.card_pair hne]
                have := Finset.card_le_card hsub3; omega
          ext u v
          by_cases huv : u = v
          · subst huv; simp
          · have e1 : E₁.Adj u v ↔ blockMin E₁ u = blockMin E₁ v := by
              have := (hmin_eq h1 u v).symm; simpa [huv] using this
            have e2 : E₂.Adj u v ↔ blockMin E₂ u = blockMin E₂ v := by
              have := (hmin_eq h2 u v).symm; simpa [huv] using this
            rw [e1, e2, hsame2 h1 hc1, hsame2 h2 hc2, hfeq]
        calc B2.card = (B2.image f).card := (Finset.card_image_of_injOn hinjB).symm
          _ ≤ (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_le_univ _
          _ = 2 ^ n := by simp
      have hBn_le : Bn.card ≤ 1 := Finset.card_le_one.mpr fun E₁ hE₁ E₂ hE₂ ↦ by
        have hbot : ∀ E ∈ Bn, E = ⊥ := fun E hE ↦ by
          have hEq := (Finset.mem_filter.mp (Finset.mem_filter.mp hE).1).2
          have hcn : (Finset.univ.image (blockMin E)).card = n := (Finset.mem_filter.mp hE).2
          have hinj_bm : Function.Injective (blockMin E) := by
            have hsurj : Finset.univ.image (blockMin E) = Finset.univ :=
              Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hcn])
            exact Finite.injective_iff_surjective.mpr fun y ↦ by
              obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (hsurj.symm ▸ Finset.mem_univ y)
              exact ⟨x, hx⟩
          ext u v; simp only [SimpleGraph.bot_adj, iff_false]
          intro hadj; exact hadj.ne (hinj_bm ((hmin_eq hEq u v).mpr (Or.inr hadj)))
        rw [hbot E₁ hE₁, hbot E₂ hE₂]
      exact (Finset.card_le_card hsub_bad).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add hB2_le hBn_le))
    -- Construct 2 distinct `K_4` graphs from each `E ∈ Good` (bit `b = false` uses `min`, `b =
    -- true`
    -- swaps the first non-singleton block's representative from `min` to `max`)
    let repFor (E : SimpleGraph (Fin n)) (b : Bool) (v : Fin n) : Fin n :=
      let nonSing := Finset.univ.filter fun u : Fin n ↦ u ≠ blockMin E u
      if hne : nonSing.Nonempty then
        let c0 := blockMin E (nonSing.min' hne)
        let B0 := Finset.univ.filter fun w : Fin n ↦ blockMin E w = c0
        if b = true ∧ blockMin E v = c0 then
          B0.max' ⟨nonSing.min' hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        else blockMin E v
      else blockMin E v
    let mkK4 (p : SimpleGraph (Fin n) × Bool) : SimpleGraph (Fin n) :=
      { Adj := fun u v ↦ u ≠ v ∧
          ((u = repFor p.1 p.2 u ∧ v = repFor p.1 p.2 v) ∨
           (u ≠ repFor p.1 p.2 u ∧ v = repFor p.1 p.2 u) ∨
           (v ≠ repFor p.1 p.2 v ∧ u = repFor p.1 p.2 v))
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
    have hrep_props : ∀ E ∈ Good, ∀ b : Bool,
        (∀ u v, repFor E b u = repFor E b v ↔ blockMin E u = blockMin E v) ∧
        (∀ v, repFor E b (repFor E b v) = repFor E b v) ∧
        3 ≤ (Finset.univ.filter fun v : Fin n ↦ v = repFor E b v).card := by
      intro E hE b
      have hEq := (Finset.mem_filter.mp (Finset.mem_filter.mp hE).1).2
      have ⟨h3, hlt_n⟩ := (Finset.mem_filter.mp hE).2
      let nonSing := Finset.univ.filter fun u : Fin n ↦ u ≠ blockMin E u
      have hne : nonSing.Nonempty := by
        by_contra hemp
        have hall : ∀ u : Fin n, blockMin E u = u := fun u ↦ by
          by_contra h; exact hemp ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm h⟩⟩
        have : Finset.univ.image (blockMin E) = Finset.univ := by
          ext u; simp [hall]
        rw [this, Finset.card_univ, Fintype.card_fin] at hlt_n; omega
      let c0 := blockMin E (nonSing.min' hne)
      let B0 := Finset.univ.filter fun w : Fin n ↦ blockMin E w = c0
      let m0 := B0.max' ⟨nonSing.min' hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hm0_bm : blockMin E m0 = c0 := (Finset.mem_filter.mp (Finset.max'_mem B0 _)).2
      have hbm_of_rep : ∀ v, blockMin E (repFor E b v) = blockMin E v := fun v ↦ by
        have hne' : (Finset.univ.filter fun u : Fin n ↦ u ≠ blockMin E u).Nonempty := hne
        dsimp only [repFor]; simp only [hne', ↓reduceDIte]
        split_ifs with h
        · exact hm0_bm.trans h.2.symm
        · exact hmin_idem hEq v
      have h1 : ∀ u v, repFor E b u = repFor E b v ↔ blockMin E u = blockMin E v := fun u v ↦ by
        have hne' : (Finset.univ.filter fun u : Fin n ↦ u ≠ blockMin E u).Nonempty := hne
        constructor
        · intro heq; rw [← hbm_of_rep u, ← hbm_of_rep v, heq]
        · intro heq; dsimp only [repFor]; simp only [hne', ↓reduceDIte, heq]
      have h2 : ∀ v, repFor E b (repFor E b v) = repFor E b v := fun v ↦ (h1 _ _).mpr (hbm_of_rep v)
      have h3' : 3 ≤ (Finset.univ.filter fun v : Fin n ↦ v = repFor E b v).card := by
        have heq_im : (Finset.univ.filter fun v : Fin n ↦ v = repFor E b v) =
          Finset.univ.image (repFor E b) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun h ↦ ⟨v, h.symm⟩, fun ⟨w, hw⟩ ↦ by rw [← hw, h2 w]⟩
        rw [heq_im]
        have hcard_eq : (Finset.univ.image (repFor E b)).card =
          (Finset.univ.image (blockMin E)).card := by
          refine Finset.card_bij (fun r _ ↦ blockMin E r)
            (fun r _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
            (fun r₁ hr₁ r₂ hr₂ heq ↦ by
              obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hr₁
              obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hr₂
              rw [hbm_of_rep, hbm_of_rep] at heq
              exact (h1 u₁ u₂).mpr heq)
            (fun c hc ↦ by
              obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hc
              exact ⟨repFor E b u, Finset.mem_image_of_mem _ (Finset.mem_univ _), hbm_of_rep u⟩)
        omega
      exact ⟨h1, h2, h3'⟩
    have hsub : (Good ×ˢ ({false, true} : Finset Bool)).image mkK4 ⊆
        Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ G ∈ (bellJumpBaseFamily 3).slice n := by
      intro G hG; obtain ⟨⟨E, b⟩, hp, rfl⟩ := Finset.mem_image.mp hG
      have hE := (Finset.mem_product.mp hp).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v ↦ decide (v =
        repFor E b v), ?_, ?_, ?_⟩
      · intro u v huv hu hv ⟨_, h⟩
        simp only [decide_eq_false_iff_not] at hu hv
        rcases h with ⟨h1', _⟩ | ⟨_, h2'⟩ | ⟨_, h2'⟩
        · exact hu h1'
        · have hid := (hrep_props E hE b).2.1 u; rw [← h2'] at hid; exact hv hid.symm
        · have hid := (hrep_props E hE b).2.1 v; rw [← h2'] at hid; exact hu hid.symm
      · intro u v huv hu hv
        simp only [decide_eq_true_eq] at hu hv
        exact ⟨huv, Or.inl ⟨hu, hv⟩⟩
      · intro x hx
        simp only [decide_eq_false_iff_not] at hx
        have hsub1 : (Finset.univ.filter fun q : Fin n ↦
            decide (q = repFor E b q) = true ∧ (mkK4 (E, b)).Adj x q) ⊆ {repFor E b x} := by
          intro q hq
          have ⟨hqQ, _, h⟩ := (Finset.mem_filter.mp hq).2
          simp only [decide_eq_true_eq] at hqQ
          simp only [Finset.mem_singleton]
          rcases h with ⟨h1', _⟩ | ⟨_, h2'⟩ | ⟨h1', _⟩
          · exact (hx h1').elim
          · exact h2'
          · exact (h1' hqQ).elim
        exact (congrArg Finset.card (Finset.ext fun _ ↦ by simp)).trans_le
          ((Finset.card_le_card hsub1).trans (by simp))
    let Dom4 : Finset (SimpleGraph (Fin n) × Bool) := Good ×ˢ ({false, true} : Finset Bool)
    have hinj : Set.InjOn mkK4 (Dom4 : Set (SimpleGraph (Fin n) × Bool)) := by
      rintro ⟨E₁, b₁⟩ hp₁ ⟨E₂, b₂⟩ hp₂ heq
      have hE₁ := (Finset.mem_product.mp (Finset.mem_coe.mp hp₁)).1
      have hE₂ := (Finset.mem_product.mp (Finset.mem_coe.mp hp₂)).1
      have hEq1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hE₁).1).2
      have hEq2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hE₂).1).2
      -- In `mkK4 (E, b)`, `Q = {v | v = repFor E b v}` has `|Q| ≥ 3`, so every `q ∈ Q` has degree
      -- `≥ 2`,
      -- while every `x ∉ Q` has degree `= 1` (unique neighbor `repFor E b x`)!
      have hdeg_iff : ∀ E ∈ Good, ∀ b : Bool, ∀ v : Fin n,
          2 ≤ (Finset.univ.filter fun w : Fin n ↦ (mkK4 (E, b)).Adj v w).card ↔
            v = repFor E b v := by
        intro E hE b v
        obtain ⟨_, hidem, h3⟩ := hrep_props E hE b
        constructor
        · intro hge; by_contra hne
          have hsub1 : (Finset.univ.filter fun w : Fin n ↦ (mkK4 (E,
            b)).Adj v w) ⊆ {repFor E b v} := by
            intro w hw
            have ⟨_, h⟩ := (Finset.mem_filter.mp hw).2
            simp only [Finset.mem_singleton]
            rcases h with ⟨h1', _⟩ | ⟨_, h2'⟩ | ⟨_, hveq⟩
            · exact (hne h1').elim
            · exact h2'
            · have h1 := hidem w; rw [← hveq] at h1; exact (hne h1.symm).elim
          have := Finset.card_le_card hsub1; simp at this; omega
        · intro hvQ
          let Q := Finset.univ.filter fun z : Fin n ↦ z = repFor E b z
          change 3 ≤ Q.card at h3
          have hvmem : v ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvQ⟩
          have hsubQ : Q.erase v ⊆ Finset.univ.filter fun w : Fin n ↦ (mkK4 (E, b)).Adj v w :=
            fun w hw ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.ne_of_mem_erase hw).symm,
              Or.inl ⟨hvQ, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2⟩⟩
          have := Finset.card_le_card hsubQ
          rw [Finset.card_erase_of_mem hvmem] at this; omega
      have hQ_same : ∀ v : Fin n, v = repFor E₁ b₁ v ↔ v = repFor E₂ b₂ v := fun v ↦ by
        have hceq : (Finset.univ.filter fun w : Fin n ↦ (mkK4 (E₁, b₁)).Adj v w).card =
            (Finset.univ.filter fun w : Fin n ↦ (mkK4 (E₂, b₂)).Adj v w).card := by
          congr 1; ext w; simp [heq]
        rw [← hdeg_iff E₁ hE₁ b₁ v, ← hdeg_iff E₂ hE₂ b₂ v, hceq]
      have hrep_same : ∀ v : Fin n, repFor E₁ b₁ v = repFor E₂ b₂ v := fun v ↦ by
        by_cases hv : v = repFor E₁ b₁ v
        · exact hv.symm.trans ((hQ_same v).mp hv)
        · have hv2 : v ≠ repFor E₂ b₂ v := fun h ↦ hv ((hQ_same v).mpr h)
          have hadj1 : (mkK4 (E₁, b₁)).Adj v (repFor E₁ b₁ v) :=
            ⟨hv, Or.inr (Or.inl ⟨hv, rfl⟩)⟩
          rw [heq] at hadj1
          rcases hadj1.2 with ⟨h1', _⟩ | ⟨_, h2'⟩ | ⟨h1', _⟩
          · exact (hv2 h1').elim
          · exact h2'
          · exact (h1' ((hQ_same _).mp ((hrep_props E₁ hE₁ b₁).2.1 v).symm)).elim
      have hE_eq : E₁ = E₂ := by
        ext u v
        by_cases huv : u = v
        · subst huv; simp
        · have e1 : E₁.Adj u v ↔ blockMin E₁ u = blockMin E₁ v := by
            have := (hmin_eq hEq1 u v).symm; simpa [huv] using this
          have e2 : E₂.Adj u v ↔ blockMin E₂ u = blockMin E₂ v := by
            have := (hmin_eq hEq2 u v).symm; simpa [huv] using this
          rw [e1, e2, ← (hrep_props E₁ hE₁ b₁).1, ← (hrep_props E₂ hE₂ b₂).1,
            hrep_same u, hrep_same v]
      subst hE_eq
      have hb_eq : b₁ = b₂ := by
        by_contra hne_b
        have hlt_n := (Finset.mem_filter.mp hE₁).2.2
        let nonSing := Finset.univ.filter fun u : Fin n ↦ u ≠ blockMin E₁ u
        have hne : nonSing.Nonempty := by
          by_contra hemp
          have hall : ∀ u : Fin n, blockMin E₁ u = u := fun u ↦ by
            by_contra h; exact hemp ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm h⟩⟩
          have : Finset.univ.image (blockMin E₁) = Finset.univ := by ext u; simp [hall]
          rw [this, Finset.card_univ, Fintype.card_fin] at hlt_n; omega
        let u0 := nonSing.min' hne
        have hu0_gt : blockMin E₁ u0 < u0 :=
          lt_of_le_of_ne (Finset.min'_le _ u0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inl rfl⟩))
            (Finset.mem_filter.mp (Finset.min'_mem nonSing hne)).2.symm
        let B0 := Finset.univ.filter fun w : Fin n ↦ blockMin E₁ w = blockMin E₁ u0
        let m0 := B0.max' ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have hm0_ge : u0 ≤ m0 :=
          Finset.le_max' B0 u0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        have hm0_ne : m0 ≠ blockMin E₁ u0 := ne_of_gt (lt_of_lt_of_le hu0_gt hm0_ge)
        have hne' : (Finset.univ.filter fun u : Fin n ↦ u ≠ blockMin E₁ u).Nonempty := hne
        have hF : repFor E₁ false u0 = blockMin E₁ u0 := by
          dsimp only [repFor]
          simp only [hne', ↓reduceDIte, Bool.false_eq_true, false_and, ↓reduceIte]
        have hT : repFor E₁ true u0 = m0 := by
          dsimp only [repFor]
          simp only [hne', ↓reduceDIte, true_and]
          split_ifs with h
          · rfl
          · exact (h rfl).elim
        have hr := hrep_same u0
        cases b₁ <;> cases b₂
        · exact hne_b rfl
        · rw [hF, hT] at hr; exact hm0_ne hr.symm
        · rw [hF, hT] at hr; exact hm0_ne hr
        · exact hne_b rfl
      exact Prod.ext rfl hb_eq
    have hcard_good : 2 * Good.card ≤ (bellJumpBaseFamily 3).speed n := by
      have h1 : (Dom4.image mkK4).card ≤ (bellJumpBaseFamily 3).speed n := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj] at h1
      dsimp only [Dom4] at h1
      rw [Finset.card_product, Finset.card_pair (by decide), mul_comm] at h1
      exact h1
    have hgood_ge : Nat.bell n - (2 ^ n + 1) ≤ Good.card := by
      have hsubG : Good ⊆ EqAll := Finset.filter_subset _ _
      have := Finset.card_sdiff_of_subset hsubG
      omega
    have hbell_big := two_pow_add_two_le_bell hn8
    have hpow_step : 2 * (2 ^ n + 1) ≤ 2 ^ (n + 2) := by
      have : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; ring
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    omega
  · -- `K_5`: work in `K_5ᶜ` (same speed): partitions with `≥ 3` blocks and `≥ 2` non-singletons
    -- give `≥ 4` representative sets `I₁`, and the bipartite complement `x ∈ I₁ ~ y ∈ I₂ ↔ block x
    -- ≠ block y`
    -- is connected bipartite (at most 2-to-1!), yielding `≥ 2 * |Good|` distinct graphs in `K_5ᶜ`!
    change (bellJumpBaseFamily 4).speed n < Nat.bell n at hlt
    rw [← speed_complGraphFamily (bellJumpBaseFamily 4) n] at hlt
    let Good := EqAll.filter fun E ↦
      3 ≤ (Finset.univ.image (blockMin E)).card ∧
      2 ≤ ((Finset.univ.image (blockMin E)).filter fun c ↦
        2 ≤ (Finset.univ.filter fun w : Fin n ↦ blockMin E w = c).card).card
    -- Bound bad partitions `|EqAll \ Good| ≤ 2 ^ n + 2 ^ n`
    have hbad_le : (EqAll \ Good).card ≤ 2 ^ (n + 1) := by
      let B2 := EqAll.filter fun E ↦ (Finset.univ.image (blockMin E)).card ≤ 2
      let B1 := EqAll.filter fun E ↦
        ((Finset.univ.image (blockMin E)).filter fun c ↦
          2 ≤ (Finset.univ.filter fun w : Fin n ↦ blockMin E w = c).card).card ≤ 1
      have hsub_bad : EqAll \ Good ⊆ B2 ∪ B1 := fun E hE ↦ by
        have ⟨hEq, hnG⟩ := Finset.mem_sdiff.mp hE
        simp only [Good, B2, B1, Finset.mem_union, Finset.mem_filter, hEq, true_and] at hnG ⊢
        omega
      have hB2_le : B2.card ≤ 2 ^ n := by
        let f (E : SimpleGraph (Fin n)) : Finset (Fin n) :=
          Finset.univ.filter fun v : Fin n ↦ blockMin E v = ⟨0, by omega⟩
        have hinjB : Set.InjOn f (B2 : Set (SimpleGraph (Fin n))) := by
          intro E₁ hE₁ E₂ hE₂ hfeq
          have h1 : IsEquivalenceGraph E₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hE₁).1).2
          have h2 : IsEquivalenceGraph E₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hE₂).1).2
          have hc1 : (Finset.univ.image (blockMin E₁)).card ≤ 2 := (Finset.mem_filter.mp hE₁).2
          have hc2 : (Finset.univ.image (blockMin E₂)).card ≤ 2 := (Finset.mem_filter.mp hE₂).2
          have hzero : ∀ {E : SimpleGraph (Fin n)}, IsEquivalenceGraph E →
              blockMin E ⟨0, by omega⟩ = ⟨0, by omega⟩ := fun {E} _ ↦ by
            apply Fin.ext; dsimp
            exact Nat.eq_zero_of_le_zero (Finset.min'_le _ (⟨0, by omega⟩ : Fin n)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩))
          have hsame2 : ∀ {E : SimpleGraph (Fin n)}, IsEquivalenceGraph E →
              (Finset.univ.image (blockMin E)).card ≤ 2 →
              ∀ u v : Fin n, blockMin E u = blockMin E v ↔ (u ∈ f E ↔ v ∈ f E) := by
            intro E hE hc u v
            constructor
            · intro h; simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, h]
            · intro hiff
              by_cases hu : u ∈ f E
              · exact (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp (hiff.mp hu)).2.symm
              · have hv : v ∉ f E := fun h ↦ hu (hiff.mpr h)
                have hu0 : blockMin E u ≠ ⟨0, by omega⟩ :=
                  fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                have hv0 : blockMin E v ≠ ⟨0, by omega⟩ :=
                  fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                by_contra hne
                have hsub3 : ({⟨0, by omega⟩, blockMin E u, blockMin E v} : Finset (Fin n)) ⊆
                    Finset.univ.image (blockMin E) := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl
                  · exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, hzero hE⟩
                  · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
                  · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
                have hc3 : ({⟨0, by omega⟩, blockMin E u, blockMin E v} : Finset (Fin n)).card =
                  3 := by
                  rw [Finset.card_insert_of_notMem (by simp [hu0.symm, hv0.symm]),
                    Finset.card_pair hne]
                have := Finset.card_le_card hsub3; omega
          ext u v
          by_cases huv : u = v
          · subst huv; simp
          · have e1 : E₁.Adj u v ↔ blockMin E₁ u = blockMin E₁ v := by
              have := (hmin_eq h1 u v).symm; simpa [huv] using this
            have e2 : E₂.Adj u v ↔ blockMin E₂ u = blockMin E₂ v := by
              have := (hmin_eq h2 u v).symm; simpa [huv] using this
            rw [e1, e2, hsame2 h1 hc1, hsame2 h2 hc2, hfeq]
        calc B2.card = (B2.image f).card := (Finset.card_image_of_injOn hinjB).symm
          _ ≤ (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_le_univ _
          _ = 2 ^ n := by simp
      have hB1_le : B1.card ≤ 2 ^ n := by
        -- Each `E ∈ B1` has `≤ 1` non-singleton block, uniquely determined by `{v | ∃ w, E.Adj v
        -- w}`
        let f (E : SimpleGraph (Fin n)) : Finset (Fin n) :=
          Finset.univ.filter fun v : Fin n ↦ ∃ w : Fin n, E.Adj v w
        have hinj1 : Set.InjOn f (B1 : Set (SimpleGraph (Fin n))) := by
          intro E₁ hE₁ E₂ hE₂ hfeq
          have h1 : IsEquivalenceGraph E₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hE₁).1).2
          have h2 : IsEquivalenceGraph E₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hE₂).1).2
          have hc1 := (Finset.mem_filter.mp hE₁).2
          have hc2 := (Finset.mem_filter.mp hE₂).2
          have hcl : ∀ {E : SimpleGraph (Fin n)}, IsEquivalenceGraph E →
              ((Finset.univ.image (blockMin E)).filter fun c ↦
                2 ≤ (Finset.univ.filter fun w : Fin n ↦ blockMin E w = c).card).card ≤ 1 →
              ∀ u v : Fin n, u ≠ v → (E.Adj u v ↔ u ∈ f E ∧ v ∈ f E) := by
            intro E hE hc u v huv
            constructor
            · intro h; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, h⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, h.symm⟩⟩
            · rintro ⟨hu, hv⟩
              obtain ⟨u', hu'⟩ := (Finset.mem_filter.mp hu).2
              obtain ⟨v', hv'⟩ := (Finset.mem_filter.mp hv).2
              have hbu : blockMin E u ∈ (Finset.univ.image (blockMin E)).filter fun c ↦
                  2 ≤ (Finset.univ.filter fun w : Fin n ↦ blockMin E w = c).card := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
                have hpair : ({u, u'} : Finset (Fin n)) ⊆ Finset.univ.filter fun w ↦ blockMin E w =
                  blockMin E u := by
                  intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with hwu | hwu'
                  · rw [hwu]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
                  · rw [hwu']
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      ((hmin_eq hE u' u).mpr (Or.inr hu'.symm))⟩
                have := Finset.card_le_card hpair; rw [Finset.card_pair hu'.ne] at this; exact this
              have hbv : blockMin E v ∈ (Finset.univ.image (blockMin E)).filter fun c ↦
                  2 ≤ (Finset.univ.filter fun w : Fin n ↦ blockMin E w = c).card := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
                have hpair : ({v, v'} : Finset (Fin n)) ⊆ Finset.univ.filter fun w ↦ blockMin E w =
                  blockMin E v := by
                  intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with hwv | hwv'
                  · rw [hwv]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
                  · rw [hwv']
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      ((hmin_eq hE v' v).mpr (Or.inr hv'.symm))⟩
                have := Finset.card_le_card hpair; rw [Finset.card_pair hv'.ne] at this; exact this
              have hbm := Finset.card_le_one.mp hc (blockMin E u) hbu (blockMin E v) hbv
              exact ((hmin_eq hE u v).mp hbm).resolve_left huv
          ext u v
          by_cases huv : u = v
          · subst huv; simp
          · rw [hcl h1 hc1 u v huv, hcl h2 hc2 u v huv, hfeq]
        calc B1.card = (B1.image f).card := (Finset.card_image_of_injOn hinj1).symm
          _ ≤ (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_le_univ _
          _ = 2 ^ n := by simp
      calc (EqAll \ Good).card ≤ (B2 ∪ B1).card := Finset.card_le_card hsub_bad
        _ ≤ B2.card + B1.card := Finset.card_union_le _ _
        _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add hB2_le hB1_le
        _ = 2 ^ (n + 1) := by rw [pow_succ]; ring
    -- For each `E ∈ Good`, let `c0 < c1` be the two smallest non-singleton block mins, and build 4
    -- distinct representative functions `(b0, b1) ∈ Bool × Bool` choosing `min` vs `max` in `B0`
    -- and `B1`!
    let bigMins (E : SimpleGraph (Fin n)) : Finset (Fin n) :=
      (Finset.univ.image (blockMin E)).filter fun c ↦
        2 ≤ (Finset.univ.filter fun w : Fin n ↦ blockMin E w = c).card
    let repK5 (E : SimpleGraph (Fin n)) (b0 b1 : Bool) (v : Fin n) : Fin n :=
      if h2 : 2 ≤ (bigMins E).card then
        let c0 := (bigMins E).orderEmbOfFin rfl ⟨0, by omega⟩
        let c1 := (bigMins E).orderEmbOfFin rfl ⟨1, by omega⟩
        let B0 := Finset.univ.filter fun w : Fin n ↦ blockMin E w = c0
        let B1 := Finset.univ.filter fun w : Fin n ↦ blockMin E w = c1
        if b0 = true ∧ blockMin E v = c0 then
          if h0 : B0.Nonempty then B0.max' h0 else blockMin E v
        else if b1 = true ∧ blockMin E v = c1 then
          if h1 : B1.Nonempty then B1.max' h1 else blockMin E v
        else blockMin E v
      else blockMin E v
    let mkK5c (p : SimpleGraph (Fin n) × Bool × Bool) : SimpleGraph (Fin n) :=
      let r := repK5 p.1 p.2.1 p.2.2
      { Adj := fun u v ↦
          ((u = r u ∧ v ≠ r v) ∨ (v = r v ∧ u ≠ r u)) ∧ r u ≠ r v
        symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
        loopless := ⟨fun _ ⟨_, h⟩ ↦ h rfl⟩ }
    have hrep5_props : ∀ E ∈ Good, ∀ b0 b1 : Bool,
        let r := repK5 E b0 b1
        (∀ u v, r u = r v ↔ blockMin E u = blockMin E v) ∧
        (∀ v, r (r v) = r v) ∧
        3 ≤ (Finset.univ.filter fun v : Fin n ↦ v = r v).card ∧
        2 ≤ (Finset.univ.image (fun v : Fin n ↦ if v ≠ r v then r v else v) |>.filter fun c ↦
          ∃ y : Fin n, y ≠ r y ∧ r y = c).card := by
      intro E hE b0 b1
      have hEq := (Finset.mem_filter.mp (Finset.mem_filter.mp hE).1).2
      have ⟨h3, h2⟩ := (Finset.mem_filter.mp hE).2
      change 2 ≤ (bigMins E).card at h2
      have hbm_of_r : ∀ v, blockMin E (repK5 E b0 b1 v) = blockMin E v := fun v ↦ by
        dsimp only [repK5]; simp only [h2, ↓reduceDIte]
        split_ifs with hA hA0 hB hB1
        · exact ((Finset.mem_filter.mp (Finset.max'_mem _ hA0)).2).trans hA.2.symm
        · exact hmin_idem hEq v
        · exact ((Finset.mem_filter.mp (Finset.max'_mem _ hB1)).2).trans hB.2.symm
        · exact hmin_idem hEq v
        · exact hmin_idem hEq v
      have h1 : ∀ u v, repK5 E b0 b1 u = repK5 E b0 b1 v ↔ blockMin E u = blockMin E v :=
        fun u v ↦ by
        constructor
        · intro h; rw [← hbm_of_r u, ← hbm_of_r v, h]
        · intro h; dsimp only [repK5]; simp only [h2, ↓reduceDIte, h]
      have hidem : ∀ v, repK5 E b0 b1 (repK5 E b0 b1 v) = repK5 E b0 b1 v :=
        fun v ↦ (h1 _ _).mpr (hbm_of_r v)
      have h3' : 3 ≤ (Finset.univ.filter fun v : Fin n ↦ v = repK5 E b0 b1 v).card := by
        have heq_im : (Finset.univ.filter fun v : Fin n ↦ v = repK5 E b0 b1 v) =
            Finset.univ.image (repK5 E b0 b1) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun h ↦ ⟨v, h.symm⟩, fun ⟨w, hw⟩ ↦ by rw [← hw, hidem w]⟩
        rw [heq_im]
        have hc : (Finset.univ.image (repK5 E b0 b1)).card =
          (Finset.univ.image (blockMin E)).card :=
          Finset.card_bij (fun r _ ↦ blockMin E r)
            (fun _ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
            (fun r₁ hr₁ r₂ hr₂ heq ↦ by
              obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hr₁
              obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hr₂
              rw [hbm_of_r, hbm_of_r] at heq; exact (h1 u₁ u₂).mpr heq)
            (fun c hc ↦ by
              obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hc
              exact ⟨repK5 E b0 b1 u, Finset.mem_image_of_mem _ (Finset.mem_univ _), hbm_of_r u⟩)
        omega
      -- At least 2 distinct values of `r` have a non-rep element `y ≠ r y` with `r y = c`
      let c0 := (bigMins E).orderEmbOfFin rfl ⟨0, by omega⟩
      let c1 := (bigMins E).orderEmbOfFin rfl ⟨1, by omega⟩
      have hc0_mem : c0 ∈ bigMins E := (bigMins E).orderEmbOfFin_mem rfl ⟨0, by omega⟩
      have hc1_mem : c1 ∈ bigMins E := (bigMins E).orderEmbOfFin_mem rfl ⟨1, by omega⟩
      have hc01 : c0 ≠ c1 :=
        ((bigMins E).orderEmbOfFin rfl).injective.ne (by simp [Fin.ext_iff])
      have hex_nonrep : ∀ c ∈ bigMins E, ∃ y : Fin n, y ≠ repK5 E b0 b1 y ∧
          blockMin E y = c := fun c hc ↦ by
        have h2c : 2 ≤ (Finset.univ.filter fun w : Fin n ↦ blockMin E w = c).card :=
          (Finset.mem_filter.mp hc).2
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp
          (by omega : 1 < (Finset.univ.filter fun w : Fin n ↦ blockMin E w = c).card)
        have hru : repK5 E b0 b1 u = repK5 E b0 b1 v :=
          (h1 u v).mpr ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
        by_cases h : u = repK5 E b0 b1 u
        · exact ⟨v, fun hv' ↦ huv (h.trans (hru.trans hv'.symm)), (Finset.mem_filter.mp hv).2⟩
        · exact ⟨u, h, (Finset.mem_filter.mp hu).2⟩
      obtain ⟨y0, hy0, hy0c⟩ := hex_nonrep c0 hc0_mem
      obtain ⟨y1, hy1, hy1c⟩ := hex_nonrep c1 hc1_mem
      have hr01 : repK5 E b0 b1 y0 ≠ repK5 E b0 b1 y1 := fun h ↦
        hc01 (hy0c.symm.trans (((h1 y0 y1).mp h).trans hy1c))
      have hsub2 : ({repK5 E b0 b1 y0, repK5 E b0 b1 y1} : Finset (Fin n)) ⊆
          (Finset.univ.image (fun v : Fin n ↦ if v ≠
            repK5 E b0 b1 v then repK5 E b0 b1 v else v)).filter
            fun c ↦ ∃ y : Fin n, y ≠ repK5 E b0 b1 y ∧ repK5 E b0 b1 y = c := by
        intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨y0, Finset.mem_univ _, by simp [hy0]⟩, y0, hy0, rfl⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨y1, Finset.mem_univ _, by simp [hy1]⟩, y1, hy1, rfl⟩
      have h2' := Finset.card_le_card hsub2
      rw [Finset.card_pair hr01] at h2'
      exact ⟨h1, hidem, h3', h2'⟩
    -- Every `mkK5c (E, b0, b1)` belongs to `(complGraphFamily (bellJumpBaseFamily 4)).slice n`
    let Dom := Good ×ˢ (({false, true} : Finset Bool) ×ˢ ({false, true} : Finset Bool))
    have hmem_K5c : ∀ p ∈ Dom, mkK5c p ∈ (complGraphFamily (bellJumpBaseFamily 4)).slice n := by
      rintro ⟨E, b0, b1⟩ hp
      have hE := (Finset.mem_product.mp hp).1
      obtain ⟨_, hidem, _, _⟩ := hrep5_props E hE b0 b1
      let r := repK5 E b0 b1
      refine ⟨fun v ↦ decide (v ≠ r v), ?_, ?_, ?_⟩
      · intro u v huv hu hv
        simp only [decide_eq_false_iff_not, not_not] at hu hv
        rw [SimpleGraph.compl_adj]
        refine ⟨huv, ?_⟩
        rintro ⟨⟨_, h⟩ | ⟨_, h⟩, _⟩
        · exact h hv
        · exact h hu
      · intro u v huv hu hv
        simp only [decide_eq_true_eq] at hu hv
        rw [SimpleGraph.compl_adj]
        refine ⟨huv, ?_⟩
        rintro ⟨⟨h, _⟩ | ⟨h, _⟩, _⟩
        · exact hu h
        · exact hv h
      · intro q hq
        simp only [decide_eq_true_eq] at hq
        have hsub1 : (Finset.univ.filter fun p : Fin n ↦
            decide (p ≠ r p) = false ∧ (mkK5c (E, b0, b1))ᶜ.Adj q p) ⊆ {r q} := by
          intro p hp'
          have ⟨hp0, hcadj⟩ := (Finset.mem_filter.mp hp').2
          simp only [decide_eq_false_iff_not, not_not] at hp0
          rw [SimpleGraph.compl_adj] at hcadj
          obtain ⟨_, hnadj⟩ := hcadj
          simp only [Finset.mem_singleton]
          by_contra hne
          exact hnadj ⟨Or.inr ⟨hp0, hq⟩, fun h ↦ hne (hp0.trans h.symm)⟩
        exact (congrArg Finset.card (Finset.ext fun _ ↦ by simp)).trans_le
          ((Finset.card_le_card hsub1).trans (by simp))
    -- Every `mkK5c p` (`p ∈ Dom`) is connected!
    have hconn : ∀ p ∈ Dom, (mkK5c p).Connected := by
      rintro ⟨E, b0, b1⟩ hp
      have hE := (Finset.mem_product.mp hp).1
      obtain ⟨_, hidem, h3, h2⟩ := hrep5_props E hE b0 b1
      let r := repK5 E b0 b1
      let I1 := Finset.univ.filter fun v : Fin n ↦ v = r v
      let C2 := (Finset.univ.image (fun v : Fin n ↦ if v ≠ r v then r v else v)).filter
        fun c ↦ ∃ y : Fin n, y ≠ r y ∧ r y = c
      change 3 ≤ I1.card at h3
      change 2 ≤ C2.card at h2
      obtain ⟨cA, hcA, cB, hcB, hcAB⟩ := Finset.one_lt_card.mp (by omega : 1 < C2.card)
      obtain ⟨yA, hyA, hryA⟩ := (Finset.mem_filter.mp hcA).2
      obtain ⟨yB, hyB, hryB⟩ := (Finset.mem_filter.mp hcB).2
      have hreach_I1 : ∀ u ∈ I1, ∀ v ∈ I1, (mkK5c (E, b0, b1)).Reachable u v := by
        intro u hu v hv
        have hur : u = r u := (Finset.mem_filter.mp hu).2
        have hvr : v = r v := (Finset.mem_filter.mp hv).2
        -- Connect every `w ∈ I1` to either `yA` or `yB`, and connect `yA` to `yB` via a 3rd vertex
        -- in `I1`!
        have hex3 : ∃ z ∈ I1, z ≠ cA ∧ z ≠ cB := by
          have hcard_er : 0 < ((I1.erase cA).erase cB).card := by
            have h1 : 2 ≤ (I1.erase cA).card := by
              by_cases h : cA ∈ I1
              · rw [Finset.card_erase_of_mem h]; omega
              · rw [Finset.erase_eq_of_notMem h]; omega
            by_cases h : cB ∈ I1.erase cA
            · rw [Finset.card_erase_of_mem h]; omega
            · rw [Finset.erase_eq_of_notMem h]; omega
          obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_er
          exact ⟨z, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz),
            Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz), Finset.ne_of_mem_erase hz⟩
        obtain ⟨z, hzI1, hzcA, hzcB⟩ := hex3
        have hzr : z = r z := (Finset.mem_filter.mp hzI1).2
        have hzyA : (mkK5c (E, b0, b1)).Adj z yA :=
          ⟨Or.inl ⟨hzr, hyA⟩, by change r z ≠ r yA; rw [← hzr, hryA]; exact hzcA⟩
        have hzyB : (mkK5c (E, b0, b1)).Adj z yB :=
          ⟨Or.inl ⟨hzr, hyB⟩, by change r z ≠ r yB; rw [← hzr, hryB]; exact hzcB⟩
        have htoz : ∀ w ∈ I1, (mkK5c (E, b0, b1)).Reachable w z := fun w hw ↦ by
          have hwr : w = r w := (Finset.mem_filter.mp hw).2
          by_cases hwc : w = cA
          · have hwyB : (mkK5c (E, b0, b1)).Adj w yB :=
              ⟨Or.inl ⟨hwr, hyB⟩, by change r w ≠ r yB; rw [← hwr, hryB, hwc]; exact hcAB⟩
            exact hwyB.reachable.trans hzyB.symm.reachable
          · have hwyA : (mkK5c (E, b0, b1)).Adj w yA :=
              ⟨Or.inl ⟨hwr, hyA⟩, by change r w ≠ r yA; rw [← hwr, hryA]; exact hwc⟩
            exact hwyA.reachable.trans hzyA.symm.reachable
        exact (htoz u hu).trans (htoz v hv).symm
      have htoI1 : ∀ u : Fin n, ∃ w ∈ I1, (mkK5c (E, b0, b1)).Reachable u w := fun u ↦ by
        by_cases hu : u = r u
        · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, SimpleGraph.Reachable.refl u⟩
        · have hne : ∃ w ∈ I1, w ≠ r u := by
            have hpos : 0 < (I1.erase (r u)).card := by
              by_cases h : r u ∈ I1
              · rw [Finset.card_erase_of_mem h]; omega
              · rw [Finset.erase_eq_of_notMem h]; omega
            obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
            exact ⟨w, Finset.mem_of_mem_erase hw, Finset.ne_of_mem_erase hw⟩
          obtain ⟨w, hwI1, hwr⟩ := hne
          have hw : w = r w := (Finset.mem_filter.mp hwI1).2
          exact ⟨w, hwI1, SimpleGraph.Adj.reachable
            ⟨Or.inr ⟨hw, hu⟩, by change r u ≠ r w; rw [← hw]; exact hwr.symm⟩⟩
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      refine ⟨fun u v ↦ ?_⟩
      obtain ⟨w₁, hw₁, hr₁⟩ := htoI1 u
      obtain ⟨w₂, hw₂, hr₂⟩ := htoI1 v
      exact hr₁.trans ((hreach_I1 w₁ hw₁ w₂ hw₂).trans hr₂.symm)
    -- Every fiber of `mkK5c` on `Dom` has cardinality `≤ 2`!
    have hfib_le2 : ∀ G : SimpleGraph (Fin n), (Dom.filter fun p ↦ mkK5c p = G).card ≤ 2 := by
      intro G
      -- Given `p₁, p₂ ∈ Dom` with `mkK5c p₁ = G = mkK5c p₂`:
      -- both give a proper 2-coloring of the connected graph `G`, so their `I1` sets are either
      -- EQUAL
      -- or COMPLEMENTARY! When `I1` sets are equal, `p₁ = p₂`!
      have hsame_I1 : ∀ p₁ ∈ Dom, ∀ p₂ ∈ Dom, mkK5c p₁ = mkK5c p₂ →
          (∀ v : Fin n, (v = repK5 p₁.1 p₁.2.1 p₁.2.2 v) ↔ (v = repK5 p₂.1 p₂.2.1 p₂.2.2 v)) →
          p₁ = p₂ := by
        rintro ⟨E₁, a₁, b₁⟩ hp₁ ⟨E₂, a₂, b₂⟩ hp₂ hGeq hI1eq
        have hE₁ := (Finset.mem_product.mp hp₁).1
        have hE₂ := (Finset.mem_product.mp hp₂).1
        have hEq1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hE₁).1).2
        have hEq2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hE₂).1).2
        have hr_eq : ∀ v : Fin n, repK5 E₁ a₁ b₁ v = repK5 E₂ a₂ b₂ v := fun v ↦ by
          by_cases hv : v = repK5 E₁ a₁ b₁ v
          · exact hv.symm.trans ((hI1eq v).mp hv)
          · have hv2 : v ≠ repK5 E₂ a₂ b₂ v := fun h ↦ hv ((hI1eq v).mpr h)
            have h1_I1 : repK5 E₁ a₁ b₁ v = repK5 E₁ a₁ b₁ (repK5 E₁ a₁ b₁ v) :=
              ((hrep5_props E₁ hE₁ a₁ b₁).2.1 v).symm
            have h2_I1 : repK5 E₁ a₁ b₁ v = repK5 E₂ a₂ b₂ (repK5 E₁ a₁ b₁ v) := (hI1eq _).mp h1_I1
            have hnadj : ¬(mkK5c (E₁, a₁, b₁)).Adj (repK5 E₁ a₁ b₁ v) v := fun ⟨_, hne⟩ ↦
              hne h1_I1.symm
            rw [hGeq] at hnadj
            by_contra hne
            exact hnadj ⟨Or.inl ⟨h2_I1, hv2⟩, fun h ↦ hne (h2_I1.trans h)⟩
        have hEeq : E₁ = E₂ := by
          ext u v
          by_cases huv : u = v
          · subst huv; simp
          · have e1 : E₁.Adj u v ↔ blockMin E₁ u = blockMin E₁ v := by
              have := (hmin_eq hEq1 u v).symm; simpa [huv] using this
            have e2 : E₂.Adj u v ↔ blockMin E₂ u = blockMin E₂ v := by
              have := (hmin_eq hEq2 u v).symm; simpa [huv] using this
            rw [e1, e2, ← (hrep5_props E₁ hE₁ a₁ b₁).1, ← (hrep5_props E₂ hE₂ a₂ b₂).1,
              hr_eq u, hr_eq v]
        subst hEeq
        have h2 := (Finset.mem_filter.mp hE₁).2.2
        change 2 ≤ (bigMins E₁).card at h2
        let c0 := (bigMins E₁).orderEmbOfFin rfl ⟨0, by omega⟩
        let c1 := (bigMins E₁).orderEmbOfFin rfl ⟨1, by omega⟩
        have hc01 : c0 ≠ c1 := ((bigMins E₁).orderEmbOfFin rfl).injective.ne (by simp [Fin.ext_iff])
        have hB_gt : ∀ c ∈ bigMins E₁,
            let B := Finset.univ.filter fun w : Fin n ↦ blockMin E₁ w = c
            ∃ (hB : B.Nonempty), B.max' hB ≠ c ∧ blockMin E₁ (B.max' hB) = c := fun c hc ↦ by
          have h2c : 2 ≤ (Finset.univ.filter fun w : Fin n ↦ blockMin E₁ w = c).card :=
            (Finset.mem_filter.mp hc).2
          have hne : (Finset.univ.filter fun w : Fin n ↦ blockMin E₁ w = c).Nonempty :=
            Finset.card_pos.mp (by omega)
          obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp
            (by omega : 1 < (Finset.univ.filter fun w : Fin n ↦ blockMin E₁ w = c).card)
          have hmax_mem := Finset.max'_mem _ hne
          refine ⟨hne, ?_, (Finset.mem_filter.mp hmax_mem).2⟩
          intro heq
          have hu_le : u ≤ c := heq ▸ Finset.le_max' _ u hu
          have hv_le : v ≤ c := heq ▸ Finset.le_max' _ v hv
          have hc_le_u : c ≤ u := (Finset.mem_filter.mp hu).2 ▸ Finset.min'_le _ u
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
          have hc_le_v : c ≤ v := (Finset.mem_filter.mp hv).2 ▸ Finset.min'_le _ v
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
          exact huv ((le_antisymm hu_le hc_le_u).trans (le_antisymm hv_le hc_le_v).symm)
        obtain ⟨hB0ne, hm0_ne, _⟩ := hB_gt c0 ((bigMins E₁).orderEmbOfFin_mem rfl ⟨0, by omega⟩)
        obtain ⟨hB1ne, hm1_ne, _⟩ := hB_gt c1 ((bigMins E₁).orderEmbOfFin_mem rfl ⟨1, by omega⟩)
        have ⟨u0, hu0⟩ := hB0ne; have ⟨u1, hu1⟩ := hB1ne
        have hu0c : blockMin E₁ u0 = c0 := (Finset.mem_filter.mp hu0).2
        have hu1c : blockMin E₁ u1 = c1 := (Finset.mem_filter.mp hu1).2
        have hrep_u0 : ∀ a b : Bool, repK5 E₁ a b u0 =
            if a = true then (Finset.univ.filter fun w : Fin n ↦ blockMin E₁ w = c0).max' hB0ne
            else c0 := fun a b ↦ by
          dsimp only [repK5]; simp only [h2, ↓reduceDIte]
          change (if a = true ∧ blockMin E₁ u0 = c0 then
              if h0 : (Finset.univ.filter fun w : Fin n ↦ blockMin E₁ w = c0).Nonempty then
                (Finset.univ.filter fun w : Fin n ↦ blockMin E₁ w = c0).max' h0
              else blockMin E₁ u0
            else if b = true ∧ blockMin E₁ u0 = c1 then
              if h1 : (Finset.univ.filter fun w : Fin n ↦ blockMin E₁ w = c1).Nonempty then
                (Finset.univ.filter fun w : Fin n ↦ blockMin E₁ w = c1).max' h1
              else blockMin E₁ u0
            else blockMin E₁ u0) = _
          rw [hu0c]
          cases a <;> simp [hc01, hB0ne]
        have hrep_u1 : ∀ a b : Bool, repK5 E₁ a b u1 =
            if b = true then (Finset.univ.filter fun w : Fin n ↦ blockMin E₁ w = c1).max' hB1ne
            else c1 := fun a b ↦ by
          dsimp only [repK5]; simp only [h2, ↓reduceDIte]
          change (if a = true ∧ blockMin E₁ u1 = c0 then
              if h0 : (Finset.univ.filter fun w : Fin n ↦ blockMin E₁ w = c0).Nonempty then
                (Finset.univ.filter fun w : Fin n ↦ blockMin E₁ w = c0).max' h0
              else blockMin E₁ u1
            else if b = true ∧ blockMin E₁ u1 = c1 then
              if h1 : (Finset.univ.filter fun w : Fin n ↦ blockMin E₁ w = c1).Nonempty then
                (Finset.univ.filter fun w : Fin n ↦ blockMin E₁ w = c1).max' h1
              else blockMin E₁ u1
            else blockMin E₁ u1) = _
          rw [hu1c]
          cases b <;> simp [hc01.symm, hB1ne]
        have ha_eq : a₁ = a₂ := by
          have h := hr_eq u0
          rw [hrep_u0 a₁ b₁, hrep_u0 a₂ b₂] at h
          cases a₁ <;> cases a₂
          · rfl
          · exact (hm0_ne h.symm).elim
          · exact (hm0_ne h).elim
          · rfl
        have hb_eq : b₁ = b₂ := by
          have h := hr_eq u1
          rw [hrep_u1 a₁ b₁, hrep_u1 a₂ b₂] at h
          cases b₁ <;> cases b₂
          · rfl
          · exact (hm1_ne h.symm).elim
          · exact (hm1_ne h).elim
          · rfl
        rw [ha_eq, hb_eq]
      -- Now if 3 elements lie in the fiber, by pigeonhole 2 agree on `v0 ∈ I1`, hence on ALL `v`
      -- (because `G` is connected and `v ∈ I1` is a 2-coloring!)
      let F := Dom.filter fun p ↦ mkK5c p = G
      let v0 : Fin n := ⟨0, by omega⟩
      let P0 (p : SimpleGraph (Fin n) × Bool × Bool) : Prop := v0 = repK5 p.1 p.2.1 p.2.2 v0
      by_contra hgt3
      push Not at hgt3
      change 2 < F.card at hgt3
      have hsum : (F.filter P0).card + (F.filter fun p ↦ ¬P0 p).card = F.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]
          by_cases hp : P0 p <;> simp [hp]
        · rw [Finset.disjoint_left]; intro p h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hex2 : ∃ p₁ ∈ F, ∃ p₂ ∈ F, p₁ ≠ p₂ ∧ (P0 p₁ ↔ P0 p₂) := by
        by_cases h : 2 ≤ (F.filter P0).card
        · obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (F.filter P0).card)
          exact ⟨p₁, (Finset.mem_filter.mp hp₁).1, p₂, (Finset.mem_filter.mp hp₂).1, hne,
            iff_of_true (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2⟩
        · obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp
            (by omega : 1 < (F.filter fun p ↦ ¬P0 p).card)
          exact ⟨p₁, (Finset.mem_filter.mp hp₁).1, p₂, (Finset.mem_filter.mp hp₂).1, hne,
            iff_of_false (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2⟩
      obtain ⟨p₁, hp₁, p₂, hp₂, hne, h0iff⟩ := hex2
      have hp₁D := (Finset.mem_filter.mp hp₁).1
      have hp₂D := (Finset.mem_filter.mp hp₂).1
      have hG1 : mkK5c p₁ = G := (Finset.mem_filter.mp hp₁).2
      have hG2 : mkK5c p₂ = G := (Finset.mem_filter.mp hp₂).2
      have hGconn : G.Connected := hG1 ▸ hconn p₁ hp₁D
      have hstep : ∀ {u v : Fin n}, G.Adj u v →
          ((u = repK5 p₁.1 p₁.2.1 p₁.2.2 u ↔ u = repK5 p₂.1 p₂.2.1 p₂.2.2 u) →
           (v = repK5 p₁.1 p₁.2.1 p₁.2.2 v ↔ v = repK5 p₂.1 p₂.2.1 p₂.2.2 v)) := by
        intro u v huv huiff
        have h1 : (mkK5c p₁).Adj u v := hG1.symm ▸ huv
        have h2 : (mkK5c p₂).Adj u v := hG2.symm ▸ huv
        have hflip1 : (u = repK5 p₁.1 p₁.2.1 p₁.2.2 u) ↔ ¬(v = repK5 p₁.1 p₁.2.1 p₁.2.2 v) := by
          rcases h1.1 with ⟨a, b⟩ | ⟨a, b⟩
          · exact iff_of_true a b
          · exact iff_of_false b (not_not.mpr a)
        have hflip2 : (u = repK5 p₂.1 p₂.2.1 p₂.2.2 u) ↔ ¬(v = repK5 p₂.1 p₂.2.1 p₂.2.2 v) := by
          rcases h2.1 with ⟨a, b⟩ | ⟨a, b⟩
          · exact iff_of_true a b
          · exact iff_of_false b (not_not.mpr a)
        constructor
        · intro hv1; by_contra hv2; exact (hflip1.mp (huiff.mpr (hflip2.mpr hv2))) hv1
        · intro hv2; by_contra hv1; exact (hflip2.mp (huiff.mp (hflip1.mpr hv1))) hv2
      have hwalk_iff : ∀ {u v : Fin n}, G.Walk u v →
          ((u = repK5 p₁.1 p₁.2.1 p₁.2.2 u ↔ u = repK5 p₂.1 p₂.2.1 p₂.2.2 u) →
           (v = repK5 p₁.1 p₁.2.1 p₁.2.2 v ↔ v = repK5 p₂.1 p₂.2.1 p₂.2.2 v)) := by
        intro u v w
        induction w with
        | nil => exact id
        | cons hxy _ ih => exact fun h ↦ ih (hstep hxy h)
      have hall_iff : ∀ v : Fin n,
          (v = repK5 p₁.1 p₁.2.1 p₁.2.2 v) ↔ (v = repK5 p₂.1 p₂.2.1 p₂.2.2 v) := fun v ↦ by
        obtain ⟨w⟩ := hGconn v0 v
        exact hwalk_iff w h0iff
      exact hne (hsame_I1 p₁ hp₁D p₂ hp₂D (hG1.trans hG2.symm) hall_iff)
    -- Double-counting `4 * Good.card = Dom.card ≤ 2 * (complGraphFamily (bellJumpBaseFamily
    -- 4)).speed n`
    let S := Finset.univ.filter fun G : SimpleGraph (Fin n) ↦
      G ∈ (complGraphFamily (bellJumpBaseFamily 4)).slice n
    have hsum := Finset.card_eq_sum_card_fiberwise (s := Dom) (t := S) (f := mkK5c)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_K5c p hp⟩)
    have hle_sum : Dom.card ≤ 2 * S.card := by
      calc Dom.card = ∑ G ∈ S, (Dom.filter fun p ↦ mkK5c p = G).card := hsum
        _ ≤ ∑ _G ∈ S, 2 := Finset.sum_le_sum fun G _ ↦ hfib_le2 G
        _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hDom_card : Dom.card = 4 * Good.card := by
      dsimp only [Dom]
      rw [Finset.card_product, Finset.card_product, Finset.card_pair (by decide)]; ring
    have hgood_ge : Nat.bell n - 2 ^ (n + 1) ≤ Good.card := by
      have hsubG : Good ⊆ EqAll := Finset.filter_subset _ _
      have := Finset.card_sdiff_of_subset hsubG
      omega
    have hbell_big := two_pow_add_two_le_bell hn8
    have hpow2 : 2 * 2 ^ (n + 1) = 2 ^ (n + 2) := by rw [pow_succ]; ring
    change S.card < Nat.bell n at hlt
    omega


end PaperLib.SimpleGraph
