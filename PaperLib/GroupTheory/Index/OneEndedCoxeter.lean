module

public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisCubes
public import PaperLib.GroupTheory.Index.FiniteIndexRigidity

import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisComplex
import PaperLib.GroupTheory.Geometric.RightAngledArtin.GromovHyperbolic

/-!
# One-Endedness of Right-Angled Coxeter Groups and Non-Elementary Hyperbolic Witness

This module proves the combinatorial one-endedness criterion for right-angled Coxeter groups
`Γ.RightAngledCoxeterGroup` (`W(Γ)`) over finite simple graphs `Γ`, establishes that `W(C₅)` is
both one-ended and non-elementary word-hyperbolic via an exact isometric embedding of the
three-ray star `Metric.ThreeRayStar`, and exhibits the sharpness counterexample `W(⊥ : Fin 2)`
(the infinite dihedral group `D_∞`, which has `2` ends and is not one-ended).

## Main declarations

- `SimpleGraph.davisOneSkeleton_eq_mulCayley`: exact identification of the Davis `1`-skeleton
  `Γ.davisOneSkeleton` with `SimpleGraph.mulCayley (Set.range Γ.racgSimple)`.
- `SimpleGraph.isOneEnded_rightAngledCoxeterGroup`: if `Γ` is a finite simple graph with no
  separating clique (`∀ S : Finset V, Γ.IsClique S → (Γ.induce Sᶜ).Connected`), then
  `Group.IsOneEnded Γ.RightAngledCoxeterGroup`.
- `SimpleGraph.isOneEnded_racg_cycleGraph_five`,
  `SimpleGraph.isNonElementaryWordHyperbolic_racg_cycleGraph_five`: concrete witness showing that
  `(SimpleGraph.cycleGraph 5).RightAngledCoxeterGroup` is both one-ended and non-elementary
  word-hyperbolic.
- `SimpleGraph.not_isOneEnded_racg_bot_fin_two`: unconditional sharpness counterexample showing
  that `(⊥ : SimpleGraph (Fin 2)).RightAngledCoxeterGroup` is not one-ended.
-/

@[expose] public section

noncomputable section

open TauCeti
open scoped Pointwise

namespace SimpleGraph

/-! ### 1. Davis `1`-Skeleton and General One-Endedness Criterion -/

section OneEndedCriterion

variable {V : Type*}

/-- The `1`-skeleton `Γ.davisOneSkeleton` of the Davis complex equals the left-invariant Cayley
graph `SimpleGraph.mulCayley (Set.range Γ.racgSimple)`. -/
theorem davisOneSkeleton_eq_mulCayley (Γ : SimpleGraph V) :
    Γ.davisOneSkeleton = SimpleGraph.mulCayley (Set.range Γ.racgSimple) := by
  ext u v
  rw [Γ.davisOneSkeleton_adj_def, SimpleGraph.mulCayley_adj]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨fun h ↦ ?_, Or.inl ⟨s, by simp⟩⟩
    have h1 : Γ.racgSimple s = 1 := mul_left_cancel (h.symm.trans (mul_one u).symm)
    have hlen : Γ.rightAngledCoxeterSystem.length (Γ.racgSimple s) = 1 := by
      rw [Γ.racgSimple_def]; exact Γ.rightAngledCoxeterSystem.length_simple s
    rw [h1, Γ.rightAngledCoxeterSystem.length_one] at hlen; omega
  · rintro ⟨-, ⟨s, hs⟩ | ⟨s, hs⟩⟩
    · exact ⟨s, by rw [hs, mul_inv_cancel_left]⟩
    · exact ⟨s, by
        have hu : u = v * Γ.racgSimple s := by rw [hs, mul_inv_cancel_left]
        rw [hu, mul_assoc, Γ.racgSimple_mul_self, mul_one]⟩

private lemma inv_range_racgSimple (Γ : SimpleGraph V) :
    (Set.range Γ.racgSimple)⁻¹ = Set.range Γ.racgSimple := by
  ext x; simp only [Set.mem_inv, Set.mem_range]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, by rw [← Γ.racgSimple_inv v, hv, inv_inv]⟩,
    fun ⟨v, hv⟩ ↦ ⟨v, hv ▸ (Γ.racgSimple_inv v).symm⟩⟩

private lemma isFiniteSymmGenSet_insert_one_range_racgSimple [Finite V] (Γ : SimpleGraph V) :
    Group.IsFiniteSymmGenSet
      (insert (1 : Γ.RightAngledCoxeterGroup) (Set.range Γ.racgSimple)) :=
  ⟨(Set.finite_range Γ.racgSimple).insert 1, Set.mem_insert 1 _,
    by rw [Set.inv_insert, inv_one, inv_range_racgSimple],
    by rw [Subgroup.closure_insert_one, Γ.closure_range_racgSimple]⟩

/-- **General one-endedness criterion for right-angled Coxeter groups**: if `Γ` is a finite simple
graph with no separating clique (`∀ S : Finset V, Γ.IsClique S → (Γ.induce Sᶜ).Connected`, which in
particular forces `Γ` not to be complete), then `Γ.RightAngledCoxeterGroup` is one-ended. -/
theorem isOneEnded_rightAngledCoxeterGroup [Finite V] (Γ : SimpleGraph V)
    (hnosep : ∀ S : Finset V, Γ.IsClique (S : Set V) → (Γ.induce (S : Set V)ᶜ).Connected) :
    Group.IsOneEnded Γ.RightAngledCoxeterGroup := by
  have hS := isFiniteSymmGenSet_insert_one_range_racgSimple Γ
  rw [Group.isOneEnded_iff_endCount_mulCayley hS, SimpleGraph.mulCayley_insert_one,
    ← Γ.davisOneSkeleton_eq_mulCayley]
  let _ : Γ.davisOneSkeleton.LocallyFinite := fun u ↦
    ((Set.finite_range fun s : V ↦ u * Γ.racgSimple s).subset fun v hv ↦ by
      obtain ⟨s, rfl⟩ := (Γ.davisOneSkeleton_adj_def u v).mp hv; exact ⟨s, rfl⟩).fintype
  let _ : Fact Γ.davisOneSkeleton.Preconnected := ⟨Γ.connected_davisOneSkeleton.preconnected⟩
  rw [SimpleGraph.endCount_eq_enatCard_end Γ.davisOneSkeleton]
  exact ENat.card_eq_one_iff_unique.mpr (Γ.nonempty_unique_end_davisOneSkeleton hnosep)

end OneEndedCriterion

/-! ### 2. Alternating-Word Descents in Right-Angled Coxeter Groups -/

section AlternatingWords

variable {V : Type*}

private def altList (a b : V) : ℕ → List V
  | 0 => []
  | n + 1 => a :: altList b a n

private lemma altList_add (a b : V) :
    ∀ m n : ℕ, altList a b (m + n) =
      altList a b m ++ (if m % 2 = 0 then altList a b n else altList b a n)
  | 0, _ => by simp [altList]
  | m + 1, n => by
    rw [Nat.succ_add, altList, altList, altList_add b a m n, List.cons_append]
    by_cases hm : m % 2 = 0
    · simp [hm, show (m + 1) % 2 ≠ 0 by omega]
    · simp [hm, show (m + 1) % 2 = 0 by omega]

private lemma altList_reverse (a b : V) :
    ∀ n : ℕ, (altList a b n).reverse =
      if n % 2 = 1 then altList a b n else altList b a n
  | 0 => by simp [altList]
  | n + 1 => by
    rw [altList, List.reverse_cons, altList_reverse b a n]
    have hstep : ∀ x y : V,
        altList x y n ++ [if n % 2 = 0 then x else y] = altList x y (n + 1) := fun x y ↦ by
      have h := (altList_add x y n 1).symm
      split_ifs at h ⊢ <;> simpa [altList] using h
    by_cases hn : n % 2 = 1
    · simp only [hn, show (n + 1) % 2 ≠ 1 by omega, ↓reduceIte]
      simpa [show n % 2 ≠ 0 by omega, altList] using hstep b a
    · simp only [hn, show (n + 1) % 2 = 1 by omega, ↓reduceIte]
      simpa [show n % 2 = 0 by omega, altList] using hstep a b

private lemma not_isRightDescent_one {Γ : SimpleGraph V} (x : V) :
    ¬ Γ.rightAngledCoxeterSystem.IsRightDescent 1 x := fun hx ↦ by
  have := Γ.rightAngledCoxeterSystem.isRightDescent_iff.mp hx
  rw [one_mul, Γ.rightAngledCoxeterSystem.length_simple,
    Γ.rightAngledCoxeterSystem.length_one] at this
  omega

private lemma isRightDescent_mul_racgSimple_iff {Γ : SimpleGraph V}
    {w : Γ.RightAngledCoxeterGroup} {a : V}
    (ha : ¬ Γ.rightAngledCoxeterSystem.IsRightDescent w a) (b : V) :
    Γ.rightAngledCoxeterSystem.IsRightDescent (w * Γ.racgSimple a) b ↔
      b = a ∨ (Γ.Adj a b ∧ Γ.rightAngledCoxeterSystem.IsRightDescent w b) := by
  set cs := Γ.rightAngledCoxeterSystem
  have hlen_wa : cs.length (w * Γ.racgSimple a) = cs.length w + 1 := by
    rw [Γ.racgSimple_def]; exact cs.not_isRightDescent_iff.mp ha
  have ha_desc : cs.IsRightDescent (w * Γ.racgSimple a) a := by
    rw [cs.isRightDescent_iff, ← Γ.racgSimple_def, mul_assoc, Γ.racgSimple_mul_self, mul_one,
      hlen_wa]
  constructor
  · intro hb
    by_cases hba : b = a
    · exact Or.inl hba
    · right
      have hadj : Γ.Adj a b :=
        Γ.isClique_rightDescentSet (w * Γ.racgSimple a) ha_desc hb (Ne.symm hba)
      refine ⟨hadj, ?_⟩
      obtain ⟨ω, hω, hw⟩ := cs.exists_isReduced w
      have hred : cs.IsReduced (ω ++ [a]) := by
        rw [CoxeterSystem.IsReduced, cs.wordProd_append, cs.wordProd_singleton, ← hw,
          ← Γ.racgSimple_def, hlen_wa, hw, hω.eq, List.length_append, List.length_singleton]
      have hb' : cs.IsRightDescent (cs.wordProd (ω ++ [a])) b := by
        rwa [cs.wordProd_append, cs.wordProd_singleton, ← hw, ← Γ.racgSimple_def]
      obtain ⟨k, hk, hprod, -⟩ := cs.exchangeCondition_right hred hb'
      rw [cs.wordProd_append, cs.wordProd_singleton, ← hw, ← Γ.racgSimple_def] at hprod
      rw [List.length_append, List.length_singleton] at hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · rw [List.eraseIdx_append_of_lt_length hlt, cs.wordProd_append, cs.wordProd_singleton,
          ← Γ.racgSimple_def, ← Γ.racgSimple_def] at hprod
        have hwb : w * Γ.racgSimple b = cs.wordProd (ω.eraseIdx k) := by
          apply mul_right_cancel (b := Γ.racgSimple a)
          rw [mul_assoc, (Γ.commute_racgSimple_of_adj hadj).symm.eq, ← mul_assoc, hprod]
        by_contra hnb
        have hle := cs.length_wordProd_le (ω.eraseIdx k)
        rw [← hwb, List.length_eraseIdx_of_lt hlt, ← hω.eq, ← hw, Γ.racgSimple_def,
          cs.not_isRightDescent_iff.mp hnb] at hle
        omega
      · rw [List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self, List.eraseIdx_zero,
          List.tail_cons, List.append_nil, ← hw, ← Γ.racgSimple_def] at hprod
        have hab1 : Γ.racgSimple a * Γ.racgSimple b = 1 :=
          mul_left_cancel (a := w) (by simpa [mul_assoc] using hprod)
        have heq : Γ.racgSimple a = Γ.racgSimple b := by
          calc Γ.racgSimple a = Γ.racgSimple a * (Γ.racgSimple b * Γ.racgSimple b) := by
                rw [Γ.racgSimple_mul_self, mul_one]
            _ = (Γ.racgSimple a * Γ.racgSimple b) * Γ.racgSimple b := by rw [mul_assoc]
            _ = Γ.racgSimple b := by rw [hab1, one_mul]
        exact absurd (Γ.racgSimple_injective heq).symm hba
  · rintro (rfl | ⟨hadj, hwb⟩)
    · exact ha_desc
    · by_contra hnb
      have h1 : cs.length (w * Γ.racgSimple a * Γ.racgSimple b) = cs.length w + 2 := by
        rw [Γ.racgSimple_def b, cs.not_isRightDescent_iff.mp hnb, hlen_wa]
      have h2 : cs.length (w * Γ.racgSimple b * Γ.racgSimple a) ≤ cs.length w := by
        have hle := cs.length_mul_le (w * Γ.racgSimple b) (Γ.racgSimple a)
        have hba := cs.isRightDescent_iff.mp hwb
        have hsa : cs.length (Γ.racgSimple a) = 1 := by rw [Γ.racgSimple_def, cs.length_simple]
        rw [← Γ.racgSimple_def] at hba; omega
      rw [mul_assoc, (Γ.commute_racgSimple_of_adj hadj).eq, ← mul_assoc] at h1; omega

private lemma length_mul_wordProd_altList {Γ : SimpleGraph V} :
    ∀ (n : ℕ) {a b : V}, a ≠ b → ¬ Γ.Adj a b → ∀ w : Γ.RightAngledCoxeterGroup,
      (¬ Γ.rightAngledCoxeterSystem.IsRightDescent w a) →
      (∀ x : V, Γ.rightAngledCoxeterSystem.IsRightDescent w x → ¬ Γ.Adj a x) →
      Γ.rightAngledCoxeterSystem.length
          (w * Γ.rightAngledCoxeterSystem.wordProd (altList a b n)) =
        Γ.rightAngledCoxeterSystem.length w + n ∧
      (n ≠ 0 → ∀ x : V,
        Γ.rightAngledCoxeterSystem.IsRightDescent
          (w * Γ.rightAngledCoxeterSystem.wordProd (altList a b n)) x →
          x = if n % 2 = 1 then a else b)
  | 0, _, _, _, _, _, _, _ => ⟨by simp [altList], fun h ↦ absurd rfl h⟩
  | n + 1, a, b, hab, hnadj, w, hwa, hwadj => by
    set cs := Γ.rightAngledCoxeterSystem
    have hmul : w * cs.wordProd (altList a b (n + 1)) =
        (w * Γ.racgSimple a) * cs.wordProd (altList b a n) := by
      rw [altList, cs.wordProd_cons, ← Γ.racgSimple_def, mul_assoc]
    have hlen_wa : cs.length (w * Γ.racgSimple a) = cs.length w + 1 := by
      rw [Γ.racgSimple_def]; exact cs.not_isRightDescent_iff.mp hwa
    have hdesc_wa : ∀ x : V, cs.IsRightDescent (w * Γ.racgSimple a) x → x = a := fun x hx ↦
      (isRightDescent_mul_racgSimple_iff hwa x).mp hx |>.elim id fun ⟨h1, h2⟩ ↦
        absurd h1 (hwadj x h2)
    have hnb : ¬ cs.IsRightDescent (w * Γ.racgSimple a) b := fun hb ↦ hab (hdesc_wa b hb).symm
    have hnb_adj : ∀ x : V, cs.IsRightDescent (w * Γ.racgSimple a) x → ¬ Γ.Adj b x :=
      fun x hx hadj ↦ hnadj (hdesc_wa x hx ▸ hadj.symm)
    obtain ⟨hlen_ih, hdesc_ih⟩ := length_mul_wordProd_altList n hab.symm
      (fun h ↦ hnadj h.symm) (w * Γ.racgSimple a) hnb hnb_adj
    rw [hmul]
    refine ⟨by rw [hlen_ih, hlen_wa]; omega, fun _ x hx ↦ ?_⟩
    cases n with
    | zero =>
      simp only [altList, cs.wordProd_nil, mul_one] at hx; simpa using hdesc_wa x hx
    | succ k =>
      have hk := hdesc_ih (Nat.succ_ne_zero k) x hx
      by_cases hmod : (k + 1) % 2 = 1
      · simpa [hmod, show (k + 1 + 1) % 2 ≠ 1 by omega] using hk
      · simpa [hmod, show (k + 1 + 1) % 2 = 1 by omega] using hk

private lemma length_wordProd_altList {Γ : SimpleGraph V} {a b : V} (hab : a ≠ b)
    (hnadj : ¬ Γ.Adj a b) (n : ℕ) :
    Γ.rightAngledCoxeterSystem.length (Γ.rightAngledCoxeterSystem.wordProd (altList a b n)) =
      n := by
  simpa using (length_mul_wordProd_altList n hab hnadj (1 : Γ.RightAngledCoxeterGroup)
    (not_isRightDescent_one a) (fun x hx ↦ absurd hx (not_isRightDescent_one x))).1

private lemma inv_wordProd_altList_spec {Γ : SimpleGraph V} {a b : V} (hab : a ≠ b)
    (hnadj : ¬ Γ.Adj a b) {m : ℕ} (hm : m ≠ 0) :
    Γ.rightAngledCoxeterSystem.length (Γ.rightAngledCoxeterSystem.wordProd (altList a b m))⁻¹ = m ∧
      ∀ x : V, Γ.rightAngledCoxeterSystem.IsRightDescent
        (Γ.rightAngledCoxeterSystem.wordProd (altList a b m))⁻¹ x → x = a := by
  set cs := Γ.rightAngledCoxeterSystem
  rw [← cs.wordProd_reverse, altList_reverse]
  by_cases hmod : m % 2 = 1
  · simp only [hmod, ↓reduceIte]
    have h := length_mul_wordProd_altList m hab hnadj (1 : Γ.RightAngledCoxeterGroup)
      (not_isRightDescent_one a) (fun x hx ↦ absurd hx (not_isRightDescent_one x))
    exact ⟨by simpa using h.1, fun x hx ↦ by simpa [hmod] using h.2 hm x (by simpa using hx)⟩
  · simp only [hmod, ↓reduceIte]
    have h := length_mul_wordProd_altList m hab.symm (fun h ↦ hnadj h.symm)
      (1 : Γ.RightAngledCoxeterGroup) (not_isRightDescent_one b)
      (fun x hx ↦ absurd hx (not_isRightDescent_one x))
    exact ⟨by simpa using h.1, fun x hx ↦ by simpa [hmod] using h.2 hm x (by simpa using hx)⟩

end AlternatingWords

/-! ### 3. Concrete One-Ended Non-Elementary Word-Hyperbolic Witness (`cycleGraph 5`) -/

section CycleGraphFive

private lemma adj_cycleGraph_five_succ (x : Fin 5) : (cycleGraph 5).Adj x (x + 1) := by
  revert x; decide

private lemma adj_cycleGraph_five_pred (x : Fin 5) : (cycleGraph 5).Adj x (x + 4) := by
  revert x; decide

private lemma subset_pair_of_isClique_cycleGraph_five (S : Finset (Fin 5))
    (hS : (cycleGraph 5).IsClique (S : Set (Fin 5))) : ∃ x : Fin 5, S ⊆ {x, x + 1} := by
  revert S hS; decide

private lemma connected_induce_compl_cycleGraph_five (S : Finset (Fin 5))
    (hS : (cycleGraph 5).IsClique (S : Set (Fin 5))) :
    ((cycleGraph 5).induce (S : Set (Fin 5))ᶜ).Connected := by
  obtain ⟨x, hxS⟩ := subset_pair_of_isClique_cycleGraph_five S hS
  have hnot : ∀ c : Fin 5, c ≠ 0 → c ≠ 1 → x + c ∉ S := fun c hc0 hc1 h ↦ by
    rcases Finset.mem_insert.mp (hxS h) with h0 | h1
    · exact hc0 (by rw [← add_sub_cancel_left x c, h0, sub_self])
    · exact hc1 (by rw [← add_sub_cancel_left x c, Finset.mem_singleton.mp h1, add_sub_cancel_left])
  let V' := ↥(S : Set (Fin 5))ᶜ
  let G := (cycleGraph 5).induce (S : Set (Fin 5))ᶜ
  let c2 : V' := ⟨x + 2, hnot 2 (by decide) (by decide)⟩
  let c3 : V' := ⟨x + 3, hnot 3 (by decide) (by decide)⟩
  let c4 : V' := ⟨x + 4, hnot 4 (by decide) (by decide)⟩
  have r32 : G.Reachable c3 c2 := Adj.reachable (by
    simpa [G, show x + 2 + 1 = x + 3 by abel] using (adj_cycleGraph_five_succ (x + 2)).symm)
  have r43 : G.Reachable c4 c3 := Adj.reachable (by
    simpa [G, show x + 3 + 1 = x + 4 by abel] using (adj_cycleGraph_five_succ (x + 3)).symm)
  have hfin5 : ∀ y : Fin 5, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by decide
  have hto : ∀ u : V', G.Reachable u c2 := fun ⟨u, hu⟩ ↦ by
    rcases hfin5 (u - x) with h | h | h | h | h
    · have hux : u = x := (eq_add_of_sub_eq' h).trans (add_zero x)
      subst hux
      exact (Adj.reachable (show G.Adj ⟨u, hu⟩ c4 from
        by simpa [G] using adj_cycleGraph_five_pred u)).trans (r43.trans r32)
    · have hux : u = x + 1 := eq_add_of_sub_eq' h; subst hux
      exact Adj.reachable (by simpa [G, add_assoc] using adj_cycleGraph_five_succ (x + 1))
    · have hux : u = x + 2 := eq_add_of_sub_eq' h; subst hux; exact Reachable.refl _
    · have hux : u = x + 3 := eq_add_of_sub_eq' h; subst hux; exact r32
    · have hux : u = x + 4 := eq_add_of_sub_eq' h; subst hux; exact r43.trans r32
  have _ : Nonempty V' := ⟨c2⟩
  exact ⟨fun u v ↦ (hto u).trans (hto v).symm⟩

/-- Positive witness: `(SimpleGraph.cycleGraph 5).RightAngledCoxeterGroup` is one-ended. -/
theorem isOneEnded_racg_cycleGraph_five :
    Group.IsOneEnded (cycleGraph 5).RightAngledCoxeterGroup :=
  isOneEnded_rightAngledCoxeterGroup (cycleGraph 5) connected_induce_compl_cycleGraph_five

private def c5RayPair : Fin 3 → Fin 5 × Fin 5
  | 0 => (0, 2)
  | 1 => (2, 0)
  | 2 => (3, 0)

private def c5ThreeRayMap (x : Metric.ThreeRayStar) : (cycleGraph 5).RightAngledCoxeterGroup :=
  (cycleGraph 5).rightAngledCoxeterSystem.wordProd
    (altList (c5RayPair x.val.1).1 (c5RayPair x.val.1).2 x.val.2)

private lemma c5ThreeRayMap_length_same (b : Fin 3) (m n : ℕ) :
    (cycleGraph 5).rightAngledCoxeterSystem.length
      (((cycleGraph 5).rightAngledCoxeterSystem.wordProd
          (altList (c5RayPair b).1 (c5RayPair b).2 m))⁻¹ *
        (cycleGraph 5).rightAngledCoxeterSystem.wordProd
          (altList (c5RayPair b).1 (c5RayPair b).2 n)) =
      Int.natAbs ((m : ℤ) - (n : ℤ)) := by
  set cs := (cycleGraph 5).rightAngledCoxeterSystem
  have hne : (c5RayPair b).1 ≠ (c5RayPair b).2 := by fin_cases b <;> decide
  have hnadj : ¬ (cycleGraph 5).Adj (c5RayPair b).1 (c5RayPair b).2 := by fin_cases b <;> decide
  have hle_case : ∀ {p q : ℕ}, p ≤ q →
      cs.length ((cs.wordProd (altList (c5RayPair b).1 (c5RayPair b).2 p))⁻¹ *
        cs.wordProd (altList (c5RayPair b).1 (c5RayPair b).2 q)) = q - p := fun {p q} hpq ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hpq
    rw [altList_add, cs.wordProd_append, inv_mul_cancel_left, Nat.add_sub_cancel_left]
    split_ifs
    · exact length_wordProd_altList hne hnadj k
    · exact length_wordProd_altList hne.symm (fun h ↦ hnadj h.symm) k
  rcases le_total m n with hmn | hnm
  · rw [hle_case hmn]; omega
  · have hinv : ((cs.wordProd (altList (c5RayPair b).1 (c5RayPair b).2 m))⁻¹ *
        cs.wordProd (altList (c5RayPair b).1 (c5RayPair b).2 n))⁻¹ =
        (cs.wordProd (altList (c5RayPair b).1 (c5RayPair b).2 n))⁻¹ *
        cs.wordProd (altList (c5RayPair b).1 (c5RayPair b).2 m) := by group
    rw [← cs.length_inv, hinv, hle_case hnm]; omega

private lemma c5ThreeRayMap_length_diff {b₁ b₂ : Fin 3} (hbt : b₁ < b₂) (m n : ℕ) :
    (cycleGraph 5).rightAngledCoxeterSystem.length
      (((cycleGraph 5).rightAngledCoxeterSystem.wordProd
          (altList (c5RayPair b₁).1 (c5RayPair b₁).2 m))⁻¹ *
        (cycleGraph 5).rightAngledCoxeterSystem.wordProd
          (altList (c5RayPair b₂).1 (c5RayPair b₂).2 n)) = m + n := by
  set Γ := cycleGraph 5
  set cs := Γ.rightAngledCoxeterSystem
  by_cases hm : m = 0
  · subst hm
    have hne : (c5RayPair b₂).1 ≠ (c5RayPair b₂).2 := by fin_cases b₂ <;> decide
    have hnadj : ¬ Γ.Adj (c5RayPair b₂).1 (c5RayPair b₂).2 := by fin_cases b₂ <;> decide
    simpa [altList] using length_wordProd_altList hne hnadj n
  · fin_cases b₁ <;> fin_cases b₂
    all_goals try exact absurd hbt (by decide)
    · obtain ⟨hlen, hdesc⟩ := inv_wordProd_altList_spec (Γ := Γ)
        (a := (0 : Fin 5)) (b := 2) (by decide) (by decide) hm
      have h := length_mul_wordProd_altList n (Γ := Γ) (a := (2 : Fin 5)) (b := 0)
        (by decide) (by decide) (cs.wordProd (altList 0 2 m))⁻¹
        (fun h2 ↦ absurd (hdesc 2 h2) (by decide))
        (fun x hx hadj ↦ absurd (hdesc x hx ▸ hadj) (by decide))
      dsimp only [c5RayPair]; rw [h.1, hlen]
    · obtain ⟨hlen, hdesc⟩ := inv_wordProd_altList_spec (Γ := Γ)
        (a := (0 : Fin 5)) (b := 2) (by decide) (by decide) hm
      have h := length_mul_wordProd_altList n (Γ := Γ) (a := (3 : Fin 5)) (b := 0)
        (by decide) (by decide) (cs.wordProd (altList 0 2 m))⁻¹
        (fun h3 ↦ absurd (hdesc 3 h3) (by decide))
        (fun x hx hadj ↦ absurd (hdesc x hx ▸ hadj) (by decide))
      dsimp only [c5RayPair]; rw [h.1, hlen]
    · obtain ⟨hlen, hdesc⟩ := inv_wordProd_altList_spec (Γ := Γ)
        (a := (2 : Fin 5)) (b := 0) (by decide) (by decide) hm
      cases n with
      | zero => simpa [c5RayPair, altList] using hlen
      | succ k =>
        let w := (cs.wordProd (altList (2 : Fin 5) 0 m))⁻¹
        have hw3 : ¬ cs.IsRightDescent w 3 := fun h3 ↦ absurd (hdesc 3 h3) (by decide)
        have hlen3 : cs.length (w * Γ.racgSimple 3) = m + 1 := by
          rw [Γ.racgSimple_def, cs.not_isRightDescent_iff.mp hw3, hlen]
        have hdesc3 : ∀ x : Fin 5, cs.IsRightDescent (w * Γ.racgSimple 3) x → x = 3 ∨ x = 2 :=
          fun x hx ↦ (isRightDescent_mul_racgSimple_iff hw3 x).mp hx |>.elim Or.inl
            fun ⟨_, hwx⟩ ↦ Or.inr (hdesc x hwx)
        have h := length_mul_wordProd_altList k (Γ := Γ) (a := (0 : Fin 5)) (b := 3)
          (by decide) (by decide) (w * Γ.racgSimple 3)
          (fun h0 ↦ by rcases hdesc3 0 h0 with h | h <;> exact absurd h (by decide))
          (fun x hx hadj ↦ by
            rcases hdesc3 x hx with rfl | rfl <;> exact absurd hadj (by decide))
        change cs.length (w * cs.wordProd (altList 3 0 (k + 1))) = m + (k + 1)
        rw [altList, cs.wordProd_cons, ← Γ.racgSimple_def, ← mul_assoc, h.1, hlen3]; omega

/-- Positive witness: `(SimpleGraph.cycleGraph 5).RightAngledCoxeterGroup` is non-elementary
word-hyperbolic. -/
theorem isNonElementaryWordHyperbolic_racg_cycleGraph_five :
    Group.IsNonElementaryWordHyperbolic (cycleGraph 5).RightAngledCoxeterGroup := by
  set Γ := cycleGraph 5
  set S : Set Γ.RightAngledCoxeterGroup := insert 1 (Set.range Γ.racgSimple)
  have hS := isFiniteSymmGenSet_insert_one_range_racgSimple Γ
  rw [Group.isNonElementaryWordHyperbolic_iff_of_isFiniteSymmGenSet hS]
  have hhyp : @Metric.IsGromovHyperbolic Γ.RightAngledCoxeterGroup
      hS.wordMetricSpace.toPseudoMetricSpace :=
    (TauCeti.isWordHyperbolicGroup_iff_of_isFiniteSymmGenSet hS).mp
      isWordHyperbolicGroup_racg_cycleGraph_five.2
  refine @Metric.IsNonElementaryHyperbolic.mk _ hS.wordMetricSpace.toPseudoMetricSpace
    hhyp fun hel ↦ ?_
  have hwl : ∀ w : Γ.RightAngledCoxeterGroup,
      Group.wordLength S w = Γ.rightAngledCoxeterSystem.length w := fun w ↦ by
    rw [← Γ.wordLength_range_racgSimple w, Group.wordLength_def, Group.wordLength_def]
    congr 1; dsimp only [S]
    rw [Group.symmUnit_def, Group.symmUnit_def, Set.inv_insert, inv_one, inv_range_racgSimple,
      Set.union_self, Set.union_self, Set.insert_eq, Set.union_comm {1}, Set.union_assoc,
      Set.union_self]
  have hdist : ∀ u v : Γ.RightAngledCoxeterGroup,
      @Dist.dist Γ.RightAngledCoxeterGroup hS.wordMetricSpace.toDist u v =
        (Γ.rightAngledCoxeterSystem.length (u⁻¹ * v) : ℝ) := fun u v ↦ by
    rw [hS.wordMetricSpace_dist, Group.cayleyWordDist_def,
      Group.cayleyWordLength_eq_wordLength hS.one_mem hS.inv_eq_self, hwl]
  have hqi : @Metric.IsQuasiIsometricEmbedding Metric.ThreeRayStar Γ.RightAngledCoxeterGroup
      _ hS.wordMetricSpace.toPseudoMetricSpace 1 0 c5ThreeRayMap := by
    refine ⟨le_rfl, le_rfl, fun x y ↦ ?_⟩
    have heq : @Dist.dist Γ.RightAngledCoxeterGroup hS.wordMetricSpace.toDist
        (c5ThreeRayMap x) (c5ThreeRayMap y) = Dist.dist x y := by
      rw [hdist]
      change ((cycleGraph 5).rightAngledCoxeterSystem.length
          ((c5ThreeRayMap x)⁻¹ * c5ThreeRayMap y) : ℝ) =
        if x.val.1 = y.val.1 then |(x.val.2 : ℝ) - (y.val.2 : ℝ)| else (x.val.2 : ℝ) + (y.val.2 : ℝ)
      by_cases hxy : x.val.1 = y.val.1
      · simp only [hxy, ↓reduceIte]
        rw [c5ThreeRayMap, c5ThreeRayMap, hxy, c5ThreeRayMap_length_same, ← Int.cast_natCast,
          Int.natCast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      · simp only [hxy, ↓reduceIte]
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · rw [c5ThreeRayMap, c5ThreeRayMap, c5ThreeRayMap_length_diff hlt, Nat.cast_add]
        · have hinv : ((c5ThreeRayMap x)⁻¹ * c5ThreeRayMap y)⁻¹ =
              (c5ThreeRayMap y)⁻¹ * c5ThreeRayMap x := by group
          rw [← (cycleGraph 5).rightAngledCoxeterSystem.length_inv, hinv, c5ThreeRayMap,
            c5ThreeRayMap, c5ThreeRayMap_length_diff hgt, Nat.cast_add, add_comm]
    rw [heq, inv_one, one_mul, sub_zero, add_zero]; exact ⟨le_rfl, le_rfl⟩
  exact Metric.not_isElementarilyEmbeddable_threeRayStar
    (@Metric.IsQuasiIsometricEmbedding.isElementarilyEmbeddable Metric.ThreeRayStar
      Γ.RightAngledCoxeterGroup _ hS.wordMetricSpace.toPseudoMetricSpace 1 0 _ hqi hel)

end CycleGraphFive

/-! ### 4. Sharpness Counterexample (`(⊥ : SimpleGraph (Fin 2))`) -/

section SharpnessCounterexample

private lemma isLeftDescent_unique_bot_fin_two
    {w : (⊥ : SimpleGraph (Fin 2)).RightAngledCoxeterGroup} {a b : Fin 2}
    (ha : (⊥ : SimpleGraph (Fin 2)).rightAngledCoxeterSystem.IsLeftDescent w a)
    (hb : (⊥ : SimpleGraph (Fin 2)).rightAngledCoxeterSystem.IsLeftDescent w b) : a = b := by
  by_contra hne; exact (⊥ : SimpleGraph (Fin 2)).isClique_leftDescentSet w ha hb hne

private lemma isLeftDescent_mul_simple_of_not_isRightDescent {V : Type*} {Γ : SimpleGraph V}
    {u : Γ.RightAngledCoxeterGroup} {a j : V}
    (ha : Γ.rightAngledCoxeterSystem.IsLeftDescent u a)
    (hj : ¬ Γ.rightAngledCoxeterSystem.IsRightDescent u j) :
    Γ.rightAngledCoxeterSystem.IsLeftDescent (u * Γ.racgSimple j) a := by
  set cs := Γ.rightAngledCoxeterSystem
  by_contra hna
  have h1 := cs.not_isLeftDescent_iff.mp hna
  have h2 := cs.not_isRightDescent_iff.mp hj
  have h3 := cs.isLeftDescent_iff.mp ha
  have hle := cs.length_mul_le (cs.simple a * u) (Γ.racgSimple j)
  have hsj : cs.length (Γ.racgSimple j) = 1 := by rw [Γ.racgSimple_def, cs.length_simple]
  rw [← Γ.racgSimple_def] at h2; rw [mul_assoc] at hle; omega

/-- Unconditional sharpness counterexample (proved under standard Lean axioms):
`(⊥ : SimpleGraph (Fin 2)).RightAngledCoxeterGroup` (the infinite dihedral group `D_∞`, where
the empty clique separates `Fin 2`) is not one-ended. -/
theorem not_isOneEnded_racg_bot_fin_two :
    ¬ Group.IsOneEnded (⊥ : SimpleGraph (Fin 2)).RightAngledCoxeterGroup := by
  set Γ := (⊥ : SimpleGraph (Fin 2))
  set cs := Γ.rightAngledCoxeterSystem
  set X := Γ.davisOneSkeleton
  intro h1
  have hS := isFiniteSymmGenSet_insert_one_range_racgSimple Γ
  have hend : X.endCount = 1 := by
    have h := (Group.isOneEnded_iff_endCount_mulCayley hS).mp h1
    rwa [SimpleGraph.mulCayley_insert_one, ← Γ.davisOneSkeleton_eq_mulCayley] at h
  have hstep : ∀ {x y : Γ.RightAngledCoxeterGroup}, x ≠ 1 → y ≠ 1 → X.Adj x y →
      ∀ a : Fin 2, cs.IsLeftDescent x a ↔ cs.IsLeftDescent y a := by
    intro x y hx hy hadj a
    obtain ⟨j, rfl⟩ := (Γ.davisOneSkeleton_adj_def x y).mp hadj
    by_cases hj : cs.IsRightDescent x j
    · have hj' : ¬ cs.IsRightDescent (x * Γ.racgSimple j) j := by
        rw [Γ.racgSimple_def]; exact cs.isRightDescent_iff_not_isRightDescent_mul.mp hj
      obtain ⟨b, hb⟩ := cs.exists_leftDescent_of_ne_one hy
      have hbx : cs.IsLeftDescent x b := by
        have := isLeftDescent_mul_simple_of_not_isRightDescent hb hj'
        rwa [mul_assoc, Γ.racgSimple_mul_self, mul_one] at this
      exact ⟨fun ha ↦ isLeftDescent_unique_bot_fin_two ha hbx ▸ hb,
        fun ha ↦ isLeftDescent_unique_bot_fin_two ha hb ▸ hbx⟩
    · obtain ⟨b, hb⟩ := cs.exists_leftDescent_of_ne_one hx
      have hby : cs.IsLeftDescent (x * Γ.racgSimple j) b :=
        isLeftDescent_mul_simple_of_not_isRightDescent hb hj
      exact ⟨fun ha ↦ isLeftDescent_unique_bot_fin_two ha hb ▸ hby,
        fun ha ↦ isLeftDescent_unique_bot_fin_two ha hby ▸ hb⟩
  have hwalk : ∀ {u v : Γ.RightAngledCoxeterGroup} (p : X.Walk u v),
      (∀ z ∈ p.support, z ∉ ({(1 : Γ.RightAngledCoxeterGroup)} : Set _)) →
      ∀ a : Fin 2, cs.IsLeftDescent u a ↔ cs.IsLeftDescent v a := by
    intro u v p; induction p with
    | nil => intro _ _; exact Iff.rfl
    | @cons u w v huw q ih =>
      intro hp a
      have hu : u ≠ 1 := Set.notMem_singleton_iff.mp (hp u (by simp))
      have hw : w ≠ 1 := Set.notMem_singleton_iff.mp (hp w (by simp))
      exact (hstep hu hw huw a).trans (ih (fun z hz ↦ hp z (by simp [hz])) a)
  let ray : Fin 2 → ℕ → Γ.RightAngledCoxeterGroup := fun i n ↦
    cs.wordProd (altList i (1 - i) (n + 1))
  have hray_len : ∀ (i : Fin 2) (n : ℕ), cs.length (ray i n) = n + 1 := fun i n ↦
    length_wordProd_altList (by fin_cases i <;> decide) (fun h ↦ h) (n + 1)
  let K : Finset Γ.RightAngledCoxeterGroup := {1}
  have hray_ne1 : ∀ (i : Fin 2) (n : ℕ), ray i n ∉ (K : Set Γ.RightAngledCoxeterGroup) := by
    intro i n h
    have h1eq : ray i n = 1 := by simpa [K] using h
    have hlen := hray_len i n; rw [h1eq, cs.length_one] at hlen; omega
  have hray_adj : ∀ (i : Fin 2) (n : ℕ), X.Adj (ray i n) (ray i (n + 1)) := fun i n ↦ by
    refine (Γ.davisOneSkeleton_adj_def _ _).mpr ⟨if (n + 1) % 2 = 0 then i else 1 - i, ?_⟩
    change cs.wordProd (altList i (1 - i) (n + 1 + 1)) = _
    rw [altList_add, cs.wordProd_append]
    split_ifs <;> simp [ray, altList, Γ.racgSimple_def, cs]
  let comp : Fin 2 → X.ComponentCompl (K : Set Γ.RightAngledCoxeterGroup) :=
    fun i ↦ X.componentComplMk (hray_ne1 i 0)
  have hray_mem : ∀ (i : Fin 2) (n : ℕ), ray i n ∈ comp i := fun i n ↦ by
    induction n with
    | zero => exact X.componentComplMk_mem (hray_ne1 i 0)
    | succ n ih =>
      exact SimpleGraph.ComponentCompl.mem_of_adj _ _ ih (hray_ne1 i (n + 1)) (hray_adj i n)
  have hcomp_inf : ∀ i : Fin 2, (comp i : Set Γ.RightAngledCoxeterGroup).Infinite := fun i ↦ by
    refine (Set.infinite_range_of_injective (f := ray i) fun m n hmn ↦ ?_).mono ?_
    · have hlen := congrArg cs.length hmn; rw [hray_len, hray_len] at hlen; omega
    · rintro _ ⟨n, rfl⟩; exact hray_mem i n
  have hcomp_ne : comp 0 ≠ comp 1 := fun heq ↦ by
    obtain ⟨p, hp⟩ := (comp 0).exists_walk_avoiding (hray_mem 0 0) (heq ▸ hray_mem 1 0)
    have hiff := hwalk p (fun z hz ↦ by simpa [K] using hp z hz) 0
    have h0 : cs.IsLeftDescent (ray 0 0) 0 := by rw [cs.isLeftDescent_iff]; simp [ray, altList]
    have hlen1 := cs.isLeftDescent_iff.mp (hiff.mp h0)
    simp only [ray, altList, cs.wordProd_cons, cs.wordProd_nil, mul_one, cs.length_simple] at hlen1
    have h0eq : cs.simple (0 : Fin 2) * cs.simple 1 = 1 := cs.length_eq_zero_iff.mp (by omega)
    have hseq : cs.simple (0 : Fin 2) = cs.simple 1 := by
      calc cs.simple (0 : Fin 2) = cs.simple 0 * (cs.simple 1 * cs.simple 1) := by simp
        _ = (cs.simple 0 * cs.simple 1) * cs.simple 1 := by rw [mul_assoc]
        _ = cs.simple 1 := by rw [h0eq, one_mul]
    exact absurd (cs.simple_injective hseq) (by decide)
  have hinj : Function.Injective (fun i : Fin 2 ↦
      (⟨comp i, hcomp_inf i⟩ :
        {C : X.ComponentCompl (K : Set Γ.RightAngledCoxeterGroup) //
          (C : Set Γ.RightAngledCoxeterGroup).Infinite})) := by
    intro i j hij
    have hc := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hc hcomp_ne | exact absurd hc.symm hcomp_ne
  have h2le : (2 : ℕ∞) ≤ X.endCount := by
    have hcard : (2 : ℕ∞) = ENat.card (Fin 2) := by
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat]
    rw [hcard]
    exact (ENat.card_le_card_of_injective hinj).trans
      (SimpleGraph.card_infinite_componentCompl_le_endCount X K)
  rw [hend] at h2le; exact absurd h2le (by decide)

end SharpnessCounterexample

end SimpleGraph

end
