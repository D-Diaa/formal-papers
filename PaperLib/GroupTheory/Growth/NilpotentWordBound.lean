module

public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Nilpotent

import PaperLib.GroupTheory.Commutator.ThreeSubgroups
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Polynomial Word-Ball Bounds for Nilpotent and Virtually Nilpotent Groups

Wolf's polynomial growth theorem on `Group.symmUnit (S : Set G) ^ n` and `Set.ncard` for nilpotent
and virtually nilpotent groups, exponential obstruction, and concrete witnesses on
`Multiplicative ℤ` and `FreeGroup (Fin 2)`. All results hold under standard Lean axioms.

## Main declarations

- `Group.exists_wordBall_ncard_le_pow_of_lowerCentralSeries_eq_bot`: Hall--Bass polynomial
  word-ball upper bound for finite subsets when `(⊤ : Subgroup G).lowerCentralSeries c = ⊥`.
- `Group.exists_pow_ncard_le_pow_of_isNilpotent`: Wolf's polynomial growth upper bound
  `((S ^ n).ncard : ℝ) ≤ C * (n + 1 : ℝ) ^ d` for finite subsets of a nilpotent group.
- `Group.exists_pow_ncard_le_pow_of_isVirtuallyNilpotent`: Wolf's polynomial growth upper bound
  for finite subsets of a virtually nilpotent group via Schreier coset reduction.
- `Group.exists_wordBall_ncard_le_pow_of_isVirtuallyNilpotent`: symmetric word-ball polynomial
  upper bound for virtually nilpotent groups.
- `Group.not_isVirtuallyNilpotent_of_two_pow_le_ncard_pow`: exponential-growth obstruction to
  virtual nilpotency.
- `Group.symmUnit_intSymmetricGenSet_pow_ncard_le`: linear growth witness on `Multiplicative ℤ`
  over `Group.intSymmetricGenSet`.
- `Group.nontrivial_fg_isNilpotent_multiplicative_int`: concrete witness of a nontrivial, finitely
  generated nilpotent and virtually nilpotent group.
- `Group.two_pow_le_ncard_pow_freeGroup_fin_two`: exponential lower bound
  `2 ^ n ≤ ({FreeGroup.of 0, FreeGroup.of 1} ^ n).ncard` on `FreeGroup (Fin 2)`.
- `Group.freeGroup_two_not_isVirtuallyNilpotent`: non-virtual-nilpotency of `FreeGroup (Fin 2)`.
- `Group.nontrivial_fg_freeGroup_fin_two`: concrete witness of a nontrivial, finitely generated
  group that is not virtually nilpotent.
-/

public section

open scoped commutatorElement Pointwise

namespace Group

section FinsetWordBalls
private lemma set_pow_subset_pow {G : Type*} [Group G] {A B : Set G} (hAB : A ⊆ B) :
    ∀ n : ℕ, A ^ n ⊆ B ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, pow_succ]; exact Set.mul_subset_mul (set_pow_subset_pow hAB n) hAB

private lemma set_pow_finite {G : Type*} [Group G] {S : Set G} (hS : S.Finite) :
    ∀ n : ℕ, (S ^ n).Finite
  | 0 => by rw [pow_zero]; exact Set.finite_one
  | n + 1 => by rw [pow_succ]; exact (set_pow_finite hS n).mul hS
variable {G : Type*} [Group G] [DecidableEq G]
private def symmUnitFinset (S : Finset G) : Finset G := S ∪ S⁻¹ ∪ {1}

private lemma coe_symmUnitFinset (S : Finset G) :
    (symmUnitFinset S : Set G) = symmUnit (S : Set G) := by simp [symmUnitFinset, symmUnit_def]

private def finsetWordBall (S : Finset G) : ℕ → Finset G
  | 0 => {1}
  | n + 1 => finsetWordBall S n * symmUnitFinset S

private lemma coe_finsetWordBall (S : Finset G) :
    ∀ n : ℕ, (finsetWordBall S n : Set G) = symmUnit (S : Set G) ^ n
  | 0 => by rw [finsetWordBall, Finset.coe_singleton, Set.singleton_one, pow_zero]
  | n + 1 => by
    rw [finsetWordBall, Finset.coe_mul, coe_finsetWordBall S n, coe_symmUnitFinset, pow_succ]
end FinsetWordBalls

section DecidableHallBass
variable {G : Type*} [Group G] [DecidableEq G]
private def hallBassWeightFinset (S : Finset G) : ℕ → Finset G
  | 0 => ∅
  | 1 => symmUnitFinset S
  | w + 2 => (Finset.Icc 1 (w + 1)).attach.biUnion fun ⟨p, hp⟩ ↦
      have _hp_lt : p < w + 2 := by have := (Finset.mem_Icc.mp hp).2; omega
      have _hq_lt : w + 2 - p < w + 2 := by have := (Finset.mem_Icc.mp hp).1; omega
      (hallBassWeightFinset S p ×ˢ hallBassWeightFinset S (w + 2 - p)).biUnion fun xy ↦
        {⁅xy.1, xy.2⁆, ⁅xy.1, xy.2⁆⁻¹}
termination_by w => w

private lemma hallBassWeightFinset_add_two (S : Finset G) (w : ℕ) :
    hallBassWeightFinset S (w + 2) = (Finset.Icc 1 (w + 1)).biUnion fun p ↦
      (hallBassWeightFinset S p ×ˢ hallBassWeightFinset S (w + 2 - p)).biUnion fun xy ↦
        {⁅xy.1, xy.2⁆, ⁅xy.1, xy.2⁆⁻¹} := by
  rw [hallBassWeightFinset]; ext x
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨p, hp, h⟩, fun ⟨p, hp, h⟩ ↦ ⟨p, hp, h⟩⟩

private lemma commutatorElement_mem_hallBassWeightFinset {S : Finset G} {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {x y : G}
    (hx : x ∈ hallBassWeightFinset S p) (hy : y ∈ hallBassWeightFinset S q) :
    ⁅x, y⁆ ∈ hallBassWeightFinset S (p + q) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p + q = k + 2 := ⟨p + q - 2, by omega⟩
  rw [hk, hallBassWeightFinset_add_two, Finset.mem_biUnion]
  refine ⟨p, Finset.mem_Icc.mpr ⟨hp, by omega⟩, Finset.mem_biUnion.mpr ⟨(x, y),
    Finset.mem_product.mpr ⟨hx, by rwa [show k + 2 - p = q by omega]⟩, by simp⟩⟩

private lemma inv_mem_hallBassWeightFinset {S : Finset G} :
    ∀ {w : ℕ} {x : G}, x ∈ hallBassWeightFinset S w → x⁻¹ ∈ hallBassWeightFinset S w
  | 0, _, hx => by rw [hallBassWeightFinset] at hx; simp at hx
  | 1, _, hx => by
    rw [hallBassWeightFinset, ← Finset.mem_coe, coe_symmUnitFinset] at hx ⊢
    exact inv_mem_symmUnit_of_mem hx
  | w + 2, _, hx => by
    rw [hallBassWeightFinset_add_two] at hx ⊢
    obtain ⟨p, hp, hxy⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨xy, hprod, hpair⟩ := Finset.mem_biUnion.mp hxy
    refine Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr ⟨xy, hprod,
      (Finset.mem_insert.mp hpair).elim (fun h ↦ by simp [h])
        (fun hinv ↦ by rw [Finset.mem_singleton.mp hinv, inv_inv]; simp)⟩⟩

private lemma mem_lowerCentralSeries_of_mem_hallBassWeightFinset {S : Finset G} :
    ∀ {w : ℕ}, 1 ≤ w → ∀ {x : G}, x ∈ hallBassWeightFinset S w →
      x ∈ (⊤ : Subgroup G).lowerCentralSeries (w - 1) := by
  intro w; induction w using Nat.strong_induction_on with | ind w ih =>
  intro hw x hx; rcases w with _ | _ | w
  · omega
  · simp
  · rw [hallBassWeightFinset_add_two] at hx
    obtain ⟨p, hp_mem, hxy⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨⟨u, v⟩, hprod, hpair⟩ := Finset.mem_biUnion.mp hxy
    obtain ⟨hp1, _⟩ := Finset.mem_Icc.mp hp_mem; obtain ⟨hu, hv⟩ := Finset.mem_product.mp hprod
    have hcomm : ⁅u, v⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (w + 1) :=
      (show p - 1 + (w + 2 - p - 1) + 1 = w + 1 by omega) ▸
        Subgroup.commutator_lowerCentralSeries_le (p - 1) (w + 2 - p - 1)
          (Subgroup.commutator_mem_commutator (ih p (by omega) hp1 hu)
            (ih (w + 2 - p) (by omega) (by omega) hv))
    exact (Finset.mem_insert.mp hpair).elim (fun h ↦ h ▸ hcomm)
      (fun hinv ↦ Finset.mem_singleton.mp hinv ▸ Subgroup.inv_mem _ hcomm)

private lemma commute_of_mem_hallBassWeightFinset_of_gt {S : Finset G} {c : ℕ}
    (hc : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hgt : c < p + q) {x y : G}
    (hx : x ∈ hallBassWeightFinset S p) (hy : y ∈ hallBassWeightFinset S q) : x * y = y * x := by
  have hcomm := Subgroup.commutator_lowerCentralSeries_le (p - 1) (q - 1)
    (Subgroup.commutator_mem_commutator (mem_lowerCentralSeries_of_mem_hallBassWeightFinset hp hx)
      (mem_lowerCentralSeries_of_mem_hallBassWeightFinset hq hy))
  exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp
    (hc ▸ Subgroup.lowerCentralSeries_antitone ⊤ (by omega) hcomm))

private noncomputable def hallBassLetters (S : Finset G) (c : ℕ) : List (G × ℕ) :=
  (List.range c).flatMap fun k ↦ (hallBassWeightFinset S (k + 1)).toList.map fun g ↦ (g, k + 1)

private lemma mem_hallBassLetters_iff {S : Finset G} {c : ℕ} {p : G × ℕ} :
    p ∈ hallBassLetters S c ↔ 1 ≤ p.2 ∧ p.2 ≤ c ∧ p.1 ∈ hallBassWeightFinset S p.2 := by
  rcases p with ⟨g, w⟩; simp only [hallBassLetters, List.mem_flatMap, List.mem_range,
    List.mem_map, Finset.mem_toList, Prod.mk.injEq]
  exact ⟨by rintro ⟨k, hkc, x, hx, rfl, rfl⟩; exact ⟨by omega, by omega, hx⟩,
    fun ⟨hw1, hwc, hg⟩ ↦ ⟨w - 1, by omega, g, by rwa [show w - 1 + 1 = w by omega], rfl, by omega⟩⟩

private lemma hallBassLetters_weight_bounds {S : Finset G} {c : ℕ}
    (i : Fin (hallBassLetters S c).length) : 1 ≤ ((hallBassLetters S c).get i).2 ∧
    ((hallBassLetters S c).get i).2 ≤ c ∧
    ((hallBassLetters S c).get i).1 ∈ hallBassWeightFinset S ((hallBassLetters S c).get i).2 :=
  mem_hallBassLetters_iff.mp (List.get_mem (hallBassLetters S c) i)

private lemma lt_of_weight_lt_hallBassLetters {S : Finset G} {c : ℕ}
    {i j : Fin (hallBassLetters S c).length}
    (hw : ((hallBassLetters S c).get i).2 < ((hallBassLetters S c).get j).2) : i < j := by
  have haux : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → List.Pairwise (fun a b : G × ℕ ↦ a.2 ≤ b.2)
      (l.flatMap fun k ↦ (hallBassWeightFinset S (k + 1)).toList.map fun g ↦ (g, k + 1)) := by
    intro l hl; induction hl with
    | nil => simp
    | @cons k _ hrel _ ih =>
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨List.pairwise_map.mpr (List.pairwise_iff_getElem.mpr fun _ _ _ _ _ ↦ le_rfl),
        ih, fun a ha b hb ↦ ?_⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; obtain ⟨k', hk', hb'⟩ := List.mem_flatMap.mp hb
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb'; exact Nat.succ_le_succ (hrel k' hk')
  have hpw := haux (List.range c) (List.pairwise_lt_range.imp le_of_lt)
  by_contra! hge
  exact (lt_or_eq_of_le hge).elim (fun hlt ↦ hw.not_ge (List.pairwise_iff_get.mp hpw j i hlt))
    (fun heq ↦ lt_irrefl _ (heq ▸ hw))

private lemma exists_fin_hallBassLetters {S : Finset G} {c w : ℕ} {g : G}
    (hw1 : 1 ≤ w) (hwc : w ≤ c) (hg : g ∈ hallBassWeightFinset S w) :
    ∃ idx : Fin (hallBassLetters S c).length, (hallBassLetters S c).get idx = (g, w) :=
  List.mem_iff_get.mp (mem_hallBassLetters_iff.mpr ⟨hw1, hwc, hg⟩)
end DecidableHallBass

section FormalWords
private def weightCount {α : Type*} (L : List (α × ℕ)) (w : ℕ) (W : List (Fin L.length)) : ℕ :=
  W.countP fun idx ↦ (L.get idx).2 == w

private lemma weightCount_cons {α : Type*} (L : List (α × ℕ)) (w : ℕ) (idx : Fin L.length)
    (W : List (Fin L.length)) : weightCount L w (idx :: W) =
    weightCount L w W + if (L.get idx).2 = w then 1 else 0 := by
  simp only [weightCount, List.countP_cons, beq_iff_eq]

private lemma weightCount_append {α : Type*} (L : List (α × ℕ)) (w : ℕ)
    (W₁ W₂ : List (Fin L.length)) : weightCount L w (W₁ ++ W₂) =
    weightCount L w W₁ + weightCount L w W₂ := by simp [weightCount, List.countP_append]

private lemma count_le_weightCount {α : Type*} (L : List (α × ℕ)) (t : Fin L.length)
    (W : List (Fin L.length)) : W.count t ≤ weightCount L (L.get t).2 W := by
  induction W with
  | nil => simp [weightCount]
  | cons idx W ih =>
    rw [List.count_cons, weightCount_cons]; by_cases h : idx = t
    · subst h; simp only [beq_self_eq_true, ↓reduceIte]; omega
    · rw [beq_false_of_ne h]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega

private lemma split_at_first_occurrence {α : Type*} (t : α) :
    ∀ W : List α, t ∈ W → ∃ pref suff : List α, W = pref ++ t :: suff ∧ ∀ x ∈ pref, x ≠ t
  | [], h => (List.not_mem_nil h).elim
  | x :: xs, h => by
    classical
    by_cases hxt : x = t
    · subst hxt; exact ⟨[], xs, rfl, fun _ hy ↦ (List.not_mem_nil hy).elim⟩
    · obtain ⟨pref, suff, rfl, hne⟩ :=
        split_at_first_occurrence t xs ((List.mem_cons.mp h).resolve_left (Ne.symm hxt))
      exact ⟨x :: pref, suff, rfl, fun y hy ↦ (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hxt) (hne y)⟩

private def evalFormalWord {G : Type*} [Group G] (L : List (G × ℕ))
    (W : List (Fin L.length)) : G := (W.map fun idx ↦ (L.get idx).1).prod

private lemma evalFormalWord_cons {G : Type*} [Group G] (L : List (G × ℕ)) (idx : Fin L.length)
    (W : List (Fin L.length)) :
    evalFormalWord L (idx :: W) = (L.get idx).1 * evalFormalWord L W := by simp [evalFormalWord]

private lemma evalFormalWord_append {G : Type*} [Group G] (L : List (G × ℕ))
    (W₁ W₂ : List (Fin L.length)) :
    evalFormalWord L (W₁ ++ W₂) = evalFormalWord L W₁ * evalFormalWord L W₂ := by
  simp [evalFormalWord]

private def nextWeightBound (K : ℕ → ℕ) (wt : ℕ) : ℕ → ℕ
  | w => if hw : w ≤ wt ∨ wt = 0 then K w else
      have _hdec : w - wt < w := by omega
      K w + K wt * nextWeightBound K wt (w - wt)
termination_by w => w

private lemma weightCount_seq_le_nextWeightBound {α : Type*} (L : List (α × ℕ))
    {wt k n : ℕ} (hwt : 1 ≤ wt) {K : ℕ → ℕ} (hk : k ≤ K wt * n ^ wt)
    (seq : Fin (k + 1) → List (Fin L.length))
    (h0 : ∀ w : ℕ, 1 ≤ w → weightCount L w (seq 0) ≤ K w * n ^ w)
    (hlow : ∀ j : Fin k, ∀ w : ℕ, w ≤ wt →
      weightCount L w (seq j.succ) ≤ weightCount L w (seq j.castSucc))
    (hhigh : ∀ j : Fin k, ∀ w : ℕ, wt < w → weightCount L w (seq j.succ) ≤
      weightCount L w (seq j.castSucc) + weightCount L (w - wt) (seq j.castSucc)) :
    ∀ w : ℕ, 1 ≤ w → ∀ i : Fin (k + 1),
      weightCount L w (seq i) ≤ nextWeightBound K wt w * n ^ w := by
  intro w; induction w using Nat.strong_induction_on with | ind w ih =>
  intro hw1 i; by_cases hle : w ≤ wt
  · rw [nextWeightBound, dite_eq_left (Or.inl hle)]
    exact Fin.induction (h0 w hw1) (fun j hj ↦ (hlow j w hle).trans hj) i
  · push Not at hle; rw [nextWeightBound, dite_eq_right (by omega)]
    have hprev (j : Fin k) : weightCount L (w - wt) (seq j.castSucc) ≤
        nextWeightBound K wt (w - wt) * n ^ (w - wt) := ih (w - wt) (by omega) (by omega) _
    have hstep : ∀ i : Fin (k + 1), weightCount L w (seq i) ≤
        K w * n ^ w + (i : ℕ) * (nextWeightBound K wt (w - wt) * n ^ (w - wt)) :=
      Fin.induction (by simpa using h0 w hw1) fun j hj ↦
        (hhigh j w hle).trans ((Nat.add_le_add hj (hprev j)).trans_eq
          (by rw [Fin.val_castSucc, Fin.val_succ, Nat.succ_mul, Nat.add_assoc]))
    have hi_le : (i : ℕ) ≤ K wt * n ^ wt := (Nat.le_of_lt_succ i.isLt).trans hk
    have hpow_eq : n ^ wt * n ^ (w - wt) = n ^ w := by rw [← pow_add, Nat.add_sub_of_le hle.le]
    exact (hstep i).trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hi_le) _).trans_eq
      ((by ring : K w * n ^ w + (K wt * n ^ wt) * (nextWeightBound K wt (w - wt) * n ^ (w - wt)) =
        K w * n ^ w + (K wt * nextWeightBound K wt (w - wt)) * (n ^ wt * n ^ (w - wt))).trans
        (by rw [hpow_eq, Nat.add_mul])))
end FormalWords

section CollectionPulls
variable {G : Type*} [Group G] [DecidableEq G]
private lemma single_pull_prefix {S : Finset G} {c : ℕ}
    (hc : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) (t : Fin (hallBassLetters S c).length) :
    ∀ pref : List (Fin (hallBassLetters S c).length), (∀ idx ∈ pref, t < idx) →
      ∃ pref' : List (Fin (hallBassLetters S c).length),
        evalFormalWord (hallBassLetters S c) pref * ((hallBassLetters S c).get t).1 =
          ((hallBassLetters S c).get t).1 * evalFormalWord (hallBassLetters S c) pref' ∧
        (∀ idx ∈ pref', t < idx) ∧ (∀ w : ℕ, w ≤ ((hallBassLetters S c).get t).2 →
          weightCount (hallBassLetters S c) w pref' ≤ weightCount (hallBassLetters S c) w pref) ∧
        (∀ w : ℕ, ((hallBassLetters S c).get t).2 < w →
          weightCount (hallBassLetters S c) w pref' ≤ weightCount (hallBassLetters S c) w pref +
            weightCount (hallBassLetters S c) (w - ((hallBassLetters S c).get t).2) pref)
  | [], _ => ⟨[], by simp [evalFormalWord], fun _ h ↦ (List.not_mem_nil h).elim,
      fun _ _ ↦ le_rfl, fun _ _ ↦ by simp [weightCount]⟩
  | s :: rest, hlt => by
    have hs_gt : t < s := hlt s List.mem_cons_self
    obtain ⟨rest', heval_rest, hgt_rest, hle_low, hle_high⟩ :=
      single_pull_prefix hc t rest fun idx hidx ↦ hlt idx (List.mem_cons_of_mem s hidx)
    obtain ⟨ws1, _, hgs⟩ := hallBassLetters_weight_bounds s
    obtain ⟨wt1, _, hgt_mem⟩ := hallBassLetters_weight_bounds t
    by_cases hsum : ((hallBassLetters S c).get s).2 + ((hallBassLetters S c).get t).2 ≤ c
    · obtain ⟨r, hr⟩ := exists_fin_hallBassLetters (by omega) hsum
        (commutatorElement_mem_hallBassWeightFinset ws1 wt1
          (inv_mem_hallBassWeightFinset hgs) (inv_mem_hallBassWeightFinset hgt_mem))
      have hr2 := congrArg Prod.snd hr
      have hcid : ∀ u v : G, u * v = v * u * ⁅u⁻¹, v⁻¹⁆ :=
        fun u v ↦ by simp [commutatorElement_def, mul_assoc]
      refine ⟨s :: r :: rest', ?_, ?_, ?_, ?_⟩
      · rw [evalFormalWord_cons, mul_assoc, heval_rest, ← mul_assoc,
          hcid ((hallBassLetters S c).get s).1 ((hallBassLetters S c).get t).1,
          evalFormalWord_cons, evalFormalWord_cons, congrArg Prod.fst hr]; simp only [mul_assoc]
      · exact fun idx hidx ↦ (List.mem_cons.mp hidx).elim (fun h ↦ h ▸ hs_gt) fun h1 ↦
          (List.mem_cons.mp h1).elim (fun h ↦ h ▸ lt_of_weight_lt_hallBassLetters (by omega))
            (hgt_rest idx)
      · intro w hw; rw [weightCount_cons, weightCount_cons, weightCount_cons, hr2]
        have := hle_low w hw; split_ifs <;> omega
      · intro w hw; rw [weightCount_cons, weightCount_cons, weightCount_cons, weightCount_cons, hr2]
        have := hle_high w hw; split_ifs <;> omega
    · push Not at hsum
      have hcommute : ((hallBassLetters S c).get s).1 * ((hallBassLetters S c).get t).1 =
          ((hallBassLetters S c).get t).1 * ((hallBassLetters S c).get s).1 := by
        have h1 := congrArg Inv.inv (commute_of_mem_hallBassWeightFinset_of_gt hc ws1 wt1 hsum
          (inv_mem_hallBassWeightFinset hgs) (inv_mem_hallBassWeightFinset hgt_mem))
        simpa only [mul_inv_rev, inv_inv] using h1.symm
      refine ⟨s :: rest', ?_, ?_, ?_, ?_⟩
      · rw [evalFormalWord_cons, mul_assoc, heval_rest, ← mul_assoc, hcommute,
          evalFormalWord_cons, mul_assoc]
      · exact fun idx hidx ↦ (List.mem_cons.mp hidx).elim (fun h ↦ h ▸ hs_gt) (hgt_rest idx)
      · intro w hw; rw [weightCount_cons, weightCount_cons]
        exact Nat.add_le_add_right (hle_low w hw) _
      · intro w hw; rw [weightCount_cons, weightCount_cons, weightCount_cons]
        have := hle_high w hw; split_ifs <;> omega

private lemma single_pull_word {S : Finset G} {c : ℕ}
    (hc : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) (t : Fin (hallBassLetters S c).length)
    (W : List (Fin (hallBassLetters S c).length)) (hge : ∀ idx ∈ W, t ≤ idx) (hmem : t ∈ W) :
    ∃ W' : List (Fin (hallBassLetters S c).length), evalFormalWord (hallBassLetters S c) W =
      ((hallBassLetters S c).get t).1 * evalFormalWord (hallBassLetters S c) W' ∧
      (∀ idx ∈ W', t ≤ idx) ∧ W'.count t + 1 = W.count t ∧
      (∀ w : ℕ, w ≤ ((hallBassLetters S c).get t).2 →
        weightCount (hallBassLetters S c) w W' ≤ weightCount (hallBassLetters S c) w W) ∧
      (∀ w : ℕ, ((hallBassLetters S c).get t).2 < w →
        weightCount (hallBassLetters S c) w W' ≤ weightCount (hallBassLetters S c) w W +
          weightCount (hallBassLetters S c) (w - ((hallBassLetters S c).get t).2) W) := by
  obtain ⟨pref, suff, rfl, hne⟩ := split_at_first_occurrence t W hmem
  obtain ⟨pref', heval, hgt_pref', hlow, hhigh⟩ := single_pull_prefix hc t pref fun idx hidx ↦
    lt_of_le_of_ne (hge idx (List.mem_append_left _ hidx)) (hne idx hidx).symm
  refine ⟨pref' ++ suff, ?_, ?_, ?_, ?_, ?_⟩
  · rw [evalFormalWord_append, evalFormalWord_cons, ← mul_assoc, heval, mul_assoc,
      evalFormalWord_append]
  · exact fun idx hidx ↦ (List.mem_append.mp hidx).elim (fun hp ↦ (hgt_pref' idx hp).le)
      (fun hs ↦ hge idx (List.mem_append_right _ (List.mem_cons_of_mem t hs)))
  · have hp0 : pref.count t = 0 := List.count_eq_zero.mpr fun ht ↦ hne t ht rfl
    have hp0' : pref'.count t = 0 := List.count_eq_zero.mpr fun ht ↦ (hgt_pref' t ht).ne' rfl
    rw [List.count_append, List.count_append, List.count_cons_self, hp0, hp0']; omega
  · intro w hw; rw [weightCount_append, weightCount_append, weightCount_cons]
    have := hlow w hw; split_ifs <;> omega
  · intro w hw; rw [weightCount_append, weightCount_append, weightCount_append, weightCount_cons,
      weightCount_cons]; have := hhigh w hw; split_ifs <;> omega

private lemma collect_index_aux {S : Finset G} {c : ℕ}
    (hc : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) (t : Fin (hallBassLetters S c).length) :
    ∀ (k : ℕ) (W : List (Fin (hallBassLetters S c).length)),
      W.count t = k → (∀ idx ∈ W, t ≤ idx) →
      ∃ seq : Fin (k + 1) → List (Fin (hallBassLetters S c).length), seq 0 = W ∧
        evalFormalWord (hallBassLetters S c) W = ((hallBassLetters S c).get t).1 ^ k *
          evalFormalWord (hallBassLetters S c) (seq (Fin.last k)) ∧
        (∀ idx ∈ seq (Fin.last k), t < idx) ∧ (∀ j : Fin k, ∀ w : ℕ,
          w ≤ ((hallBassLetters S c).get t).2 → weightCount (hallBassLetters S c) w (seq j.succ) ≤
            weightCount (hallBassLetters S c) w (seq j.castSucc)) ∧
        (∀ j : Fin k, ∀ w : ℕ, ((hallBassLetters S c).get t).2 < w →
          weightCount (hallBassLetters S c) w (seq j.succ) ≤
            weightCount (hallBassLetters S c) w (seq j.castSucc) + weightCount (hallBassLetters S c)
              (w - ((hallBassLetters S c).get t).2) (seq j.castSucc))
  | 0, W, hcnt, hge => ⟨fun _ ↦ W, rfl, by simp, fun idx hidx ↦ lt_of_le_of_ne (hge idx hidx)
      (fun heq ↦ List.count_eq_zero.mp hcnt (heq ▸ hidx)), fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  | k + 1, W, hcnt, hge => by
    obtain ⟨W', heval1, hge', hcnt', hlow1, hhigh1⟩ :=
      single_pull_word hc t W hge (List.count_pos_iff.mp (by omega))
    obtain ⟨seq', hseq0, heval_k, hgt_last, hlow_k, hhigh_k⟩ :=
      collect_index_aux hc t k W' (by omega) hge'
    have hlast_eq : @Fin.cons (k + 1) (fun _ ↦ List (Fin (hallBassLetters S c).length))
        W seq' (Fin.last (k + 1)) = seq' (Fin.last k) := by rw [← Fin.succ_last k, Fin.cons_succ]
    refine ⟨Fin.cons W seq', rfl, by rw [heval1, heval_k, pow_succ', mul_assoc, hlast_eq],
      hlast_eq ▸ hgt_last, fun j w hw ↦ Fin.cases ?_ (fun i ↦ ?_) j,
      fun j w hw ↦ Fin.cases ?_ (fun i ↦ ?_) j⟩
    · simpa only [Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero, hseq0] using hlow1 w hw
    · simpa only [Fin.cons_succ, Fin.castSucc_succ] using hlow_k i w hw
    · simpa only [Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero, hseq0] using hhigh1 w hw
    · simpa only [Fin.cons_succ, Fin.castSucc_succ] using hhigh_k i w hw

private lemma collect_from_step (S : Finset G) {c : ℕ}
    (hc : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) :
    ∀ m : ℕ, m ≤ (hallBassLetters S c).length →
      ∀ K : ℕ → ℕ, ∃ C_exp : Fin (hallBassLetters S c).length → ℕ,
        ∀ (n : ℕ) (W : List (Fin (hallBassLetters S c).length)),
          (∀ idx ∈ W, (hallBassLetters S c).length - m ≤ (idx : ℕ)) →
          (∀ w : ℕ, 1 ≤ w → weightCount (hallBassLetters S c) w W ≤ K w * n ^ w) →
          ∃ e : Fin (hallBassLetters S c).length → ℕ,
            (∀ i : Fin (hallBassLetters S c).length, (hallBassLetters S c).length - m ≤ (i : ℕ) →
              e i ≤ C_exp i * n ^ ((hallBassLetters S c).get i).2) ∧
            evalFormalWord (hallBassLetters S c) W =
              ((List.finRange (hallBassLetters S c).length).drop
                ((hallBassLetters S c).length - m) |>.map
                  fun i ↦ ((hallBassLetters S c).get i).1 ^ e i).prod
  | 0, _, _ => ⟨fun _ ↦ 0, fun _ W hge _ ↦ ⟨fun _ ↦ 0, fun _ _ ↦ Nat.zero_le _, by
      cases W with | nil => simp [evalFormalWord] | cons idx _ =>
        exact absurd (hge idx List.mem_cons_self) (by have := idx.isLt; omega)⟩⟩
  | m + 1, hm, K => by
    let M := (hallBassLetters S c).length; let t : Fin M := ⟨M - (m + 1), by omega⟩
    let wt := ((hallBassLetters S c).get t).2; obtain ⟨wt1, _, _⟩ := hallBassLetters_weight_bounds t
    obtain ⟨C_tail, htail⟩ := collect_from_step S hc m (Nat.le_of_succ_le hm) (nextWeightBound K wt)
    refine ⟨fun i ↦ if i = t then K wt else C_tail i, fun n W hge hbd ↦ ?_⟩
    have het_le : W.count t ≤ K wt * n ^ wt :=
      (count_le_weightCount (hallBassLetters S c) t W).trans (hbd wt wt1)
    obtain ⟨seq, hseq0, heval_t, hgt_t, hlow, hhigh⟩ :=
      collect_index_aux hc t (W.count t) W rfl fun idx hidx ↦ Fin.le_def.mpr (hge idx hidx)
    let W' := seq (Fin.last (W.count t))
    have hbd' : ∀ w : ℕ, 1 ≤ w → weightCount (hallBassLetters S c) w W' ≤
        nextWeightBound K wt w * n ^ w := fun w hw1 ↦
      weightCount_seq_le_nextWeightBound (hallBassLetters S c) wt1 het_le seq
        (fun w' hw' ↦ by rw [hseq0]; exact hbd w' hw') hlow hhigh w hw1 (Fin.last (W.count t))
    obtain ⟨e_tail, hetail_bd, heval_tail⟩ := htail n W'
      (fun idx hidx ↦ by have hlt : M - (m + 1) < (idx : ℕ) := hgt_t idx hidx; omega) hbd'
    let e : Fin M → ℕ := fun i ↦ if i = t then W.count t else e_tail i
    refine ⟨e, fun i hi ↦ ?_, ?_⟩
    · by_cases hit : i = t
      · subst hit; simpa only [e, ↓reduceIte] using het_le
      · simp only [e, hit, ↓reduceIte]; exact hetail_bd i
          (by have : (i : ℕ) ≠ M - (m + 1) := fun h ↦ hit (Fin.ext h); omega)
    · have hdrop : (List.finRange M).drop (M - (m + 1)) = t :: (List.finRange M).drop (M - m) := by
        have hlt : M - (m + 1) < (List.finRange M).length := by simp; omega
        rw [List.drop_eq_getElem_cons hlt, show M - (m + 1) + 1 = M - m by omega]; simp [t]
      have hmap_eq : List.map (fun i ↦ ((hallBassLetters S c).get i).1 ^ e i)
          ((List.finRange M).drop (M - m)) = List.map (fun i ↦ ((hallBassLetters S c).get i).1 ^
            e_tail i) ((List.finRange M).drop (M - m)) := List.map_congr_left fun i hi ↦ by
        obtain ⟨k, _, heq⟩ := List.mem_iff_getElem.mp hi
        rw [List.getElem_drop, List.getElem_finRange] at heq
        have hit : i ≠ t := fun h ↦ by
          have hi_val : (i : ℕ) = M - m + k := (congrArg Fin.val heq).symm
          have ht_val : (i : ℕ) = M - (m + 1) := congrArg Fin.val h; omega
        simp [e, hit]
      rw [heval_t, heval_tail, hdrop, List.map_cons, List.prod_cons, hmap_eq]
      simp only [e, ↓reduceIte]; rfl

private lemma exists_formalWord_of_mem_finsetWordBall {S : Finset G} {c : ℕ} (hc1 : 1 ≤ c) :
    ∀ {n : ℕ} {g : G}, g ∈ finsetWordBall S n → ∃ W : List (Fin (hallBassLetters S c).length),
      evalFormalWord (hallBassLetters S c) W = g ∧ W.length = n ∧
      ∀ idx ∈ W, ((hallBassLetters S c).get idx).2 = 1
  | 0, g, hg => by
    rw [finsetWordBall, Finset.mem_singleton] at hg; subst hg; exact ⟨[], rfl, rfl, fun _ ↦ by simp⟩
  | n + 1, _, hg => by
    rw [finsetWordBall] at hg; obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨Wu, heval_u, hlen_u, hw_u⟩ := exists_formalWord_of_mem_finsetWordBall hc1 hu
    obtain ⟨idx_v, hidx_v⟩ :=
      exists_fin_hallBassLetters le_rfl hc1 (by rwa [hallBassWeightFinset] : v ∈ _)
    refine ⟨Wu ++ [idx_v], ?_, by simp [hlen_u], fun idx hidx ↦ (List.mem_append.mp hidx).elim
      (hw_u idx) fun hv_m ↦ List.mem_singleton.mp hv_m ▸ congrArg Prod.snd hidx_v⟩
    rw [evalFormalWord_append, evalFormalWord_cons]
    change evalFormalWord _ Wu * (((hallBassLetters S c).get idx_v).1 * 1) = u * v
    rw [mul_one, heval_u, congrArg Prod.fst hidx_v]
end CollectionPulls

section WolfNilpotent
private lemma prod_add_one_mul_pow_le {ι : Type*} (s : Finset ι) (C w : ι → ℕ) {n : ℕ}
    (hn : 1 ≤ n) : ∏ i ∈ s, (C i * n ^ w i + 1) ≤ (∏ i ∈ s, (C i + 1)) * n ^ (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
    have hfactor : C a * n ^ w a + 1 ≤ (C a + 1) * n ^ w a :=
      (Nat.add_le_add_left (Nat.one_le_pow (w a) n hn) _).trans_eq (by ring)
    exact (Nat.mul_le_mul hfactor ih).trans_eq (by ring)

/-- **Wolf's polynomial word-ball bound**: if `(⊤ : Subgroup G).lowerCentralSeries c = ⊥`, then
for every `S : Finset G` there exist `C ≥ 1` and `D` with
`(Group.symmUnit (S : Set G) ^ n).ncard ≤ C * n ^ D` for all `n ≥ 1`. -/
theorem exists_wordBall_ncard_le_pow_of_lowerCentralSeries_eq_bot {G : Type*} [Group G] {c : ℕ}
    (hc : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) (S : Finset G) :
    ∃ C D : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (symmUnit (S : Set G) ^ n).ncard ≤ C * n ^ D := by
  classical
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · have htop : (⊤ : Subgroup G) = ⊥ := by simpa using hc
    have : Subsingleton G := ⟨fun x y ↦ (Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top x)).trans
      (Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top y)).symm⟩
    refine ⟨1, 0, le_rfl, fun n _ ↦ ?_⟩
    rw [pow_zero, mul_one, ← coe_finsetWordBall, Set.ncard_coe_finset]
    exact Finset.card_le_one.mpr fun x _ y _ ↦ Subsingleton.elim x y
  · let L := hallBassLetters S c; let M := L.length
    obtain ⟨C_exp, hcollect⟩ := collect_from_step S hc M le_rfl (fun w ↦ if w = 1 then 1 else 0)
    refine ⟨∏ i : Fin M, (C_exp i + 1), ∑ i : Fin M, (L.get i).2,
      Finset.one_le_prod fun i _ ↦ Nat.succ_pos (C_exp i), fun n hn ↦ ?_⟩
    let box := Fintype.piFinset fun i : Fin M ↦ Finset.range (C_exp i * n ^ (L.get i).2 + 1)
    let evalTuple : (Fin M → ℕ) → G :=
      fun e ↦ ((List.finRange M).map fun i ↦ (L.get i).1 ^ e i).prod
    have hsub : finsetWordBall S n ⊆ box.image evalTuple := fun g hg ↦ by
      obtain ⟨W, rfl, hlen, hw1⟩ := exists_formalWord_of_mem_finsetWordBall hc_pos hg
      have hbd0 : ∀ w : ℕ, 1 ≤ w → weightCount L w W ≤ (if w = 1 then 1 else 0) * n ^ w := by
        intro w _; by_cases hw_eq : w = 1
        · subst hw_eq; simp only [↓reduceIte, pow_one, one_mul]
          exact List.countP_le_length.trans_eq hlen
        · have h0 : weightCount L w W = 0 := by
            simp only [weightCount, List.countP_eq_zero, beq_iff_eq]
            exact fun idx hidx ↦ hw1 idx hidx ▸ Ne.symm hw_eq
          simp [hw_eq, h0]
      obtain ⟨e, he_bd, heval⟩ :=
        hcollect n W (fun _ _ ↦ by rw [Nat.sub_self]; exact Nat.zero_le _) hbd0
      refine Finset.mem_image.mpr ⟨e, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr
        (Nat.lt_succ_iff.mpr (he_bd i (by rw [Nat.sub_self]; exact Nat.zero_le _))), ?_⟩
      simpa only [evalTuple, M, L, Nat.sub_self, List.drop_zero] using heval.symm
    rw [← coe_finsetWordBall, Set.ncard_coe_finset]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
      (by simpa [box, Fintype.card_piFinset] using
        prod_add_one_mul_pow_le Finset.univ C_exp (fun i ↦ (L.get i).2) hn))

/-- **Wolf's polynomial growth bound for nilpotent groups**. -/
theorem exists_pow_ncard_le_pow_of_isNilpotent {G : Type*} [Group G]
    [Group.IsNilpotent G] (S : Set G) (hS : S.Finite) :
    ∃ C : ℝ, ∃ d : ℕ, 1 ≤ C ∧ ∀ n : ℕ, ((S ^ n).ncard : ℝ) ≤ C * (n + 1 : ℝ) ^ d := by
  classical
  obtain ⟨c, hc⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp ‹Group.IsNilpotent G›
  obtain ⟨C, d, hC, hbd⟩ := exists_wordBall_ncard_le_pow_of_lowerCentralSeries_eq_bot hc hS.toFinset
  refine ⟨C, d, Nat.one_le_cast.mpr hC, fun n ↦ ?_⟩
  have hsub : S ^ n ⊆ symmUnit (hS.toFinset : Set G) ^ (n + 1) :=
    (set_pow_subset_pow (by simpa [hS.coe_toFinset] using subset_symmUnit S) n).trans
      (symmUnit_pow_mono (Nat.le_succ n))
  have hfin : (symmUnit (hS.toFinset : Set G) ^ (n + 1)).Finite := by
    rw [← coe_finsetWordBall]; exact Finset.finite_toSet _
  exact_mod_cast (Set.ncard_le_ncard hsub hfin).trans (hbd (n + 1) (Nat.succ_pos n))
end WolfNilpotent

section VirtuallyNilpotent
/-- **Wolf's polynomial growth bound for virtually nilpotent groups**. -/
theorem exists_pow_ncard_le_pow_of_isVirtuallyNilpotent {G : Type*} [Group G]
    (hvn : IsVirtuallyNilpotent G) (S : Set G) (hS : S.Finite) :
    ∃ C : ℝ, ∃ d : ℕ, 1 ≤ C ∧ ∀ n : ℕ, ((S ^ n).ncard : ℝ) ≤ C * (n + 1 : ℝ) ^ d := by
  classical
  obtain ⟨N, hNil, hFI⟩ := hvn
  let _hNilN : IsNilpotent N := hNil; let _hFinIdx : N.FiniteIndex := hFI
  let _ : Fintype (G ⧸ N) := N.fintypeQuotientOfFiniteIndex
  let r : G ⧸ N → G := fun q ↦ if q = ((1 : G) : G ⧸ N) then 1 else q.out
  have hr_mk (q : G ⧸ N) : (r q : G ⧸ N) = q := by dsimp [r]; split_ifs with hq <;> simp [hq]
  let step : G → (G ⧸ N) → N := fun s q ↦
    ⟨(r ((s * r q : G) : G ⧸ N))⁻¹ * (s * r q), QuotientGroup.eq.mp (hr_mk _)⟩
  let U_fin := (hS.toFinset ×ˢ (Finset.univ : Finset (G ⧸ N))).image fun p ↦ step p.1 p.2
  let K : Subgroup N := Subgroup.closure (U_fin : Set N)
  have _ : IsNilpotent K := Subgroup.isNilpotent K
  let UK : Set K := (U_fin.attach.image fun u ↦ ⟨u.1, Subgroup.subset_closure u.2⟩ : Finset K)
  obtain ⟨C₀, d, hC₀, hbd⟩ := exists_pow_ncard_le_pow_of_isNilpotent UK (Finset.finite_toSet _)
  have hdecomp : ∀ (n : ℕ) {g : G}, g ∈ S ^ n →
      ∃ q : G ⧸ N, ∃ k ∈ UK ^ n, g = r q * ((k : N) : G) := by
    intro n; induction n with
    | zero =>
      intro g hg; rw [pow_zero, Set.mem_one] at hg; subst hg
      exact ⟨((1 : G) : G ⧸ N), 1, by simp, by simp [r]⟩
    | succ n ih =>
      intro g hg; rw [pow_succ'] at hg; obtain ⟨s, hs, g₀, hg₀, rfl⟩ := Set.mem_mul.mp hg
      obtain ⟨q₀, k₀, hk₀, hg₀_eq⟩ := ih hg₀
      have hu : step s q₀ ∈ U_fin := Finset.mem_image.mpr ⟨(s, q₀),
        Finset.mem_product.mpr ⟨hS.mem_toFinset.mpr hs, Finset.mem_univ q₀⟩, rfl⟩
      refine ⟨((s * r q₀ : G) : G ⧸ N), ⟨step s q₀, Subgroup.subset_closure hu⟩ * k₀, by
        rw [pow_succ']; exact Set.mul_mem_mul (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨⟨step s q₀, hu⟩, Finset.mem_attach _ _, rfl⟩)) hk₀, ?_⟩
      rw [hg₀_eq, Subgroup.coe_mul, Subgroup.coe_mul]
      change s * (r q₀ * ((k₀ : N) : G)) = _ * (((_)⁻¹ * (s * r q₀)) * ((k₀ : N) : G))
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel_left]
  let φ : (G ⧸ N) × K → G := fun p ↦ r p.1 * ((p.2 : N) : G)
  have hQ_real : (1 : ℝ) ≤ (Fintype.card (G ⧸ N) : ℝ) :=
    Nat.one_le_cast.mpr (Fintype.card_pos (α := G ⧸ N))
  refine ⟨(Fintype.card (G ⧸ N) : ℝ) * C₀, d, by nlinarith, fun n ↦ ?_⟩
  have hpf : ((Set.univ : Set (G ⧸ N)) ×ˢ (UK ^ n)).Finite :=
    Set.finite_univ.prod (set_pow_finite (Finset.finite_toSet _) n)
  have hsub : S ^ n ⊆ φ '' ((Set.univ : Set (G ⧸ N)) ×ˢ (UK ^ n)) := fun g hg ↦ by
    obtain ⟨q, k, hk, rfl⟩ := hdecomp n hg; exact ⟨(q, k), ⟨Set.mem_univ q, hk⟩, rfl⟩
  have hnc_nat : (S ^ n).ncard ≤ Fintype.card (G ⧸ N) * (UK ^ n).ncard :=
    (Set.ncard_le_ncard hsub (hpf.image φ)).trans ((Set.ncard_image_le hpf).trans_eq
      (by rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card]))
  exact le_trans (by exact_mod_cast hnc_nat)
    ((mul_le_mul_of_nonneg_left (hbd n) (Nat.cast_nonneg _)).trans_eq (by ring))

/-- Symmetric word-ball polynomial upper bound for virtually nilpotent groups. -/
theorem exists_wordBall_ncard_le_pow_of_isVirtuallyNilpotent {G : Type*} [Group G]
    (hvn : IsVirtuallyNilpotent G) (S : Finset G) :
    ∃ C : ℝ, ∃ d : ℕ, 1 ≤ C ∧
      ∀ n : ℕ, ((symmUnit (S : Set G) ^ n).ncard : ℝ) ≤ C * (n + 1 : ℝ) ^ d :=
  exists_pow_ncard_le_pow_of_isVirtuallyNilpotent hvn (symmUnit (S : Set G))
    ((S.finite_toSet.union S.finite_toSet.inv).union (Set.finite_singleton 1))

private lemma exists_nat_mul_add_one_pow_lt_two_pow (K d : ℕ) :
    ∃ n : ℕ, K * (n + 1) ^ d < 2 ^ n := by
  let u := K + d + 3; let m := 2 * u + 2; have hu3 : 3 ≤ u := by omega
  have h4u : 4 * u ^ 2 < 2 ^ m := by
    rw [show m = 2 + (u + u) by omega, pow_add, pow_add, show 2 ^ 2 = 4 by rfl, ← sq]
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)) (by decide)
  have hexp : K + d * (m + 1) < 2 ^ m := by
    have := Nat.mul_le_mul (show d ≤ u by omega) (show m + 1 ≤ 3 * u by omega)
    have : u + u * (3 * u) < 4 * u ^ 2 := by nlinarith
    omega
  have hm1 : 2 ^ m + 1 ≤ 2 ^ (m + 1) :=
    (Nat.add_le_add_left Nat.one_le_two_pow _).trans_eq (by rw [← two_mul, ← pow_succ'])
  refine ⟨2 ^ m, (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hm1 d)).trans_lt ?_⟩
  rw [← pow_mul, ← pow_add, mul_comm (m + 1) d]; exact Nat.pow_lt_pow_right (by decide) hexp

/-- **Exponential-growth obstruction to virtual nilpotency**. -/
theorem not_isVirtuallyNilpotent_of_two_pow_le_ncard_pow {G : Type*} [Group G]
    {S : Set G} (hS : S.Finite) (hexp : ∀ n : ℕ, 2 ^ n ≤ (S ^ n).ncard) :
    ¬ IsVirtuallyNilpotent G := fun hvn ↦ by
  obtain ⟨C, d, _, hbd⟩ := exists_pow_ncard_le_pow_of_isVirtuallyNilpotent hvn S hS
  obtain ⟨K, hCK⟩ := exists_nat_ge C; obtain ⟨n, hn⟩ := exists_nat_mul_add_one_pow_lt_two_pow K d
  have : C * (n + 1 : ℝ) ^ d ≤ (K : ℝ) * (n + 1 : ℝ) ^ d :=
    mul_le_mul_of_nonneg_right hCK (pow_nonneg (by positivity) d)
  linarith [hbd n, (by exact_mod_cast hexp n : (2 : ℝ) ^ n ≤ ((S ^ n).ncard : ℝ)),
    (by exact_mod_cast hn : (K : ℝ) * (n + 1 : ℝ) ^ d < (2 : ℝ) ^ n)]
end VirtuallyNilpotent

section ConcreteWitnesses
private lemma abs_toAdd_le_of_mem_symmUnit_int_pow :
    ∀ {n : ℕ} {x : Multiplicative ℤ}, x ∈ symmUnit intSymmetricGenSet ^ n → |x.toAdd| ≤ (n : ℤ)
  | 0, x, hx => by rw [pow_zero, Set.mem_one] at hx; subst hx; simp
  | n + 1, _, hx => by
    rw [pow_succ] at hx; obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp hx
    have hv_le : |v.toAdd| ≤ 1 := by
      rcases mem_symmUnit_iff.mp hv with hvS | hv_inv | rfl
      · rcases mem_intSymmetricGenSet.mp hvS with rfl | rfl <;> simp
      · simpa [toAdd_inv, abs_neg] using
          (by rcases mem_intSymmetricGenSet.mp hv_inv with h | h <;> simp [h] : |v⁻¹.toAdd| ≤ 1)
      · simp
    rw [toAdd_mul, Nat.cast_add, Nat.cast_one]
    exact (abs_add_le _ _).trans (add_le_add (abs_toAdd_le_of_mem_symmUnit_int_pow hu) hv_le)

/-- Positive polynomial-growth witness on `Multiplicative ℤ` over `Group.intSymmetricGenSet`. -/
theorem symmUnit_intSymmetricGenSet_pow_ncard_le (n : ℕ) :
    ((symmUnit intSymmetricGenSet ^ n).ncard : ℝ) ≤ 2 * (n + 1 : ℝ) ^ 1 := by
  let box := Finset.Icc (-(n : ℤ)) n
  have hsub : symmUnit intSymmetricGenSet ^ n ⊆ Multiplicative.ofAdd '' (box : Set ℤ) := fun x hx ↦
    ⟨x.toAdd, Finset.mem_coe.mpr (Finset.mem_Icc.mpr
      (abs_le.mp (abs_toAdd_le_of_mem_symmUnit_int_pow hx))), ofAdd_toAdd x⟩
  have h2 := (Set.ncard_le_ncard hsub (box.finite_toSet.image Multiplicative.ofAdd)).trans
    (Set.ncard_image_le box.finite_toSet)
  have hcard : box.card = 2 * n + 1 := by simp only [box, Int.card_Icc]; omega
  rw [Set.ncard_coe_finset, hcard] at h2; rw [pow_one]; exact_mod_cast h2.trans (by omega)

/-- Nontriviality, finite generation, nilpotency, and virtual nilpotency of `Multiplicative ℤ`. -/
theorem nontrivial_fg_isNilpotent_multiplicative_int :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (_ : Group.FG G),
      IsNilpotent G ∧ IsVirtuallyNilpotent G :=
  ⟨Multiplicative ℤ, inferInstance, inferInstance, Group.fg_iff.mpr ⟨intSymmetricGenSet,
    isSymmetricGeneratingSet_intSymmetricGenSet.closure_eq_top, intSymmetricGenSet_finite⟩,
    inferInstance, (inferInstance : IsNilpotent (Multiplicative ℤ)).isVirtuallyNilpotent⟩

private lemma prod_map_of_eq_mk {α : Type*} :
    ∀ l : List α, (l.map FreeGroup.of).prod = FreeGroup.mk (l.map fun x ↦ (x, true))
  | [] => rfl
  | _ :: l => by rw [List.map_cons, List.prod_cons, prod_map_of_eq_mk l, List.map_cons,
    FreeGroup.of, FreeGroup.mul_mk, List.singleton_append]

private lemma reduce_map_true {α : Type*} [DecidableEq α] :
    ∀ l : List α, FreeGroup.reduce (l.map fun x ↦ (x, true)) = l.map fun x ↦ (x, true)
  | [] => rfl
  | _ :: l => by
    rw [List.map_cons, FreeGroup.reduce.cons, reduce_map_true l]
    cases l with | nil => rfl | cons _ _ => simp

/-- Exponential lower bound on `FreeGroup (Fin 2)`. -/
theorem two_pow_le_ncard_pow_freeGroup_fin_two (n : ℕ) :
    2 ^ n ≤ (({FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)} :
      Set (FreeGroup (Fin 2))) ^ n).ncard := by
  let S : Set (FreeGroup (Fin 2)) := {FreeGroup.of 0, FreeGroup.of 1}
  have hSn_fin : (S ^ n).Finite := set_pow_finite ((Set.finite_singleton _).insert _) n
  let φ : (Fin n → Fin 2) → FreeGroup (Fin 2) := fun f ↦ (List.ofFn fun i ↦ FreeGroup.of (f i)).prod
  have hφ_inj : Function.Injective φ := fun f₁ f₂ h ↦ by
    have hword (f : Fin n → Fin 2) : (φ f).toWord = (List.ofFn f).map fun x ↦ (x, true) := by
      dsimp only [φ]; rw [← Function.comp_def FreeGroup.of f, ← List.map_ofFn,
        prod_map_of_eq_mk, FreeGroup.toWord_mk, reduce_map_true]
    exact List.ofFn_injective (List.map_injective_iff.mpr (fun _ _ hx ↦ (Prod.mk.inj hx).1)
      ((hword f₁).symm.trans ((congrArg FreeGroup.toWord h).trans (hword f₂))))
  have hsub : ((Finset.univ : Finset (Fin n → Fin 2)).image φ : Finset (FreeGroup (Fin 2))) ⊆
      hSn_fin.toFinset := fun x hx ↦ by
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hx
    refine hSn_fin.mem_toFinset.mpr (Monoid.mem_pow_iff_exists_isWordOver.mpr
      ⟨List.ofFn fun i ↦ FreeGroup.of (f i), ⟨fun a ha ↦ ?_, rfl⟩, List.length_ofFn⟩)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; match f i with | ⟨0, _⟩ => simp [S] | ⟨1, _⟩ => simp [S]
  exact le_trans (by simp [Finset.card_image_of_injective _ hφ_inj])
    ((Finset.card_le_card hsub).trans_eq (by rw [← Set.ncard_coe_finset, hSn_fin.coe_toFinset]))

private lemma fg_freeGroup_fin_two : Group.FG (FreeGroup (Fin 2)) :=
  Group.fg_iff.mpr ⟨Set.range FreeGroup.of, FreeGroup.closure_range_of (Fin 2), Set.finite_range _⟩

/-- Negative witness: `FreeGroup (Fin 2)` is not virtually nilpotent. -/
theorem freeGroup_two_not_isVirtuallyNilpotent : ¬ IsVirtuallyNilpotent (FreeGroup (Fin 2)) :=
  not_isVirtuallyNilpotent_of_two_pow_le_ncard_pow
    ((Set.finite_singleton _).insert _) two_pow_le_ncard_pow_freeGroup_fin_two

/-- Concrete witness of a nontrivial finitely generated group that is not virtually nilpotent. -/
theorem nontrivial_fg_freeGroup_fin_two :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (_ : Group.FG G), ¬ IsVirtuallyNilpotent G :=
  ⟨FreeGroup (Fin 2), inferInstance,
    ⟨⟨FreeGroup.of 0, 1, fun h ↦ by have hw := congrArg FreeGroup.toWord h; simp at hw⟩⟩,
    fg_freeGroup_fin_two, freeGroup_two_not_isVirtuallyNilpotent⟩
end ConcreteWitnesses

end Group

end
