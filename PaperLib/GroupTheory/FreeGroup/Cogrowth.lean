module

public import PaperLib.GroupTheory.Amenable.Coamenable
public import PaperLib.GroupTheory.FreeGroup.CentralTree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Order.LiminfLimsup

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Subgroup Cogrowth, Critical Exponent, and Good-Conjugate Growth Bounds in Free Groups

This module develops subgroup word-metric growth counts, critical exponents, cogrowth Poincaré
series, and deterministic critical-exponent lower bounds in finitely generated free groups
`FreeGroup α` (`2 ≤ Fintype.card α`).

## Main declarations

- `FreeGroup.stdSymmGenSet`, `FreeGroup.stdSymmGenSet_nonempty`, `FreeGroup.goodConjWords`,
  `FreeGroup.toWord_conj_of_mem_goodConjWords`,
  `FreeGroup.length_toWord_conj_of_mem_goodConjWords`, `FreeGroup.card_goodConjWords_succ_ge`:
  standard symmetric generating set and cancellation-free conjugators with exponential sphere
  lower bounds.
- `Subgroup.ballCard`, `Subgroup.sphereCard`, `Subgroup.ballCard_eq_card_filter`,
  `Subgroup.sphereCard_eq_card_filter`, `Subgroup.criticalExponent`,
  `Subgroup.cogrowthSeries`, `Subgroup.criticalExponent_nonneg`,
  `Subgroup.criticalExponent_le_log_two_mul_card_sub_one`, `Subgroup.criticalExponent_bot`,
  `Subgroup.criticalExponent_top`, `Subgroup.criticalExponent_mono`,
  `Subgroup.criticalExponent_conj`, `Subgroup.cogrowthSeries_lt_top`,
  `Subgroup.cogrowthSeries_eq_top`: subgroup word-metric counts, critical exponent, and cogrowth
  Poincaré series convergence and divergence dichotomy.
- `Subgroup.lt_criticalExponent_of_prefixFree`,
  `Subgroup.half_log_lt_criticalExponent_of_prefixFree`,
  `Subgroup.exists_half_log_lt_criticalExponent_of_goodConj_density`: prefix-free free-subsemigroup
  and deterministic conjugate-density critical-exponent lower bounds.
- `Subgroup.criticalExponent_bot_fin_two`, `Subgroup.criticalExponent_top_fin_two`,
  `Subgroup.criticalExponent_freeGroupParitySubgroup`,
  `Subgroup.exists_nontrivial_criticalExponent_dichotomy`: `[Nontrivial]` witnesses on
  `FreeGroup (Fin 2)`.
-/

public section

open Filter Finset Function
open scoped ENNReal Pointwise Topology

/-! ### 1. Standard symmetric generating set and good conjugators -/
namespace FreeGroup
section StdSymmGenSet
variable {α : Type*}
private lemma mk_singleton_false (a : α) : mk [(a, false)] = (of a)⁻¹ :=
  (inv_mk_singleton (a, true)).symm

private lemma mk_singleton_injective : Injective (fun p : α × Bool ↦ mk [p]) := by
  classical
  intro p q h; have hw := congrArg toWord h
  rw [toWord_mk, toWord_mk, IsReduced.singleton.reduce_eq, IsReduced.singleton.reduce_eq] at hw
  exact (List.cons.inj hw).1

/-- The standard symmetric generating set `{of a, (of a)⁻¹ | a : α}` of `FreeGroup α`. -/
noncomputable def stdSymmGenSet (α : Type*) [Fintype α] : Finset (FreeGroup α) := by
  classical exact Finset.univ.image of ∪ Finset.univ.image fun a ↦ (of a)⁻¹

/-- Definitional unfolding of `FreeGroup.stdSymmGenSet`. -/
theorem stdSymmGenSet_def (α : Type*) [Fintype α] [DecidableEq α] :
    stdSymmGenSet α = Finset.univ.image of ∪ Finset.univ.image fun a ↦ (of a)⁻¹ := by
  unfold stdSymmGenSet; congr!

/-- Membership characterization for `FreeGroup.stdSymmGenSet`. -/
@[simp, grind =]
theorem mem_stdSymmGenSet_iff [Fintype α] {g : FreeGroup α} :
    g ∈ stdSymmGenSet α ↔ ∃ a : α, g = of a ∨ g = (of a)⁻¹ := by
  classical
  rw [stdSymmGenSet_def]; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨by rintro (⟨a, rfl⟩ | ⟨a, rfl⟩); exacts [⟨a, Or.inl rfl⟩, ⟨a, Or.inr rfl⟩],
    by rintro ⟨a, rfl | rfl⟩; exacts [Or.inl ⟨a, rfl⟩, Or.inr ⟨a, rfl⟩]⟩

/-- `FreeGroup.stdSymmGenSet α` is closed under inversion. -/
@[grind =]
theorem inv_mem_stdSymmGenSet_iff [Fintype α] {g : FreeGroup α} :
    g⁻¹ ∈ stdSymmGenSet α ↔ g ∈ stdSymmGenSet α := by
  simp only [mem_stdSymmGenSet_iff]
  exact ⟨by rintro ⟨a, h | h⟩; exacts [⟨a, Or.inr (inv_eq_iff_eq_inv.mp h)⟩,
      ⟨a, Or.inl (inv_injective h)⟩],
    by rintro ⟨a, rfl | rfl⟩; exacts [⟨a, Or.inr rfl⟩, ⟨a, Or.inl (inv_inv _)⟩]⟩

/-- `FreeGroup.stdSymmGenSet α` is nonempty whenever `α` is nonempty. -/
theorem stdSymmGenSet_nonempty [Fintype α] [Nonempty α] : (stdSymmGenSet α).Nonempty :=
  let ⟨a⟩ := ‹Nonempty α›; ⟨of a, mem_stdSymmGenSet_iff.mpr ⟨a, Or.inl rfl⟩⟩

private lemma stdSymmGenSet_eq_image_mk [Fintype α] [DecidableEq α] :
    stdSymmGenSet α = Finset.univ.image fun p : α × Bool ↦ mk [p] := by
  ext g; simp only [mem_stdSymmGenSet_iff, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨by rintro ⟨a, rfl | rfl⟩; exacts [⟨(a, true), rfl⟩, ⟨(a, false), mk_singleton_false a⟩],
    by rintro ⟨⟨a, _ | _⟩, rfl⟩; exacts [⟨a, Or.inr (mk_singleton_false a)⟩, ⟨a, Or.inl rfl⟩]⟩

/-- `FreeGroup.stdSymmGenSet α` has cardinality `2 * Fintype.card α`. -/
@[simp, grind =]
theorem card_stdSymmGenSet (α : Type*) [Fintype α] :
    (stdSymmGenSet α).card = 2 * Fintype.card α := by
  classical
  rw [stdSymmGenSet_eq_image_mk, Finset.card_image_of_injective _ mk_singleton_injective,
    Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]

/-- `FreeGroup.stdSymmGenSet α` generates `FreeGroup α`. -/
@[simp]
theorem closure_stdSymmGenSet (α : Type*) [Fintype α] :
    Subgroup.closure (stdSymmGenSet α : Set (FreeGroup α)) = ⊤ := by
  rw [eq_top_iff, ← closure_range_of α]; refine Subgroup.closure_mono ?_
  rintro _ ⟨a, rfl⟩; rw [Finset.mem_coe, mem_stdSymmGenSet_iff]; exact ⟨a, Or.inl rfl⟩
end StdSymmGenSet

section GoodConjWords
variable {α : Type*}

/-- Reduced words `g` of length `j` in `FreeGroup α` whose last letter avoids cancelling against
the first or last letter of `w`. -/
noncomputable def goodConjWords (α : Type*) [Fintype α] (w : FreeGroup α) (j : ℕ) :
    Finset (FreeGroup α) := by
  classical
  exact (wordSphereFinset α j).filter fun g ↦
    (∀ a ∈ g.toWord.getLast?, (a.1, !a.2) ∉ w.toWord.head?) ∧
      (∀ a ∈ g.toWord.getLast?, a ∉ w.toWord.getLast?)

/-- Definitional unfolding of `FreeGroup.goodConjWords`. -/
theorem goodConjWords_def (α : Type*) [Fintype α] [DecidableEq α] (w : FreeGroup α) (j : ℕ) :
    goodConjWords α w j = (wordSphereFinset α j).filter fun g ↦
      (∀ a ∈ g.toWord.getLast?, (a.1, !a.2) ∉ w.toWord.head?) ∧
        (∀ a ∈ g.toWord.getLast?, a ∉ w.toWord.getLast?) := by
  ext g; unfold goodConjWords; simp only [Finset.mem_filter, mem_wordSphereFinset_iff]
  have hto (x : FreeGroup α) :
      @toWord α (fun a b ↦ Classical.propDecidable (a = b)) x = x.toWord := by congr!
  simp only [hto]

/-- Membership characterization for `FreeGroup.goodConjWords`. -/
@[simp, grind =]
theorem mem_goodConjWords_iff [Fintype α] [DecidableEq α] {w : FreeGroup α} {j : ℕ}
    {g : FreeGroup α} :
    g ∈ goodConjWords α w j ↔
      g.toWord.length = j ∧
        (∀ a ∈ g.toWord.getLast?, (a.1, !a.2) ∉ w.toWord.head?) ∧
        (∀ a ∈ g.toWord.getLast?, a ∉ w.toWord.getLast?) := by
  rw [goodConjWords_def, Finset.mem_filter, mem_wordSphereFinset_iff]

/-- For nontrivial `w` and `g ∈ goodConjWords α w j`, conjugation `g * w * g⁻¹` has no
cancellation between `g`, `w`, and `g⁻¹`. -/
theorem toWord_conj_of_mem_goodConjWords [Fintype α] [DecidableEq α] {w : FreeGroup α}
    (hw : w ≠ 1) {j : ℕ} {g : FreeGroup α} (hg : g ∈ goodConjWords α w j) :
    (g * w * g⁻¹).toWord = g.toWord ++ w.toWord ++ invRev g.toWord := by
  obtain ⟨-, hhead, hlast⟩ := mem_goodConjWords_iff.mp hg
  have hred := IsReduced.append_append_invRev (w := g.toWord) (u := w.toWord)
    isReduced_toWord isReduced_toWord (by simpa using hw) hhead hlast
  have hmk : g * w * g⁻¹ = mk (g.toWord ++ w.toWord ++ invRev g.toWord) := by
    rw [← mul_mk, ← mul_mk, ← inv_mk, mk_toWord, mk_toWord]
  rw [hmk, toWord_mk, hred.reduce_eq]

/-- For nontrivial `w` and `g ∈ goodConjWords α w j`, `g * w * g⁻¹` has length
`2 * j + w.toWord.length`. -/
theorem length_toWord_conj_of_mem_goodConjWords [Fintype α] [DecidableEq α] {w : FreeGroup α}
    (hw : w ≠ 1) {j : ℕ} {g : FreeGroup α} (hg : g ∈ goodConjWords α w j) :
    (g * w * g⁻¹).toWord.length = 2 * j + w.toWord.length := by
  rw [toWord_conj_of_mem_goodConjWords hw hg, List.length_append, List.length_append,
    invRev_length, (mem_goodConjWords_iff.mp hg).1]; omega

private def optFinset : Option (α × Bool) → Finset (α × Bool)
  | none => ∅ | some p => {p}

private lemma card_optFinset_le (o : Option (α × Bool)) :
    (optFinset o).card ≤ 1 := by cases o <;> simp [optFinset]

private lemma mem_optFinset_iff {o : Option (α × Bool)} {p : α × Bool} :
    p ∈ optFinset o ↔ p ∈ o := by cases o <;> simp [optFinset, eq_comm]

private lemma not_mem_of_not_mem_map_inv {o : Option (α × Bool)} {a : α × Bool}
    (h : a ∉ o.map fun x ↦ (x.1, !x.2)) : (a.1, !a.2) ∉ o := by
  cases o with
  | none => simp
  | some x =>
    intro hx; apply h; rw [Option.mem_def] at hx ⊢; rw [hx, Option.map_some, Option.some.injEq]
    rcases a with ⟨a₁, b₁⟩; cases b₁ <;> rfl

/-- For `2 ≤ Fintype.card α`, `goodConjWords α w (j + 1)` has cardinality at least
`(2 * Fintype.card α - 1) ^ j`. -/
theorem card_goodConjWords_succ_ge [Fintype α] (hα : 2 ≤ Fintype.card α) (w : FreeGroup α)
    (j : ℕ) : (2 * Fintype.card α - 1) ^ j ≤ (goodConjWords α w (j + 1)).card := by
  classical
  have huniv : (Finset.univ : Finset (α × Bool)).card = 2 * Fintype.card α := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]
  have hsdiff (B : Finset (α × Bool)) : 2 * Fintype.card α - B.card ≤ (Finset.univ \ B).card := by
    have h := Finset.card_union_le (Finset.univ \ B) B
    rw [Finset.sdiff_union_self_eq_union, Finset.union_eq_left.mpr (Finset.subset_univ B),
      huniv] at h; omega
  set Bw : Finset (α × Bool) :=
    optFinset (w.toWord.head?.map fun x ↦ (x.1, !x.2)) ∪ optFinset w.toWord.getLast?
  have hBw_card : Bw.card ≤ 2 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (card_optFinset_le _) (card_optFinset_le _))
  cases j with
  | zero =>
    rw [pow_zero]
    have hsub : (Finset.univ \ Bw).image (fun a ↦ mk [a]) ⊆ goodConjWords α w 1 := by
      intro g hg; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hg; dsimp only [Bw] at ha
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or,
        mem_optFinset_iff] at ha
      rw [mem_goodConjWords_iff, toWord_mk, IsReduced.singleton.reduce_eq]
      exact ⟨rfl, fun x hx ↦ by
          simp only [Option.mem_def, List.getLast?_singleton, Option.some.injEq] at hx
          exact hx ▸ not_mem_of_not_mem_map_inv ha.1,
        fun x hx ↦ by
          simp only [Option.mem_def, List.getLast?_singleton, Option.some.injEq] at hx
          exact hx ▸ ha.2⟩
    calc 1 ≤ 2 * Fintype.card α - Bw.card := by omega
      _ ≤ ((Finset.univ \ Bw).image fun a ↦ mk [a]).card :=
          (hsdiff Bw).trans_eq (Finset.card_image_of_injective _ mk_singleton_injective).symm
      _ ≤ (goodConjWords α w 1).card := Finset.card_le_card hsub
  | succ m =>
    let extSet (u : FreeGroup α) : Finset (FreeGroup α) :=
      (Finset.univ \ (optFinset (u.toWord.getLast?.map fun x ↦ (x.1, !x.2)) ∪ Bw)).image
        fun a ↦ u * mk [a]
    have htoWord_ext {u : FreeGroup α} {a : α × Bool}
        (ha : a ∈ Finset.univ \ (optFinset (u.toWord.getLast?.map fun x ↦ (x.1, !x.2)) ∪ Bw)) :
        (u * mk [a]).toWord = u.toWord ++ [a] := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or,
        mem_optFinset_iff] at ha
      rw [toWord_mul_mk_eq a.1 a.2 u, ite_eq_right_iff.mpr fun h ↦
        (not_mem_of_not_mem_map_inv ha.1 (Option.mem_def.mpr h)).elim, List.concat_eq_append]
    have hsub : (wordSphereFinset α (m + 1)).biUnion extSet ⊆ goodConjWords α w (m + 2) := by
      intro g hg; obtain ⟨u, hu, hg_ext⟩ := Finset.mem_biUnion.mp hg
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hg_ext; have htw := htoWord_ext ha
      dsimp only [Bw] at ha
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or,
        mem_optFinset_iff] at ha
      rw [mem_goodConjWords_iff, htw, List.length_append, List.length_singleton,
        (mem_wordSphereFinset_iff α).mp hu, List.getLast?_concat]
      exact ⟨rfl, fun x hx ↦ by
          simp only [Option.mem_def, Option.some.injEq] at hx
          exact hx ▸ not_mem_of_not_mem_map_inv ha.2.1,
        fun x hx ↦ by simp only [Option.mem_def, Option.some.injEq] at hx; exact hx ▸ ha.2.2⟩
    have hdisj : Set.PairwiseDisjoint (wordSphereFinset α (m + 1) : Set (FreeGroup α)) extSet := by
      intro u₁ _ u₂ _ hne; change Disjoint (extSet u₁) (extSet u₂); rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hz₁
      obtain ⟨a₂, ha₂, heq⟩ := Finset.mem_image.mp hz₂
      have hw_eq := (htoWord_ext ha₂).symm.trans ((congrArg toWord heq).trans (htoWord_ext ha₁))
      exact hne (toWord_injective (by simpa using (congrArg List.dropLast hw_eq).symm))
    have hcard_ext (u : FreeGroup α) : 2 * Fintype.card α - 3 ≤ (extSet u).card := by
      have hBu : (optFinset (u.toWord.getLast?.map fun x ↦ (x.1, !x.2)) ∪ Bw).card ≤ 3 :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add (card_optFinset_le _) hBw_card)
      have hs := hsdiff (optFinset (u.toWord.getLast?.map fun x ↦ (x.1, !x.2)) ∪ Bw)
      dsimp only [extSet]
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ mk_singleton_injective (mul_left_cancel h)]
      omega
    have hbi := Finset.card_le_card hsub; rw [Finset.card_biUnion hdisj] at hbi
    have hsum : (wordSphereFinset α (m + 1)).card * (2 * Fintype.card α - 3) ≤
        ∑ u ∈ wordSphereFinset α (m + 1), (extSet u).card := by
      simpa using Finset.sum_le_sum fun u _ ↦ hcard_ext u
    rw [card_wordSphereFinset_succ] at hsum; obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hα
    have hbase : 2 * Fintype.card α - 1 ≤ 2 * Fintype.card α * (2 * Fintype.card α - 3) := by
      rw [hk, show 2 * (2 + k) - 1 = 3 + 2 * k by omega,
        show 2 * (2 + k) - 3 = 1 + 2 * k by omega]; nlinarith
    calc (2 * Fintype.card α - 1) ^ (m + 1)
        = (2 * Fintype.card α - 1) * (2 * Fintype.card α - 1) ^ m := pow_succ' _ _
      _ ≤ (2 * Fintype.card α * (2 * Fintype.card α - 3)) * (2 * Fintype.card α - 1) ^ m :=
          Nat.mul_le_mul_right _ hbase
      _ = 2 * Fintype.card α * (2 * Fintype.card α - 1) ^ m * (2 * Fintype.card α - 3) := by ring
      _ ≤ (goodConjWords α w (m + 2)).card := hsum.trans hbi

end GoodConjWords
end FreeGroup

/-! ### 2. Subgroup ball/sphere cardinalities, critical exponent, and cogrowth series -/
namespace Subgroup
section GrowthCounts
variable {α : Type*}

/-- The number of elements of `H ≤ FreeGroup α` of reduced word length at most `n`. -/
noncomputable def ballCard (H : Subgroup (FreeGroup α)) (n : ℕ) : ℕ := by
  classical exact Nat.card {h : FreeGroup α | h ∈ H ∧ h.toWord.length ≤ n}

/-- Definitional unfolding of `Subgroup.ballCard`. -/
theorem ballCard_def [DecidableEq α] (H : Subgroup (FreeGroup α)) (n : ℕ) :
    H.ballCard n = Nat.card {h : FreeGroup α | h ∈ H ∧ h.toWord.length ≤ n} := by
  unfold ballCard; congr!

/-- The number of elements of `H ≤ FreeGroup α` of reduced word length exactly `n`. -/
noncomputable def sphereCard (H : Subgroup (FreeGroup α)) (n : ℕ) : ℕ := by
  classical exact Nat.card {h : FreeGroup α | h ∈ H ∧ h.toWord.length = n}

/-- Definitional unfolding of `Subgroup.sphereCard`. -/
theorem sphereCard_def [DecidableEq α] (H : Subgroup (FreeGroup α)) (n : ℕ) :
    H.sphereCard n = Nat.card {h : FreeGroup α | h ∈ H ∧ h.toWord.length = n} := by
  unfold sphereCard; congr!

/-- For finite `α`, `H.ballCard n` equals the cardinality of the `H`-filtered word ball. -/
theorem ballCard_eq_card_filter [Fintype α] [DecidableEq α] (H : Subgroup (FreeGroup α))
    [DecidablePred (· ∈ H)] (n : ℕ) :
    H.ballCard n = ((FreeGroup.wordBallFinset α n).filter (· ∈ H)).card := by
  rw [ballCard_def, show ({h : FreeGroup α | h ∈ H ∧ h.toWord.length ≤ n} : Set _) =
      (((FreeGroup.wordBallFinset α n).filter (· ∈ H) : Finset _) : Set _) from by
    ext h; simp [and_comm], Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- For finite `α`, `H.sphereCard n` equals the cardinality of the `H`-filtered word sphere. -/
theorem sphereCard_eq_card_filter [Fintype α] [DecidableEq α] (H : Subgroup (FreeGroup α))
    [DecidablePred (· ∈ H)] (n : ℕ) :
    H.sphereCard n = ((FreeGroup.wordSphereFinset α n).filter (· ∈ H)).card := by
  rw [sphereCard_def, show ({h : FreeGroup α | h ∈ H ∧ h.toWord.length = n} : Set _) =
      (((FreeGroup.wordSphereFinset α n).filter (· ∈ H) : Finset _) : Set _) from by
    ext h; simp [and_comm], Nat.card_coe_set_eq, Set.ncard_coe_finset]

@[simp, grind =]
theorem ballCard_zero (H : Subgroup (FreeGroup α)) : H.ballCard 0 = 1 := by
  classical
  rw [ballCard_def, show ({h : FreeGroup α | h ∈ H ∧ h.toWord.length ≤ 0} : Set _) = {1} from by
    ext h; simp only [Set.mem_ofPred_eq, Nat.le_zero, List.length_eq_zero_iff,
      FreeGroup.toWord_eq_nil_iff, Set.mem_singleton_iff]
    exact ⟨fun hh ↦ hh.2, fun hh ↦ ⟨hh ▸ H.one_mem, hh⟩⟩, Nat.card_unique]

@[simp, grind =]
theorem sphereCard_zero (H : Subgroup (FreeGroup α)) : H.sphereCard 0 = 1 := by
  classical
  rw [sphereCard_def, show ({h : FreeGroup α | h ∈ H ∧ h.toWord.length = 0} : Set _) = {1} from by
    ext h; simp only [Set.mem_ofPred_eq, List.length_eq_zero_iff, FreeGroup.toWord_eq_nil_iff,
      Set.mem_singleton_iff]
    exact ⟨fun hh ↦ hh.2, fun hh ↦ ⟨hh ▸ H.one_mem, hh⟩⟩, Nat.card_unique]

@[simp, grind =]
theorem ballCard_bot (n : ℕ) : (⊥ : Subgroup (FreeGroup α)).ballCard n = 1 := by
  classical
  rw [ballCard_def, show ({h : FreeGroup α | h ∈ (⊥ : Subgroup _) ∧ h.toWord.length ≤ n} :
      Set _) = {1} from by
    ext h; simp only [Set.mem_ofPred_eq, mem_bot, Set.mem_singleton_iff]
    exact ⟨fun hh ↦ hh.1, fun hh ↦ ⟨hh, by simp [hh]⟩⟩, Nat.card_unique]

@[simp, grind =]
theorem sphereCard_bot_succ (n : ℕ) : (⊥ : Subgroup (FreeGroup α)).sphereCard (n + 1) = 0 := by
  classical
  rw [sphereCard_def, show ({h : FreeGroup α | h ∈ (⊥ : Subgroup _) ∧
      h.toWord.length = n + 1} : Set _) = ∅ from by
    ext h; simp only [Set.mem_ofPred_eq, mem_bot, Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl; simp]; simp

/-- Every subgroup has `1 ≤ H.ballCard n` for finite `α` (witnessed by `1 ∈ H`). -/
theorem one_le_ballCard [Finite α] (H : Subgroup (FreeGroup α)) (n : ℕ) : 1 ≤ H.ballCard n := by
  classical
  have := Fintype.ofFinite α; rw [ballCard_eq_card_filter, Finset.one_le_card]
  exact ⟨1, Finset.mem_filter.mpr ⟨by simp, H.one_mem⟩⟩

/-- `H.ballCard n` decomposes as the sum of sphere cardinalities up to radius `n`. -/
theorem ballCard_eq_sum_sphereCard [Finite α] (H : Subgroup (FreeGroup α)) (n : ℕ) :
    H.ballCard n = ∑ k ∈ Finset.range (n + 1), H.sphereCard k := by
  classical
  have := Fintype.ofFinite α; rw [ballCard_eq_card_filter]; simp_rw [sphereCard_eq_card_filter]
  rw [show (FreeGroup.wordBallFinset α n).filter (· ∈ H) = (Finset.range (n + 1)).biUnion
      fun k ↦ (FreeGroup.wordSphereFinset α k).filter (· ∈ H) from by
    ext x; simp [FreeGroup.wordBallFinset_def], Finset.card_biUnion]
  exact fun _ _ _ _ hne ↦ (FreeGroup.disjoint_wordSphereFinset α hne).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Sphere cardinality is at most ball cardinality of the same radius. -/
theorem sphereCard_le_ballCard [Finite α] (H : Subgroup (FreeGroup α)) (n : ℕ) :
    H.sphereCard n ≤ H.ballCard n := by
  rw [ballCard_eq_sum_sphereCard]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self n))

/-- `ballCard` is monotone in the subgroup. -/
theorem ballCard_mono [Finite α] {H₁ H₂ : Subgroup (FreeGroup α)} (h : H₁ ≤ H₂) (n : ℕ) :
    H₁.ballCard n ≤ H₂.ballCard n := by
  classical
  have := Fintype.ofFinite α; rw [ballCard_eq_card_filter, ballCard_eq_card_filter]
  exact Finset.card_le_card fun _ hx ↦ by
    simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, h hx.2⟩

/-- Universal exponential upper bound `H.ballCard n ≤ (2 * Fintype.card α + 1) ^ n`. -/
theorem ballCard_le_pow [Fintype α] (H : Subgroup (FreeGroup α)) (n : ℕ) :
    H.ballCard n ≤ (2 * Fintype.card α + 1) ^ n := by
  classical
  rw [ballCard_eq_card_filter]; refine (Finset.card_filter_le _ _).trans ?_
  set k := Fintype.card α
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (FreeGroup.wordBallFinset α (n + 1)).card =
        (FreeGroup.wordBallFinset α n).card + 2 * k * (2 * k - 1) ^ n := by
      rw [FreeGroup.card_wordBallFinset, FreeGroup.card_wordBallFinset, Finset.sum_range_succ,
        add_assoc]
    rw [hstep, pow_succ']
    calc (FreeGroup.wordBallFinset α n).card + 2 * k * (2 * k - 1) ^ n
        ≤ (2 * k + 1) ^ n + 2 * k * (2 * k + 1) ^ n :=
          Nat.add_le_add ih (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) n))
      _ = (2 * k + 1) * (2 * k + 1) ^ n := by ring

end GrowthCounts

section CriticalExponent

variable {α : Type*}

/-- The **critical exponent** of `H ≤ FreeGroup α`, `limsup_{n → ∞} log (H.ballCard n) / n`. -/
noncomputable def criticalExponent (H : Subgroup (FreeGroup α)) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ Real.log (H.ballCard n : ℝ) / (n : ℝ)) Filter.atTop

/-- Definitional unfolding of `Subgroup.criticalExponent`. -/
theorem criticalExponent_def (H : Subgroup (FreeGroup α)) :
    H.criticalExponent =
      Filter.limsup (fun n : ℕ ↦ Real.log (H.ballCard n : ℝ) / (n : ℝ)) Filter.atTop := by rfl

private lemma log_ballCard_div_nonneg [Finite α] (H : Subgroup (FreeGroup α)) (n : ℕ) :
    0 ≤ Real.log (H.ballCard n : ℝ) / (n : ℝ) :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast H.one_le_ballCard n)) (Nat.cast_nonneg n)

/-- For finite `α`, `n ↦ log (H.ballCard n) / n` is bounded above. -/
theorem isBoundedUnder_log_ballCard_div [Finite α] (H : Subgroup (FreeGroup α)) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ Real.log (H.ballCard n : ℝ) / (n : ℝ)) := by
  have := Fintype.ofFinite α
  refine Filter.isBoundedUnder_of ⟨Real.log (2 * (Fintype.card α : ℝ) + 1), fun n ↦ ?_⟩
  have hbase : (1 : ℝ) ≤ 2 * (Fintype.card α : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)]
  cases n with
  | zero => simp [Real.log_nonneg hbase]
  | succ n =>
    have hpos : (0 : ℝ) < (H.ballCard (n + 1) : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (H.one_le_ballCard (n + 1))
    have hle : (H.ballCard (n + 1) : ℝ) ≤ (2 * (Fintype.card α : ℝ) + 1) ^ (n + 1) := by
      exact_mod_cast H.ballCard_le_pow (n + 1)
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos n))]
    exact (Real.log_le_log hpos hle).trans_eq (by rw [Real.log_pow, mul_comm])

/-- For finite `α`, `n ↦ log (H.ballCard n) / n` is cobounded above (bounded below by `0`). -/
theorem isCoboundedUnder_log_ballCard_div [Finite α] (H : Subgroup (FreeGroup α)) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ Real.log (H.ballCard n : ℝ) / (n : ℝ)) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop H.log_ballCard_div_nonneg

/-- For finite `α`, the critical exponent of every subgroup is nonnegative. -/
theorem criticalExponent_nonneg [Finite α] (H : Subgroup (FreeGroup α)) :
    0 ≤ H.criticalExponent :=
  Filter.le_limsup_of_le H.isBoundedUnder_log_ballCard_div fun _ hb ↦
    let ⟨n, hn⟩ := hb.exists; (H.log_ballCard_div_nonneg n).trans hn

/-- For `2 ≤ Fintype.card α`, `H.criticalExponent ≤ Real.log (2 * Fintype.card α - 1)`. -/
theorem criticalExponent_le_log_two_mul_card_sub_one [Fintype α] (hα : 2 ≤ Fintype.card α)
    (H : Subgroup (FreeGroup α)) :
    H.criticalExponent ≤ Real.log (2 * (Fintype.card α : ℝ) - 1) := by
  classical
  rw [criticalExponent_def]; set q : ℝ := 2 * (Fintype.card α : ℝ) - 1
  have hq : 3 ≤ q := by linarith [show (2 : ℝ) ≤ (Fintype.card α : ℝ) by exact_mod_cast hα]
  have htend : Tendsto (fun n : ℕ ↦ Real.log 2 / (n : ℝ) + Real.log q) atTop (𝓝 (Real.log q)) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
      (tendsto_const_nhds (x := Real.log q))
  refine le_of_le_of_eq (Filter.limsup_le_limsup ?_ H.isCoboundedUnder_log_ballCard_div
    htend.isBoundedUnder_le) htend.limsup_eq
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpos : (0 : ℝ) < (H.ballCard n : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (H.one_le_ballCard n)
  have hle_nat : H.ballCard n ≤ 2 * (2 * Fintype.card α - 1) ^ n :=
    ballCard_eq_card_filter H n ▸ (Finset.card_filter_le _ _).trans
      (FreeGroup.card_wordBallFinset_le_two_mul_pow α hα n)
  have hq_nat : ((2 * Fintype.card α - 1 : ℕ) : ℝ) = q := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hlog : Real.log (H.ballCard n : ℝ) ≤ Real.log 2 + (n : ℝ) * Real.log q :=
    (Real.log_le_log hpos ((Nat.cast_le.mpr hle_nat).trans_eq (by push_cast; rw [hq_nat]))).trans_eq
      (by rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow])
  exact (div_le_div_of_nonneg_right hlog hn_pos.le).trans_eq
    (by rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne'])

/-- The trivial subgroup has critical exponent `0`. -/
@[simp, grind =]
theorem criticalExponent_bot : (⊥ : Subgroup (FreeGroup α)).criticalExponent = 0 := by
  rw [criticalExponent_def, show (fun n : ℕ ↦ Real.log (((⊥ : Subgroup (FreeGroup α)).ballCard n :
    ℝ)) / (n : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ by simp, Filter.limsup_const]

/-- The ambient free group `⊤` (`2 ≤ Fintype.card α`) has critical exponent
`Real.log (2 * Fintype.card α - 1)`. -/
theorem criticalExponent_top [Fintype α] (hα : 2 ≤ Fintype.card α) :
    (⊤ : Subgroup (FreeGroup α)).criticalExponent = Real.log (2 * (Fintype.card α : ℝ) - 1) := by
  classical
  refine le_antisymm (criticalExponent_le_log_two_mul_card_sub_one hα ⊤) ?_
  rw [criticalExponent_def]; set q : ℝ := 2 * (Fintype.card α : ℝ) - 1
  have hq : 3 ≤ q := by linarith [show (2 : ℝ) ≤ (Fintype.card α : ℝ) by exact_mod_cast hα]
  rw [← Filter.limsup_const (f := (atTop : Filter ℕ)) (Real.log q)]
  refine Filter.limsup_le_limsup ?_ (Filter.isCoboundedUnder_le_of_le atTop fun _ ↦ le_rfl)
    (⊤ : Subgroup (FreeGroup α)).isBoundedUnder_log_ballCard_div
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hq_nat : ((2 * Fintype.card α - 1 : ℕ) : ℝ) = q := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hge_nat : (2 * Fintype.card α - 1) ^ n ≤ (⊤ : Subgroup (FreeGroup α)).ballCard n := by
    rw [ballCard_eq_card_filter]; simpa using FreeGroup.card_wordBallFinset_ge_pow α hα n
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm, ← Real.log_pow]
  exact Real.log_le_log (by positivity)
    ((show q ^ n = (((2 * Fintype.card α - 1) ^ n : ℕ) : ℝ) by push_cast; rw [hq_nat]).trans_le
      (Nat.cast_le.mpr hge_nat))

/-- Critical exponent is monotone under subgroup inclusion. -/
theorem criticalExponent_mono [Finite α] {H₁ H₂ : Subgroup (FreeGroup α)} (h : H₁ ≤ H₂) :
    H₁.criticalExponent ≤ H₂.criticalExponent := by
  rw [criticalExponent_def, criticalExponent_def]
  refine Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
    H₁.isCoboundedUnder_log_ballCard_div H₂.isBoundedUnder_log_ballCard_div
  have hpos : (0 : ℝ) < (H₁.ballCard n : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (H₁.one_le_ballCard n)
  exact div_le_div_of_nonneg_right
    (Real.log_le_log hpos (Nat.cast_le.mpr (ballCard_mono h n))) (Nat.cast_nonneg n)

private lemma criticalExponent_le_conj [Finite α] (g : FreeGroup α) (H : Subgroup (FreeGroup α)) :
    H.criticalExponent ≤ (MulAut.conj g • H).criticalExponent := by
  classical
  have := Fintype.ofFinite α
  set L : ℕ := g.toWord.length; set H' : Subgroup (FreeGroup α) := MulAut.conj g • H
  have hball_le (n : ℕ) : H.ballCard n ≤ H'.ballCard (n + 2 * L) := by
    rw [ballCard_eq_card_filter, ballCard_eq_card_filter]
    refine Finset.card_le_card_of_injOn (fun x ↦ g * x * g⁻¹) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ mul_left_cancel (mul_right_cancel h))
    simp only [Finset.mem_coe, Finset.mem_filter, FreeGroup.mem_wordBallFinset_iff] at hx ⊢
    have h1 := (FreeGroup.toWord_mul_sublist (g * x) g⁻¹).length_le.trans_eq List.length_append
    have h2 := (FreeGroup.toWord_mul_sublist g x).length_le.trans_eq List.length_append
    simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length] at h1
    exact ⟨by omega, ⟨x, hx.2, rfl⟩⟩
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  obtain ⟨c', hc'H', hc'c⟩ := exists_between hc
  have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (2 * (L : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hmul : Tendsto (fun n : ℕ ↦ c' * (1 + (2 * (L : ℝ)) / (n : ℝ))) atTop (𝓝 c') := by
    simpa using hdiv.const_mul c'
  have hratio : Tendsto (fun n : ℕ ↦ c' * (((n + 2 * L : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 c') :=
    hmul.congr' (by filter_upwards [eventually_ge_atTop 1] with n hn
                    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); push_cast; field_simp)
  rw [criticalExponent_def]; refine Filter.limsup_le_of_le H.isCoboundedUnder_log_ballCard_div ?_
  filter_upwards [eventually_ge_atTop 1, (tendsto_add_atTop_nat (2 * L)).eventually
      (Filter.eventually_lt_of_limsup_lt hc'H' H'.isBoundedUnder_log_ballCard_div),
    hratio.eventually (gt_mem_nhds hc'c)] with n hn hlt hrat
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpos : (0 : ℝ) < (H.ballCard n : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (H.one_le_ballCard n)
  have hlog_le : Real.log (H.ballCard n : ℝ) ≤ c' * ((n + 2 * L : ℕ) : ℝ) :=
    (Real.log_le_log hpos (Nat.cast_le.mpr (hball_le n))).trans
      ((div_lt_iff₀ (by positivity : (0 : ℝ) < ((n + 2 * L : ℕ) : ℝ))).mp hlt).le
  exact ((div_le_iff₀ hn_pos).mpr (by rwa [mul_div_assoc', div_mul_cancel₀ _ hn_pos.ne'])).trans
    hrat.le

/-- Critical exponent is invariant under conjugation by any element of `FreeGroup α`. -/
@[simp, grind =]
theorem criticalExponent_conj [Finite α] (g : FreeGroup α) (H : Subgroup (FreeGroup α)) :
    (MulAut.conj g • H).criticalExponent = H.criticalExponent := by
  refine le_antisymm ?_ (criticalExponent_le_conj g H)
  have h := criticalExponent_le_conj g⁻¹ (MulAut.conj g • H)
  rwa [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at h

end CriticalExponent

section CogrowthSeries

variable {α : Type*}

/-- The **cogrowth (Poincaré) series** `∑' k : ℕ, (H.sphereCard k : ℝ≥0∞) * t ^ k`. -/
noncomputable def cogrowthSeries (H : Subgroup (FreeGroup α)) (t : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k : ℕ, (H.sphereCard k : ℝ≥0∞) * t ^ k

/-- Definitional unfolding of `Subgroup.cogrowthSeries`. -/
theorem cogrowthSeries_def (H : Subgroup (FreeGroup α)) (t : ℝ≥0∞) :
    H.cogrowthSeries t = ∑' k : ℕ, (H.sphereCard k : ℝ≥0∞) * t ^ k := by rfl

/-- The cogrowth series of the trivial subgroup is identically `1`. -/
@[simp, grind =]
theorem cogrowthSeries_bot (t : ℝ≥0∞) : (⊥ : Subgroup (FreeGroup α)).cogrowthSeries t = 1 := by
  rw [cogrowthSeries_def, tsum_eq_single 0]
  · simp
  · rintro (_ | k) hk; · exact (hk rfl).elim
    · simp

private lemma summable_of_eventually_le_geom {f : ℕ → ℝ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hnn : ∀ k, 0 ≤ f k) (hbound : ∀ᶠ k : ℕ in atTop, f k ≤ ρ ^ k) : Summable f := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbound
  have hfin : Summable (fun k : ℕ ↦ if k < N then f k else 0) :=
    summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk; simp [not_lt.mpr hk]
  refine Summable.of_nonneg_of_le hnn (fun k ↦ ?_) ((summable_geometric_of_lt_one hρ0 hρ1).add hfin)
  by_cases hk : k < N
  · simp only [hk, ↓reduceIte]; exact le_add_of_nonneg_left (pow_nonneg hρ0 k)
  · simp only [hk, ↓reduceIte, add_zero]; exact hN k (not_lt.mp hk)

/-- For finite `α`, `H.cogrowthSeries t < ⊤` whenever
`t < ENNReal.ofReal (Real.exp (-H.criticalExponent))`. -/
theorem cogrowthSeries_lt_top [Finite α] (H : Subgroup (FreeGroup α)) {t : ℝ≥0∞}
    (ht : t < ENNReal.ofReal (Real.exp (-H.criticalExponent))) : H.cogrowthSeries t < ⊤ := by
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [cogrowthSeries_def, tsum_eq_single 0]; · simp
    · intro k hk; simp [zero_pow hk]
  have ht_ne : t ≠ ⊤ := ne_top_of_lt ht; set r : ℝ := t.toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos ht0 ht_ne
  have ht_eq : t = ENNReal.ofReal r := (ENNReal.ofReal_toReal ht_ne).symm
  have hr_lt : r < Real.exp (-H.criticalExponent) :=
    (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mp (ht_eq ▸ ht)
  obtain ⟨δ, hHδ, hδr⟩ := exists_between (show H.criticalExponent < -Real.log r by
    linarith [Real.log_lt_log hr_pos hr_lt, Real.log_exp (-H.criticalExponent)])
  have hratio_lt : r * Real.exp δ < 1 := by
    have hlog : Real.log (r * Real.exp δ) < 0 := by
      rw [Real.log_mul hr_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; linarith
    simpa using (Real.log_lt_iff_lt_exp (mul_pos hr_pos (Real.exp_pos _))).mp hlog
  have hsumm : Summable (fun k : ℕ ↦ (H.sphereCard k : ℝ) * r ^ k) := by
    refine summable_of_eventually_le_geom (by positivity) hratio_lt (fun _ ↦ by positivity) ?_
    filter_upwards [Filter.eventually_lt_of_limsup_lt hHδ H.isBoundedUnder_log_ballCard_div,
      eventually_ge_atTop 1] with k hk hk1
    have hball_pos : (0 : ℝ) < (H.ballCard k : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (H.one_le_ballCard k)
    have hball_lt : (H.ballCard k : ℝ) < (Real.exp δ) ^ k := by
      rw [← Real.exp_nat_mul, mul_comm]
      exact (Real.log_lt_iff_lt_exp hball_pos).mp ((div_lt_iff₀ (Nat.cast_pos.mpr hk1)).mp hk)
    exact (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (H.sphereCard_le_ballCard k)).trans hball_lt.le)
      (pow_nonneg hr_pos.le k)).trans_eq (by rw [← mul_pow, mul_comm])
  rw [cogrowthSeries_def, ht_eq, show (fun k : ℕ ↦ (H.sphereCard k : ℝ≥0∞) * ENNReal.ofReal r ^ k) =
      fun k : ℕ ↦ ENNReal.ofReal ((H.sphereCard k : ℝ) * r ^ k) from funext fun k ↦ by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow hr_pos.le],
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
  exact ENNReal.ofReal_lt_top

private lemma exists_sphereCard_pos_ge [Finite α] {H : Subgroup (FreeGroup α)} (hH : H ≠ ⊥)
    (N : ℕ) : ∃ k ≥ N, 1 ≤ H.sphereCard k := by
  classical
  have := Fintype.ofFinite α
  have hne : ∃ h ∈ H, h ≠ 1 := by
    by_contra hall; push Not at hall
    exact hH (eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (hall x hx))
  obtain ⟨h, hhH, hh1⟩ := hne
  have hl_pos := FreeGroup.length_reduceCyclically_toWord_pos_iff.mpr hh1
  set m : ℕ := N + 1
  have hk_eq : (h ^ m).toWord.length = 2 * (FreeGroup.reduceCyclically.conjugator h.toWord).length +
      m * (FreeGroup.reduceCyclically h.toWord).length := by
    simpa [FreeGroup.norm] using FreeGroup.norm_pow_eq h (Nat.succ_pos N)
  refine ⟨(h ^ m).toWord.length, by have := Nat.le_mul_of_pos_right m hl_pos; omega, ?_⟩
  rw [sphereCard_eq_card_filter, Finset.one_le_card]
  exact ⟨h ^ m, Finset.mem_filter.mpr
    ⟨(FreeGroup.mem_wordSphereFinset_iff α).mpr rfl, H.pow_mem hhH m⟩⟩

private lemma ennreal_tsum_eq_top_of_frequently_ge_one {f : ℕ → ℝ≥0∞}
    (hf : ∀ N : ℕ, ∃ k ≥ N, (1 : ℝ≥0∞) ≤ f k) : ∑' k : ℕ, f k = ⊤ := by
  by_contra hne
  have h0 : Tendsto f atTop (𝓝 0) :=
    Nat.cofinite_eq_atTop ▸ ENNReal.tendsto_cofinite_zero_of_tsum_ne_top hne
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h0.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨k, hkN, hfk⟩ := hf N
  exact not_lt_of_ge hfk (hN k hkN)

/-- For finite `α` and `H ≠ ⊥`, `H.cogrowthSeries t = ⊤` whenever
`ENNReal.ofReal (Real.exp (-H.criticalExponent)) < t`. -/
theorem cogrowthSeries_eq_top [Finite α] {H : Subgroup (FreeGroup α)} (hH : H ≠ ⊥) {t : ℝ≥0∞}
    (ht : ENNReal.ofReal (Real.exp (-H.criticalExponent)) < t) : H.cogrowthSeries t = ⊤ := by
  rw [cogrowthSeries_def]
  by_cases ht1 : (1 : ℝ≥0∞) ≤ t
  · refine ennreal_tsum_eq_top_of_frequently_ge_one fun N ↦ ?_
    obtain ⟨k, hkN, hk_pos⟩ := exists_sphereCard_pos_ge hH N
    exact ⟨k, hkN, by simpa using mul_le_mul' (Nat.one_le_cast.mpr hk_pos) (one_le_pow₀ ht1)⟩
  · push Not at ht1
    have ht_ne : t ≠ ⊤ := ne_top_of_lt (ht1.trans ENNReal.one_lt_top); set r : ℝ := t.toReal
    have hr_pos : 0 < r := ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt zero_le ht)) ht_ne
    have ht_eq : t = ENNReal.ofReal r := (ENNReal.ofReal_toReal ht_ne).symm
    have hr_lt_one : r < 1 :=
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (by simpa [ht_eq] using ht1)
    have hr_gt : Real.exp (-H.criticalExponent) < r :=
      (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp (ht_eq ▸ ht)
    obtain ⟨δ, hrδ, hδH⟩ := exists_between (show -Real.log r < H.criticalExponent by
      linarith [Real.log_lt_log (Real.exp_pos _) hr_gt, Real.log_exp (-H.criticalExponent)])
    have hratio_gt : 1 < r * Real.exp δ := by
      have hlog : 0 < Real.log (r * Real.exp δ) := by
        rw [Real.log_mul hr_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; linarith
      simpa using (Real.lt_log_iff_exp_lt (mul_pos hr_pos (Real.exp_pos _))).mp hlog
    by_contra hne
    set B : ℝ := (∑' k : ℕ, (H.sphereCard k : ℝ≥0∞) * t ^ k).toReal
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt hratio_gt).eventually_gt_atTop B)
    obtain ⟨n, hnN, hn_lt⟩ := Filter.frequently_atTop.mp
      (Filter.frequently_lt_of_lt_limsup H.isCoboundedUnder_log_ballCard_div hδH) (max N 1)
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hnN))
    have hball_pos : (0 : ℝ) < (H.ballCard n : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (H.one_le_ballCard n)
    have hball_gt : (Real.exp δ) ^ n < (H.ballCard n : ℝ) := by
      rw [← Real.exp_nat_mul, mul_comm]
      exact (Real.lt_log_iff_exp_lt hball_pos).mp ((lt_div_iff₀ hn_pos).mp hn_lt)
    have hsum_gt : B < ∑ k ∈ Finset.range (n + 1), (H.sphereCard k : ℝ) * r ^ k := by
      calc B < (r * Real.exp δ) ^ n := hN n (le_trans (le_max_left N 1) hnN)
        _ = (Real.exp δ) ^ n * r ^ n := by rw [mul_pow, mul_comm]
        _ < (H.ballCard n : ℝ) * r ^ n := mul_lt_mul_of_pos_right hball_gt (pow_pos hr_pos n)
        _ = ∑ k ∈ Finset.range (n + 1), (H.sphereCard k : ℝ) * r ^ n := by
            rw [H.ballCard_eq_sum_sphereCard, Nat.cast_sum, Finset.sum_mul]
        _ ≤ ∑ k ∈ Finset.range (n + 1), (H.sphereCard k : ℝ) * r ^ k :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hr_pos.le hr_lt_one.le
                (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) (Nat.cast_nonneg _)
    refine lt_irrefl (∑' k : ℕ, (H.sphereCard k : ℝ≥0∞) * t ^ k) ?_
    calc ∑' k : ℕ, (H.sphereCard k : ℝ≥0∞) * t ^ k
        = ENNReal.ofReal B := (ENNReal.ofReal_toReal hne).symm
      _ < ENNReal.ofReal (∑ k ∈ Finset.range (n + 1), (H.sphereCard k : ℝ) * r ^ k) :=
          (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hsum_gt)).mpr hsum_gt
      _ = ∑ k ∈ Finset.range (n + 1), (H.sphereCard k : ℝ≥0∞) * t ^ k := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            ENNReal.ofReal_pow hr_pos.le, ht_eq]
      _ ≤ ∑' k : ℕ, (H.sphereCard k : ℝ≥0∞) * t ^ k := sum_le_tsum _

end CogrowthSeries

/-! ### 3. Prefix-free free-subsemigroup and good-conjugate critical-exponent lower bounds -/

section PrefixFreeAndGoodConj

variable {α : Type*}

private lemma toWord_list_prod_of_pairwise [DecidableEq α] {V : Finset (FreeGroup α)}
    (hne : ∀ v ∈ V, v ≠ 1) (hmul : ∀ u ∈ V, ∀ v ∈ V, (u * v).toWord = u.toWord ++ v.toWord) :
    ∀ L : List {v // v ∈ V},
      ((L.map Subtype.val).prod).toWord = (L.map fun v ↦ v.1.toWord).flatten
  | [] => by simp
  | [v] => by simp
  | u :: v :: tl => by
    have ih := toWord_list_prod_of_pairwise hne hmul (v :: tl)
    set P := ((v :: tl).map Subtype.val).prod
    have hP_head : P.toWord.head? = v.1.toWord.head? := by
      rw [ih, List.map_cons, List.flatten_cons,
        List.head?_append_of_ne_nil _ (by simpa using hne v.1 v.2)]
    have h12 : FreeGroup.IsReduced (u.1.toWord ++ v.1.toWord) :=
      hmul u.1 u.2 v.1 v.2 ▸ FreeGroup.isReduced_toWord
    have hred : FreeGroup.IsReduced (u.1.toWord ++ P.toWord) := by
      unfold FreeGroup.IsReduced at h12 ⊢; rw [List.isChain_append] at h12 ⊢
      exact ⟨h12.1, FreeGroup.isReduced_toWord, fun x hx y hy ↦ h12.2.2 x hx y (hP_head ▸ hy)⟩
    have hmk : ((u :: v :: tl).map Subtype.val).prod = FreeGroup.mk (u.1.toWord ++ P.toWord) := by
      change u.1 * P = _; rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord, FreeGroup.mk_toWord]
    rw [hmk, FreeGroup.toWord_mk, hred.reduce_eq, ih]; simp

private lemma list_prod_injective_of_prefixFree [DecidableEq α] {V : Finset (FreeGroup α)}
    (hne : ∀ v ∈ V, v ≠ 1) (hmul : ∀ u ∈ V, ∀ v ∈ V, (u * v).toWord = u.toWord ++ v.toWord)
    (hpref : ∀ u ∈ V, ∀ v ∈ V, u.toWord <+: v.toWord → u = v) :
    Injective (fun L : List {v // v ∈ V} ↦ (L.map Subtype.val).prod) := by
  let rec hrec : ∀ L₁ L₂ : List {v // v ∈ V},
      (L₁.map fun v ↦ v.1.toWord).flatten = (L₂.map fun v ↦ v.1.toWord).flatten → L₁ = L₂
    | [], [], _ => rfl
    | [], v :: tl₂, h => by
      simp only [List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons] at h
      exact (hne v.1 v.2 (FreeGroup.toWord_eq_nil_iff.mp
        (List.append_eq_nil_iff.mp h.symm).1)).elim
    | u :: tl₁, [], h => by
      simp only [List.map_cons, List.flatten_cons, List.map_nil, List.flatten_nil] at h
      exact (hne u.1 u.2 (FreeGroup.toWord_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1)).elim
    | u :: tl₁, v :: tl₂, h => by
      simp only [List.map_cons, List.flatten_cons] at h
      have huv : u = v := by
        rcases List.append_eq_append_iff.mp h with ⟨as, hvas, -⟩ | ⟨bs, hubs, -⟩
        · exact Subtype.ext (hpref u.1 u.2 v.1 v.2 ⟨as, hvas.symm⟩)
        · exact Subtype.ext (hpref v.1 v.2 u.1 u.2 ⟨bs, hubs.symm⟩).symm
      subst huv; exact congrArg (u :: ·) (hrec tl₁ tl₂ (List.append_cancel_left h))
  intro L₁ L₂ h; have hw := congrArg FreeGroup.toWord h
  rw [toWord_list_prod_of_pairwise hne hmul, toWord_list_prod_of_pairwise hne hmul] at hw
  exact hrec L₁ L₂ hw

/-- **Prefix-Free Free-Subsemigroup Critical-Exponent Lower Bound**: if a finite subset
`V ⊆ H` of nontrivial elements of `H ≤ FreeGroup α` has cancellation-free pairwise products
(`(u * v).toWord = u.toWord ++ v.toWord`), prefix-free reduced words, and
`1 < ∑ v ∈ V, Real.exp (-s * (v.toWord.length : ℝ))`, then `s < H.criticalExponent`. -/
theorem lt_criticalExponent_of_prefixFree [Finite α] [DecidableEq α]
    (H : Subgroup (FreeGroup α)) {V : Finset (FreeGroup α)}
    (hVH : ∀ v ∈ V, v ∈ H) (hne : ∀ v ∈ V, v ≠ 1)
    (hmul : ∀ u ∈ V, ∀ v ∈ V, (u * v).toWord = u.toWord ++ v.toWord)
    (hpref : ∀ u ∈ V, ∀ v ∈ V, u.toWord <+: v.toWord → u = v)
    {s : ℝ} (hsum : 1 < ∑ v ∈ V, Real.exp (-s * (v.toWord.length : ℝ))) :
    s < H.criticalExponent := by
  classical
  have := Fintype.ofFinite α
  have hcont_all : ∀ U : Finset (FreeGroup α),
      Continuous (fun t : ℝ ↦ ∑ v ∈ U, Real.exp (-t * (v.toWord.length : ℝ))) := fun U ↦ by
    induction U using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a u ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((continuous_neg.mul continuous_const).rexp).add ih
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.mp (((hcont_all V).tendsto s).eventually (lt_mem_nhds hsum))
  set δ : ℝ := s + ε / 2
  have hsδ : s < δ := by dsimp [δ]; linarith
  have hsum_δ : 1 < ∑ v ∈ V, Real.exp (-δ * (v.toWord.length : ℝ)) :=
    hball (y := δ) (by rw [Real.dist_eq]; simp [δ, abs_of_pos (half_pos hε), half_lt_self hε])
  set r : ℝ := Real.exp (-δ)
  have hr_pos : 0 < r := Real.exp_pos _
  set S : ℝ := ∑ v ∈ V, r ^ v.toWord.length
  have hS_eq : S = ∑ v ∈ V, Real.exp (-δ * (v.toWord.length : ℝ)) :=
    Finset.sum_congr rfl fun v _ ↦ by dsimp only [r]; rw [← Real.exp_nat_mul, mul_comm]
  have hS_gt : 1 < S := hS_eq.symm ▸ hsum_δ
  refine lt_of_lt_of_le hsδ ?_
  by_contra hlt; push Not at hlt
  have hcog_lt : H.cogrowthSeries (ENNReal.ofReal r) < ⊤ :=
    H.cogrowthSeries_lt_top ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr
      (Real.exp_lt_exp.mpr (by linarith)))
  set B : ℝ := (H.cogrowthSeries (ENNReal.ofReal r)).toReal
  set M : ℕ := V.sup fun v ↦ v.toWord.length
  have hSk_le (k : ℕ) : S ^ k ≤ B := by
    let π : (Fin k → {v // v ∈ V}) → FreeGroup α := fun g ↦ ((List.ofFn g).map Subtype.val).prod
    have hπ_inj : Injective π :=
      (list_prod_injective_of_prefixFree hne hmul hpref).comp List.ofFn_injective
    have hπ_len (g : Fin k → {v // v ∈ V}) :
        (π g).toWord.length = ∑ i : Fin k, (g i).1.toWord.length := by
      rw [toWord_list_prod_of_pairwise hne hmul, List.length_flatten, List.map_map, List.map_ofFn]
      simpa [Function.comp_def] using (List.sum_ofFn (f := fun i : Fin k ↦ (g i).1.toWord.length))
    have hπ_mem (g : Fin k → {v // v ∈ V}) :
        π g ∈ (FreeGroup.wordBallFinset α (k * M)).filter (· ∈ H) := by
      rw [Finset.mem_filter, FreeGroup.mem_wordBallFinset_iff]
      refine ⟨?_, Subgroup.list_prod_mem _ fun x hx ↦ ?_⟩
      · rw [hπ_len]
        simpa using Finset.sum_le_card_nsmul Finset.univ (fun i : Fin k ↦ (g i).1.toWord.length) M
          fun i _ ↦ Finset.le_sup (f := fun v : FreeGroup α ↦ v.toWord.length) (g i).2
      · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx; exact hVH v.1 v.2
    have hpow_sum : S ^ k = ∑ g : Fin k → {v // v ∈ V}, r ^ (π g).toWord.length := by
      rw [show S = ∑ v : {v // v ∈ V}, r ^ v.1.toWord.length from
        (Finset.sum_coe_sort V fun v ↦ r ^ v.toWord.length).symm, Fintype.sum_pow]
      exact Finset.sum_congr rfl fun g _ ↦ by rw [hπ_len, Finset.prod_pow_eq_pow_sum]
    have hball_sum : ∑ h ∈ (FreeGroup.wordBallFinset α (k * M)).filter (· ∈ H),
        r ^ h.toWord.length =
        ∑ n ∈ Finset.range (k * M + 1), (H.sphereCard n : ℝ) * r ^ n := by
      rw [show (FreeGroup.wordBallFinset α (k * M)).filter (· ∈ H) =
          (Finset.range (k * M + 1)).biUnion
            fun n ↦ (FreeGroup.wordSphereFinset α n).filter (· ∈ H) from by
        ext x; simp [FreeGroup.wordBallFinset_def], Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [sphereCard_eq_card_filter, Finset.sum_congr rfl fun h hh ↦ by
          rw [(FreeGroup.mem_wordSphereFinset_iff α).mp (Finset.mem_filter.mp hh).1],
          Finset.sum_const, nsmul_eq_mul]
      · exact fun _ _ _ _ hne' ↦ (FreeGroup.disjoint_wordSphereFinset α hne').mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hfin_le_B : ∑ n ∈ Finset.range (k * M + 1), (H.sphereCard n : ℝ) * r ^ n ≤ B := by
      have hcast : ENNReal.ofReal (∑ n ∈ Finset.range (k * M + 1), (H.sphereCard n : ℝ) * r ^ n) ≤
          H.cogrowthSeries (ENNReal.ofReal r) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, cogrowthSeries_def]
        refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans_le (sum_le_tsum _)
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow hr_pos.le]
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
        (hcast.trans_eq (ENNReal.ofReal_toReal (ne_of_lt hcog_lt)).symm)
    have himg_sub : Finset.univ.image π ⊆ (FreeGroup.wordBallFinset α (k * M)).filter (· ∈ H) := by
      intro _ hh; obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hh; exact hπ_mem g
    calc S ^ k = ∑ g : Fin k → {v // v ∈ V}, r ^ (π g).toWord.length := hpow_sum
      _ = ∑ h ∈ Finset.univ.image π, r ^ h.toWord.length :=
          (Finset.sum_image (f := fun h : FreeGroup α ↦ r ^ h.toWord.length)
            fun _ _ _ _ h ↦ hπ_inj h).symm
      _ ≤ ∑ h ∈ (FreeGroup.wordBallFinset α (k * M)).filter (· ∈ H), r ^ h.toWord.length :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ pow_nonneg hr_pos.le _
      _ ≤ B := hball_sum.trans_le hfin_le_B
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hS_gt).eventually_gt_atTop B).exists
  exact not_lt_of_ge (hSk_le k) hk

/-- **Half-Log Critical-Exponent Lower Bound from a Prefix-Free Set**: for `2 ≤ Fintype.card α`,
if a finite subset `V ⊆ H` of nontrivial elements has cancellation-free pairwise products,
prefix-free reduced words, and
`1 < ∑ v ∈ V, (2 * (Fintype.card α : ℝ) - 1) ^ (-(v.toWord.length : ℝ) / 2)`, then
`(1 / 2) * Real.log (2 * Fintype.card α - 1) < H.criticalExponent`. -/
theorem half_log_lt_criticalExponent_of_prefixFree [Fintype α] [DecidableEq α]
    (hα : 2 ≤ Fintype.card α) (H : Subgroup (FreeGroup α)) {V : Finset (FreeGroup α)}
    (hVH : ∀ v ∈ V, v ∈ H) (hne : ∀ v ∈ V, v ≠ 1)
    (hmul : ∀ u ∈ V, ∀ v ∈ V, (u * v).toWord = u.toWord ++ v.toWord)
    (hpref : ∀ u ∈ V, ∀ v ∈ V, u.toWord <+: v.toWord → u = v)
    (hsum : 1 < ∑ v ∈ V, (2 * (Fintype.card α : ℝ) - 1) ^ (-(v.toWord.length : ℝ) / 2)) :
    (1 / 2 : ℝ) * Real.log (2 * (Fintype.card α : ℝ) - 1) < H.criticalExponent := by
  set q : ℝ := 2 * (Fintype.card α : ℝ) - 1
  have hq_pos : 0 < q := by linarith [show (2 : ℝ) ≤ (Fintype.card α : ℝ) by exact_mod_cast hα]
  refine lt_criticalExponent_of_prefixFree H hVH hne hmul hpref
    (hsum.trans_eq (Finset.sum_congr rfl fun v _ ↦ ?_))
  rw [Real.rpow_def_of_pos hq_pos]; congr 1; ring

private lemma frequently_finset_exists {β : Type*} {s : Finset β} {P : ℕ → β → Prop}
    (h : ∃ᶠ n : ℕ in atTop, ∃ x ∈ s, P n x) : ∃ x ∈ s, ∃ᶠ n : ℕ in atTop, P n x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h
  | insert a s _ ih =>
    simp only [Finset.mem_insert, exists_eq_or_imp] at h ⊢
    exact (Filter.frequently_or_distrib.mp h).elim Or.inl (Or.inr ∘ ih)

private lemma toWord_mul_of_last_head [DecidableEq α] {x y : FreeGroup α} {c a : α × Bool}
    (hx : x.toWord.getLast? = some (c.1, !c.2)) (hy : y.toWord.head? = some a) (hac : a ≠ c) :
    (x * y).toWord = x.toWord ++ y.toWord := by
  have hred : FreeGroup.IsReduced (x.toWord ++ y.toWord) := by
    unfold FreeGroup.IsReduced; rw [List.isChain_append]
    refine ⟨FreeGroup.isReduced_toWord, FreeGroup.isReduced_toWord, fun u hu v hv huv ↦ ?_⟩
    rw [Option.mem_def, hx, Option.some.injEq] at hu
    rw [Option.mem_def, hy, Option.some.injEq] at hv
    subst hu hv; by_contra hb; apply hac
    rcases a with ⟨a₁, b₁⟩; rcases c with ⟨c₁, b₂⟩; simp only [Prod.mk.injEq] at huv hb ⊢
    exact ⟨huv.symm, by cases b₁ <;> cases b₂ <;> simp_all⟩
  have hmk : x * y = FreeGroup.mk (x.toWord ++ y.toWord) := by
    rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord, FreeGroup.mk_toWord]
  rw [hmk, FreeGroup.toWord_mk, hred.reduce_eq]

private lemma head_and_getLast_conj_goodConjWords [Fintype α] [DecidableEq α] {w : FreeGroup α}
    (hw : w ≠ 1) {m : ℕ} {t : FreeGroup α} (ht : t ∈ FreeGroup.goodConjWords α w m)
    {a : α × Bool} (ha : t.toWord.head? = some a) :
    (t * w * t⁻¹).toWord.head? = some a ∧ (t * w * t⁻¹).toWord.getLast? = some (a.1, !a.2) := by
  have hne : t.toWord ≠ [] := fun h ↦ by simp [h] at ha
  rw [FreeGroup.toWord_conj_of_mem_goodConjWords hw ht, List.append_assoc,
    List.head?_append_of_ne_nil _ hne, ha, ← List.append_assoc,
    List.getLast?_append_of_ne_nil _ (by simpa [FreeGroup.invRev] using hne)]
  cases htw : t.toWord with
  | nil => exact (hne htw).elim
  | cons x tl =>
    rw [htw, List.head?_cons, Option.some.injEq] at ha; subst x; simp [FreeGroup.invRev]

private lemma exists_balanced_prefix_of_sphere_density [Fintype α] [DecidableEq α]
    (hα : 2 ≤ Fintype.card α) {w : FreeGroup α} {c : ℝ} (hc : 0 < c) {R j : ℕ} (hR1 : 1 ≤ R)
    (hRj : R < j) (hRc : 1 < c * ((2 * (Fintype.card α : ℝ) - 1) / 2) ^ R)
    {A : Finset (FreeGroup α)} (hA_sub : A ⊆ FreeGroup.goodConjWords α w j)
    (hA_card : c * (2 * (Fintype.card α : ℝ) - 1) ^ j ≤ (A.card : ℝ)) :
    ∃ p ∈ FreeGroup.wordBallFinset α R, p.toWord.length < j ∧
      ∃ T ⊆ FreeGroup.goodConjWords α w (j - p.toWord.length), (∀ t ∈ T, p * t ∈ A) ∧
        c * (2 * (Fintype.card α : ℝ) - 1) ^ (j - p.toWord.length) ≤ (T.card : ℝ) ∧
        ∀ a : α × Bool,
          ((T.filter fun t ↦ t.toWord.head? = some a).card : ℝ) ≤ (T.card : ℝ) / 2 := by
  set qn : ℕ := 2 * Fintype.card α - 1
  have hq_cast : (qn : ℝ) = 2 * (Fintype.card α : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  set q : ℝ := (qn : ℝ)
  have hq3 : 3 ≤ q := by
    rw [hq_cast]; linarith [show (2 : ℝ) ≤ (Fintype.card α : ℝ) by exact_mod_cast hα]
  let denseAt (r : ℕ) : Prop := ∃ p ∈ FreeGroup.wordSphereFinset α r,
    (2 : ℝ)⁻¹ ^ r * (A.card : ℝ) ≤ ((A.filter fun g ↦ p.toWord <+: g.toWord).card : ℝ)
  set Dset : Finset ℕ := (Finset.range (R + 1)).filter denseAt
  have h0_mem : 0 ∈ Dset := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos R), 1, by simp, by simp [FreeGroup.toWord_one]⟩
  have hR_not : R ∉ Dset := by
    rw [Finset.mem_filter]; rintro ⟨-, p, hpS, hp_ge⟩
    have hp_len : p.toWord.length = R := (FreeGroup.mem_wordSphereFinset_iff α).mp hpS
    have hp_ne : p ≠ 1 := fun h ↦ by simp [h] at hp_len; omega
    have hsub_sph : A.filter (fun g ↦ p.toWord <+: g.toWord) ⊆
        (FreeGroup.wordSphereFinset α (p.toWord.length + (j - R))).filter
          fun g ↦ p.toWord <+: g.toWord := fun g hg ↦ by
      rw [Finset.mem_filter] at hg ⊢
      rw [hp_len, Nat.add_sub_of_le hRj.le, FreeGroup.mem_wordSphereFinset_iff]
      exact ⟨(FreeGroup.mem_goodConjWords_iff.mp (hA_sub hg.1)).1, hg.2⟩
    have hcard_le : ((A.filter fun g ↦ p.toWord <+: g.toWord).card : ℝ) ≤ q ^ (j - R) := by
      have hn := (Finset.card_le_card hsub_sph).trans_eq
        (FreeGroup.card_wordSphereFinset_filter_prefix α hp_ne (j - R))
      dsimp only [q]; exact_mod_cast hn
    have h1 : (2 : ℝ)⁻¹ ^ R * (c * q ^ j) ≤ q ^ (j - R) :=
      (mul_le_mul_of_nonneg_left (hq_cast ▸ hA_card) (by positivity)).trans (hp_ge.trans hcard_le)
    have h2 : c * (q / 2) ^ R * q ^ j ≤ 1 * q ^ j :=
      calc c * (q / 2) ^ R * q ^ j
          = ((2 : ℝ)⁻¹ ^ R * (c * q ^ j)) * q ^ R := by rw [div_eq_mul_inv, mul_pow]; ring
        _ ≤ q ^ (j - R) * q ^ R := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 1 * q ^ j := by rw [one_mul, ← pow_add, Nat.sub_add_cancel hRj.le]
    linarith [le_of_mul_le_mul_right h2 (by positivity : 0 < q ^ j), hq_cast ▸ hRc]
  set r : ℕ := Dset.max' ⟨0, h0_mem⟩
  have hr_mem : r ∈ Dset := Finset.max'_mem Dset ⟨0, h0_mem⟩
  have hr_lt_R : r < R := lt_of_le_of_ne
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1))
    fun heq ↦ hR_not (heq ▸ hr_mem)
  have hr1_not : ¬ denseAt (r + 1) := fun hd ↦ not_lt_of_ge
    (Finset.le_max' Dset (r + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hd⟩))
    (Nat.lt_succ_self r)
  obtain ⟨p, hpS, hp_ge⟩ := (Finset.mem_filter.mp hr_mem).2
  have hp_len : p.toWord.length = r := (FreeGroup.mem_wordSphereFinset_iff α).mp hpS
  set Sp : Finset (FreeGroup α) := A.filter fun g ↦ p.toWord <+: g.toWord
  set T : Finset (FreeGroup α) := Sp.image fun g ↦ p⁻¹ * g
  have hT_card : T.card = Sp.card := Finset.card_image_of_injective _ fun _ _ h ↦ mul_left_cancel h
  have htoWord_drop {g : FreeGroup α} (hg : g ∈ Sp) :
      (p⁻¹ * g).toWord = g.toWord.drop r ∧ g.toWord = p.toWord ++ (p⁻¹ * g).toWord := by
    obtain ⟨t_w, hgt⟩ := (Finset.mem_filter.mp hg).2
    have hred_t : FreeGroup.IsReduced t_w :=
      (FreeGroup.isReduced_toWord (x := g)).infix ⟨p.toWord, [], by simp [hgt]⟩
    have hmul_g : g = p * FreeGroup.mk t_w := by
      rw [← FreeGroup.mk_toWord (x := p), FreeGroup.mul_mk, hgt, FreeGroup.mk_toWord]
    have htw : (p⁻¹ * g).toWord = t_w := by
      rw [hmul_g, inv_mul_cancel_left, FreeGroup.toWord_mk, hred_t.reduce_eq]
    refine ⟨htw.trans ?_, by rw [htw, hgt]⟩
    rw [← hgt, List.drop_append_of_le_length (by simp [hp_len]), ← hp_len, List.drop_length,
      List.nil_append]
  refine ⟨p, FreeGroup.wordSphereFinset_subset_wordBallFinset α hr_lt_R.le hpS, by omega, T,
    fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, fun a ↦ ?_⟩
  · obtain ⟨g, hgSp, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hg_len, hg_h, hg_l⟩ :=
      FreeGroup.mem_goodConjWords_iff.mp (hA_sub (Finset.mem_filter.mp hgSp).1)
    obtain ⟨htw, hsplit⟩ := htoWord_drop hgSp
    have hlen_t : (p⁻¹ * g).toWord.length = j - r := by rw [htw, List.length_drop, hg_len]
    have hlast_eq : (p⁻¹ * g).toWord.getLast? = g.toWord.getLast? := by
      rw [hsplit, List.getLast?_append_of_ne_nil _ (fun h ↦ by simp [h] at hlen_t; omega)]
    exact hp_len ▸ FreeGroup.mem_goodConjWords_iff.mpr ⟨hlen_t, hlast_eq ▸ hg_h, hlast_eq ▸ hg_l⟩
  · obtain ⟨g, hgSp, rfl⟩ := Finset.mem_image.mp ht
    rw [mul_inv_cancel_left]; exact (Finset.mem_filter.mp hgSp).1
  · rw [hp_len, hT_card, ← hq_cast]
    have h1 : c * (q / 2) ^ r * q ^ (j - r) ≤ (2 : ℝ)⁻¹ ^ r * (A.card : ℝ) :=
      calc c * (q / 2) ^ r * q ^ (j - r)
          = (2 : ℝ)⁻¹ ^ r * (c * (q ^ r * q ^ (j - r))) := by rw [div_eq_mul_inv, mul_pow]; ring
        _ = (2 : ℝ)⁻¹ ^ r * (c * q ^ j) := by
            rw [← pow_add, Nat.add_sub_of_le (hr_lt_R.le.trans hRj.le)]
        _ ≤ (2 : ℝ)⁻¹ ^ r * (A.card : ℝ) :=
            mul_le_mul_of_nonneg_left (hq_cast ▸ hA_card) (by positivity)
    have h2 : c * q ^ (j - r) ≤ c * (q / 2) ^ r * q ^ (j - r) :=
      calc c * q ^ (j - r) = c * 1 * q ^ (j - r) := by ring
        _ ≤ c * (q / 2) ^ r * q ^ (j - r) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hc.le) (by positivity)
    exact h2.trans (h1.trans hp_ge)
  · set Ta := T.filter fun t ↦ t.toWord.head? = some a
    by_cases hTa : Ta.Nonempty
    · obtain ⟨t₁, ht₁⟩ := hTa
      obtain ⟨ht₁T, ht₁_head⟩ := Finset.mem_filter.mp ht₁
      obtain ⟨g₁, hg₁Sp, rfl⟩ := Finset.mem_image.mp ht₁T
      obtain ⟨-, hsplit₁⟩ := htoWord_drop hg₁Sp
      cases htw₁ : (p⁻¹ * g₁).toWord with
      | nil => simp [htw₁] at ht₁_head
      | cons x tl =>
        rw [htw₁, List.head?_cons, Option.some.injEq] at ht₁_head; subst x
        have hred_pa : FreeGroup.IsReduced (p.toWord ++ [a]) := by
          rw [htw₁, show p.toWord ++ a :: tl = (p.toWord ++ [a]) ++ tl by simp] at hsplit₁
          exact (hsplit₁ ▸ FreeGroup.isReduced_toWord (x := g₁)).infix ⟨[], tl, by simp⟩
        set p' := FreeGroup.mk (p.toWord ++ [a])
        have hp'_word : p'.toWord = p.toWord ++ [a] := by
          rw [FreeGroup.toWord_mk, hred_pa.reduce_eq]
        have hp'_sph : p' ∈ FreeGroup.wordSphereFinset α (r + 1) := by
          rw [FreeGroup.mem_wordSphereFinset_iff, hp'_word, List.length_append,
            List.length_singleton, hp_len]
        have hp'_lt : ((A.filter fun g ↦ p'.toWord <+: g.toWord).card : ℝ) <
            (2 : ℝ)⁻¹ ^ (r + 1) * (A.card : ℝ) := by
          by_contra hge; push Not at hge; exact hr1_not ⟨p', hp'_sph, hge⟩
        have hinj_Ta : Ta.card ≤ (A.filter fun g ↦ p'.toWord <+: g.toWord).card := by
          refine Finset.card_le_card_of_injOn (fun t ↦ p * t) (fun t ht ↦ ?_)
            (fun _ _ _ _ h ↦ mul_left_cancel h)
          obtain ⟨htT, ht_head⟩ := Finset.mem_filter.mp ht
          obtain ⟨g, hgSp, rfl⟩ := Finset.mem_image.mp htT
          dsimp only; rw [mul_inv_cancel_left, Finset.mem_coe, Finset.mem_filter]
          obtain ⟨-, hsplit⟩ := htoWord_drop hgSp
          refine ⟨(Finset.mem_filter.mp hgSp).1, ?_⟩
          cases htw : (p⁻¹ * g).toWord with
          | nil => simp [htw] at ht_head
          | cons y tl' =>
            rw [htw, List.head?_cons, Option.some.injEq] at ht_head; subst y
            exact ⟨tl', by simpa [hp'_word, htw] using hsplit.symm⟩
        have hcast_le : (Ta.card : ℝ) ≤ ((A.filter fun g ↦ p'.toWord <+: g.toWord).card : ℝ) :=
          Nat.cast_le.mpr hinj_Ta
        rw [hT_card]; rw [pow_succ'] at hp'_lt; linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hTa, Finset.card_empty, Nat.cast_zero]; positivity

section SingleLetterStep

variable [Fintype α] [DecidableEq α] {H' : Subgroup (FreeGroup α)} [DecidablePred (· ∈ H')]
  {w u₀ : FreeGroup α} {a b : α × Bool} {c₁ : ℝ}

private lemma exists_prefixFree_step (hα : 2 ≤ Fintype.card α) (hw : w ≠ 1) (hu₀H : u₀ ∈ H')
    (hab : a ≠ b) (hu₀_head : u₀.toWord.head? = some b)
    (hu₀_last : u₀.toWord.getLast? = some (b.1, !b.2)) (hc₁_pos : 0 < c₁) {J₀ k m : ℕ}
    (hJ₀_bound : 2 * (k : ℝ) ≤ (c₁ / 2) * (2 * (Fintype.card α : ℝ) - 1) ^ J₀)
    {V : Finset (FreeGroup α)}
    (hV_props : ∀ v ∈ V, v ∈ H' ∧ v ≠ 1 ∧ v.toWord.head? = some a ∧
      v.toWord.getLast? = some (b.1, !b.2))
    (hV_pref : ∀ x ∈ V, ∀ y ∈ V, x.toWord <+: y.toWord → x = y)
    (hV_shad : ∀ m' > V.sup (fun v ↦ v.toWord.length) + J₀,
      (V.biUnion fun v ↦ (FreeGroup.wordSphereFinset α m').filter
        fun t ↦ v.toWord <+: t.toWord).card ≤ 2 * k * (2 * Fintype.card α - 1) ^ (m' - J₀))
    (hm_ge : V.sup (fun v ↦ v.toWord.length) + J₀ + 1 ≤ m)
    (hm_card : c₁ * (2 * (Fintype.card α : ℝ) - 1) ^ m ≤
      (((FreeGroup.goodConjWords α w m).filter
        fun t ↦ t * w * t⁻¹ ∈ H' ∧ t.toWord.head? = some a).card : ℝ)) :
    ∃ W : Finset (FreeGroup α), Disjoint V W ∧
      (∀ v ∈ V ∪ W, v ∈ H' ∧ v ≠ 1 ∧ v.toWord.head? = some a ∧
        v.toWord.getLast? = some (b.1, !b.2)) ∧
      (∀ x ∈ V ∪ W, ∀ y ∈ V ∪ W, x.toWord <+: y.toWord → x = y) ∧
      (∀ m' > (V ∪ W).sup (fun v ↦ v.toWord.length) + J₀,
        ((V ∪ W).biUnion fun v ↦ (FreeGroup.wordSphereFinset α m').filter
          fun t ↦ v.toWord <+: t.toWord).card ≤
          2 * (k + 1) * (2 * Fintype.card α - 1) ^ (m' - J₀)) ∧
      (c₁ / 2) * (2 * (Fintype.card α : ℝ) - 1) ^
          (-((w.toWord.length + u₀.toWord.length : ℕ) : ℝ) / 2) ≤
        ∑ x ∈ W, (2 * (Fintype.card α : ℝ) - 1) ^ (-(x.toWord.length : ℝ) / 2) := by
  set d : ℕ := Fintype.card α; set qn : ℕ := 2 * d - 1
  have hq_cast : (qn : ℝ) = 2 * (Fintype.card α : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  set q : ℝ := 2 * (Fintype.card α : ℝ) - 1
  have hq_pos : 0 < q := by linarith [show (2 : ℝ) ≤ (Fintype.card α : ℝ) by exact_mod_cast hα]
  set K : ℕ := w.toWord.length + u₀.toWord.length
  set Lk : ℕ := V.sup fun v ↦ v.toWord.length
  have hv_word {t : FreeGroup α} (ht_g : t ∈ FreeGroup.goodConjWords α w m)
      (hta : t.toWord.head? = some a) :
      ((t * w * t⁻¹) * u₀).toWord = t.toWord ++ w.toWord ++ FreeGroup.invRev t.toWord ++ u₀.toWord ∧
        ((t * w * t⁻¹) * u₀).toWord.length = 2 * m + K ∧
        ((t * w * t⁻¹) * u₀).toWord.head? = some a ∧
        ((t * w * t⁻¹) * u₀).toWord.getLast? = some (b.1, !b.2) := by
    obtain ⟨hc_head, hc_last⟩ := head_and_getLast_conj_goodConjWords hw ht_g hta
    have hmul_u := toWord_mul_of_last_head hc_last hu₀_head hab.symm
    have htw : ((t * w * t⁻¹) * u₀).toWord =
        t.toWord ++ w.toWord ++ FreeGroup.invRev t.toWord ++ u₀.toWord := by
      rw [hmul_u, FreeGroup.toWord_conj_of_mem_goodConjWords hw ht_g]
    refine ⟨htw, ?_, by rw [hmul_u, List.head?_append_of_ne_nil _ (fun h ↦ by simp [h] at hc_head),
      hc_head], by rw [hmul_u, List.getLast?_append_of_ne_nil _ (fun h ↦ by simp [h] at hu₀_last),
      hu₀_last]⟩
    rw [htw, List.length_append, List.length_append, List.length_append,
      FreeGroup.invRev_length, (FreeGroup.mem_goodConjWords_iff.mp ht_g).1]; omega
  set Bm : Finset (FreeGroup α) := (FreeGroup.goodConjWords α w m).filter
    fun t ↦ t * w * t⁻¹ ∈ H' ∧ t.toWord.head? = some a
  change c₁ * q ^ m ≤ (Bm.card : ℝ) at hm_card
  set Bad : Finset (FreeGroup α) :=
    V.biUnion fun v ↦ (FreeGroup.wordSphereFinset α m).filter fun t ↦ v.toWord <+: t.toWord
  set Good : Finset (FreeGroup α) := Bm \ Bad
  have hGood_card : (c₁ / 2) * q ^ m ≤ (Good.card : ℝ) := by
    have hBm_sub : Bm ⊆ Good ∪ Bad := fun x hx ↦ by
      rw [Finset.mem_union, Finset.mem_sdiff]
      exact if hxB : x ∈ Bad then Or.inr hxB else Or.inl ⟨hx, hxB⟩
    have h1_r : (Bm.card : ℝ) ≤ (Good.card : ℝ) + (Bad.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hBm_sub).trans (Finset.card_union_le Good Bad)
    have hBad_r : (Bad.card : ℝ) ≤ (2 * (k : ℝ)) * q ^ (m - J₀) :=
      (Nat.cast_le.mpr (hV_shad m (by omega))).trans_eq (by push_cast; rw [hq_cast])
    have hBad_le : (2 * (k : ℝ)) * q ^ (m - J₀) ≤ (c₁ / 2) * q ^ m :=
      calc (2 * (k : ℝ)) * q ^ (m - J₀)
          ≤ ((c₁ / 2) * q ^ J₀) * q ^ (m - J₀) :=
            mul_le_mul_of_nonneg_right hJ₀_bound (by positivity)
        _ = (c₁ / 2) * q ^ m := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
    linarith
  let φ (t : FreeGroup α) : FreeGroup α := (t * w * t⁻¹) * u₀
  have hφ_inj : Set.InjOn φ Good := fun t₁ ht₁ t₂ ht₂ h ↦ by
    have hc : t₁ * w * t₁⁻¹ = t₂ * w * t₂⁻¹ := mul_right_cancel h
    have htake {t : FreeGroup α} (htg : t ∈ FreeGroup.goodConjWords α w m) :
        (t * w * t⁻¹).toWord.take m = t.toWord := by
      have hlen := (FreeGroup.mem_goodConjWords_iff.mp htg).1
      rw [FreeGroup.toWord_conj_of_mem_goodConjWords hw htg, List.append_assoc,
        List.take_append_of_le_length hlen.ge, List.take_of_length_le hlen.le]
    exact FreeGroup.toWord_injective
      ((htake (Finset.mem_filter.mp (Finset.sdiff_subset ht₁)).1).symm.trans
        ((congrArg (List.take m ∘ FreeGroup.toWord) hc).trans
          (htake (Finset.mem_filter.mp (Finset.sdiff_subset ht₂)).1)))
  set W : Finset (FreeGroup α) := Good.image φ
  have hW_props {x : FreeGroup α} (hx : x ∈ W) :
      x ∈ H' ∧ x.toWord.length = 2 * m + K ∧ x.toWord.head? = some a ∧
        x.toWord.getLast? = some (b.1, !b.2) := by
    obtain ⟨t, htG, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ht_g, ht_H', hta⟩ := Finset.mem_filter.mp (Finset.sdiff_subset htG)
    obtain ⟨-, hlen, hhd, hlst⟩ := hv_word ht_g hta
    exact ⟨H'.mul_mem ht_H' hu₀H, hlen, hhd, hlst⟩
  have hdisj : Disjoint V W := Finset.disjoint_left.mpr fun v hvV hvW ↦ by
    have hv_le : v.toWord.length ≤ Lk :=
      Finset.le_sup (f := fun z : FreeGroup α ↦ z.toWord.length) hvV
    have hv_eq := (hW_props hvW).2.1
    have : 0 < w.toWord.length := List.length_pos_of_ne_nil (by simpa using hw); omega
  refine ⟨W, hdisj, fun v hv ↦ ?_, fun x hx y hy hxy ↦ ?_, fun m' hm' ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp hv with hvV | hvW
    · exact hV_props v hvV
    · obtain ⟨hH', hlen, hhd, hlst⟩ := hW_props hvW
      exact ⟨hH', fun h1 ↦ by simp [h1] at hlen; omega, hhd, hlst⟩
  · rcases Finset.mem_union.mp hx with hxV | hxW <;>
      rcases Finset.mem_union.mp hy with hyV | hyW
    · exact hV_pref x hxV y hyV hxy
    · exfalso
      obtain ⟨t, htG, rfl⟩ := Finset.mem_image.mp hyW
      obtain ⟨htGood, htNotBad⟩ := Finset.mem_sdiff.mp htG
      obtain ⟨ht_g, -, hta⟩ := Finset.mem_filter.mp htGood
      obtain ⟨htw, -, -, -⟩ := hv_word ht_g hta
      have ht_len : t.toWord.length = m := (FreeGroup.mem_goodConjWords_iff.mp ht_g).1
      have hx_le : x.toWord.length ≤ t.toWord.length :=
        (Finset.le_sup (f := fun z : FreeGroup α ↦ z.toWord.length) hxV).trans (by omega)
      obtain ⟨rest, hrest⟩ := hxy
      have htake_eq := congrArg (List.take x.toWord.length) hrest
      rw [List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl, htw,
        List.append_assoc, List.append_assoc, List.take_append_of_le_length hx_le] at htake_eq
      exact htNotBad (Finset.mem_biUnion.mpr ⟨x, hxV, Finset.mem_filter.mpr
        ⟨(FreeGroup.mem_wordSphereFinset_iff α).mpr ht_len, htake_eq ▸ List.take_prefix _ _⟩⟩)
    · exfalso
      have hx_len := (hW_props hxW).2.1
      have hy_le : y.toWord.length ≤ Lk :=
        Finset.le_sup (f := fun z : FreeGroup α ↦ z.toWord.length) hyV
      have hle := hxy.length_le; omega
    · obtain ⟨tl, htl⟩ := hxy
      have htl_nil : tl = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length htl
        rw [List.length_append, (hW_props hxW).2.1, (hW_props hyW).2.1] at this; omega)
      subst htl_nil; rw [List.append_nil] at htl; exact FreeGroup.toWord_injective htl
  · obtain ⟨t_ex, ht_ex⟩ := Finset.card_pos.mp
      (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hGood_card))
    have hsup_W : 2 * m + K ≤ (V ∪ W).sup (fun v ↦ v.toWord.length) :=
      (hW_props (Finset.mem_image_of_mem _ ht_ex)).2.1 ▸
        Finset.le_sup (f := fun z : FreeGroup α ↦ z.toWord.length)
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht_ex))
    have hsup_V : Lk ≤ (V ∪ W).sup (fun v ↦ v.toWord.length) :=
      Finset.sup_mono Finset.subset_union_left
    rw [Finset.union_biUnion]
    have h1 := hV_shad m' (by omega)
    have h2 : (W.biUnion fun x ↦ (FreeGroup.wordSphereFinset α m').filter
        fun t ↦ x.toWord <+: t.toWord).card ≤ 2 * qn ^ (m' - J₀) := by
      refine Finset.card_biUnion_le.trans ?_
      have hterm (x : FreeGroup α) (hx : x ∈ W) :
          ((FreeGroup.wordSphereFinset α m').filter fun t ↦ x.toWord <+: t.toWord).card =
            qn ^ (m' - (2 * m + K)) := by
        have hx_len := (hW_props hx).2.1
        have hm'_eq : m' = x.toWord.length + (m' - (2 * m + K)) := by omega
        conv_lhs => rw [hm'_eq]
        exact FreeGroup.card_wordSphereFinset_filter_prefix α
          (fun h1 ↦ by simp [h1] at hx_len; omega) (m' - (2 * m + K))
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
      have hBm_sub : Bm ⊆ FreeGroup.wordSphereFinset α m := (Finset.filter_subset _ _).trans
        (by rw [FreeGroup.goodConjWords_def]; exact Finset.filter_subset _ _)
      have hW_le : W.card ≤ 2 * qn ^ m := (Finset.card_image_le.trans
        ((Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_le_card hBm_sub))).trans (by
          conv_lhs => rw [show m = (m - 1) + 1 by omega]
          rw [FreeGroup.card_wordSphereFinset_succ]
          calc 2 * d * qn ^ (m - 1)
              ≤ (2 * qn) * qn ^ (m - 1) := Nat.mul_le_mul_right _ (by omega)
            _ = 2 * qn ^ m := by rw [mul_assoc, ← pow_succ', show m - 1 + 1 = m by omega])
      calc W.card * qn ^ (m' - (2 * m + K))
          ≤ (2 * qn ^ m) * qn ^ (m' - (2 * m + K)) := Nat.mul_le_mul_right _ hW_le
        _ = 2 * qn ^ (m + (m' - (2 * m + K))) := by rw [mul_assoc, ← pow_add]
        _ ≤ 2 * qn ^ (m' - J₀) :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by omega))
    exact (Finset.card_union_le _ _).trans ((Nat.add_le_add h1 h2).trans_eq (by ring))
  · have hcongr : ∑ x ∈ W, q ^ (-(x.toWord.length : ℝ) / 2) =
        (Good.card : ℝ) * (q ^ (-(m : ℝ)) * q ^ (-(K : ℝ) / 2)) := by
      rw [Finset.sum_congr rfl fun x hx ↦ by
        rw [(hW_props hx).2.1, show -(((2 * m + K : ℕ) : ℝ)) / 2 = -(m : ℝ) + -(K : ℝ) / 2 by
          push_cast; ring, Real.rpow_add hq_pos],
        Finset.sum_const, nsmul_eq_mul, Finset.card_image_of_injOn hφ_inj]
    have hqm : q ^ m * q ^ (-(m : ℝ)) = 1 := by
      rw [← Real.rpow_natCast q m, ← Real.rpow_add hq_pos, add_neg_cancel, Real.rpow_zero]
    rw [hcongr]
    calc (c₁ / 2) * q ^ (-(K : ℝ) / 2)
        = (c₁ / 2) * ((q ^ m * q ^ (-(m : ℝ))) * q ^ (-(K : ℝ) / 2)) := by rw [hqm, one_mul]
      _ = ((c₁ / 2) * q ^ m) * (q ^ (-(m : ℝ)) * q ^ (-(K : ℝ) / 2)) := by ring
      _ ≤ (Good.card : ℝ) * (q ^ (-(m : ℝ)) * q ^ (-(K : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hGood_card
            (mul_nonneg (Real.rpow_nonneg hq_pos.le _) (Real.rpow_nonneg hq_pos.le _))

private lemma half_log_lt_of_single_letter_goodConj (hα : 2 ≤ Fintype.card α) (hw : w ≠ 1)
    (hu₀H : u₀ ∈ H') (hab : a ≠ b) (hu₀_head : u₀.toWord.head? = some b)
    (hu₀_last : u₀.toWord.getLast? = some (b.1, !b.2)) (hc₁_pos : 0 < c₁)
    (ha_freq : ∃ᶠ m : ℕ in atTop, 1 ≤ m ∧
      c₁ * (2 * (Fintype.card α : ℝ) - 1) ^ m ≤
        (((FreeGroup.goodConjWords α w m).filter
          fun t ↦ t * w * t⁻¹ ∈ H' ∧ t.toWord.head? = some a).card : ℝ)) :
    (1 / 2 : ℝ) * Real.log (2 * (Fintype.card α : ℝ) - 1) < H'.criticalExponent := by
  set qn : ℕ := 2 * Fintype.card α - 1
  set q : ℝ := 2 * (Fintype.card α : ℝ) - 1
  have hq3 : 3 ≤ q := by linarith [show (2 : ℝ) ≤ (Fintype.card α : ℝ) by exact_mod_cast hα]
  set δ_step : ℝ := (c₁ / 2) * q ^ (-((w.toWord.length + u₀.toWord.length : ℕ) : ℝ) / 2)
  have hδ_pos : 0 < δ_step := mul_pos (half_pos hc₁_pos) (Real.rpow_pos_of_pos (by linarith) _)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ_step)
  have hN_gt : 1 < (N : ℝ) * δ_step := (div_lt_iff₀ hδ_pos).mp hN
  obtain ⟨J₁, hJ₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < q)).eventually_gt_atTop
      (2 * (N : ℝ) / (c₁ / 2)))
  set J₀ : ℕ := max J₁ 1
  have hJ₀_bound : 2 * (N : ℝ) ≤ (c₁ / 2) * q ^ J₀ := by
    linarith [(div_lt_iff₀ (half_pos hc₁_pos)).mp (hJ₁ J₀ (le_max_left J₁ 1))]
  have hind : ∀ k ≤ N, ∃ V : Finset (FreeGroup α),
      (∀ v ∈ V, v ∈ H' ∧ v ≠ 1 ∧ v.toWord.head? = some a ∧
        v.toWord.getLast? = some (b.1, !b.2)) ∧
      (∀ x ∈ V, ∀ y ∈ V, x.toWord <+: y.toWord → x = y) ∧
      (∀ m' > V.sup (fun v ↦ v.toWord.length) + J₀,
        (V.biUnion fun v ↦ (FreeGroup.wordSphereFinset α m').filter
          fun t ↦ v.toWord <+: t.toWord).card ≤ 2 * k * qn ^ (m' - J₀)) ∧
      (k : ℝ) * δ_step ≤ ∑ v ∈ V, q ^ (-(v.toWord.length : ℝ) / 2) := by
    intro k hkN; induction k with
    | zero => exact ⟨∅, by simp, by simp, fun _ _ ↦ by simp, by simp⟩
    | succ k ih =>
      obtain ⟨V, hV_props, hV_pref, hV_shad, hV_sum⟩ := ih (by omega)
      obtain ⟨m, hm_ge, -, hm_card⟩ :=
        (Filter.frequently_atTop.mp ha_freq) (V.sup (fun v ↦ v.toWord.length) + J₀ + 1)
      have hk_bound : 2 * (k : ℝ) ≤ (c₁ / 2) * q ^ J₀ :=
        (by linarith [show (k : ℝ) ≤ (N : ℝ) from Nat.cast_le.mpr (by omega)] :
          2 * (k : ℝ) ≤ 2 * (N : ℝ)).trans hJ₀_bound
      obtain ⟨W, hdisj, hVW_props, hVW_pref, hVW_shad, hW_sum⟩ :=
        exists_prefixFree_step hα hw hu₀H hab hu₀_head hu₀_last hc₁_pos hk_bound hV_props
          hV_pref hV_shad hm_ge hm_card
      refine ⟨V ∪ W, hVW_props, hVW_pref, hVW_shad, ?_⟩
      rw [Finset.sum_union hdisj]
      change δ_step ≤ ∑ x ∈ W, q ^ (-(x.toWord.length : ℝ) / 2) at hW_sum
      have hk_cast : ((k + 1 : ℕ) : ℝ) * δ_step = (k : ℝ) * δ_step + δ_step := by push_cast; ring
      linarith
  obtain ⟨V, hV_props, hV_pref, -, hV_sum⟩ := hind N le_rfl
  exact half_log_lt_criticalExponent_of_prefixFree hα H'
    (fun v hv ↦ (hV_props v hv).1) (fun v hv ↦ (hV_props v hv).2.1)
    (fun u hu v hv ↦ toWord_mul_of_last_head (hV_props u hu).2.2.2 (hV_props v hv).2.2.1 hab)
    hV_pref (lt_of_lt_of_le hN_gt hV_sum)

end SingleLetterStep

/-- **Deterministic Good-Conjugate Density Lower Bound on Critical Exponent** (Gekhtman–Levit):
if `2 ≤ Fintype.card α`, `w ≠ 1`, `0 < c`, and along infinitely many sphere radii `j`, at least
`c * (2 * card α - 1) ^ j` elements `g ∈ goodConjWords α w j` satisfy `g * w * g⁻¹ ∈ H`, then
`(1 / 2) * Real.log (2 * Fintype.card α - 1) < H.criticalExponent`. -/
theorem exists_half_log_lt_criticalExponent_of_goodConj_density [Fintype α]
    (hα : 2 ≤ Fintype.card α) (H : Subgroup (FreeGroup α)) {w : FreeGroup α} (hw : w ≠ 1)
    {c : ℝ} (hc : 0 < c)
    (hfreq : ∃ᶠ j : ℕ in Filter.atTop,
      c * (2 * (Fintype.card α : ℝ) - 1) ^ j ≤
        (Nat.card {g : FreeGroup α | g ∈ FreeGroup.goodConjWords α w j ∧ g * w * g⁻¹ ∈ H} : ℝ)) :
    (1 / 2 : ℝ) * Real.log (2 * (Fintype.card α : ℝ) - 1) < H.criticalExponent := by
  classical
  set d : ℕ := Fintype.card α; set q : ℝ := 2 * (Fintype.card α : ℝ) - 1
  have hq3 : 3 ≤ q := by linarith [show (2 : ℝ) ≤ (Fintype.card α : ℝ) by exact_mod_cast hα]
  obtain ⟨R₀, hR₀⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by linarith : 1 < q / 2)).eventually_gt_atTop (1 / c)).exists
  set R : ℕ := max R₀ 1
  have hRc : 1 < c * (q / 2) ^ R := (div_lt_iff₀' hc).mp
    (lt_of_lt_of_le hR₀ (pow_le_pow_right₀ (by linarith) (le_max_left R₀ 1)))
  have hncard (j : ℕ) :
      Nat.card {g : FreeGroup α | g ∈ FreeGroup.goodConjWords α w j ∧ g * w * g⁻¹ ∈ H} =
        ((FreeGroup.goodConjWords α w j).filter fun g ↦ g * w * g⁻¹ ∈ H).card := by
    rw [show ({g : FreeGroup α | g ∈ FreeGroup.goodConjWords α w j ∧ g * w * g⁻¹ ∈ H} : Set _) =
        (((FreeGroup.goodConjWords α w j).filter fun g ↦ g * w * g⁻¹ ∈ H : Finset _) : Set _) from
      by ext g; simp, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hfreq_p : ∃ᶠ j : ℕ in atTop, ∃ p ∈ FreeGroup.wordBallFinset α R, p.toWord.length < j ∧
      ∃ T ⊆ FreeGroup.goodConjWords α w (j - p.toWord.length),
        (∀ t ∈ T, (p * t) * w * (p * t)⁻¹ ∈ H) ∧ c * q ^ (j - p.toWord.length) ≤ (T.card : ℝ) ∧
        ∀ a : α × Bool,
          ((T.filter fun t ↦ t.toWord.head? = some a).card : ℝ) ≤ (T.card : ℝ) / 2 := by
    refine (hfreq.and_eventually (eventually_gt_atTop R)).mono fun j ⟨hj_card, hRj⟩ ↦ ?_
    obtain ⟨p, hpB, hpj, T, hT_sub, hT_mem, hT_card, hT_bal⟩ :=
      exists_balanced_prefix_of_sphere_density hα hc (le_max_right R₀ 1) hRj hRc
        (Finset.filter_subset _ _) (hncard j ▸ hj_card)
    exact ⟨p, hpB, hpj, T, hT_sub, fun t ht ↦ (Finset.mem_filter.mp (hT_mem t ht)).2,
      hT_card, hT_bal⟩
  obtain ⟨p, -, hp_freq⟩ := frequently_finset_exists hfreq_p
  set r := p.toWord.length; set H' : Subgroup (FreeGroup α) := MulAut.conj p⁻¹ • H
  rw [← criticalExponent_conj p⁻¹ H]
  have hH'_bal : ∀ M₀ : ℕ, ∃ m ≥ max M₀ 1,
      ∃ T ⊆ (FreeGroup.goodConjWords α w m).filter (fun t ↦ t * w * t⁻¹ ∈ H'),
        c * q ^ m ≤ (T.card : ℝ) ∧ ∀ a : α × Bool,
          ((T.filter fun t ↦ t.toWord.head? = some a).card : ℝ) ≤ (T.card : ℝ) / 2 := fun M₀ ↦ by
    obtain ⟨j, hjM, hpj, T, hT_sub, hT_mem, hT_card, hT_bal⟩ :=
      (Filter.frequently_atTop.mp hp_freq) (max M₀ 1 + r)
    refine ⟨j - r, by omega, T, fun t ht ↦ Finset.mem_filter.mpr ⟨hT_sub ht, ?_⟩, hT_card, hT_bal⟩
    exact ⟨(p * t) * w * (p * t)⁻¹, hT_mem t ht, by simp [mul_assoc]⟩
  obtain ⟨m₀, hm₀1, T₀, hT₀_sub, hT₀_card, -⟩ := hH'_bal 1
  obtain ⟨t₀, ht₀T₀⟩ := Finset.card_pos.mp
    (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hT₀_card))
  obtain ⟨ht₀_good, ht₀_H'⟩ := Finset.mem_filter.mp (hT₀_sub ht₀T₀)
  have ht₀_len : t₀.toWord.length = m₀ := (FreeGroup.mem_goodConjWords_iff.mp ht₀_good).1
  have ht₀_ne_nil : t₀.toWord ≠ [] := fun h ↦ by simp [h] at ht₀_len; omega
  set b : α × Bool := t₀.toWord.head ht₀_ne_nil
  obtain ⟨hu₀_head, hu₀_last⟩ :=
    head_and_getLast_conj_goodConjWords hw ht₀_good (List.head?_eq_some_head ht₀_ne_nil)
  set c₁ : ℝ := c / (8 * (d : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc₁_pos : 0 < c₁ := by positivity
  have hfreq_ab : ∃ᶠ m : ℕ in atTop, ∃ a ∈ (Finset.univ : Finset (α × Bool)).erase b, 1 ≤ m ∧
      c₁ * q ^ m ≤ (((FreeGroup.goodConjWords α w m).filter
        fun t ↦ t * w * t⁻¹ ∈ H' ∧ t.toWord.head? = some a).card : ℝ) := by
    rw [Filter.frequently_atTop]; intro M₀
    obtain ⟨m, hm, T, hT_sub, hT_card, hT_bal⟩ := hH'_bal M₀
    refine ⟨m, le_trans (le_max_left M₀ 1) hm, ?_⟩
    set Tb := T.filter fun t ↦ t.toWord.head? = some b
    have hpart : (T \ Tb) = ((Finset.univ : Finset (α × Bool)).erase b).biUnion
        fun a ↦ T.filter fun t ↦ t.toWord.head? = some a := by
      ext t; simp only [Finset.mem_sdiff, Tb, Finset.mem_filter, not_and, Finset.mem_biUnion,
        Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨fun ⟨htT, hnb⟩ ↦ ?_,
        fun ⟨a, hab, htT, hta⟩ ↦ ⟨htT, fun _ hb' ↦ hab (Option.some.inj (hta.symm.trans hb'))⟩⟩
      have hlen_t := (FreeGroup.mem_goodConjWords_iff.mp (Finset.mem_filter.mp (hT_sub htT)).1).1
      cases htw : t.toWord with
      | nil => simp [htw] at hlen_t; omega
      | cons a tl => exact ⟨a, fun hab ↦ hnb htT (by rw [htw]; simp [hab]), htT, by simp⟩
    have hsdiff_card : (T.card : ℝ) / 2 ≤ ((T \ Tb).card : ℝ) := by
      have h1 : ((T \ Tb).card : ℝ) + (Tb.card : ℝ) = (T.card : ℝ) := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ T : Tb ⊆ T)
      linarith [hT_bal b]
    have hsum_ge : (c / 2) * q ^ m ≤ ∑ a ∈ (Finset.univ : Finset (α × Bool)).erase b,
        ((T.filter fun t ↦ t.toWord.head? = some a).card : ℝ) := by
      have hbi : ((T \ Tb).card : ℝ) ≤ ∑ a ∈ (Finset.univ : Finset (α × Bool)).erase b,
          ((T.filter fun t ↦ t.toWord.head? = some a).card : ℝ) := by
        rw [hpart]; exact_mod_cast Finset.card_biUnion_le
      linarith
    have herase_le : (((Finset.univ : Finset (α × Bool)).erase b).card : ℝ) ≤ 2 * (d : ℝ) := by
      exact_mod_cast Finset.card_erase_le.trans_eq
        (by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm])
    have hex_a : ∃ a ∈ (Finset.univ : Finset (α × Bool)).erase b,
        c₁ * q ^ m ≤ ((T.filter fun t ↦ t.toWord.head? = some a).card : ℝ) := by
      by_contra hno; push Not at hno
      have hlt : ∑ a ∈ (Finset.univ : Finset (α × Bool)).erase b,
          ((T.filter fun t ↦ t.toWord.head? = some a).card : ℝ) ≤
          (((Finset.univ : Finset (α × Bool)).erase b).card : ℝ) * (c₁ * q ^ m) := by
        simpa using Finset.sum_le_sum fun a ha ↦ (hno a ha).le
      have hprod := mul_le_mul_of_nonneg_right herase_le (by positivity : 0 ≤ c₁ * q ^ m)
      have hval : (2 * (d : ℝ)) * (c₁ * q ^ m) = (c / 4) * q ^ m := by
        dsimp [c₁]; field_simp [hd_pos.ne']; ring
      linarith [show 0 < c * q ^ m by positivity]
    obtain ⟨a, ha_mem, ha_ge⟩ := hex_a
    refine ⟨a, ha_mem, le_trans (le_max_right M₀ 1) hm,
      ha_ge.trans (Nat.cast_le.mpr (Finset.card_le_card fun t ht ↦ ?_))⟩
    obtain ⟨htT, hta⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht_g, ht_H'⟩ := Finset.mem_filter.mp (hT_sub htT)
    exact Finset.mem_filter.mpr ⟨ht_g, ht_H', hta⟩
  obtain ⟨a, ha_erase, ha_freq⟩ := frequently_finset_exists hfreq_ab
  exact half_log_lt_of_single_letter_goodConj hα hw ht₀_H'
    (Finset.mem_erase.mp ha_erase).1 hu₀_head hu₀_last hc₁_pos ha_freq

end PrefixFreeAndGoodConj

/-! ### 4. `[Nontrivial]` critical-exponent witnesses on `FreeGroup (Fin 2)` -/
section Witnesses

/-- On `[Nontrivial]` `FreeGroup (Fin 2)`, the trivial subgroup `⊥` has critical exponent `0`. -/
theorem criticalExponent_bot_fin_two :
    (⊥ : Subgroup (FreeGroup (Fin 2))).criticalExponent = 0 := criticalExponent_bot

/-- On `[Nontrivial]` `FreeGroup (Fin 2)`, the ambient group `⊤` has critical exponent
`Real.log 3`. -/
@[simp]
theorem criticalExponent_top_fin_two :
    (⊤ : Subgroup (FreeGroup (Fin 2))).criticalExponent = Real.log 3 := by
  rw [criticalExponent_top (by decide)]; norm_num

private lemma freeGroupParityHom_mk_singleton (p : Fin 2 × Bool) :
    freeGroupParityHom (FreeGroup.mk [p]) = Multiplicative.ofAdd (1 : ZMod 2) := by
  rcases p with ⟨i, _ | _⟩
  · rw [show FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ from
      (FreeGroup.inv_mk_singleton (i, true)).symm, map_inv, freeGroupParityHom_of, ← ofAdd_neg]; rfl
  · exact freeGroupParityHom_of i

private lemma freeGroupParityHom_mk_list :
    ∀ l : List (Fin 2 × Bool),
      freeGroupParityHom (FreeGroup.mk l) = Multiplicative.ofAdd (l.length : ZMod 2)
  | [] => by simp [← FreeGroup.one_eq_mk]
  | p :: l => by
    rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul, freeGroupParityHom_mk_singleton,
      freeGroupParityHom_mk_list l, ← ofAdd_add]; simp [add_comm]

/-- On `[Nontrivial]` `FreeGroup (Fin 2)`, the proper nontrivial index-`2` parity subgroup
`freeGroupParitySubgroup` has full critical exponent `Real.log 3`. -/
@[simp]
theorem criticalExponent_freeGroupParitySubgroup :
    freeGroupParitySubgroup.criticalExponent = Real.log 3 := by
  classical
  refine le_antisymm ((criticalExponent_mono (le_top : freeGroupParitySubgroup ≤ ⊤)).trans_eq
    criticalExponent_top_fin_two) ?_
  by_contra hlt; push Not at hlt; obtain ⟨δ, hHδ, hδ3⟩ := exists_between hlt
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Filter.eventually_lt_of_limsup_lt hHδ freeGroupParitySubgroup.isBoundedUnder_log_ballCard_div)
  set m : ℕ := max N 1
  have hsub : FreeGroup.wordSphereFinset (Fin 2) (2 * m) ⊆
      (FreeGroup.wordBallFinset (Fin 2) (2 * m)).filter (· ∈ freeGroupParitySubgroup) :=
    fun g hg ↦ Finset.mem_filter.mpr
      ⟨FreeGroup.wordSphereFinset_subset_wordBallFinset (Fin 2) le_rfl hg, by
        rw [mem_freeGroupParitySubgroup_iff, ← FreeGroup.mk_toWord (x := g),
          freeGroupParityHom_mk_list, (FreeGroup.mem_wordSphereFinset_iff (Fin 2)).mp hg,
          Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, ofAdd_zero]⟩
  have hge_nat : 3 ^ (2 * m) ≤ freeGroupParitySubgroup.ballCard (2 * m) := by
    rw [ballCard_eq_card_filter]; have h1 := Finset.card_le_card hsub
    rw [show FreeGroup.wordSphereFinset (Fin 2) (2 * m) =
      FreeGroup.wordSphereFinset (Fin 2) ((2 * m - 1) + 1) by congr 1; omega,
      FreeGroup.card_wordSphereFinset_succ, Fintype.card_fin] at h1
    refine (?_ : 3 ^ (2 * m) ≤ 2 * 2 * 3 ^ (2 * m - 1)).trans h1
    conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ']
    exact Nat.mul_le_mul_right _ (by decide)
  have hlog_ge : Real.log 3 ≤
      Real.log (freeGroupParitySubgroup.ballCard (2 * m) : ℝ) / ((2 * m : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity), mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hge_nat)
  linarith [hN (2 * m) (by omega)]

/-- `[Nontrivial]` critical-exponent separation witness on `FreeGroup (Fin 2)`: `⊥` lies strictly
below the `(1 / 2) * Real.log 3` threshold whereas the proper nontrivial subgroup
`freeGroupParitySubgroup` lies strictly above `(1 / 2) * Real.log 3`. -/
theorem exists_nontrivial_criticalExponent_dichotomy :
    ∃ (H₀ H₁ : Subgroup (FreeGroup (Fin 2))),
      Nontrivial (FreeGroup (Fin 2)) ∧ H₁ ≠ ⊥ ∧ H₁ ≠ ⊤ ∧
        H₀.criticalExponent < (1 / 2 : ℝ) * Real.log 3 ∧
        (1 / 2 : ℝ) * Real.log 3 < H₁.criticalExponent := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  exact ⟨⊥, freeGroupParitySubgroup, ⟨FreeGroup.of 0, 1, FreeGroup.of_ne_one 0⟩,
    freeGroupParitySubgroup_ne_bot_and_ne_top.1, freeGroupParitySubgroup_ne_bot_and_ne_top.2,
    by rw [criticalExponent_bot_fin_two]; linarith,
    by rw [criticalExponent_freeGroupParitySubgroup]; linarith⟩
end Witnesses
end Subgroup
