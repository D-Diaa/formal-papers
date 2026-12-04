module

public import PaperLib.GroupTheory.Amenable.CoSpectralRadius
public import PaperLib.GroupTheory.FreeGroup.Cogrowth

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# The Cohen–Grigorchuk Cogrowth Formula and Schreier Co-Spectral Radius in Free Groups

This module establishes the tree-walk generating function identity, the Cohen–Grigorchuk cogrowth
formula for both standard random-walk return probabilities `Subgroup.stdReturnProb` and the
operator-norm Schreier co-spectral radius `Subgroup.coSpectralRadius`, and strict-regime
injectivity of the cogrowth formula in finitely generated free groups `FreeGroup α`
(`2 ≤ Fintype.card α`).

## Main declarations

- `Subgroup.stdReturnCount`, `Subgroup.stdReturnProb`,
  `Subgroup.stdReturnProb_eq_schreierReturnProb`, `Subgroup.tendsto_stdReturnProb_two_mul_rpow`:
  standard random-walk return counts and probabilities, identification with
  `Subgroup.schreierReturnProb`, and convergence of $2n$-th roots to `Subgroup.coSpectralRadius`.
- `Subgroup.tsum_stdReturnCount_mul_pow`, `Subgroup.cohen_grigorchuk_returnProb_of_le`,
  `Subgroup.cohen_grigorchuk_returnProb_of_lt`, `Subgroup.cohen_grigorchuk_returnProb`,
  `Subgroup.criticalExponent_eq_of_returnProb_eq`: tree-walk generating function identity,
  Cohen–Grigorchuk return-probability formula, and strict-regime critical-exponent equality.
- `Subgroup.cohen_grigorchuk_coSpectralRadius_of_le`,
  `Subgroup.cohen_grigorchuk_coSpectralRadius_of_lt`,
  `Subgroup.cohen_grigorchuk_coSpectralRadius`,
  `Subgroup.criticalExponent_eq_of_coSpectralRadius_eq`: Cohen–Grigorchuk formula directly on
  `H.coSpectralRadius (FreeGroup.stdSymmGenSet α)` and strict-regime critical-exponent equality
  from equal co-spectral radii.
- `Subgroup.coSpectralRadius_bot_stdSymmGenSet`,
  `Subgroup.coSpectralRadius_bot_stdSymmGenSet_fin_two`,
  `Subgroup.exists_nontrivial_coSpectralRadius_cogrowth_dichotomy`: Kesten–Grigorchuk trivial
  subgroup value and `[Nontrivial]` witnesses on `FreeGroup (Fin 2)`.
-/

public section

open Filter Finset Function MeasureTheory
open scoped ENNReal InnerProductSpace Pointwise Topology

namespace Subgroup

/-! ### 1. Standard return counts, return probabilities, and bridge to `schreierReturnProb` -/

section ReturnProbAndBridge

variable {α : Type*}

/-- Number of length-`n` words over `FreeGroup.stdSymmGenSet α` whose product lies in `H`. -/
noncomputable def stdReturnCount [Fintype α] (H : Subgroup (FreeGroup α)) (n : ℕ) : ℕ := by
  classical
  exact ((Fintype.piFinset fun _ : Fin n ↦ FreeGroup.stdSymmGenSet α).filter fun w ↦
    (List.ofFn w).prod ∈ H).card

/-- Definitional unfolding of `Subgroup.stdReturnCount`. -/
theorem stdReturnCount_def [Fintype α] (H : Subgroup (FreeGroup α))
    [DecidablePred (· ∈ H)] (n : ℕ) :
    H.stdReturnCount n =
      ((Fintype.piFinset fun _ : Fin n ↦ FreeGroup.stdSymmGenSet α).filter fun w ↦
        (List.ofFn w).prod ∈ H).card := by
  unfold stdReturnCount; congr!

/-- Probability that an `n`-step uniform symmetric random walk over `FreeGroup.stdSymmGenSet α`
returns to `H`. -/
noncomputable def stdReturnProb [Fintype α] (H : Subgroup (FreeGroup α)) (n : ℕ) : ℝ :=
  (H.stdReturnCount n : ℝ) / ((2 * (Fintype.card α : ℝ)) ^ n)

/-- Definitional unfolding of `Subgroup.stdReturnProb`. -/
theorem stdReturnProb_def [Fintype α] (H : Subgroup (FreeGroup α)) (n : ℕ) :
    H.stdReturnProb n = (H.stdReturnCount n : ℝ) / ((2 * (Fintype.card α : ℝ)) ^ n) := by rfl

@[simp, grind =]
theorem stdReturnCount_zero [Fintype α] (H : Subgroup (FreeGroup α)) : H.stdReturnCount 0 = 1 := by
  classical
  rw [stdReturnCount_def]
  have hpi : (Fintype.piFinset fun _ : Fin 0 ↦ FreeGroup.stdSymmGenSet α) = {Fin.elim0} := by
    ext w; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ i ↦ Fin.elim0 i⟩
  rw [hpi, Finset.filter_singleton, ite_eq_left_iff.mpr fun h ↦ (h (by simp [H.one_mem])).elim,
    Finset.card_singleton]

@[simp, grind =]
theorem stdReturnProb_zero [Fintype α] (H : Subgroup (FreeGroup α)) : H.stdReturnProb 0 = 1 := by
  simp [stdReturnProb_def]

/-- `H.stdReturnCount n` is at most `(2 * Fintype.card α) ^ n`. -/
theorem stdReturnCount_le_pow [Fintype α] (H : Subgroup (FreeGroup α)) (n : ℕ) :
    H.stdReturnCount n ≤ (2 * Fintype.card α) ^ n := by
  classical
  rw [stdReturnCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (by simp [Fintype.card_piFinset])

/-- `H.stdReturnProb n` is nonnegative. -/
theorem stdReturnProb_nonneg [Fintype α] (H : Subgroup (FreeGroup α)) (n : ℕ) :
    0 ≤ H.stdReturnProb n := by rw [stdReturnProb_def]; positivity

/-- `H.stdReturnProb n` is at most `1`. -/
theorem stdReturnProb_le_one [Fintype α] (H : Subgroup (FreeGroup α)) (n : ℕ) :
    H.stdReturnProb n ≤ 1 := by
  rw [stdReturnProb_def]
  by_cases h0 : (2 * (Fintype.card α : ℝ)) ^ n = 0
  · rw [h0, div_zero]; exact zero_le_one
  · rw [div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h0))]
    exact_mod_cast H.stdReturnCount_le_pow n

/-- **Identification with `Subgroup.schreierReturnProb`**: for any finite alphabet `α`, subgroup
`H ≤ FreeGroup α`, and step count `n : ℕ`, `H.stdReturnProb n` equals the `n`-step Schreier return
probability `H.schreierReturnProb (FreeGroup.stdSymmGenSet α) n`. -/
theorem stdReturnProb_eq_schreierReturnProb [Fintype α] (H : Subgroup (FreeGroup α)) (n : ℕ) :
    H.stdReturnProb n = H.schreierReturnProb (FreeGroup.stdSymmGenSet α) n := by
  classical
  set G := FreeGroup α
  set S : Finset G := FreeGroup.stdSymmGenSet α
  let : MeasurableSpace (G ⧸ H) := ⊤
  have hiter : ∀ (k : ℕ) (q : G ⧸ H),
      (((H.schreierMarkovOp S ^ k) H.schreierBaseMass :
          Lp ℝ 2 (Measure.count : Measure (G ⧸ H))) : G ⧸ H → ℝ) q =
        (((#S : ℝ)⁻¹) ^ k) *
          (((Fintype.piFinset fun _ : Fin k ↦ S).filter fun w ↦
            (List.ofFn w).prod • ((1 : G) : G ⧸ H) = q).card : ℝ) := by
    intro k; induction k with
    | zero =>
      intro q
      have hpi : (Fintype.piFinset fun _ : Fin 0 ↦ S) = {Fin.elim0} := by
        ext w; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ i ↦ Fin.elim0 i⟩
      change (H.schreierBaseMass : G ⧸ H → ℝ) q = _
      rw [coeFn_schreierBaseMass_apply, pow_zero, one_mul, hpi, Finset.filter_singleton]
      by_cases hq : q = ((1 : G) : G ⧸ H) <;> simp [hq, eq_comm]
    | succ k ih =>
      intro q
      rw [pow_succ' (H.schreierMarkovOp S) k, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, coeFn_schreierMarkovOp_apply]
      simp_rw [ih]
      rw [← Finset.mul_sum, ← mul_assoc, ← pow_succ', ← Nat.cast_sum]
      congr 2
      have hbij : ((Fintype.piFinset fun _ : Fin (k + 1) ↦ S).filter fun w ↦
          (List.ofFn w).prod • ((1 : G) : G ⧸ H) = q) =
          S.biUnion fun s ↦
            ((Fintype.piFinset fun _ : Fin k ↦ S).filter fun w' ↦
              (List.ofFn w').prod • ((1 : G) : G ⧸ H) = s⁻¹ • q).image
              (fun w' ↦ Fin.cons (α := fun _ ↦ G) s w') := by
        ext w
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨hwS, hwq⟩
          refine ⟨w 0, hwS 0, Fin.tail w, ⟨fun i ↦ hwS i.succ, ?_⟩, Fin.cons_self_tail w⟩
          rw [List.ofFn_succ, List.prod_cons, mul_smul] at hwq
          exact eq_inv_smul_iff.mpr hwq
        · rintro ⟨s, hs, w', ⟨hw'S, hw'q⟩, rfl⟩
          refine ⟨Fin.cases hs hw'S, ?_⟩
          rw [List.ofFn_succ, Fin.cons_zero]
          simp only [Fin.cons_succ, List.prod_cons, mul_smul, hw'q, smul_inv_smul]
      rw [hbij, Finset.card_biUnion]
      · refine (Finset.sum_congr rfl fun s _ ↦ Finset.card_image_of_injective _ ?_).symm
        intro w₁ w₂ h
        simpa only [Fin.tail_cons] using congrArg Fin.tail h
      · intro s₁ _ s₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hw₁
        obtain ⟨_, -, heq⟩ := Finset.mem_image.mp hw₂
        exact hne (by simpa only [Fin.cons_zero] using (congrFun heq 0).symm)
  have hret : H.schreierReturnProb S n =
      (((H.schreierMarkovOp S ^ n) H.schreierBaseMass :
          Lp ℝ 2 (Measure.count : Measure (G ⧸ H))) : G ⧸ H → ℝ) ((1 : G) : G ⧸ H) := by
    rw [schreierReturnProb_def]; exact inner_schreierBaseMass_left H _
  have hcoset (g : G) : g • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) ↔ g ∈ H := by
    change ((g * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) ↔ g ∈ H
    rw [mul_one, QuotientGroup.eq, mul_one, inv_mem_iff]
  rw [hret, hiter n ((1 : G) : G ⧸ H)]
  simp_rw [hcoset]
  rw [show ((Fintype.piFinset fun _ : Fin n ↦ S).filter fun w ↦ (List.ofFn w).prod ∈ H).card =
      H.stdReturnCount n from (stdReturnCount_def H n).symm,
    show (#S : ℝ) = 2 * (Fintype.card α : ℝ) by
      dsimp only [S]; rw [FreeGroup.card_stdSymmGenSet]; push_cast; rfl,
    stdReturnProb_def, inv_pow, div_eq_inv_mul]

/-- When `1 ≤ Fintype.card α`, the $2n$-th roots of `H.stdReturnProb (2 * n)` converge to
`H.coSpectralRadius (FreeGroup.stdSymmGenSet α)`. -/
theorem tendsto_stdReturnProb_two_mul_rpow [Fintype α] (hα : 1 ≤ Fintype.card α)
    (H : Subgroup (FreeGroup α)) :
    Tendsto (fun n : ℕ ↦ (H.stdReturnProb (2 * n)) ^ ((2 * n : ℝ)⁻¹)) atTop
      (𝓝 (H.coSpectralRadius (FreeGroup.stdSymmGenSet α))) := by
  have : Nonempty α := Fintype.card_pos_iff.mp hα
  simpa only [← stdReturnProb_eq_schreierReturnProb] using
    H.tendsto_schreierReturnProb_two_mul_rpow FreeGroup.stdSymmGenSet_nonempty
      (fun _ hs ↦ FreeGroup.inv_mem_stdSymmGenSet_iff.mpr hs)
      (FreeGroup.closure_stdSymmGenSet α)

end ReturnProbAndBridge

/-! ### 2. Tree-walk generating function and Cohen–Grigorchuk cogrowth formula -/

section CohenGrigorchuk

variable {α : Type*}

private lemma prod_map_mk_singleton :
    ∀ l : List (α × Bool), (l.map fun p ↦ FreeGroup.mk [p]).prod = FreeGroup.mk l
  | [] => rfl
  | p :: l => by
    rw [List.map_cons, List.prod_cons, prod_map_mk_singleton l, FreeGroup.mul_mk,
      List.singleton_append]

private lemma mk_false_eq_inv_of (a : α) : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ :=
  (FreeGroup.inv_mk_singleton (a, true)).symm

private lemma mk_singleton_inj {p q : α × Bool} (h : FreeGroup.mk [p] = FreeGroup.mk [q]) :
    p = q := by
  classical
  have hw := congrArg FreeGroup.toWord h
  rw [FreeGroup.toWord_mk, FreeGroup.toWord_mk, FreeGroup.IsReduced.singleton.reduce_eq,
    FreeGroup.IsReduced.singleton.reduce_eq] at hw
  exact (List.cons.inj hw).1

private lemma stdReturnCount_eq_card_signed [Fintype α] (H : Subgroup (FreeGroup α))
    [DecidablePred (· ∈ H)] (n : ℕ) :
    H.stdReturnCount n =
      (Finset.univ.filter fun w : Fin n → α × Bool ↦ FreeGroup.mk (List.ofFn w) ∈ H).card := by
  rw [stdReturnCount_def]
  refine (Finset.card_bij (fun w _ i ↦ FreeGroup.mk [w i]) ?_ ?_ ?_).symm
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset] at hw ⊢
    refine ⟨fun i ↦ ?_, ?_⟩
    · rcases w i with ⟨a, _ | _⟩
      · rw [FreeGroup.mem_stdSymmGenSet_iff]; exact ⟨a, Or.inr (mk_false_eq_inv_of a)⟩
      · rw [FreeGroup.mem_stdSymmGenSet_iff]; exact ⟨a, Or.inl rfl⟩
    · have hmap : List.ofFn (fun i : Fin n ↦ FreeGroup.mk [w i]) =
          (List.ofFn w).map fun p ↦ FreeGroup.mk [p] := by
        rw [List.map_ofFn]; rfl
      rwa [hmap, prod_map_mk_singleton]
  · intro _ _ _ _ h; funext i; exact mk_singleton_inj (congrFun h i)
  · intro u hu
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hu
    have hmem (i : Fin n) : ∃ p : α × Bool, FreeGroup.mk [p] = u i := by
      obtain ⟨a, ha | ha⟩ := FreeGroup.mem_stdSymmGenSet_iff.mp (hu.1 i)
      · exact ⟨(a, true), ha.symm⟩
      · exact ⟨(a, false), ha.symm ▸ mk_false_eq_inv_of a⟩
    choose w hw using hmem
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, funext hw⟩
    rw [← prod_map_mk_singleton, List.map_ofFn]
    simpa [Function.comp_def, hw] using hu.2

private def walkCount [Fintype α] [DecidableEq α] (n : ℕ) (g : FreeGroup α) : ℕ :=
  (Finset.univ.filter fun w : Fin n → α × Bool ↦ FreeGroup.mk (List.ofFn w) = g).card

private def treeWalkCount (q : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => (q + 1) * treeWalkCount q n 1
  | n + 1, k + 1 => treeWalkCount q n k + q * treeWalkCount q n (k + 2)

private lemma treeWalkCount_eq_zero_of_lt (q : ℕ) :
    ∀ n k : ℕ, n < k → treeWalkCount q n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    simp only [treeWalkCount, treeWalkCount_eq_zero_of_lt q n k (by omega),
      treeWalkCount_eq_zero_of_lt q n (k + 2) (by omega), mul_zero, add_zero]

private lemma walkCount_succ [Fintype α] [DecidableEq α] (n : ℕ) (g : FreeGroup α) :
    walkCount n.succ g = ∑ p : α × Bool, walkCount n (g * FreeGroup.mk [p]) := by
  unfold walkCount
  have hbij : (Finset.univ.filter fun w : Fin (n + 1) → α × Bool ↦ FreeGroup.mk (List.ofFn w) = g) =
      (Finset.univ : Finset (α × Bool)).biUnion fun p ↦
        (Finset.univ.filter fun w₀ : Fin n → α × Bool ↦
          FreeGroup.mk (List.ofFn w₀) = g * FreeGroup.mk [p]).image
          fun w₀ ↦ Fin.snoc (α := fun _ ↦ α × Bool) w₀ (p.1, !p.2) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · intro hg
      set p0 := w (Fin.last n)
      refine ⟨(p0.1, !p0.2), fun i ↦ w i.castSucc, ?_, ?_⟩
      · have hsnoc : List.ofFn w = List.ofFn (fun i : Fin n ↦ w i.castSucc) ++ [p0] := by
          rw [List.ofFn_succ', List.concat_eq_append]
        rw [hsnoc, ← FreeGroup.mul_mk] at hg
        rw [← hg, mul_assoc, ← FreeGroup.inv_mk_singleton, mul_inv_cancel, mul_one]
      · funext i
        refine Fin.lastCases (by simp [Fin.snoc_last, p0]) (fun j ↦ by simp) i
    · rintro ⟨p, w₀, hw₀, rfl⟩
      have hsnoc : List.ofFn (Fin.snoc (α := fun _ ↦ α × Bool) w₀ (p.1, !p.2)) =
          List.ofFn w₀ ++ [(p.1, !p.2)] := by
        rw [List.ofFn_succ', List.concat_eq_append]; simp
      rw [hsnoc, ← FreeGroup.mul_mk, hw₀, mul_assoc, ← FreeGroup.inv_mk_singleton,
        mul_inv_cancel, mul_one]
  rw [hbij, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun p _ ↦ Finset.card_image_of_injective _ fun w₁ w₂ h ↦ ?_
    funext i; simpa [Fin.snoc_castSucc] using congrFun h i.castSucc
  · intro p₁ _ p₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro _ hw₁ hw₂
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hw₁
    obtain ⟨_, -, heq⟩ := Finset.mem_image.mp hw₂
    have hlast : (p₁.1, !p₁.2) = (p₂.1, !p₂.2) := by
      simpa [Fin.snoc_last] using (congrFun heq (Fin.last n)).symm
    rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
    simp only [Prod.mk.injEq] at hlast
    exact hne (Prod.ext hlast.1 (by cases b₁ <;> cases b₂ <;> simp_all))

private lemma walkCount_eq_treeWalkCount [Fintype α] [DecidableEq α] (hα : 1 ≤ Fintype.card α) :
    ∀ (n : ℕ) (g : FreeGroup α),
      walkCount n g = treeWalkCount (2 * Fintype.card α - 1) n g.toWord.length
  | 0, g => by
    unfold walkCount
    by_cases hg : g = 1
    · subst hg
      rw [Finset.filter_true_of_mem fun _ _ ↦ by rw [List.ofFn_zero, ← FreeGroup.one_eq_mk],
        Finset.card_univ, Fintype.card_unique]; rfl
    · rw [Finset.filter_false_of_mem fun _ _ ↦ by
        rw [List.ofFn_zero, ← FreeGroup.one_eq_mk]; exact Ne.symm hg, Finset.card_empty]
      have hpos : 0 < g.toWord.length := List.length_pos_of_ne_nil (by simpa using hg)
      cases hk : g.toWord.length with
      | zero => omega
      | succ _ => rfl
  | n + 1, g => by
    set q := 2 * Fintype.card α - 1
    have hq1 : q + 1 = 2 * Fintype.card α := by omega
    rw [walkCount_succ]; simp_rw [walkCount_eq_treeWalkCount hα n]
    cases hk : g.toWord.length with
    | zero =>
      have hg1 : g = 1 := FreeGroup.toWord_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero hk)
      subst hg1
      have hterm (p : α × Bool) : (1 * FreeGroup.mk [p]).toWord.length = 1 := by
        rw [one_mul, FreeGroup.toWord_mk, FreeGroup.IsReduced.singleton.reduce_eq]; rfl
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, smul_eq_mul,
        mul_comm (Fintype.card α) 2, ← hq1]; rfl
    | succ k =>
      have hne : g.toWord ≠ [] := fun h ↦ by simp [h] at hk
      set b := g.toWord.getLast hne
      have hlast : g.toWord.getLast? = some b := List.getLast?_eq_some_getLast hne
      set p₀ : α × Bool := (b.1, !b.2)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
      have hhit : (g * FreeGroup.mk [p₀]).toWord.length = k := by
        rw [FreeGroup.toWord_mul_mk_eq p₀.1 p₀.2 g]
        have hcond : g.toWord.getLast? = some (p₀.1, !p₀.2) := by simp [hlast, p₀]
        simp only [hcond, ↓reduceIte]
        have hdrop := congrArg List.length (List.dropLast_append_getLast hne)
        simp only [List.length_append, List.length_singleton, hk] at hdrop; omega
      have hmiss (p : α × Bool) (hp : p ∈ Finset.univ.erase p₀) :
          (g * FreeGroup.mk [p]).toWord.length = k + 2 := by
        have hpne : p ≠ p₀ := (Finset.mem_erase.mp hp).1
        rw [FreeGroup.toWord_mul_mk_eq p.1 p.2 g]
        have hcond : g.toWord.getLast? ≠ some (p.1, !p.2) := by
          rw [hlast, ne_eq, Option.some.injEq]; intro heq; apply hpne
          rcases p with ⟨a₁, b₁⟩; rcases b with ⟨a₂, b₂⟩; simp only [Prod.mk.injEq] at heq
          exact Prod.ext heq.1.symm (by simp [p₀, heq.2])
        simp only [hcond, ↓reduceIte, List.length_concat, hk]
      rw [hhit, Finset.sum_congr rfl fun p hp ↦ by rw [hmiss p hp], Finset.sum_const, smul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, Fintype.card_prod,
        Fintype.card_bool, mul_comm (Fintype.card α) 2]; rfl

private lemma stdReturnCount_eq_sum_sphereCard [Fintype α] (hα : 1 ≤ Fintype.card α)
    (H : Subgroup (FreeGroup α)) (n : ℕ) :
    H.stdReturnCount n =
      ∑ k ∈ Finset.range (n + 1), H.sphereCard k * treeWalkCount (2 * Fintype.card α - 1) n k := by
  classical
  rw [stdReturnCount_eq_card_signed]
  have hfib : (Finset.univ.filter fun w : Fin n → α × Bool ↦ FreeGroup.mk (List.ofFn w) ∈ H).card =
      ∑ g ∈ (FreeGroup.wordBallFinset α n).filter (· ∈ H), walkCount n g := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun w : Fin n → α × Bool ↦
        FreeGroup.mk (List.ofFn w)) (t := (FreeGroup.wordBallFinset α n).filter (· ∈ H))]
    · refine Finset.sum_congr rfl fun g hg ↦ congrArg Finset.card ?_
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (Finset.mem_filter.mp hg).2, h⟩⟩
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        FreeGroup.mem_wordBallFinset_iff] at hw ⊢
      refine ⟨?_, hw⟩
      rw [FreeGroup.toWord_mk]
      exact FreeGroup.reduce.red.sublist.length_le.trans_eq List.length_ofFn
  rw [hfib, show (FreeGroup.wordBallFinset α n).filter (· ∈ H) =
      (Finset.range (n + 1)).biUnion fun k ↦ (FreeGroup.wordSphereFinset α k).filter (· ∈ H) from by
    ext g; simp [FreeGroup.wordBallFinset_def], Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sphereCard_eq_card_filter]
    exact (Finset.sum_congr rfl fun g hg ↦ by
      rw [walkCount_eq_treeWalkCount hα n g,
        (FreeGroup.mem_wordSphereFinset_iff α).mp (Finset.mem_filter.mp hg).1]).trans
      (by rw [Finset.sum_const, smul_eq_mul])
  · exact fun _ _ _ _ hne ↦ (FreeGroup.disjoint_wordSphereFinset α hne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private noncomputable def treeBeta (q : ℕ) (z : ℝ) : ℝ :=
  if z = 0 then 0 else (1 - Real.sqrt (1 - 4 * (q : ℝ) * z ^ 2)) / (2 * (q : ℝ) * z)

private lemma treeBeta_props {q : ℕ} (hq : 1 ≤ q) {z : ℝ} (hz0 : 0 < z)
    (hz : z < (2 * Real.sqrt (q : ℝ))⁻¹) :
    let β := treeBeta q z
    0 < β ∧ z + (q : ℝ) * z * β ^ 2 = β ∧ (q : ℝ) * β ^ 2 < 1 ∧
      0 < 1 - ((q : ℝ) + 1) * z * β := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h4qz : 4 * (q : ℝ) * z ^ 2 < 1 := by
    have h1 : 2 * Real.sqrt (q : ℝ) * z < 1 := by
      rw [inv_eq_one_div, lt_div_iff₀ (by positivity)] at hz; linarith
    have h2 := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
    have hsq : (2 * Real.sqrt (q : ℝ) * z) ^ 2 = 4 * (q : ℝ) * z ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring
    linarith
  set s := Real.sqrt (1 - 4 * (q : ℝ) * z ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 - 4 * (q : ℝ) * z ^ 2 := Real.sq_sqrt (by linarith)
  have hs_lt_one : s < 1 := by nlinarith
  set β := treeBeta q z
  have hβ_eq : β = (1 - s) / (2 * (q : ℝ) * z) := by simp [β, treeBeta, hz0.ne', s]
  have h2qzβ : 2 * (q : ℝ) * z * β = 1 - s := by rw [hβ_eq, mul_div_cancel₀ _ (by positivity)]
  refine ⟨by rw [hβ_eq]; exact div_pos (by linarith) (by positivity), ?_, ?_, ?_⟩
  · refine mul_left_cancel₀ (by positivity : (4 * (q : ℝ) * z) ≠ 0) ?_
    have : (2 * (q : ℝ) * z * β) ^ 2 = (1 - s) ^ 2 := by rw [h2qzβ]
    nlinarith
  · have h1 : (2 * (q : ℝ) * z * β) ^ 2 < 4 * (q : ℝ) * z ^ 2 := by rw [h2qzβ]; nlinarith
    have h2 : (2 * (q : ℝ) * z * β) ^ 2 = 4 * (q : ℝ) * z ^ 2 * ((q : ℝ) * β ^ 2) := by ring
    nlinarith [show 0 < 4 * (q : ℝ) * z ^ 2 by positivity]
  · have h1 : 2 * (q : ℝ) * (1 - ((q : ℝ) + 1) * z * β) = ((q : ℝ) - 1) + ((q : ℝ) + 1) * s := by
      nlinarith
    nlinarith

private noncomputable def treeWalkGenFun (q : ℕ) (z : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∑' n : ℕ, (treeWalkCount q n k : ℝ≥0∞) * ENNReal.ofReal z ^ n

private lemma treeWalkGenFun_rec (q : ℕ) (z : ℝ) :
    treeWalkGenFun q z 0 = 1 + ENNReal.ofReal (((q : ℝ) + 1) * z) * treeWalkGenFun q z 1 ∧
      ∀ k, treeWalkGenFun q z (k + 1) =
        ENNReal.ofReal z * treeWalkGenFun q z k +
          ENNReal.ofReal ((q : ℝ) * z) * treeWalkGenFun q z (k + 2) := by
  unfold treeWalkGenFun; constructor
  · rw [tsum_eq_zero_add' CompleteLattice.summable]
    simp only [treeWalkCount, Nat.cast_one, pow_zero, mul_one, Nat.cast_mul, Nat.cast_add]
    congr 1; rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one, pow_succ]; ring
  · intro k; rw [tsum_eq_zero_add' CompleteLattice.summable]
    simp only [treeWalkCount, Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_mul]
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_congr fun n ↦ ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, pow_succ]; ring

private lemma treeWalkGenFun_toReal_rec {q : ℕ} (hq : 1 ≤ q) {z : ℝ} (hz : 0 < z)
    (h0 : treeWalkGenFun q z 0 ≠ ⊤) :
    (∀ k, treeWalkGenFun q z k ≠ ⊤) ∧
      (treeWalkGenFun q z 0).toReal =
        1 + ((q : ℝ) + 1) * z * (treeWalkGenFun q z 1).toReal ∧
      (∀ k, 0 < (treeWalkGenFun q z k).toReal) ∧
      (∀ k, (treeWalkGenFun q z (k + 1)).toReal =
        z * (treeWalkGenFun q z k).toReal + (q : ℝ) * z * (treeWalkGenFun q z (k + 2)).toReal) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hG0, hGsucc⟩ := treeWalkGenFun_rec q z
  have hne : ∀ k, treeWalkGenFun q z k ≠ ⊤ := by
    have h1 : treeWalkGenFun q z 1 ≠ ⊤ := fun ht ↦ h0 (by
      rwa [ht, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))), add_top] at hG0)
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      match k with
      | 0 => exact h0 | 1 => exact h1
      | k + 2 =>
        intro ht; have hs := hGsucc k
        rw [ht, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))), add_top] at hs
        exact ih (k + 1) (by omega) hs
  have heq (k : ℕ) : ENNReal.ofReal (treeWalkGenFun q z k).toReal = treeWalkGenFun q z k :=
    ENNReal.ofReal_toReal (hne k)
  have hpos : ∀ k, 0 < (treeWalkGenFun q z k).toReal := by
    have hx0 : 1 ≤ (treeWalkGenFun q z 0).toReal :=
      (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
        (by rw [ENNReal.ofReal_one, heq 0]; exact le_self_add.trans_eq hG0.symm)
    intro k; induction k with
    | zero => linarith
    | succ k ih =>
      refine lt_of_lt_of_le (mul_pos hz ih)
        ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp ?_)
      rw [ENNReal.ofReal_mul hz.le, heq k, heq (k + 1)]; exact le_self_add.trans_eq (hGsucc k).symm
  refine ⟨hne, ?_, hpos, fun k ↦ ?_⟩
  · rw [← heq 0, ← heq 1, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (mul_nonneg (by positivity) ENNReal.toReal_nonneg)] at hG0
    exact (ENNReal.ofReal_eq_ofReal_iff ENNReal.toReal_nonneg (by positivity)).mp hG0
  · have hs := hGsucc k
    rw [← heq (k + 1), ← heq k, ← heq (k + 2), ← ENNReal.ofReal_mul hz.le,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg hz.le ENNReal.toReal_nonneg)
        (mul_nonneg (by positivity) ENNReal.toReal_nonneg)] at hs
    exact (ENNReal.ofReal_eq_ofReal_iff ENNReal.toReal_nonneg (by positivity)).mp hs

private lemma tsum_treeWalkCount_mul_pow {q : ℕ} (hq : 1 ≤ q) {z : ℝ} (hz0 : 0 ≤ z)
    (hz : z < (2 * Real.sqrt (q : ℝ))⁻¹) (k : ℕ) :
    treeWalkGenFun q z k =
      ENNReal.ofReal ((1 - ((q : ℝ) + 1) * z * treeBeta q z)⁻¹) *
        ENNReal.ofReal (treeBeta q z) ^ k := by
  rcases eq_or_lt_of_le hz0 with rfl | hz_pos
  · unfold treeWalkGenFun
    simp only [treeBeta, ↓reduceIte, mul_zero, sub_zero, inv_one, ENNReal.ofReal_one, one_mul,
      ENNReal.ofReal_zero]
    rw [tsum_eq_single 0]; · cases k <;> simp [treeWalkCount]
    · intro n hn; simp [zero_pow hn]
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hβ_pos, hquad, hqβ2, hden⟩ := treeBeta_props hq hz_pos hz
  set β := treeBeta q z; set A := (1 - ((q : ℝ) + 1) * z * β)⁻¹
  have hA_pos : 0 < A := inv_pos.mpr hden
  set F : ℕ → ℝ := fun j ↦ A * β ^ j
  have hF0 : 1 + ((q : ℝ) + 1) * z * F 1 = F 0 := by
    simp only [F, pow_zero, pow_one, mul_one, A]; field_simp [hden.ne']; ring
  have hFsucc (j : ℕ) : z * F j + (q : ℝ) * z * F (j + 2) = F (j + 1) := by
    dsimp [F]; calc z * (A * β ^ j) + (q : ℝ) * z * (A * β ^ (j + 2))
        = A * β ^ j * (z + (q : ℝ) * z * β ^ 2) := by ring
      _ = A * β ^ (j + 1) := by rw [hquad]; ring
  have hS_le : ∀ (N j : ℕ), ∑ n ∈ Finset.range N, (treeWalkCount q n j : ℝ) * z ^ n ≤ F j := by
    intro N; induction N with
    | zero => intro j; simp only [Finset.range_zero, Finset.sum_empty]; dsimp [F]; positivity
    | succ N ih =>
      intro j; rw [Finset.sum_range_succ']
      cases j with
      | zero =>
        simp only [treeWalkCount, Nat.cast_one, pow_zero, mul_one, Nat.cast_mul, Nat.cast_add]
        have hsum : ∑ n ∈ Finset.range N, (((q : ℝ) + 1) * (treeWalkCount q n 1 : ℝ)) *
            z ^ (n + 1) = ((q : ℝ) + 1) * z *
              ∑ n ∈ Finset.range N, (treeWalkCount q n 1 : ℝ) * z ^ n := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum, add_comm]
        exact (add_le_add_right (mul_le_mul_of_nonneg_left (ih 1) (by positivity)) 1).trans_eq
          (by linarith [hF0])
      | succ j =>
        simp only [treeWalkCount, Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_mul]
        have hsum : ∑ n ∈ Finset.range N,
            ((treeWalkCount q n j : ℝ) + (q : ℝ) * (treeWalkCount q n (j + 2) : ℝ)) * z ^ (n + 1) =
            z * (∑ n ∈ Finset.range N, (treeWalkCount q n j : ℝ) * z ^ n) +
            (q : ℝ) * z * (∑ n ∈ Finset.range N, (treeWalkCount q n (j + 2) : ℝ) * z ^ n) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum]
        exact (add_le_add (mul_le_mul_of_nonneg_left (ih j) hz_pos.le)
          (mul_le_mul_of_nonneg_left (ih (j + 2)) (by positivity))).trans_eq (hFsucc j)
  have hG_le (j : ℕ) : treeWalkGenFun q z j ≤ ENNReal.ofReal (F j) := by
    unfold treeWalkGenFun; rw [ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun N ↦ ?_
    have hcast : ∑ n ∈ Finset.range N, (treeWalkCount q n j : ℝ≥0∞) * ENNReal.ofReal z ^ n =
        ENNReal.ofReal (∑ n ∈ Finset.range N, (treeWalkCount q n j : ℝ) * z ^ n) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_pow hz0]
    rw [hcast]; exact ENNReal.ofReal_le_ofReal (hS_le N j)
  obtain ⟨hne, hg0, -, hgsucc⟩ := treeWalkGenFun_toReal_rec hq hz_pos
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hG_le 0))
  set g : ℕ → ℝ := fun j ↦ (treeWalkGenFun q z j).toReal
  have hg_le (j : ℕ) : g j ≤ F j :=
    (ENNReal.ofReal_le_ofReal_iff (by dsimp [F]; positivity)).mp
      (ENNReal.ofReal_toReal (hne j) ▸ hG_le j)
  set d : ℕ → ℝ := fun j ↦ F j - g j
  have hd_nn (j : ℕ) : 0 ≤ d j := sub_nonneg.mpr (hg_le j)
  have hd_le (j : ℕ) : d j ≤ A * β ^ j := sub_le_self (F j) ENNReal.toReal_nonneg
  have hd0 : d 0 = ((q : ℝ) + 1) * z * d 1 := by dsimp [d]; linarith [hF0, hg0]
  have hdsucc (j : ℕ) : d (j + 1) = z * d j + (q : ℝ) * z * d (j + 2) := by
    dsimp [d]; linarith [hFsucc j, hgsucc j]
  set e : ℕ → ℝ := fun j ↦ d (j + 1) - β * d j
  have he_step (j : ℕ) : e j = ((q : ℝ) * β) * e (j + 1) :=
    mul_left_cancel₀ hz_pos.ne' <|
      calc z * e j = z * d (j + 1) - β * (z * d j) := by dsimp [e]; ring
        _ = z * d (j + 1) - β * (d (j + 1) - (q : ℝ) * z * d (j + 2)) := by
            rw [show z * d j = d (j + 1) - (q : ℝ) * z * d (j + 2) by linarith [hdsucc j]]
        _ = (z - β) * d (j + 1) + (q : ℝ) * z * β * d (j + 2) := by ring
        _ = (-(q : ℝ) * z * β ^ 2) * d (j + 1) + (q : ℝ) * z * β * d (j + 2) := by
            rw [show z - β = -(q : ℝ) * z * β ^ 2 by linarith [hquad]]
        _ = z * (((q : ℝ) * β) * e (j + 1)) := by dsimp [e]; ring
  have he_pow : ∀ j : ℕ, e 0 = ((q : ℝ) * β) ^ j * e j := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [ih, he_step j, pow_succ]; ring
  have he_abs (j : ℕ) : |e 0| ≤ (A * β) * ((q : ℝ) * β ^ 2) ^ j := by
    have hej : |e j| ≤ A * β ^ (j + 1) := abs_le.mpr ⟨by
      have h1 : β * d j ≤ A * β ^ (j + 1) := by
        calc β * d j ≤ β * (A * β ^ j) := mul_le_mul_of_nonneg_left (hd_le j) hβ_pos.le
          _ = A * β ^ (j + 1) := by rw [pow_succ]; ring
      dsimp [e]; linarith [hd_nn (j + 1)],
      by dsimp [e]; linarith [hd_le (j + 1), mul_nonneg hβ_pos.le (hd_nn j)]⟩
    rw [he_pow j, abs_mul, abs_of_pos (pow_pos (mul_pos hq_pos hβ_pos) j)]
    calc ((q : ℝ) * β) ^ j * |e j|
        ≤ ((q : ℝ) * β) ^ j * (A * β ^ (j + 1)) :=
          mul_le_mul_of_nonneg_left hej (by positivity)
      _ = (A * β) * ((q : ℝ) * β ^ 2) ^ j := by rw [pow_succ]; ring
  have htend : Tendsto (fun j : ℕ ↦ (A * β) * ((q : ℝ) * β ^ 2) ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hqβ2).const_mul (A * β)
  have he0 : e 0 = 0 := abs_eq_zero.mp (le_antisymm (ge_of_tendsto' htend he_abs) (abs_nonneg _))
  have he_zero : ∀ j : ℕ, e j = 0 := fun j ↦ by
    induction j with
    | zero => exact he0
    | succ j ih =>
      have h := he_step j; rw [ih] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (mul_pos hq_pos hβ_pos).ne'
  have hd0_zero : d 0 = 0 := by
    have h1 : d 1 = β * d 0 := sub_eq_zero.mp (he_zero 0)
    have h2 : (1 - ((q : ℝ) + 1) * z * β) * d 0 = 0 := by
      linarith [hd0, congrArg (((q : ℝ) + 1) * z * ·) h1]
    exact (mul_eq_zero.mp h2).resolve_left hden.ne'
  have hd_zero : ∀ j : ℕ, d j = 0 := fun j ↦ by
    induction j with
    | zero => exact hd0_zero
    | succ j ih => rw [sub_eq_zero.mp (he_zero j), ih, mul_zero]
  have hgk : (treeWalkGenFun q z k).toReal = A * β ^ k := (sub_eq_zero.mp (hd_zero k)).symm
  rw [← ENNReal.ofReal_toReal (hne k), hgk, ENNReal.ofReal_mul hA_pos.le,
    ENNReal.ofReal_pow hβ_pos.le]

/-- **Tree-Walk Generating Function Identity**: for `1 ≤ Fintype.card α` (`q = 2 * card α - 1`)
and `0 ≤ z < (2 * √q)⁻¹`, the return-count generating function of `H ≤ FreeGroup α` equals
`(1 - (q + 1) * z * β z)⁻¹ * cogrowthSeries H (β z)`. -/
theorem tsum_stdReturnCount_mul_pow [Fintype α] (hα : 1 ≤ Fintype.card α)
    (H : Subgroup (FreeGroup α)) {z : ℝ} (hz0 : 0 ≤ z)
    (hz : z < (2 * Real.sqrt (2 * (Fintype.card α : ℝ) - 1))⁻¹) :
    let q : ℝ := 2 * (Fintype.card α : ℝ) - 1
    let β : ℝ := if z = 0 then 0 else (1 - Real.sqrt (1 - 4 * q * z ^ 2)) / (2 * q * z)
    ∑' n : ℕ, (H.stdReturnCount n : ℝ≥0∞) * ENNReal.ofReal z ^ n =
      ENNReal.ofReal ((1 - (q + 1) * z * β)⁻¹) * H.cogrowthSeries (ENNReal.ofReal β) := by
  set qn : ℕ := 2 * Fintype.card α - 1
  have hqn_pos : 1 ≤ qn := by omega
  have hqn_cast : (qn : ℝ) = 2 * (Fintype.card α : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  dsimp only; rw [← hqn_cast]
  change ∑' n : ℕ, (H.stdReturnCount n : ℝ≥0∞) * ENNReal.ofReal z ^ n =
    ENNReal.ofReal ((1 - ((qn : ℝ) + 1) * z * treeBeta qn z)⁻¹) *
      H.cogrowthSeries (ENNReal.ofReal (treeBeta qn z))
  have hrow (n : ℕ) : (H.stdReturnCount n : ℝ≥0∞) * ENNReal.ofReal z ^ n =
      ∑' k : ℕ, (H.sphereCard k : ℝ≥0∞) *
        ((treeWalkCount qn n k : ℝ≥0∞) * ENNReal.ofReal z ^ n) := by
    rw [stdReturnCount_eq_sum_sphereCard hα H n, Nat.cast_sum, Finset.sum_mul,
      tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        rw [treeWalkCount_eq_zero_of_lt qn n k (by omega)]; simp]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.cast_mul, mul_assoc]
  simp_rw [hrow]; rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left,
    show ∀ k, ∑' n : ℕ, (treeWalkCount qn n k : ℝ≥0∞) * ENNReal.ofReal z ^ n =
      treeWalkGenFun qn z k from fun _ ↦ rfl,
    tsum_treeWalkCount_mul_pow hqn_pos hz0 (hqn_cast.symm ▸ hz), ← mul_assoc,
    mul_comm _ (ENNReal.ofReal _), mul_assoc, ENNReal.tsum_mul_left, cogrowthSeries_def]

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

private lemma ennreal_tsum_eq_top_of_frequently_ge_one {f : ℕ → ℝ≥0∞}
    (hf : ∀ N : ℕ, ∃ k ≥ N, (1 : ℝ≥0∞) ≤ f k) : ∑' k : ℕ, f k = ⊤ := by
  by_contra hne
  have h0 : Tendsto f atTop (𝓝 0) :=
    Nat.cofinite_eq_atTop ▸ ENNReal.tendsto_cofinite_zero_of_tsum_ne_top hne
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h0.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨k, hkN, hfk⟩ := hf N
  exact not_lt_of_ge hfk (hN k hkN)

private lemma tsum_even_add_odd_ennreal (f : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, f (2 * n)) + (∑' n : ℕ, f (2 * n + 1)) = ∑' n : ℕ, f n := by
  let e : ℕ ⊕ ℕ ≃ ℕ :=
    { toFun := Sum.elim (fun n ↦ 2 * n) (fun n ↦ 2 * n + 1)
      invFun := fun n ↦ if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
      left_inv := by rintro (n | n); · simp [Nat.mul_div_right _ two_pos]
                     · simp; omega
      right_inv := fun n ↦ by dsimp; split_ifs <;> (simp; omega) }
  rw [← e.tsum_eq f]
  exact (CompleteLattice.summable.tsum_sum (f := f ∘ e) CompleteLattice.summable).symm

private lemma sq_stdReturnCount_le_two_mul [Fintype α] (H : Subgroup (FreeGroup α)) (k : ℕ) :
    H.stdReturnCount k ^ 2 ≤ H.stdReturnCount (2 * k) := by
  classical
  rw [stdReturnCount_eq_card_signed, stdReturnCount_eq_card_signed, sq, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun p (i : Fin (2 * k)) ↦ if hi : i.1 < k then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - k, by omega⟩)
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp ⊢
    have happ : List.ofFn (fun i : Fin (2 * k) ↦
        if hi : i.1 < k then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - k, by omega⟩) =
        List.ofFn p.1 ++ List.ofFn p.2 := by
      refine List.ext_getElem (by simp; omega) fun j _ _ ↦ ?_
      rw [List.getElem_ofFn]; dsimp only
      by_cases hj : j < k
      · rw [List.getElem_append_left (by simpa), List.getElem_ofFn]; simp [hj]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]; simp [hj]
    rw [happ, ← FreeGroup.mul_mk]; exact H.mul_mem hp.1 hp.2
  · refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simpa [i.isLt] using congrFun h ⟨i.1, by omega⟩
    · have hge : ¬ k + i.1 < k := by omega
      have := congrFun h ⟨k + i.1, by omega⟩
      simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left] at this; exact this

private lemma isBoundedUnder_stdReturnCount_rpow [Fintype α] (hα : 1 ≤ Fintype.card α)
    (H : Subgroup (FreeGroup α)) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (H.stdReturnCount (2 * n) : ℝ) ^ ((2 * n : ℝ)⁻¹)) := by
  refine Filter.isBoundedUnder_of ⟨2 * (Fintype.card α : ℝ), fun n ↦ ?_⟩
  cases n with
  | zero =>
    simp only [mul_zero, Nat.cast_zero, inv_zero, Real.rpow_zero]
    linarith [show (1 : ℝ) ≤ (Fintype.card α : ℝ) by exact_mod_cast hα]
  | succ n =>
    have h2n : (0 : ℝ) < (2 * ((n + 1 : ℕ) : ℝ)) := by positivity
    have hle : (H.stdReturnCount (2 * (n + 1)) : ℝ) ≤
        (2 * (Fintype.card α : ℝ)) ^ (2 * (n + 1)) := by
      exact_mod_cast H.stdReturnCount_le_pow (2 * (n + 1))
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)).trans_eq (by
      rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat, ← Real.rpow_mul (by positivity),
        mul_inv_cancel₀ h2n.ne', Real.rpow_one])

private lemma limsup_even_rpow_le_inv_of_tsum_lt_top [Fintype α] (H : Subgroup (FreeGroup α))
    {z : ℝ} (hz : 0 < z)
    (hconv : ∑' n : ℕ, (H.stdReturnCount (2 * n) : ℝ≥0∞) * ENNReal.ofReal z ^ (2 * n) < ⊤) :
    Filter.limsup (fun n : ℕ ↦ (H.stdReturnCount (2 * n) : ℝ) ^ ((2 * n : ℝ)⁻¹)) Filter.atTop ≤
      z⁻¹ := by
  by_contra hlt; push Not at hlt
  obtain ⟨r, hzr, hrL⟩ := exists_between hlt
  have hr_pos : 0 < r := lt_trans (inv_pos.mpr hz) hzr
  have hrz : 1 < r * z := by rw [inv_eq_one_div, div_lt_iff₀ hz] at hzr; linarith
  have hfreq := Filter.frequently_lt_of_lt_limsup
    (Filter.isCoboundedUnder_le_of_le atTop fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hrL
  refine ne_of_lt hconv (ennreal_tsum_eq_top_of_frequently_ge_one fun N ↦ ?_)
  obtain ⟨n, hnN, hnr⟩ := Filter.frequently_atTop.mp hfreq (max N 1)
  have h2n_pos : (0 : ℝ) < (2 * n : ℝ) := by
    have : 1 ≤ n := le_trans (le_max_right N 1) hnN; positivity
  have hcn : r ^ (2 * n) < (H.stdReturnCount (2 * n) : ℝ) := by
    have hp := Real.rpow_lt_rpow hr_pos.le hnr h2n_pos
    rwa [← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ h2n_pos.ne', Real.rpow_one,
      show (2 * n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast] at hp
  have hterm : (1 : ℝ) ≤ (H.stdReturnCount (2 * n) : ℝ) * z ^ (2 * n) :=
    (one_le_pow₀ hrz.le).trans ((mul_pow r z (2 * n)).symm ▸
      mul_le_mul_of_nonneg_right hcn.le (pow_nonneg hz.le _))
  refine ⟨n, le_trans (le_max_left N 1) hnN, ?_⟩
  simpa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_pow hz.le] using
    ENNReal.ofReal_le_ofReal hterm

private lemma inv_le_limsup_even_rpow_of_all_tsum_eq_top [Fintype α] (hα : 1 ≤ Fintype.card α)
    (H : Subgroup (FreeGroup α)) {z : ℝ} (hz : 0 < z)
    (hdiv : ∑' n : ℕ, (H.stdReturnCount n : ℝ≥0∞) * ENNReal.ofReal z ^ n = ⊤) :
    z⁻¹ ≤ Filter.limsup (fun n : ℕ ↦ (H.stdReturnCount (2 * n) : ℝ) ^ ((2 * n : ℝ)⁻¹))
      Filter.atTop := by
  by_contra hlt; push Not at hlt
  obtain ⟨r, hLr, hrz_inv⟩ := exists_between hlt
  have hL_nn : 0 ≤ Filter.limsup (fun n : ℕ ↦ (H.stdReturnCount (2 * n) : ℝ) ^ ((2 * n : ℝ)⁻¹))
      atTop := Filter.le_limsup_of_le (isBoundedUnder_stdReturnCount_rpow hα H) fun _ hb ↦
    let ⟨n, hn⟩ := hb.exists; (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hn
  have hr_pos : 0 < r := lt_of_le_of_lt hL_nn hLr
  have hrz : r * z < 1 := by rw [inv_eq_one_div, lt_div_iff₀ hz] at hrz_inv; linarith
  have hsumm : Summable (fun n : ℕ ↦ (H.stdReturnCount n : ℝ) * z ^ n) := by
    refine summable_of_eventually_le_geom (by positivity) hrz (fun _ ↦ by positivity) ?_
    filter_upwards [Filter.eventually_lt_of_limsup_lt hLr (isBoundedUnder_stdReturnCount_rpow hα H),
      eventually_ge_atTop 1] with n hn hn1
    have h2n : (0 : ℝ) < (2 * n : ℝ) := by positivity
    have h2cn : (H.stdReturnCount (2 * n) : ℝ) ≤ r ^ (2 * n) := by
      have hp := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hn.le h2n.le
      rwa [← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ h2n.ne', Real.rpow_one,
        show (2 * n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast] at hp
    have hsq : (H.stdReturnCount n : ℝ) ^ 2 ≤ (r ^ n) ^ 2 :=
      (by exact_mod_cast sq_stdReturnCount_le_two_mul H n :
        (H.stdReturnCount n : ℝ) ^ 2 ≤ _).trans (h2cn.trans_eq (by rw [← pow_mul, mul_comm]))
    exact (mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (Nat.cast_nonneg _) (pow_nonneg hr_pos.le n)).mp hsq)
      (pow_nonneg hz.le n)).trans_eq (mul_pow r z n).symm
  have hcast : (fun n : ℕ ↦ (H.stdReturnCount n : ℝ≥0∞) * ENNReal.ofReal z ^ n) =
      fun n : ℕ ↦ ENNReal.ofReal ((H.stdReturnCount n : ℝ) * z ^ n) := funext fun n ↦ by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_pow hz.le]
  rw [hcast, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm] at hdiv
  exact ENNReal.ofReal_ne_top hdiv

private lemma two_mul_sqrt_le_limsup_stdReturnCount_rpow [Fintype α] (hα : 1 ≤ Fintype.card α)
    (H : Subgroup (FreeGroup α)) :
    2 * Real.sqrt (2 * (Fintype.card α : ℝ) - 1) ≤
      Filter.limsup (fun n : ℕ ↦ (H.stdReturnCount (2 * n) : ℝ) ^ ((2 * n : ℝ)⁻¹))
        Filter.atTop := by
  set qn : ℕ := 2 * Fintype.card α - 1
  have hq_cast : (qn : ℝ) = 2 * (Fintype.card α : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hq_pos : (0 : ℝ) < (qn : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← hq_cast]; by_contra hlt; push Not at hlt
  obtain ⟨r, hLr, hr_lt⟩ := exists_between hlt
  have hL_nn : 0 ≤ Filter.limsup (fun n : ℕ ↦ (H.stdReturnCount (2 * n) : ℝ) ^ ((2 * n : ℝ)⁻¹))
      atTop := Filter.le_limsup_of_le (isBoundedUnder_stdReturnCount_rpow hα H) fun _ hb ↦
    let ⟨n, hn⟩ := hb.exists; (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hn
  have hr_pos : 0 < r := lt_of_le_of_lt hL_nn hLr
  set z := r⁻¹; have hz_pos : 0 < z := inv_pos.mpr hr_pos
  have hdiv_r : ∑' n : ℕ, (H.stdReturnCount n : ℝ≥0∞) * ENNReal.ofReal z ^ n < ⊤ := by
    by_contra hnot
    have hge := inv_le_limsup_even_rpow_of_all_tsum_eq_top hα H hz_pos
      (top_le_iff.mp (le_of_not_gt hnot))
    rw [inv_inv] at hge; linarith
  have hS_r : treeWalkGenFun qn z 0 < ⊤ := lt_of_le_of_lt (tsum_le_tsum fun n ↦ by
    have hcn : treeWalkCount qn n 0 ≤ H.stdReturnCount n := by
      rw [stdReturnCount_eq_sum_sphereCard hα H n]
      simpa [sphereCard_zero] using Finset.single_le_sum
        (f := fun k ↦ H.sphereCard k * treeWalkCount qn n k) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.succ_pos n))
    exact mul_le_mul' (Nat.cast_le.mpr hcn) le_rfl) hdiv_r
  obtain ⟨-, -, hx_pos, hx_rec⟩ := treeWalkGenFun_toReal_rec (by omega) hz_pos (ne_of_lt hS_r)
  set x : ℕ → ℝ := fun k ↦ (treeWalkGenFun qn z k).toReal
  set u : ℕ → ℝ := fun k ↦ x (k + 1) / x k
  have hu_ge_z (k : ℕ) : z ≤ u k := by
    rw [le_div_iff₀ (hx_pos k)]
    linarith [hx_rec k, mul_pos (show 0 < (qn : ℝ) * z by positivity) (hx_pos (k + 2))]
  have h4qz_gt : 1 < 4 * (qn : ℝ) * z ^ 2 := by
    have hc_gt : 1 < 2 * z * Real.sqrt (qn : ℝ) := by
      simpa [z, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using
        (one_lt_div hr_pos).mpr hr_lt
    have hsq := pow_lt_pow_left₀ hc_gt zero_le_one two_ne_zero
    rw [one_pow, mul_pow, mul_pow, Real.sq_sqrt hq_pos.le] at hsq; linarith
  have hu_step (k : ℕ) : u (k + 1) ≤ (4 * (qn : ℝ) * z ^ 2)⁻¹ * u k := by
    have hdiff : x (k + 1) ^ 2 - 4 * (qn : ℝ) * z ^ 2 * (x k * x (k + 2)) =
        (z * x k - (qn : ℝ) * z * x (k + 2)) ^ 2 := by dsimp only [x]; rw [hx_rec k]; ring
    have hamgm : 4 * (qn : ℝ) * z ^ 2 * (x k * x (k + 2)) ≤ x (k + 1) ^ 2 := by
      linarith [sq_nonneg (z * x k - (qn : ℝ) * z * x (k + 2))]
    have hdiv : 4 * (qn : ℝ) * z ^ 2 * u (k + 1) ≤ u k := by
      dsimp only [u]; rw [mul_div_assoc', div_le_div_iff₀ (hx_pos (k + 1)) (hx_pos k)]; nlinarith
    rwa [le_inv_mul_iff₀ (by positivity)]
  have hu_pow : ∀ k : ℕ, u k ≤ ((4 * (qn : ℝ) * z ^ 2)⁻¹) ^ k * u 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      exact (hu_step k).trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq
        (by rw [← mul_assoc, ← pow_succ']))
  have htend : Tendsto (fun k : ℕ ↦ ((4 * (qn : ℝ) * z ^ 2)⁻¹) ^ k * u 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ h4qz_gt)).mul_const (u 0)
  linarith [ge_of_tendsto' htend fun k ↦ (hu_ge_z k).trans (hu_pow k)]

private lemma limsup_const_mul_pos {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hf : ∀ n, 0 ≤ f n)
    (hb : Filter.IsBoundedUnder (· ≤ ·) atTop f) :
    Filter.limsup (fun n : ℕ ↦ c * f n) atTop = c * Filter.limsup f atTop := by
  have hle : ∀ {g : ℕ → ℝ} {a : ℝ}, 0 < a → (∀ n, 0 ≤ g n) →
      Filter.IsBoundedUnder (· ≤ ·) atTop g →
      Filter.limsup (fun n ↦ a * g n) atTop ≤ a * Filter.limsup g atTop := by
    intro g a ha hg hgb
    refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    have hev := Filter.eventually_lt_of_limsup_lt ((lt_div_iff₀' ha).mpr hy) hgb
    exact Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le atTop fun n ↦
      mul_nonneg ha.le (hg n)) (hev.mono fun n hn ↦ ((lt_div_iff₀' ha).mp hn).le)
  refine le_antisymm (hle hc hf hb) ?_
  have hb' : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ c * f n) := by
    obtain ⟨M, hM⟩ := hb; rw [Filter.eventually_map] at hM
    exact ⟨c * M, Filter.eventually_map.mpr (hM.mono fun _ hn ↦ mul_le_mul_of_nonneg_left hn hc.le)⟩
  have h2 := hle (inv_pos.mpr hc) (fun n ↦ mul_nonneg hc.le (hf n)) hb'
  have hfn : (fun n ↦ c⁻¹ * (c * f n)) = f := funext fun n ↦ by rw [inv_mul_cancel_left₀ hc.ne']
  rw [hfn] at h2
  exact (le_inv_mul_iff₀ hc).mp h2

private lemma limsup_stdReturnProb_eq_div [Fintype α] (hα : 1 ≤ Fintype.card α)
    (H : Subgroup (FreeGroup α)) :
    Filter.limsup (fun n : ℕ ↦ (H.stdReturnProb (2 * n)) ^ ((2 * n : ℝ)⁻¹)) Filter.atTop =
      Filter.limsup (fun n : ℕ ↦ (H.stdReturnCount (2 * n) : ℝ) ^ ((2 * n : ℝ)⁻¹)) Filter.atTop /
        (2 * (Fintype.card α : ℝ)) := by
  set D : ℝ := 2 * (Fintype.card α : ℝ)
  have hD_pos : 0 < D := by linarith [show (1 : ℝ) ≤ (Fintype.card α : ℝ) by exact_mod_cast hα]
  have heq : ∀ᶠ n : ℕ in atTop,
      (H.stdReturnProb (2 * n)) ^ ((2 * n : ℝ)⁻¹) =
        D⁻¹ * (H.stdReturnCount (2 * n) : ℝ) ^ ((2 * n : ℝ)⁻¹) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h2n : (0 : ℝ) < (2 * n : ℝ) := by positivity
    rw [stdReturnProb_def, div_eq_inv_mul, Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
      Real.inv_rpow (by positivity), ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat,
      ← Real.rpow_mul hD_pos.le, mul_inv_cancel₀ h2n.ne', Real.rpow_one]
  rw [Filter.limsup_congr heq, div_eq_inv_mul]
  exact limsup_const_mul_pos (inv_pos.mpr hD_pos) (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (isBoundedUnder_stdReturnCount_rpow hα H)

private lemma treeBeta_psi_eq {q : ℕ} (hq : 1 ≤ q) {t : ℝ} (ht0 : 0 < t)
    (ht : t < (Real.sqrt (q : ℝ))⁻¹) :
    let z := t / (1 + (q : ℝ) * t ^ 2)
    0 < z ∧ z < (2 * Real.sqrt (q : ℝ))⁻¹ ∧ treeBeta q z = t := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  have hst : Real.sqrt (q : ℝ) * t < 1 := by
    rw [inv_eq_one_div, lt_div_iff₀ hsqrt_pos] at ht; linarith
  have hqt2 : (q : ℝ) * t ^ 2 < 1 := by
    have h2 := pow_lt_pow_left₀ hst (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt hq_pos.le, one_pow] at h2; exact h2
  set z := t / (1 + (q : ℝ) * t ^ 2)
  have hden_pos : 0 < 1 + (q : ℝ) * t ^ 2 := by positivity
  have hz_pos : 0 < z := div_pos ht0 hden_pos
  have hz_lt : z < (2 * Real.sqrt (q : ℝ))⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ (by positivity)]
    have h1 : 2 * Real.sqrt (q : ℝ) * t < 1 + (q : ℝ) * t ^ 2 := by
      have : (Real.sqrt (q : ℝ) * t) ^ 2 = (q : ℝ) * t ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hq_pos.le]
      nlinarith [sq_pos_of_pos (sub_pos.mpr hst)]
    calc z * (2 * Real.sqrt (q : ℝ)) = (2 * Real.sqrt (q : ℝ) * t) / (1 + (q : ℝ) * t ^ 2) := by
          dsimp [z]; ring
      _ < 1 := (div_lt_one hden_pos).mpr h1
  have hβ : treeBeta q z = t := by
    have hrad : 1 - 4 * (q : ℝ) * z ^ 2 = ((1 - (q : ℝ) * t ^ 2) / (1 + (q : ℝ) * t ^ 2)) ^ 2 := by
      dsimp [z]; field_simp [hden_pos.ne']; ring
    rw [treeBeta, ite_eq_right_iff.mpr fun h ↦ (hz_pos.ne' h).elim, hrad,
      Real.sqrt_sq (div_nonneg (by linarith) hden_pos.le)]
    have hnum : 1 - (1 - (q : ℝ) * t ^ 2) / (1 + (q : ℝ) * t ^ 2) =
        2 * (q : ℝ) * t ^ 2 / (1 + (q : ℝ) * t ^ 2) := by field_simp [hden_pos.ne']; ring
    rw [hnum, show 2 * (q : ℝ) * z = 2 * (q : ℝ) * t / (1 + (q : ℝ) * t ^ 2) by dsimp [z]; ring,
      div_div_div_cancel_right₀ hden_pos.ne']
    field_simp [hq_pos.ne', ht0.ne']
  exact ⟨hz_pos, hz_lt, hβ⟩

private lemma treeBeta_strictMono {q : ℕ} (hq : 1 ≤ q) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁)
    (hz₁₂ : z₁ < z₂) (hz₂ : z₂ < (2 * Real.sqrt (q : ℝ))⁻¹) :
    treeBeta q z₁ < treeBeta q z₂ := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hβ₁_pos, hq₁, hqβ₁, -⟩ := treeBeta_props hq hz₁ (hz₁₂.trans hz₂)
  obtain ⟨hβ₂_pos, hq₂, hqβ₂, -⟩ := treeBeta_props hq (hz₁.trans hz₁₂) hz₂
  set b₁ := treeBeta q z₁
  set b₂ := treeBeta q z₂
  have hz1_eq : z₁ = b₁ / (1 + (q : ℝ) * b₁ ^ 2) := by rw [eq_div_iff (by positivity)]; linarith
  have hz2_eq : z₂ = b₂ / (1 + (q : ℝ) * b₂ ^ 2) := by rw [eq_div_iff (by positivity)]; linarith
  by_contra hle; push Not at hle
  have hprod : (q : ℝ) * b₁ * b₂ < 1 := by
    have hsq : ((q : ℝ) * b₁ * b₂) ^ 2 = ((q : ℝ) * b₁ ^ 2) * ((q : ℝ) * b₂ ^ 2) := by ring
    have hlt1 : ((q : ℝ) * b₁ ^ 2) * ((q : ℝ) * b₂ ^ 2) < 1 * 1 :=
      mul_lt_mul'' hqβ₁ hqβ₂ (by positivity) (by positivity)
    nlinarith [show 0 ≤ (q : ℝ) * b₁ * b₂ by positivity]
  have hdiff : z₁ - z₂ =
      (b₁ - b₂) * (1 - (q : ℝ) * b₁ * b₂) / ((1 + (q : ℝ) * b₁ ^ 2) * (1 + (q : ℝ) * b₂ ^ 2)) := by
    rw [hz1_eq, hz2_eq]; field_simp; ring
  have hge : 0 ≤ z₁ - z₂ := by
    rw [hdiff]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  linarith

private lemma limsup_even_rpow_le_of_cogrowth_lt_top [Fintype α] (hα : 1 ≤ Fintype.card α)
    (H : Subgroup (FreeGroup α)) {c : ℝ} (hc : 2 * Real.sqrt (2 * (Fintype.card α : ℝ) - 1) < c)
    (hcog : H.cogrowthSeries (ENNReal.ofReal (treeBeta (2 * Fintype.card α - 1) c⁻¹)) < ⊤) :
    Filter.limsup (fun n : ℕ ↦ (H.stdReturnCount (2 * n) : ℝ) ^ ((2 * n : ℝ)⁻¹)) Filter.atTop ≤
      c := by
  set qn := 2 * Fintype.card α - 1
  have hq_cast : (qn : ℝ) = 2 * (Fintype.card α : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hq_pos : (0 : ℝ) < (qn : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < c := lt_of_le_of_lt (by positivity) hc
  have hz_pos : 0 < c⁻¹ := inv_pos.mpr hc_pos
  have hz_lt : c⁻¹ < (2 * Real.sqrt (2 * (Fintype.card α : ℝ) - 1))⁻¹ :=
    (inv_lt_inv₀ hc_pos (hq_cast ▸ by positivity)).mpr hc
  have hgf := tsum_stdReturnCount_mul_pow hα H hz_pos.le hz_lt
  dsimp only at hgf; rw [← hq_cast] at hgf
  have hW_lt : ∑' n : ℕ, (H.stdReturnCount n : ℝ≥0∞) * ENNReal.ofReal c⁻¹ ^ n < ⊤ := by
    change _ = ENNReal.ofReal ((1 - ((qn : ℝ) + 1) * c⁻¹ * treeBeta qn c⁻¹)⁻¹) *
      H.cogrowthSeries (ENNReal.ofReal (treeBeta qn c⁻¹)) at hgf
    rw [hgf]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hcog
  have hWe_lt : ∑' n : ℕ, (H.stdReturnCount (2 * n) : ℝ≥0∞) * ENNReal.ofReal c⁻¹ ^ (2 * n) < ⊤ :=
    lt_of_le_of_lt (le_self_add.trans_eq
      (tsum_even_add_odd_ennreal fun n ↦ (H.stdReturnCount n : ℝ≥0∞) * ENNReal.ofReal c⁻¹ ^ n))
      hW_lt
  have hle := limsup_even_rpow_le_inv_of_tsum_lt_top H hz_pos hWe_lt
  rwa [inv_inv] at hle

/-- **Cohen–Grigorchuk Cogrowth Formula (Subcritical and Critical Regime)**: for
`2 ≤ Fintype.card α` (`q = 2 * card α - 1`, `d = card α`), if
`H.criticalExponent ≤ (1 / 2) * Real.log q`, then the even-step return-probability spectral radius
equals `√q / d`. -/
theorem cohen_grigorchuk_returnProb_of_le [Fintype α] (hα : 2 ≤ Fintype.card α)
    (H : Subgroup (FreeGroup α))
    (hδ : H.criticalExponent ≤ (1 / 2 : ℝ) * Real.log (2 * (Fintype.card α : ℝ) - 1)) :
    Filter.limsup (fun n : ℕ ↦ (H.stdReturnProb (2 * n)) ^ ((2 * n : ℝ)⁻¹)) Filter.atTop =
      Real.sqrt (2 * (Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ) := by
  set qn : ℕ := 2 * Fintype.card α - 1
  have hq_cast : (qn : ℝ) = 2 * (Fintype.card α : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hq_pos : (0 : ℝ) < (qn : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [limsup_stdReturnProb_eq_div (by omega) H]
  have hR_eq : Filter.limsup (fun n : ℕ ↦ (H.stdReturnCount (2 * n) : ℝ) ^ ((2 * n : ℝ)⁻¹)) atTop =
      2 * Real.sqrt (qn : ℝ) := by
    refine le_antisymm ?_ (hq_cast ▸ two_mul_sqrt_le_limsup_stdReturnCount_rpow (by omega) H)
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    have hc_pos : 0 < c := lt_of_le_of_lt (by positivity) hc
    have hz_lt : c⁻¹ < (2 * Real.sqrt (qn : ℝ))⁻¹ := (inv_lt_inv₀ hc_pos (by positivity)).mpr hc
    obtain ⟨hβ_pos, -, hqβ2, -⟩ := treeBeta_props (by omega : 1 ≤ qn) (inv_pos.mpr hc_pos) hz_lt
    have hβ_lt : treeBeta qn c⁻¹ < (Real.sqrt (qn : ℝ))⁻¹ := by
      have h1 : (Real.sqrt (qn : ℝ) * treeBeta qn c⁻¹) ^ 2 < 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hq_pos.le]; linarith
      have h2 : Real.sqrt (qn : ℝ) * treeBeta qn c⁻¹ < 1 := by nlinarith [Real.sqrt_pos.mpr hq_pos]
      rw [inv_eq_one_div (Real.sqrt (qn : ℝ)), lt_div_iff₀ (Real.sqrt_pos.mpr hq_pos)]
      linarith
    have hinv_le : (Real.sqrt (qn : ℝ))⁻¹ ≤ Real.exp (-H.criticalExponent) := by
      rw [← Real.exp_log (inv_pos.mpr (Real.sqrt_pos.mpr hq_pos)), Real.log_inv,
        Real.log_sqrt hq_pos.le]
      rw [← hq_cast] at hδ; exact Real.exp_le_exp.mpr (by linarith)
    exact limsup_even_rpow_le_of_cogrowth_lt_top (by omega) H (hq_cast ▸ hc)
      (H.cogrowthSeries_lt_top ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr
        (lt_of_lt_of_le hβ_lt hinv_le)))
  rw [hR_eq, ← hq_cast]; field_simp

/-- **Cohen–Grigorchuk Cogrowth Formula (Supercritical Regime)**: for `2 ≤ Fintype.card α`
(`q = 2 * card α - 1`, `d = card α`), if `(1 / 2) * Real.log q < H.criticalExponent`, then the
even-step return-probability spectral radius equals
`(1 / (2 * d)) * (q * exp (-H.criticalExponent) + exp H.criticalExponent)`. -/
theorem cohen_grigorchuk_returnProb_of_lt [Fintype α] (hα : 2 ≤ Fintype.card α)
    (H : Subgroup (FreeGroup α))
    (hδ : (1 / 2 : ℝ) * Real.log (2 * (Fintype.card α : ℝ) - 1) < H.criticalExponent) :
    Filter.limsup (fun n : ℕ ↦ (H.stdReturnProb (2 * n)) ^ ((2 * n : ℝ)⁻¹)) Filter.atTop =
      (1 / (2 * (Fintype.card α : ℝ))) *
        ((2 * (Fintype.card α : ℝ) - 1) * Real.exp (-H.criticalExponent) +
          Real.exp H.criticalExponent) := by
  set qn : ℕ := 2 * Fintype.card α - 1
  have hqn_pos : 1 ≤ qn := by omega
  have hq_cast : (qn : ℝ) = 2 * (Fintype.card α : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hq_gt_one : (1 : ℝ) < (qn : ℝ) := by exact_mod_cast (by omega : 1 < qn)
  have hq_pos : (0 : ℝ) < (qn : ℝ) := by linarith
  have hH_ne : H ≠ ⊥ := by
    intro hbot; subst hbot; rw [criticalExponent_bot, ← hq_cast] at hδ
    linarith [Real.log_pos hq_gt_one]
  set tc := Real.exp (-H.criticalExponent)
  have htc_pos : 0 < tc := Real.exp_pos _
  have htc_lt : tc < (Real.sqrt (qn : ℝ))⁻¹ := by
    rw [← Real.exp_log (inv_pos.mpr (Real.sqrt_pos.mpr hq_pos)), Real.log_inv,
      Real.log_sqrt hq_pos.le]
    rw [← hq_cast] at hδ; exact Real.exp_lt_exp.mpr (by linarith)
  obtain ⟨hzc_pos, hzc_lt, hβzc⟩ := treeBeta_psi_eq hqn_pos htc_pos htc_lt
  set zc := tc / (1 + (qn : ℝ) * tc ^ 2)
  have hzc_inv :
      zc⁻¹ = (qn : ℝ) * Real.exp (-H.criticalExponent) + Real.exp H.criticalExponent := by
    have he : tc⁻¹ = Real.exp H.criticalExponent := by simp [tc, Real.exp_neg]
    calc zc⁻¹ = (1 + (qn : ℝ) * tc ^ 2) / tc := inv_div _ _
      _ = tc⁻¹ + (qn : ℝ) * tc := by field_simp [htc_pos.ne']
      _ = (qn : ℝ) * Real.exp (-H.criticalExponent) + Real.exp H.criticalExponent := by
          rw [he, add_comm]
  have hsqrt_lt_zc_inv : 2 * Real.sqrt (qn : ℝ) < zc⁻¹ := by
    have h2s : 0 < 2 * Real.sqrt (qn : ℝ) := by positivity
    simpa [inv_inv] using (inv_lt_inv₀ (inv_pos.mpr h2s) hzc_pos).mpr hzc_lt
  rw [limsup_stdReturnProb_eq_div (by omega) H]
  have hR_eq : Filter.limsup (fun n : ℕ ↦ (H.stdReturnCount (2 * n) : ℝ) ^ ((2 * n : ℝ)⁻¹)) atTop =
      zc⁻¹ := by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
      have hc_pos : 0 < c := lt_of_le_of_lt (inv_pos.mpr hzc_pos).le hc
      have hz_lt_zc : c⁻¹ < zc := by
        simpa [inv_inv] using (inv_lt_inv₀ hc_pos (inv_pos.mpr hzc_pos)).mpr hc
      have hβ_lt : treeBeta qn c⁻¹ < tc :=
        hβzc ▸ treeBeta_strictMono hqn_pos (inv_pos.mpr hc_pos) hz_lt_zc hzc_lt
      exact limsup_even_rpow_le_of_cogrowth_lt_top (by omega) H
        (hq_cast ▸ hsqrt_lt_zc_inv.trans hc)
        (H.cogrowthSeries_lt_top ((ENNReal.ofReal_lt_ofReal_iff htc_pos).mpr hβ_lt))
    · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
      by_cases hc_le : c ≤ 2 * Real.sqrt (qn : ℝ)
      · exact hc_le.trans (hq_cast ▸ two_mul_sqrt_le_limsup_stdReturnCount_rpow (by omega) H)
      · push Not at hc_le
        have hc_pos : 0 < c := lt_trans (by positivity) hc_le
        have hz_pos : 0 < c⁻¹ := inv_pos.mpr hc_pos
        have hzc_lt_z : zc < c⁻¹ := by
          simpa [inv_inv] using (inv_lt_inv₀ (inv_pos.mpr hzc_pos) hc_pos).mpr hc
        have hz_lt_top : c⁻¹ < (2 * Real.sqrt (qn : ℝ))⁻¹ :=
          (inv_lt_inv₀ hc_pos (by positivity)).mpr hc_le
        have htc_lt_β : tc < treeBeta qn c⁻¹ :=
          hβzc ▸ treeBeta_strictMono hqn_pos hzc_pos hzc_lt_z hz_lt_top
        have hcog_top : H.cogrowthSeries (ENNReal.ofReal (treeBeta qn c⁻¹)) = ⊤ :=
          H.cogrowthSeries_eq_top hH_ne
            ((ENNReal.ofReal_lt_ofReal_iff (lt_trans htc_pos htc_lt_β)).mpr htc_lt_β)
        have hgf := tsum_stdReturnCount_mul_pow (by omega) H hz_pos.le (hq_cast ▸ hz_lt_top)
        dsimp only at hgf; rw [← hq_cast] at hgf
        obtain ⟨-, -, -, hden⟩ := treeBeta_props hqn_pos hz_pos hz_lt_top
        have hW_top : ∑' n : ℕ, (H.stdReturnCount n : ℝ≥0∞) * ENNReal.ofReal c⁻¹ ^ n = ⊤ := by
          change _ = ENNReal.ofReal ((1 - ((qn : ℝ) + 1) * c⁻¹ * treeBeta qn c⁻¹)⁻¹) *
            H.cogrowthSeries (ENNReal.ofReal (treeBeta qn c⁻¹)) at hgf
          rw [hgf, hcog_top, ENNReal.mul_top]
          exact ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr hden))
        have hge := inv_le_limsup_even_rpow_of_all_tsum_eq_top (by omega) H hz_pos hW_top
        rwa [inv_inv] at hge
  rw [hR_eq, hzc_inv, ← hq_cast]; ring

/-- **Cohen–Grigorchuk Cogrowth Formula** (return-probability form): for `2 ≤ Fintype.card α`
(`q = 2 * card α - 1`, `d = card α`), the even-step return-probability spectral radius of `H` is
`√q / d` if `H.criticalExponent ≤ (1 / 2) * log q`, and
`(1 / (2 * d)) * (q * exp (-H.criticalExponent) + exp H.criticalExponent)` otherwise. -/
theorem cohen_grigorchuk_returnProb [Fintype α] (hα : 2 ≤ Fintype.card α)
    (H : Subgroup (FreeGroup α)) :
    Filter.limsup (fun n : ℕ ↦ (H.stdReturnProb (2 * n)) ^ ((2 * n : ℝ)⁻¹)) Filter.atTop =
      if H.criticalExponent ≤ (1 / 2 : ℝ) * Real.log (2 * (Fintype.card α : ℝ) - 1) then
        Real.sqrt (2 * (Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ)
      else
        (1 / (2 * (Fintype.card α : ℝ))) *
          ((2 * (Fintype.card α : ℝ) - 1) * Real.exp (-H.criticalExponent) +
            Real.exp H.criticalExponent) := by
  split_ifs with h
  · exact cohen_grigorchuk_returnProb_of_le hα H h
  · exact cohen_grigorchuk_returnProb_of_lt hα H (lt_of_not_ge h)

/-- **Strict-Regime Injectivity of the Cohen–Grigorchuk Formula** (return-probability form): if
`2 ≤ Fintype.card α`, `H₁` and `H₂` have equal return-probability spectral radius, and
`(1 / 2) * Real.log (2 * card α - 1) < H₂.criticalExponent`, then
`H₁.criticalExponent = H₂.criticalExponent`. -/
theorem criticalExponent_eq_of_returnProb_eq [Fintype α] (hα : 2 ≤ Fintype.card α)
    {H₁ H₂ : Subgroup (FreeGroup α)}
    (hρ : Filter.limsup (fun n : ℕ ↦ (H₁.stdReturnProb (2 * n)) ^ ((2 * n : ℝ)⁻¹)) Filter.atTop =
      Filter.limsup (fun n : ℕ ↦ (H₂.stdReturnProb (2 * n)) ^ ((2 * n : ℝ)⁻¹)) Filter.atTop)
    (hδ₂ : (1 / 2 : ℝ) * Real.log (2 * (Fintype.card α : ℝ) - 1) < H₂.criticalExponent) :
    H₁.criticalExponent = H₂.criticalExponent := by
  set d : ℝ := (Fintype.card α : ℝ)
  set q : ℝ := 2 * d - 1
  have hd_pos : 0 < d := Nat.cast_pos.mpr (by omega)
  have hq_pos : 0 < q := by linarith [show (2 : ℝ) ≤ (Fintype.card α : ℝ) by exact_mod_cast hα]
  have hρ₂ := cohen_grigorchuk_returnProb_of_lt hα H₂ hδ₂
  set u₂ := Real.exp H₂.criticalExponent
  have hu₂_gt : Real.sqrt q < u₂ := by
    rw [← Real.exp_log (Real.sqrt_pos.mpr hq_pos), Real.log_sqrt hq_pos.le]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hstrict : Real.sqrt q / d < (1 / (2 * d)) * (q * Real.exp (-H₂.criticalExponent) + u₂) := by
    have hnum : 2 * Real.sqrt q < q * Real.exp (-H₂.criticalExponent) + u₂ := by
      have hu₂_pos : 0 < u₂ := Real.exp_pos _
      rw [Real.exp_neg]
      have h1 : 2 * Real.sqrt q * u₂ < q + u₂ ^ 2 := by
        nlinarith [sq_pos_of_pos (sub_pos.mpr hu₂_gt), Real.sq_sqrt hq_pos.le]
      calc 2 * Real.sqrt q = (2 * Real.sqrt q * u₂) / u₂ := by field_simp [hu₂_pos.ne']
        _ < (q + u₂ ^ 2) / u₂ := div_lt_div_of_pos_right h1 hu₂_pos
        _ = q * u₂⁻¹ + u₂ := by field_simp [hu₂_pos.ne']
    calc Real.sqrt q / d = (1 / (2 * d)) * (2 * Real.sqrt q) := by field_simp [hd_pos.ne']
      _ < (1 / (2 * d)) * (q * Real.exp (-H₂.criticalExponent) + u₂) :=
          mul_lt_mul_of_pos_left hnum (by positivity)
  have hδ₁ : (1 / 2 : ℝ) * Real.log q < H₁.criticalExponent := by
    by_contra hle; push Not at hle
    linarith [hρ, cohen_grigorchuk_returnProb_of_le hα H₁ hle, hρ₂, hstrict]
  have hρ₁ := cohen_grigorchuk_returnProb_of_lt hα H₁ hδ₁
  set u₁ := Real.exp H₁.criticalExponent
  have hu₁_gt : Real.sqrt q < u₁ := by
    rw [← Real.exp_log (Real.sqrt_pos.mpr hq_pos), Real.log_sqrt hq_pos.le]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hsum_eq : q * u₁⁻¹ + u₁ = q * u₂⁻¹ + u₂ :=
    mul_left_cancel₀ (by positivity : (1 / (2 * d)) ≠ 0)
      (by simpa only [Real.exp_neg] using hρ₁.symm.trans (hρ.trans hρ₂))
  have hfact : (u₁ - u₂) * (u₁ * u₂ - q) = 0 := by
    have hclear : (q * u₁⁻¹ + u₁) * (u₁ * u₂) = (q * u₂⁻¹ + u₂) * (u₁ * u₂) := by rw [hsum_eq]
    have hl : (q * u₁⁻¹ + u₁) * (u₁ * u₂) = q * u₂ + u₁ ^ 2 * u₂ := by
      have : u₁ ≠ 0 := (Real.exp_pos _).ne'; field_simp
    have hr : (q * u₂⁻¹ + u₂) * (u₁ * u₂) = q * u₁ + u₂ ^ 2 * u₁ := by
      have : u₂ ≠ 0 := (Real.exp_pos _).ne'; field_simp
    linarith
  have hprod_gt : q < u₁ * u₂ :=
    (Real.mul_self_sqrt hq_pos.le).symm.trans_lt
      (mul_lt_mul'' hu₁_gt hu₂_gt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  exact Real.exp_injective (sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right (by linarith)))

end CohenGrigorchuk

/-! ### 3. Cohen–Grigorchuk formula for `Subgroup.coSpectralRadius` and `[Nontrivial]` witnesses -/

section CoSpectralRadiusCogrowth

variable {α : Type*}

/-- **Cohen–Grigorchuk Co-Spectral Radius Formula (Subcritical and Critical Regime)**: for
`2 ≤ Fintype.card α` and `H.criticalExponent ≤ (1 / 2) * Real.log (2 * card α - 1)`,
`H.coSpectralRadius (FreeGroup.stdSymmGenSet α) = √(2 * card α - 1) / card α`. -/
theorem cohen_grigorchuk_coSpectralRadius_of_le [Fintype α] (hα : 2 ≤ Fintype.card α)
    (H : Subgroup (FreeGroup α))
    (hδ : H.criticalExponent ≤ (1 / 2 : ℝ) * Real.log (2 * (Fintype.card α : ℝ) - 1)) :
    H.coSpectralRadius (FreeGroup.stdSymmGenSet α) =
      Real.sqrt (2 * (Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ) :=
  (H.tendsto_stdReturnProb_two_mul_rpow (by omega)).limsup_eq.symm.trans
    (cohen_grigorchuk_returnProb_of_le hα H hδ)

/-- **Cohen–Grigorchuk Co-Spectral Radius Formula (Supercritical Regime)**: for
`2 ≤ Fintype.card α` and `(1 / 2) * Real.log (2 * card α - 1) < H.criticalExponent`,
`H.coSpectralRadius (FreeGroup.stdSymmGenSet α)` equals
`(1 / (2 * card α)) * ((2 * card α - 1) * exp (-H.criticalExponent) + exp H.criticalExponent)`. -/
theorem cohen_grigorchuk_coSpectralRadius_of_lt [Fintype α] (hα : 2 ≤ Fintype.card α)
    (H : Subgroup (FreeGroup α))
    (hδ : (1 / 2 : ℝ) * Real.log (2 * (Fintype.card α : ℝ) - 1) < H.criticalExponent) :
    H.coSpectralRadius (FreeGroup.stdSymmGenSet α) =
      (1 / (2 * (Fintype.card α : ℝ))) *
        ((2 * (Fintype.card α : ℝ) - 1) * Real.exp (-H.criticalExponent) +
          Real.exp H.criticalExponent) :=
  (H.tendsto_stdReturnProb_two_mul_rpow (by omega)).limsup_eq.symm.trans
    (cohen_grigorchuk_returnProb_of_lt hα H hδ)

/-- **Cohen–Grigorchuk Co-Spectral Radius Formula**: for `2 ≤ Fintype.card α`
(`q = 2 * card α - 1`, `d = card α`), `H.coSpectralRadius (FreeGroup.stdSymmGenSet α)` equals
`√q / d` when `H.criticalExponent ≤ (1 / 2) * Real.log q`, and
`(1 / (2 * d)) * (q * exp (-H.criticalExponent) + exp H.criticalExponent)` otherwise. -/
theorem cohen_grigorchuk_coSpectralRadius [Fintype α] (hα : 2 ≤ Fintype.card α)
    (H : Subgroup (FreeGroup α)) :
    H.coSpectralRadius (FreeGroup.stdSymmGenSet α) =
      if H.criticalExponent ≤ (1 / 2 : ℝ) * Real.log (2 * (Fintype.card α : ℝ) - 1) then
        Real.sqrt (2 * (Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ)
      else
        (1 / (2 * (Fintype.card α : ℝ))) *
          ((2 * (Fintype.card α : ℝ) - 1) * Real.exp (-H.criticalExponent) +
            Real.exp H.criticalExponent) :=
  (H.tendsto_stdReturnProb_two_mul_rpow (by omega)).limsup_eq.symm.trans
    (cohen_grigorchuk_returnProb hα H)

/-- **Strict-Regime Critical-Exponent Rigidity from Co-Spectral Radius**: if `2 ≤ Fintype.card α`,
`H₁.coSpectralRadius (FreeGroup.stdSymmGenSet α) = H₂.coSpectralRadius (FreeGroup.stdSymmGenSet α)`,
and `(1 / 2) * Real.log (2 * card α - 1) < H₂.criticalExponent`, then
`H₁.criticalExponent = H₂.criticalExponent`. -/
theorem criticalExponent_eq_of_coSpectralRadius_eq [Fintype α] (hα : 2 ≤ Fintype.card α)
    {H₁ H₂ : Subgroup (FreeGroup α)}
    (hρ : H₁.coSpectralRadius (FreeGroup.stdSymmGenSet α) =
      H₂.coSpectralRadius (FreeGroup.stdSymmGenSet α))
    (hδ₂ : (1 / 2 : ℝ) * Real.log (2 * (Fintype.card α : ℝ) - 1) < H₂.criticalExponent) :
    H₁.criticalExponent = H₂.criticalExponent :=
  criticalExponent_eq_of_returnProb_eq hα
    ((H₁.tendsto_stdReturnProb_two_mul_rpow (by omega)).limsup_eq.trans
      (hρ.trans (H₂.tendsto_stdReturnProb_two_mul_rpow (by omega)).limsup_eq.symm))
    hδ₂

/-- **Kesten–Grigorchuk Free-Group Spectral Radius**: for `2 ≤ Fintype.card α`, the trivial
subgroup `⊥` of `FreeGroup α` has standard co-spectral radius `√(2 * card α - 1) / card α`. -/
theorem coSpectralRadius_bot_stdSymmGenSet [Fintype α] (hα : 2 ≤ Fintype.card α) :
    (⊥ : Subgroup (FreeGroup α)).coSpectralRadius (FreeGroup.stdSymmGenSet α) =
      Real.sqrt (2 * (Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ) := by
  refine cohen_grigorchuk_coSpectralRadius_of_le hα ⊥ ?_
  rw [criticalExponent_bot]
  exact mul_nonneg (by positivity)
    (Real.log_nonneg (by linarith [show (2 : ℝ) ≤ (Fintype.card α : ℝ) by exact_mod_cast hα]))

/-- On `[Nontrivial]` `FreeGroup (Fin 2)`, `(⊥ : Subgroup (FreeGroup (Fin 2)))` has standard
co-spectral radius `√3 / 2`. -/
@[simp]
theorem coSpectralRadius_bot_stdSymmGenSet_fin_two :
    (⊥ : Subgroup (FreeGroup (Fin 2))).coSpectralRadius (FreeGroup.stdSymmGenSet (Fin 2)) =
      Real.sqrt 3 / 2 := by
  rw [coSpectralRadius_bot_stdSymmGenSet (by decide)]; norm_num

/-- `[Nontrivial]` cogrowth / co-spectral radius dichotomy witness on `FreeGroup (Fin 2)`:
`⊥` has subcritical exponent `0` and co-spectral radius `√3 / 2 < 1`, whereas the proper nontrivial
subgroup `freeGroupParitySubgroup` has supercritical exponent `Real.log 3` and co-spectral radius
`1`. -/
theorem exists_nontrivial_coSpectralRadius_cogrowth_dichotomy :
    ∃ (H₀ H₁ : Subgroup (FreeGroup (Fin 2))),
      Nontrivial (FreeGroup (Fin 2)) ∧ H₁ ≠ ⊥ ∧ H₁ ≠ ⊤ ∧
        H₀.coSpectralRadius (FreeGroup.stdSymmGenSet (Fin 2)) = Real.sqrt 3 / 2 ∧
        H₁.coSpectralRadius (FreeGroup.stdSymmGenSet (Fin 2)) = 1 ∧
        H₀.criticalExponent = 0 ∧
        H₁.criticalExponent = Real.log 3 :=
  ⟨⊥, freeGroupParitySubgroup, ⟨FreeGroup.of 0, 1, FreeGroup.of_ne_one 0⟩,
    freeGroupParitySubgroup_ne_bot_and_ne_top.1,
    freeGroupParitySubgroup_ne_bot_and_ne_top.2,
    coSpectralRadius_bot_stdSymmGenSet_fin_two,
    coSpectralRadius_freeGroupParitySubgroup_eq_one FreeGroup.stdSymmGenSet_nonempty,
    criticalExponent_bot_fin_two,
    criticalExponent_freeGroupParitySubgroup⟩

end CoSpectralRadiusCogrowth

end Subgroup
