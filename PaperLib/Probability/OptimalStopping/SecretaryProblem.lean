module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm

/-!
# The Classical Rank-Based Secretary Problem

This module develops the finite-horizon rank-based secretary problem (best-choice problem) and its
asymptotic `1 / e` optimal value under standard Lean axioms (Lindley 1961; Dynkin 1963; Gilbert
and Mosteller, *J. Amer. Statist. Assoc.*, 1966; Ferguson, *Statist. Sci.*, 1989). Sequential
arrivals `f : Fin m → α` from a linearly ordered type `α` are observed via prefix relative-order
permutations `ProbabilityTheory.relativeOrderPrefix t f` (`Tuple.sort` of `(f 0, ..., f t)`). We
evaluate every skip-then-record policy `ProbabilityTheory.thresholdRankRule m r`, prove by
backward dynamic programming that `ProbabilityTheory.secretaryOptValue m` is the greatest winning
probability over all behavioral rank-based rules `ProbabilityTheory.RankSecretaryRule m`, and
establish `lim_{m → ∞} secretaryOptValue m = Real.exp (-1)`.

## Main declarations

* `ProbabilityTheory.secretaryThresholdProb`, `ProbabilityTheory.secretaryOptValue`: threshold
  winning probabilities and finite-horizon optimal secretary values.
* `ProbabilityTheory.secretaryPrefix`, `ProbabilityTheory.relativeOrderPrefix`: prefix tuples,
  relative-order permutations, and strict-monotonicity invariance.
* `ProbabilityTheory.RankSecretaryRule`, `ProbabilityTheory.rankSecretaryStopProbAt`,
  `ProbabilityTheory.rankSecretaryWinProb`, `ProbabilityTheory.thresholdRankRule`: behavioral
  rank-based stopping rules and skip-then-record threshold policies.
* `ProbabilityTheory.rankSecretaryWinProb_thresholdRankRule`,
  `ProbabilityTheory.rankSecretaryWinProb_le_secretaryOptValue`,
  `ProbabilityTheory.isGreatest_rankSecretaryWinProb`: threshold evaluation and global optimality.
* `ProbabilityTheory.secretaryOptValue_le_exp_neg_one_add_inv`,
  `ProbabilityTheory.tendsto_secretaryOptValue`: quantitative upper bound and `1 / e` limit.
-/

public section

namespace ProbabilityTheory

/-! ### Threshold winning probabilities and finite-horizon optimal value -/

/-- Winning probability of the `1`-based skip-then-record threshold `r` on horizon `m`: `1 / m`
when `r = 1` (`1 ≤ m`), `((r - 1) / m) * ∑ t ∈ Finset.Icc r m, 1 / (t - 1)` when `2 ≤ r ≤ m`, and
`0` otherwise. -/
noncomputable def secretaryThresholdProb (m r : ℕ) : ℝ :=
  if r < 1 ∨ m < r then 0 else if r = 1 then (m : ℝ)⁻¹
  else ((r - 1 : ℕ) : ℝ) / (m : ℝ) * ∑ t ∈ Finset.Icc r m, ((t - 1 : ℕ) : ℝ)⁻¹

/-- Definitional unfolding of `ProbabilityTheory.secretaryThresholdProb`. -/
theorem secretaryThresholdProb_def (m : ℕ) : secretaryThresholdProb m = fun r ↦
    if r < 1 ∨ m < r then 0 else if r = 1 then (m : ℝ)⁻¹
    else ((r - 1 : ℕ) : ℝ) / (m : ℝ) * ∑ t ∈ Finset.Icc r m, ((t - 1 : ℕ) : ℝ)⁻¹ := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.secretaryThresholdProb`. -/
theorem secretaryThresholdProb_apply (m r : ℕ) : secretaryThresholdProb m r =
    if r < 1 ∨ m < r then 0 else if r = 1 then (m : ℝ)⁻¹
    else ((r - 1 : ℕ) : ℝ) / (m : ℝ) * ∑ t ∈ Finset.Icc r m, ((t - 1 : ℕ) : ℝ)⁻¹ := by rfl

private lemma secretaryThresholdProb_one {m : ℕ} (hm : 1 ≤ m) :
    secretaryThresholdProb m 1 = (m : ℝ)⁻¹ := by
  rw [secretaryThresholdProb_apply, ite_eq_right (by omega), ite_eq_left rfl]

private lemma secretaryThresholdProb_of_two_le {m r : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m) :
    secretaryThresholdProb m r =
      ((r - 1 : ℕ) : ℝ) / (m : ℝ) * ∑ t ∈ Finset.Icc r m, ((t - 1 : ℕ) : ℝ)⁻¹ := by
  rw [secretaryThresholdProb_apply, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Nonnegativity of `secretaryThresholdProb m r`. -/
theorem secretaryThresholdProb_nonneg (m r : ℕ) : 0 ≤ secretaryThresholdProb m r := by
  rw [secretaryThresholdProb_apply]; split_ifs
  · exact le_rfl
  · positivity
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)

private lemma secretaryThresholdProb_le_one (m r : ℕ) : secretaryThresholdProb m r ≤ 1 := by
  by_cases hbad : r < 1 ∨ m < r
  · rw [secretaryThresholdProb_apply, ite_eq_left hbad]; exact zero_le_one
  push Not at hbad; rcases hbad with ⟨hr1, hrm⟩
  by_cases hr_eq : r = 1
  · subst hr_eq; rw [secretaryThresholdProb_one hrm]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hrm)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [secretaryThresholdProb_of_two_le (by omega) hrm, div_mul_eq_mul_div, div_le_one hm_pos,
    Finset.mul_sum]
  exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun t ht ↦ by
    have := (Finset.mem_Icc.mp ht).1
    rw [← div_eq_mul_inv, div_le_one (by exact_mod_cast (by omega : 0 < t - 1))]
    exact_mod_cast (by omega : r - 1 ≤ t - 1)).trans
    (by simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        exact_mod_cast (by omega : m + 1 - r ≤ m))

/-- Optimal finite-horizon classical secretary value
`s_m := max_{1 ≤ r ≤ m} secretaryThresholdProb m r` (with `s_0 = 0`). -/
noncomputable def secretaryOptValue (m : ℕ) : ℝ :=
  if hm : 1 ≤ m then
    (Finset.Icc 1 m).sup' ⟨1, Finset.left_mem_Icc.mpr hm⟩ (secretaryThresholdProb m) else 0

/-- Definitional unfolding of `ProbabilityTheory.secretaryOptValue`. -/
theorem secretaryOptValue_def : secretaryOptValue = fun m ↦ if hm : 1 ≤ m then
    (Finset.Icc 1 m).sup' ⟨1, Finset.left_mem_Icc.mpr hm⟩ (secretaryThresholdProb m) else 0 := by
  rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.secretaryOptValue`. -/
theorem secretaryOptValue_apply (m : ℕ) : secretaryOptValue m = if hm : 1 ≤ m then
    (Finset.Icc 1 m).sup' ⟨1, Finset.left_mem_Icc.mpr hm⟩ (secretaryThresholdProb m) else 0 := by
  rfl

/-- Every valid threshold `1 ≤ r ≤ m` achieves at most `secretaryOptValue m`. -/
theorem secretaryThresholdProb_le_secretaryOptValue {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    secretaryThresholdProb m r ≤ secretaryOptValue m := by
  rw [secretaryOptValue_apply, dite_eq_left (hr1.trans hrm)]
  exact Finset.le_sup' (secretaryThresholdProb m) (Finset.mem_Icc.mpr ⟨hr1, hrm⟩)

/-- Strict positivity of `secretaryOptValue m` on positive horizons `1 ≤ m`. -/
theorem secretaryOptValue_pos {m : ℕ} (hm : 1 ≤ m) : 0 < secretaryOptValue m :=
  (by rw [secretaryThresholdProb_one hm]; positivity : 0 < secretaryThresholdProb m 1).trans_le
    (secretaryThresholdProb_le_secretaryOptValue le_rfl hm)

/-- Upper bound `secretaryOptValue m ≤ 1` for all `m : ℕ`. -/
theorem secretaryOptValue_le_one (m : ℕ) : secretaryOptValue m ≤ 1 := by
  rw [secretaryOptValue_apply]; split_ifs with hm
  · exact Finset.sup'_le _ _ fun r _ ↦ secretaryThresholdProb_le_one m r
  · exact zero_le_one

/-- Degenerate zero-horizon value `secretaryOptValue 0 = 0`. -/
@[simp] theorem secretaryOptValue_zero : secretaryOptValue 0 = 0 := by
  simp [secretaryOptValue_apply]

/-- Single-arrival optimal value `secretaryOptValue 1 = 1`. -/
@[simp] theorem secretaryOptValue_one : secretaryOptValue 1 = 1 :=
  le_antisymm (secretaryOptValue_le_one 1) <| by
    simpa [secretaryThresholdProb_one le_rfl] using
      secretaryThresholdProb_le_secretaryOptValue (m := 1) (r := 1) le_rfl le_rfl

/-- Exact optimal value `secretaryOptValue 2 = 1 / 2`. -/
theorem secretaryOptValue_two : secretaryOptValue 2 = 1 / 2 := by
  refine le_antisymm ?_ (by simpa [secretaryThresholdProb_one (by decide : 1 ≤ 2)] using
    secretaryThresholdProb_le_secretaryOptValue (m := 2) (r := 1) le_rfl (by decide))
  rw [secretaryOptValue_apply, dite_eq_left (by decide)]; refine Finset.sup'_le _ _ fun r hr ↦ ?_
  obtain ⟨_, _⟩ := Finset.mem_Icc.mp hr; rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl
  · rw [secretaryThresholdProb_one (by decide)]; norm_num
  · rw [secretaryThresholdProb_of_two_le le_rfl le_rfl,
      show (Finset.Icc 2 2 : Finset ℕ) = {2} by decide]; norm_num

/-- Exact optimal value `secretaryOptValue 3 = 1 / 2` (attained uniquely at threshold `r = 2`). -/
theorem secretaryOptValue_three : secretaryOptValue 3 = 1 / 2 := by
  have hp2 : secretaryThresholdProb 3 2 = 1 / 2 := by
    rw [secretaryThresholdProb_of_two_le le_rfl (by decide),
      show (Finset.Icc 2 3 : Finset ℕ) = {2, 3} by decide]; norm_num
  refine le_antisymm ?_
    (hp2 ▸ secretaryThresholdProb_le_secretaryOptValue (by decide) (by decide))
  rw [secretaryOptValue_apply, dite_eq_left (by decide)]; refine Finset.sup'_le _ _ fun r hr ↦ ?_
  obtain ⟨_, _⟩ := Finset.mem_Icc.mp hr
  rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl
  · rw [secretaryThresholdProb_one (by decide)]; norm_num
  · exact hp2.le
  · rw [secretaryThresholdProb_of_two_le (by decide) le_rfl,
      show (Finset.Icc 3 3 : Finset ℕ) = {3} by decide]; norm_num

/-! ### Relative-order prefixes and behavioral rank-based secretary rules -/

/-- Prefix `(f 0, ..., f t)` up to `0`-based step `t : Fin m`. -/
def secretaryPrefix {α : Type*} {m : ℕ} (t : Fin m) (f : Fin m → α) : Fin (t.1 + 1) → α :=
  fun s ↦ f ⟨s.1, by omega⟩

/-- Definitional unfolding of `ProbabilityTheory.secretaryPrefix`. -/
theorem secretaryPrefix_def {α : Type*} {m : ℕ} (t : Fin m) (f : Fin m → α) :
    secretaryPrefix t f = fun s ↦ f ⟨s.1, by omega⟩ := by rfl

@[simp, grind =] theorem secretaryPrefix_apply {α : Type*} {m : ℕ} (t : Fin m) (f : Fin m → α)
    (s : Fin (t.1 + 1)) : secretaryPrefix t f s = f ⟨s.1, by omega⟩ := by rfl

/-- Relative order permutation `Tuple.sort (secretaryPrefix t f) : Equiv.Perm (Fin (t.1 + 1))`
observed at step `t : Fin m`. -/
def relativeOrderPrefix {α : Type*} [LinearOrder α] {m : ℕ} (t : Fin m) (f : Fin m → α) :
    Equiv.Perm (Fin (t.1 + 1)) := Tuple.sort (secretaryPrefix t f)

/-- Definitional unfolding of `ProbabilityTheory.relativeOrderPrefix`. -/
theorem relativeOrderPrefix_def {α : Type*} [LinearOrder α] {m : ℕ} (t : Fin m)
    (f : Fin m → α) : relativeOrderPrefix t f = Tuple.sort (secretaryPrefix t f) := by rfl

private lemma sort_last_eq_last_iff {α : Type*} [LinearOrder α] {n : ℕ} (u : Fin (n + 1) → α) :
    Tuple.sort u (Fin.last n) = Fin.last n ↔ ∀ i : Fin (n + 1), u i ≤ u (Fin.last n) := by
  let τ := Tuple.sort u
  refine ⟨fun hlast i ↦ by simpa [τ, hlast] using Tuple.monotone_sort u (Fin.le_last (τ.symm i)),
    fun hmax ↦ le_antisymm (Fin.le_last _) ?_⟩
  let j := τ.symm (Fin.last n)
  have hj1 : u (Fin.last n) ≤ u (τ (Fin.last n)) := by
    simpa [j, τ] using Tuple.monotone_sort u (Fin.le_last j)
  have hj_eq : u (τ j) = u (τ (Fin.last n)) :=
    (by simp [j] : u (τ j) = u (Fin.last n)).trans (le_antisymm hj1 (hmax (τ (Fin.last n))))
  simpa [j, τ] using Tuple.isStable_sort u (Fin.le_last j) hj_eq

/-- Arrival `t` sits at the top sorted slot `Fin.last t.1` of `relativeOrderPrefix t f` if and
only if `f s ≤ f t` for every `s ≤ t`. -/
theorem relativeOrderPrefix_last_eq_last_iff {α : Type*} [LinearOrder α] {m : ℕ} (t : Fin m)
    (f : Fin m → α) :
    relativeOrderPrefix t f (Fin.last t.1) = Fin.last t.1 ↔ ∀ s : Fin m, s ≤ t → f s ≤ f t := by
  rw [relativeOrderPrefix_def, sort_last_eq_last_iff]; refine ⟨fun h s hst ↦ ?_, fun h i ↦ ?_⟩
  · simpa [secretaryPrefix, Fin.last] using h ⟨s.1, Nat.lt_succ_of_le hst⟩
  · simpa [secretaryPrefix, Fin.last] using
      h ⟨i.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.2) t.2⟩
        (Fin.le_def.mpr (Nat.le_of_lt_succ i.2))

private lemma sort_comp_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β] {n : ℕ}
    {g : α → β} (hg : StrictMono g) (u : Fin n → α) : Tuple.sort (g ∘ u) = Tuple.sort u :=
  (Tuple.eq_sort_iff.mpr ⟨hg.monotone.comp (Tuple.monotone_sort u),
    fun _ _ hij hgeq ↦ Tuple.isStable_sort u hij (hg.injective hgeq)⟩).symm

/-- Strictly monotone transformations preserve `relativeOrderPrefix` on injective sequences. -/
theorem relativeOrderPrefix_comp_of_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    {m : ℕ} {g : α → β} (hg : StrictMono g) {f : Fin m → α} (hf : Function.Injective f)
    (t : Fin m) : relativeOrderPrefix t (g ∘ f) = relativeOrderPrefix t f := by
  have hinj : Function.Injective (g ∘ secretaryPrefix t f) := fun _ _ hij ↦
    Fin.ext (Fin.mk.inj_iff.mp (hf (hg.injective hij)))
  exact Equiv.coe_inj.mp <| hinj.comp_left <| Tuple.unique_monotone
    (Tuple.monotone_sort (secretaryPrefix t (g ∘ f)))
    (hg.monotone.comp (Tuple.monotone_sort (secretaryPrefix t f)))

/-- Behavioral randomized rank-based secretary rule on horizon `m`: at each `0`-based step
`t : Fin m`, its conditional stopping probability in `[0, 1]` depends solely on the observed
relative order permutation `Equiv.Perm (Fin (t.1 + 1))` of the first `t + 1` arrivals. -/
@[ext] structure RankSecretaryRule (m : ℕ) where
  /-- Conditional stopping probability at step `t` given the prefix relative order. -/
  stopProb : (t : Fin m) → Equiv.Perm (Fin (t.1 + 1)) → ℝ
  /-- Conditional stopping probabilities lie in `[0, 1]`. -/
  stopProb_mem_Icc : ∀ (t : Fin m) (τ : Equiv.Perm (Fin (t.1 + 1))), stopProb t τ ∈ Set.Icc 0 1

/-- Probability that `π : RankSecretaryRule m` stops at step `t` on sequence `f : Fin m → α`. -/
def rankSecretaryStopProbAt {α : Type*} [LinearOrder α] {m : ℕ} (π : RankSecretaryRule m)
    (f : Fin m → α) (t : Fin m) : ℝ :=
  (∏ s ∈ Finset.univ.filter (· < t), (1 - π.stopProb s (relativeOrderPrefix s f))) *
    π.stopProb t (relativeOrderPrefix t f)

/-- Definitional unfolding of `ProbabilityTheory.rankSecretaryStopProbAt`. -/
theorem rankSecretaryStopProbAt_def {α : Type*} [LinearOrder α] {m : ℕ}
    (π : RankSecretaryRule m) (f : Fin m → α) (t : Fin m) : rankSecretaryStopProbAt π f t =
      (∏ s ∈ Finset.univ.filter (· < t), (1 - π.stopProb s (relativeOrderPrefix s f))) *
        π.stopProb t (relativeOrderPrefix t f) := by rfl

/-- Strictly monotone transformations preserve step stopping probabilities of rank-based rules
on injective sequences. -/
theorem rankSecretaryStopProbAt_comp_of_strictMono {α β : Type*} [LinearOrder α]
    [LinearOrder β] {m : ℕ} (π : RankSecretaryRule m) {g : α → β} (hg : StrictMono g)
    {f : Fin m → α} (hf : Function.Injective f) (t : Fin m) :
    rankSecretaryStopProbAt π (g ∘ f) t = rankSecretaryStopProbAt π f t := by
  simp only [rankSecretaryStopProbAt_def, relativeOrderPrefix_comp_of_strictMono hg hf]

/-- Probability that `π : RankSecretaryRule m` selects the overall maximum element under a
uniformly random arrival permutation `σ : Equiv.Perm (Fin m)` of `Fin m`. -/
noncomputable def rankSecretaryWinProb {m : ℕ} (π : RankSecretaryRule m) : ℝ :=
  ((Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin m), ∑ t : Fin m,
    if (∀ j : Fin m, σ j ≤ σ t) then rankSecretaryStopProbAt π σ t else 0

/-- Definitional unfolding of `ProbabilityTheory.rankSecretaryWinProb`. -/
theorem rankSecretaryWinProb_def {m : ℕ} (π : RankSecretaryRule m) :
    rankSecretaryWinProb π = ((Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹) *
      ∑ σ : Equiv.Perm (Fin m), ∑ t : Fin m,
        if (∀ j : Fin m, σ j ≤ σ t) then rankSecretaryStopProbAt π σ t else 0 := by rfl

/-- Canonical deterministic skip-then-record threshold rule on horizon `m` with `1`-based
threshold `r`: skips steps `t.1 + 1 < r` and stops with probability `1` from `r ≤ t.1 + 1` onward
whenever the current arrival is the prefix maximum (`τ (Fin.last t.1) = Fin.last t.1`). -/
def thresholdRankRule (m r : ℕ) : RankSecretaryRule m where
  stopProb t τ := if r ≤ t.1 + 1 ∧ τ (Fin.last t.1) = Fin.last t.1 then 1 else 0
  stopProb_mem_Icc _ _ := by split_ifs <;> simp

@[simp, grind =] theorem thresholdRankRule_stopProb (m r : ℕ) (t : Fin m)
    (τ : Equiv.Perm (Fin (t.1 + 1))) : (thresholdRankRule m r).stopProb t τ =
      if r ≤ t.1 + 1 ∧ τ (Fin.last t.1) = Fin.last t.1 then 1 else 0 := by rfl

/-! ### Exact threshold winning probability and global optimality -/

private noncomputable def insertLastPerm {k : ℕ} (i : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (k + 1)) :=
  Equiv.ofBijective (Fin.lastCases i (i.succAbove ∘ σ)) <| by
    rw [Fintype.bijective_iff_injective_and_card]; refine ⟨fun a b hab ↦ ?_, rfl⟩
    induction a using Fin.lastCases <;> induction b using Fin.lastCases
    · rfl
    · simp at hab
    · simp at hab
    · exact congrArg Fin.castSucc
        (σ.injective ((Fin.strictMono_succAbove i).injective (by simpa using hab)))

@[simp] private lemma insertLastPerm_last {k : ℕ} (i : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) :
    insertLastPerm i σ (Fin.last k) = i := by simp [insertLastPerm]

@[simp] private lemma insertLastPerm_castSucc {k : ℕ} (i : Fin (k + 1)) (σ : Equiv.Perm (Fin k))
    (j : Fin k) : insertLastPerm i σ j.castSucc = i.succAbove (σ j) := by simp [insertLastPerm]

private noncomputable def insertLastPermEquiv (k : ℕ) :
    Fin (k + 1) × Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin (k + 1)) :=
  Equiv.ofBijective (fun p ↦ insertLastPerm p.1 p.2) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun ⟨i, σ⟩ ⟨i', σ'⟩ h ↦ ?_, by rw [Fintype.card_prod, Fintype.card_perm,
      Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, Nat.factorial_succ]⟩
    obtain rfl : i = i' := by simpa using congr($h (Fin.last k))
    exact Prod.ext rfl (Equiv.ext fun j ↦
      (Fin.strictMono_succAbove i).injective (by simpa using congr($h j.castSucc)))

@[simp] private lemma insertLastPermEquiv_apply (k : ℕ) (p : Fin (k + 1) × Equiv.Perm (Fin k)) :
    insertLastPermEquiv k p = insertLastPerm p.1 p.2 := by simp [insertLastPermEquiv]

private lemma relativeOrderPrefix_castSucc_insertLastPerm {k : ℕ} (i : Fin (k + 1))
    (σ : Equiv.Perm (Fin k)) (s : Fin k) :
    relativeOrderPrefix s.castSucc (insertLastPerm i σ) = relativeOrderPrefix s σ := by
  have hpref : secretaryPrefix s.castSucc (insertLastPerm i σ) =
      i.succAbove ∘ secretaryPrefix s σ := funext fun r ↦
    insertLastPerm_castSucc i σ ⟨r.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ r.2) s.2⟩
  rw [relativeOrderPrefix_def, relativeOrderPrefix_def, hpref]
  exact sort_comp_strictMono (Fin.strictMono_succAbove i) (secretaryPrefix s σ)

private lemma forall_le_insertLastPerm_last_iff {k : ℕ} (i : Fin (k + 1))
    (σ : Equiv.Perm (Fin k)) :
    (∀ j : Fin (k + 1), insertLastPerm i σ j ≤ insertLastPerm i σ (Fin.last k)) ↔
      i = Fin.last k := by
  rw [insertLastPerm_last]
  exact ⟨fun h ↦ le_antisymm (Fin.le_last i) (by simpa using h ((insertLastPerm i σ).symm
    (Fin.last k))), fun h _ ↦ h ▸ Fin.le_last _⟩

private lemma forall_le_insertLastPerm_castSucc_iff {k : ℕ} (i : Fin (k + 1))
    (σ : Equiv.Perm (Fin k)) (s : Fin k) :
    (∀ j : Fin (k + 1), insertLastPerm i σ j ≤ insertLastPerm i σ s.castSucc) ↔
      i ≠ Fin.last k ∧ ∀ j : Fin k, σ j ≤ σ s := by
  have hk_pos : 0 < k := Nat.zero_lt_of_lt s.2
  rw [insertLastPerm_castSucc]
  refine ⟨fun h ↦ ⟨fun hi ↦ ?_, fun j ↦ (Fin.strictMono_succAbove i).le_iff_le.mp
    (by simpa using h j.castSucc)⟩, fun ⟨hi, hs⟩ ↦ ?_⟩
  · subst hi; exact (not_lt_of_ge (insertLastPerm_last (Fin.last k) σ ▸ h (Fin.last k)))
      (by simp [Fin.succAbove_last])
  · have hσtop : (σ s).1 = k - 1 := by
      have hge : k - 1 ≤ (σ s).1 := by simpa [Fin.le_def] using hs (σ.symm ⟨k - 1, by omega⟩)
      omega
    have hi_lt : i.1 < k := by
      simpa [Fin.lt_def, Fin.last] using lt_of_le_of_ne (Fin.le_last i) hi
    have hlast : i.succAbove (σ s) = Fin.last k := by
      ext; rw [Fin.succAbove]; split_ifs with hcmp
      · simp only [Fin.lt_def, Fin.val_castSucc, hσtop] at hcmp; omega
      · simp only [Fin.val_succ, Fin.val_last, hσtop]; omega
    rw [hlast]; exact fun _ ↦ Fin.le_last _

private def stopProbOnPrefix {α : Type*} [LinearOrder α] {m : ℕ} (π : RankSecretaryRule m)
    (k : ℕ) (hk : k + 1 ≤ m) (u : Fin (k + 1) → α) : ℝ :=
  (∏ s : Fin k, (1 - π.stopProb ⟨s.1, by omega⟩ (relativeOrderPrefix s.castSucc u))) *
    π.stopProb ⟨k, hk⟩ (Tuple.sort u)

private lemma stopProbOnPrefix_comp_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    {m : ℕ} (π : RankSecretaryRule m) (k : ℕ) (hk : k + 1 ≤ m) {g : α → β} (hg : StrictMono g)
    (u : Fin (k + 1) → α) : stopProbOnPrefix π k hk (g ∘ u) = stopProbOnPrefix π k hk u := by
  dsimp only [stopProbOnPrefix, relativeOrderPrefix]; rw [sort_comp_strictMono hg]; congr 1
  exact Finset.prod_congr rfl fun s _ ↦
    congrArg (1 - π.stopProb _ ·) (sort_comp_strictMono hg (secretaryPrefix s.castSucc u))

private noncomputable def stepWinAvg {m : ℕ} (π : RankSecretaryRule m) (k : ℕ) (hk : k + 1 ≤ m)
    (n : ℕ) (hn : k + 1 ≤ n) : ℝ :=
  ((n.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin n), if (∀ j : Fin n, σ j ≤ σ ⟨k, hn⟩) then
    stopProbOnPrefix π k hk (fun r : Fin (k + 1) ↦ σ ⟨r.1, by omega⟩) else 0

private lemma stepWinAvg_succ {m : ℕ} (π : RankSecretaryRule m) (k : ℕ) (hk : k + 1 ≤ m)
    (n : ℕ) (hn : k + 1 ≤ n) :
    stepWinAvg π k hk (n + 1) (by omega) = ((n : ℝ) / (n + 1)) * stepWinAvg π k hk n hn := by
  rw [stepWinAvg, ← Equiv.sum_comp (insertLastPermEquiv n), Fintype.sum_prod_type]
  simp only [insertLastPermEquiv_apply]
  have hk_cast : (⟨k, by omega⟩ : Fin (n + 1)) = (⟨k, hn⟩ : Fin n).castSucc := rfl
  rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun _ _ ↦ ite_eq_right <| by
    rw [hk_cast, forall_le_insertLastPerm_castSucc_iff]; exact fun ⟨h, _⟩ ↦ h rfl), add_zero]
  trans (((n + 1).factorial : ℝ)⁻¹ * ∑ _j : Fin n, ∑ σ' : Equiv.Perm (Fin n),
    if (∀ l, σ' l ≤ σ' ⟨k, hn⟩) then
      stopProbOnPrefix π k hk (fun r ↦ σ' ⟨r.1, by omega⟩) else 0)
  · congr 1; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun σ' _ ↦ ?_
    have hpref : (fun r : Fin (k + 1) ↦ insertLastPerm j.castSucc σ' ⟨r.1, by omega⟩) =
        j.castSucc.succAbove ∘ fun r : Fin (k + 1) ↦ σ' ⟨r.1, by omega⟩ :=
      funext fun r ↦ insertLastPerm_castSucc _ _ ⟨r.1, Nat.lt_of_lt_of_le r.2 hn⟩
    rw [hk_cast, hpref, stopProbOnPrefix_comp_strictMono π k hk
      (Fin.strictMono_succAbove j.castSucc)]
    exact if_congr ((forall_le_insertLastPerm_castSucc_iff _ _ _).trans
      (and_iff_right (Fin.castSucc_ne_last j))) rfl rfl
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, stepWinAvg,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [(by positivity : (n : ℝ) + 1 ≠ 0),
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : ℝ) ≠ 0)]

private lemma stepWinAvg_eq {m : ℕ} (π : RankSecretaryRule m) (k : ℕ) (hk : k + 1 ≤ m)
    (n : ℕ) (hn : k + 1 ≤ n) :
    stepWinAvg π k hk n hn = ((k + 1 : ℝ) / n) * stepWinAvg π k hk (k + 1) le_rfl := by
  induction n, hn using Nat.le_induction with
  | base => push_cast; rw [div_self (by positivity), one_mul]
  | succ d hd ih =>
    rw [stepWinAvg_succ π k hk d hd, ih]; push_cast
    field_simp [(by exact_mod_cast (by omega : d ≠ 0) : (d : ℝ) ≠ 0),
      (by positivity : (d : ℝ) + 1 ≠ 0)]

private def prefixReachProb {m : ℕ} (π : RankSecretaryRule m) (k : ℕ)
    (σ : Equiv.Perm (Fin k)) : ℝ :=
  if hk : k ≤ m then
    ∏ s : Fin k, (1 - π.stopProb ⟨s.1, by omega⟩ (relativeOrderPrefix s σ)) else 0

private noncomputable def reachPotential {m : ℕ} (π : RankSecretaryRule m) (U : ℕ → ℝ) (k : ℕ) :
    ℝ := U k * (k.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), prefixReachProb π k σ

private lemma reachPotential_sub_stepWinAvg {m : ℕ} (π : RankSecretaryRule m) (U : ℕ → ℝ)
    {k : ℕ} (hk : k < m) :
    reachPotential π U k - reachPotential π U (k + 1) - stepWinAvg π k hk m hk =
      (k.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), prefixReachProb π k σ *
        (U k - (k + 1 : ℝ)⁻¹ *
          ((π.stopProb ⟨k, hk⟩ (Tuple.sort (insertLastPerm (Fin.last k) σ)) * ((k + 1 : ℝ) / m) +
            (1 - π.stopProb ⟨k, hk⟩ (Tuple.sort (insertLastPerm (Fin.last k) σ))) * U (k + 1)) +
            ∑ j : Fin k, (1 - π.stopProb ⟨k, hk⟩
              (Tuple.sort (insertLastPerm j.castSucc σ))) * U (k + 1))) := by
  have hk1_le : k + 1 ≤ m := hk
  have hlast_eq : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hw : stepWinAvg π k hk m hk = (k.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k),
      prefixReachProb π k σ * ((m : ℝ)⁻¹ *
        π.stopProb ⟨k, hk⟩ (Tuple.sort (insertLastPerm (Fin.last k) σ))) := by
    rw [stepWinAvg_eq π k hk m hk, stepWinAvg, ← Equiv.sum_comp (insertLastPermEquiv k),
      Fintype.sum_prod_type]; simp only [insertLastPermEquiv_apply, hlast_eq]
    rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun _ _ ↦
      ite_eq_right ((forall_le_insertLastPerm_last_iff _ _).not.mpr (Fin.castSucc_ne_last j)),
      zero_add, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hfn : (fun r : Fin (k + 1) ↦ insertLastPerm (Fin.last k) σ ⟨r.1, r.2⟩) =
        ⇑(insertLastPerm (Fin.last k) σ) := rfl
    rw [ite_eq_left ((forall_le_insertLastPerm_last_iff _ _).mpr rfl), hfn,
      prefixReachProb, dite_eq_left hk.le]
    simp only [stopProbOnPrefix, relativeOrderPrefix_castSucc_insertLastPerm]
    field_simp [hk1, hm_ne, hfac]
  have hp : reachPotential π U (k + 1) = (k.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k),
      prefixReachProb π k σ * ((k + 1 : ℝ)⁻¹ * ∑ i : Fin (k + 1),
        (1 - π.stopProb ⟨k, hk⟩ (Tuple.sort (insertLastPerm i σ))) * U (k + 1)) := by
    rw [reachPotential, ← Equiv.sum_comp (insertLastPermEquiv k), Fintype.sum_prod_type,
      Finset.sum_comm]; simp only [insertLastPermEquiv_apply]
    have hprod (σ : Equiv.Perm (Fin k)) (i : Fin (k + 1)) :
        prefixReachProb π (k + 1) (insertLastPerm i σ) = prefixReachProb π k σ *
          (1 - π.stopProb ⟨k, hk⟩ (Tuple.sort (insertLastPerm i σ))) := by
      rw [prefixReachProb, dite_eq_left hk1_le, prefixReachProb, dite_eq_left hk.le,
        Fin.prod_univ_castSucc]
      exact congrArg (· * _) (Finset.prod_congr rfl fun s _ ↦ by
        rw [relativeOrderPrefix_castSucc_insertLastPerm]; rfl)
    simp_rw [hprod]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [reachPotential, hw, hp, mul_comm (U k), mul_assoc, Finset.mul_sum (s := Finset.univ)
    (a := U k), ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [Fin.sum_univ_castSucc]
  set S := ∑ j : Fin k,
    (1 - π.stopProb ⟨k, hk⟩ (Tuple.sort (insertLastPerm j.castSucc σ))) * U (k + 1)
  field_simp [hk1, hm_ne]; ring

private lemma rankSecretaryWinProb_eq_sum_stepWinAvg {m : ℕ} (π : RankSecretaryRule m) :
    rankSecretaryWinProb π = ∑ t : Fin m, stepWinAvg π t.1 t.2 m t.2 := by
  rw [rankSecretaryWinProb_def, Fintype.card_perm, Fintype.card_fin, Finset.sum_comm,
    Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [stepWinAvg]; congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1; rw [rankSecretaryStopProbAt_def, stopProbOnPrefix]; congr 1
  exact Finset.prod_bij (fun (s : Fin m) (hs : s ∈ Finset.univ.filter (· < t)) ↦
    (⟨s.1, (Finset.mem_filter.mp hs).2⟩ : Fin t.1)) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ hab ↦ Fin.ext (Fin.mk.inj_iff.mp hab))
    (fun b _ ↦ ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
    (fun _ _ ↦ by congr 2)

private lemma sum_Ico_sub_real (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ d hd ih => rw [Finset.sum_Ico_succ_top hd, ih]; ring

private lemma sum_reachPotential_sub {m : ℕ} (π : RankSecretaryRule m) (U : ℕ → ℝ)
    (hUm : U m = 0) :
    (∑ t : Fin m, (reachPotential π U t.1 - reachPotential π U (t.1 + 1))) = U 0 := by
  have hbij : (∑ t : Fin m, (reachPotential π U t.1 - reachPotential π U (t.1 + 1))) =
      ∑ k ∈ Finset.Ico 0 m, -(reachPotential π U (k + 1) - reachPotential π U k) :=
    Finset.sum_bij (fun (t : Fin m) _ ↦ t.1) (fun t _ ↦ Finset.mem_Ico.mpr ⟨Nat.zero_le _, t.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ by ring)
  rw [hbij, Finset.sum_neg_distrib, sum_Ico_sub_real _ (Nat.zero_le m)]
  simp [reachPotential, prefixReachProb, hUm]

private lemma sum_Icc_sub_one_inv_eq_Ico {m r : ℕ} (hr : 2 ≤ r) :
    ∑ t ∈ Finset.Icc r m, ((t - 1 : ℕ) : ℝ)⁻¹ = ∑ k ∈ Finset.Ico (r - 1) m, (k : ℝ)⁻¹ :=
  Finset.sum_bij (fun t _ ↦ t - 1)
    (fun _ ht ↦ by
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp ht; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun _ ha _ hb _ ↦ by
      have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega)
    (fun k hk ↦ by
      obtain ⟨_, _⟩ := Finset.mem_Ico.mp hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩) (fun _ _ ↦ rfl)

private lemma secretaryThresholdProb_step_rec {m k : ℕ} (hk : k < m) :
    secretaryThresholdProb m (k + 1) =
      ((k + 1 : ℝ)⁻¹) * ((k + 1 : ℝ) / m + (k : ℝ) * secretaryThresholdProb m (k + 2)) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [secretaryThresholdProb_one (by omega)]; norm_num
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  by_cases hkm : k + 1 = m
  · subst hkm
    rw [secretaryThresholdProb_of_two_le (by omega) le_rfl, Finset.Icc_self, Finset.sum_singleton,
      show k + 1 - 1 = k by omega, secretaryThresholdProb_apply, ite_eq_left (by omega)]
    push_cast; field_simp [hk_pos.ne', hk1]; ring
  · rw [secretaryThresholdProb_of_two_le (by omega) hk,
      secretaryThresholdProb_of_two_le (by omega) (by omega),
      sum_Icc_sub_one_inv_eq_Ico (by omega), sum_Icc_sub_one_inv_eq_Ico (by omega),
      show k + 1 - 1 = k by omega, show k + 2 - 1 = k + 1 by omega,
      ← Finset.insert_Ico_add_one_left_eq_Ico hk,
      Finset.sum_insert (by rw [Finset.mem_Ico]; omega)]
    push_cast; field_simp [hk_pos.ne', hk1]

/-- Exact winning probability of the `1`-based skip-then-record threshold policy
`thresholdRankRule m r` (`1 ≤ r ≤ m`) under a uniformly random arrival permutation. -/
theorem rankSecretaryWinProb_thresholdRankRule {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    rankSecretaryWinProb (thresholdRankRule m r) = secretaryThresholdProb m r := by
  let π := thresholdRankRule m r
  let U : ℕ → ℝ := fun k ↦ secretaryThresholdProb m (max r (k + 1))
  have hstep (t : Fin m) : stepWinAvg π t.1 t.2 m t.2 =
      reachPotential π U t.1 - reachPotential π U (t.1 + 1) := by
    rcases t with ⟨k, hk⟩; dsimp only; symm; rw [← sub_eq_zero, reachPotential_sub_stepWinAvg]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ ↦ mul_eq_zero_of_right _ ?_)
    have hlast : Tuple.sort (insertLastPerm (Fin.last k) σ) (Fin.last k) = Fin.last k := by
      rw [sort_last_eq_last_iff, forall_le_insertLastPerm_last_iff]
    have h0 (j : Fin k) : π.stopProb ⟨k, hk⟩ (Tuple.sort (insertLastPerm j.castSucc σ)) = 0 := by
      rw [thresholdRankRule_stopProb]
      exact ite_eq_right fun ⟨_, h⟩ ↦ Fin.castSucc_ne_last j
        ((forall_le_insertLastPerm_last_iff _ _).mp ((sort_last_eq_last_iff _).mp h))
    have h1 : π.stopProb ⟨k, hk⟩ (Tuple.sort (insertLastPerm (Fin.last k) σ)) =
        if r ≤ k + 1 then 1 else 0 := by
      rw [thresholdRankRule_stopProb]; simp only [hlast, and_true]
    simp_rw [h0, h1, sub_eq_zero]
    by_cases hrk : r ≤ k + 1
    · dsimp only [U]; rw [Nat.max_eq_right hrk, Nat.max_eq_right (by omega : r ≤ k + 2),
        secretaryThresholdProb_step_rec hk, ite_eq_left hrk]
      simp only [sub_zero, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_self, zero_mul, add_zero]
    · dsimp only [U]; rw [Nat.max_eq_left (by omega : k + 1 ≤ r),
        Nat.max_eq_left (by omega : k + 2 ≤ r), ite_eq_right hrk]
      simp only [sub_zero, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, zero_mul, zero_add]
      field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; ring
  have hUm : U m = 0 := by
    dsimp only [U]; rw [Nat.max_eq_right (by omega : r ≤ m + 1), secretaryThresholdProb_apply,
      ite_eq_left (Or.inr (Nat.lt_succ_self m))]
  rw [rankSecretaryWinProb_eq_sum_stepWinAvg, Finset.sum_congr rfl fun t _ ↦ hstep t,
    sum_reachPotential_sub π U hUm]; dsimp only [U]; rw [Nat.max_eq_left hr1]

private noncomputable def secBellman (m k : ℕ) : ℝ :=
  if k < m then ((k + 1 : ℝ)⁻¹) *
    (max ((k + 1 : ℝ) / m) (secBellman m (k + 1)) + (k : ℝ) * secBellman m (k + 1)) else 0
termination_by m - k

private lemma secBellman_nonneg (m k : ℕ) : 0 ≤ secBellman m k := by
  rw [secBellman]; split_ifs with hlt
  · have hmax := (secBellman_nonneg m (k + 1)).trans (le_max_right ((k + 1 : ℝ) / m) _)
    have := secBellman_nonneg m (k + 1); positivity
  · exact le_rfl
termination_by m - k

private lemma secBellman_anti (m : ℕ) : Antitone (secBellman m) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  by_cases hlt : k < m
  · conv_rhs => rw [secBellman, ite_eq_left hlt]
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    have hmax := le_max_right ((k + 1 : ℝ) / m) (secBellman m (k + 1))
    calc secBellman m (k + 1)
        = ((k + 1 : ℝ)⁻¹) * (secBellman m (k + 1) + (k : ℝ) * secBellman m (k + 1)) := by
            field_simp [hk1.ne']; ring
      _ ≤ _ := by gcongr
  · rw [secBellman, ite_eq_right (by omega), secBellman, ite_eq_right hlt]

private lemma exists_threshold_secBellman_eq {m : ℕ} (hm : 1 ≤ m) :
    ∃ r ∈ Finset.Icc 1 m, secBellman m 0 = secretaryThresholdProb m r := by
  classical
  let S := (Finset.Icc 1 m).filter fun r ↦ secBellman m r ≤ (r : ℝ) / m
  have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, le_rfl⟩, by
    rw [secBellman, ite_eq_right (lt_irrefl m)]; positivity⟩
  let rStar := S.min' ⟨m, hmS⟩
  obtain ⟨hrIcc, hr_le⟩ := Finset.mem_filter.mp (Finset.min'_mem S ⟨m, hmS⟩)
  obtain ⟨hr1, _⟩ := Finset.mem_Icc.mp hrIcc; refine ⟨rStar, hrIcc, ?_⟩
  suffices hmatch : ∀ k ≤ m, secBellman m k = secretaryThresholdProb m (max rStar (k + 1)) by
    have h0 := hmatch 0 (Nat.zero_le m); rwa [Nat.max_eq_left hr1] at h0
  intro k hkm; induction d : m - k using Nat.strong_induction_on generalizing k with
  | _ d ih =>
    subst d; rw [secBellman]; split_ifs with hlt
    · have hrec := ih (m - (k + 1)) (by omega) (k + 1) hlt rfl
      by_cases hrk : rStar ≤ k + 1
      · have hdom : secBellman m (k + 1) ≤ (k + 1 : ℝ) / m :=
          (secBellman_anti m hrk).trans (hr_le.trans (by gcongr; exact_mod_cast hrk))
        rw [max_eq_left hdom, hrec, Nat.max_eq_right hrk,
          Nat.max_eq_right (by omega : rStar ≤ k + 2), secretaryThresholdProb_step_rec hlt]
      · have hnotS : k + 1 ∉ S := fun hmem ↦ hrk (Finset.min'_le S (k + 1) hmem)
        have hgt : (k + 1 : ℝ) / m < secBellman m (k + 1) := by
          by_contra hle; push Not at hle
          exact hnotS (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, hlt⟩, by simpa using hle⟩)
        rw [max_eq_right hgt.le, hrec, Nat.max_eq_left (by omega : k + 1 ≤ rStar),
          Nat.max_eq_left (by omega : k + 2 ≤ rStar)]
        field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; ring
    · obtain rfl : k = m := by omega
      rw [Nat.max_eq_right (by omega : rStar ≤ k + 1), secretaryThresholdProb_apply,
        ite_eq_left (Or.inr (Nat.lt_succ_self k))]

/-- Global optimality: on any horizon `1 ≤ m`, no behavioral randomized rank-based secretary rule
exceeds `secretaryOptValue m`. -/
theorem rankSecretaryWinProb_le_secretaryOptValue {m : ℕ} (hm : 1 ≤ m)
    (π : RankSecretaryRule m) : rankSecretaryWinProb π ≤ secretaryOptValue m := by
  let U := secBellman m
  have hstep (t : Fin m) : stepWinAvg π t.1 t.2 m t.2 ≤
      reachPotential π U t.1 - reachPotential π U (t.1 + 1) := by
    rcases t with ⟨k, hk⟩; dsimp only; rw [← sub_nonneg, reachPotential_sub_stepWinAvg]
    refine mul_nonneg (by positivity)
      (Finset.sum_nonneg fun σ _ ↦ mul_nonneg ?_ (sub_nonneg.mpr ?_))
    · rw [prefixReachProb, dite_eq_left hk.le]
      exact Finset.prod_nonneg fun s _ ↦ sub_nonneg.mpr (π.stopProb_mem_Icc _ _).2
    · conv_rhs => dsimp only [U]; rw [secBellman, ite_eq_left hk]
      let τL := Tuple.sort (insertLastPerm (Fin.last k) σ)
      have ⟨hp0, hp1⟩ := π.stopProb_mem_Icc ⟨k, hk⟩ τL
      have hlast : π.stopProb ⟨k, hk⟩ τL * ((k + 1 : ℝ) / m) +
          (1 - π.stopProb ⟨k, hk⟩ τL) * U (k + 1) ≤ max ((k + 1 : ℝ) / m) (U (k + 1)) := by
        nlinarith [le_max_left ((k + 1 : ℝ) / m) (U (k + 1)),
          le_max_right ((k + 1 : ℝ) / m) (U (k + 1))]
      have hcast : ∑ j : Fin k,
          (1 - π.stopProb ⟨k, hk⟩ (Tuple.sort (insertLastPerm j.castSucc σ))) * U (k + 1) ≤
          (k : ℝ) * U (k + 1) :=
        (Finset.sum_le_sum (g := fun _ ↦ U (k + 1)) fun j _ ↦ by
          simpa using mul_le_mul_of_nonneg_right (sub_le_self 1 (π.stopProb_mem_Icc _ _).1)
            (secBellman_nonneg m (k + 1))).trans_eq (by simp)
      exact mul_le_mul_of_nonneg_left (add_le_add hlast hcast) (by positivity)
  have hUm : U m = 0 := by dsimp only [U]; rw [secBellman, ite_eq_right (lt_irrefl m)]
  obtain ⟨r, hrIcc, hbell⟩ := exists_threshold_secBellman_eq hm
  obtain ⟨hr1, hrm⟩ := Finset.mem_Icc.mp hrIcc
  calc rankSecretaryWinProb π = ∑ t : Fin m, stepWinAvg π t.1 t.2 m t.2 :=
        rankSecretaryWinProb_eq_sum_stepWinAvg π
    _ ≤ ∑ t : Fin m, (reachPotential π U t.1 - reachPotential π U (t.1 + 1)) :=
        Finset.sum_le_sum fun t _ ↦ hstep t
    _ = secretaryThresholdProb m r := (sum_reachPotential_sub π U hUm).trans hbell
    _ ≤ secretaryOptValue m := secretaryThresholdProb_le_secretaryOptValue hr1 hrm

/-- For `1 ≤ m`, `secretaryOptValue m` is the greatest winning probability attainable over all
behavioral randomized rank-based secretary rules `RankSecretaryRule m`. -/
theorem isGreatest_rankSecretaryWinProb {m : ℕ} (hm : 1 ≤ m) :
    IsGreatest (Set.range (rankSecretaryWinProb (m := m))) (secretaryOptValue m) := by
  obtain ⟨r, hr, hreq⟩ :=
    Finset.exists_mem_eq_sup' ⟨1, Finset.left_mem_Icc.mpr hm⟩ (secretaryThresholdProb m)
  obtain ⟨hr1, hrm⟩ := Finset.mem_Icc.mp hr
  have hopt : secretaryThresholdProb m r = secretaryOptValue m := by
    rw [secretaryOptValue_apply, dite_eq_left hm, hreq]
  exact ⟨⟨thresholdRankRule m r, (rankSecretaryWinProb_thresholdRankRule hr1 hrm).trans hopt⟩,
    by rintro _ ⟨π, rfl⟩; exact rankSecretaryWinProb_le_secretaryOptValue hm π⟩

/-! ### Logarithmic harmonic tail bounds and the `1 / e` limit -/

private lemma inv_add_one_le_log_sub {x : ℝ} (hx : 0 < x) :
    (x + 1)⁻¹ ≤ Real.log (x + 1) - Real.log x := by
  have hx1 : 0 < x + 1 := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx hx1)
  rw [Real.log_div hx.ne' hx1.ne'] at hlog
  linarith [show x / (x + 1) - 1 = -(x + 1)⁻¹ by field_simp [hx1.ne']; ring]

private lemma log_sub_le_inv {x : ℝ} (hx : 0 < x) : Real.log (x + 1) - Real.log x ≤ x⁻¹ := by
  have hx1 : 0 < x + 1 := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx1 hx)
  rw [Real.log_div hx1.ne' hx.ne'] at hlog
  linarith [show (x + 1) / x - 1 = x⁻¹ by field_simp [hx.ne']; ring]

private lemma neg_mul_log_le_secretaryThresholdProb {m r : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m) :
    -(((r - 1 : ℕ) : ℝ) / m) * Real.log (((r - 1 : ℕ) : ℝ) / m) ≤
      secretaryThresholdProb m r := by
  have hr1_pos : (0 : ℝ) < (r - 1 : ℕ) := by exact_mod_cast (by omega : 0 < r - 1)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [secretaryThresholdProb_of_two_le hr hrm, sum_Icc_sub_one_inv_eq_Ico hr,
    show -(((r - 1 : ℕ) : ℝ) / m) * Real.log (((r - 1 : ℕ) : ℝ) / m) =
      (((r - 1 : ℕ) : ℝ) / m) * (Real.log (m : ℝ) - Real.log ((r - 1 : ℕ) : ℝ)) by
        rw [Real.log_div hr1_pos.ne' hm_pos.ne']; ring]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hr1_pos.le hm_pos.le)
  rw [← sum_Ico_sub_real (fun k ↦ Real.log (k : ℝ)) (by omega : r - 1 ≤ m)]
  exact Finset.sum_le_sum fun k hk ↦ by
    have := (Finset.mem_Ico.mp hk).1
    simpa [Nat.cast_add, Nat.cast_one] using log_sub_le_inv (by exact_mod_cast (by omega : 0 < k))

private lemma secretaryThresholdProb_le_inv_sub_mul_log {m r : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m) :
    secretaryThresholdProb m r ≤
      (m : ℝ)⁻¹ - (((r - 1 : ℕ) : ℝ) / m) * Real.log (((r - 1 : ℕ) : ℝ) / m) := by
  have hr1_pos : (0 : ℝ) < (r - 1 : ℕ) := by exact_mod_cast (by omega : 0 < r - 1)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [secretaryThresholdProb_of_two_le hr hrm, sum_Icc_sub_one_inv_eq_Ico hr,
    ← Finset.insert_Ico_add_one_left_eq_Ico (by omega : r - 1 < m), Finset.sum_insert (by simp)]
  have hprev (b : ℕ) (hrb : r ≤ b) : ∑ k ∈ Finset.Ico r b,
      (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) =
      Real.log ((b - 1 : ℕ) : ℝ) - Real.log ((r - 1 : ℕ) : ℝ) := by
    induction b, hrb using Nat.le_induction with
    | base => simp
    | succ d hd ih => rw [Finset.sum_Ico_succ_top hd, ih, show d + 1 - 1 = d by omega]; ring
  have htail_le : ∑ k ∈ Finset.Ico (r - 1 + 1) m, (k : ℝ)⁻¹ ≤
      Real.log (m : ℝ) - Real.log ((r - 1 : ℕ) : ℝ) := by
    rw [show r - 1 + 1 = r by omega]
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
      ((hprev m hrm).le.trans (sub_le_sub_right ?_ _))
    · have := (Finset.mem_Ico.mp hk).1
      have h := inv_add_one_le_log_sub (x := ((k - 1 : ℕ) : ℝ))
        (by exact_mod_cast (by omega : 0 < k - 1))
      rwa [show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by exact_mod_cast (by omega : k - 1 + 1 = k)] at h
    · exact Real.log_le_log (by exact_mod_cast (by omega : 0 < m - 1))
        (by exact_mod_cast (by omega : m - 1 ≤ m))
  calc (((r - 1 : ℕ) : ℝ) / m) * (((r - 1 : ℕ) : ℝ)⁻¹ + ∑ k ∈ Finset.Ico (r - 1 + 1) m, (k : ℝ)⁻¹)
      ≤ (((r - 1 : ℕ) : ℝ) / m) *
          (((r - 1 : ℕ) : ℝ)⁻¹ + (Real.log (m : ℝ) - Real.log ((r - 1 : ℕ) : ℝ))) := by gcongr
    _ = (m : ℝ)⁻¹ - (((r - 1 : ℕ) : ℝ) / m) * Real.log (((r - 1 : ℕ) : ℝ) / m) := by
          rw [Real.log_div hr1_pos.ne' hm_pos.ne']; field_simp [hr1_pos.ne', hm_pos.ne']; ring

private lemma neg_mul_log_le_exp_neg_one {x : ℝ} (hx : 0 < x) :
    -x * Real.log x ≤ Real.exp (-1) := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-1)) hx)
  rw [Real.log_div (Real.exp_ne_zero _) hx.ne', Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left (by linarith : -Real.log x ≤ Real.exp (-1) / x) hx.le
  rw [mul_div_cancel₀ _ hx.ne'] at hmul; linarith

/-- Non-asymptotic upper bound `secretaryOptValue m ≤ e⁻¹ + 1 / m` for every `1 ≤ m`. -/
theorem secretaryOptValue_le_exp_neg_one_add_inv {m : ℕ} (hm : 1 ≤ m) :
    secretaryOptValue m ≤ Real.exp (-1) + (m : ℝ)⁻¹ := by
  rw [secretaryOptValue_apply, dite_eq_left hm]; refine Finset.sup'_le _ _ fun r hrIcc ↦ ?_
  obtain ⟨_, hrm⟩ := Finset.mem_Icc.mp hrIcc
  by_cases hr_eq : r = 1
  · subst hr_eq; rw [secretaryThresholdProb_one hm]; linarith [Real.exp_pos (-1)]
  · have hx_pos : 0 < ((r - 1 : ℕ) : ℝ) / m :=
      div_pos (by exact_mod_cast (by omega : 0 < r - 1)) (by exact_mod_cast (by omega : 0 < m))
    linarith [secretaryThresholdProb_le_inv_sub_mul_log (by omega) hrm,
      neg_mul_log_le_exp_neg_one hx_pos]

/-- Asymptotic convergence `lim_{m → ∞} s_m = e⁻¹` of the finite-horizon classical secretary
values. -/
theorem tendsto_secretaryOptValue :
    Filter.Tendsto secretaryOptValue Filter.atTop (nhds (Real.exp (-1))) := by
  let xSeq : ℕ → ℝ := fun m ↦ ((⌊(m : ℝ) * Real.exp (-1)⌋₊ : ℕ) : ℝ) / m
  have hinv_zero : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hx_tendsto : Filter.Tendsto xSeq Filter.atTop (nhds (Real.exp (-1))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun m : ℕ ↦ Real.exp (-1) - (m : ℝ)⁻¹) (h := fun _ : ℕ ↦ Real.exp (-1))
      (by simpa using tendsto_const_nhds.sub hinv_zero) tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      rw [le_div_iff₀ hm_pos, sub_mul, inv_mul_cancel₀ hm_pos.ne']
      linarith [Nat.lt_floor_add_one ((m : ℝ) * Real.exp (-1))]
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      rw [div_le_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)]
      linarith [Nat.floor_le (by positivity : 0 ≤ (m : ℝ) * Real.exp (-1))]
  have hlow_tendsto : Filter.Tendsto (fun m : ℕ ↦ -xSeq m * Real.log (xSeq m)) Filter.atTop
      (nhds (Real.exp (-1))) := by
    have hcont : ContinuousAt (fun u : ℝ ↦ -u * Real.log u) (Real.exp (-1)) :=
      continuousAt_id.neg.mul (Real.continuousAt_log (Real.exp_ne_zero (-1)))
    exact (show -Real.exp (-1) * Real.log (Real.exp (-1)) = Real.exp (-1) by
      rw [Real.log_exp]; ring) ▸ hcont.tendsto.comp hx_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto
    (by simpa using tendsto_const_nhds.add hinv_zero :
      Filter.Tendsto (fun m : ℕ ↦ Real.exp (-1) + (m : ℝ)⁻¹) Filter.atTop (nhds (Real.exp (-1))))
    ?_ ?_
  · have hev_ge1 : ∀ᶠ m : ℕ in Filter.atTop, 1 ≤ (m : ℝ) * Real.exp (-1) :=
      (Filter.Tendsto.atTop_mul_const (Real.exp_pos (-1))
        tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
    filter_upwards [Filter.eventually_ge_atTop 1, hev_ge1] with m hm hme
    let r := ⌊(m : ℝ) * Real.exp (-1)⌋₊ + 1
    have hr_ge1 : 1 ≤ ⌊(m : ℝ) * Real.exp (-1)⌋₊ := Nat.le_floor (by simpa using hme)
    have hexp_lt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hrm : r ≤ m := Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr (by nlinarith))
    have hbound := (neg_mul_log_le_secretaryThresholdProb (by omega) hrm).trans
      (secretaryThresholdProb_le_secretaryOptValue (r := r) (by omega) hrm)
    exact (by simp [r, xSeq] : -xSeq m * Real.log (xSeq m) =
      -(((r - 1 : ℕ) : ℝ) / m) * Real.log (((r - 1 : ℕ) : ℝ) / m)) ▸ hbound
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact secretaryOptValue_le_exp_neg_one_add_inv hm

end ProbabilityTheory
