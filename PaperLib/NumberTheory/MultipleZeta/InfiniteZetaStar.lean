module

public import PaperLib.NumberTheory.MultipleZeta.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Infinite Multiple Zeta-Star Values, Tail Products, and Order Structure

This module develops the foundational definitions, finite tail product estimates, and prefix tail
sum estimates for infinite multiple zeta-star values under standard Lean axioms
(see `PaperLib.NumberTheory.MultipleZeta.ZetaStarOrder` and
`PaperLib.NumberTheory.MultipleZeta.ZetaStarBijection` for the convergence theorem, tail series
expansion, finite-endpoint evaluation, constant-sequence evaluations, lexicographic order reversal,
and bijection onto $(1, +\infty)$):
* admissible infinite index sequences $\mathcal{T}$, constant sequences $\{s\}^\infty$, finite
  prefix prepending, spine prefixes $P_r = (2, \{1\}^r)$, and the limit map $\eta$;
* finite tail products $F_m(s) = \prod_{u=2}^m (1 - u^{-s})^{-1}$, exact evaluations at $s = 1$
  and $s = 2$, the uniform telescoping bound $F_m(s) \le \frac{(c_s + 1)m}{c_s m + 1}$ with
  $c_s = 2^{s-1} - 1$, and the difference identity $m^{-s} F_m(s) = F_m(s) - F_{m-1}(s)$;
* finite prefix tail sums $\Lambda_P(m)$, their append recurrence, positivity, antitonicity,
  sharp spine bounds $\frac{1}{m} < \Lambda_{P_r}(m) < \frac{1}{m-1}$, strict monotonicity along
  spine prefixes, and exponential-decay non-spine bounds
  $\Lambda_P(m) \le \frac{(3/4)^{|P|-j_0-1}}{m(m-1)} \le \frac{1}{m(m-1)}$.

## Main declarations

- `MultipleZeta.constSeq`, `MultipleZeta.prependSeq`, `MultipleZeta.spinePrefix`,
  `MultipleZeta.IsAdmissibleInfIndex`, `MultipleZeta.infMultipleZetaStar`: infinite index sequences,
  admissibility, and the limit map $\eta$
- `MultipleZeta.tailProdFactor`, `MultipleZeta.tailProdFactor_eq_self_of_one`,
  `MultipleZeta.tailProdFactor_eq_two_mul_div`, `MultipleZeta.tailProdFactor_le`,
  `MultipleZeta.tailProdFactor_sub_pred`: finite tail products $F_m(s)$ and uniform estimates
- `MultipleZeta.prefixTailSum`, `MultipleZeta.prefixTailSum_append_singleton`,
  `MultipleZeta.prefixTailSum_pos`, `MultipleZeta.prefixTailSum_antitone`,
  `MultipleZeta.one_div_lt_prefixTailSum_spinePrefix`,
  `MultipleZeta.prefixTailSum_spinePrefix_lt_one_div_sub`,
  `MultipleZeta.prefixTailSum_spinePrefix_strictMono`,
  `MultipleZeta.prefixTailSum_le_three_quarters_pow`,
  `MultipleZeta.prefixTailSum_le_one_div_mul_sub`: prefix tail sums $\Lambda_P(m)$ and sharp
  spine versus non-spine estimates
-/

@[expose] public section

namespace MultipleZeta

/-! ### Infinite Index Sequences and Admissibility -/

section SequencesAndAdmissibility

/-- The constant infinite index sequence $\{s\}^\infty$. -/
def constSeq (s : ℕ) : ℕ → ℕ := fun _ ↦ s

/-- Evaluating `MultipleZeta.constSeq` at any index returns $s$. -/
@[simp, grind =]
theorem constSeq_apply (s n : ℕ) : constSeq s n = s :=
  rfl

/-- Prepend a finite prefix $P$ to an infinite index sequence $k$. -/
def prependSeq (P : List ℕ) (k : ℕ → ℕ) : ℕ → ℕ :=
  fun n ↦ if h : n < P.length then P[n] else k (n - P.length)

/-- Prepending the empty list leaves an infinite sequence unchanged. -/
@[simp, grind =]
theorem prependSeq_nil (k : ℕ → ℕ) : prependSeq [] k = k := by
  ext n
  simp [prependSeq]

/-- Evaluating `MultipleZeta.prependSeq` within the prefix returns the prefix entry. -/
@[simp, grind =]
theorem prependSeq_of_lt {P : List ℕ} (k : ℕ → ℕ) {n : ℕ} (hn : n < P.length) :
    prependSeq P k n = P[n] := by
  simp [prependSeq, hn]

/-- Evaluating `MultipleZeta.prependSeq` past the prefix shifts into the tail sequence. -/
@[simp, grind =]
theorem prependSeq_of_le {P : List ℕ} (k : ℕ → ℕ) {n : ℕ} (hn : P.length ≤ n) :
    prependSeq P k n = k (n - P.length) := by
  simp [prependSeq, not_lt_of_ge hn]

/-- Prepending a concatenation $P ++ Q$ agrees with iterated prepending. -/
theorem prependSeq_append (P Q : List ℕ) (k : ℕ → ℕ) :
    prependSeq (P ++ Q) k = prependSeq P (prependSeq Q k) := by
  ext n
  by_cases hnP : n < P.length
  · have hnPQ : n < (P ++ Q).length := lt_of_lt_of_le hnP (by simp)
    rw [prependSeq_of_lt _ hnPQ, prependSeq_of_lt _ hnP, List.getElem_append_left hnP]
  · have hPle : P.length ≤ n := not_lt.mp hnP
    rw [prependSeq_of_le _ hPle]
    by_cases hnPQ : n < (P ++ Q).length
    · have hnQ : n - P.length < Q.length := by
        rw [List.length_append] at hnPQ
        omega
      rw [prependSeq_of_lt _ hnPQ, prependSeq_of_lt _ hnQ, List.getElem_append_right hPle]
    · have hPQle : (P ++ Q).length ≤ n := not_lt.mp hnPQ
      have hQle : Q.length ≤ n - P.length := by
        rw [List.length_append] at hPQle
        omega
      rw [prependSeq_of_le _ hPQle, prependSeq_of_le _ hQle, List.length_append, Nat.sub_sub]

/-- The distinguished spine prefix $P_r = (2, \{1\}^r)$ of length $r + 1$. -/
def spinePrefix (r : ℕ) : List ℕ := 2 :: List.replicate r 1

/-- Definitional unfolding of `MultipleZeta.spinePrefix`. -/
lemma spinePrefix_def (r : ℕ) : spinePrefix r = 2 :: List.replicate r 1 :=
  rfl

/-- For $r = 0$, `MultipleZeta.spinePrefix` is the singleton `[2]`. -/
@[simp, grind =]
theorem spinePrefix_zero : spinePrefix 0 = [2] :=
  rfl

/-- Appending $1$ to $P_r$ gives $P_{r+1}$. -/
@[simp, grind =]
theorem spinePrefix_succ (r : ℕ) : spinePrefix (r + 1) = spinePrefix r ++ [1] := by
  simp [spinePrefix, List.replicate_succ']

/-- The length of `MultipleZeta.spinePrefix` at $r$ is $r + 1$. -/
@[simp, grind =]
theorem spinePrefix_length (r : ℕ) : (spinePrefix r).length = r + 1 := by
  simp [spinePrefix]

/-- For every $r \in \mathbb{N}$, `MultipleZeta.spinePrefix` at $r$ is nonempty. -/
@[simp]
theorem spinePrefix_ne_nil (r : ℕ) : spinePrefix r ≠ [] := by
  simp [spinePrefix]

/-- The initial entry of `MultipleZeta.spinePrefix` at $r$ is $2$. -/
@[simp, grind =]
theorem spinePrefix_getElem_zero (r : ℕ) : (spinePrefix r)[0] = 2 :=
  rfl

/-- All entries of `MultipleZeta.spinePrefix` after index $0$ equal $1$. -/
@[simp, grind =]
theorem spinePrefix_getElem_succ (r : ℕ) {i : ℕ} (hi : i < r) :
    (spinePrefix r)[i + 1]'(by simp [hi]) = 1 := by
  simp [spinePrefix]

/-- Every entry of `MultipleZeta.spinePrefix` at $r$ is at least $1$. -/
theorem mem_spinePrefix_one_le {r x : ℕ} (hx : x ∈ spinePrefix r) : 1 ≤ x := by
  simp only [spinePrefix, List.mem_cons, List.mem_replicate] at hx
  rcases hx with rfl | ⟨_, rfl⟩ <;> omega

/-- Admissibility predicate for infinite index sequences $k : \mathbb{N} \to \mathbb{N}$:
all entries are positive, $k_0 \ge 2$, and $k \ne (2, \{1\}^\infty)$. -/
def IsAdmissibleInfIndex (k : ℕ → ℕ) : Prop :=
  (∀ j, 1 ≤ k j) ∧ 2 ≤ k 0 ∧ ¬ (k 0 = 2 ∧ ∀ j ≥ 1, k j = 1)

/-- Definitional characterization of `MultipleZeta.IsAdmissibleInfIndex`. -/
theorem isAdmissibleInfIndex_def (k : ℕ → ℕ) :
    IsAdmissibleInfIndex k ↔
      (∀ j, 1 ≤ k j) ∧ 2 ≤ k 0 ∧ ¬ (k 0 = 2 ∧ ∀ j ≥ 1, k j = 1) :=
  Iff.rfl

/-- Any constant sequence $\{s\}^\infty$ with $s \ge 2$ is admissible. -/
theorem isAdmissibleInfIndex_constSeq {s : ℕ} (hs : 2 ≤ s) :
    IsAdmissibleInfIndex (constSeq s) :=
  ⟨fun _ ↦ by dsimp [constSeq]; omega, hs,
    fun ⟨h0, h1⟩ ↦ absurd (h0.symm.trans (h1 1 le_rfl)) (by decide)⟩

/-- Prepending an admissible prefix $P$ to an admissible infinite sequence $k$ yields an
admissible infinite sequence. -/
theorem isAdmissibleInfIndex_prependSeq {P : List ℕ} {k : ℕ → ℕ}
    (hP1 : ∀ x ∈ P, 1 ≤ x)
    (hP0 : ∀ h : P ≠ [], 2 ≤ P[0]'(List.length_pos_of_ne_nil h))
    (hk : IsAdmissibleInfIndex k) :
    IsAdmissibleInfIndex (prependSeq P k) := by
  cases P with
  | nil =>
    simpa [prependSeq_nil] using hk
  | cons a P' =>
    have ha : 2 ≤ a := hP0 (List.cons_ne_nil a P')
    refine ⟨fun j ↦ ?_, ?_, fun ⟨_, h1⟩ ↦ ?_⟩
    · by_cases hj : j < (a :: P').length
      · rw [prependSeq_of_lt _ hj]
        exact hP1 _ (List.getElem_mem hj)
      · rw [prependSeq_of_le _ (not_lt.mp hj)]
        exact hk.1 _
    · simpa [prependSeq] using ha
    · have hlen : 1 ≤ (a :: P').length := by simp
      have hk0 := h1 (a :: P').length hlen
      rw [prependSeq_of_le _ le_rfl, Nat.sub_self] at hk0
      exact absurd hk0 (by have := hk.2.1; omega)

/-- Characterization of when `prependSeq (P ++ [i]) (constSeq s)` is admissible. -/
theorem isAdmissibleInfIndex_prependSeq_snoc_constSeq (P : List ℕ) (i s : ℕ)
    (hP1 : ∀ x ∈ P, 1 ≤ x)
    (hP0 : ∀ h : P ≠ [], 2 ≤ P[0]'(List.length_pos_of_ne_nil h))
    (hi : 1 ≤ i) (hs : 1 ≤ s) (hPi : P = [] → 2 ≤ i)
    (hnot : s = 1 → (P = [] → 3 ≤ i) ∧ (∀ r, P = spinePrefix r → 2 ≤ i)) :
    IsAdmissibleInfIndex (prependSeq (P ++ [i]) (constSeq s)) := by
  refine ⟨fun j ↦ ?_, ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
  · by_cases hj : j < (P ++ [i]).length
    · rw [prependSeq_of_lt _ hj]
      have hmem : (P ++ [i])[j] ∈ P ++ [i] := List.getElem_mem hj
      rcases List.mem_append.mp hmem with hP | hi'
      · exact hP1 _ hP
      · rw [List.mem_singleton.mp hi']
        exact hi
    · rw [prependSeq_of_le _ (not_lt.mp hj), constSeq_apply]
      exact hs
  · cases P with
    | nil =>
      simpa [prependSeq] using hPi rfl
    | cons a P' =>
      simpa [prependSeq] using hP0 (List.cons_ne_nil a P')
  · have hs1 : s = 1 := by
      have h := h1 (P.length + 1) (by omega)
      rw [prependSeq_of_le _ (by simp), constSeq_apply] at h
      exact h
    rcases hnot hs1 with ⟨hnil, hsp⟩
    cases P with
    | nil =>
      have hi2 : i = 2 := by simpa [prependSeq] using h0
      exact absurd hi2 (by have := hnil rfl; omega)
    | cons a P' =>
      have ha2 : a = 2 := by simpa [prependSeq] using h0
      have hP'1 : P' = List.replicate P'.length 1 := by
        refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
        have hj1 : j + 1 < ((a :: P') ++ [i]).length := by simp; omega
        have hj' := h1 (j + 1) (by omega)
        rw [prependSeq_of_lt _ hj1] at hj'
        have hjP : j + 1 < (a :: P').length := by simp; omega
        rw [List.getElem_append_left hjP] at hj'
        simpa using hj'
      have hPeq : a :: P' = spinePrefix P'.length := by
        rw [ha2, spinePrefix, ← hP'1]
      have hi_at : (a :: P').length < ((a :: P') ++ [i]).length := by simp
      have hi1 := h1 (a :: P').length (by simp)
      rw [prependSeq_of_lt _ hi_at, List.getElem_append_right le_rfl] at hi1
      simp only [Nat.sub_self, List.getElem_singleton] at hi1
      exact absurd hi1 (by have := hsp P'.length hPeq; omega)

/-- The infinite multiple zeta-star value $\eta(k) = \lim_{r \to \infty} \zeta^\star(k_0, \dots,
k_{r-1})$. -/
noncomputable def infMultipleZetaStar (k : ℕ → ℕ) : ℝ :=
  Filter.limUnder Filter.atTop (fun r : ℕ ↦ multipleZetaStar (List.ofFn fun i : Fin r ↦ k i))

/-- Definitional equality for `MultipleZeta.infMultipleZetaStar`. -/
theorem infMultipleZetaStar_def (k : ℕ → ℕ) :
    infMultipleZetaStar k =
      Filter.limUnder Filter.atTop
        (fun r : ℕ ↦ multipleZetaStar (List.ofFn fun i : Fin r ↦ k i)) :=
  rfl

end SequencesAndAdmissibility

/-! ### Finite Tail Products and Constant-Sequence Limits -/

section TailProducts

/-- The finite tail product $F_m(s) = \prod_{u=2}^m (1 - u^{-s})^{-1}$. -/
noncomputable def tailProdFactor (m s : ℕ) : ℝ :=
  ∏ u ∈ Finset.Ico 2 (m + 1), (1 - ((u : ℝ) ^ s)⁻¹)⁻¹

/-- Definitional equality for `MultipleZeta.tailProdFactor`. -/
theorem tailProdFactor_def (m s : ℕ) :
    tailProdFactor m s = ∏ u ∈ Finset.Ico 2 (m + 1), (1 - ((u : ℝ) ^ s)⁻¹)⁻¹ :=
  rfl

/-- At $m = 0$, the empty tail product equals $1$. -/
@[simp, grind =]
theorem tailProdFactor_zero (s : ℕ) : tailProdFactor 0 s = 1 := by
  simp [tailProdFactor]

/-- At $m = 1$, the empty tail product $F_1(s)$ equals $1$. -/
@[simp, grind =]
theorem tailProdFactor_one (s : ℕ) : tailProdFactor 1 s = 1 := by
  simp [tailProdFactor]

private lemma ico_two_succ {m : ℕ} (hm : 1 ≤ m) :
    Finset.Ico 2 (m + 2) = insert (m + 1) (Finset.Ico 2 (m + 1)) := by
  ext u
  simp only [Finset.mem_insert, Finset.mem_Ico]
  omega

/-- Step recurrence $F_{m+1}(s) = F_m(s) (1 - (m+1)^{-s})^{-1}$ for $m \ge 1$. -/
theorem tailProdFactor_succ {m : ℕ} (hm : 1 ≤ m) (s : ℕ) :
    tailProdFactor (m + 1) s =
      tailProdFactor m s * (1 - (((m + 1 : ℕ) : ℝ) ^ s)⁻¹)⁻¹ := by
  rw [tailProdFactor, tailProdFactor, ico_two_succ hm,
    Finset.prod_insert Finset.right_notMem_Ico, mul_comm]

/-- For all $m, s \in \mathbb{N}$, `MultipleZeta.tailProdFactor` at $(m, s)$ is nonnegative. -/
theorem tailProdFactor_nonneg (m s : ℕ) : 0 ≤ tailProdFactor m s := by
  refine Finset.prod_nonneg fun u hu ↦ ?_
  rw [Finset.mem_Ico] at hu
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · have hu2 : (2 : ℝ) ≤ u := by exact_mod_cast hu.1
    have hpow : (1 : ℝ) < (u : ℝ) ^ s := one_lt_pow₀ (by linarith) hs
    have hsub : 0 < 1 - ((u : ℝ) ^ s)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hpow)
    exact (inv_pos.mpr hsub).le

/-- For $s \ge 1$, every finite tail product satisfies $1 \le F_m(s)$. -/
theorem one_le_tailProdFactor (m : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    1 ≤ tailProdFactor m s := by
  induction m with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rw [tailProdFactor_succ (by omega)]
      have hk2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 1)
      have hpow : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ s := one_lt_pow₀ (by linarith) (by omega)
      have hpos : 0 < 1 - (((k + 1 : ℕ) : ℝ) ^ s)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hpow)
      have hfac : 1 ≤ (1 - (((k + 1 : ℕ) : ℝ) ^ s)⁻¹)⁻¹ :=
        (one_le_inv₀ hpos).mpr (sub_le_self 1 (by positivity))
      nlinarith

/-- For $s \ge 1$ and $m \ge 2$, the finite tail product satisfies $1 < F_m(s)$. -/
theorem one_lt_tailProdFactor {m s : ℕ} (hm : 2 ≤ m) (hs : 1 ≤ s) :
    1 < tailProdFactor m s := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [tailProdFactor_succ (by omega)]
  have h1 : 1 ≤ tailProdFactor k s := one_le_tailProdFactor k hs
  have hk2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hm
  have hpow : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ s := one_lt_pow₀ (by linarith) (by omega)
  have hpos : 0 < 1 - (((k + 1 : ℕ) : ℝ) ^ s)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hpow)
  have hlt : 1 - (((k + 1 : ℕ) : ℝ) ^ s)⁻¹ < 1 := sub_lt_self 1 (by positivity)
  have h2 : 1 < (1 - (((k + 1 : ℕ) : ℝ) ^ s)⁻¹)⁻¹ := (one_lt_inv₀ hpos).mpr hlt
  nlinarith

/-- For $s \ge 1$, $m \mapsto F_m(s)$ is monotone. -/
theorem tailProdFactor_monotone {s : ℕ} (hs : 1 ≤ s) :
    Monotone (fun m ↦ tailProdFactor m s) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [tailProdFactor_succ (by omega)]
    have hm2 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 1)
    have hpow : (1 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ s := one_lt_pow₀ (by linarith) (by omega)
    have hpos : 0 < 1 - (((m + 1 : ℕ) : ℝ) ^ s)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hpow)
    have hle : 1 ≤ (1 - (((m + 1 : ℕ) : ℝ) ^ s)⁻¹)⁻¹ :=
      (one_le_inv₀ hpos).mpr (sub_le_self 1 (by positivity))
    exact le_mul_of_one_le_right (tailProdFactor_nonneg m s) hle

/-- At $s = 1$, $F_m(1) = m$ for all $m \ge 1$. -/
theorem tailProdFactor_eq_self_of_one {m : ℕ} (hm : 1 ≤ m) :
    tailProdFactor m 1 = m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [tailProdFactor_succ hk, ih]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [pow_one, inv_eq_one_div (((k + 1 : ℕ) : ℝ)), one_sub_div hk1, inv_div]
    push_cast
    rw [add_sub_cancel_right, mul_div_assoc', mul_div_cancel_left₀ _ hk_pos.ne']

/-- At $s = 2$, $F_m(2) = \frac{2m}{m+1}$ for all $m \ge 1$. -/
theorem tailProdFactor_eq_two_mul_div {m : ℕ} (hm : 1 ≤ m) :
    tailProdFactor m 2 = (2 * m : ℝ) / (m + 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [tailProdFactor_succ hk, ih]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [inv_eq_one_div (((k + 1 : ℕ) : ℝ) ^ 2), one_sub_div (pow_ne_zero 2 hk1), inv_div]
    push_cast
    have hden1 : ((k : ℝ) + 1) * (((k : ℝ) + 1) ^ 2 - 1) ≠ 0 := by nlinarith
    have hden2 : (k : ℝ) + 1 + 1 ≠ 0 := by linarith
    rw [div_mul_div_comm, div_eq_div_iff hden1 hden2]
    ring

private lemma pow_succ_ge_linear (n k : ℕ) (hn : 2 ≤ n) :
    ((2 ^ (k + 1) - 1 : ℕ) : ℝ) * (n - 1) + 1 ≤ (n : ℝ) ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hpow2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have hpow2' : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := pow_succ' 2 (k + 1)
    have hc_eq : ((2 ^ (k + 2) - 1 : ℕ) : ℝ) =
        2 * ((2 ^ (k + 1) - 1 : ℕ) : ℝ) + 1 := by
      have hnat : 2 ^ (k + 2) - 1 = 2 * (2 ^ (k + 1) - 1) + 1 := by omega
      exact_mod_cast hnat
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hc0 : (0 : ℝ) ≤ ((2 ^ (k + 1) - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hstep : (n : ℝ) ^ (k + 2) = (n : ℝ) ^ (k + 1) * n := pow_succ (n : ℝ) (k + 1)
    rw [hc_eq, hstep]
    set c : ℝ := ((2 ^ (k + 1) - 1 : ℕ) : ℝ)
    set x : ℝ := (n : ℝ)
    have hdiff : 0 ≤ c * (x - 1) * (x - 2) :=
      mul_nonneg (mul_nonneg hc0 (by linarith)) (by linarith)
    calc
      (2 * c + 1) * (x - 1) + 1
          ≤ (2 * c + 1) * (x - 1) + 1 + c * (x - 1) * (x - 2) := le_add_of_nonneg_right hdiff
      _ = (c * (x - 1) + 1) * x := by ring
      _ ≤ x ^ (k + 1) * x := mul_le_mul_of_nonneg_right ih (by linarith)

/-- Uniform telescoping bound on $F_m(s)$ for $s \ge 2$ and $m \ge 1$:
$F_m(s) \le \frac{(c_s + 1)m}{c_s m + 1}$ where $c_s = 2^{s-1} - 1$. -/
theorem tailProdFactor_le {m s : ℕ} (hm : 1 ≤ m) (hs : 2 ≤ s) :
    tailProdFactor m s ≤
      ((2 ^ (s - 1) - 1 + 1 : ℕ) : ℝ) * m / (((2 ^ (s - 1) - 1 : ℕ) : ℝ) * m + 1) := by
  set c : ℕ := 2 ^ (s - 1) - 1
  have hc_pos : (0 : ℝ) < c := by
    have : 1 ≤ c := by
      dsimp [c]
      have : 2 ≤ 2 ^ (s - 1) := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact_mod_cast this
  induction m, hm using Nat.le_induction with
  | base =>
    rw [tailProdFactor_one]
    push_cast
    rw [le_div_iff₀ (by positivity)]
    ring_nf
    exact le_rfl
  | succ k hk ih =>
    rw [tailProdFactor_succ hk]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk2 : 2 ≤ k + 1 := by omega
    have hlin : (c : ℝ) * ((k + 1 : ℕ) - 1) + 1 ≤ ((k + 1 : ℕ) : ℝ) ^ (s - 1) := by
      obtain ⟨t, ht⟩ : ∃ t, s - 1 = t + 1 := ⟨s - 2, by omega⟩
      simpa [c, ht] using pow_succ_ge_linear (k + 1) t hk2
    have hlin' : (c : ℝ) * k + 1 ≤ ((k + 1 : ℕ) : ℝ) ^ (s - 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using hlin
    have hkn : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hpow_eq : ((k + 1 : ℕ) : ℝ) ^ s = ((k + 1 : ℕ) : ℝ) ^ (s - 1) * ((k + 1 : ℕ) : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hden1 : 0 < ((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1) := by positivity
    have hprod_le : ((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1) ≤ ((k + 1 : ℕ) : ℝ) ^ s := by
      rw [hpow_eq, mul_comm ((k + 1 : ℕ) : ℝ)]
      exact mul_le_mul_of_nonneg_right hlin' hkn.le
    have hinv_le : (((k + 1 : ℕ) : ℝ) ^ s)⁻¹ ≤ (((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1))⁻¹ :=
      inv_anti₀ hden1 hprod_le
    have hsub_ge : 1 - (((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1))⁻¹ ≤
        1 - (((k + 1 : ℕ) : ℝ) ^ s)⁻¹ :=
      sub_le_sub_left hinv_le 1
    have hsub_eq : 1 - (((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1))⁻¹ =
        ((c : ℝ) * (k + 1) + 1) * k / (((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1)) := by
      rw [inv_eq_one_div, one_sub_div hden1.ne', div_eq_div_iff hden1.ne' hden1.ne']
      push_cast
      ring
    have hsub_pos : 0 < 1 - (((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1))⁻¹ := by
      rw [hsub_eq]
      positivity
    have hfac_le : (1 - (((k + 1 : ℕ) : ℝ) ^ s)⁻¹)⁻¹ ≤
        (((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1)) / (((c : ℝ) * (k + 1) + 1) * k) := by
      calc
        (1 - (((k + 1 : ℕ) : ℝ) ^ s)⁻¹)⁻¹
            ≤ (1 - (((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1))⁻¹)⁻¹ :=
              inv_anti₀ hsub_pos hsub_ge
        _ = (((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1)) / (((c : ℝ) * (k + 1) + 1) * k) := by
              rw [hsub_eq, inv_div]
    have hfac_nonneg : (0 : ℝ) ≤ (1 - (((k + 1 : ℕ) : ℝ) ^ s)⁻¹)⁻¹ :=
      inv_nonneg.mpr (le_trans hsub_pos.le hsub_ge)
    calc
      tailProdFactor k s * (1 - (((k + 1 : ℕ) : ℝ) ^ s)⁻¹)⁻¹
          ≤ (((c + 1 : ℕ) : ℝ) * k / ((c : ℝ) * k + 1)) *
              ((((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1)) / (((c : ℝ) * (k + 1) + 1) * k)) :=
            mul_le_mul ih hfac_le hfac_nonneg (by positivity)
      _ = ((c + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / ((c : ℝ) * ((k + 1 : ℕ) : ℝ) + 1) := by
            rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
            push_cast
            ring

/-- Difference identity $m^{-s} F_m(s) = F_m(s) - F_{m-1}(s)$ for $m \ge 2$ and $s \ge 1$. -/
theorem tailProdFactor_sub_pred {m s : ℕ} (hm : 2 ≤ m) (hs : 1 ≤ s) :
    tailProdFactor m s / (m : ℝ) ^ s = tailProdFactor m s - tailProdFactor (m - 1) s := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  rw [Nat.add_sub_cancel, tailProdFactor_succ hk s]
  have hm2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hm
  have hpow1 : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ s := one_lt_pow₀ (by linarith) (by omega)
  have hpow_ne : ((k + 1 : ℕ) : ℝ) ^ s ≠ 0 := (by linarith : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ s).ne'
  rw [inv_eq_one_div (((k + 1 : ℕ) : ℝ) ^ s), one_sub_div hpow_ne, inv_div]
  have hsub_ne : ((k + 1 : ℕ) : ℝ) ^ s - 1 ≠ 0 := sub_ne_zero.mpr hpow1.ne'
  set F : ℝ := tailProdFactor k s
  set P : ℝ := ((k + 1 : ℕ) : ℝ) ^ s
  have h1 : F * (P / (P - 1)) / P = F / (P - 1) := by
    rw [mul_div_assoc', div_div, mul_comm (P - 1) P, ← div_div, mul_div_cancel_right₀ F hpow_ne]
  have h2 : F * (P / (P - 1)) - F = F / (P - 1) := by
    rw [← mul_sub_one, div_sub_one hsub_ne, sub_sub_cancel, mul_div_assoc', mul_one]
  rw [h1, h2]

end TailProducts

/-! ### Finite Prefix Tail Sums and Bounds -/

section PrefixTailSums

/-- The finite prefix tail sum
$\Lambda_P(m) = \sum_{n_1 \ge \cdots \ge n_r \ge \max(1, m)} \frac{1}{n_1^{k_1} \cdots n_r^{k_r}}$
for $P = (k_1, \dots, k_r)$ and $m \in \mathbb{N}$. -/
noncomputable def prefixTailSum (P : List ℕ) (m : ℕ) : ℝ :=
  ∑' n : {n : Fin P.length → ℕ // Antitone n ∧ ∀ i, max 1 m ≤ n i},
    ∏ i : Fin P.length, 1 / ((n.1 i : ℝ) ^ P[i])

/-- Definitional equality for `MultipleZeta.prefixTailSum`. -/
theorem prefixTailSum_def (P : List ℕ) (m : ℕ) :
    prefixTailSum P m =
      ∑' n : {n : Fin P.length → ℕ // Antitone n ∧ ∀ i, max 1 m ≤ n i},
        ∏ i : Fin P.length, 1 / ((n.1 i : ℝ) ^ P[i]) :=
  rfl

private def prefixTailNilEquiv (m : ℕ) :
    {n : Fin 0 → ℕ // Antitone n ∧ ∀ i, max 1 m ≤ n i} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  left_inv _ := Subtype.ext (funext fun i ↦ i.elim0)
  right_inv _ := rfl

/-- For the empty prefix, $\Lambda_{\varnothing}(m) = 1$ for every $m \in \mathbb{N}$. -/
@[simp, grind =]
theorem prefixTailSum_nil (m : ℕ) : prefixTailSum [] m = 1 := by
  rw [prefixTailSum_def]
  dsimp only [List.length_nil]
  rw [← (prefixTailNilEquiv m).symm.tsum_eq, tsum_fintype]
  simp

/-- At $m = 0$, $\Lambda_P(0) = \Lambda_P(1)$. -/
@[simp, grind =]
theorem prefixTailSum_zero (P : List ℕ) : prefixTailSum P 0 = prefixTailSum P 1 :=
  rfl

private def prefixTailOneEquiv (P : List ℕ) :
    {n : Fin P.length → ℕ // Antitone n} ≃
      {n : Fin P.length → ℕ // Antitone n ∧ ∀ i, max 1 1 ≤ n i} where
  toFun n := ⟨fun i ↦ n.1 i + 1, fun _ _ hij ↦ Nat.add_le_add_right (n.2 hij) 1,
    fun _ ↦ by simp⟩
  invFun m := ⟨fun i ↦ m.1 i - 1, fun _ _ hij ↦ Nat.sub_le_sub_right (m.2.1 hij) 1⟩
  left_inv n := Subtype.ext (funext fun i ↦ Nat.add_sub_cancel (n.1 i) 1)
  right_inv m := Subtype.ext (funext fun i ↦ Nat.sub_add_cancel (by simpa using m.2.2 i))

/-- At $m = 1$, $\Lambda_P(1)$ coincides with $\zeta^\star(P)$. -/
@[simp, grind =]
theorem prefixTailSum_one (P : List ℕ) : prefixTailSum P 1 = multipleZetaStar P := by
  rw [prefixTailSum_def, multipleZetaStar_def, ← (prefixTailOneEquiv P).tsum_eq]
  refine tsum_congr fun n ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  simp [prefixTailOneEquiv]

private lemma antitone_fin_snoc {r : ℕ} {init : Fin r → ℕ} {lastVal : ℕ}
    (hlast : ∀ i : Fin r, lastVal ≤ init i) (hinit : Antitone init) :
    Antitone (Fin.snoc init lastVal) := by
  intro a b hab
  revert hab
  refine Fin.lastCases ?_ (fun i ↦ ?_) a <;>
    refine Fin.lastCases ?_ (fun j ↦ ?_) b <;>
    intro hab
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le (Fin.castSucc_lt_last j) hab) (lt_irrefl _)
  · simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact hlast i
  · simp only [Fin.snoc_castSucc]
    exact hinit (Fin.castSucc_le_castSucc_iff.mp hab)

private lemma sigma_subtype_eq {α β : Type*} {P : α → β → Prop}
    {a₁ a₂ : α} {x₁ : {b : β // P a₁ b}} {x₂ : {b : β // P a₂ b}}
    (ha : a₁ = a₂) (hb : x₁.1 = x₂.1) :
    (⟨a₁, x₁⟩ : Σ a, {b : β // P a b}) = ⟨a₂, x₂⟩ := by
  subst ha
  exact congr_arg (Sigma.mk a₁) (Subtype.ext hb)

private def prefixTailAppendEquiv (P : List ℕ) (m : ℕ) :
    {q : Fin (P.length + 1) → ℕ // Antitone q ∧ ∀ i, max 1 (m + 1) ≤ q i} ≃
      Σ n : ℕ, {p : Fin P.length → ℕ // Antitone p ∧ ∀ i, max 1 (m + 1 + n) ≤ p i} where
  toFun q :=
    ⟨q.1 (Fin.last P.length) - (m + 1),
      ⟨fun i ↦ q.1 i.castSucc,
        fun _ _ hij ↦ q.2.1 (Fin.castSucc_le_castSucc_iff.mpr hij),
        fun i ↦ by
          have hm1 : m + 1 ≤ q.1 (Fin.last P.length) :=
            le_trans (le_max_right 1 (m + 1)) (q.2.2 (Fin.last P.length))
          have hadd : m + 1 + (q.1 (Fin.last P.length) - (m + 1)) = q.1 (Fin.last P.length) :=
            Nat.add_sub_of_le hm1
          rw [max_eq_right (by omega), hadd]
          exact q.2.1 (Fin.le_last i.castSucc)⟩⟩
  invFun := fun ⟨n, p⟩ ↦
    ⟨Fin.snoc p.1 (m + 1 + n),
      ⟨antitone_fin_snoc (fun i ↦ le_trans (le_max_right 1 (m + 1 + n)) (p.2.2 i)) p.2.1,
        fun i ↦ by
          refine Fin.lastCases ?_ (fun k ↦ ?_) i
          · simp only [Fin.snoc_last]
            rw [max_eq_right (by omega)]
            exact Nat.le_add_right (m + 1) n
          · simp only [Fin.snoc_castSucc]
            exact le_trans (max_le_max_left 1 (Nat.le_add_right (m + 1) n)) (p.2.2 k)⟩⟩
  left_inv q := by
    ext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp only [Fin.snoc_last]
      exact Nat.add_sub_of_le (le_trans (le_max_right 1 (m + 1)) (q.2.2 (Fin.last P.length)))
    · simp only [Fin.snoc_castSucc]
  right_inv := fun ⟨n, p⟩ ↦ by
    have h1 : (Fin.snoc (α := fun _ ↦ ℕ) p.1 (m + 1 + n)) (Fin.last P.length) - (m + 1) = n := by
      rw [Fin.snoc_last]
      exact Nat.add_sub_cancel_left (m + 1) n
    exact sigma_subtype_eq
      (P := fun k (f : Fin P.length → ℕ) ↦ Antitone f ∧ ∀ i, max 1 (m + 1 + k) ≤ f i)
      h1 (funext fun i ↦ by dsimp only; exact Fin.snoc_castSucc (α := fun _ ↦ ℕ) (m + 1 + n) p.1 i)

private lemma summable_prefixTail_iff_of_pos (P : List ℕ) {M₁ M₂ : ℕ}
    (h₁ : 1 ≤ M₁) (h₂ : 1 ≤ M₂) :
    Summable (fun p : {p : Fin P.length → ℕ // Antitone p ∧ ∀ i, max 1 M₁ ≤ p i} ↦
      ∏ i : Fin P.length, 1 / ((p.1 i : ℝ) ^ P[i])) ↔
    Summable (fun p : {p : Fin P.length → ℕ // Antitone p ∧ ∀ i, max 1 M₂ ≤ p i} ↦
      ∏ i : Fin P.length, 1 / ((p.1 i : ℝ) ^ P[i])) := by
  suffices h : ∀ {A B : ℕ}, 1 ≤ A → 1 ≤ B →
      Summable (fun p : {p : Fin P.length → ℕ // Antitone p ∧ ∀ i, max 1 B ≤ p i} ↦
        ∏ i : Fin P.length, 1 / ((p.1 i : ℝ) ^ P[i])) →
      Summable (fun p : {p : Fin P.length → ℕ // Antitone p ∧ ∀ i, max 1 A ≤ p i} ↦
        ∏ i : Fin P.length, 1 / ((p.1 i : ℝ) ^ P[i])) from
    ⟨h h₂ h₁, h h₁ h₂⟩
  intro A B hA hB hsum
  let φ : {p : Fin P.length → ℕ // Antitone p ∧ ∀ i, max 1 A ≤ p i} →
      {p : Fin P.length → ℕ // Antitone p ∧ ∀ i, max 1 B ≤ p i} :=
    fun p ↦ ⟨fun i ↦ B * p.1 i,
      fun _ _ hik ↦ Nat.mul_le_mul_left B (p.2.1 hik),
      fun i ↦ by
        rw [max_eq_right hB]
        have hp1 : 1 ≤ p.1 i := le_trans hA (le_trans (le_max_right 1 A) (p.2.2 i))
        exact le_trans (by simp) (Nat.mul_le_mul_left B hp1)⟩
  have hφ_inj : Function.Injective φ := fun p q hpq ↦
    Subtype.ext (funext fun i ↦ Nat.mul_left_cancel (by omega : 0 < B)
      (congr_fun (congr_arg Subtype.val hpq) i))
  have hcomp := hsum.comp_injective hφ_inj
  let C : ℝ := ∏ i : Fin P.length, 1 / ((B : ℝ) ^ P[i])
  have hC_pos : 0 < C := Finset.prod_pos fun i _ ↦ by
    have hB_pos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
    positivity
  have hmul : Summable (fun p : {p : Fin P.length → ℕ // Antitone p ∧ ∀ i, max 1 A ≤ p i} ↦
      C * ∏ i : Fin P.length, 1 / ((p.1 i : ℝ) ^ P[i])) := by
    refine hcomp.congr fun p ↦ ?_
    dsimp only [Function.comp_apply, φ, C]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    push_cast
    rw [mul_pow, one_div, one_div, one_div, mul_inv]
  refine (hmul.mul_left C⁻¹).congr fun p ↦ ?_
  change C⁻¹ * (C * ∏ i : Fin P.length, 1 / ((p.1 i : ℝ) ^ P[i])) =
    ∏ i : Fin P.length, 1 / ((p.1 i : ℝ) ^ P[i])
  rw [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul]

private lemma tsum_sigma_nonneg_of_equiv {α : Type*} {β : α → Type*} {f : (Σ x, β x) → ℝ}
    (hf : ∀ z, 0 ≤ f z) (hβ : ∀ x, Summable (fun y ↦ f ⟨x, y⟩)) :
    (∑' z : Σ x, β x, f z) = ∑' x : α, ∑' y : β x, f ⟨x, y⟩ := by
  by_cases h : Summable f
  · exact h.tsum_sigma' hβ
  · have h' : ¬ Summable (fun x ↦ ∑' y, f ⟨x, y⟩) :=
      fun h₂ ↦ h ((summable_sigma_of_nonneg hf).mpr ⟨hβ, h₂⟩)
    rw [tsum_eq_zero_of_not_summable h, tsum_eq_zero_of_not_summable h']

private def prefixTailSnocLenEquiv (P : List ℕ) (j m : ℕ) :
    {q : Fin (P ++ [j]).length → ℕ // Antitone q ∧ ∀ i, max 1 (m + 1) ≤ q i} ≃
      {q : Fin (P.length + 1) → ℕ // Antitone q ∧ ∀ i, max 1 (m + 1) ≤ q i} where
  toFun q := ⟨fun i ↦ q.1 (Fin.cast List.length_append.symm i),
    fun _ _ hab ↦ q.2.1 hab,
    fun i ↦ q.2.2 (Fin.cast List.length_append.symm i)⟩
  invFun q := ⟨fun i ↦ q.1 (Fin.cast List.length_append i),
    fun _ _ hab ↦ q.2.1 hab,
    fun i ↦ q.2.2 (Fin.cast List.length_append i)⟩
  left_inv q := Subtype.ext (funext fun _ ↦ congr_arg q.1 (Fin.ext rfl))
  right_inv q := Subtype.ext (funext fun _ ↦ congr_arg q.1 (Fin.ext rfl))

private lemma prefixTailSnoc_term_eq (P : List ℕ) (j m n : ℕ)
    (p : {p : Fin P.length → ℕ // Antitone p ∧ ∀ i, max 1 (m + 1 + n) ≤ p i}) :
    (∏ i : Fin (P ++ [j]).length,
      1 / ((((prefixTailSnocLenEquiv P j m).symm
        ((prefixTailAppendEquiv P m).symm ⟨n, p⟩)).1 i : ℝ) ^ (P ++ [j])[i])) =
      (∏ i : Fin P.length, 1 / ((p.1 i : ℝ) ^ P[i])) / ((m + 1 + n : ℝ) ^ j) := by
  let f : Fin (P.length + 1) → ℝ := fun i ↦
    1 / (((Fin.snoc (α := fun _ ↦ ℕ) p.1 (m + 1 + n) i : ℕ) : ℝ) ^
      (P ++ [j]).get (Fin.cast List.length_append.symm i))
  have hprod := Fintype.prod_equiv (finCongr List.length_append).symm f
    (fun i : Fin (P ++ [j]).length ↦
      1 / ((((prefixTailSnocLenEquiv P j m).symm
        ((prefixTailAppendEquiv P m).symm ⟨n, p⟩)).1 i : ℝ) ^ (P ++ [j])[i]))
    (fun i ↦ by
      simp only [f, prefixTailSnocLenEquiv, prefixTailAppendEquiv, Equiv.coe_fn_symm_mk,
        List.get_eq_getElem]
      rfl)
  refine hprod.symm.trans ((Fin.prod_univ_castSucc f).trans ?_)
  dsimp only [f]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, List.get_eq_getElem, Fin.val_cast,
    Fin.val_castSucc, Fin.val_last]
  have hinit : (∏ i : Fin P.length,
      1 / ((p.1 i : ℝ) ^ (P ++ [j])[i.val]'(by
        have := i.isLt; rw [List.length_append, List.length_singleton]; omega))) =
      ∏ i : Fin P.length, 1 / ((p.1 i : ℝ) ^ P[i]) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [List.getElem_append_left i.isLt]; rfl
  rw [hinit, List.getElem_append_right le_rfl]
  simp only [Nat.sub_self, List.getElem_singleton]
  push_cast
  ring

/-- Append recurrence for `MultipleZeta.prefixTailSum`:
$\Lambda_{(P, j)}(m + 1) = \sum_{n=0}^\infty \Lambda_P(m + 1 + n) (m + 1 + n)^{-j}$. -/
theorem prefixTailSum_append_singleton (P : List ℕ) (j m : ℕ) :
    prefixTailSum (P ++ [j]) (m + 1) =
      ∑' n : ℕ, prefixTailSum P (m + 1 + n) / ((m + 1 + n : ℝ) ^ j) := by
  rw [prefixTailSum_def, ← Equiv.tsum_eq (prefixTailSnocLenEquiv P j m).symm,
    ← Equiv.tsum_eq (prefixTailAppendEquiv P m).symm]
  let g : (Σ n : ℕ, {p : Fin P.length → ℕ // Antitone p ∧ ∀ i, max 1 (m + 1 + n) ≤ p i}) → ℝ :=
    fun z ↦ (∏ i : Fin P.length, 1 / ((z.2.1 i : ℝ) ^ P[i])) / ((m + 1 + z.1 : ℝ) ^ j)
  have hg_eq : (fun z ↦ ∏ i : Fin (P ++ [j]).length,
      1 / ((((prefixTailSnocLenEquiv P j m).symm
        ((prefixTailAppendEquiv P m).symm z)).1 i : ℝ) ^ (P ++ [j])[i])) = g :=
    funext fun ⟨n, p⟩ ↦ prefixTailSnoc_term_eq P j m n p
  rw [hg_eq]
  have hg_nonneg : ∀ z, 0 ≤ g z := fun z ↦ by dsimp [g]; positivity
  have htsum_eq : (∑' z, g z) = ∑' n : ℕ, ∑' p, g ⟨n, p⟩ := by
    by_cases h1 : Summable (fun p : {p : Fin P.length → ℕ // Antitone p ∧ ∀ i, max 1 1 ≤ p i} ↦
        ∏ i : Fin P.length, 1 / ((p.1 i : ℝ) ^ P[i]))
    · have hfib : ∀ n : ℕ, Summable (fun p ↦ g ⟨n, p⟩) := fun n ↦ by
        have hn := (summable_prefixTail_iff_of_pos P le_rfl (by omega : 1 ≤ m + 1 + n)).mp h1
        simpa [g, div_eq_mul_inv] using hn.mul_right (((m + 1 + n : ℝ) ^ j)⁻¹)
      exact tsum_sigma_nonneg_of_equiv hg_nonneg hfib
    · have hnot_all : ∀ n : ℕ, ¬ Summable (fun p ↦ g ⟨n, p⟩) := fun n hn ↦ by
        have hpos : (0 : ℝ) < (m + 1 + n : ℝ) ^ j := by positivity
        have hn' : Summable (fun p : {p : Fin P.length → ℕ //
            Antitone p ∧ ∀ i, max 1 (m + 1 + n) ≤ p i} ↦
            ∏ i : Fin P.length, 1 / ((p.1 i : ℝ) ^ P[i])) := by
          simpa [g, div_eq_mul_inv, hpos.ne'] using hn.mul_right ((m + 1 + n : ℝ) ^ j)
        exact h1 ((summable_prefixTail_iff_of_pos P le_rfl (by omega : 1 ≤ m + 1 + n)).mpr hn')
      have hnot_sig : ¬ Summable g := fun hs ↦ hnot_all 0 (hs.comp_injective sigma_mk_injective)
      rw [tsum_eq_zero_of_not_summable hnot_sig]
      simp [tsum_eq_zero_of_not_summable (hnot_all _)]
  rw [htsum_eq]
  refine tsum_congr fun n ↦ ?_
  dsimp [g]
  rw [tsum_div_const, prefixTailSum_def]
  rfl

private lemma summable_multipleZetaStar_spinePrefix (r : ℕ) :
    Summable (fun n : {n : Fin (spinePrefix r).length → ℕ // Antitone n} ↦
      ∏ i : Fin (spinePrefix r).length, 1 / ((n.1 i + 1 : ℝ) ^ (spinePrefix r)[i])) := by
  let eSub : {n : Fin (spinePrefix r).length → ℕ // Antitone n} ≃
      {n : Fin (r + 1) → ℕ // Antitone n} :=
    { toFun := fun n ↦ ⟨fun i ↦ n.1 (Fin.cast (spinePrefix_length r).symm i),
        fun _ _ hab ↦ n.2 hab⟩
      invFun := fun n ↦ ⟨fun i ↦ n.1 (Fin.cast (spinePrefix_length r) i),
        fun _ _ hab ↦ n.2 hab⟩
      left_inv := fun n ↦ Subtype.ext (funext fun _ ↦ congr_arg n.1 (Fin.ext rfl))
      right_inv := fun n ↦ Subtype.ext (funext fun _ ↦ congr_arg n.1 (Fin.ext rfl)) }
  rw [← (eSub.trans (antitoneSuccEquiv r)).symm.summable_iff]
  refine (summable_sigma_of_nonneg (fun z ↦ by
      dsimp only [Function.comp_apply]
      positivity)).mpr ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
  have hsum : (fun x : ℕ ↦ ∑' y : BoundedAntitone r x,
      ((fun n : {n : Fin (spinePrefix r).length → ℕ // Antitone n} ↦
        ∏ i : Fin (spinePrefix r).length, 1 / ((n.1 i + 1 : ℝ) ^ (spinePrefix r)[i])) ∘
          (eSub.trans (antitoneSuccEquiv r)).symm) ⟨x, y⟩) =
      fun n : ℕ ↦ boundedAntitoneSum n r / ((n + 1 : ℝ) ^ 1) := by
    ext n
    rw [tsum_fintype, pow_one, boundedAntitoneSum_def, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [Function.comp_apply, Equiv.symm_trans_apply]
    have hprod := Fintype.prod_equiv (finCongr (spinePrefix_length r))
      (fun i : Fin (spinePrefix r).length ↦
        1 / ((((eSub.symm ((antitoneSuccEquiv r).symm ⟨n, y⟩)).1 i : ℕ) + 1 : ℝ) ^
          (spinePrefix r)[i]))
      (fun i : Fin (r + 1) ↦
        1 / (((((antitoneSuccEquiv r).symm ⟨n, y⟩).1 i : ℕ) + 1 : ℝ) ^
          (spinePrefix r)[i.val]))
      (fun i ↦ by
        simp only [eSub, Equiv.coe_fn_symm_mk, finCongr_apply, Fin.val_cast]
        rfl)
    rw [hprod, Fin.prod_univ_succ]
    have h0 : 1 / (((((antitoneSuccEquiv r).symm ⟨n, y⟩).1 0 : ℕ) + 1 : ℝ) ^
        (spinePrefix r)[(0 : Fin (r + 1)).val]) = 1 / ((n + 1 : ℝ) ^ 2) := by
      simp
    have htail : (∏ i : Fin r, 1 / (((((antitoneSuccEquiv r).symm ⟨n, y⟩).1 i.succ : ℕ) + 1 : ℝ) ^
        (spinePrefix r)[i.succ.val])) = ∏ i : Fin r, 1 / ((y.1 i : ℕ) + 1 : ℝ) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : i.val < r := i.isLt
      simp [spinePrefix_getElem_succ r hi]
    rw [h0, htail, sq, ← div_div, div_mul_eq_mul_div]
  rw [hsum]
  exact summable_boundedAntitoneSum_div_pow le_rfl r

/-- Summability of the defining series for `MultipleZeta.prefixTailSum` on admissible prefixes. -/
theorem summable_prefixTailSum {P : List ℕ} (hP1 : ∀ x ∈ P, 1 ≤ x)
    (hP0 : ∀ h : P ≠ [], 2 ≤ P[0]'(List.length_pos_of_ne_nil h)) (m : ℕ) :
    Summable (fun n : {n : Fin P.length → ℕ // Antitone n ∧ ∀ i, max 1 m ≤ n i} ↦
      ∏ i : Fin P.length, 1 / ((n.1 i : ℝ) ^ P[i])) := by
  cases P with
  | nil =>
    have : Finite {n : Fin ([] : List ℕ).length → ℕ // Antitone n ∧ ∀ i, max 1 m ≤ n i} :=
      Finite.of_equiv Unit (prefixTailNilEquiv m).symm
    exact Summable.of_finite
  | cons a P' =>
    have ha : 2 ≤ a := hP0 (List.cons_ne_nil a P')
    let Q := spinePrefix P'.length
    have hlen : (a :: P').length = Q.length := by simp [Q]
    let φ : {n : Fin (a :: P').length → ℕ // Antitone n ∧ ∀ i, max 1 m ≤ n i} →
        {n : Fin Q.length → ℕ // Antitone n} :=
      fun n ↦ ⟨fun i ↦ n.1 (Fin.cast hlen.symm i) - 1,
        fun _ _ hij ↦ Nat.sub_le_sub_right (n.2.1 hij) 1⟩
    have hφ_inj : Function.Injective φ := fun n₁ n₂ hn ↦ Subtype.ext (funext fun i ↦ by
      have h1 : 1 ≤ n₁.1 i := le_trans (le_max_left 1 m) (n₁.2.2 i)
      have h2 : 1 ≤ n₂.1 i := le_trans (le_max_left 1 m) (n₂.2.2 i)
      have heq := congr_fun (congr_arg Subtype.val hn) (Fin.cast hlen i)
      have hcast : Fin.cast hlen.symm (Fin.cast hlen i) = i := Fin.ext rfl
      dsimp only [φ] at heq
      rw [hcast] at heq
      omega)
    have hdom := (summable_multipleZetaStar_spinePrefix P'.length).comp_injective hφ_inj
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hdom
    dsimp only [Function.comp_apply, φ]
    have hprod := Fintype.prod_equiv (finCongr hlen)
      (fun i : Fin (a :: P').length ↦ 1 / ((n.1 i : ℝ) ^ (a :: P')[i]))
      (fun i : Fin Q.length ↦
        1 / ((n.1 (Fin.cast hlen.symm i) : ℝ) ^ (a :: P')[(Fin.cast hlen.symm i).val]))
      (fun i ↦ by simp only [finCongr_apply]; rfl)
    rw [hprod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
    have hi1 : 1 ≤ n.1 (Fin.cast hlen.symm i) := le_trans (le_max_left 1 m) (n.2.2 _)
    have hcast_eq : ((n.1 (Fin.cast hlen.symm i) - 1 : ℕ) : ℝ) + 1 =
        (n.1 (Fin.cast hlen.symm i) : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hi1
    rw [hcast_eq]
    have hn_ge1 : (1 : ℝ) ≤ (n.1 (Fin.cast hlen.symm i) : ℝ) := by exact_mod_cast hi1
    have hexp : Q[i.val] ≤ (a :: P')[(Fin.cast hlen.symm i).val] := by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [Q, spinePrefix_getElem_zero, Fin.val_zero]
        exact ha
      · have hj : j.val < P'.length := by simpa using j.isLt
        simp only [Q, spinePrefix_getElem_succ P'.length hj, Fin.val_succ]
        exact hP1 P'[j.val] (List.mem_cons_of_mem a (List.getElem_mem hj))
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn_ge1 hexp)

/-- For every admissible prefix $P$ and every $m \in \mathbb{N}$, $\Lambda_P(m) > 0$. -/
theorem prefixTailSum_pos {P : List ℕ} (hP1 : ∀ x ∈ P, 1 ≤ x)
    (hP0 : ∀ h : P ≠ [], 2 ≤ P[0]'(List.length_pos_of_ne_nil h)) (m : ℕ) :
    0 < prefixTailSum P m := by
  rw [prefixTailSum_def]
  refine Summable.tsum_pos (summable_prefixTailSum hP1 hP0 m) (fun _ ↦ by positivity)
    ⟨fun _ ↦ max 1 m, antitone_const, fun _ ↦ le_rfl⟩ ?_
  refine Finset.prod_pos fun i _ ↦ ?_
  have hm_pos : (0 : ℝ) < max 1 m := by positivity
  positivity

/-- For every admissible prefix $P$, $m \mapsto \Lambda_P(m)$ is antitone. -/
theorem prefixTailSum_antitone {P : List ℕ} (hP1 : ∀ x ∈ P, 1 ≤ x)
    (hP0 : ∀ h : P ≠ [], 2 ≤ P[0]'(List.length_pos_of_ne_nil h)) :
    Antitone (prefixTailSum P) := by
  intro m₁ m₂ hm
  rw [prefixTailSum_def, prefixTailSum_def]
  let ι : {n : Fin P.length → ℕ // Antitone n ∧ ∀ i, max 1 m₂ ≤ n i} →
      {n : Fin P.length → ℕ // Antitone n ∧ ∀ i, max 1 m₁ ≤ n i} :=
    fun n ↦ ⟨n.1, n.2.1, fun i ↦ le_trans (max_le_max_left 1 hm) (n.2.2 i)⟩
  have hι_inj : Function.Injective ι := fun a b hab ↦
    Subtype.ext (funext fun i ↦ congr_fun (congr_arg Subtype.val hab) i)
  have hf := summable_prefixTailSum hP1 hP0 m₁
  refine Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun s ↦ ?_
  rw [← Finset.sum_image (f := fun x : {n : Fin P.length → ℕ // Antitone n ∧ ∀ i, max 1 m₁ ≤ n i} ↦
    ∏ i : Fin P.length, 1 / ((x.1 i : ℝ) ^ P[i])) (fun x _ y _ h ↦ hι_inj h)]
  exact hf.sum_le_tsum _ fun _ _ ↦ by positivity

private lemma hasSum_telescope_sub {g : ℕ → ℝ} (hanti : ∀ n, g (n + 1) ≤ g n)
    (htend : Filter.Tendsto g Filter.atTop (nhds 0)) :
    HasSum (fun n : ℕ ↦ g n - g (n + 1)) (g 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ sub_nonneg.mpr (hanti n))]
  simp_rw [Finset.sum_range_sub' g]
  simpa using tendsto_const_nhds.sub htend

private lemma hasSum_one_div_mul_succ (m : ℕ) (hm : 1 ≤ m) :
    HasSum (fun n : ℕ ↦ 1 / (((m + n : ℕ) : ℝ) * ((m + n + 1 : ℕ) : ℝ))) (1 / (m : ℝ)) := by
  let g : ℕ → ℝ := fun n ↦ 1 / ((m + n : ℕ) : ℝ)
  have hg_eq : (fun n : ℕ ↦ 1 / (((m + n : ℕ) : ℝ) * ((m + n + 1 : ℕ) : ℝ))) =
      fun n ↦ g n - g (n + 1) := by
    ext n
    dsimp [g]
    have h1 : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + n)
    have h2 : (0 : ℝ) < ((m + n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + n + 1)
    have hadd : ((m + (n + 1) : ℕ) : ℝ) = ((m + n + 1 : ℕ) : ℝ) := by
      rw [← Nat.add_assoc]
    rw [hadd, div_sub_div _ _ h1.ne' h2.ne',
      div_eq_div_iff (mul_pos h1 h2).ne' (mul_pos h1 h2).ne']
    push_cast
    ring
  rw [hg_eq]
  have htend : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (Filter.tendsto_add_atTop_nat m)
    refine h.congr fun n ↦ ?_
    simp [g, Nat.add_comm]
  simpa [g] using hasSum_telescope_sub (fun n ↦ one_div_le_one_div_of_le
    (by exact_mod_cast (by omega : 0 < m + n)) (by exact_mod_cast (by omega : m + n ≤ m + n + 1)))
    htend

/-- Telescoping evaluation $\sum_{n=0}^\infty \frac{1}{(m + n - 1)(m + n)} = \frac{1}{m - 1}$ for
$m \ge 2$. -/
theorem hasSum_one_div_sub_mul (m : ℕ) (hm : 2 ≤ m) :
    HasSum (fun n : ℕ ↦ 1 / (((m + n - 1 : ℕ) : ℝ) * ((m + n : ℕ) : ℝ)))
      (1 / ((m : ℝ) - 1)) := by
  have h1 := hasSum_one_div_mul_succ (m - 1) (by omega)
  have hm_eq : (1 : ℝ) / ((m - 1 : ℕ) : ℝ) = 1 / ((m : ℝ) - 1) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hm_eq] at h1
  refine h1.congr_fun fun n ↦ ?_
  rw [show m - 1 + n = m + n - 1 by omega, show m + n - 1 + 1 = m + n by omega]

private lemma summable_prefixTailSum_append_fibers {P : List ℕ} {j : ℕ}
    (hP1 : ∀ x ∈ P, 1 ≤ x)
    (hP0 : ∀ h : P ≠ [], 2 ≤ P[0]'(List.length_pos_of_ne_nil h))
    (hj : 1 ≤ j) (hPj : P = [] → 2 ≤ j) (m : ℕ) :
    Summable (fun n : ℕ ↦ prefixTailSum P (m + 1 + n) / ((m + 1 + n : ℝ) ^ j)) := by
  have h1' : ∀ x ∈ P ++ [j], 1 ≤ x := fun x hx ↦
    (List.mem_append.mp hx).elim (hP1 x) (fun h ↦ by rw [List.mem_singleton.mp h]; exact hj)
  have h0' : ∀ h : P ++ [j] ≠ [], 2 ≤ (P ++ [j])[0]'(List.length_pos_of_ne_nil h) := by
    intro _
    cases P with
    | nil => simpa using hPj rfl
    | cons a P' => simpa using hP0 (List.cons_ne_nil a P')
  have hsum := (summable_prefixTailSum h1' h0' (m + 1)).comp_injective
    ((prefixTailSnocLenEquiv P j m).trans (prefixTailAppendEquiv P m)).symm.injective
  let g : (Σ n : ℕ, {p : Fin P.length → ℕ // Antitone p ∧ ∀ i, max 1 (m + 1 + n) ≤ p i}) → ℝ :=
    fun z ↦ (∏ i : Fin P.length, 1 / ((z.2.1 i : ℝ) ^ P[i])) / ((m + 1 + z.1 : ℝ) ^ j)
  have hg_sum : Summable g := by
    refine hsum.congr fun ⟨n, p⟩ ↦ ?_
    dsimp only [Function.comp_apply, Equiv.symm_trans_apply]
    exact prefixTailSnoc_term_eq P j m n p
  refine ((summable_sigma_of_nonneg (fun z ↦ by dsimp [g]; positivity)).mp hg_sum).2.congr
    fun n ↦ ?_
  dsimp [g]
  rw [tsum_div_const, prefixTailSum_def]
  rfl

/-- Append recurrence for `MultipleZeta.prefixTailSum` at any positive lower bound $m \ge 1$. -/
theorem prefixTailSum_append_of_pos {P : List ℕ} (j : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    prefixTailSum (P ++ [j]) m =
      ∑' n : ℕ, prefixTailSum P (m + n) / (((m + n : ℕ) : ℝ) ^ j) := by
  have hm1 : (m - 1) + 1 = m := by omega
  have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm1
  have h := prefixTailSum_append_singleton P j (m - 1)
  rw [hm1, hcast] at h
  refine h.trans (tsum_congr fun n ↦ ?_)
  push_cast
  rfl

/-- Summability of the append recurrence series for `MultipleZeta.prefixTailSum` at $m \ge 1$. -/
theorem summable_prefixTailSum_append_of_pos {P : List ℕ} {j : ℕ}
    (hP1 : ∀ x ∈ P, 1 ≤ x)
    (hP0 : ∀ h : P ≠ [], 2 ≤ P[0]'(List.length_pos_of_ne_nil h))
    (hj : 1 ≤ j) (hPj : P = [] → 2 ≤ j) {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun n : ℕ ↦ prefixTailSum P (m + n) / (((m + n : ℕ) : ℝ) ^ j)) := by
  have hm1 : (m - 1) + 1 = m := by omega
  have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm1
  have h := summable_prefixTailSum_append_fibers hP1 hP0 hj hPj (m - 1)
  rw [hm1, hcast] at h
  refine h.congr fun n ↦ ?_
  push_cast
  rfl

private lemma one_div_lt_prefixTailSum_spinePrefix_zero {m : ℕ} (hm : 2 ≤ m) :
    1 / (m : ℝ) < prefixTailSum (spinePrefix 0) m := by
  rw [spinePrefix_zero, ← List.nil_append [2], prefixTailSum_append_of_pos 2 (by omega)]
  simp only [prefixTailSum_nil]
  have hs1 := hasSum_one_div_mul_succ m (by omega)
  have hs2 := summable_prefixTailSum_append_of_pos (P := []) (j := 2) (fun _ h ↦ nomatch h)
    (fun h ↦ absurd rfl h) (by omega) (fun _ ↦ le_rfl) (by omega : 1 ≤ m)
  simp only [prefixTailSum_nil] at hs2
  rw [← hs1.tsum_eq]
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine Summable.tsum_lt_tsum (fun n ↦ ?_) (i := 0) ?_ hs1.summable hs2
  · have hpos : (0 : ℝ) < ((m + n : ℕ) : ℝ) ^ 2 := by positivity
    refine one_div_le_one_div_of_le hpos ?_
    push_cast
    nlinarith
  · have hpos : (0 : ℝ) < ((m + 0 : ℕ) : ℝ) ^ 2 := by positivity
    refine one_div_lt_one_div_of_lt hpos ?_
    push_cast
    nlinarith

private lemma prefixTailSum_spinePrefix_zero_lt {m : ℕ} (hm : 2 ≤ m) :
    prefixTailSum (spinePrefix 0) m < 1 / ((m : ℝ) - 1) := by
  rw [spinePrefix_zero, ← List.nil_append [2], prefixTailSum_append_of_pos 2 (by omega)]
  simp only [prefixTailSum_nil]
  have hs2 := hasSum_one_div_sub_mul m hm
  have hs1 := summable_prefixTailSum_append_of_pos (P := []) (j := 2) (fun _ h ↦ nomatch h)
    (fun h ↦ absurd rfl h) (by omega) (fun _ ↦ le_rfl) (by omega : 1 ≤ m)
  simp only [prefixTailSum_nil] at hs1
  rw [← hs2.tsum_eq]
  refine Summable.tsum_lt_tsum (fun n ↦ ?_) (i := 0) ?_ hs1 hs2.summable
  · have hpos : (0 : ℝ) < ((m + n - 1 : ℕ) : ℝ) * ((m + n : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega) (by omega)
    refine one_div_le_one_div_of_le hpos ?_
    have hsub : ((m + n - 1 : ℕ) : ℝ) = ((m + n : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub]
    nlinarith
  · have hpos : (0 : ℝ) < ((m + 0 - 1 : ℕ) : ℝ) * ((m + 0 : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega) (by omega)
    refine one_div_lt_one_div_of_lt hpos ?_
    have hsub : ((m + 0 - 1 : ℕ) : ℝ) = ((m + 0 : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub]
    nlinarith

private lemma prefixTailSum_spinePrefix_zero_lt_one {m : ℕ} (hm : 2 ≤ m) :
    prefixTailSum (spinePrefix 0) m < prefixTailSum (spinePrefix 1) m := by
  rw [spinePrefix_succ 0, prefixTailSum_append_of_pos 1 (by omega),
    spinePrefix_zero, ← List.nil_append [2], prefixTailSum_append_of_pos 2 (by omega)]
  simp only [prefixTailSum_nil, pow_one]
  have hs1 := summable_prefixTailSum_append_of_pos (P := []) (j := 2) (fun _ h ↦ nomatch h)
    (fun h ↦ absurd rfl h) (by omega) (fun _ ↦ le_rfl) (by omega : 1 ≤ m)
  have hs2 := summable_prefixTailSum_append_of_pos (P := [2]) (j := 1)
    (fun _ hx ↦ by simp_all) (fun _ ↦ by simp) le_rfl (fun h ↦ absurd h (by simp))
    (by omega : 1 ≤ m)
  simp only [prefixTailSum_nil, pow_one] at hs1 hs2
  refine Summable.tsum_lt_tsum (fun n ↦ ?_) (i := 0) ?_ hs1 hs2
  · have hlt := one_div_lt_prefixTailSum_spinePrefix_zero (m := m + n) (by omega)
    rw [spinePrefix_zero] at hlt
    have hpos : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by positivity
    rw [sq, ← div_div]
    exact (div_le_div_iff_of_pos_right hpos).mpr hlt.le
  · have hlt := one_div_lt_prefixTailSum_spinePrefix_zero (m := m + 0) (by omega)
    rw [spinePrefix_zero] at hlt
    have hpos : (0 : ℝ) < ((m + 0 : ℕ) : ℝ) := by positivity
    rw [sq, ← div_div]
    exact (div_lt_div_iff_of_pos_right hpos).mpr hlt

/-- Strict monotonicity $r \mapsto \Lambda_{P_r}(m)$ along the spine prefixes for $m \ge 2$. -/
theorem prefixTailSum_spinePrefix_strictMono (r : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    prefixTailSum (spinePrefix r) m < prefixTailSum (spinePrefix (r + 1)) m := by
  induction r generalizing m with
  | zero => exact prefixTailSum_spinePrefix_zero_lt_one hm
  | succ r ih =>
    rw [spinePrefix_succ (r + 1), prefixTailSum_append_of_pos 1 (by omega)]
    conv_lhs => rw [spinePrefix_succ r, prefixTailSum_append_of_pos 1 (by omega)]
    have hs1 := summable_prefixTailSum_append_of_pos (P := spinePrefix r) (j := 1)
      (fun _ hx ↦ mem_spinePrefix_one_le hx) (fun _ ↦ by simp) le_rfl
      (fun h ↦ absurd h (spinePrefix_ne_nil r)) (by omega : 1 ≤ m)
    have hs2 := summable_prefixTailSum_append_of_pos (P := spinePrefix (r + 1)) (j := 1)
      (fun _ hx ↦ mem_spinePrefix_one_le hx) (fun _ ↦ by simp) le_rfl
      (fun h ↦ absurd h (spinePrefix_ne_nil (r + 1))) (by omega : 1 ≤ m)
    simp only [pow_one] at hs1 hs2 ⊢
    refine Summable.tsum_lt_tsum (fun n ↦ ?_) (i := 0) ?_ hs1 hs2
    · have hpos : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by positivity
      exact (div_le_div_iff_of_pos_right hpos).mpr (ih (by omega : 2 ≤ m + n)).le
    · have hpos : (0 : ℝ) < ((m + 0 : ℕ) : ℝ) := by positivity
      exact (div_lt_div_iff_of_pos_right hpos).mpr (ih (by omega : 2 ≤ m + 0))

/-- Lower bound $\frac{1}{m} < \Lambda_{P_r}(m)$ on the spine prefix tail sum for $m \ge 2$. -/
theorem one_div_lt_prefixTailSum_spinePrefix (r : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    1 / (m : ℝ) < prefixTailSum (spinePrefix r) m := by
  induction r with
  | zero => exact one_div_lt_prefixTailSum_spinePrefix_zero hm
  | succ r ih => exact lt_trans ih (prefixTailSum_spinePrefix_strictMono r hm)

/-- Upper bound $\Lambda_{P_r}(m) < \frac{1}{m - 1}$ on the spine prefix tail sum for $m \ge 2$. -/
theorem prefixTailSum_spinePrefix_lt_one_div_sub (r : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    prefixTailSum (spinePrefix r) m < 1 / ((m : ℝ) - 1) := by
  induction r generalizing m with
  | zero => exact prefixTailSum_spinePrefix_zero_lt hm
  | succ r ih =>
    rw [spinePrefix_succ r, prefixTailSum_append_of_pos 1 (by omega)]
    have hs1 := summable_prefixTailSum_append_of_pos (P := spinePrefix r) (j := 1)
      (fun _ hx ↦ mem_spinePrefix_one_le hx) (fun _ ↦ by simp) le_rfl
      (fun h ↦ absurd h (spinePrefix_ne_nil r)) (by omega : 1 ≤ m)
    have hs2 := hasSum_one_div_sub_mul m hm
    rw [← hs2.tsum_eq]
    simp only [pow_one] at hs1 ⊢
    refine Summable.tsum_lt_tsum (fun n ↦ ?_) (i := 0) ?_ hs1 hs2.summable
    · have hn0 : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by positivity
      have hsub : ((m + n - 1 : ℕ) : ℝ) = ((m + n : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have h1 : prefixTailSum (spinePrefix r) (m + n) < 1 / ((m + n - 1 : ℕ) : ℝ) := by
        rw [hsub]
        exact ih (by omega : 2 ≤ m + n)
      exact (div_le_div_of_nonneg_right h1.le hn0.le).trans_eq (div_div 1 _ _)
    · have hn0 : (0 : ℝ) < ((m + 0 : ℕ) : ℝ) := by positivity
      have hsub : ((m + 0 - 1 : ℕ) : ℝ) = ((m + 0 : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have h1 : prefixTailSum (spinePrefix r) (m + 0) < 1 / ((m + 0 - 1 : ℕ) : ℝ) := by
        rw [hsub]
        exact ih (by omega : 2 ≤ m + 0)
      exact (div_lt_div_of_pos_right h1 hn0).trans_eq (div_div 1 _ _)

private lemma hasSum_two_div_triple (m : ℕ) (hm : 2 ≤ m) :
    HasSum (fun n : ℕ ↦
      2 / (((m + n - 1 : ℕ) : ℝ) * ((m + n : ℕ) : ℝ) * ((m + n + 1 : ℕ) : ℝ)))
      (1 / ((m : ℝ) * ((m : ℝ) - 1))) := by
  let g : ℕ → ℝ := fun n ↦ 1 / (((m + n - 1 : ℕ) : ℝ) * ((m + n : ℕ) : ℝ))
  have hg_eq : (fun n : ℕ ↦
      2 / (((m + n - 1 : ℕ) : ℝ) * ((m + n : ℕ) : ℝ) * ((m + n + 1 : ℕ) : ℝ))) =
      fun n ↦ g n - g (n + 1) := by
    ext n
    dsimp [g]
    rw [show m + (n + 1) = m + n + 1 by omega]
    have h1 : (0 : ℝ) < ((m + n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + n - 1)
    have h2 : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + n)
    have h3 : (0 : ℝ) < ((m + n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + n + 1)
    have hsub1 : ((m + n - 1 : ℕ) : ℝ) = ((m + n : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hadd3 : ((m + n + 1 : ℕ) : ℝ) = ((m + n : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [div_sub_div _ _ (mul_pos h1 h2).ne' (mul_pos h2 h3).ne',
      div_eq_div_iff (mul_pos (mul_pos h1 h2) h3).ne'
        (mul_pos (mul_pos h1 h2) (mul_pos h2 h3)).ne',
      hsub1, hadd3]
    ring
  rw [hg_eq]
  have hanti : ∀ n, g (n + 1) ≤ g n := fun n ↦ by
    dsimp [g]
    rw [show m + (n + 1) = m + n + 1 by omega]
    have h1 : (0 : ℝ) < ((m + n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + n - 1)
    have h2 : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by positivity
    have h3 : (0 : ℝ) < ((m + n + 1 : ℕ) : ℝ) := by positivity
    refine one_div_le_one_div_of_le (mul_pos h1 h2) ?_
    exact mul_le_mul (by exact_mod_cast (by omega : m + n - 1 ≤ m + n))
      (by exact_mod_cast (by omega : m + n ≤ m + n + 1)) (by positivity) (by positivity)
  have htend : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((m + n : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
        (Filter.tendsto_add_atTop_nat m)).congr fun n ↦ by simp [Nat.add_comm]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun n ↦ by dsimp [g]; positivity) (fun n ↦ ?_)
    dsimp [g]
    have h1 : (1 : ℝ) ≤ ((m + n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + n - 1)
    have h2 : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by positivity
    exact one_div_le_one_div_of_le h2 (le_mul_of_one_le_left h2.le h1)
  have hres := hasSum_telescope_sub hanti htend
  have hg0 : g 0 = 1 / ((m : ℝ) * ((m : ℝ) - 1)) := by
    dsimp [g]
    rw [Nat.cast_sub (by omega), Nat.cast_one, mul_comm]
  rwa [hg0] at hres

private lemma sum_one_div_sq_mul_sub_le (m : ℕ) (hm : 2 ≤ m) :
    Summable (fun n : ℕ ↦ 1 / (((m + n : ℕ) : ℝ) ^ 2 * ((m + n - 1 : ℕ) : ℝ))) ∧
      (∑' n : ℕ, 1 / (((m + n : ℕ) : ℝ) ^ 2 * ((m + n - 1 : ℕ) : ℝ))) ≤
        (3 / 4 : ℝ) * (1 / ((m : ℝ) * ((m : ℝ) - 1))) := by
  have htrip := hasSum_two_div_triple m hm
  have hscaled := htrip.mul_left (3 / 4 : ℝ)
  have hle : ∀ n : ℕ, 1 / (((m + n : ℕ) : ℝ) ^ 2 * ((m + n - 1 : ℕ) : ℝ)) ≤
      (3 / 4 : ℝ) *
        (2 / (((m + n - 1 : ℕ) : ℝ) * ((m + n : ℕ) : ℝ) * ((m + n + 1 : ℕ) : ℝ))) := by
    intro n
    have h1 : (0 : ℝ) < ((m + n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + n - 1)
    have h2 : (2 : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + n)
    have h3 : (0 : ℝ) < ((m + n + 1 : ℕ) : ℝ) := by positivity
    have hden1 : (0 : ℝ) < ((m + n : ℕ) : ℝ) ^ 2 * ((m + n - 1 : ℕ) : ℝ) := by positivity
    have hden2 : (0 : ℝ) <
        4 * (((m + n - 1 : ℕ) : ℝ) * ((m + n : ℕ) : ℝ) * ((m + n + 1 : ℕ) : ℝ)) := by positivity
    have heq : (3 / 4 : ℝ) *
        (2 / (((m + n - 1 : ℕ) : ℝ) * ((m + n : ℕ) : ℝ) * ((m + n + 1 : ℕ) : ℝ))) =
        6 / (4 * (((m + n - 1 : ℕ) : ℝ) * ((m + n : ℕ) : ℝ) * ((m + n + 1 : ℕ) : ℝ))) := by
      ring
    rw [heq, div_le_div_iff₀ hden1 hden2]
    have hinc : ((m + n + 1 : ℕ) : ℝ) = ((m + n : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hinc]
    nlinarith
  have hsum : Summable (fun n : ℕ ↦ 1 / (((m + n : ℕ) : ℝ) ^ 2 * ((m + n - 1 : ℕ) : ℝ))) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hscaled.summable
  exact ⟨hsum, hsum.tsum_le_tsum hle hscaled.summable |>.trans hscaled.tsum_eq.le⟩

private lemma prefixTailSum_append_le_three_quarters {S : List ℕ}
    (hS1 : ∀ x ∈ S, 1 ≤ x) (hS0 : ∀ h : S ≠ [], 2 ≤ S[0]'(List.length_pos_of_ne_nil h))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ m ≥ 2, prefixTailSum S m ≤ C / ((m : ℝ) * ((m : ℝ) - 1)))
    {j : ℕ} (hj : 1 ≤ j) (hSj : S = [] → 2 ≤ j) {m : ℕ} (hm : 2 ≤ m) :
    prefixTailSum (S ++ [j]) m ≤ ((3 / 4 : ℝ) * C) / ((m : ℝ) * ((m : ℝ) - 1)) := by
  rw [prefixTailSum_append_of_pos j (by omega)]
  have hfib := summable_prefixTailSum_append_of_pos hS1 hS0 hj hSj (by omega : 1 ≤ m)
  have hker := sum_one_div_sq_mul_sub_le m hm
  have hle : ∀ n : ℕ, prefixTailSum S (m + n) / (((m + n : ℕ) : ℝ) ^ j) ≤
      C * (1 / (((m + n : ℕ) : ℝ) ^ 2 * ((m + n - 1 : ℕ) : ℝ))) := by
    intro n
    have hb := hbound (m + n) (by omega)
    have hm_ge2 : (2 : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + n)
    have hpos_m : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by linarith
    have hsub_pos : (0 : ℝ) < ((m + n : ℕ) : ℝ) - 1 := by linarith
    have hcast_sub : ((m + n : ℕ) : ℝ) - 1 = ((m + n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hpow : ((m + n : ℕ) : ℝ) ^ 1 ≤ ((m + n : ℕ) : ℝ) ^ j :=
      pow_le_pow_right₀ (by linarith) hj
    calc
      prefixTailSum S (m + n) / (((m + n : ℕ) : ℝ) ^ j)
          ≤ (C / (((m + n : ℕ) : ℝ) * (((m + n : ℕ) : ℝ) - 1))) /
              (((m + n : ℕ) : ℝ) ^ j) :=
            div_le_div_of_nonneg_right hb (by positivity)
      _ ≤ (C / (((m + n : ℕ) : ℝ) * (((m + n : ℕ) : ℝ) - 1))) /
              (((m + n : ℕ) : ℝ) ^ 1) :=
            div_le_div_of_nonneg_left (div_nonneg hC (mul_pos hpos_m hsub_pos).le)
              (pow_pos hpos_m 1) hpow
      _ = C * (1 / (((m + n : ℕ) : ℝ) ^ 2 * ((m + n - 1 : ℕ) : ℝ))) := by
            rw [pow_one, hcast_sub]
            ring
  have htsum_le := hfib.tsum_le_tsum hle (hker.1.mul_left C)
  rw [tsum_mul_left] at htsum_le
  exact (htsum_le.trans (mul_le_mul_of_nonneg_left hker.2 hC)).trans_eq (by ring)

private lemma prefixTailSum_singleton_le_of_three_le {a : ℕ} (ha : 3 ≤ a) {m : ℕ} (hm : 2 ≤ m) :
    prefixTailSum [a] m ≤ 1 / ((m : ℝ) * ((m : ℝ) - 1)) := by
  rw [← List.nil_append [a], prefixTailSum_append_of_pos a (by omega)]
  have hfib := summable_prefixTailSum_append_of_pos (P := []) (j := a) (fun _ h ↦ nomatch h)
    (fun h ↦ absurd rfl h) (by omega) (fun _ ↦ by omega) (by omega : 1 ≤ m)
  have hker := sum_one_div_sq_mul_sub_le m hm
  have hle : ∀ n : ℕ, prefixTailSum [] (m + n) / (((m + n : ℕ) : ℝ) ^ a) ≤
      1 / (((m + n : ℕ) : ℝ) ^ 2 * ((m + n - 1 : ℕ) : ℝ)) := by
    intro n
    rw [prefixTailSum_nil]
    have hsub_pos : (0 : ℝ) < ((m + n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < m + n - 1)
    have hm_pos : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by positivity
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hpow3 : ((m + n : ℕ) : ℝ) ^ 3 ≤ ((m + n : ℕ) : ℝ) ^ a :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ m + n)) ha
    have hsub_le : ((m + n - 1 : ℕ) : ℝ) ≤ ((m + n : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m + n - 1 ≤ m + n)
    calc
      ((m + n : ℕ) : ℝ) ^ 2 * ((m + n - 1 : ℕ) : ℝ)
          ≤ ((m + n : ℕ) : ℝ) ^ 2 * ((m + n : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hsub_le (by positivity)
      _ = ((m + n : ℕ) : ℝ) ^ 3 := by ring
      _ ≤ ((m + n : ℕ) : ℝ) ^ a := hpow3
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hden_pos : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
  have hnonneg : 0 ≤ 1 / ((m : ℝ) * ((m : ℝ) - 1)) := by positivity
  exact ((hfib.tsum_le_tsum hle hker.1).trans hker.2).trans (by linarith)

private lemma prefixTailSum_spine_append_le {r j : ℕ} (hj : 2 ≤ j) {m : ℕ} (hm : 2 ≤ m) :
    prefixTailSum (spinePrefix r ++ [j]) m ≤ 1 / ((m : ℝ) * ((m : ℝ) - 1)) := by
  rw [prefixTailSum_append_of_pos j (by omega)]
  have hfib := summable_prefixTailSum_append_of_pos (P := spinePrefix r) (j := j)
    (fun _ hx ↦ mem_spinePrefix_one_le hx) (fun _ ↦ by simp) (by omega)
    (fun h ↦ absurd h (spinePrefix_ne_nil r)) (by omega : 1 ≤ m)
  have hker := sum_one_div_sq_mul_sub_le m hm
  have hle : ∀ n : ℕ, prefixTailSum (spinePrefix r) (m + n) / (((m + n : ℕ) : ℝ) ^ j) ≤
      1 / (((m + n : ℕ) : ℝ) ^ 2 * ((m + n - 1 : ℕ) : ℝ)) := by
    intro n
    have hsp := (prefixTailSum_spinePrefix_lt_one_div_sub r (m := m + n) (by omega)).le
    have hsub_pos : (0 : ℝ) < ((m + n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < m + n - 1)
    have hm_pos : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by positivity
    have hcast_sub : ((m + n : ℕ) : ℝ) - 1 = ((m + n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast_sub] at hsp
    have hpow : ((m + n : ℕ) : ℝ) ^ 2 ≤ ((m + n : ℕ) : ℝ) ^ j :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ m + n)) hj
    calc
      prefixTailSum (spinePrefix r) (m + n) / (((m + n : ℕ) : ℝ) ^ j)
          ≤ (1 / ((m + n - 1 : ℕ) : ℝ)) / (((m + n : ℕ) : ℝ) ^ j) :=
            div_le_div_of_nonneg_right hsp (by positivity)
      _ ≤ (1 / ((m + n - 1 : ℕ) : ℝ)) / (((m + n : ℕ) : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ = 1 / (((m + n : ℕ) : ℝ) ^ 2 * ((m + n - 1 : ℕ) : ℝ)) := by ring
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hden_pos : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
  have hnonneg : 0 ≤ 1 / ((m : ℝ) * ((m : ℝ) - 1)) := by positivity
  exact ((hfib.tsum_le_tsum hle hker.1).trans hker.2).trans (by linarith)

private lemma prefixTailSum_append_list_le {S T : List ℕ}
    (hS1 : ∀ x ∈ S, 1 ≤ x) (hS0 : ∀ h : S ≠ [], 2 ≤ S[0]'(List.length_pos_of_ne_nil h))
    (hSne : S ≠ []) (hT1 : ∀ x ∈ T, 1 ≤ x)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ m ≥ 2, prefixTailSum S m ≤ C / ((m : ℝ) * ((m : ℝ) - 1)))
    {m : ℕ} (hm : 2 ≤ m) :
    prefixTailSum (S ++ T) m ≤ ((3 / 4 : ℝ) ^ T.length * C) / ((m : ℝ) * ((m : ℝ) - 1)) := by
  induction T using List.reverseRecOn generalizing m with
  | nil => simp [hbound m hm]
  | append_singleton T' j ih =>
    have hST1 : ∀ x ∈ S ++ T', 1 ≤ x := fun x hx ↦
      (List.mem_append.mp hx).elim (hS1 x) (fun hx' ↦ hT1 x (List.mem_append_left [j] hx'))
    have hST0 : ∀ h : S ++ T' ≠ [], 2 ≤ (S ++ T')[0]'(List.length_pos_of_ne_nil h) := by
      intro _
      rw [List.getElem_append_left (List.length_pos_of_ne_nil hSne)]
      exact hS0 hSne
    have hj : 1 ≤ j := hT1 j (List.mem_append_right T' (List.mem_singleton_self j))
    have hSTne : S ++ T' ≠ [] := List.append_ne_nil_of_left_ne_nil hSne T'
    have hstep := prefixTailSum_append_le_three_quarters hST1 hST0 (by positivity)
      (fun m' hm' ↦ ih (fun x hx ↦ hT1 x (List.mem_append_left [j] hx)) hm')
      hj (fun h ↦ absurd h hSTne) hm
    rw [← List.append_assoc, List.length_append, List.length_singleton, pow_succ']
    simpa [mul_assoc] using hstep

private lemma list_split_first_ne_one (L : List ℕ) (hL1 : ∀ x ∈ L, 1 ≤ x)
    (hnot : L ≠ List.replicate L.length 1) :
    ∃ (r j : ℕ) (T : List ℕ), 2 ≤ j ∧ L = List.replicate r 1 ++ j :: T := by
  induction L with
  | nil => exact absurd rfl hnot
  | cons x xs ih =>
    rcases eq_or_ne x 1 with rfl | hx1
    · have hxs : xs ≠ List.replicate xs.length 1 := fun h ↦
        hnot (by rw [List.length_cons, List.replicate_succ, ← h])
      obtain ⟨r, j, T, hj, hxs_eq⟩ := ih (fun y hy ↦ hL1 y (List.mem_cons_of_mem 1 hy)) hxs
      exact ⟨r + 1, j, T, hj, by rw [List.replicate_succ, List.cons_append, hxs_eq]⟩
    · have hx_ge1 : 1 ≤ x := hL1 x List.mem_cons_self
      exact ⟨0, x, xs, by omega, by simp⟩

/-- Exponential decay bound along non-spine prefixes: if $P$ is nonempty, admissible, and
satisfies $P_0 \ge 3$ at $j_0 = 0$ or $P_{j_0} \ge 2$ at some $1 \le j_0 < |P|$, then
$\Lambda_P(m) \le \frac{(3/4)^{|P| - j_0 - 1}}{m(m - 1)}$ for all $m \ge 2$. -/
theorem prefixTailSum_le_three_quarters_pow {P : List ℕ} (hPne : P ≠ [])
    (hP0 : 2 ≤ P[0]'(List.length_pos_of_ne_nil hPne)) (hP1 : ∀ x ∈ P, 1 ≤ x)
    {j₀ : ℕ} (hj₀ : j₀ < P.length) (hnot : (j₀ = 0 ∧ 3 ≤ P[0]) ∨ (1 ≤ j₀ ∧ 2 ≤ P[j₀]))
    {m : ℕ} (hm : 2 ≤ m) :
    prefixTailSum P m ≤ ((3 / 4 : ℝ) ^ (P.length - j₀ - 1)) / ((m : ℝ) * ((m : ℝ) - 1)) := by
  cases P with
  | nil => exact absurd rfl hPne
  | cons a P' =>
    have ha : 2 ≤ a := hP0
    have hP'1 : ∀ x ∈ P', 1 ≤ x := fun x hx ↦ hP1 x (List.mem_cons_of_mem a hx)
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hden_nonneg : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
    by_cases ha3 : 3 ≤ a
    · have h1 := prefixTailSum_append_list_le (S := [a]) (T := P')
        (fun x hx ↦ by rw [List.mem_singleton.mp hx]; omega)
        (fun _ ↦ by simpa using ha) (by simp) hP'1 zero_le_one
        (fun m' hm' ↦ prefixTailSum_singleton_le_of_three_le ha3 hm') hm
      have hexp : (a :: P').length - j₀ - 1 ≤ P'.length := by simp
      have hpow : (3 / 4 : ℝ) ^ P'.length * 1 ≤ (3 / 4 : ℝ) ^ ((a :: P').length - j₀ - 1) := by
        rw [mul_one]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
      calc
        prefixTailSum (a :: P') m = prefixTailSum ([a] ++ P') m := rfl
        _ ≤ ((3 / 4 : ℝ) ^ P'.length * 1) / ((m : ℝ) * ((m : ℝ) - 1)) := h1
        _ ≤ ((3 / 4 : ℝ) ^ ((a :: P').length - j₀ - 1)) / ((m : ℝ) * ((m : ℝ) - 1)) :=
          div_le_div_of_nonneg_right hpow hden_nonneg
    · have ha2 : a = 2 := by omega
      have hj₀_pos : 1 ≤ j₀ := by
        rcases hnot with ⟨rfl, h3⟩ | ⟨h1, _⟩
        · simp [ha2] at h3
        · exact h1
      obtain ⟨k, rfl⟩ : ∃ k, j₀ = k + 1 := ⟨j₀ - 1, by omega⟩
      have hk : k < P'.length := by simpa using hj₀
      have hPk2 : 2 ≤ P'[k] := by
        rcases hnot with ⟨h0, _⟩ | ⟨_, h2⟩
        · omega
        · simpa using h2
      have hnot' : P' ≠ List.replicate P'.length 1 := fun h ↦ by
        have h1 : P'[k] = (List.replicate P'.length 1)[k]'(by
            rw [List.length_replicate]; exact hk) := by congr 1
        rw [List.getElem_replicate] at h1
        omega
      obtain ⟨r, j, T, hj, hP'_eq⟩ := list_split_first_ne_one P' hP'1 hnot'
      have hrk : r ≤ k := by
        by_contra! hkr
        have hk_rep : k < (List.replicate r 1).length := by simpa using hkr
        have h1 : P'[k] = (List.replicate r 1 ++ j :: T)[k]'(by
            rw [List.length_append]; omega) := by congr 1
        rw [List.getElem_append_left hk_rep, List.getElem_replicate] at h1
        omega
      have hlen_eq : P'.length = r + 1 + T.length := by
        have h := congr_arg List.length hP'_eq
        simp only [List.length_append, List.length_replicate, List.length_cons] at h
        omega
      have hexp : (a :: P').length - (k + 1) - 1 ≤ T.length := by
        simp only [List.length_cons]
        omega
      have hP_eq : a :: P' = (spinePrefix r ++ [j]) ++ T := by
        rw [ha2, hP'_eq, spinePrefix]
        simp [List.append_assoc]
      have hT1 : ∀ x ∈ T, 1 ≤ x := fun x hx ↦
        hP'1 x (by rw [hP'_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem j hx))
      have hS1 : ∀ x ∈ spinePrefix r ++ [j], 1 ≤ x := fun x hx ↦
        (List.mem_append.mp hx).elim mem_spinePrefix_one_le
          (fun hx' ↦ by rw [List.mem_singleton.mp hx']; omega)
      have h1 := prefixTailSum_append_list_le (S := spinePrefix r ++ [j]) (T := T)
        hS1 (fun _ ↦ by simp) (by simp) hT1 zero_le_one
        (fun m' hm' ↦ prefixTailSum_spine_append_le hj hm') hm
      have hpow : (3 / 4 : ℝ) ^ T.length * 1 ≤ (3 / 4 : ℝ) ^ ((a :: P').length - (k + 1) - 1) := by
        rw [mul_one]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
      calc
        prefixTailSum (a :: P') m = prefixTailSum ((spinePrefix r ++ [j]) ++ T) m := by
          rw [hP_eq]
        _ ≤ ((3 / 4 : ℝ) ^ T.length * 1) / ((m : ℝ) * ((m : ℝ) - 1)) := h1
        _ ≤ ((3 / 4 : ℝ) ^ ((a :: P').length - (k + 1) - 1)) / ((m : ℝ) * ((m : ℝ) - 1)) :=
          div_le_div_of_nonneg_right hpow hden_nonneg

/-- Non-spine upper bound: for any nonempty admissible prefix $P$ not of the form $P_r$,
$\Lambda_P(m) \le \frac{1}{m(m - 1)}$ for all $m \ge 2$. -/
theorem prefixTailSum_le_one_div_mul_sub {P : List ℕ} (hPne : P ≠ [])
    (hP0 : 2 ≤ P[0]'(List.length_pos_of_ne_nil hPne)) (hP1 : ∀ x ∈ P, 1 ≤ x)
    (hPspine : ∀ r, P ≠ spinePrefix r) {m : ℕ} (hm : 2 ≤ m) :
    prefixTailSum P m ≤ 1 / ((m : ℝ) * ((m : ℝ) - 1)) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hden_nonneg : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
  have hpow : ∀ e : ℕ, (3 / 4 : ℝ) ^ e ≤ 1 := fun _ ↦ pow_le_one₀ (by norm_num) (by norm_num)
  by_cases ha3 : 3 ≤ P[0]'(List.length_pos_of_ne_nil hPne)
  · exact (prefixTailSum_le_three_quarters_pow hPne hP0 hP1 (List.length_pos_of_ne_nil hPne)
      (Or.inl ⟨rfl, ha3⟩) hm).trans (div_le_div_of_nonneg_right (hpow _) hden_nonneg)
  · cases P with
    | nil => exact absurd rfl hPne
    | cons a P' =>
      have ha2 : a = 2 := by simp at hP0 ha3; omega
      have hnot : P' ≠ List.replicate P'.length 1 := fun h ↦
        hPspine P'.length (by rw [ha2, spinePrefix, ← h])
      obtain ⟨r, j, T, hj, hP'_eq⟩ := list_split_first_ne_one P'
        (fun x hx ↦ hP1 x (List.mem_cons_of_mem a hx)) hnot
      have hlen : P'.length = r + 1 + T.length := by
        have h := congr_arg List.length hP'_eq
        simp only [List.length_append, List.length_replicate, List.length_cons] at h
        omega
      have hj₀ : r + 1 < (a :: P').length := by simp only [List.length_cons]; omega
      have hr_lt : r < P'.length := by omega
      have hr_eq : P'[r] = (List.replicate r 1 ++ j :: T)[r]'(by
          rw [List.length_append, List.length_replicate, List.length_cons]; omega) := by congr 1
      rw [List.getElem_append_right (by simp)] at hr_eq
      simp only [List.length_replicate, Nat.sub_self, List.getElem_cons_zero] at hr_eq
      have hPj : 2 ≤ (a :: P')[r + 1] := by simpa [hr_eq] using hj
      exact (prefixTailSum_le_three_quarters_pow hPne hP0 hP1 hj₀
        (Or.inr ⟨by omega, hPj⟩) hm).trans (div_le_div_of_nonneg_right (hpow _) hden_nonneg)

end PrefixTailSums

end MultipleZeta
