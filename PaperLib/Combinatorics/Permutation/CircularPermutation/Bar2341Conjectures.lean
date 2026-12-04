module

public import PaperLib.Combinatorics.Permutation.CircularPermutation.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Enumeration Sequence and Growth Conjectures for Circular $\overline{23}41$-Avoidance

Canonical counting sequence `PaperLib.CircularPerm.cardAvoidsPatBar2341` enumerating circular
permutations of length `n` that avoid the Babson–Steingrímsson vincular pattern
$\overline{23}41$, unconditional structural bounds, small-length evaluations, and the two open
asymptotic growth conjectures of Mansour and Shattuck (2021): superexponential growth
(`PaperLib.CircularPerm.PatBar2341SuperexponentialConjecture`) and strict root-monotonicity
(`PaperLib.CircularPerm.PatBar2341LogConvexRootConjecture`).

## Main definitions

- `PaperLib.CircularPerm.cardAvoidsPatBar2341`: counting function for circular
  $\overline{23}41$-avoiding permutations of length `n`.
- `PaperLib.CircularPerm.PatBar2341SuperexponentialConjecture`: Mansour–Shattuck
  superexponential growth conjecture.
- `PaperLib.CircularPerm.PatBar2341LogConvexRootConjecture`: Mansour–Shattuck
  root-monotonicity conjecture.

## Main results

- `PaperLib.CircularPerm.cardAvoidsPatBar2341_def`,
  `PaperLib.CircularPerm.cardAvoidsPatBar2341_eq_card_subtype`,
  `PaperLib.CircularPerm.cardAvoidsPatBar2341_succ`,
  `PaperLib.CircularPerm.cardAvoidsPatBar2341_le_card`,
  `PaperLib.CircularPerm.cardAvoidsPatBar2341_succ_le_factorial`,
  `PaperLib.CircularPerm.cardAvoidsPatBar2341_eq_card_of_lt_four`, small-length values at `0..6`,
  `PaperLib.CircularPerm.cardAvoidsPatBar2341_pos`, and
  `PaperLib.CircularPerm.two_le_cardAvoidsPatBar2341`.
- `PaperLib.CircularPerm.patBar2341SuperexponentialConjecture_iff`,
  `PaperLib.CircularPerm.patBar2341SuperexponentialConjecture_iff_forall`,
  `PaperLib.CircularPerm.patBar2341SuperexponentialConjecture_iff_nat`, and
  `PaperLib.CircularPerm.patBar2341SuperexponentialConjecture_iff_unshifted`.
- `PaperLib.CircularPerm.patBar2341LogConvexRootConjecture_iff`,
  `PaperLib.CircularPerm.PatBar2341LogConvexRootConjecture.strictMono_succ`,
  `PaperLib.CircularPerm.PatBar2341LogConvexRootConjecture.lt_of_lt`,
  `PaperLib.CircularPerm.PatBar2341LogConvexRootConjecture.pow_lt_pow_of_lt`,
  `PaperLib.CircularPerm.PatBar2341LogConvexRootConjecture.eventually_pow_le_of_superexponential`,
  and `PaperLib.CircularPerm.patBar2341_logConvexRoot_small`.

## References

- Miklós Bóna, *Combinatorics of Permutations*, Chapman and Hall/CRC (2022),
  doi:`10.1201/9780429274107`.
- Sergey Kitaev, *Patterns in Permutations and Words*, Springer (2011),
  doi:`10.1007/978-3-642-17333-2`.
- Toufik Mansour and Mark Shattuck, *Circular permutations avoiding the pattern $\overline{23}41$*,
  Pure Mathematics and Applications (2021).
-/

public section

namespace PaperLib

namespace CircularPerm

open _root_.Equiv (Perm)
open _root_.Equiv.Perm

section AvoidanceSequence

/-- Number of circular permutations of length `n` avoiding the vincular pattern $\overline{23}41$.
In the indexing of Mansour and Shattuck (2021), $a_n = |\mathcal{C}_{n + 1}(\overline{23}41)|$
equals `cardAvoidsPatBar2341 (n + 1)` for `1 ≤ n`. -/
@[expose] def cardAvoidsPatBar2341 (n : ℕ) : ℕ :=
  (Finset.univ.filter fun c : CircularPerm n ↦ c.AvoidsVincular VincularPattern.patBar2341).card

/-- Definitional expansion of `cardAvoidsPatBar2341` as a filtered `Finset` cardinality. -/
theorem cardAvoidsPatBar2341_def (n : ℕ) :
    cardAvoidsPatBar2341 n =
      (Finset.univ.filter fun c : CircularPerm n ↦
        c.AvoidsVincular VincularPattern.patBar2341).card := by rfl

/-- Cardinality of the subtype of $\overline{23}41$-avoiding circular permutations of length `n`. -/
theorem cardAvoidsPatBar2341_eq_card_subtype (n : ℕ) :
    cardAvoidsPatBar2341 n =
      Fintype.card {c : CircularPerm n // c.AvoidsVincular VincularPattern.patBar2341} :=
  (Fintype.card_subtype _).symm

/-- Mansour–Shattuck circular-to-linear enumeration bridge: `cardAvoidsPatBar2341 (n + 1)` equals
the number of linear permutations of `Fin n` simultaneously avoiding $\overline{12}3$ and
$41\overline{23}$. -/
theorem cardAvoidsPatBar2341_succ (n : ℕ) :
    cardAvoidsPatBar2341 (n + 1) =
      (Finset.univ.filter fun π : Perm (Fin n) ↦
        Equiv.Perm.AvoidsVincular VincularPattern.patBar123 π ∧
          Equiv.Perm.AvoidsVincular VincularPattern.pat41Bar23 π).card :=
  card_avoidsVincular_patBar2341 n

/-- Trivial upper bound `cardAvoidsPatBar2341 n ≤ Fintype.card (CircularPerm n)`. -/
theorem cardAvoidsPatBar2341_le_card (n : ℕ) :
    cardAvoidsPatBar2341 n ≤ Fintype.card (CircularPerm n) :=
  Finset.card_filter_le _ _

/-- Factorial upper bound `cardAvoidsPatBar2341 (n + 1) ≤ n!`. -/
theorem cardAvoidsPatBar2341_succ_le_factorial (n : ℕ) :
    cardAvoidsPatBar2341 (n + 1) ≤ n.factorial :=
  (cardAvoidsPatBar2341_le_card (n + 1)).trans (card_succ n).le

/-- Every circular permutation of length `n < 4` avoids $\overline{23}41$ by length, so
`cardAvoidsPatBar2341 n = Fintype.card (CircularPerm n)` for `n < 4`. -/
theorem cardAvoidsPatBar2341_eq_card_of_lt_four {n : ℕ} (hn : n < 4) :
    cardAvoidsPatBar2341 n = Fintype.card (CircularPerm n) := by
  have hsize : VincularPattern.patBar2341.pat.size = 4 := rfl
  rw [cardAvoidsPatBar2341_def, Finset.filter_eq_self.mpr fun c _ ↦
    avoidsVincular_of_lt_size c (hsize ▸ hn), Finset.card_univ]

/-- The unique empty circular permutation in `CircularPerm 0` avoids $\overline{23}41$. -/
@[simp, grind =]
theorem cardAvoidsPatBar2341_zero : cardAvoidsPatBar2341 0 = 1 := by
  rw [cardAvoidsPatBar2341_eq_card_of_lt_four (by omega), card_zero]

/-- At length `1`, `cardAvoidsPatBar2341 1 = 1`. -/
@[simp, grind =]
theorem cardAvoidsPatBar2341_one : cardAvoidsPatBar2341 1 = 1 := by
  rw [cardAvoidsPatBar2341_eq_card_of_lt_four (by omega), card_one]

/-- At length `2` ($a_1 = 1$), `cardAvoidsPatBar2341 2 = 1`. -/
@[simp, grind =]
theorem cardAvoidsPatBar2341_two : cardAvoidsPatBar2341 2 = 1 := by
  rw [cardAvoidsPatBar2341_eq_card_of_lt_four (by omega), card_succ]
  rfl

/-- At length `3` ($a_2 = 2$), `cardAvoidsPatBar2341 3 = 2`. -/
theorem cardAvoidsPatBar2341_three : cardAvoidsPatBar2341 3 = 2 := by
  rw [cardAvoidsPatBar2341_eq_card_of_lt_four (by omega), card_succ]
  rfl

/-- At length `4` ($a_3 = 5$), `5` of the `6` circular permutations avoid $\overline{23}41$. -/
theorem cardAvoidsPatBar2341_four : cardAvoidsPatBar2341 4 = 5 := by
  rw [cardAvoidsPatBar2341_succ]
  decide

/-- At length `5` ($a_4 = 15$), `15` of the `24` circular permutations avoid $\overline{23}41$. -/
theorem cardAvoidsPatBar2341_five : cardAvoidsPatBar2341 5 = 15 := by
  rw [cardAvoidsPatBar2341_succ]
  decide

/-- At length `6` ($a_5 = 50$), `50` of the `120` circular permutations avoid $\overline{23}41$. -/
theorem cardAvoidsPatBar2341_six : cardAvoidsPatBar2341 6 = 50 := by
  rw [cardAvoidsPatBar2341_succ]
  decide

private lemma revPerm_avoids_patBar123_and_pat41Bar23 (m : ℕ) :
    Equiv.Perm.AvoidsVincular VincularPattern.patBar123 (Fin.revPerm : Perm (Fin m)) ∧
      Equiv.Perm.AvoidsVincular VincularPattern.pat41Bar23 (Fin.revPerm : Perm (Fin m)) := by
  have h123 : Equiv.Perm.AvoidsVincular VincularPattern.patBar123 (Fin.revPerm : Perm (Fin m)) := by
    rw [Equiv.Perm.avoidsVincular_patBar123_iff]
    intro i _ hi _ ⟨hasc, _⟩
    have _hi_lt : i.val < m := i.isLt
    simp only [Fin.revPerm_apply, Fin.lt_def, Fin.val_rev] at hasc
    omega
  have h1_23 :
      Equiv.Perm.AvoidsVincular VincularPattern.pat1Bar23 (Fin.revPerm : Perm (Fin m)) := by
    rw [Equiv.Perm.avoidsVincular_pat1Bar23_iff]
    intro i j hj hij ⟨hasc, _⟩
    have _hij_val : i.val < j.val := hij
    simp only [Fin.revPerm_apply, Fin.lt_def, Fin.val_rev] at hasc
    omega
  exact ⟨h123, h1_23.avoidsVincular_pat41Bar23_of_pat1Bar23⟩

/-- Second canonical $\{\overline{12}3, 41\overline{23}\}$-avoiding linear permutation on `Fin m`,
reversing the first `m - 1` entries while fixing the final index `m - 1`. -/
private def initRevFixLastPerm (m : ℕ) : Perm (Fin m) where
  toFun x := if x.val + 1 < m then ⟨m - 2 - x.val, by have := x.isLt; omega⟩ else x
  invFun x := if x.val + 1 < m then ⟨m - 2 - x.val, by have := x.isLt; omega⟩ else x
  left_inv x := by
    by_cases hx : x.val + 1 < m
    · have hy : m - 2 - x.val + 1 < m := by omega
      simp only [hx, hy, ↓reduceIte]; ext; dsimp only; omega
    · simp only [hx, ↓reduceIte]
  right_inv x := by
    by_cases hx : x.val + 1 < m
    · have hy : m - 2 - x.val + 1 < m := by omega
      simp only [hx, hy, ↓reduceIte]; ext; dsimp only; omega
    · simp only [hx, ↓reduceIte]

private lemma initRevFixLastPerm_avoids (m : ℕ) :
    Equiv.Perm.AvoidsVincular VincularPattern.patBar123 (initRevFixLastPerm m) ∧
      Equiv.Perm.AvoidsVincular VincularPattern.pat41Bar23 (initRevFixLastPerm m) := by
  have hlt : ∀ {x : Fin m}, x.val + 1 < m →
      (initRevFixLastPerm m x).val = m - 2 - x.val := fun hx ↦ by
    dsimp only [initRevFixLastPerm, _root_.Equiv.coe_fn_mk]; rw [ite_eq_left hx]
  refine ⟨(Equiv.Perm.avoidsVincular_patBar123_iff _).mpr ?_,
    ((Equiv.Perm.avoidsVincular_pat1Bar23_iff _).mpr ?_).avoidsVincular_pat41Bar23_of_pat1Bar23⟩
  · intro i k hi hik ⟨h1, _⟩
    have hi1 : (⟨i.val + 1, hi⟩ : Fin m).val + 1 < m := by
      have : i.val + 1 < k.val := hik; have := k.isLt; dsimp only; omega
    rw [Fin.lt_def, hlt hi, hlt hi1] at h1
    dsimp only at h1; omega
  · intro i j hj hij ⟨h1, _⟩
    have hij_val : i.val < j.val := hij
    rw [Fin.lt_def, hlt (by omega), hlt hj] at h1
    omega

/-- Unconditional positivity: for every `n : ℕ`, there is at least one circular permutation of
length `n` avoiding $\overline{23}41$ (witnessed for `n = m + 1` by the strictly decreasing linear
permutation `Fin.revPerm`). -/
theorem cardAvoidsPatBar2341_pos (n : ℕ) : 0 < cardAvoidsPatBar2341 n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [cardAvoidsPatBar2341_succ, Finset.card_pos]
    exact ⟨Fin.revPerm, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, revPerm_avoids_patBar123_and_pat41Bar23 m⟩⟩

/-- Sharp unconditional lower bound for `3 ≤ n`: at least two circular permutations of length `n`
avoid $\overline{23}41$ (witnessed on `Fin (n - 1)` by `Fin.revPerm` and reversing the first
`n - 2` entries while fixing the last, sharp at `n = 2` where `cardAvoidsPatBar2341 2 = 1`). -/
theorem two_le_cardAvoidsPatBar2341 {n : ℕ} (hn : 3 ≤ n) :
    2 ≤ cardAvoidsPatBar2341 n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have _hm2 : 2 ≤ m := by omega
  rw [cardAvoidsPatBar2341_succ]
  have hne : (Fin.revPerm : Perm (Fin m)) ≠ initRevFixLastPerm m := fun heq ↦ by
    have hv := congrArg (fun σ : Perm (Fin m) ↦ (σ ⟨m - 1, by omega⟩).val) heq
    have h1 : (Fin.revPerm (⟨m - 1, by omega⟩ : Fin m)).val = 0 := by
      simp only [Fin.revPerm_apply, Fin.val_rev]; omega
    have h2 : (initRevFixLastPerm m ⟨m - 1, by omega⟩).val = m - 1 := by
      dsimp only [initRevFixLastPerm, _root_.Equiv.coe_fn_mk]
      rw [ite_eq_right (by omega)]
    omega
  have hsub : ({Fin.revPerm, initRevFixLastPerm m} : Finset (Perm (Fin m))) ⊆
      Finset.univ.filter fun π : Perm (Fin m) ↦
        Equiv.Perm.AvoidsVincular VincularPattern.patBar123 π ∧
          Equiv.Perm.AvoidsVincular VincularPattern.pat41Bar23 π := by
    intro π hπ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hπ
    rcases hπ with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, revPerm_avoids_patBar123_and_pat41Bar23 m⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, initRevFixLastPerm_avoids m⟩
  simpa [Finset.card_pair hne] using Finset.card_le_card hsub

end AvoidanceSequence

section GrowthConjectures

/-- **Mansour–Shattuck Superexponential Growth Conjecture** (Mansour and Shattuck, 2021): there
exists no real constant `c` such that $a_n = |\mathcal{C}_{n + 1}(\overline{23}41)| < c^n$ for all
`1 ≤ n`. -/
@[expose] def PatBar2341SuperexponentialConjecture : Prop :=
  ¬ ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → (cardAvoidsPatBar2341 (n + 1) : ℝ) < c ^ n

/-- Unfolding equivalence for `PatBar2341SuperexponentialConjecture`. -/
theorem patBar2341SuperexponentialConjecture_iff :
    PatBar2341SuperexponentialConjecture ↔
      ¬ ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → (cardAvoidsPatBar2341 (n + 1) : ℝ) < c ^ n := by rfl

/-- Positive universal formulation of `PatBar2341SuperexponentialConjecture`: for every `c : ℝ`,
some `n ≥ 1` satisfies $c^n \le a_n$. -/
theorem patBar2341SuperexponentialConjecture_iff_forall :
    PatBar2341SuperexponentialConjecture ↔
      ∀ c : ℝ, ∃ n : ℕ, 1 ≤ n ∧ c ^ n ≤ (cardAvoidsPatBar2341 (n + 1) : ℝ) := by
  rw [patBar2341SuperexponentialConjecture_iff]
  push Not
  rfl

/-- Natural-number formulation of `PatBar2341SuperexponentialConjecture`: for every `K : ℕ`, some
`n ≥ 1` satisfies $K^n \le a_n$. -/
theorem patBar2341SuperexponentialConjecture_iff_nat :
    PatBar2341SuperexponentialConjecture ↔
      ∀ K : ℕ, ∃ n : ℕ, 1 ≤ n ∧ K ^ n ≤ cardAvoidsPatBar2341 (n + 1) := by
  rw [patBar2341SuperexponentialConjecture_iff_forall]
  constructor
  · intro h K
    rcases h (K : ℝ) with ⟨n, hn, hle⟩
    exact ⟨n, hn, by exact_mod_cast hle⟩
  · intro h c
    by_cases hc : c ≤ 0
    · refine ⟨1, le_rfl, ?_⟩
      rw [pow_one, show (1 + 1 : ℕ) = 2 from rfl, cardAvoidsPatBar2341_two, Nat.cast_one]
      exact hc.trans zero_le_one
    · have hc0 : 0 ≤ c := le_of_lt (not_le.mp hc)
      rcases exists_nat_ge c with ⟨K, hK⟩
      rcases h K with ⟨n, hn, hKn⟩
      refine ⟨n, hn, (pow_le_pow_left₀ hc0 hK n).trans ?_⟩
      exact_mod_cast hKn

/-- Unshifted circular-length formulation of `PatBar2341SuperexponentialConjecture`: there exists
no real constant `c` such that $|\mathcal{C}_m(\overline{23}41)| < c^m$ for all `1 ≤ m`. -/
theorem patBar2341SuperexponentialConjecture_iff_unshifted :
    PatBar2341SuperexponentialConjecture ↔
      ¬ ∃ c : ℝ, ∀ m : ℕ, 1 ≤ m → (cardAvoidsPatBar2341 m : ℝ) < c ^ m := by
  rw [patBar2341SuperexponentialConjecture_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    have hc1 : 1 < c := by
      have h2 := hc 1 le_rfl
      rwa [show (1 + 1 : ℕ) = 2 from rfl, cardAvoidsPatBar2341_two, Nat.cast_one, pow_one] at h2
    refine ⟨c, fun m hm ↦ ?_⟩
    rcases eq_or_lt_of_le hm with rfl | hm2
    · simpa only [cardAvoidsPatBar2341_one, Nat.cast_one, pow_one] using hc1
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have hn1 : 1 ≤ n := by omega
      exact (hc n hn1).trans (pow_lt_pow_right₀ hc1 (Nat.lt_succ_self n))
  · rintro ⟨c, hc⟩
    have hc1 : 1 < c := by
      simpa only [cardAvoidsPatBar2341_one, Nat.cast_one, pow_one] using hc 1 le_rfl
    refine ⟨c ^ 2, fun n hn ↦ ?_⟩
    calc (cardAvoidsPatBar2341 (n + 1) : ℝ)
        < c ^ (n + 1) := hc (n + 1) (by omega)
      _ ≤ c ^ (2 * n) := pow_le_pow_right₀ hc1.le (by omega)
      _ = (c ^ 2) ^ n := pow_mul c 2 n

/-- **Mansour–Shattuck Root-Monotonicity Conjecture** (Mansour and Shattuck, 2021): for every
`1 ≤ n`, the circular $\overline{23}41$-avoidance sequence $a_n =
|\mathcal{C}_{n + 1}(\overline{23}41)|$ satisfies $a_n^{n + 1} < a_{n + 1}^n$ (equivalently,
$n \mapsto a_n^{1 / n}$ is strictly increasing for $n \ge 1$). -/
@[expose] def PatBar2341LogConvexRootConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    cardAvoidsPatBar2341 (n + 1) ^ (n + 1) < cardAvoidsPatBar2341 (n + 2) ^ n

/-- Unfolding equivalence for `PatBar2341LogConvexRootConjecture`. -/
theorem patBar2341LogConvexRootConjecture_iff :
    PatBar2341LogConvexRootConjecture ↔
      ∀ n : ℕ, 1 ≤ n →
        cardAvoidsPatBar2341 (n + 1) ^ (n + 1) < cardAvoidsPatBar2341 (n + 2) ^ n := by rfl

/-- Under `PatBar2341LogConvexRootConjecture`, the sequence $a_n =
|\mathcal{C}_{n + 1}(\overline{23}41)|$ satisfies $a_n < a_{n + 1}$ for every `1 ≤ n`. -/
theorem PatBar2341LogConvexRootConjecture.strictMono_succ
    (h : PatBar2341LogConvexRootConjecture) {n : ℕ} (hn : 1 ≤ n) :
    cardAvoidsPatBar2341 (n + 1) < cardAvoidsPatBar2341 (n + 2) := by
  by_contra hnot
  have hle : cardAvoidsPatBar2341 (n + 2) ≤ cardAvoidsPatBar2341 (n + 1) := not_lt.mp hnot
  have hpow1 : cardAvoidsPatBar2341 (n + 2) ^ n ≤ cardAvoidsPatBar2341 (n + 1) ^ n :=
    Nat.pow_le_pow_left hle n
  have hpow2 : cardAvoidsPatBar2341 (n + 1) ^ n ≤ cardAvoidsPatBar2341 (n + 1) ^ (n + 1) :=
    Nat.pow_le_pow_right (cardAvoidsPatBar2341_pos (n + 1)) (Nat.le_succ n)
  exact not_le_of_gt (h n hn) (hpow1.trans hpow2)

/-- Under `PatBar2341LogConvexRootConjecture`, $a_m < a_n$ whenever `1 ≤ m < n`. -/
theorem PatBar2341LogConvexRootConjecture.lt_of_lt
    (h : PatBar2341LogConvexRootConjecture) {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    cardAvoidsPatBar2341 (m + 1) < cardAvoidsPatBar2341 (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k + 1 := ⟨n - m - 1, by omega⟩
  induction k with
  | zero => exact h.strictMono_succ hm
  | succ k ih =>
    exact (ih (by omega)).trans (h.strictMono_succ (n := m + k + 1) (by omega))

/-- Under `PatBar2341LogConvexRootConjecture`, strict root monotonicity extends to all pairs
`1 ≤ m < n`: $a_m^n < a_n^m$. -/
theorem PatBar2341LogConvexRootConjecture.pow_lt_pow_of_lt
    (h : PatBar2341LogConvexRootConjecture) {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    cardAvoidsPatBar2341 (m + 1) ^ n < cardAvoidsPatBar2341 (n + 1) ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k + 1 := ⟨n - m - 1, by omega⟩
  induction k with
  | zero => exact h m hm
  | succ k ih =>
    set N := m + k + 1
    have h1 : (cardAvoidsPatBar2341 (m + 1) ^ N) ^ (N + 1) <
        (cardAvoidsPatBar2341 (N + 1) ^ m) ^ (N + 1) :=
      Nat.pow_lt_pow_left (ih (by omega)) (by omega)
    have h2 : (cardAvoidsPatBar2341 (N + 1) ^ (N + 1)) ^ m <
        (cardAvoidsPatBar2341 (N + 2) ^ N) ^ m :=
      Nat.pow_lt_pow_left (h N (by omega)) (by omega)
    have hcomb : (cardAvoidsPatBar2341 (m + 1) ^ (N + 1)) ^ N <
        (cardAvoidsPatBar2341 (N + 2) ^ m) ^ N := by
      calc (cardAvoidsPatBar2341 (m + 1) ^ (N + 1)) ^ N
          = (cardAvoidsPatBar2341 (m + 1) ^ N) ^ (N + 1) := by
            rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ < (cardAvoidsPatBar2341 (N + 1) ^ m) ^ (N + 1) := h1
        _ = (cardAvoidsPatBar2341 (N + 1) ^ (N + 1)) ^ m := by
            rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ < (cardAvoidsPatBar2341 (N + 2) ^ N) ^ m := h2
        _ = (cardAvoidsPatBar2341 (N + 2) ^ m) ^ N := by
            rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    exact (Nat.pow_lt_pow_iff_left (by omega : N ≠ 0)).mp hcomb

/-- Combining `PatBar2341LogConvexRootConjecture` with `PatBar2341SuperexponentialConjecture`
upgrades cofinal exponential domination to eventual domination: for every `c : ℝ`, there exists
`N ≥ 1` such that $c^n \le a_n$ holds for **all** `n ≥ N`. -/
theorem PatBar2341LogConvexRootConjecture.eventually_pow_le_of_superexponential
    (hlog : PatBar2341LogConvexRootConjecture)
    (hsup : PatBar2341SuperexponentialConjecture) (c : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → c ^ n ≤ (cardAvoidsPatBar2341 (n + 1) : ℝ) := by
  let b : ℝ := max |c| 1
  have hb0 : 0 ≤ b := le_trans zero_le_one (le_max_right |c| 1)
  rcases patBar2341SuperexponentialConjecture_iff_forall.mp hsup b with ⟨N, hN1, hbN⟩
  refine ⟨N, hN1, fun n hNn ↦ ?_⟩
  have hcb : c ^ n ≤ b ^ n :=
    (le_abs_self (c ^ n)).trans
      ((abs_pow c n).le.trans (pow_le_pow_left₀ (abs_nonneg c) (le_max_left |c| 1) n))
  rcases eq_or_lt_of_le hNn with rfl | hlt
  · exact hcb.trans hbN
  · refine hcb.trans ?_
    have hpow_nat : cardAvoidsPatBar2341 (N + 1) ^ n ≤ cardAvoidsPatBar2341 (n + 1) ^ N :=
      (hlog.pow_lt_pow_of_lt hN1 hlt).le
    have hpow_real : ((b ^ n) ^ N : ℝ) ≤ ((cardAvoidsPatBar2341 (n + 1) : ℝ) ^ N) := by
      calc (b ^ n) ^ N
          = (b ^ N) ^ n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ ≤ (cardAvoidsPatBar2341 (N + 1) : ℝ) ^ n :=
            pow_le_pow_left₀ (pow_nonneg hb0 N) hbN n
        _ ≤ (cardAvoidsPatBar2341 (n + 1) : ℝ) ^ N := by exact_mod_cast hpow_nat
    by_contra hnot
    have hgt : (cardAvoidsPatBar2341 (n + 1) : ℝ) < b ^ n := not_le.mp hnot
    have hpow_gt : (cardAvoidsPatBar2341 (n + 1) : ℝ) ^ N < (b ^ n) ^ N :=
      pow_lt_pow_left₀ hgt (Nat.cast_nonneg _) (by omega)
    exact not_lt_of_ge hpow_real hpow_gt

/-- Unconditional verification of the root-monotonicity inequality $a_n^{n + 1} < a_{n + 1}^n$
for `1 ≤ n ≤ 3` ($1^2 < 2^1$, $2^3 < 5^2$, and $5^4 < 15^3$). -/
theorem patBar2341_logConvexRoot_small {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    cardAvoidsPatBar2341 (n + 1) ^ (n + 1) < cardAvoidsPatBar2341 (n + 2) ^ n := by
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · rw [show 1 + 1 = 2 from rfl, show 1 + 2 = 3 from rfl,
      cardAvoidsPatBar2341_two, cardAvoidsPatBar2341_three]; decide
  · rw [show 2 + 1 = 3 from rfl, show 2 + 2 = 4 from rfl,
      cardAvoidsPatBar2341_three, cardAvoidsPatBar2341_four]; decide
  · rw [show 3 + 1 = 4 from rfl, show 3 + 2 = 5 from rfl,
      cardAvoidsPatBar2341_four, cardAvoidsPatBar2341_five]; decide

end GrowthConjectures

end CircularPerm

end PaperLib
