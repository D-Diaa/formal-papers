module

public import PaperLib.Combinatorics.MatroidHodge.LogConcave
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Top-Heaviness, Flawlessness, Adjacent Sums, and Hoggar–Brenti Binomial Shifts

Order-theoretic and transformation stability properties of finite sequences in combinatorial Hodge
theory of matroids: top-heaviness (`IsTopHeavyFin`), flawlessness (`IsFlawlessFin`), contiguous
window restriction and trailing-zero extension, the `(1 + X)` adjacent-sum convolution
(`adjacentSumSeq`), and the Hoggar–Brenti binomial-shift transformation (`binomialShiftSeq`).

## Main declarations
- `IsTopHeavyFin`, `IsFlawlessFin`, `IsTopHeavyFin.isFlawlessFin`, `IsTopHeavyFin.mono_left`,
  `isTopHeavyFin_choose`, `isFlawlessFin_choose`.
- `IsLogConcaveFin.window`, `HasNoInternalZerosFin.window`,
  `IsLogConcaveFin.snoc_zero`, `HasNoInternalZerosFin.snoc_zero`.
- `adjacentSumSeq`, `adjacentSumSeq_nonneg`, `HasNoInternalZerosFin.adjacentSumSeq`,
  `IsLogConcaveFin.adjacentSumSeq`, `IsLogConcaveFin.isUnimodalFin_adjacentSumSeq`,
  `adjacentSumSeq_eq_coeff_one_add_X_mul`.
- `binomialShiftSeq`, `binomialShiftSeq_nonneg`, `binomialShiftSeq_hasNoInternalZerosFin`,
  `binomialShiftSeq_isTopHeavyFin`, `binomialShiftSeq_isFlawlessFin`,
  `binomialShiftSeq_isLogConcaveFin`, `binomialShiftSeq_isUnimodalFin`,
  `binomialShiftSeq_eq_coeff_sum_X_add_one_pow`.
-/

@[expose] public section

open Finset Polynomial

/-! ### 1. Top-Heaviness and Flawlessness of Finite Sequences -/

section TopHeavyAndFlawless

/-- A finite sequence $a : \mathrm{Fin}\, (n + 1) \to R$ is top-heavy if $a_i \le a_j$ whenever
$0 \le i \le j \le n - i$. -/
def IsTopHeavyFin {R : Type*} [Preorder R] {n : ℕ} (a : Fin (n + 1) → R) : Prop :=
  ∀ (i j : ℕ) (hij : i ≤ j) (hjn : j ≤ n - i),
    a ⟨i, Nat.lt_succ_of_le (hij.trans (hjn.trans (Nat.sub_le n i)))⟩ ≤
      a ⟨j, Nat.lt_succ_of_le (hjn.trans (Nat.sub_le n i))⟩

/-- Definitional unfolding of `IsTopHeavyFin`. -/
lemma isTopHeavyFin_def {R : Type*} [Preorder R] {n : ℕ} (a : Fin (n + 1) → R) :
    IsTopHeavyFin a =
      (∀ (i j : ℕ) (hij : i ≤ j) (hjn : j ≤ n - i),
        a ⟨i, Nat.lt_succ_of_le (hij.trans (hjn.trans (Nat.sub_le n i)))⟩ ≤
          a ⟨j, Nat.lt_succ_of_le (hjn.trans (Nat.sub_le n i))⟩) := rfl

/-- Characterization of `IsTopHeavyFin` as a universal inequality on pairs $i \le j \le n - i$. -/
@[simp, grind =]
lemma isTopHeavyFin_iff {R : Type*} [Preorder R] {n : ℕ} {a : Fin (n + 1) → R} :
    IsTopHeavyFin a ↔
      ∀ (i j : ℕ) (hij : i ≤ j) (hjn : j ≤ n - i),
        a ⟨i, Nat.lt_succ_of_le (hij.trans (hjn.trans (Nat.sub_le n i)))⟩ ≤
          a ⟨j, Nat.lt_succ_of_le (hjn.trans (Nat.sub_le n i))⟩ := Iff.rfl

/-- A finite sequence $a : \mathrm{Fin}\, (n + 1) \to R$ is flawless (weakly top-heavy) if
$a_i \le a_{n - i}$ whenever $2 i \le n$. -/
def IsFlawlessFin {R : Type*} [Preorder R] {n : ℕ} (a : Fin (n + 1) → R) : Prop :=
  ∀ (i : ℕ) (hi : 2 * i ≤ n),
    a ⟨i, Nat.lt_succ_of_le (le_trans (Nat.le_mul_of_pos_left i (by decide)) hi)⟩ ≤
      a ⟨n - i, Nat.lt_succ_of_le (Nat.sub_le n i)⟩

/-- Definitional unfolding of `IsFlawlessFin`. -/
lemma isFlawlessFin_def {R : Type*} [Preorder R] {n : ℕ} (a : Fin (n + 1) → R) :
    IsFlawlessFin a =
      (∀ (i : ℕ) (hi : 2 * i ≤ n),
        a ⟨i, Nat.lt_succ_of_le (le_trans (Nat.le_mul_of_pos_left i (by decide)) hi)⟩ ≤
          a ⟨n - i, Nat.lt_succ_of_le (Nat.sub_le n i)⟩) := rfl

/-- Characterization of `IsFlawlessFin` as $a_i \le a_{n - i}$ for all $2 i \le n$. -/
@[simp, grind =]
lemma isFlawlessFin_iff {R : Type*} [Preorder R] {n : ℕ} {a : Fin (n + 1) → R} :
    IsFlawlessFin a ↔
      ∀ (i : ℕ) (hi : 2 * i ≤ n),
        a ⟨i, Nat.lt_succ_of_le (le_trans (Nat.le_mul_of_pos_left i (by decide)) hi)⟩ ≤
          a ⟨n - i, Nat.lt_succ_of_le (Nat.sub_le n i)⟩ := Iff.rfl

/-- Every top-heavy finite sequence is flawless. -/
theorem IsTopHeavyFin.isFlawlessFin {R : Type*} [Preorder R] {n : ℕ} {a : Fin (n + 1) → R}
    (ha : IsTopHeavyFin a) : IsFlawlessFin a := fun i hi ↦ ha i (n - i) (by omega) le_rfl

/-- Every top-heavy sequence is non-decreasing on its first half ($0 \le i \le j$, $2 j \le n$). -/
theorem IsTopHeavyFin.mono_left {R : Type*} [Preorder R] {n : ℕ} {a : Fin (n + 1) → R}
    (ha : IsTopHeavyFin a) {i j : ℕ} (hij : i ≤ j) (hj : 2 * j ≤ n) :
    a ⟨i, by omega⟩ ≤ a ⟨j, by omega⟩ := ha i j hij (by omega)

/-- Every constant sequence on $\mathrm{Fin}\, (n + 1)$ is top-heavy. -/
theorem isTopHeavyFin_const {R : Type*} [Preorder R] (n : ℕ) (c : R) :
    IsTopHeavyFin (fun _ : Fin (n + 1) ↦ c) := fun _ _ _ _ ↦ le_rfl

/-- Every constant sequence on $\mathrm{Fin}\, (n + 1)$ is flawless. -/
theorem isFlawlessFin_const {R : Type*} [Preorder R] (n : ℕ) (c : R) :
    IsFlawlessFin (fun _ : Fin (n + 1) ↦ c) := (isTopHeavyFin_const n c).isFlawlessFin

private lemma choose_le_choose_of_le_sub {m p q : ℕ} (hpq : p ≤ q) (hqm : q ≤ m - p) :
    m.choose p ≤ m.choose q := by
  have hmono : ∀ {a b : ℕ}, a ≤ b → 2 * b ≤ m → m.choose a ≤ m.choose b :=
    fun {a b} hab hb ↦ by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k hak ih =>
      refine (ih (by omega)).trans (Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos k))
      rw [← Nat.sub_mul_choose_eq m k]; exact Nat.mul_le_mul_right _ (by omega)
  rcases le_or_gt (2 * q) m with hhalf | hhalf
  · exact hmono hpq hhalf
  · rw [← Nat.choose_symm (by omega : q ≤ m)]; exact hmono (by omega) (by omega)

private lemma natCast_le_natCast {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {a b : ℕ} (h : a ≤ b) : (a : R) ≤ (b : R) := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [Nat.cast_succ]; exact le_add_of_nonneg_right zero_le_one)

/-- The binomial sequence $i \mapsto \binom{n}{i}$ is top-heavy. -/
theorem isTopHeavyFin_choose (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (n : ℕ) : IsTopHeavyFin (fun i : Fin (n + 1) ↦ (n.choose i : R)) :=
  fun _ _ hij hjn ↦ natCast_le_natCast (choose_le_choose_of_le_sub hij hjn)

/-- The binomial sequence $i \mapsto \binom{n}{i}$ is flawless. -/
theorem isFlawlessFin_choose (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (n : ℕ) : IsFlawlessFin (fun i : Fin (n + 1) ↦ (n.choose i : R)) :=
  (isTopHeavyFin_choose R n).isFlawlessFin

/-- Positive witness for `IsTopHeavyFin` on a nontrivial carrier: $(1, 2, 2)$ on `Fin 3`. -/
theorem exists_nontrivial_isTopHeavyFin :
    ∃ (n : ℕ) (a : Fin (n + 1) → ℤ), Nontrivial (Fin (n + 1)) ∧ IsTopHeavyFin a := by
  refine ⟨2, ![1, 2, 2], inferInstance, fun i j hij hjn ↦ ?_⟩
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl <;> norm_num
  · obtain rfl : j = 1 := by omega
    exact le_rfl

/-- Separation witness: $(1, 0, 2)$ on `Fin 3` is flawless yet not top-heavy. -/
theorem exists_isFlawlessFin_not_isTopHeavyFin :
    ∃ (n : ℕ) (a : Fin (n + 1) → ℤ),
      Nontrivial (Fin (n + 1)) ∧ IsFlawlessFin a ∧ ¬ IsTopHeavyFin a := by
  refine ⟨2, ![1, 0, 2], inferInstance, fun i hi ↦ ?_, fun h ↦ ?_⟩
  · rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;> norm_num
  · have h01 := h 0 1 (by omega) (by omega); norm_num at h01

/-- Negative witness for `IsTopHeavyFin` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isTopHeavyFin :
    ∃ (n : ℕ) (a : Fin (n + 1) → ℤ), Nontrivial (Fin (n + 1)) ∧ ¬ IsTopHeavyFin a :=
  let ⟨n, a, hnt, _, hnot⟩ := exists_isFlawlessFin_not_isTopHeavyFin; ⟨n, a, hnt, hnot⟩

/-- Positive witness for `IsFlawlessFin` on a nontrivial carrier. -/
theorem exists_nontrivial_isFlawlessFin :
    ∃ (n : ℕ) (a : Fin (n + 1) → ℤ), Nontrivial (Fin (n + 1)) ∧ IsFlawlessFin a :=
  let ⟨n, a, hnt, hth⟩ := exists_nontrivial_isTopHeavyFin; ⟨n, a, hnt, hth.isFlawlessFin⟩

/-- Negative witness for `IsFlawlessFin` on a nontrivial carrier: $(2, 1, 1)$ on `Fin 3`. -/
theorem exists_nontrivial_not_isFlawlessFin :
    ∃ (n : ℕ) (a : Fin (n + 1) → ℤ), Nontrivial (Fin (n + 1)) ∧ ¬ IsFlawlessFin a := by
  refine ⟨2, ![2, 1, 1], inferInstance, fun h ↦ ?_⟩
  have h0 := h 0 (by omega); norm_num at h0

end TopHeavyAndFlawless

/-! ### 2. Contiguous Window Restriction and Trailing-Zero Extension -/

section WindowAndSnocZero

/-- Restricting a log-concave sequence on $\mathrm{Fin}\, N$ to a contiguous window
$i \mapsto a_{\mathrm{offset} + i}$ preserves `IsLogConcaveFin`. -/
theorem IsLogConcaveFin.window {R : Type*} [Monoid R] [Preorder R] {N : ℕ} {a : Fin N → R}
    (hlc : IsLogConcaveFin a) (offset len : ℕ) (hbound : offset + len ≤ N) :
    IsLogConcaveFin (fun i : Fin len ↦ a ⟨offset + i.1, by omega⟩) := fun k hk ↦ by
  dsimp only
  rw [show (⟨offset + (k + 1), by omega⟩ : Fin N) = ⟨offset + k + 1, by omega⟩ from
      Fin.ext (by simp only; omega),
    show (⟨offset + (k + 2), by omega⟩ : Fin N) = ⟨offset + k + 2, by omega⟩ from
      Fin.ext (by simp only; omega)]
  exact hlc (offset + k) (by omega)

/-- Restricting a sequence without internal zeros on $\mathrm{Fin}\, N$ to a contiguous window
$i \mapsto a_{\mathrm{offset} + i}$ preserves `HasNoInternalZerosFin`. -/
theorem HasNoInternalZerosFin.window {R : Type*} [Zero R] [Preorder R] {N : ℕ} {a : Fin N → R}
    (hnz : HasNoInternalZerosFin a) (offset len : ℕ) (hbound : offset + len ≤ N) :
    HasNoInternalZerosFin (fun i : Fin len ↦ a ⟨offset + i.1, by omega⟩) :=
  fun i j k hij hjk hai hak ↦
    hnz (i := ⟨offset + i.1, by omega⟩) (j := ⟨offset + j.1, by omega⟩)
      (k := ⟨offset + k.1, by omega⟩) (Fin.mk_le_mk.mpr (Nat.add_le_add_left hij offset))
      (Fin.mk_le_mk.mpr (Nat.add_le_add_left hjk offset)) hai hak

/-- Appending a trailing zero via `Fin.snoc a 0` preserves `IsLogConcaveFin` for nonnegative
sequences over an ordered semiring. -/
theorem IsLogConcaveFin.snoc_zero {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {n : ℕ} {a : Fin n → R} (hlc : IsLogConcaveFin a) (ha0 : ∀ i, 0 ≤ a i) :
    IsLogConcaveFin (Fin.snoc a (0 : R)) := fun k hk ↦ by
  have h0 : (⟨k, by omega⟩ : Fin (n + 1)) = (⟨k, by omega⟩ : Fin n).castSucc := rfl
  have h1 : (⟨k + 1, by omega⟩ : Fin (n + 1)) = (⟨k + 1, by omega⟩ : Fin n).castSucc := rfl
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hklt | hkeq
  · rw [h0, h1, show (⟨k + 2, hk⟩ : Fin _) = (⟨k + 2, hklt⟩ : Fin n).castSucc from rfl]
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hlc k hklt
  · rw [h0, h1, show (⟨k + 2, hk⟩ : Fin _) = Fin.last n from Fin.ext hkeq,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last, mul_zero]
    exact pow_nonneg (ha0 _) 2

/-- Appending a trailing zero via `Fin.snoc a 0` preserves `HasNoInternalZerosFin`. -/
theorem HasNoInternalZerosFin.snoc_zero {R : Type*} [Zero R] [Preorder R] {n : ℕ}
    {a : Fin n → R} (hnz : HasNoInternalZerosFin a) :
    HasNoInternalZerosFin (Fin.snoc a (0 : R)) := by
  intro i j k hij hjk hai hak
  have hkn : k.1 < n := by
    by_contra hge; have hklt := k.2
    rw [show k = Fin.last n from Fin.ext (by simp only [Fin.val_last]; omega), Fin.snoc_last] at hak
    exact lt_irrefl 0 hak
  rw [show i = (⟨i.1, by omega⟩ : Fin n).castSucc from Fin.ext rfl, Fin.snoc_castSucc] at hai
  rw [show k = (⟨k.1, hkn⟩ : Fin n).castSucc from Fin.ext rfl, Fin.snoc_castSucc] at hak
  rw [show j = (⟨j.1, by omega⟩ : Fin n).castSucc from Fin.ext rfl, Fin.snoc_castSucc]
  exact hnz (Fin.mk_le_mk.mpr hij) (Fin.mk_le_mk.mpr hjk) hai hak

end WindowAndSnocZero

/-! ### 3. Adjacent-Sum Transformation -/

section AdjacentSum

/-- The adjacent-sum sequence $(b_0, \dots, b_n)$ of $a : \mathrm{Fin}\, n \to R$, matching the
coefficients of $(1 + X) \sum_{i = 0}^{n - 1} a_i X^i$: $b_k = a_k + a_{k - 1}$ with out-of-range
terms taken to be $0$. -/
def adjacentSumSeq {R : Type*} [AddCommMonoid R] {n : ℕ} (a : Fin n → R) : Fin (n + 1) → R :=
  fun k ↦ (if hk : k.1 < n then a ⟨k.1, hk⟩ else 0) +
    (if hk : 0 < k.1 then a ⟨k.1 - 1, by omega⟩ else 0)

/-- Definitional unfolding of `adjacentSumSeq`. -/
lemma adjacentSumSeq_def {R : Type*} [AddCommMonoid R] {n : ℕ} (a : Fin n → R) :
    adjacentSumSeq a = fun k ↦ (if hk : k.1 < n then a ⟨k.1, hk⟩ else 0) +
      (if hk : 0 < k.1 then a ⟨k.1 - 1, by omega⟩ else 0) := rfl

/-- Entrywise evaluation of `adjacentSumSeq`. -/
lemma adjacentSumSeq_apply {R : Type*} [AddCommMonoid R] {n : ℕ} (a : Fin n → R)
    (k : Fin (n + 1)) :
    adjacentSumSeq a k = (if hk : k.1 < n then a ⟨k.1, hk⟩ else 0) +
      (if hk : 0 < k.1 then a ⟨k.1 - 1, by omega⟩ else 0) := rfl

/-- The adjacent-sum sequence of an empty sequence vanishes. -/
@[simp]
lemma adjacentSumSeq_zero_length {R : Type*} [AddCommMonoid R] (a : Fin 0 → R) (k : Fin 1) :
    adjacentSumSeq a k = 0 := by fin_cases k; simp [adjacentSumSeq_apply]

/-- The leading entry of `adjacentSumSeq a` agrees with `a 0`. -/
@[simp]
lemma adjacentSumSeq_zero {R : Type*} [AddCommMonoid R] {n : ℕ} (a : Fin (n + 1) → R) :
    adjacentSumSeq a 0 = a 0 := by simp [adjacentSumSeq_apply]

/-- The final entry of `adjacentSumSeq a` agrees with `a (Fin.last n)`. -/
@[simp]
lemma adjacentSumSeq_last {R : Type*} [AddCommMonoid R] {n : ℕ} (a : Fin (n + 1) → R) :
    adjacentSumSeq a (Fin.last (n + 1)) = a (Fin.last n) := by simp [adjacentSumSeq_apply, Fin.last]

/-- Expresses `adjacentSumSeq a k` as the sum of two adjacent entries of `zeroExtendFin a`. -/
lemma adjacentSumSeq_eq_zeroExtendFin_add {R : Type*} [AddCommMonoid R] {n : ℕ} (a : Fin n → R)
    (k : Fin (n + 1)) :
    adjacentSumSeq a k = zeroExtendFin a (k.1 : ℤ) + zeroExtendFin a ((k.1 : ℤ) - 1) := by
  rw [adjacentSumSeq_apply]
  refine congrArg₂ (· + ·) ?_ ?_
  · split_ifs with hk
    · exact (zeroExtendFin_natCast a hk).symm
    · exact (zeroExtendFin_of_le a (by omega)).symm
  · split_ifs with hk
    · rw [show ((k.1 : ℤ) - 1) = ((k.1 - 1 : ℕ) : ℤ) by omega,
        zeroExtendFin_natCast a (by omega)]
    · exact (zeroExtendFin_of_neg a (by omega)).symm

/-- `adjacentSumSeq` matches the coefficients of $(1 + X) \sum_{i : \mathrm{Fin}\, n} a_i X^i$. -/
theorem adjacentSumSeq_eq_coeff_one_add_X_mul {R : Type*} [CommSemiring R] {n : ℕ}
    (a : Fin n → R) (k : Fin (n + 1)) :
    adjacentSumSeq a k = ((1 + X) * ∑ i : Fin n, C (a i) * X ^ i.1).coeff k.1 := by
  have hcoeff (m : ℕ) :
      (∑ i : Fin n, C (a i) * X ^ i.1).coeff m = if hm : m < n then a ⟨m, hm⟩ else 0 := by
    rw [finsetSum_coeff]; simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    split_ifs with hm
    · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin n)
        (fun b _ hne ↦ by simp [show m ≠ b.1 from fun h ↦ hne (Fin.ext h.symm)])
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]; simp
    · exact Finset.sum_eq_zero fun b _ ↦ by simp [show m ≠ b.1 by omega]
  rw [add_mul, one_mul, coeff_add, hcoeff k.1, adjacentSumSeq_apply]; congr 1
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
  · simp [hk0]
  · have hkm : (X * ∑ i : Fin n, C (a i) * X ^ i.1).coeff k.1 =
        (∑ i : Fin n, C (a i) * X ^ i.1).coeff (k.1 - 1) := by
      conv_lhs => rw [show k.1 = (k.1 - 1) + 1 by omega]
      rw [coeff_X_mul]
    rw [hkm, hcoeff]; simp [hkpos, show k.1 - 1 < n by omega]

/-- Nonnegativity preservation under `adjacentSumSeq`. -/
theorem adjacentSumSeq_nonneg {R : Type*} [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    {n : ℕ} {a : Fin n → R} (ha0 : ∀ i, 0 ≤ a i) (k : Fin (n + 1)) :
    0 ≤ adjacentSumSeq a k := by
  rw [adjacentSumSeq_eq_zeroExtendFin_add]
  exact add_nonneg (zeroExtendFin_nonneg ha0 _) (zeroExtendFin_nonneg ha0 _)

/-- Internal zero-freeness preservation under `adjacentSumSeq` for nonnegative sequences. -/
theorem HasNoInternalZerosFin.adjacentSumSeq {R : Type*} [AddCommMonoid R] [LinearOrder R]
    [IsOrderedCancelAddMonoid R] {n : ℕ} {a : Fin n → R} (hnoz : HasNoInternalZerosFin a)
    (ha0 : ∀ i, 0 ≤ a i) : HasNoInternalZerosFin (_root_.adjacentSumSeq a) := by
  intro i j k hij hjk hai hak
  rw [adjacentSumSeq_eq_zeroExtendFin_add] at hai hak ⊢
  have hex (m : Fin (n + 1)) (hm : 0 < _root_.zeroExtendFin a (m.1 : ℤ) +
      _root_.zeroExtendFin a ((m.1 : ℤ) - 1)) :
      ∃ x : ℤ, (x = m.1 ∨ x = (m.1 : ℤ) - 1) ∧ 0 < _root_.zeroExtendFin a x := by
    by_contra! hall
    exact hm.not_ge ((add_le_add (hall _ (Or.inl rfl)) (hall _ (Or.inr rfl))).trans_eq (add_zero 0))
  obtain ⟨x₁, hx₁, hpos₁⟩ := hex i hai; obtain ⟨x₃, hx₃, hpos₃⟩ := hex k hak
  have hij' : (i.1 : ℤ) ≤ (j.1 : ℤ) := by exact_mod_cast (Fin.le_iff_val_le_val.mp hij)
  have hjk' : (j.1 : ℤ) ≤ (k.1 : ℤ) := by exact_mod_cast (Fin.le_iff_val_le_val.mp hjk)
  rcases le_or_gt x₁ ((j.1 : ℤ) - 1) with hle | hgt
  · exact add_pos_of_nonneg_of_pos (zeroExtendFin_nonneg ha0 _)
      (hnoz.zeroExtendFin hle (by rcases hx₃ with rfl | rfl <;> omega) hpos₁ hpos₃)
  · have hx₁_eq : x₁ = (j.1 : ℤ) := by rcases hx₁ with rfl | rfl <;> omega
    exact add_pos_of_pos_of_nonneg (hx₁_eq ▸ hpos₁) (zeroExtendFin_nonneg ha0 _)

/-- Log-concavity preservation under `adjacentSumSeq` for nonnegative internal-zero-free
log-concave sequences over a linearly ordered integral domain. -/
theorem IsLogConcaveFin.adjacentSumSeq {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {a : Fin n → R} (hlc : IsLogConcaveFin a)
    (ha0 : ∀ i, 0 ≤ a i) (hnoz : HasNoInternalZerosFin a) :
    IsLogConcaveFin (_root_.adjacentSumSeq a) := fun k hk ↦ by
  simp_rw [adjacentSumSeq_eq_zeroExtendFin_add]
  rw [show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega,
    show (((k + 2 : ℕ) : ℤ) - 1) = ((k + 1 : ℕ) : ℤ) by omega]
  have h1 := hlc.zeroExtendFin_mul_le ha0 hnoz (i := (k : ℤ)) (j := (k : ℤ)) le_rfl
  have h2 := hlc.zeroExtendFin_mul_le ha0 hnoz (i := ((k + 1 : ℕ) : ℤ))
    (j := ((k + 1 : ℕ) : ℤ)) le_rfl
  have h3 := hlc.zeroExtendFin_mul_le ha0 hnoz
    (i := (k : ℤ)) (j := ((k + 1 : ℕ) : ℤ)) (by omega)
  rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega] at h1
  rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
    show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by omega] at h2
  rw [show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by omega] at h3
  set A_1 := zeroExtendFin a ((k : ℤ) - 1); set A0 := zeroExtendFin a (k : ℤ)
  set A1 := zeroExtendFin a ((k + 1 : ℕ) : ℤ); set A2 := zeroExtendFin a ((k + 2 : ℕ) : ℤ)
  rw [← sub_nonneg, show (A1 + A0) ^ 2 - (A0 + A_1) * (A2 + A1) =
    (A1 * A1 - A0 * A2) + (A0 * A0 - A_1 * A1) + (A0 * A1 - A_1 * A2) by ring]
  exact add_nonneg (add_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1)) (sub_nonneg.mpr h3)

/-- Unimodality of `adjacentSumSeq a` for any nonnegative internal-zero-free log-concave sequence
over a linearly ordered integral domain. -/
theorem IsLogConcaveFin.isUnimodalFin_adjacentSumSeq {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {a : Fin n → R} (hlc : IsLogConcaveFin a)
    (ha0 : ∀ i, 0 ≤ a i) (hnoz : HasNoInternalZerosFin a) :
    IsUnimodalFin (_root_.adjacentSumSeq a) :=
  (hlc.adjacentSumSeq ha0 hnoz).isUnimodalFin (Nat.succ_pos n)
    (adjacentSumSeq_nonneg ha0) (hnoz.adjacentSumSeq ha0)

end AdjacentSum

/-! ### 4. Hoggar–Brenti Binomial-Shift Transformation -/

section BinomialShift

/-- The Hoggar–Brenti binomial-shift transformation of $a : \mathrm{Fin}\, (r + 1) \to R$:
$b_k = \sum_{i = 0}^k \binom{r - i}{k - i} a_i$. On reversed polynomials this corresponds to
$\sum_{k = 0}^r b_k X^{r - k} = \sum_{i = 0}^r a_i (X + 1)^{r - i}$. -/
def binomialShiftSeq {R : Type*} [CommSemiring R] {r : ℕ} (a : Fin (r + 1) → R) :
    Fin (r + 1) → R :=
  fun k ↦ ∑ i : Fin (k.1 + 1), ((r - i.1).choose (k.1 - i.1) : R) * a ⟨i.1, by omega⟩

/-- Definitional unfolding of `binomialShiftSeq`. -/
lemma binomialShiftSeq_def {R : Type*} [CommSemiring R] {r : ℕ} (a : Fin (r + 1) → R) :
    binomialShiftSeq a = fun k ↦
      ∑ i : Fin (k.1 + 1), ((r - i.1).choose (k.1 - i.1) : R) * a ⟨i.1, by omega⟩ := rfl

/-- Entrywise evaluation of `binomialShiftSeq`. -/
lemma binomialShiftSeq_apply {R : Type*} [CommSemiring R] {r : ℕ} (a : Fin (r + 1) → R)
    (k : Fin (r + 1)) :
    binomialShiftSeq a k =
      ∑ i : Fin (k.1 + 1), ((r - i.1).choose (k.1 - i.1) : R) * a ⟨i.1, by omega⟩ := rfl

/-- The leading entry of `binomialShiftSeq a` agrees with `a 0`. -/
@[simp]
lemma binomialShiftSeq_zero {R : Type*} [CommSemiring R] {r : ℕ} (a : Fin (r + 1) → R) :
    binomialShiftSeq a 0 = a 0 := by
  change ∑ i : Fin 1, _ = _; rw [Fin.sum_univ_one]; simp

/-- The final entry of `binomialShiftSeq a` is the total sum $\sum_i a_i$. -/
lemma binomialShiftSeq_last {R : Type*} [CommSemiring R] {r : ℕ} (a : Fin (r + 1) → R) :
    binomialShiftSeq a (Fin.last r) = ∑ i : Fin (r + 1), a i := by
  rw [binomialShiftSeq_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Fin.last]

private lemma binomialShiftSeq_eq_sum_univ_choose_sub {R : Type*} [CommSemiring R] {r : ℕ}
    (a : Fin (r + 1) → R) (k : Fin (r + 1)) :
    binomialShiftSeq a k = ∑ i : Fin (r + 1), ((r - i.1).choose (r - k.1) : R) * a i := by
  have hL : binomialShiftSeq a k = ∑ i ∈ Finset.range (k.1 + 1),
      ((r - i).choose (r - k.1) : R) * zeroExtendFin a (i : ℤ) := by
    rw [binomialShiftSeq_apply, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [zeroExtendFin_natCast a (by omega), show k.1 - i.1 = (r - i.1) - (r - k.1) by omega,
        Nat.choose_symm (by omega : r - k.1 ≤ r - i.1)]
  have hR : ∑ i : Fin (r + 1), ((r - i.1).choose (r - k.1) : R) * a i =
      ∑ i ∈ range (r + 1), ((r - i).choose (r - k.1) : R) * zeroExtendFin a (i : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [zeroExtendFin_natCast a i.2]
  rw [hL, hR]
  refine Finset.sum_subset (Finset.range_mono k.2) fun i hi hnot ↦ ?_
  simp only [Finset.mem_range] at hi hnot
  rw [Nat.choose_eq_zero_of_lt (by omega : r - i < r - k.1), Nat.cast_zero, zero_mul]

/-- Polynomial coefficient identity: `binomialShiftSeq a k` is the coefficient of $X^{r - k}$ in
$\sum_{i = 0}^r a_i (X + 1)^{r - i}$. -/
theorem binomialShiftSeq_eq_coeff_sum_X_add_one_pow {R : Type*} [CommSemiring R] {r : ℕ}
    (a : Fin (r + 1) → R) (k : Fin (r + 1)) :
    binomialShiftSeq a k =
      (∑ i : Fin (r + 1), C (a i) * (X + 1) ^ (r - i.1)).coeff (r - k.1) := by
  rw [binomialShiftSeq_eq_sum_univ_choose_sub, finsetSum_coeff]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [coeff_C_mul, coeff_X_add_one_pow, mul_comm]

/-- Nonnegativity preservation under `binomialShiftSeq`. -/
theorem binomialShiftSeq_nonneg {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {r : ℕ} {a : Fin (r + 1) → R} (ha0 : ∀ i, 0 ≤ a i) (k : Fin (r + 1)) :
    0 ≤ binomialShiftSeq a k :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (ha0 _)

/-- Upward persistence of positivity under `binomialShiftSeq`: if $a \ge 0$ and $b_p > 0$, then
$b_q > 0$ for every $p \le q$. -/
theorem binomialShiftSeq_pos_of_pos_of_le {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {r : ℕ} {a : Fin (r + 1) → R} (ha0 : ∀ i, 0 ≤ a i)
    {p q : Fin (r + 1)} (hpq : p ≤ q) (hp : 0 < binomialShiftSeq a p) :
    0 < binomialShiftSeq a q := by
  rw [binomialShiftSeq_apply] at hp ⊢
  obtain ⟨i, _, hpos⟩ : ∃ i ∈ (Finset.univ : Finset (Fin (p.1 + 1))),
      0 < ((r - i.1).choose (p.1 - i.1) : R) * a ⟨i.1, by omega⟩ := by
    by_contra! hall; exact hp.not_ge (Finset.sum_nonpos hall)
  have hle : p.1 ≤ q.1 := Fin.le_iff_val_le_val.mp hpq
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (ha0 _))
    ⟨⟨i.1, by omega⟩, Finset.mem_univ _, mul_pos
      (by exact_mod_cast Nat.choose_pos (by omega : q.1 - i.1 ≤ r - i.1))
      (pos_of_mul_pos_right hpos (Nat.cast_nonneg _))⟩

/-- Absence of internal zeros in `binomialShiftSeq a` for any nonnegative sequence $a$. -/
theorem binomialShiftSeq_hasNoInternalZerosFin {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {r : ℕ} {a : Fin (r + 1) → R} (ha0 : ∀ i, 0 ≤ a i) :
    HasNoInternalZerosFin (binomialShiftSeq a) :=
  fun _ _ _ hij _ hai _ ↦ binomialShiftSeq_pos_of_pos_of_le ha0 hij hai

/-- Top-heaviness of `binomialShiftSeq a` for any nonnegative sequence $a$. -/
theorem binomialShiftSeq_isTopHeavyFin {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {r : ℕ} {a : Fin (r + 1) → R} (ha0 : ∀ i, 0 ≤ a i) :
    IsTopHeavyFin (binomialShiftSeq a) := by
  intro i j hij hjr
  rw [binomialShiftSeq_eq_sum_univ_choose_sub, binomialShiftSeq_eq_sum_univ_choose_sub]
  refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right (natCast_le_natCast ?_) (ha0 t)
  rcases le_or_gt t.1 i with hti | hti
  · rw [← Nat.choose_symm (by omega : r - i ≤ r - t.1),
      ← Nat.choose_symm (by omega : r - j ≤ r - t.1)]
    exact choose_le_choose_of_le_sub (by omega) (by omega)
  · rw [Nat.choose_eq_zero_of_lt (by omega : r - t.1 < r - i)]; exact Nat.zero_le _

/-- Flawlessness of `binomialShiftSeq a` for any nonnegative sequence $a$. -/
theorem binomialShiftSeq_isFlawlessFin {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {r : ℕ} {a : Fin (r + 1) → R} (ha0 : ∀ i, 0 ≤ a i) :
    IsFlawlessFin (binomialShiftSeq a) := (binomialShiftSeq_isTopHeavyFin ha0).isFlawlessFin

section HoggarBrentiHelpers

private lemma choose_minor_le (k : ℕ) {a b : ℕ} (hab : a ≤ b) :
    b.choose (k + 1) * a.choose (k + 2) ≤ a.choose (k + 1) * b.choose (k + 2) := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos (k + 1))
  rw [show (k + 2) * (b.choose (k + 1) * a.choose (k + 2)) =
      b.choose (k + 1) * ((k + 2) * a.choose (k + 2)) by ring,
    show (k + 2) * (a.choose (k + 1) * b.choose (k + 2)) =
      a.choose (k + 1) * ((k + 2) * b.choose (k + 2)) by ring,
    Nat.add_two_mul_choose_add_two_eq, Nat.add_two_mul_choose_add_two_eq]
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    Nat.mul_le_mul_right (a.choose (k + 1) * b.choose (k + 1)) (by omega : a - k - 1 ≤ b - k - 1)

private lemma choose_sq_sub_choose_mul_eq {R : Type*} [CommRing R] (k s i : ℕ) (his : i ≤ s) :
    (i.choose (k + 1) : R) * ((s - i).choose (k + 1) : R) -
        (i.choose k : R) * ((s - i).choose (k + 2) : R) =
      (i.choose (k + 1) : R) * ((s + 1 - i).choose (k + 2) : R) -
        ((i + 1).choose (k + 1) : R) * ((s - i).choose (k + 2) : R) := by
  rw [show s + 1 - i = (s - i) + 1 by omega,
    Nat.choose_succ_succ (s - i) (k + 1), Nat.choose_succ_succ i k]
  push_cast; ring

private lemma pascalTransform_antidiag_nonneg {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {r : ℕ} {c : Fin (r + 1) → R}
    (hc0 : ∀ i, 0 ≤ c i) (hc_noz : HasNoInternalZerosFin c) (hc_lc : IsLogConcaveFin c)
    (k s : ℕ) :
    0 ≤ ∑ i ∈ Finset.range (s + 1),
      ((i.choose (k + 1) : R) * ((s - i).choose (k + 1) : R) -
        (i.choose k : R) * ((s - i).choose (k + 2) : R)) *
        (zeroExtendFin c (i : ℤ) * zeroExtendFin c ((s - i : ℕ) : ℤ)) := by
  rcases s with _ | m
  · simp [Nat.choose_zero_succ]
  · let g : ℕ → R := fun i ↦ (i.choose (k + 1) : R) * ((m + 2 - i).choose (k + 2) : R)
    let f : ℕ → R :=
      fun i ↦ zeroExtendFin c (i : ℤ) * zeroExtendFin c ((m + 1 - i : ℕ) : ℤ)
    have htele : ∑ i ∈ Finset.range (m + 2),
        ((i.choose (k + 1) : R) * ((m + 1 - i).choose (k + 1) : R) -
          (i.choose k : R) * ((m + 1 - i).choose (k + 2) : R)) * f i =
        ∑ j ∈ Finset.range (m + 1), g (j + 1) * (f (j + 1) - f j) := by
      have hrew : ∀ i ∈ Finset.range (m + 2),
          ((i.choose (k + 1) : R) * ((m + 1 - i).choose (k + 1) : R) -
            (i.choose k : R) * ((m + 1 - i).choose (k + 2) : R)) * f i =
          g i * f i - g (i + 1) * f i := fun i hi ↦ by
        have him : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [choose_sq_sub_choose_mul_eq k (m + 1) i him, sub_mul]; dsimp only [g]
        rw [show m + 1 + 1 - i = m + 2 - i by omega, show m + 2 - (i + 1) = m + 1 - i by omega]
      rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib,
        Finset.sum_range_succ' (fun i ↦ g i * f i) (m + 1),
        Finset.sum_range_succ (fun i ↦ g (i + 1) * f i) (m + 1),
        show g 0 = 0 by simp [g, Nat.choose_zero_succ],
        show g (m + 2) = 0 by simp [g, Nat.choose_zero_succ],
        zero_mul, zero_mul, add_zero, add_zero, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    change 0 ≤ ∑ i ∈ Finset.range (m + 2), _ * f i; rw [htele]
    set S : R := ∑ j ∈ Finset.range (m + 1), g (j + 1) * (f (j + 1) - f j)
    have hrefl : S = ∑ j ∈ Finset.range (m + 1), (-g (m + 1 - j)) * (f (j + 1) - f j) := by
      refine Finset.sum_nbij' (fun j ↦ m - j) (fun j ↦ m - j)
        (fun j hj ↦ by simp only [Finset.mem_range] at hj ⊢; omega)
        (fun j hj ↦ by simp only [Finset.mem_range] at hj ⊢; omega)
        (fun j hj ↦ by simp only [Finset.mem_range] at hj; omega)
        (fun j hj ↦ by simp only [Finset.mem_range] at hj; omega) fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hf1 : f (m - j + 1) = f j := by
        dsimp only [f]; rw [show m - j + 1 = m + 1 - j by omega,
          show m + 1 - (m + 1 - j) = j by omega, mul_comm]
      have hf2 : f (m - j) = f (j + 1) := by
        dsimp only [f]; rw [show m + 1 - (m - j) = j + 1 by omega,
          show m + 1 - (j + 1) = m - j by omega, mul_comm]
      rw [show m + 1 - (m - j) = j + 1 by omega, hf1, hf2]; ring
    have h2S : 0 ≤ S + S := by
      rw [congrArg₂ (· + ·) hrefl (rfl : S = S), ← Finset.sum_add_distrib]
      refine Finset.sum_nonneg fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show (-g (m + 1 - j)) * (f (j + 1) - f j) + g (j + 1) * (f (j + 1) - f j) =
        (g (j + 1) - g (m + 1 - j)) * (f (j + 1) - f j) by ring]
      have hg_eq : g (j + 1) - g (m + 1 - j) =
          (j + 1).choose (k + 1) * (m + 1 - j).choose (k + 2) -
            (m + 1 - j).choose (k + 1) * (j + 1).choose (k + 2) := by
        dsimp only [g]
        rw [show m + 2 - (j + 1) = m + 1 - j by omega, show m + 2 - (m + 1 - j) = j + 1 by omega]
      rcases le_or_gt (2 * j) m with hhalf | hhalf
      · refine mul_nonneg ?_ (sub_nonneg.mpr ?_)
        · rw [hg_eq, sub_nonneg]; exact_mod_cast choose_minor_le k (by omega : j + 1 ≤ m + 1 - j)
        · rcases eq_or_lt_of_le hhalf with heq | hlt
          · dsimp only [f]
            rw [show m + 1 - j = j + 1 by omega, show m + 1 - (j + 1) = j by omega, mul_comm]
          · have hmin := hc_lc.zeroExtendFin_mul_le hc0 hc_noz (i := ((j + 1 : ℕ) : ℤ))
              (j := ((m - j : ℕ) : ℤ)) (by omega)
            rw [show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega,
              show ((m - j : ℕ) : ℤ) + 1 = ((m + 1 - j : ℕ) : ℤ) by omega] at hmin
            dsimp only [f]; rwa [show m + 1 - (j + 1) = m - j by omega]
      · refine mul_nonneg_of_nonpos_of_nonpos ?_ (sub_nonpos.mpr ?_)
        · rw [hg_eq, sub_nonpos]; exact_mod_cast choose_minor_le k (by omega : m + 1 - j ≤ j + 1)
        · have hmin := hc_lc.zeroExtendFin_mul_le hc0 hc_noz (i := ((m + 1 - j : ℕ) : ℤ))
            (j := (j : ℤ)) (by omega)
          rw [show ((m + 1 - j : ℕ) : ℤ) - 1 = ((m - j : ℕ) : ℤ) by omega,
            show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by omega] at hmin
          dsimp only [f]; rw [show m + 1 - (j + 1) = m - j by omega,
            mul_comm (zeroExtendFin c ((j + 1 : ℕ) : ℤ)), mul_comm (zeroExtendFin c (j : ℤ))]
          exact hmin
    by_contra hneg; exact h2S.not_gt (add_neg (not_le.mp hneg) (not_le.mp hneg))

private lemma pascalTransform_isLogConcaveFin {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {r : ℕ} {c : Fin (r + 1) → R}
    (hc0 : ∀ i, 0 ≤ c i) (hc_noz : HasNoInternalZerosFin c) (hc_lc : IsLogConcaveFin c) :
    IsLogConcaveFin (fun k : Fin (r + 1) ↦ ∑ i : Fin (r + 1), (i.1.choose k.1 : R) * c i) := by
  intro k hk; dsimp only
  have hsum_eq (m : ℕ) : ∑ i : Fin (r + 1), (i.1.choose m : R) * c i =
      ∑ i ∈ Finset.range (r + 1), (i.choose m : R) * zeroExtendFin c (i : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [zeroExtendFin_natCast c i.2]
  rw [hsum_eq k, hsum_eq (k + 1), hsum_eq (k + 2), ← sub_nonneg, sq,
    Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]; rw [← Finset.sum_product']
  let F : ℕ × ℕ → R := fun p ↦
    ((p.1.choose (k + 1) : R) * (p.2.choose (k + 1) : R) -
      (p.1.choose k : R) * (p.2.choose (k + 2) : R)) *
      (zeroExtendFin c (p.1 : ℤ) * zeroExtendFin c (p.2 : ℤ))
  rw [Finset.sum_congr rfl (fun _ _ ↦ by dsimp only [F]; ring : ∀ p ∈ _, _ = F p)]
  rw [show ∑ p ∈ Finset.range (r + 1) ×ˢ Finset.range (r + 1), F p =
      ∑ s ∈ Finset.range (2 * r + 1), ∑ i ∈ Finset.range (s + 1), F (i, s - i) by
    set T := (Finset.range (2 * r + 1)).sigma (fun s ↦ Finset.range (s + 1))
    rw [Finset.sum_sigma' (Finset.range (2 * r + 1)) (fun s ↦ Finset.range (s + 1))
      (fun s i ↦ F (i, s - i))]
    have hfilt : ∑ q ∈ T, F (q.2, q.1 - q.2) =
        ∑ q ∈ T.filter (fun q ↦ q.2 < r + 1 ∧ q.1 - q.2 < r + 1), F (q.2, q.1 - q.2) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot ↦ ?_).symm
      have hbad : ¬ (q.2 < r + 1 ∧ q.1 - q.2 < r + 1) := by
        simpa only [Finset.mem_filter, hq, true_and] using hnot
      dsimp only [F]
      rcases lt_or_ge q.2 (r + 1) with h1 | h1
      · rw [zeroExtendFin_of_le c (by omega : ((r + 1 : ℕ) : ℤ) ≤ ((q.1 - q.2 : ℕ) : ℤ)),
          mul_zero, mul_zero]
      · rw [zeroExtendFin_of_le c (by omega : ((r + 1 : ℕ) : ℤ) ≤ (q.2 : ℤ)),
          zero_mul, mul_zero]
    rw [hfilt]
    refine Finset.sum_nbij' (fun p ↦ ⟨p.1 + p.2, p.1⟩) (fun q ↦ (q.2, q.1 - q.2))
      (fun p hp ↦ by simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter, T,
        Finset.mem_sigma] at hp ⊢; omega)
      (fun q hq ↦ by simp only [Finset.mem_filter, T, Finset.mem_sigma, Finset.mem_range,
        Finset.mem_product] at hq ⊢; exact hq.2)
      (fun _ _ ↦ by ext <;> simp)
      (fun q hq ↦ by simp only [Finset.mem_filter, T, Finset.mem_sigma, Finset.mem_range] at hq
                     exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl))
      (fun _ _ ↦ by simp)]
  exact Finset.sum_nonneg fun s _ ↦ pascalTransform_antidiag_nonneg hc0 hc_noz hc_lc k s

end HoggarBrentiHelpers

/-- **Hoggar–Brenti Binomial-Shift Stability of Log-Concavity**: if
$a : \mathrm{Fin}\, (r + 1) \to R$ is nonnegative, internal-zero-free, and log-concave over a
linearly ordered integral domain, then `binomialShiftSeq a` is log-concave. -/
theorem binomialShiftSeq_isLogConcaveFin {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {r : ℕ} {a : Fin (r + 1) → R}
    (ha0 : ∀ i, 0 ≤ a i) (hnoz : HasNoInternalZerosFin a) (hlc : IsLogConcaveFin a) :
    IsLogConcaveFin (binomialShiftSeq a) := by
  let c : Fin (r + 1) → R := a ∘ Fin.rev
  have hrev : binomialShiftSeq a =
      (fun k : Fin (r + 1) ↦ ∑ i : Fin (r + 1), (i.1.choose k.1 : R) * c i) ∘ Fin.rev := by
    funext k; rw [binomialShiftSeq_eq_sum_univ_choose_sub]; dsimp only [Function.comp_apply, c]
    rw [← Equiv.sum_comp Fin.revPerm
      (fun i : Fin (r + 1) ↦ (i.1.choose (k.rev : ℕ) : R) * a i.rev)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev, Nat.add_sub_add_right]
  rw [hrev]
  exact isLogConcaveFin_comp_rev_iff.mpr (pascalTransform_isLogConcaveFin (fun i ↦ ha0 i.rev)
    (hasNoInternalZerosFin_comp_rev_iff.mpr hnoz) (isLogConcaveFin_comp_rev_iff.mpr hlc))

/-- Unimodality of `binomialShiftSeq a` for any nonnegative internal-zero-free log-concave sequence
over a linearly ordered integral domain. -/
theorem binomialShiftSeq_isUnimodalFin {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {r : ℕ} {a : Fin (r + 1) → R}
    (ha0 : ∀ i, 0 ≤ a i) (hnoz : HasNoInternalZerosFin a) (hlc : IsLogConcaveFin a) :
    IsUnimodalFin (binomialShiftSeq a) :=
  (binomialShiftSeq_isLogConcaveFin ha0 hnoz hlc).isUnimodalFin (Nat.succ_pos r)
    (binomialShiftSeq_nonneg ha0) (binomialShiftSeq_hasNoInternalZerosFin ha0)

end BinomialShift
