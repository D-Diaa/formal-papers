module

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.CatalanCongruence.DyadicValuation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Raney Numbers, Maximal Zero Runs, and the Raney Zero-Run Record Conjecture

Formalizes generalized Raney numbers $R_{k, r}(n)$, maximal zero runs and weak left-to-right
maxima of sequences on $\mathbb{N}$, and the Eu–Huang–Kao conjecture on modular zero-run record
values of $R_{k, r}(n) \bmod p$.

## Main declarations

- `PaperLib.Nat.raney`, `PaperLib.Nat.dvd_mul_choose_raney`,
  `PaperLib.Nat.mul_raney_eq_mul_choose`, `PaperLib.Nat.raney_pos`, `PaperLib.Nat.raney_three_two`
- `PaperLib.Combinatorics.IsZeroRunStart`, `PaperLib.Combinatorics.IsMaxZeroRun`,
  `PaperLib.Combinatorics.nthZeroRunStart`, `PaperLib.Combinatorics.nthZeroRunLength`,
  `PaperLib.Combinatorics.IsLeftToRightMaxAt`
- `PaperLib.Combinatorics.RaneyZeroRunRecordConjecture`,
  `PaperLib.Combinatorics.AllRaneyZeroRunRecordConjecture`,
  `PaperLib.Combinatorics.raneyZeroRunRecordConjecture_one_one`,
  `PaperLib.Combinatorics.nthZeroRunLength_raney_two_one_mod_two`,
  `PaperLib.Combinatorics.raneyZeroRunRecordConjecture_two_one_two`
-/

public section

section

open Nat (choose_zero_right choose_one_right choose_symm_of_eq_add raneyCatalan raneyCatalan_def)

namespace PaperLib.Nat

/-! ### Generalized Raney numbers -/

/-- Generalized Raney number $R_{k, r}(n) := \frac{r}{k n + r}\binom{k n + r}{n}$
(defaulting to $0$ when $k n + r = 0$). -/
@[expose] def raney (k r n : ℕ) : ℕ := r * (k * n + r).choose n / (k * n + r)

/-- Unfolding formula for `PaperLib.Nat.raney`. -/
theorem raney_def (k r n : ℕ) : raney k r n = r * (k * n + r).choose n / (k * n + r) := rfl

/-- At $n = 0$, $R_{k, r}(0) = 1$ for $r \ne 0$ and $R_{k, 0}(0) = 0$. -/
@[simp, grind =] theorem raney_zero_right (k r : ℕ) : raney k r 0 = if r = 0 then 0 else 1 := by
  rw [raney_def, mul_zero, zero_add, choose_zero_right, mul_one]
  split_ifs with hr <;> [simp [hr]; exact _root_.Nat.div_self (_root_.Nat.pos_of_ne_zero hr)]

/-- At $r = 1$ and $n = 0$, $R_{k, 1}(0) = 1$. -/
theorem raney_zero_one (k : ℕ) : raney k 1 0 = 1 := by simp

/-- At $r = 0$, $R_{k, 0}(n) = 0$ for all $k, n \in \mathbb{N}$. -/
@[simp, grind =] theorem raney_zero_middle (k n : ℕ) : raney k 0 n = 0 := by simp [raney_def]

/-- At $k = 0$ and $r \ge 1$, $R_{0, r}(n) = \binom{r}{n}$. -/
theorem raney_zero_left {r : ℕ} (hr : 1 ≤ r) (n : ℕ) : raney 0 r n = r.choose n := by
  rw [raney_def, zero_mul, zero_add, mul_comm, _root_.Nat.mul_div_cancel _ hr]

/-- At $r = 1$, $R_{k, 1}(n)$ coincides with `Nat.raneyCatalan k n`. -/
@[simp, grind =] theorem raney_one_left (k n : ℕ) : raney k 1 n = raneyCatalan k n := by
  simp [raney_def, raneyCatalan_def]

/-- At $(k, r) = (2, 1)$, $R_{2, 1}(n)$ coincides with `Nat.catalan n`. -/
theorem raney_two_one (n : ℕ) : raney 2 1 n = catalan n := by simp

/-- For all $k, r, n \in \mathbb{N}$, $k n + r$ divides $r \binom{k n + r}{n}$. -/
theorem dvd_mul_choose_raney (k r n : ℕ) : k * n + r ∣ r * (k * n + r).choose n := by
  cases n with
  | zero => simp
  | succ m =>
    by_cases h0 : k * (m + 1) + r = 0
    · simp [show r = 0 by omega]
    · obtain ⟨M, hM⟩ : ∃ M, k * (m + 1) + r = M + 1 := ⟨k * (m + 1) + r - 1, by omega⟩
      have hmul : r * (M + 1).choose (m + 1) + (M + 1) * (k * M.choose m) =
          (M + 1) * (M + 1).choose (m + 1) := calc
        r * (M + 1).choose (m + 1) + (M + 1) * (k * M.choose m)
          = r * (M + 1).choose (m + 1) + k * ((M + 1) * M.choose m) := by ring
        _ = r * (M + 1).choose (m + 1) + k * ((M + 1).choose (m + 1) * (m + 1)) := by
          rw [_root_.Nat.add_one_mul_choose_eq]
        _ = (M + 1) * (M + 1).choose (m + 1) := by rw [← hM]; ring
      refine ⟨(M + 1).choose (m + 1) - k * M.choose m, ?_⟩
      rw [hM, _root_.Nat.mul_sub_left_distrib]; omega

/-- Exact multiplication identity $(k n + r) R_{k, r}(n) = r \binom{k n + r}{n}$. -/
theorem mul_raney_eq_mul_choose (k r n : ℕ) :
    (k * n + r) * raney k r n = r * (k * n + r).choose n :=
  _root_.Nat.mul_div_cancel' (dvd_mul_choose_raney k r n)

/-- At $n = 1$, $R_{k, r}(1) = r$ for all $k, r \in \mathbb{N}$. -/
@[simp, grind =] theorem raney_one_right (k r : ℕ) : raney k r 1 = r := by
  by_cases h0 : k + r = 0
  · simp [show r = 0 by omega]
  · apply _root_.Nat.eq_of_mul_eq_mul_left (by omega : 0 < k * 1 + r)
    rw [mul_raney_eq_mul_choose, mul_one, choose_one_right, mul_comm]

/-- For $k \ge 1$ and $r \ge 1$, $R_{k, r}(n)$ is strictly positive. -/
theorem raney_pos {k r n : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) : 0 < raney k r n := by
  have hpos : 0 < (k * n + r) * raney k r n := (mul_raney_eq_mul_choose k r n).symm ▸
    _root_.Nat.mul_pos hr (_root_.Nat.choose_pos ((one_mul n).symm.trans_le
      ((_root_.Nat.mul_le_mul_right n hk).trans (_root_.Nat.le_add_right _ _))))
  exact _root_.Nat.pos_of_mul_pos_left hpos

/-- Exact identity $(n + 1) R_{3, 2}(n) = \binom{3 n + 1}{n}$. -/
theorem succ_mul_raney_three_two (n : ℕ) : (n + 1) * raney 3 2 n = (3 * n + 1).choose n := by
  apply _root_.Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3 * n + 2)
  calc
    (3 * n + 2) * ((n + 1) * raney 3 2 n)
      = (n + 1) * (2 * (3 * n + 2).choose n) := by rw [← mul_raney_eq_mul_choose 3 2 n]; ring
    _ = (3 * n + 2).choose (2 * n + 2) * (2 * n + 2) := by
      rw [choose_symm_of_eq_add (show 3 * n + 2 = n + (2 * n + 2) by omega)]; ring
    _ = (3 * n + 2) * (3 * n + 1).choose (2 * n + 1) := by
      simpa [show 2 * n + 1 + 1 = 2 * n + 2 by omega, show 3 * n + 1 + 1 = 3 * n + 2 by omega]
        using (_root_.Nat.add_one_mul_choose_eq (3 * n + 1) (2 * n + 1)).symm
    _ = (3 * n + 2) * (3 * n + 1).choose n := by
      rw [← choose_symm_of_eq_add (show 3 * n + 1 = n + (2 * n + 1) by omega)]

/-- For every $n \in \mathbb{N}$, $n + 1$ divides $\binom{3 n + 1}{n}$. -/
theorem succ_dvd_choose_three_mul_add_one (n : ℕ) : n + 1 ∣ (3 * n + 1).choose n :=
  ⟨raney 3 2 n, (succ_mul_raney_three_two n).symm⟩

/-- For every $n \in \mathbb{N}$, $R_{3, 2}(n) = \binom{3 n + 1}{n} / (n + 1)$. -/
theorem raney_three_two (n : ℕ) : raney 3 2 n = (3 * n + 1).choose n / (n + 1) := by
  rw [← succ_mul_raney_three_two n, _root_.Nat.mul_div_cancel_left _ (_root_.Nat.succ_pos n)]

/-- Benchmark values of $R_{3, 2}(n)$ for $n = 0, 1, 2$: $1, 2, 7$. -/
theorem raney_three_two_small : raney 3 2 0 = 1 ∧ raney 3 2 1 = 2 ∧ raney 3 2 2 = 7 :=
  ⟨by simp, by simp, by rw [raney_three_two]; decide⟩

end PaperLib.Nat

end

namespace PaperLib.Combinatorics

/-! ### Maximal zero runs and left-to-right maxima -/

section ZeroRuns

variable {α : Type*} [Zero α]

/-- An index `a` starts a zero run of `f : ℕ → α` if `f a = 0` and `a = 0 ∨ f (a - 1) ≠ 0`. -/
@[expose] def IsZeroRunStart (f : ℕ → α) (a : ℕ) : Prop := f a = 0 ∧ (a = 0 ∨ f (a - 1) ≠ 0)

/-- Definitional unfolding of `PaperLib.Combinatorics.IsZeroRunStart`. -/
theorem isZeroRunStart_def (f : ℕ → α) (a : ℕ) :
    IsZeroRunStart f a = (f a = 0 ∧ (a = 0 ∨ f (a - 1) ≠ 0)) := rfl

/-- Characterization of `PaperLib.Combinatorics.IsZeroRunStart`. -/
@[grind =] theorem isZeroRunStart_iff {f : ℕ → α} {a : ℕ} :
    IsZeroRunStart f a ↔ f a = 0 ∧ (a = 0 ∨ f (a - 1) ≠ 0) := Iff.rfl

/-- An interval `[a, b]` (`a ≤ b`) is a finite maximal zero run of `f` if `a = 0 ∨ f (a - 1) ≠ 0`,
`f k = 0` on `[a, b]`, and `f (b + 1) ≠ 0`. -/
@[expose] def IsMaxZeroRun (f : ℕ → α) (a b : ℕ) : Prop :=
  a ≤ b ∧ (a = 0 ∨ f (a - 1) ≠ 0) ∧ (∀ k, a ≤ k → k ≤ b → f k = 0) ∧ f (b + 1) ≠ 0

/-- Definitional unfolding of `PaperLib.Combinatorics.IsMaxZeroRun`. -/
theorem isMaxZeroRun_def (f : ℕ → α) (a b : ℕ) : IsMaxZeroRun f a b =
    (a ≤ b ∧ (a = 0 ∨ f (a - 1) ≠ 0) ∧ (∀ k, a ≤ k → k ≤ b → f k = 0) ∧ f (b + 1) ≠ 0) := rfl

/-- Characterization of `PaperLib.Combinatorics.IsMaxZeroRun`. -/
@[grind =] theorem isMaxZeroRun_iff {f : ℕ → α} {a b : ℕ} : IsMaxZeroRun f a b ↔
    a ≤ b ∧ (a = 0 ∨ f (a - 1) ≠ 0) ∧ (∀ k, a ≤ k → k ≤ b → f k = 0) ∧ f (b + 1) ≠ 0 := Iff.rfl

/-- The left endpoint of a maximal zero run starts a zero run. -/
theorem IsMaxZeroRun.isZeroRunStart {f : ℕ → α} {a b : ℕ} (h : IsMaxZeroRun f a b) :
    IsZeroRunStart f a := ⟨h.2.2.1 a le_rfl h.1, h.2.1⟩

/-- The right endpoint of a finite maximal zero run is uniquely determined by `a`. -/
theorem IsMaxZeroRun.unique_right {f : ℕ → α} {a b₁ b₂ : ℕ}
    (h₁ : IsMaxZeroRun f a b₁) (h₂ : IsMaxZeroRun f a b₂) : b₁ = b₂ := by
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h₁.2.2.2 (h₂.2.2.1 (b₁ + 1) (_root_.Nat.le_succ_of_le h₁.1) hlt)
  · exact h₂.2.2.2 (h₁.2.2.1 (b₂ + 1) (_root_.Nat.le_succ_of_le h₂.1) hlt)

/-- The left endpoint of a finite maximal zero run is uniquely determined by `b`. -/
theorem IsMaxZeroRun.unique_left {f : ℕ → α} {a₁ a₂ b : ℕ}
    (h₁ : IsMaxZeroRun f a₁ b) (h₂ : IsMaxZeroRun f a₂ b) : a₁ = a₂ := by
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (h₂.2.1.resolve_left (by omega))
      (h₁.2.2.1 (a₂ - 1) (_root_.Nat.le_sub_one_of_lt hlt) ((_root_.Nat.sub_le _ _).trans h₂.1))
  · exact (h₁.2.1.resolve_left (by omega))
      (h₂.2.2.1 (a₁ - 1) (_root_.Nat.le_sub_one_of_lt hlt) ((_root_.Nat.sub_le _ _).trans h₁.1))

/-- Any zero-run start `a₂ > a₁` strictly follows `[a₁, b₁]` beyond `b₁ + 1`. -/
theorem IsMaxZeroRun.succ_lt_of_lt_start {f : ℕ → α} {a₁ b₁ a₂ : ℕ}
    (h₁ : IsMaxZeroRun f a₁ b₁) (h₂ : IsZeroRunStart f a₂) (hlt : a₁ < a₂) : b₁ + 1 < a₂ := by
  by_contra hle; rcases eq_or_lt_of_le (show a₂ ≤ b₁ + 1 by omega) with rfl | _
  · exact h₁.2.2.2 h₂.1
  · exact (h₂.2.resolve_left (by omega))
      (h₁.2.2.1 (a₂ - 1) (_root_.Nat.le_sub_one_of_lt hlt) (by omega))

/-- $1$-based start of the $i$-th maximal zero run of `f` (`0` if `i = 0` or out of range). -/
@[expose] noncomputable def nthZeroRunStart (f : ℕ → α) (i : ℕ) : ℕ :=
  if i = 0 then 0 else _root_.Nat.nth (IsZeroRunStart f) (i - 1)

/-- Definitional unfolding of `PaperLib.Combinatorics.nthZeroRunStart`. -/
theorem nthZeroRunStart_def (f : ℕ → α) (i : ℕ) :
    nthZeroRunStart f i = if i = 0 then 0 else _root_.Nat.nth (IsZeroRunStart f) (i - 1) := rfl

/-- At `i = 0`, `nthZeroRunStart f 0 = 0`. -/
@[simp, grind =] theorem nthZeroRunStart_zero (f : ℕ → α) : nthZeroRunStart f 0 = 0 := rfl

/-- At `i + 1`, `nthZeroRunStart f (i + 1) = Nat.nth (IsZeroRunStart f) i`. -/
@[simp] theorem nthZeroRunStart_succ (f : ℕ → α) (i : ℕ) :
    nthZeroRunStart f (i + 1) = _root_.Nat.nth (IsZeroRunStart f) i := rfl

/-- Length of the $i$-th ($1$-based) finite maximal zero run of `f` (`0` if `i = 0`, out of range,
or infinite). -/
@[expose] noncomputable def nthZeroRunLength (f : ℕ → α) (i : ℕ) : ℕ := by
  classical
  exact if h : 1 ≤ i ∧ (∀ hf : (Set.ofPred (IsZeroRunStart f)).Finite, i - 1 < hf.toFinset.card) ∧
      ∃ b, nthZeroRunStart f i ≤ b ∧ f (b + 1) ≠ 0
    then _root_.Nat.find h.2.2 + 1 - nthZeroRunStart f i else 0

/-- Definitional unfolding of `PaperLib.Combinatorics.nthZeroRunLength`. -/
theorem nthZeroRunLength_def (f : ℕ → α) (i : ℕ) : nthZeroRunLength f i = by classical
    exact if h : 1 ≤ i ∧ (∀ hf : (Set.ofPred (IsZeroRunStart f)).Finite, i - 1 < hf.toFinset.card)
        ∧ ∃ b, nthZeroRunStart f i ≤ b ∧ f (b + 1) ≠ 0
      then _root_.Nat.find h.2.2 + 1 - nthZeroRunStart f i else 0 := rfl

/-- At `i = 0`, `nthZeroRunLength f 0 = 0`. -/
@[simp, grind =] theorem nthZeroRunLength_zero (f : ℕ → α) : nthZeroRunLength f 0 = 0 := by
  classical simp [nthZeroRunLength_def]

/-- If `i ≥ 1` indexes `a = nthZeroRunStart f i` and `[a, b]` is a finite maximal zero run, then
`nthZeroRunLength f i = b + 1 - a`. -/
theorem nthZeroRunLength_eq_of_isMaxZeroRun {f : ℕ → α} {i a b : ℕ} (hi : 1 ≤ i)
    (hcard : ∀ hf : (Set.ofPred (IsZeroRunStart f)).Finite, i - 1 < hf.toFinset.card)
    (hstart : nthZeroRunStart f i = a) (hrun : IsMaxZeroRun f a b) :
    nthZeroRunLength f i = b + 1 - a := by
  classical
  have hcond : 1 ≤ i ∧ (∀ hf : (Set.ofPred (IsZeroRunStart f)).Finite, i - 1 < hf.toFinset.card) ∧
      ∃ b', nthZeroRunStart f i ≤ b' ∧ f (b' + 1) ≠ 0 :=
    ⟨hi, hcard, ⟨b, hstart ▸ hrun.1, hrun.2.2.2⟩⟩
  have hle : _root_.Nat.find hcond.2.2 ≤ b :=
    _root_.Nat.find_min' hcond.2.2 ⟨hstart ▸ hrun.1, hrun.2.2.2⟩
  have hspec := _root_.Nat.find_spec hcond.2.2
  have hge : b ≤ _root_.Nat.find hcond.2.2 := by
    by_contra hlt
    exact hspec.2 (hrun.2.2.1 _ (hstart ▸ _root_.Nat.le_succ_of_le hspec.1) (by omega))
  rw [nthZeroRunLength_def, dite_eq_left hcond, le_antisymm hle hge, hstart]

private lemma infinite_of_strictMono_starts {f : ℕ → α} {g : ℕ → ℕ} (hg : StrictMono g)
    (hiff : ∀ a, IsZeroRunStart f a ↔ ∃ k, a = g k) : (Set.ofPred (IsZeroRunStart f)).Infinite := by
  have hr : Set.range g = Set.ofPred (IsZeroRunStart f) := by
    ext a; simp only [Set.mem_range, Set.mem_ofPred_eq, hiff, eq_comm]
  exact hr ▸ Set.infinite_range_of_injective hg.injective

/-- If a strictly monotone `g : ℕ → ℕ` lists all zero-run starts of `f`, then
`nthZeroRunStart f i = g (i - 1)` for all `i ≥ 1`. -/
theorem nthZeroRunStart_eq_of_strictMono {f : ℕ → α} {g : ℕ → ℕ} (hg : StrictMono g)
    (hiff : ∀ a, IsZeroRunStart f a ↔ ∃ k, a = g k) {i : ℕ} (hi : 1 ≤ i) :
    nthZeroRunStart f i = g (i - 1) := by
  have hinf := infinite_of_strictMono_starts hg hiff
  have heq : Set.EqOn g (_root_.Nat.nth (IsZeroRunStart f))
      {n : ℕ | ∀ hf : (Set.ofPred (IsZeroRunStart f)).Finite, n < hf.toFinset.card} := by
    refine _root_.Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn g ?_ ?_ (hg.strictMonoOn _)
    · intro a ha; rw [Set.mem_ofPred_eq, hiff] at ha; rcases ha with ⟨k, rfl⟩
      exact ⟨k, fun hf ↦ (hinf hf).elim, rfl⟩
    · intro k _; rw [Set.mem_ofPred_eq, hiff]; exact ⟨k, rfl⟩
  rw [nthZeroRunStart_def, ite_eq_right (by omega)]
  exact (heq (fun hf ↦ (hinf hf).elim)).symm

/-- When a strictly monotone `g` lists all zero-run starts and `[g (i - 1), b]` is a finite maximal
zero run (`i ≥ 1`), `nthZeroRunLength f i = b + 1 - g (i - 1)`. -/
theorem nthZeroRunLength_of_strictMono_starts {f : ℕ → α} {g : ℕ → ℕ} (hg : StrictMono g)
    (hiff : ∀ a, IsZeroRunStart f a ↔ ∃ k, a = g k) {i b : ℕ} (hi : 1 ≤ i)
    (hrun : IsMaxZeroRun f (g (i - 1)) b) : nthZeroRunLength f i = b + 1 - g (i - 1) :=
  nthZeroRunLength_eq_of_isMaxZeroRun hi (fun hf ↦ (infinite_of_strictMono_starts hg hiff hf).elim)
    (nthZeroRunStart_eq_of_strictMono hg hiff hi) hrun

/-- If `f` has finitely many zero-run starts and `i - 1` is at least that count, then
`nthZeroRunLength f i = 0`. -/
theorem nthZeroRunLength_eq_zero_of_card_le {f : ℕ → α}
    (hf : (Set.ofPred (IsZeroRunStart f)).Finite) {i : ℕ} (hle : hf.toFinset.card ≤ i - 1) :
    nthZeroRunLength f i = 0 := by
  classical
  rw [nthZeroRunLength_def]; split_ifs with h <;> [exact absurd (h.2.1 hf) (by omega); rfl]

/-- If `f n ≠ 0` for all `n : ℕ`, then `nthZeroRunLength f i = 0` for all `i : ℕ`. -/
theorem nthZeroRunLength_eq_zero_of_forall_ne_zero {f : ℕ → α} (hf : ∀ n, f n ≠ 0) (i : ℕ) :
    nthZeroRunLength f i = 0 := by
  have he : Set.ofPred (IsZeroRunStart f) = ∅ := by
    ext a; simp only [Set.mem_ofPred_eq, isZeroRunStart_iff, Set.mem_empty_iff_false, iff_false,
      not_and]; exact fun ha ↦ (hf a ha).elim
  have hfin : (Set.ofPred (IsZeroRunStart f)).Finite := he ▸ Set.finite_empty
  exact nthZeroRunLength_eq_zero_of_card_le hfin (by simp [Set.Finite.toFinset_eq_empty.mpr he])

end ZeroRuns

section Records

/-- An index `k` is a (weak, $1$-based) left-to-right maximum of `seq : ℕ → ℕ` if `1 ≤ k` and
`seq i ≤ seq k` for all `1 ≤ i < k`. Ties are permitted. -/
@[expose] def IsLeftToRightMaxAt (seq : ℕ → ℕ) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ i, 1 ≤ i → i < k → seq i ≤ seq k

/-- Definitional unfolding of `PaperLib.Combinatorics.IsLeftToRightMaxAt`. -/
theorem isLeftToRightMaxAt_def (seq : ℕ → ℕ) (k : ℕ) :
    IsLeftToRightMaxAt seq k = (1 ≤ k ∧ ∀ i, 1 ≤ i → i < k → seq i ≤ seq k) := rfl

/-- Characterization of `PaperLib.Combinatorics.IsLeftToRightMaxAt`. -/
@[grind =] theorem isLeftToRightMaxAt_iff {seq : ℕ → ℕ} {k : ℕ} :
    IsLeftToRightMaxAt seq k ↔ 1 ≤ k ∧ ∀ i, 1 ≤ i → i < k → seq i ≤ seq k := Iff.rfl

/-- Index `0` is never a $1$-based left-to-right maximum. -/
theorem isLeftToRightMaxAt_zero (seq : ℕ → ℕ) : ¬ IsLeftToRightMaxAt seq 0 := by
  simp [isLeftToRightMaxAt_iff]

/-- Index `1` is always a $1$-based left-to-right maximum. -/
theorem isLeftToRightMaxAt_one (seq : ℕ → ℕ) : IsLeftToRightMaxAt seq 1 := by
  simp only [isLeftToRightMaxAt_iff, le_refl, true_and]; intro i _ _; omega

/-- If `seq 1 > 0`, then every left-to-right maximum value `seq k` is strictly positive. -/
theorem IsLeftToRightMaxAt.pos_of_one {seq : ℕ → ℕ} {k : ℕ} (h1 : 0 < seq 1)
    (hk : IsLeftToRightMaxAt seq k) : 0 < seq k := by
  rcases eq_or_lt_of_le hk.1 with rfl | hlt
  · exact h1
  · exact lt_of_lt_of_le h1 (hk.2 1 le_rfl hlt)

/-- Concrete positive/negative zero-run and tie-record witness on `1, 0, 0, 1, 0, 1, 0, 0, 1, ...`:
run lengths are `2, 1, 2, 0, ...`, with tie records at `i = 1, 3` and non-records at `i = 2, 4`. -/
private theorem zeroRun_tie_witness :
    let f : ℕ → ℕ := fun n ↦ if n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 7 then 0 else 1
    nthZeroRunLength f 1 = 2 ∧ nthZeroRunLength f 2 = 1 ∧
      nthZeroRunLength f 3 = 2 ∧ nthZeroRunLength f 4 = 0 ∧
      IsLeftToRightMaxAt (nthZeroRunLength f) 1 ∧ ¬ IsLeftToRightMaxAt (nthZeroRunLength f) 2 ∧
      IsLeftToRightMaxAt (nthZeroRunLength f) 3 ∧ ¬ IsLeftToRightMaxAt (nthZeroRunLength f) 4 := by
  intro f
  have hstarts : Set.ofPred (IsZeroRunStart f) = ↑({1, 4, 6} : Finset ℕ) := by
    ext a; simp only [Set.mem_ofPred_eq, isZeroRunStart_iff, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton]
    rcases lt_or_ge a 9 with ha | ha
    · interval_cases a <;> simp [f]
    · simp [f, show a ≠ 1 ∧ a ≠ 2 ∧ a ≠ 4 ∧ a ≠ 6 ∧ a ≠ 7 by omega,
        show a - 1 ≠ 1 ∧ a - 1 ≠ 2 ∧ a - 1 ≠ 4 ∧ a - 1 ≠ 6 ∧ a - 1 ≠ 7 by omega]
  have hfin : (Set.ofPred (IsZeroRunStart f)).Finite := hstarts ▸ Finset.finite_toSet _
  have hcard : hfin.toFinset.card = 3 := by
    rw [show hfin.toFinset = {1, 4, 6} from by ext a; simp [hstarts]]; decide
  have hp : IsZeroRunStart f = fun a ↦ a ∈ ({1, 4, 6} : Finset ℕ) :=
    funext fun a ↦ propext (by simpa [Finset.mem_coe] using Set.ext_iff.mp hstarts a)
  have hl (j a b : ℕ) (hj : j < 3)
      (hc : _root_.Nat.count (fun x ↦ x ∈ ({1, 4, 6} : Finset ℕ)) a = j)
      (ha : a ∈ ({1, 4, 6} : Finset ℕ)) (hr : IsMaxZeroRun f a b) :
      nthZeroRunLength f (j + 1) = b + 1 - a := by
    refine nthZeroRunLength_eq_of_isMaxZeroRun (by omega) (fun _ ↦ by simp [hcard]; omega) ?_ hr
    rw [nthZeroRunStart_succ, hp, ← hc]; exact _root_.Nat.nth_count ha
  have hl1 : nthZeroRunLength f 1 = 2 := (hl 0 1 2 (by omega) (by decide) (by decide)
    ⟨by omega, Or.inr (by simp [f]), fun k _ _ ↦ by interval_cases k <;> simp [f],
      by simp [f]⟩).trans (by decide)
  have hl2 : nthZeroRunLength f 2 = 1 := (hl 1 4 4 (by omega) (by decide) (by decide)
    ⟨by omega, Or.inr (by simp [f]), fun k _ _ ↦ by rw [show k = 4 by omega]; simp [f],
      by simp [f]⟩).trans (by decide)
  have hl3 : nthZeroRunLength f 3 = 2 := (hl 2 6 7 (by omega) (by decide) (by decide)
    ⟨by omega, Or.inr (by simp [f]), fun k _ _ ↦ by interval_cases k <;> simp [f],
      by simp [f]⟩).trans (by decide)
  have hl4 : nthZeroRunLength f 4 = 0 := nthZeroRunLength_eq_zero_of_card_le hfin (by omega)
  exact ⟨hl1, hl2, hl3, hl4, isLeftToRightMaxAt_one _,
    fun h ↦ by have := h.2 1 (by omega) (by omega); omega,
    ⟨by omega, fun i _ _ ↦ by interval_cases i <;> omega⟩,
    fun h ↦ by have := h.2 1 (by omega) (by omega); omega⟩

end Records

/-! ### Eu–Huang–Kao Raney zero-run record conjecture and unconditional witnesses -/

section Conjecture

/-- **Eu–Huang–Kao Raney Zero-Run Record Conjecture** at `(k, r, p)` (Eu, Huang, and Kao, 2026,
arXiv:2609.25742): left-to-right record values of zero-run lengths of $R_{k, r}(n) \bmod p$ lie in
finitely many families $(a_j p^m + b_j) / c_j$ ($a_j, b_j \in \mathbb{Z}$, $c_j > 0$). -/
@[expose] def RaneyZeroRunRecordConjecture (k r p : ℕ) : Prop :=
  ∃ t : ℕ, ∃ (a b c : Fin t → ℤ), (∀ j, 0 < c j) ∧
    ∀ i : ℕ, IsLeftToRightMaxAt (nthZeroRunLength (fun n ↦ (Nat.raney k r n : ZMod p))) i →
      ∃ j : Fin t, ∃ m : ℕ, c j * (nthZeroRunLength (fun n ↦ (Nat.raney k r n : ZMod p)) i : ℤ)
        = a j * (p : ℤ) ^ m + b j

/-- Definitional unfolding of `PaperLib.Combinatorics.RaneyZeroRunRecordConjecture`. -/
theorem raneyZeroRunRecordConjecture_def (k r p : ℕ) : RaneyZeroRunRecordConjecture k r p =
    (∃ t : ℕ, ∃ (a b c : Fin t → ℤ), (∀ j, 0 < c j) ∧ ∀ i : ℕ,
      IsLeftToRightMaxAt (nthZeroRunLength (fun n ↦ (Nat.raney k r n : ZMod p))) i →
        ∃ j : Fin t, ∃ m : ℕ, c j * (nthZeroRunLength (fun n ↦ (Nat.raney k r n : ZMod p)) i : ℤ)
          = a j * (p : ℤ) ^ m + b j) := rfl

/-- Equivalence unfolding of `PaperLib.Combinatorics.RaneyZeroRunRecordConjecture`. -/
theorem raneyZeroRunRecordConjecture_iff {k r p : ℕ} : RaneyZeroRunRecordConjecture k r p ↔
    ∃ t : ℕ, ∃ (a b c : Fin t → ℤ), (∀ j, 0 < c j) ∧ ∀ i : ℕ,
      IsLeftToRightMaxAt (nthZeroRunLength (fun n ↦ (Nat.raney k r n : ZMod p))) i →
        ∃ j : Fin t, ∃ m : ℕ, c j * (nthZeroRunLength (fun n ↦ (Nat.raney k r n : ZMod p)) i : ℤ)
          = a j * (p : ℤ) ^ m + b j := Iff.rfl

/-- **Universal Eu–Huang–Kao Raney Zero-Run Record Conjecture** (Eu, Huang, and Kao, 2026,
arXiv:2609.25742): `RaneyZeroRunRecordConjecture k r p` holds for all `k, r ≥ 1` and prime `p`
with `¬ p ∣ k * r`. -/
@[expose] def AllRaneyZeroRunRecordConjecture : Prop :=
  ∀ k r p : ℕ, 1 ≤ k → 1 ≤ r → p.Prime → ¬ p ∣ k * r → RaneyZeroRunRecordConjecture k r p

/-- Definitional unfolding of `PaperLib.Combinatorics.AllRaneyZeroRunRecordConjecture`. -/
theorem allRaneyZeroRunRecordConjecture_def : AllRaneyZeroRunRecordConjecture =
    (∀ k r p : ℕ, 1 ≤ k → 1 ≤ r → p.Prime → ¬ p ∣ k * r →
      RaneyZeroRunRecordConjecture k r p) := rfl

/-- Two-parameter reformulation of `AllRaneyZeroRunRecordConjecture` using `¬ p ∣ k * r`. -/
theorem allRaneyZeroRunRecordConjecture_iff : AllRaneyZeroRunRecordConjecture ↔
    ∀ k r p : ℕ, p.Prime → ¬ p ∣ k * r → RaneyZeroRunRecordConjecture k r p := by
  refine ⟨fun h k r p hp hndvd ↦ ?_, fun h k r p _ _ hp hndvd ↦ h k r p hp hndvd⟩
  exact h k r p (_root_.Nat.pos_of_ne_zero fun hk0 ↦ hndvd (by simp [hk0]))
    (_root_.Nat.pos_of_ne_zero fun hr0 ↦ hndvd (by simp [hr0])) hp hndvd

/-- Unconditional witness for `(1, 1)`: $R_{1, 1}(n) = 1$ has no zero runs mod any prime `p`. -/
theorem raneyZeroRunRecordConjecture_one_one {p : ℕ} (hp : p.Prime) :
    RaneyZeroRunRecordConjecture 1 1 p := by
  have hne : ∀ n : ℕ, (Nat.raney 1 1 n : ZMod p) ≠ 0 := fun n h0 ↦ by
    rw [Nat.raney_one_left, _root_.Nat.raneyCatalan_one_left, ZMod.natCast_eq_zero_iff] at h0
    exact hp.not_dvd_one h0
  refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ by norm_num, fun i _ ↦ ⟨0, 0, ?_⟩⟩
  rw [nthZeroRunLength_eq_zero_of_forall_ne_zero hne i]; simp

/-- Parity characterization of $R_{2, 1}(n) = C_n$: `R_{2, 1}(n) ≡ 0 (mod 2)` iff `n` is not of
the form `2 ^ s - 1`. -/
theorem raney_two_one_cast_zmod_two_eq_zero_iff (n : ℕ) :
    (Nat.raney 2 1 n : ZMod 2) = 0 ↔ ¬ ∃ s : ℕ, n = 2 ^ s - 1 := by
  rw [Nat.raney_two_one, ZMod.natCast_eq_zero_iff_even, ← _root_.Nat.not_odd_iff_even,
    _root_.Nat.odd_catalan_iff]

private theorem raney_two_one_cast_zmod_two_ne_zero_iff (n : ℕ) :
    (Nat.raney 2 1 n : ZMod 2) ≠ 0 ↔ ∃ s : ℕ, n = 2 ^ s - 1 := by
  rw [ne_eq, raney_two_one_cast_zmod_two_eq_zero_iff, not_not]

/-- Exact characterization of zero-run starts of $R_{2, 1}(n) \bmod 2$: `2 ^ (k + 1)` (`k : ℕ`). -/
theorem isZeroRunStart_raney_two_one_mod_two_iff (a : ℕ) :
    IsZeroRunStart (fun n ↦ (Nat.raney 2 1 n : ZMod 2)) a ↔ ∃ k : ℕ, a = 2 ^ (k + 1) := by
  constructor
  · rintro ⟨ha0, hprev⟩; dsimp only at ha0 hprev
    rw [raney_two_one_cast_zmod_two_eq_zero_iff] at ha0
    have hne : a ≠ 0 := by rintro rfl; exact ha0 ⟨0, rfl⟩
    obtain ⟨s, hs⟩ := (raney_two_one_cast_zmod_two_ne_zero_iff _).mp (hprev.resolve_left hne)
    cases s with
    | zero => exact False.elim (ha0 ⟨1, by omega⟩)
    | succ k => have : 1 ≤ 2 ^ (k + 1) := _root_.Nat.one_le_two_pow; exact ⟨k, by omega⟩
  · rintro ⟨k, rfl⟩
    refine ⟨?_, Or.inr ((raney_two_one_cast_zmod_two_ne_zero_iff _).mpr ⟨k + 1, rfl⟩)⟩
    dsimp only; rw [raney_two_one_cast_zmod_two_eq_zero_iff]; rintro ⟨s, hs⟩
    cases s with
    | zero => have : 0 < 2 ^ (k + 1) := _root_.Nat.two_pow_pos (k + 1); omega
    | succ m =>
      have h1 : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (_root_.Nat.succ_ne_zero k)
      have h2 : 2 ∣ 2 ^ (m + 1) := dvd_pow_self 2 (_root_.Nat.succ_ne_zero m)
      have : 1 ≤ 2 ^ (m + 1) := _root_.Nat.one_le_two_pow; omega

/-- Maximal zero runs of $R_{2, 1}(n) \bmod 2$ are `[2 ^ (k + 1), 2 ^ (k + 2) - 2]` (`k : ℕ`). -/
theorem isMaxZeroRun_raney_two_one_mod_two (k : ℕ) :
    IsMaxZeroRun (fun n ↦ (Nat.raney 2 1 n : ZMod 2)) (2 ^ (k + 1)) (2 ^ (k + 2) - 2) := by
  have hpow1 : 2 ≤ 2 ^ (k + 1) :=
    (pow_one 2).symm.trans_le (_root_.Nat.pow_le_pow_right (by omega) (by omega))
  have hpow2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
  refine ⟨by omega, Or.inr ((raney_two_one_cast_zmod_two_ne_zero_iff _).mpr ⟨k + 1, rfl⟩),
    fun n hn1 hn2 ↦ ?_, (raney_two_one_cast_zmod_two_ne_zero_iff _).mpr ⟨k + 2, by omega⟩⟩
  dsimp only; rw [raney_two_one_cast_zmod_two_eq_zero_iff]; rintro ⟨s, rfl⟩
  rcases le_or_gt s (k + 1) with hs | hs
  · have := _root_.Nat.pow_le_pow_right (by omega : 1 ≤ 2) hs; omega
  · have := _root_.Nat.pow_le_pow_right (by omega : 1 ≤ 2) hs; omega

/-- **Alter–Kubota binary zero-run length formula**: for $i \ge 1$, the $i$-th maximal zero run
of $R_{2, 1}(n) \bmod 2$ has length $2^i - 1$. -/
theorem nthZeroRunLength_raney_two_one_mod_two {i : ℕ} (hi : 1 ≤ i) :
    nthZeroRunLength (fun n ↦ (Nat.raney 2 1 n : ZMod 2)) i = 2 ^ i - 1 := by
  have hg : StrictMono (fun k : ℕ ↦ 2 ^ (k + 1)) :=
    fun _ _ h ↦ _root_.Nat.pow_lt_pow_right one_lt_two (_root_.Nat.succ_lt_succ h)
  have heq1 : i - 1 + 1 = i := by omega
  have hrun : IsMaxZeroRun (fun n ↦ (Nat.raney 2 1 n : ZMod 2)) (2 ^ (i - 1 + 1))
      (2 ^ (i + 1) - 2) := by
    simpa [heq1, show i - 1 + 2 = i + 1 by omega] using isMaxZeroRun_raney_two_one_mod_two (i - 1)
  have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
  have hge : 2 ≤ 2 ^ i := (pow_one 2).symm.trans_le (_root_.Nat.pow_le_pow_right (by omega) hi)
  refine (nthZeroRunLength_of_strictMono_starts hg isZeroRunStart_raney_two_one_mod_two_iff
    hi hrun).trans ?_
  rw [heq1]; omega

/-- For $R_{2, 1}(n) \bmod 2$, every index $i \ge 1$ is a left-to-right maximum. -/
theorem isLeftToRightMaxAt_raney_two_one_mod_two_iff (i : ℕ) :
    IsLeftToRightMaxAt (nthZeroRunLength (fun n ↦ (Nat.raney 2 1 n : ZMod 2))) i ↔ 1 ≤ i := by
  refine ⟨fun h ↦ h.1, fun hi ↦ ⟨hi, fun j hj1 hjlt ↦ ?_⟩⟩
  rw [nthZeroRunLength_raney_two_one_mod_two hj1, nthZeroRunLength_raney_two_one_mod_two hi]
  exact _root_.Nat.sub_le_sub_right (_root_.Nat.pow_le_pow_right (by omega) hjlt.le) 1

/-- Non-degenerate witness: `RaneyZeroRunRecordConjecture 2 1 2` holds with family $2^m - 1$. -/
theorem raneyZeroRunRecordConjecture_two_one_two : RaneyZeroRunRecordConjecture 2 1 2 := by
  refine ⟨1, fun _ ↦ 1, fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ by norm_num, fun i hi ↦ ⟨0, i, ?_⟩⟩
  rw [nthZeroRunLength_raney_two_one_mod_two hi.1]
  have hle : (1 : ℕ) ≤ 2 ^ i := _root_.Nat.one_le_two_pow; zify [hle]; ring

/-- Non-constancy witness: the record zero runs of $R_{2, 1}(n) \bmod 2$ are unbounded. -/
theorem not_bounded_records_raney_two_one_mod_two (M : ℕ) :
    ∃ i : ℕ, IsLeftToRightMaxAt (nthZeroRunLength (fun n ↦ (Nat.raney 2 1 n : ZMod 2))) i ∧
      M < nthZeroRunLength (fun n ↦ (Nat.raney 2 1 n : ZMod 2)) i := by
  refine ⟨M + 1, (isLeftToRightMaxAt_raney_two_one_mod_two_iff (M + 1)).mpr (by omega), ?_⟩
  rw [nthZeroRunLength_raney_two_one_mod_two (by omega)]
  exact _root_.Nat.lt_sub_of_add_lt (by have := @_root_.Nat.lt_two_pow_self (M + 1); omega)
end Conjecture

end PaperLib.Combinatorics
