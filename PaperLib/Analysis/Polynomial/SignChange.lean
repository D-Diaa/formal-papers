module

public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Single-Sign-Change Real Polynomials and Taylor-Shifted Root Isolation

Formalizes Cauchy's single-sign-change positive-root uniqueness, strict monotonicity of the
normalized evaluation `x ↦ p.eval x / x ^ k` on `(0, ∞)`, sign partitioning around the unique
positive root, separator-based root ordering on `(0, ∞)` and `(1, ∞)`, and a computable integer
coefficient-list Taylor shift (`X ↦ X + 1`) with boolean sign-change and positivity certificates,
accompanied by `[Nontrivial]` positive and negative witnesses on `ℝ[X]`.

## Main declarations

- `Polynomial.HasSingleSignChange`, `Polynomial.hasSingleSignChange_def`,
  `Polynomial.hasSingleSignChange_iff`
- `Polynomial.HasSingleSignChange.strictMonoOn_eval_div_pow`,
  `Polynomial.HasSingleSignChange.existsUnique_pos_root`,
  `Polynomial.HasSingleSignChange.eval_neg_of_lt_root`,
  `Polynomial.HasSingleSignChange.eval_pos_of_root_lt`,
  `Polynomial.HasSingleSignChange.eval_le_zero_iff_le_root`,
  `Polynomial.HasSingleSignChange.eval_neg_iff_lt_root`,
  `Polynomial.HasSingleSignChange.eval_nonneg_iff_root_le`,
  `Polynomial.HasSingleSignChange.eval_pos_iff_root_lt`,
  `Polynomial.HasSingleSignChange.eval_neg_of_eval_le_zero_of_separator`
- `Polynomial.HasSingleSignChange.existsUnique_root_gt_one`,
  `Polynomial.eval_neg_of_eval_le_zero_gt_one_of_separator`,
  `Polynomial.eval_pos_of_gt_one_of_nonneg_shift`
- `Polynomial.shiftOneStep`, `Polynomial.shiftOneCoeffList`,
  `Polynomial.ofCoeffList_shiftOneCoeffList`,
  `Polynomial.map_intCast_ofCoeffList_comp_X_add_one`,
  `Polynomial.isSingleSignChangeList`, `Polynomial.isPosCoeffList`,
  `Polynomial.isSingleSignChangeList_eq_true_iff`,
  `Polynomial.isPosCoeffList_eq_true_iff`,
  `Polynomial.hasSingleSignChange_comp_X_add_one_of_isSingleSignChangeList`,
  `Polynomial.eval_pos_of_gt_one_of_isPosCoeffList`,
  `Polynomial.eval_ofCoeffList_eq_foldr`
- `Polynomial.hasSingleSignChange_X_sq_sub_one`,
  `Polynomial.not_hasSingleSignChange_X_sq_sub_three_X_add_two`
-/

@[expose] public section

namespace Polynomial

section SingleSignChange

/-- A real polynomial `p` has a (negative-to-positive) single sign change at threshold degree `k`
if all coefficients of degree `< k` are nonpositive with at least one strictly negative, and all
coefficients of degree `≥ k` are nonnegative with at least one strictly positive. -/
def HasSingleSignChange (p : ℝ[X]) (k : ℕ) : Prop :=
  (∀ j < k, p.coeff j ≤ 0) ∧ (∃ j < k, p.coeff j < 0) ∧
    (∀ j, k ≤ j → 0 ≤ p.coeff j) ∧ (∃ j, k ≤ j ∧ 0 < p.coeff j)

/-- Definitional equality unfolding `Polynomial.HasSingleSignChange`. -/
lemma hasSingleSignChange_def (p : ℝ[X]) (k : ℕ) :
    p.HasSingleSignChange k =
      ((∀ j < k, p.coeff j ≤ 0) ∧ (∃ j < k, p.coeff j < 0) ∧
        (∀ j, k ≤ j → 0 ≤ p.coeff j) ∧ (∃ j, k ≤ j ∧ 0 < p.coeff j)) :=
  rfl

/-- Characterization of `Polynomial.HasSingleSignChange` in terms of coefficient sign splits. -/
@[simp, grind =]
lemma hasSingleSignChange_iff (p : ℝ[X]) (k : ℕ) :
    p.HasSingleSignChange k ↔
      (∀ j < k, p.coeff j ≤ 0) ∧ (∃ j < k, p.coeff j < 0) ∧
        (∀ j, k ≤ j → 0 ≤ p.coeff j) ∧ (∃ j, k ≤ j ∧ 0 < p.coeff j) :=
  Iff.rfl

private lemma pow_div_pow_of_lt {x : ℝ} (hx : 0 < x) {j k : ℕ} (hjk : j < k) :
    x ^ j / x ^ k = (x ^ (k - j))⁻¹ := by
  have hxk : x ^ k = x ^ j * x ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hjk.le]
  rw [hxk, div_mul_eq_div_div, div_self (pow_pos hx j).ne', one_div]

private lemma pow_div_pow_of_le {x : ℝ} (hx : 0 < x) {j k : ℕ} (hkj : k ≤ j) :
    x ^ j / x ^ k = x ^ (j - k) := by
  have hxj : x ^ j = x ^ k * x ^ (j - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkj]
  rw [hxj, mul_div_cancel_left₀ _ (pow_pos hx k).ne']

private lemma eval_div_pow_eq_sum (p : ℝ[X]) (k : ℕ) (x : ℝ) :
    p.eval x / x ^ k = ∑ j ∈ p.support, p.coeff j * (x ^ j / x ^ k) := by
  rw [eval_eq_sum, sum_def, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, ← div_eq_mul_inv]

/-- If `p` has a single sign change at degree `k`, then `x ↦ p.eval x / x ^ k` is strictly
increasing on `(0, ∞)`. -/
theorem HasSingleSignChange.strictMonoOn_eval_div_pow {p : ℝ[X]} {k : ℕ}
    (hp : p.HasSingleSignChange k) :
    StrictMonoOn (fun x : ℝ ↦ p.eval x / x ^ k) (Set.Ioi 0) := by
  rcases hp with ⟨hneg_le, ⟨j₀, hj₀_lt, hj₀_neg⟩, hpos_ge, _⟩
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  dsimp only
  rw [eval_div_pow_eq_sum, eval_div_pow_eq_sum]
  refine Finset.sum_lt_sum ?_ ⟨j₀, mem_support_iff.mpr hj₀_neg.ne, ?_⟩
  · intro j _
    by_cases hjk : j < k
    · rw [pow_div_pow_of_lt hx0 hjk, pow_div_pow_of_lt hy0 hjk]
      have hpow : x ^ (k - j) < y ^ (k - j) :=
        pow_lt_pow_left₀ hxy hx0.le (Nat.sub_ne_zero_of_lt hjk)
      have hinv : (y ^ (k - j))⁻¹ < (x ^ (k - j))⁻¹ :=
        inv_strictAnti₀ (pow_pos hx0 _) hpow
      exact mul_le_mul_of_nonpos_left hinv.le (hneg_le j hjk)
    · have hkj : k ≤ j := Nat.le_of_not_lt hjk
      rw [pow_div_pow_of_le hx0 hkj, pow_div_pow_of_le hy0 hkj]
      have hpow : x ^ (j - k) ≤ y ^ (j - k) := pow_le_pow_left₀ hx0.le hxy.le _
      exact mul_le_mul_of_nonneg_left hpow (hpos_ge j hkj)
  · rw [pow_div_pow_of_lt hx0 hj₀_lt, pow_div_pow_of_lt hy0 hj₀_lt]
    have hpow : x ^ (k - j₀) < y ^ (k - j₀) :=
      pow_lt_pow_left₀ hxy hx0.le (Nat.sub_ne_zero_of_lt hj₀_lt)
    have hinv : (y ^ (k - j₀))⁻¹ < (x ^ (k - j₀))⁻¹ :=
      inv_strictAnti₀ (pow_pos hx0 _) hpow
    exact mul_lt_mul_of_neg_left hinv hj₀_neg

private lemma sum_support_split (p : ℝ[X]) (k : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ p.support, f j =
      (∑ j ∈ p.support.filter (· < k), f j) + ∑ j ∈ p.support.filter (k ≤ ·), f j := by
  rw [← Finset.sum_filter_add_sum_filter_not p.support (· < k)]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp

private lemma HasSingleSignChange.exists_pos_eval_neg {p : ℝ[X]} {k : ℕ}
    (hp : p.HasSingleSignChange k) : ∃ x : ℝ, 0 < x ∧ p.eval x < 0 := by
  rcases hp with ⟨hneg_le, ⟨j₀, hj₀_lt, hj₀_neg⟩, hpos_ge, _⟩
  let M : ℝ := ∑ j ∈ p.support.filter (k ≤ ·), p.coeff j
  have hM : 0 ≤ M := Finset.sum_nonneg fun j hj ↦ hpos_ge j (Finset.mem_filter.mp hj).2
  let x : ℝ := min 1 ((-p.coeff j₀) / (2 * (M + 1)))
  have hx0 : 0 < x := lt_min one_pos (div_pos (neg_pos.mpr hj₀_neg) (by positivity))
  have hx1 : x ≤ 1 := min_le_left _ _
  have hx_bound : x ≤ (-p.coeff j₀) / (2 * (M + 1)) := min_le_right _ _
  refine ⟨x, hx0, ?_⟩
  have hdiv : p.eval x / x ^ k < 0 := by
    rw [eval_div_pow_eq_sum, sum_support_split p k]
    have hneg_sum : ∑ j ∈ p.support.filter (· < k), p.coeff j * (x ^ j / x ^ k) ≤
        p.coeff j₀ * (x ^ j₀ / x ^ k) := by
      have hj₀_mem : j₀ ∈ p.support.filter (· < k) :=
        Finset.mem_filter.mpr ⟨mem_support_iff.mpr hj₀_neg.ne, hj₀_lt⟩
      have hterm : ∀ j ∈ p.support.filter (· < k), p.coeff j * (x ^ j / x ^ k) ≤ 0 := fun j hj ↦
        mul_nonpos_of_nonpos_of_nonneg (hneg_le j (Finset.mem_filter.mp hj).2) (by positivity)
      have := Finset.add_sum_erase (p.support.filter (· < k))
        (fun j ↦ p.coeff j * (x ^ j / x ^ k)) hj₀_mem
      have herase : ∑ j ∈ (p.support.filter (· < k)).erase j₀,
          p.coeff j * (x ^ j / x ^ k) ≤ 0 :=
        Finset.sum_nonpos fun j hj ↦ hterm j (Finset.mem_of_mem_erase hj)
      linarith
    have hpos_sum : ∑ j ∈ p.support.filter (k ≤ ·), p.coeff j * (x ^ j / x ^ k) ≤ M := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hkj : k ≤ j := (Finset.mem_filter.mp hj).2
      rw [pow_div_pow_of_le hx0 hkj]
      calc p.coeff j * x ^ (j - k) ≤ p.coeff j * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hx0.le hx1) (hpos_ge j hkj)
        _ = p.coeff j := mul_one _
    have hlead : p.coeff j₀ * (x ^ j₀ / x ^ k) ≤ p.coeff j₀ / x := by
      rw [pow_div_pow_of_lt hx0 hj₀_lt, div_eq_mul_inv]
      have hpow_le : x ^ (k - j₀) ≤ x :=
        (pow_le_pow_of_le_one hx0.le hx1 (Nat.sub_pos_of_lt hj₀_lt)).trans_eq (pow_one x)
      exact mul_le_mul_of_nonpos_left (inv_anti₀ (pow_pos hx0 _) hpow_le) hj₀_neg.le
    have hdiv_le : p.coeff j₀ / x ≤ -2 * (M + 1) := by
      rw [div_le_iff₀ hx0]
      have h1 : x * (2 * (M + 1)) ≤ -p.coeff j₀ :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (M + 1))).mp hx_bound
      linarith
    linarith
  have hxk : 0 < x ^ k := pow_pos hx0 k
  nlinarith [div_mul_cancel₀ (p.eval x) hxk.ne']

private lemma HasSingleSignChange.exists_pos_eval_pos {p : ℝ[X]} {k : ℕ}
    (hp : p.HasSingleSignChange k) : ∃ y : ℝ, 0 < y ∧ 0 < p.eval y := by
  rcases hp with ⟨hneg_le, _, hpos_ge, ⟨j₁, hj₁_ge, hj₁_pos⟩⟩
  let N : ℝ := ∑ j ∈ p.support.filter (· < k), (-p.coeff j)
  have hN : 0 ≤ N :=
    Finset.sum_nonneg fun j hj ↦ neg_nonneg.mpr (hneg_le j (Finset.mem_filter.mp hj).2)
  let y : ℝ := max 1 (2 * (N + 1) / p.coeff j₁)
  have hy1 : 1 ≤ y := le_max_left _ _
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy1
  have hy_bound : 2 * (N + 1) / p.coeff j₁ ≤ y := le_max_right _ _
  refine ⟨y, hy0, ?_⟩
  have hdiv : 0 < p.eval y / y ^ k := by
    rw [eval_div_pow_eq_sum, sum_support_split p k]
    have hpos_sum : p.coeff j₁ ≤ ∑ j ∈ p.support.filter (k ≤ ·), p.coeff j * (y ^ j / y ^ k) := by
      have hj₁_mem : j₁ ∈ p.support.filter (k ≤ ·) :=
        Finset.mem_filter.mpr ⟨mem_support_iff.mpr hj₁_pos.ne', hj₁_ge⟩
      have hsingle : p.coeff j₁ * (y ^ j₁ / y ^ k) ≤
          ∑ j ∈ p.support.filter (k ≤ ·), p.coeff j * (y ^ j / y ^ k) :=
        Finset.single_le_sum (f := fun j ↦ p.coeff j * (y ^ j / y ^ k))
          (fun j hj ↦ mul_nonneg (hpos_ge j (Finset.mem_filter.mp hj).2) (by positivity))
          hj₁_mem
      have hpow : 1 ≤ y ^ j₁ / y ^ k := by
        rw [pow_div_pow_of_le hy0 hj₁_ge]
        exact one_le_pow₀ hy1
      calc p.coeff j₁ = p.coeff j₁ * 1 := (mul_one _).symm
        _ ≤ p.coeff j₁ * (y ^ j₁ / y ^ k) := mul_le_mul_of_nonneg_left hpow hj₁_pos.le
        _ ≤ ∑ j ∈ p.support.filter (k ≤ ·), p.coeff j * (y ^ j / y ^ k) := hsingle
    have hneg_sum : -(N / y) ≤ ∑ j ∈ p.support.filter (· < k), p.coeff j * (y ^ j / y ^ k) := by
      have hNy_eq : -(N / y) = ∑ j ∈ p.support.filter (· < k), p.coeff j * y⁻¹ := by
        rw [← neg_div, div_eq_mul_inv, show -N = ∑ j ∈ p.support.filter (· < k), p.coeff j by
          simp [N, Finset.sum_neg_distrib], Finset.sum_mul]
      rw [hNy_eq]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjk : j < k := (Finset.mem_filter.mp hj).2
      rw [pow_div_pow_of_lt hy0 hjk]
      have hpow : y ≤ y ^ (k - j) :=
        (pow_one y).symm.trans_le (pow_le_pow_right₀ hy1 (Nat.sub_pos_of_lt hjk))
      exact mul_le_mul_of_nonpos_left (inv_anti₀ hy0 hpow) (hneg_le j hjk)
    have hNy : N / y < p.coeff j₁ := by
      rw [div_lt_iff₀ hy0]
      have h1 : 2 * (N + 1) ≤ y * p.coeff j₁ := by
        have := (div_le_iff₀ hj₁_pos).mp hy_bound
        linarith
      linarith
    linarith
  have hyk : 0 < y ^ k := pow_pos hy0 k
  nlinarith [div_mul_cancel₀ (p.eval y) hyk.ne']

/-- Every real polynomial with a single sign change has a unique strictly positive root. -/
theorem HasSingleSignChange.existsUnique_pos_root {p : ℝ[X]} {k : ℕ}
    (hp : p.HasSingleSignChange k) : ∃! r : ℝ, 0 < r ∧ p.eval r = 0 := by
  obtain ⟨a, ha0, ha_neg⟩ := hp.exists_pos_eval_neg
  obtain ⟨b, hb0, hb_pos⟩ := hp.exists_pos_eval_pos
  have hab : a ≤ b := by
    by_contra hba
    have hlt : b < a := lt_of_not_ge hba
    have hmono := hp.strictMonoOn_eval_div_pow hb0 ha0 hlt
    have h1 : p.eval a / a ^ k < 0 := div_neg_of_neg_of_pos ha_neg (pow_pos ha0 k)
    have h2 : 0 < p.eval b / b ^ k := div_pos hb_pos (pow_pos hb0 k)
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (p.eval a) (p.eval b) := ⟨ha_neg.le, hb_pos.le⟩
  obtain ⟨r, ⟨har, _⟩, hr_eval⟩ := intermediate_value_Icc hab p.continuous.continuousOn hmem
  dsimp only at hr_eval
  refine ⟨r, ⟨lt_of_lt_of_le ha0 har, hr_eval⟩, ?_⟩
  rintro r' ⟨hr'0, hr'_eval⟩
  have heq : p.eval r' / r' ^ k = p.eval r / r ^ k := by
    rw [hr'_eval, hr_eval, zero_div, zero_div]
  exact hp.strictMonoOn_eval_div_pow.injOn hr'0 (lt_of_lt_of_le ha0 har) heq

/-- If `p` has a single sign change and vanishes at `r`, then `p(x) < 0` for all `0 < x < r`. -/
theorem HasSingleSignChange.eval_neg_of_lt_root {p : ℝ[X]} {k : ℕ}
    (hp : p.HasSingleSignChange k) {r x : ℝ} (hr : p.eval r = 0)
    (hx0 : 0 < x) (hxr : x < r) : p.eval x < 0 := by
  have hlt := hp.strictMonoOn_eval_div_pow hx0 (hx0.trans hxr) hxr
  dsimp only at hlt
  rw [hr, zero_div] at hlt
  have hxk : 0 < x ^ k := pow_pos hx0 k
  nlinarith [div_mul_cancel₀ (p.eval x) hxk.ne']

/-- If `p` has a single sign change and vanishes at `r > 0`, then `0 < p(x)` for all `x > r`. -/
theorem HasSingleSignChange.eval_pos_of_root_lt {p : ℝ[X]} {k : ℕ}
    (hp : p.HasSingleSignChange k) {r x : ℝ} (hr0 : 0 < r) (hr : p.eval r = 0)
    (hrx : r < x) : 0 < p.eval x := by
  have hx0 : 0 < x := hr0.trans hrx
  have hlt := hp.strictMonoOn_eval_div_pow hr0 hx0 hrx
  dsimp only at hlt
  rw [hr, zero_div] at hlt
  have hxk : 0 < x ^ k := pow_pos hx0 k
  nlinarith [div_mul_cancel₀ (p.eval x) hxk.ne']

/-- On `(0, ∞)`, a single-sign-change polynomial is nonpositive iff `x ≤ r` at its positive root
`r`. -/
theorem HasSingleSignChange.eval_le_zero_iff_le_root {p : ℝ[X]} {k : ℕ}
    (hp : p.HasSingleSignChange k) {r x : ℝ} (hr0 : 0 < r) (hr : p.eval r = 0)
    (hx0 : 0 < x) : p.eval x ≤ 0 ↔ x ≤ r := by
  constructor
  · intro hpx
    by_contra hxr
    exact absurd (hp.eval_pos_of_root_lt hr0 hr (lt_of_not_ge hxr)) (not_lt.mpr hpx)
  · intro hxr
    rcases hxr.eq_or_lt with rfl | hlt
    · exact hr.le
    · exact (hp.eval_neg_of_lt_root hr hx0 hlt).le

/-- On `(0, ∞)`, a single-sign-change polynomial is strictly negative iff `x < r` at its positive
root `r`. -/
theorem HasSingleSignChange.eval_neg_iff_lt_root {p : ℝ[X]} {k : ℕ}
    (hp : p.HasSingleSignChange k) {r x : ℝ} (hr0 : 0 < r) (hr : p.eval r = 0)
    (hx0 : 0 < x) : p.eval x < 0 ↔ x < r := by
  constructor
  · intro hpx
    by_contra hrx
    rcases (le_of_not_gt hrx).eq_or_lt with rfl | hlt
    · exact (hr ▸ hpx).false
    · exact absurd (hp.eval_pos_of_root_lt hr0 hr hlt) (not_lt.mpr hpx.le)
  · exact hp.eval_neg_of_lt_root hr hx0

/-- On `(0, ∞)`, a single-sign-change polynomial is nonnegative iff `r ≤ x` at its positive root
`r`. -/
theorem HasSingleSignChange.eval_nonneg_iff_root_le {p : ℝ[X]} {k : ℕ}
    (hp : p.HasSingleSignChange k) {r x : ℝ} (hr0 : 0 < r) (hr : p.eval r = 0)
    (hx0 : 0 < x) : 0 ≤ p.eval x ↔ r ≤ x := by
  rw [← not_lt, ← not_lt, hp.eval_neg_iff_lt_root hr0 hr hx0]

/-- On `(0, ∞)`, a single-sign-change polynomial is strictly positive iff `r < x` at its positive
root `r`. -/
theorem HasSingleSignChange.eval_pos_iff_root_lt {p : ℝ[X]} {k : ℕ}
    (hp : p.HasSingleSignChange k) {r x : ℝ} (hr0 : 0 < r) (hr : p.eval r = 0)
    (hx0 : 0 < x) : 0 < p.eval x ↔ r < x := by
  rw [← not_le, ← not_le, hp.eval_le_zero_iff_le_root hr0 hr hx0]

/-- Separator root ordering on `(0, ∞)`: if `p` and `q` each have a single sign change and a
separator `s > 0` satisfies `p(s) > 0 > q(s)`, then `p(x) ≤ 0` implies `q(x) < 0` for all
`x > 0`. -/
theorem HasSingleSignChange.eval_neg_of_eval_le_zero_of_separator {p q : ℝ[X]} {k₁ k₂ : ℕ}
    (hp : p.HasSingleSignChange k₁) (hq : q.HasSingleSignChange k₂)
    {s : ℝ} (hs : 0 < s) (hps : 0 < p.eval s) (hqs : q.eval s < 0)
    {x : ℝ} (hx : 0 < x) (hpx : p.eval x ≤ 0) : q.eval x < 0 := by
  have hxs : x < s := by
    by_contra hsx
    rcases (le_of_not_gt hsx).eq_or_lt with rfl | hlt
    · linarith
    · have hmono := hp.strictMonoOn_eval_div_pow hs hx hlt
      have h1 : 0 < p.eval s / s ^ k₁ := div_pos hps (pow_pos hs k₁)
      have h2 : p.eval x / x ^ k₁ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hpx (pow_nonneg hx.le k₁)
      linarith
  have hmono_q := hq.strictMonoOn_eval_div_pow hx hs hxs
  have hqs_div : q.eval s / s ^ k₂ < 0 := div_neg_of_neg_of_pos hqs (pow_pos hs k₂)
  have hqx_div : q.eval x / x ^ k₂ < 0 := hmono_q.trans hqs_div
  have hxk : 0 < x ^ k₂ := pow_pos hx k₂
  nlinarith [div_mul_cancel₀ (q.eval x) hxk.ne']

/-- Taylor-shifted root isolation on `(1, ∞)`: if `p(X + 1)` has a single sign change, then `p` has
a unique root in `(1, ∞)`. -/
theorem HasSingleSignChange.existsUnique_root_gt_one {p : ℝ[X]} {k : ℕ}
    (hp : (p.comp (X + 1)).HasSingleSignChange k) :
    ∃! r : ℝ, 1 < r ∧ p.eval r = 0 := by
  obtain ⟨u, ⟨hu0, hu_root⟩, hu_uniq⟩ := hp.existsUnique_pos_root
  refine ⟨u + 1, ⟨by linarith, ?_⟩, ?_⟩
  · simpa [eval_comp] using hu_root
  · rintro r ⟨hr1, hr_eval⟩
    have hsub : r - 1 = u := hu_uniq (r - 1) ⟨by linarith, by simpa [eval_comp] using hr_eval⟩
    linarith

/-- Taylor-shifted separator ordering on `(1, ∞)`: if `p(X + 1)` and `q(X + 1)` each have a single
sign change and a separator `s > 1` satisfies `p(s) > 0 > q(s)`, then `p(x) ≤ 0` implies `q(x) < 0`
for all `x > 1`. -/
theorem eval_neg_of_eval_le_zero_gt_one_of_separator {p q : ℝ[X]} {k₁ k₂ : ℕ}
    (hp : (p.comp (X + 1)).HasSingleSignChange k₁)
    (hq : (q.comp (X + 1)).HasSingleSignChange k₂)
    {s : ℝ} (hs : 1 < s) (hps : 0 < p.eval s) (hqs : q.eval s < 0)
    {x : ℝ} (hx : 1 < x) (hpx : p.eval x ≤ 0) : q.eval x < 0 := by
  have hps' : 0 < (p.comp (X + 1)).eval (s - 1) := by simpa [eval_comp] using hps
  have hqs' : (q.comp (X + 1)).eval (s - 1) < 0 := by simpa [eval_comp] using hqs
  have hpx' : (p.comp (X + 1)).eval (x - 1) ≤ 0 := by simpa [eval_comp] using hpx
  have hqx' :=
    hp.eval_neg_of_eval_le_zero_of_separator hq (by linarith) hps' hqs' (by linarith) hpx'
  simpa [eval_comp] using hqx'

/-- If every coefficient of `p(X + 1)` is nonnegative and at least one is strictly positive, then
`p(x) > 0` for all `x > 1`. -/
theorem eval_pos_of_gt_one_of_nonneg_shift {p : ℝ[X]}
    (hnonneg : ∀ j, 0 ≤ (p.comp (X + 1)).coeff j)
    (hpos : ∃ j, 0 < (p.comp (X + 1)).coeff j)
    {x : ℝ} (hx : 1 < x) : 0 < p.eval x := by
  rcases hpos with ⟨j₀, hj₀⟩
  set q : ℝ[X] := p.comp (X + 1)
  have hu : 0 < x - 1 := by linarith
  have heval : p.eval x = q.eval (x - 1) := by simp [q, eval_comp]
  rw [heval, eval_eq_sum, sum_def]
  have hterm_pos : 0 < q.coeff j₀ * (x - 1) ^ j₀ := mul_pos hj₀ (pow_pos hu j₀)
  have hle : q.coeff j₀ * (x - 1) ^ j₀ ≤ ∑ j ∈ q.support, q.coeff j * (x - 1) ^ j :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (hnonneg j) (pow_nonneg hu.le j))
      (mem_support_iff.mpr hj₀.ne')
  linarith

end SingleSignChange

section CoeffListShift

/-- One Horner step of the `X ↦ X + 1` Taylor shift on ascending-degree coefficient lists:
given `c` and the coefficient list `M` of `P(X)`, produces the coefficient list of
`C c + (X + 1) * P(X)`. -/
def shiftOneStep (c : ℤ) : List ℤ → List ℤ
  | [] => [c]
  | m :: rest => (c + m) :: shiftOneStep m rest

/-- Base case of `Polynomial.shiftOneStep` on the empty list. -/
@[simp, grind =]
lemma shiftOneStep_nil (c : ℤ) : shiftOneStep c [] = [c] := rfl

/-- Recursive step of `Polynomial.shiftOneStep` on a nonempty list. -/
@[simp, grind =]
lemma shiftOneStep_cons (c m : ℤ) (rest : List ℤ) :
    shiftOneStep c (m :: rest) = (c + m) :: shiftOneStep m rest := rfl

/-- Correctness of one Taylor-shift Horner step: `ofCoeffList (shiftOneStep c M)` equals
`C c + (X + 1) * ofCoeffList M`. -/
theorem ofCoeffList_shiftOneStep (c : ℤ) (M : List ℤ) :
    ofCoeffList (shiftOneStep c M) = C c + (X + 1) * ofCoeffList M := by
  induction M generalizing c with
  | nil => simp [ofCoeffList_cons]
  | cons m rest ih =>
    simp only [shiftOneStep_cons, ofCoeffList_cons, ih m, map_add]
    ring

/-- Computable `X ↦ X + 1` Taylor shift on ascending-degree integer coefficient lists. -/
def shiftOneCoeffList (L : List ℤ) : List ℤ :=
  L.foldr shiftOneStep []

/-- Definitional equality unfolding `Polynomial.shiftOneCoeffList`. -/
lemma shiftOneCoeffList_def (L : List ℤ) :
    shiftOneCoeffList L = L.foldr shiftOneStep [] :=
  rfl

/-- Shifting the empty coefficient list yields the empty list. -/
@[simp, grind =]
lemma shiftOneCoeffList_nil : shiftOneCoeffList [] = [] := rfl

/-- Recursive unfolding of `Polynomial.shiftOneCoeffList` on a cons cell. -/
@[simp, grind =]
lemma shiftOneCoeffList_cons (c : ℤ) (L : List ℤ) :
    shiftOneCoeffList (c :: L) = shiftOneStep c (shiftOneCoeffList L) := rfl

/-- Correctness of `Polynomial.shiftOneCoeffList`: the represented polynomial equals
`(ofCoeffList L).comp (X + 1)`. -/
theorem ofCoeffList_shiftOneCoeffList (L : List ℤ) :
    ofCoeffList (shiftOneCoeffList L) = (ofCoeffList L).comp (X + 1) := by
  induction L with
  | nil => simp
  | cons c t ih =>
    rw [shiftOneCoeffList_cons, ofCoeffList_shiftOneStep, ih, ofCoeffList_cons,
      add_comp, C_comp, mul_comp, X_comp]

/-- Real-coefficient bridge for the `X ↦ X + 1` Taylor shift on integer coefficient lists. -/
theorem map_intCast_ofCoeffList_comp_X_add_one (L : List ℤ) :
    ((ofCoeffList L).map (Int.castRingHom ℝ)).comp (X + 1) =
      (ofCoeffList (shiftOneCoeffList L)).map (Int.castRingHom ℝ) := by
  rw [ofCoeffList_shiftOneCoeffList, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_one]

/-- Computable boolean checker for `HasSingleSignChange` at threshold `k` on an ascending-degree
integer coefficient list. -/
def isSingleSignChangeList (L : List ℤ) (k : ℕ) : Bool :=
  (L.take k).all (fun c ↦ decide (c ≤ 0)) &&
    (L.take k).any (fun c ↦ decide (c < 0)) &&
    (L.drop k).all (fun c ↦ decide (0 ≤ c)) &&
    (L.drop k).any (fun c ↦ decide (0 < c))

/-- Definitional equality unfolding `Polynomial.isSingleSignChangeList`. -/
lemma isSingleSignChangeList_def (L : List ℤ) (k : ℕ) :
    isSingleSignChangeList L k =
      ((L.take k).all (fun c ↦ decide (c ≤ 0)) &&
        (L.take k).any (fun c ↦ decide (c < 0)) &&
        (L.drop k).all (fun c ↦ decide (0 ≤ c)) &&
        (L.drop k).any (fun c ↦ decide (0 < c))) :=
  rfl

/-- Computable boolean checker verifying that an ascending-degree integer coefficient list has all
nonnegative entries and at least one strictly positive entry. -/
def isPosCoeffList (L : List ℤ) : Bool :=
  L.all (fun c ↦ decide (0 ≤ c)) && L.any (fun c ↦ decide (0 < c))

/-- Definitional equality unfolding `Polynomial.isPosCoeffList`. -/
lemma isPosCoeffList_def (L : List ℤ) :
    isPosCoeffList L = (L.all (fun c ↦ decide (0 ≤ c)) && L.any (fun c ↦ decide (0 < c))) :=
  rfl

private lemma coeff_map_intCast_ofCoeffList (L : List ℤ) (j : ℕ) :
    ((ofCoeffList L).map (Int.castRingHom ℝ)).coeff j = ((L.getD j 0 : ℤ) : ℝ) := by
  rw [Polynomial.coeff_map, coeff_ofCoeffList, eq_intCast]

private lemma list_getD_eq_getElem {L : List ℤ} {j : ℕ} (hj : j < L.length) :
    L.getD j 0 = L[j] := by
  simp [List.getD_eq_getElem?_getD, hj]

private lemma list_getD_eq_zero {L : List ℤ} {j : ℕ} (hj : L.length ≤ j) :
    L.getD j 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]

private lemma mem_take_iff_getD {L : List ℤ} {k : ℕ} {c : ℤ} :
    c ∈ L.take k ↔ ∃ j, j < k ∧ j < L.length ∧ L.getD j 0 = c := by
  constructor
  · intro hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hjL : j < L.length := lt_of_lt_of_le hj (List.length_take_le' k L)
    exact ⟨j, lt_of_lt_of_le hj (List.length_take_le k L), hjL, by
      rw [list_getD_eq_getElem hjL]; exact (List.getElem_take ..).symm⟩
  · rintro ⟨j, hjk, hjL, rfl⟩
    have hlt : j < (L.take k).length := by simp [hjL, hjk]
    rw [list_getD_eq_getElem hjL, ← List.getElem_take (h := hlt)]
    exact List.getElem_mem hlt

private lemma mem_drop_iff_getD {L : List ℤ} {k : ℕ} {c : ℤ} :
    c ∈ L.drop k ↔ ∃ j, k ≤ j ∧ j < L.length ∧ L.getD j 0 = c := by
  constructor
  · intro hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hkiL : k + i < L.length := by rw [List.length_drop] at hi; omega
    exact ⟨k + i, Nat.le_add_right k i, hkiL, by
      rw [list_getD_eq_getElem hkiL]; exact (List.getElem_drop ..).symm⟩
  · rintro ⟨j, hkj, hjL, rfl⟩
    have hsub : j - k < (L.drop k).length := by rw [List.length_drop]; omega
    have heq : (L.drop k)[j - k] = L.getD j 0 := by
      rw [list_getD_eq_getElem hjL]
      simp [List.getElem_drop, Nat.add_sub_cancel' hkj]
    rw [← heq]
    exact List.getElem_mem hsub

private lemma forall_mem_iff_of_getD {L M : List ℤ} {Q : ℕ → Prop} {P : ℤ → Prop}
    (hM : ∀ c, c ∈ M ↔ ∃ j, Q j ∧ j < L.length ∧ L.getD j 0 = c) (h0 : P 0) :
    (∀ c ∈ M, P c) ↔ ∀ j, Q j → P (L.getD j 0) := by
  constructor
  · intro h j hQ
    by_cases hjL : j < L.length
    · exact h _ ((hM _).mpr ⟨j, hQ, hjL, rfl⟩)
    · rw [list_getD_eq_zero (Nat.le_of_not_lt hjL)]; exact h0
  · intro h c hc
    obtain ⟨j, hQ, _, rfl⟩ := (hM c).mp hc
    exact h j hQ

private lemma exists_mem_iff_of_getD {L M : List ℤ} {Q : ℕ → Prop} {P : ℤ → Prop}
    (hM : ∀ c, c ∈ M ↔ ∃ j, Q j ∧ j < L.length ∧ L.getD j 0 = c) (h0 : ¬ P 0) :
    (∃ c ∈ M, P c) ↔ ∃ j, Q j ∧ P (L.getD j 0) := by
  constructor
  · rintro ⟨c, hc, hPc⟩
    obtain ⟨j, hQ, _, rfl⟩ := (hM c).mp hc
    exact ⟨j, hQ, hPc⟩
  · rintro ⟨j, hQ, hPj⟩
    have hjL : j < L.length := by
      by_contra h
      rw [list_getD_eq_zero (Nat.le_of_not_lt h)] at hPj
      exact h0 hPj
    exact ⟨L.getD j 0, (hM _).mpr ⟨j, hQ, hjL, rfl⟩, hPj⟩

/-- Exact characterization of `Polynomial.isSingleSignChangeList`: the boolean checker returns
`true` iff the corresponding real polynomial has a single sign change at threshold `k`. -/
theorem isSingleSignChangeList_eq_true_iff (L : List ℤ) (k : ℕ) :
    isSingleSignChangeList L k = true ↔
      ((ofCoeffList L).map (Int.castRingHom ℝ)).HasSingleSignChange k := by
  have hcast : ∀ a : ℤ, (0 : ℝ) ≤ (a : ℝ) ↔ (0 : ℤ) ≤ a := fun a ↦ by
    constructor <;> (intro h; exact_mod_cast h)
  simp only [isSingleSignChangeList_def, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, hasSingleSignChange_iff, coeff_map_intCast_ofCoeffList,
    Int.cast_nonpos, Int.cast_lt_zero, Int.cast_pos, hcast]
  rw [forall_mem_iff_of_getD (P := (· ≤ 0)) (fun _ ↦ mem_take_iff_getD) (le_refl 0),
    exists_mem_iff_of_getD (P := (· < 0)) (fun _ ↦ mem_take_iff_getD) (lt_irrefl 0),
    forall_mem_iff_of_getD (P := (0 ≤ ·)) (fun _ ↦ mem_drop_iff_getD) (le_refl 0),
    exists_mem_iff_of_getD (P := (0 < ·)) (fun _ ↦ mem_drop_iff_getD) (lt_irrefl 0)]
  tauto

/-- Exact characterization of `Polynomial.isPosCoeffList`: the boolean checker returns `true` iff
every coefficient of the corresponding real polynomial is nonnegative and at least one is strictly
positive. -/
theorem isPosCoeffList_eq_true_iff (L : List ℤ) :
    isPosCoeffList L = true ↔
      (∀ j, 0 ≤ ((ofCoeffList L).map (Int.castRingHom ℝ)).coeff j) ∧
        (∃ j, 0 < ((ofCoeffList L).map (Int.castRingHom ℝ)).coeff j) := by
  have hcast : ∀ a : ℤ, (0 : ℝ) ≤ (a : ℝ) ↔ (0 : ℤ) ≤ a := fun a ↦ by
    constructor <;> (intro h; exact_mod_cast h)
  have hM : ∀ c : ℤ, c ∈ L ↔ ∃ j, (0 : ℕ) ≤ j ∧ j < L.length ∧ L.getD j 0 = c := fun c ↦ by
    simpa only [List.drop_zero] using mem_drop_iff_getD (L := L) (k := 0) (c := c)
  simp only [isPosCoeffList_def, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, coeff_map_intCast_ofCoeffList, Int.cast_pos, hcast]
  rw [forall_mem_iff_of_getD (P := (0 ≤ ·)) hM (le_refl 0),
    exists_mem_iff_of_getD (P := (0 < ·)) hM (lt_irrefl 0)]
  simp only [Nat.zero_le, true_implies, true_and]

/-- Soundness of the Taylor-shifted single-sign-change list certificate. -/
theorem hasSingleSignChange_comp_X_add_one_of_isSingleSignChangeList {L : List ℤ} {k : ℕ}
    (h : isSingleSignChangeList (shiftOneCoeffList L) k = true) :
    (((ofCoeffList L).map (Int.castRingHom ℝ)).comp (X + 1)).HasSingleSignChange k := by
  rw [map_intCast_ofCoeffList_comp_X_add_one]
  exact (isSingleSignChangeList_eq_true_iff _ _).mp h

/-- Soundness of the Taylor-shifted positive-coefficient list certificate on `(1, ∞)`. -/
theorem eval_pos_of_gt_one_of_isPosCoeffList {L : List ℤ}
    (h : isPosCoeffList (shiftOneCoeffList L) = true) :
    ∀ x : ℝ, 1 < x → 0 < ((ofCoeffList L).map (Int.castRingHom ℝ)).eval x := by
  obtain ⟨hnonneg, hpos⟩ := (isPosCoeffList_eq_true_iff (shiftOneCoeffList L)).mp h
  rw [← map_intCast_ofCoeffList_comp_X_add_one] at hnonneg hpos
  intro x hx
  exact eval_pos_of_gt_one_of_nonneg_shift hnonneg hpos hx

/-- Horner evaluation bridge for mapped integer coefficient-list polynomials over any commutative
ring `R`. -/
theorem eval_ofCoeffList_eq_foldr {R : Type*} [CommRing R] (L : List ℤ) (x : R) :
    ((ofCoeffList L).map (Int.castRingHom R)).eval x =
      L.foldr (fun (c : ℤ) (acc : R) ↦ (c : R) + x * acc) 0 := by
  induction L with
  | nil => simp
  | cons c t ih =>
    simp [ofCoeffList_cons, ih]

end CoeffListShift

section Witnesses

/-- Non-vacuity witness: `X ^ 2 - 1` has a single sign change at threshold degree `1`. -/
theorem hasSingleSignChange_X_sq_sub_one : (X ^ 2 - 1 : ℝ[X]).HasSingleSignChange 1 := by
  have heq : (X ^ 2 - 1 : ℝ[X]) = (ofCoeffList [-1, 0, 1]).map (Int.castRingHom ℝ) := by
    simp [ofCoeffList_cons, sub_eq_add_neg, pow_two]
    ring
  rw [heq]
  exact (isSingleSignChangeList_eq_true_iff [-1, 0, 1] 1).mp (by decide)

/-- Non-tautology witness: `X ^ 2 - 3 * X + 2` has two sign changes and therefore satisfies
`HasSingleSignChange k` for no threshold `k : ℕ`. -/
theorem not_hasSingleSignChange_X_sq_sub_three_X_add_two :
    ∀ k : ℕ, ¬ ((X ^ 2 - 3 * X + 2 : ℝ[X]).HasSingleSignChange k) := by
  intro k hk
  rcases hk with ⟨hneg_le, ⟨j₀, hj₀_lt, _⟩, _, _⟩
  have hc0 : (X ^ 2 - 3 * X + 2 : ℝ[X]).coeff 0 = 2 := by
    simp [coeff_X_pow]
  have hle : (X ^ 2 - 3 * X + 2 : ℝ[X]).coeff 0 ≤ 0 :=
    hneg_le 0 (Nat.zero_lt_of_lt hj₀_lt)
  linarith

/-- Concrete Taylor-shifted single-sign-change witness: `(X ^ 2 - 4)(X + 1)` has a single sign
change at degree `1`, certified by `isSingleSignChangeList`. -/
theorem hasSingleSignChange_shift_X_sq_sub_four :
    ((((ofCoeffList [-4, 0, 1]).map (Int.castRingHom ℝ)).comp (X + 1)).HasSingleSignChange 1) :=
  hasSingleSignChange_comp_X_add_one_of_isSingleSignChangeList (by decide)

/-- Concrete Taylor-shifted positivity witness: `X ^ 2 - 1 > 0` for all `x > 1`, certified by
`isPosCoeffList`. -/
theorem eval_pos_gt_one_X_sq_sub_one :
    ∀ x : ℝ, 1 < x → 0 < ((ofCoeffList [-1, 0, 1]).map (Int.castRingHom ℝ)).eval x :=
  eval_pos_of_gt_one_of_isPosCoeffList (by decide)

end Witnesses

end Polynomial
