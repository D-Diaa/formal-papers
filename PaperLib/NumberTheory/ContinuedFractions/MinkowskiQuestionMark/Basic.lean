module

import PaperLib.Algebra.ContinuedFractions.Comparison
public import PaperLib.Algebra.ContinuedFractions.Cylinders

import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Minkowski's Question Mark Function: Series, Functional Equations, Continuity, and Dyadic Bounds

This module defines Minkowski's question mark function `PaperLib.Real.minkowskiQuestion` on `ℝ` via
the Denjoy–Salem alternating series `PaperLib.Real.minkowskiSeries` over canonical Gauss partial
quotients `GenContFract.cfDigit` and establishes its fundamental arithmetic, order-theoretic,
topological, and approximation properties:

1. **Denjoy–Salem series and definition**: `PaperLib.Real.minkowskiTerm`, unconditional absolute
   summability `PaperLib.Real.summable_minkowskiTerm` (for all sequences `ℕ → ℕ`),
   `PaperLib.Real.minkowskiSeries`, and
   `PaperLib.Real.minkowskiQuestion x = ⌊x⌋ + minkowskiSeries (cfDigit (Int.fract x))`.
2. **Rational and infinite continued-fraction formulas**: integer translation equivariance
   `PaperLib.Real.minkowskiQuestion_add_intCast`, exact finite-list formula
   `PaperLib.Real.minkowskiQuestion_finEvalList` (covering `[]`, `[1]`, and non-canonical tails
   ending in `1`), exact infinite-expansion formula
   `PaperLib.Real.minkowskiQuestion_infEvalInt`, and concrete evaluations at `0`, `1`, `1 / 2`,
   `1 / 3`, and `2 / 3`.
3. **Functional equations and reflection symmetry**: the generalized Gauss-branch step
   `PaperLib.Real.minkowskiQuestion_one_div_natCast_add`, the unit-interval Stern–Brocot equations
   `PaperLib.Real.minkowskiQuestion_div_add_one` and `PaperLib.Real.minkowskiQuestion_inv_add_one`,
   and global reflection symmetry `PaperLib.Real.minkowskiQuestion_one_sub`.
4. **Order, continuity, and dyadic characterization**: `PaperLib.Real.strictMono_minkowskiQuestion`,
   `PaperLib.Real.monotone_minkowskiQuestion`, `PaperLib.Real.continuous_minkowskiQuestion`,
   unit-interval equivalences, odd-numerator dyadic values
   `PaperLib.Real.exists_odd_mul_div_two_pow_minkowskiQuestion`, and full dyadic rationality
   `PaperLib.Real.exists_int_div_two_pow_minkowskiQuestion`.
5. **Cylinder and alternating-tail difference bounds**: quantitative approximation bounds between
   infinite and finite evaluations, appended continued-fraction words, and points in the same
   closed continued-fraction cylinder.

## Main declarations

- `PaperLib.Real.minkowskiTerm`, `PaperLib.Real.summable_minkowskiTerm`,
  `PaperLib.Real.minkowskiSeries`, `PaperLib.Real.minkowskiQuestion`: Denjoy–Salem term,
  unconditional summability, infinite series, and Minkowski's question mark function on `ℝ`.
- `PaperLib.Real.minkowskiQuestion_add_intCast`, `PaperLib.Real.minkowskiQuestion_finEvalList`,
  `PaperLib.Real.minkowskiQuestion_infEvalInt`: translation equivariance and exact
  continued-fraction series evaluations.
- `PaperLib.Real.minkowskiQuestion_one_div_natCast_add`,
  `PaperLib.Real.minkowskiQuestion_div_add_one`, `PaperLib.Real.minkowskiQuestion_inv_add_one`,
  `PaperLib.Real.minkowskiQuestion_one_sub`: Gauss-branch, Stern–Brocot, and reflection functional
  equations.
- `PaperLib.Real.strictMono_minkowskiQuestion`, `PaperLib.Real.monotone_minkowskiQuestion`,
  `PaperLib.Real.continuous_minkowskiQuestion`, `PaperLib.Real.minkowskiQuestion_mem_Icc_iff`,
  `PaperLib.Real.minkowskiQuestion_mem_Ioo_iff`, `PaperLib.Real.minkowskiQuestion_mem_Ico_iff`:
  strict monotonicity, continuity, and unit-interval characterizations.
- `PaperLib.Real.exists_odd_mul_div_two_pow_minkowskiQuestion`,
  `PaperLib.Real.exists_int_div_two_pow_minkowskiQuestion`: dyadic characterization of rational
  values.
- `PaperLib.Real.abs_minkowskiQuestion_infEvalInt_sub_finEvalList_le`,
  `PaperLib.Real.abs_minkowskiQuestion_infEvalInt_sub_finEvalList_le_one_div_two_pow`,
  `PaperLib.Real.abs_minkowskiQuestion_finEvalList_append_sub_le`,
  `PaperLib.Real.abs_minkowskiQuestion_sub_le_of_mem_closedCylinder`: tail and cylinder difference
  bounds.

## References

* R. Salem, *On Some Singular Monotonic Functions Which Are Strictly Increasing*, Trans. Amer.
  Math. Soc. **53** (1943), 427–439, `doi:10.1090/s0002-9947-1943-0007929-6`.
* M. Kesseböhmer and B. O. Stratmann, *Fractal analysis for sets of non-differentiability of
  Minkowski's question mark function*, J. Number Theory **128** (2008), 2663–2686,
  `doi:10.1016/j.jnt.2007.12.010`.
-/

public section

open Filter GenContFract Set Topology

namespace PaperLib.Real

open _root_.Real

/-! ### Private Arithmetic, List, and Alternating-Series Helpers -/

private lemma sum_map_range (f : ℕ → ℕ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Finset.sum_range_succ, ih]

private lemma sum_take_map_range (a : ℕ → ℕ) {n k : ℕ} (hk : k ≤ n) :
    (((List.range n).map fun i ↦ a (i + 1)).take k).sum =
      ∑ i ∈ Finset.range k, a (i + 1) := by
  have htake : (List.range n).take k = List.range k := by
    apply List.ext_getElem <;> simp [Nat.min_eq_left hk]
  rw [← List.map_take, htake, sum_map_range]

private lemma sum_range_pos_of_ne_zero {a : ℕ → ℕ} {k : ℕ} (hk : a (k + 1) ≠ 0) :
    1 ≤ ∑ i ∈ Finset.range (k + 1), a (i + 1) := by
  have hk1 : 1 ≤ a (k + 1) := Nat.one_le_iff_ne_zero.mpr hk
  have hle : a (k + 1) ≤ ∑ i ∈ Finset.range (k + 1), a (i + 1) :=
    Finset.single_le_sum (f := fun i ↦ a (i + 1)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))
  omega

private lemma alt_finset_sum_nonneg :
    ∀ m : ℕ, ∀ d : ℕ → ℝ, (∀ k, 0 ≤ d k) → (∀ k, d (k + 1) ≤ d k) →
      0 ≤ ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * d j
  | 0, _, _, _ => by simp
  | 1, d, hd0, _ => by simpa using hd0 0
  | k + 2, d, hd0, hd_anti => by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hsub : 0 ≤ d 0 - d 1 := sub_nonneg.mpr (hd_anti 0)
    have hih := alt_finset_sum_nonneg k (fun j ↦ d (j + 2)) (fun j ↦ hd0 (j + 2))
      (fun j ↦ hd_anti (j + 2))
    have hshift : (∑ j ∈ Finset.range k, (-1 : ℝ) ^ (j + 1 + 1) * d (j + 1 + 1)) =
        ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * d (j + 2) := Finset.sum_congr rfl fun j _ ↦ by
      rw [show j + 1 + 1 = j + 2 by omega, pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
    rw [hshift, pow_zero, one_mul, pow_one, neg_one_mul]; linarith

private lemma alt_finset_sum_le {d : ℕ → ℝ} (hd0 : ∀ k, 0 ≤ d k) (hd_anti : ∀ k, d (k + 1) ≤ d k)
    (m : ℕ) : ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * d j ≤ d 0 := by
  cases m with
  | zero => simpa using hd0 0
  | succ k =>
    rw [Finset.sum_range_succ']
    have hneg : (∑ j ∈ Finset.range k, (-1 : ℝ) ^ (j + 1) * d (j + 1)) =
        - ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * d (j + 1) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ, mul_neg, mul_one, neg_mul]
    have hsub := alt_finset_sum_nonneg k (fun j ↦ d (j + 1)) (fun j ↦ hd0 (j + 1))
      (fun j ↦ hd_anti (j + 1))
    rw [hneg, pow_zero, one_mul]; linarith

private lemma abs_alt_finset_sum_le {d : ℕ → ℝ} (hd0 : ∀ k, 0 ≤ d k)
    (hd_anti : ∀ k, d (k + 1) ≤ d k) (m : ℕ) :
    |∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * d j| ≤ d 0 :=
  abs_le.mpr ⟨by linarith [alt_finset_sum_nonneg m d hd0 hd_anti, hd0 0],
    alt_finset_sum_le hd0 hd_anti m⟩

private lemma alt_tsum_nonneg {d : ℕ → ℝ} (hd0 : ∀ k, 0 ≤ d k) (hd_anti : ∀ k, d (k + 1) ≤ d k)
    (hs : Summable fun j ↦ (-1 : ℝ) ^ j * d j) : 0 ≤ ∑' j, (-1 : ℝ) ^ j * d j :=
  ge_of_tendsto hs.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun m ↦ alt_finset_sum_nonneg m d hd0 hd_anti)

private lemma alt_tsum_le {d : ℕ → ℝ} (hd0 : ∀ k, 0 ≤ d k) (hd_anti : ∀ k, d (k + 1) ≤ d k)
    (hs : Summable fun j ↦ (-1 : ℝ) ^ j * d j) : ∑' j, (-1 : ℝ) ^ j * d j ≤ d 0 :=
  le_of_tendsto hs.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun m ↦ alt_finset_sum_le hd0 hd_anti m)

private lemma alt_tsum_ge_zero_sub_one {d : ℕ → ℝ} (hd0 : ∀ k, 0 ≤ d k)
    (hd_anti : ∀ k, d (k + 1) ≤ d k) (hs : Summable fun j ↦ (-1 : ℝ) ^ j * d j) :
    d 0 - d 1 ≤ ∑' j, (-1 : ℝ) ^ j * d j := by
  have hs1 : Summable fun j ↦ (-1 : ℝ) ^ (j + 1) * d (j + 1) := (summable_nat_add_iff 1).mpr hs
  have hs2 : Summable fun j ↦ (-1 : ℝ) ^ j * d (j + 2) := by
    convert (summable_nat_add_iff 2).mpr hs using 1
    ext j; rw [pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
  rw [hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
  have htail := alt_tsum_nonneg (fun j ↦ hd0 (j + 2)) (fun j ↦ hd_anti (j + 2)) hs2
  have hshift : (∑' j, (-1 : ℝ) ^ (j + 1 + 1) * d (j + 1 + 1)) =
      ∑' j, (-1 : ℝ) ^ j * d (j + 2) := by
    congr 1; ext j
    rw [show j + 1 + 1 = j + 2 by omega, pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
  rw [hshift, pow_zero, one_mul, pow_one, neg_one_mul]; linarith

private lemma cfDigit_zero_of_prev_zero {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (k : ℕ)
    (h : cfDigit x (k + 1) = 0) : cfDigit x (k + 2) = 0 := by
  have hle : gaussMap^[k] x = 0 := by
    by_contra hne
    have hpos : 0 < gaussMap^[k] x := lt_of_le_of_ne (iterate_gaussMap_mem_Ico hx k).1 (Ne.symm hne)
    have h1 := (one_le_cfDigit_succ_iff hx k).mpr hpos
    omega
  rw [cfDigit_succ, Function.iterate_succ_apply', hle, gaussMap_zero, gaussDigit_zero]; rfl

private lemma eq_one_div_cfDigit_add_gaussMap {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    x = 1 / ((cfDigit x 1 : ℝ) + gaussMap x) := by
  have hrec := gaussBranch_gaussDigit_gaussMap x
  have hdig : (cfDigit x 1 : ℝ) = (gaussDigit x : ℝ) := by simpa using cfDigit_succ_cast_real hx 0
  rw [gaussBranch_eq_inv, ← one_div, ← hdig] at hrec; exact hrec.symm

/-! ### Denjoy–Salem Series and Minkowski's Question Mark Function -/

/-- The `k`-th term of the Denjoy–Salem alternating series for Minkowski's question mark
function associated with partial-quotient sequence `a : ℕ → ℕ`. Returns `0` when `a (k + 1) = 0`,
and `(-1)^k / 2^(∑ i ∈ Finset.range (k + 1), a (i + 1) - 1)` otherwise. -/
noncomputable def minkowskiTerm (a : ℕ → ℕ) (k : ℕ) : ℝ :=
  if a (k + 1) = 0 then 0
  else (-1 : ℝ) ^ k / (2 : ℝ) ^ (∑ i ∈ Finset.range (k + 1), a (i + 1) - 1)

/-- Definitional expansion of `PaperLib.Real.minkowskiTerm`. -/
theorem minkowskiTerm_def (a : ℕ → ℕ) (k : ℕ) :
    minkowskiTerm a k =
      if a (k + 1) = 0 then 0
      else (-1 : ℝ) ^ k / (2 : ℝ) ^ (∑ i ∈ Finset.range (k + 1), a (i + 1) - 1) := by
  rfl

@[simp, grind =]
theorem minkowskiTerm_of_eq_zero {a : ℕ → ℕ} {k : ℕ} (h : a (k + 1) = 0) :
    minkowskiTerm a k = 0 := by simp [minkowskiTerm_def, h]

@[simp, grind =]
theorem minkowskiTerm_of_ne_zero {a : ℕ → ℕ} {k : ℕ} (h : a (k + 1) ≠ 0) :
    minkowskiTerm a k =
      (-1 : ℝ) ^ k / (2 : ℝ) ^ (∑ i ∈ Finset.range (k + 1), a (i + 1) - 1) := by
  simp [minkowskiTerm_def, h]

@[grind =]
theorem minkowskiTerm_zero_fun (k : ℕ) : minkowskiTerm (fun _ ↦ 0) k = 0 := by simp

@[simp, grind =]
theorem minkowskiTerm_zero (a : ℕ → ℕ) :
    minkowskiTerm a 0 = if a 1 = 0 then 0 else 1 / (2 : ℝ) ^ (a 1 - 1) := by
  simp [minkowskiTerm_def]

private noncomputable def minkowskiMag (a : ℕ → ℕ) (k : ℕ) : ℝ :=
  if a (k + 1) = 0 then 0 else 1 / (2 : ℝ) ^ (∑ i ∈ Finset.range (k + 1), a (i + 1) - 1)

private lemma minkowskiTerm_eq_mul_mag (a : ℕ → ℕ) (k : ℕ) :
    minkowskiTerm a k = (-1 : ℝ) ^ k * minkowskiMag a k := by
  rw [minkowskiTerm_def, minkowskiMag]
  split_ifs
  · simp
  · rw [div_eq_mul_one_div]

private lemma minkowskiMag_nonneg (a : ℕ → ℕ) (k : ℕ) : 0 ≤ minkowskiMag a k := by
  rw [minkowskiMag]; split_ifs <;> positivity

private lemma minkowskiMag_antitone {a : ℕ → ℕ} (hzero : ∀ k, a (k + 1) = 0 → a (k + 2) = 0)
    (k : ℕ) : minkowskiMag a (k + 1) ≤ minkowskiMag a k := by
  rw [minkowskiMag, minkowskiMag]
  by_cases h2 : a (k + 2) = 0
  · simp only [h2, ↓reduceIte]; split_ifs <;> positivity
  · have h1 : a (k + 1) ≠ 0 := fun h ↦ h2 (hzero k h)
    simp only [h2, ↓reduceIte, h1]
    have hsum1 := sum_range_pos_of_ne_zero h1
    have hsum2 : ∑ i ∈ Finset.range (k + 1 + 1), a (i + 1) =
        ∑ i ∈ Finset.range (k + 1), a (i + 1) + a (k + 2) := Finset.sum_range_succ _ (k + 1)
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))

private lemma minkowskiMag_le_two_mul_sub {a : ℕ → ℕ}
    (hzero : ∀ k, a (k + 1) = 0 → a (k + 2) = 0) (k : ℕ) :
    minkowskiMag a k / 2 ≤ minkowskiMag a k - minkowskiMag a (k + 1) := by
  rw [minkowskiMag, minkowskiMag]
  by_cases h1 : a (k + 1) = 0
  · simp [h1, hzero k h1]
  · by_cases h2 : a (k + 2) = 0
    · simp only [h1, ↓reduceIte, h2, sub_zero]
      have hpos : 0 ≤ 1 / (2 : ℝ) ^ (∑ i ∈ Finset.range (k + 1), a (i + 1) - 1) := by positivity
      linarith
    · simp only [h1, ↓reduceIte, h2]
      have hsum1 := sum_range_pos_of_ne_zero h1
      have hsum2 : ∑ i ∈ Finset.range (k + 2), a (i + 1) =
          ∑ i ∈ Finset.range (k + 1), a (i + 1) + a (k + 2) := Finset.sum_range_succ _ (k + 1)
      have ha2 : 1 ≤ a (k + 2) := Nat.one_le_iff_ne_zero.mpr h2
      have hdiv : 1 / (2 : ℝ) ^ (∑ i ∈ Finset.range (k + 2), a (i + 1) - 1) ≤
          (1 / (2 : ℝ) ^ (∑ i ∈ Finset.range (k + 1), a (i + 1) - 1)) / 2 := by
        rw [div_div, ← pow_succ]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega))
      linarith

/-- Unconditional summability of `PaperLib.Real.minkowskiTerm a` for every sequence `a : ℕ → ℕ`. -/
theorem summable_minkowskiTerm (a : ℕ → ℕ) : Summable (minkowskiTerm a) := by
  refine Summable.of_norm ?_
  let f : ℕ → ℕ := fun k ↦ ∑ i ∈ Finset.range (k + 1), a (i + 1) - 1
  have hf_mono : ∀ ⦃j k : ℕ⦄, j < k → a (j + 1) ≠ 0 → a (k + 1) ≠ 0 → f j < f k :=
    fun j k hjk hj hk ↦ by
      have hsum_j := sum_range_pos_of_ne_zero hj
      have hle : ∑ i ∈ Finset.range (j + 1), a (i + 1) ≤ ∑ i ∈ Finset.range k, a (i + 1) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      have hsum_k := Finset.sum_range_succ (fun i ↦ a (i + 1)) k
      have hkpos : 1 ≤ a (k + 1) := Nat.one_le_iff_ne_zero.mpr hk
      dsimp only [f]; omega
  refine summable_of_sum_le (c := 2) (fun k ↦ norm_nonneg _) fun s ↦ ?_
  let s' : Finset ℕ := s.filter fun k ↦ a (k + 1) ≠ 0
  have hnorm : ∀ k, ‖minkowskiTerm a k‖ = if a (k + 1) ≠ 0 then ((1 : ℝ) / 2) ^ f k else 0 :=
    fun k ↦ by
      by_cases h : a (k + 1) = 0
      · simp [h]
      · simp only [minkowskiTerm_def, h, ↓reduceIte, ne_eq, not_false_eq_true, f]
        rw [_root_.Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_pos (by positivity), one_div, one_div, inv_pow]
  have hinj : Set.InjOn f s' := fun j hj k hk hfeq ↦ by
    have hjj := (Finset.mem_filter.mp hj).2
    have hkk := (Finset.mem_filter.mp hk).2
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact absurd hfeq (hf_mono hlt hjj hkk).ne
    · rfl
    · exact absurd hfeq.symm (hf_mono hgt hkk hjj).ne
  have hsum_eq : ∑ k ∈ s, ‖minkowskiTerm a k‖ = ∑ m ∈ s'.image f, ((1 : ℝ) / 2) ^ m := calc
    ∑ k ∈ s, ‖minkowskiTerm a k‖ = ∑ k ∈ s, (if a (k + 1) ≠ 0 then ((1 : ℝ) / 2) ^ f k else 0) :=
      Finset.sum_congr rfl fun k _ ↦ hnorm k
    _ = ∑ k ∈ s', ((1 : ℝ) / 2) ^ f k := (Finset.sum_filter _ _).symm
    _ = ∑ m ∈ s'.image f, ((1 : ℝ) / 2) ^ m := (Finset.sum_image fun _ hx _ hy ↦ hinj hx hy).symm
  rw [hsum_eq]
  exact (summable_geometric_two.sum_le_tsum (s'.image f) fun _ _ ↦ by positivity).trans_eq
    tsum_geometric_two

/-- The Denjoy–Salem alternating series `∑' k, PaperLib.Real.minkowskiTerm a k` associated with
partial-quotient sequence `a : ℕ → ℕ`. -/
noncomputable def minkowskiSeries (a : ℕ → ℕ) : ℝ := ∑' k : ℕ, minkowskiTerm a k

/-- Definitional expansion of `PaperLib.Real.minkowskiSeries`. -/
theorem minkowskiSeries_def (a : ℕ → ℕ) : minkowskiSeries a = ∑' k : ℕ, minkowskiTerm a k := by rfl

@[simp, grind =]
theorem minkowskiSeries_zero : minkowskiSeries (fun _ ↦ 0) = 0 := by simp [minkowskiSeries_def]

/-- **Minkowski's question mark function** `?(x)` on `ℝ`, defined by integer translation
equivariance `?(x) = ⌊x⌋ + minkowskiSeries (cfDigit (Int.fract x))`. -/
noncomputable def minkowskiQuestion (x : ℝ) : ℝ :=
  (⌊x⌋ : ℝ) + minkowskiSeries (cfDigit (Int.fract x))

/-- Definitional formula for `PaperLib.Real.minkowskiQuestion`. -/
theorem minkowskiQuestion_def (x : ℝ) :
    minkowskiQuestion x = (⌊x⌋ : ℝ) + minkowskiSeries (cfDigit (Int.fract x)) := by rfl

/-- Integer translation equivariance `?(x + m) = ?(x) + m` for all `x : ℝ` and `m : ℤ`. -/
theorem minkowskiQuestion_add_intCast (x : ℝ) (m : ℤ) :
    minkowskiQuestion (x + m) = minkowskiQuestion x + m := by
  rw [minkowskiQuestion_def, minkowskiQuestion_def, Int.floor_add_intCast,
    Int.fract_add_intCast, Int.cast_add]; ring

/-- Splitting into integer floor and fractional part: `?(x) = ⌊x⌋ + ?(Int.fract x)`. -/
theorem minkowskiQuestion_eq_floor_add_minkowskiQuestion_fract (x : ℝ) :
    minkowskiQuestion x = (⌊x⌋ : ℝ) + minkowskiQuestion (Int.fract x) := by
  rw [minkowskiQuestion_def, minkowskiQuestion_def, Int.floor_fract, Int.fract_fract,
    Int.cast_zero, zero_add]

/-- On `[0, 1)`, `?(x)` coincides with the Denjoy–Salem series `minkowskiSeries (cfDigit x)`. -/
theorem minkowskiQuestion_of_mem_Ico {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    minkowskiQuestion x = minkowskiSeries (cfDigit x) := by
  rw [minkowskiQuestion_def, Int.floor_eq_zero_iff.mpr hx, Int.fract_eq_self.mpr hx,
    Int.cast_zero, zero_add]

private lemma iterate_gaussMap_zero (k : ℕ) : gaussMap^[k] (0 : ℝ) = 0 := by
  induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, gaussMap_zero]

@[simp, grind =]
theorem minkowskiQuestion_zero : minkowskiQuestion 0 = 0 := by
  rw [minkowskiQuestion_of_mem_Ico (by norm_num)]
  have h0 : cfDigit (0 : ℝ) = fun _ ↦ 0 := by
    ext k; cases k with | zero => simp | succ k => simp [cfDigit_succ, iterate_gaussMap_zero]
  simp [h0]

@[simp, grind =]
theorem minkowskiQuestion_intCast (m : ℤ) : minkowskiQuestion (m : ℝ) = m := by
  simpa using minkowskiQuestion_add_intCast 0 m

@[simp, grind =]
theorem minkowskiQuestion_natCast (n : ℕ) : minkowskiQuestion (n : ℝ) = n := by
  simpa using minkowskiQuestion_intCast (n : ℤ)

@[simp, grind =]
theorem minkowskiQuestion_one : minkowskiQuestion 1 = 1 := by
  simpa using minkowskiQuestion_natCast 1

/-! ### Alternating-Tail Bounds and Continued-Fraction Series Formulas -/

private lemma minkowskiSeries_sub_sum_eq (a : ℕ → ℕ) (n : ℕ) :
    minkowskiSeries a - ∑ k ∈ Finset.range n, minkowskiTerm a k =
      (-1 : ℝ) ^ n * ∑' j : ℕ, (-1 : ℝ) ^ j * minkowskiMag a (n + j) := by
  have hs := summable_minkowskiTerm a
  rw [minkowskiSeries_def, ← hs.sum_add_tsum_nat_add n, add_sub_cancel_left]
  have hterm : (fun j ↦ minkowskiTerm a (j + n)) =
      fun j ↦ (-1 : ℝ) ^ n * ((-1 : ℝ) ^ j * minkowskiMag a (n + j)) := by
    ext j; rw [minkowskiTerm_eq_mul_mag, add_comm j n, pow_add, mul_assoc]
  rw [hterm, tsum_mul_left]

private lemma minkowskiSeries_tail_bounds {a : ℕ → ℕ}
    (hzero : ∀ k, a (k + 1) = 0 → a (k + 2) = 0) (n : ℕ) :
    0 ≤ ∑' j : ℕ, (-1 : ℝ) ^ j * minkowskiMag a (n + j) ∧
      minkowskiMag a n / 2 ≤ ∑' j : ℕ, (-1 : ℝ) ^ j * minkowskiMag a (n + j) ∧
      ∑' j : ℕ, (-1 : ℝ) ^ j * minkowskiMag a (n + j) ≤ minkowskiMag a n := by
  have hs : Summable fun j ↦ (-1 : ℝ) ^ j * minkowskiMag a (n + j) := by
    convert ((summable_nat_add_iff n).mpr (summable_minkowskiTerm a)).mul_left ((-1 : ℝ) ^ n)
      using 1
    ext j
    rw [minkowskiTerm_eq_mul_mag, add_comm j n, pow_add, ← mul_assoc, ← mul_assoc, ← pow_add,
      ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  exact ⟨alt_tsum_nonneg (fun j ↦ minkowskiMag_nonneg a (n + j))
      (fun j ↦ minkowskiMag_antitone hzero (n + j)) hs,
    (minkowskiMag_le_two_mul_sub hzero n).trans (alt_tsum_ge_zero_sub_one
      (fun j ↦ minkowskiMag_nonneg a (n + j)) (fun j ↦ minkowskiMag_antitone hzero (n + j)) hs),
    alt_tsum_le (fun j ↦ minkowskiMag_nonneg a (n + j))
      (fun j ↦ minkowskiMag_antitone hzero (n + j)) hs⟩

private lemma minkowskiQuestion_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < minkowskiQuestion x := by
  have hxIco : x ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hx
  rw [minkowskiQuestion_of_mem_Ico hxIco]
  have hzero := cfDigit_zero_of_prev_zero hxIco
  have h1 : 1 ≤ cfDigit x 1 := (one_le_cfDigit_succ_iff hxIco 0).mpr hx.1
  have hmag_pos : 0 < minkowskiMag (cfDigit x) 0 := by
    rw [minkowskiMag]; simp only [zero_add, show cfDigit x 1 ≠ 0 by omega, ↓reduceIte]; positivity
  have hsub := minkowskiSeries_sub_sum_eq (cfDigit x) 0
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, one_mul, zero_add] at hsub
  have hlo := (minkowskiSeries_tail_bounds hzero 0).2.1
  simp only [zero_add] at hlo
  rw [← hsub] at hlo; linarith

private lemma minkowskiQuestion_nonneg_of_mem_Ico {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    0 ≤ minkowskiQuestion x := by
  rcases eq_or_lt_of_le hx.1 with h0 | hpos
  · rw [← h0, minkowskiQuestion_zero]
  · exact (minkowskiQuestion_pos_of_mem_Ioo ⟨hpos, hx.2⟩).le

private lemma minkowskiQuestion_lt_one_of_mem_Ico {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    minkowskiQuestion x < 1 := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp
  · have hzero := cfDigit_zero_of_prev_zero hx
    have h1 : 1 ≤ cfDigit x 1 := (one_le_cfDigit_succ_iff hx 0).mpr hx_pos
    rw [minkowskiQuestion_of_mem_Ico hx]
    by_cases ha1 : cfDigit x 1 = 1
    · have hgd : gaussDigit x = 1 := by
        have h := cfDigit_succ_cast_int hx 0
        rw [Function.iterate_zero_apply, zero_add, ha1] at h
        exact_mod_cast h.symm
      have hgm_pos : 0 < gaussMap x := by
        rw [gaussMap_eq_fract_inv, Int.fract, ← gaussDigit_eq_floor_inv, hgd]
        linarith [(one_lt_inv₀ hx_pos).mpr hx.2]
      have h2 : 1 ≤ cfDigit x 2 := (one_le_cfDigit_succ_iff hx 1).mpr hgm_pos
      have hmag1_pos : 0 < minkowskiMag (cfDigit x) 1 := by
        rw [minkowskiMag]; simp only [show cfDigit x 2 ≠ 0 by omega, ↓reduceIte]; positivity
      have hterm0 : minkowskiTerm (cfDigit x) 0 = 1 := by
        rw [minkowskiTerm_zero, ha1]; norm_num
      have hsub := minkowskiSeries_sub_sum_eq (cfDigit x) 1
      rw [Finset.range_one, Finset.sum_singleton, hterm0, pow_one, neg_one_mul] at hsub
      have hlo := (minkowskiSeries_tail_bounds hzero 1).2.1
      linarith
    · have ha1_ge : 2 ≤ cfDigit x 1 := by omega
      have hsub := minkowskiSeries_sub_sum_eq (cfDigit x) 0
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, one_mul, zero_add] at hsub
      have hmag0_le : minkowskiMag (cfDigit x) 0 ≤ 1 / 2 := by
        have hne : cfDigit x 1 ≠ 0 := by omega
        rw [minkowskiMag]
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, hne, ↓reduceIte]
        have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (cfDigit x 1 - 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        exact one_div_le_one_div_of_le (by norm_num) (by simpa using hpow)
      have hhi := (minkowskiSeries_tail_bounds hzero 0).2.2
      simp only [zero_add] at hhi
      rw [← hsub] at hhi; linarith

private noncomputable def altListSum (l : List ℕ) : ℝ :=
  ∑ k ∈ Finset.range l.length, (-1 : ℝ) ^ k / (2 : ℝ) ^ ((l.take (k + 1)).sum - 1)

private lemma altListSum_append_collapse (p : List ℕ) {c : ℕ} (hc : 1 ≤ c) :
    altListSum (p ++ [c, 1]) = altListSum (p ++ [c + 1]) := by
  let n := p.length
  rw [altListSum, altListSum, show (p ++ [c, 1]).length = n + 2 by simp [n],
    show (p ++ [c + 1]).length = n + 1 by simp [n], Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ]
  have hpre : ∑ k ∈ Finset.range n,
      (-1 : ℝ) ^ k / (2 : ℝ) ^ (((p ++ [c, 1]).take (k + 1)).sum - 1) =
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / (2 : ℝ) ^ (((p ++ [c + 1]).take (k + 1)).sum - 1) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk_le : k + 1 ≤ p.length := Finset.mem_range.mp hk
      rw [List.take_append_of_le_length hk_le, List.take_append_of_le_length hk_le]
  have ht1 : (p ++ [c, 1]).take (n + 1) = p ++ [c] := by
    have hsplit : p ++ [c, 1] = (p ++ [c]) ++ [1] := by simp
    rw [hsplit]; exact List.take_left' (by simp [n])
  rw [hpre, ht1, List.take_of_length_le (by simp [n]), List.take_of_length_le (by simp [n])]
  simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]
  set E : ℕ := p.sum + c - 1
  have hE2 : p.sum + (c + 1) - 1 = E + 1 := by omega
  rw [hE2, pow_succ (-1 : ℝ) n, pow_succ (2 : ℝ) E]
  have h2E : (2 : ℝ) ^ E ≠ 0 := by positivity
  field_simp [h2E]; ring

private lemma minkowskiQuestion_finEvalList_of_two_le_getLast {l : List ℕ} (hne : l ≠ [])
    (hl : ∀ b ∈ l, 1 ≤ b) (hlast : 2 ≤ l.getLast hne) :
    minkowskiQuestion (finEvalList 0 l) = altListSum l := by
  let a : ℕ → ℕ := fun i ↦ if i = 0 then 0 else if h : i - 1 < l.length then l[i - 1] else 1
  have ha : ∀ j, 1 ≤ j → j ≤ l.length → 1 ≤ a j := fun j hj1 hj2 ↦ by
    have hlt : j - 1 < l.length := by omega
    simp only [a, show j ≠ 0 by omega, ↓reduceIte, hlt, dite_true]
    exact hl _ (List.getElem_mem hlt)
  have ha_last : 2 ≤ a l.length := by
    have hlt : l.length - 1 < l.length := Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
    simp only [a, show l.length ≠ 0 by omega, ↓reduceIte, hlt, dite_true]
    rwa [← List.getLast_eq_getElem hne]
  have hmap_eq : (List.range l.length).map (fun i ↦ a (i + 1)) = l := by
    apply List.ext_getElem (by simp)
    intro i hi1 _; have hi : i < l.length := by simpa using hi1
    simp [a, hi]
  have heval : finEvalList 0 l = cylinderParamEval a l.length 0 := by
    rw [cylinderParamEval_eq_foldr ha le_rfl, finEvalList_def, Int.cast_zero, zero_add,
      finEvalTail_eq_foldr]
    conv_lhs => rw [← hmap_eq, List.map_map]
    rfl
  have hmem : finEvalList 0 l ∈ Ico (0 : ℝ) 1 := by
    rw [heval]
    have hcyl : cylinderParamEval a l.length 0 ∈ cylinder a l.length := by
      rw [cylinder_eq_image ha]
      exact ⟨0, by norm_num, rfl⟩
    have hsub : cylinder a l.length ⊆ Ico (0 : ℝ) 1 := by
      rw [cylinder_subset_Ico_zero_one_iff ha]
      by_cases hn1 : l.length = 1
      · right; simpa [hn1] using ha_last
      · exact Or.inl hn1
    exact hsub hcyl
  obtain ⟨hgm, hdig⟩ := cfDigit_eq_of_cylinderParamEval ha le_rfl zero_lt_one
    (Or.inr (Or.inr ha_last))
  rw [← heval] at hgm hdig
  rw [minkowskiQuestion_of_mem_Ico hmem, minkowskiSeries_def,
    tsum_eq_sum (s := Finset.range l.length)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < l.length := Finset.mem_range.mp hk
    have hdig_k : cfDigit (finEvalList 0 l) (k + 1) = l[k] := by
      rw [hdig (k + 1) (by omega) (by omega)]; simp [a, hk_lt]
    have hne0 : cfDigit (finEvalList 0 l) (k + 1) ≠ 0 := by
      rw [hdig_k]; exact Nat.ne_of_gt (hl _ (List.getElem_mem hk_lt))
    have hsum_dig : ∑ i ∈ Finset.range (k + 1), cfDigit (finEvalList 0 l) (i + 1) =
        ∑ i ∈ Finset.range (k + 1), a (i + 1) :=
      Finset.sum_congr rfl fun i hi ↦ hdig (i + 1) (by omega)
        (Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.succ_le_of_lt hk_lt))
    have htake := sum_take_map_range a (n := l.length) (k := k + 1) (by omega)
    rw [hmap_eq] at htake
    rw [minkowskiTerm_of_ne_zero hne0, hsum_dig, htake]
  · intro k hk
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (by simpa [Finset.mem_range] using hk : l.length ≤ k)
    have hgm_k : gaussMap^[k] (finEvalList 0 l) = 0 := by
      rw [hm, add_comm, Function.iterate_add_apply, hgm]
      exact iterate_gaussMap_zero m
    rw [minkowskiTerm_of_eq_zero]; rw [cfDigit_succ, hgm_k, gaussDigit_zero]; rfl

private lemma minkowskiQuestion_finEvalList_aux :
    ∀ n : ℕ, ∀ l : List ℕ, l.length = n → (∀ b ∈ l, 1 ≤ b) →
      minkowskiQuestion (finEvalList 0 l) = altListSum l := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hlen hl
    rcases l with _ | ⟨b, _ | ⟨c, rest'⟩⟩
    · simp [altListSum]
    · by_cases hb1 : b = 1
      · subst hb1; simp [altListSum, finEvalList_cons]
      · exact minkowskiQuestion_finEvalList_of_two_le_getLast (List.cons_ne_nil b []) hl
          (by have := hl b List.mem_cons_self; simpa using (by omega : 2 ≤ b))
    · let l := b :: c :: rest'
      have hl_def : l = b :: c :: rest' := rfl
      have hne : l ≠ [] := List.cons_ne_nil b (c :: rest')
      by_cases hlast : 2 ≤ l.getLast hne
      · exact minkowskiQuestion_finEvalList_of_two_le_getLast hne hl hlast
      · have hlast1 : l.getLast hne = 1 := by have := hl _ (List.getLast_mem hne); omega
        have hdl_ne : l.dropLast ≠ [] := fun h ↦ by
          have := congrArg List.length h; simp [l] at this
        let p := l.dropLast.dropLast
        let d := l.dropLast.getLast hdl_ne
        have hl_eq : l = p ++ [d, 1] := by
          have h1 := (List.dropLast_concat_getLast hne).symm
          rwa [hlast1, ← List.dropLast_concat_getLast hdl_ne, List.append_assoc] at h1
        have hd1 : 1 ≤ d := hl d (hl_def ▸ hl_eq ▸ by simp)
        have hl'_len : (p ++ [d + 1]).length < n := by
          have hlen_l : l.length = p.length + 2 := by rw [hl_eq]; simp
          rw [← hlen, ← hl_def, hlen_l]; simp
        have hl'_pos : ∀ x ∈ p ++ [d + 1], 1 ≤ x := fun x hx ↦ by
          rcases List.mem_append.mp hx with hxp | hxd
          · exact hl x (hl_def ▸ hl_eq ▸ List.mem_append_left _ hxp)
          · rw [List.mem_singleton.mp hxd]; omega
        change minkowskiQuestion (finEvalList 0 l) = altListSum l
        rw [hl_eq, finEvalList_append_collapse 0 p d, altListSum_append_collapse p hd1]
        exact ih (p ++ [d + 1]).length hl'_len (p ++ [d + 1]) rfl hl'_pos

/-- Exact finite Denjoy–Salem sum for any finite simple continued fraction `finEvalList 0 l`
with entries `≥ 1` (including `[]`, `[1]`, and non-canonical tails ending in `1`). -/
theorem minkowskiQuestion_finEvalList {l : List ℕ} (hl : ∀ b ∈ l, 1 ≤ b) :
    minkowskiQuestion (finEvalList 0 l) =
      ∑ k ∈ Finset.range l.length, (-1 : ℝ) ^ k / (2 : ℝ) ^ ((l.take (k + 1)).sum - 1) :=
  minkowskiQuestion_finEvalList_aux l.length l rfl hl

/-- `?(1 / 2) = 1 / 2`. -/
theorem minkowskiQuestion_half : minkowskiQuestion (1 / 2) = 1 / 2 := by
  have h := minkowskiQuestion_finEvalList (l := [2]) (by simp)
  norm_num [finEvalList_cons, finEvalList_nil] at h; exact h

/-- `?(1 / 3) = 1 / 4`. -/
theorem minkowskiQuestion_one_third : minkowskiQuestion (1 / 3) = 1 / 4 := by
  have h := minkowskiQuestion_finEvalList (l := [3]) (by simp)
  norm_num [finEvalList_cons, finEvalList_nil] at h; exact h

/-- `?(2 / 3) = 3 / 4`. -/
theorem minkowskiQuestion_two_thirds : minkowskiQuestion (2 / 3) = 3 / 4 := by
  have h := minkowskiQuestion_finEvalList (l := [1, 2]) (by simp)
  rw [List.length_cons, List.length_singleton, Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num [finEvalList_cons, finEvalList_nil] at h; exact h

/-- Exact Denjoy–Salem series for an infinite regular continued fraction `infEvalInt 0 a`
with `∀ i, 1 ≤ i → 1 ≤ a i`. -/
theorem minkowskiQuestion_infEvalInt {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    minkowskiQuestion (infEvalInt 0 a) =
      ∑' k : ℕ, (-1 : ℝ) ^ k / (2 : ℝ) ^ ((∑ i ∈ Finset.range (k + 1), a (i + 1)) - 1) := by
  have hmem : infEvalInt 0 a ∈ Ico (0 : ℝ) 1 :=
    ⟨(infEvalInt_zero_pos ha).le, infEvalInt_zero_lt_one ha⟩
  rw [minkowskiQuestion_of_mem_Ico hmem, minkowskiSeries_def]
  congr 1; ext k
  have hdig : ∀ i ∈ Finset.range (k + 1), cfDigit (infEvalInt 0 a) (i + 1) = a (i + 1) :=
    fun i _ ↦ cfDigit_infEvalInt_zero ha (Nat.succ_pos i)
  have hne : cfDigit (infEvalInt 0 a) (k + 1) ≠ 0 := by
    rw [cfDigit_infEvalInt_zero ha (Nat.succ_pos k)]
    exact Nat.ne_of_gt (ha (k + 1) (Nat.succ_pos k))
  rw [minkowskiTerm_of_ne_zero hne, Finset.sum_congr rfl hdig]

/-! ### Functional Equations and Reflection Symmetry -/

/-- Generalized Gauss-branch functional equation on `[0, 1]`: for `1 ≤ a` and `0 ≤ t ≤ 1`,
`?(1 / (a + t)) = (2 - ?(t)) / 2 ^ a`. -/
theorem minkowskiQuestion_one_div_natCast_add {a : ℕ} (ha : 1 ≤ a) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    minkowskiQuestion (1 / ((a : ℝ) + t)) = (2 - minkowskiQuestion t) / (2 : ℝ) ^ a := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · have hfin : 1 / ((a : ℝ) + 0) = finEvalList 0 [a] := by simp [finEvalList_cons]
    rw [hfin, minkowskiQuestion_finEvalList (fun b hb ↦ (List.mem_singleton.mp hb) ▸ ha),
      minkowskiQuestion_zero, sub_zero, List.length_singleton, Finset.range_one,
      Finset.sum_singleton, pow_zero]
    simp only [List.take_of_length_le (show [a].length ≤ 0 + 1 by simp), List.sum_singleton]
    have ha_pow : (2 : ℝ) ^ a = (2 : ℝ) ^ (a - 1) * 2 := by
      rw [← pow_succ, show a - 1 + 1 = a by omega]
    have h2 : (2 : ℝ) ^ (a - 1) ≠ 0 := by positivity
    rw [ha_pow]; field_simp [h2]
  · rcases eq_or_lt_of_le ht1 with rfl | ht_lt
    · have hfin : 1 / ((a : ℝ) + 1) = finEvalList 0 [a + 1] := by simp [finEvalList_cons]
      rw [hfin, minkowskiQuestion_finEvalList (fun b hb ↦ by rw [List.mem_singleton.mp hb]; omega),
        minkowskiQuestion_one, List.length_singleton, Finset.range_one, Finset.sum_singleton,
        pow_zero]
      simp only [List.take_of_length_le (show [a + 1].length ≤ 0 + 1 by simp), List.sum_singleton,
        Nat.add_sub_cancel]
      norm_num
    · let z : ℝ := 1 / ((a : ℝ) + t)
      have hz_eq : z = gaussBranch (a : ℝ) t := by dsimp only [z]; rw [gaussBranch_eq_inv, one_div]
      have hz_mem : z ∈ Ico (0 : ℝ) 1 := by
        have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
        exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩
      have hgd : gaussDigit z = (a : ℤ) := by
        rw [hz_eq, ← Int.cast_natCast a]; exact gaussDigit_gaussBranch (a : ℤ) ht0 ht_lt
      have hgm : gaussMap z = t := by
        rw [hz_eq, ← Int.cast_natCast a]; exact gaussMap_gaussBranch (a : ℤ) ht0 ht_lt
      have hdig1 : cfDigit z 1 = a := by
        rw [cfDigit_succ, Function.iterate_zero_apply, hgd, Int.toNat_natCast]
      have hdig_succ : ∀ m : ℕ, cfDigit z (m + 2) = cfDigit t (m + 1) := fun m ↦ by
        rw [← cfDigit_gaussMap, hgm]
      have hterm0 : minkowskiTerm (cfDigit z) 0 = 1 / (2 : ℝ) ^ (a - 1) := by
        rw [minkowskiTerm_zero, hdig1]; simp [show a ≠ 0 by omega]
      have hterm_succ : ∀ m : ℕ,
          minkowskiTerm (cfDigit z) (m + 1) = - (minkowskiTerm (cfDigit t) m / (2 : ℝ) ^ a) :=
        fun m ↦ by
          by_cases hm0 : cfDigit t (m + 1) = 0
          · rw [minkowskiTerm_of_eq_zero hm0, minkowskiTerm_of_eq_zero (by rw [hdig_succ, hm0])]
            simp
          · have hzm0 : cfDigit z (m + 2) ≠ 0 := by rw [hdig_succ]; exact hm0
            have hsum_z : ∑ i ∈ Finset.range (m + 2), cfDigit z (i + 1) =
                a + ∑ i ∈ Finset.range (m + 1), cfDigit t (i + 1) := by
              rw [Finset.sum_range_succ', hdig1, add_comm, add_right_inj]
              exact Finset.sum_congr rfl fun i _ ↦ hdig_succ i
            have hsum_t := sum_range_pos_of_ne_zero hm0
            rw [minkowskiTerm_of_ne_zero hzm0, minkowskiTerm_of_ne_zero hm0, hsum_z,
              show a + ∑ i ∈ Finset.range (m + 1), cfDigit t (i + 1) - 1 =
                (∑ i ∈ Finset.range (m + 1), cfDigit t (i + 1) - 1) + a by omega,
              pow_add (-1 : ℝ) m 1, pow_add (2 : ℝ) _ a, pow_one, mul_neg, mul_one,
              neg_div, div_div]
      rw [minkowskiQuestion_of_mem_Ico hz_mem, minkowskiQuestion_of_mem_Ico ⟨ht0, ht_lt⟩,
        minkowskiSeries_def, minkowskiSeries_def,
        (summable_minkowskiTerm (cfDigit z)).tsum_eq_zero_add, hterm0]
      have htsum_eq : (∑' m : ℕ, minkowskiTerm (cfDigit z) (m + 1)) =
          - ((∑' m : ℕ, minkowskiTerm (cfDigit t) m) / (2 : ℝ) ^ a) := by
        simp_rw [hterm_succ, tsum_neg, tsum_div_const]
      have ha_pow : (2 : ℝ) ^ a = (2 : ℝ) ^ (a - 1) * 2 := by
        rw [← pow_succ, show a - 1 + 1 = a by omega]
      have h2a : (2 : ℝ) ^ (a - 1) ≠ 0 := by positivity
      rw [htsum_eq, ha_pow]; field_simp [h2a]; ring

private lemma minkowskiQuestion_eq_one_div_sub {b : ℕ} (hb : 1 ≤ b) {y : ℝ}
    (hy1 : 1 / ((b : ℝ) + 1) ≤ y) (hy2 : y ≤ 1 / (b : ℝ)) :
    minkowskiQuestion y = (2 - minkowskiQuestion (y⁻¹ - (b : ℝ))) / (2 : ℝ) ^ b := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy1
  rw [one_div] at hy1 hy2
  have hlo : (b : ℝ) ≤ y⁻¹ := (le_inv_comm₀ hy_pos hb_pos).mp hy2
  have hhi : y⁻¹ ≤ (b : ℝ) + 1 := (inv_le_comm₀ (by positivity) hy_pos).mp hy1
  have hy_eq : y = 1 / ((b : ℝ) + (y⁻¹ - (b : ℝ))) := by rw [add_sub_cancel, one_div, inv_inv]
  conv_lhs => rw [hy_eq]
  exact minkowskiQuestion_one_div_natCast_add hb (by linarith) (by linarith)

/-- First Stern–Brocot functional equation on `[0, 1]`: `?(x / (x + 1)) = ?(x) / 2`. -/
theorem minkowskiQuestion_div_add_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    minkowskiQuestion (x / (x + 1)) = minkowskiQuestion x / 2 := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp [minkowskiQuestion_zero]
  · rcases eq_or_lt_of_le hx1 with rfl | hx_lt
    · norm_num [minkowskiQuestion_half, minkowskiQuestion_one]
    · have hx_mem : x ∈ Ico (0 : ℝ) 1 := ⟨hx0, hx_lt⟩
      let a := cfDigit x 1; let t := gaussMap x
      have ha1 : 1 ≤ a := (one_le_cfDigit_succ_iff hx_mem 0).mpr hx_pos
      have ht_mem : t ∈ Ico (0 : ℝ) 1 := gaussMap_mem_Ico x
      have hx_eq : x = 1 / ((a : ℝ) + t) := eq_one_div_cfDigit_add_gaussMap hx_mem
      have hdiv_eq : x / (x + 1) = 1 / (((a + 1 : ℕ) : ℝ) + t) := by
        have hxt : (a : ℝ) + t ≠ 0 := by
          have : (1 : ℝ) ≤ a := by exact_mod_cast ha1
          linarith [ht_mem.1]
        rw [hx_eq]; push_cast; field_simp [hxt]; ring
      rw [hdiv_eq, minkowskiQuestion_one_div_natCast_add (by omega) ht_mem.1 ht_mem.2.le,
        hx_eq, minkowskiQuestion_one_div_natCast_add ha1 ht_mem.1 ht_mem.2.le, pow_succ, div_div]

/-- Second Stern–Brocot functional equation on `[0, 1]`: `?(1 / (x + 1)) = 1 - ?(x) / 2`. -/
theorem minkowskiQuestion_inv_add_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    minkowskiQuestion (1 / (x + 1)) = 1 - minkowskiQuestion x / 2 := by
  have h := minkowskiQuestion_one_div_natCast_add (a := 1) le_rfl hx0 hx1
  rw [Nat.cast_one, pow_one, add_comm 1 x] at h; rw [h]; ring

/-- Global reflection symmetry `?(1 - x) = 1 - ?(x)` for all `x : ℝ`. -/
theorem minkowskiQuestion_one_sub (x : ℝ) :
    minkowskiQuestion (1 - x) = 1 - minkowskiQuestion x := by
  have hunit : ∀ t ∈ Ioo (0 : ℝ) 1, minkowskiQuestion (1 - t) = 1 - minkowskiQuestion t := by
    have hhalf : ∀ t ∈ Ioc (0 : ℝ) (1 / 2),
        minkowskiQuestion (1 - t) = 1 - minkowskiQuestion t := fun t ⟨ht0, ht1⟩ ↦ by
      let u : ℝ := t / (1 - t)
      have h1mt : 0 < 1 - t := by linarith
      have hu0 : 0 ≤ u := div_nonneg ht0.le h1mt.le
      have hu1 : u ≤ 1 := (div_le_one h1mt).mpr (by linarith)
      have ht_eq : t = u / (u + 1) := by dsimp only [u]; field_simp [h1mt.ne']; ring
      have h1mt_eq : 1 - t = 1 / (u + 1) := by dsimp only [u]; field_simp [h1mt.ne']; ring
      rw [h1mt_eq, minkowskiQuestion_inv_add_one hu0 hu1, ht_eq,
        minkowskiQuestion_div_add_one hu0 hu1]
    intro t ⟨ht0, ht1⟩
    rcases le_or_gt t (1 / 2) with hle | hgt
    · exact hhalf t ⟨ht0, hle⟩
    · have hs := hhalf (1 - t) ⟨by linarith, by linarith⟩
      rw [sub_sub_cancel] at hs; linarith
  let m : ℤ := ⌊x⌋; let t : ℝ := Int.fract x
  have hx_eq : x = t + (m : ℝ) := by dsimp only [m, t]; linarith [Int.floor_add_fract x]
  rcases eq_or_lt_of_le (Int.fract_nonneg x) with ht0 | ht_pos
  · have ht_zero : t = 0 := ht0.symm
    have h1mx : 1 - x = ((1 - m : ℤ) : ℝ) := by rw [hx_eq, ht_zero, zero_add]; push_cast; ring
    rw [h1mx, minkowskiQuestion_intCast, hx_eq, ht_zero, zero_add, minkowskiQuestion_intCast]
    push_cast; ring
  · have h1mx : 1 - x = (1 - t) + ((-m : ℤ) : ℝ) := by rw [hx_eq]; push_cast; ring
    rw [h1mx, minkowskiQuestion_add_intCast,
      hunit t ⟨ht_pos, Int.fract_lt_one x⟩, hx_eq, minkowskiQuestion_add_intCast]
    push_cast; ring

/-! ### Strict Monotonicity, Continuity, and Unit-Interval Equivalences -/

private lemma eq_of_cfDigit_eq {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1)
    (hdig : ∀ k, cfDigit x (k + 1) = cfDigit y (k + 1)) : x = y := by
  by_cases hall : ∀ n, 1 ≤ n → 1 ≤ cfDigit x n
  · have hally : ∀ n, 1 ≤ n → 1 ≤ cfDigit y n := fun n hn ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [← hdig k]; exact hall (k + 1) hn
    rw [eq_infEvalInt_of_one_le_cfDigit hx hall, eq_infEvalInt_of_one_le_cfDigit hy hally]
    congr 1; ext k; cases k with | zero => simp | succ k => exact hdig k
  · push Not at hall
    obtain ⟨n, hn1, hlt⟩ := hall
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    have hkx : cfDigit x (k + 1) = 0 := by omega
    have hky : cfDigit y (k + 1) = 0 := by rw [← hdig k]; exact hkx
    have hgx : gaussMap^[k] x = 0 := by
      by_contra hne
      have := (one_le_cfDigit_succ_iff hx k).mpr
        (lt_of_le_of_ne (iterate_gaussMap_mem_Ico hx k).1 (Ne.symm hne)); omega
    have hgy : gaussMap^[k] y = 0 := by
      by_contra hne
      have := (one_le_cfDigit_succ_iff hy k).mpr
        (lt_of_le_of_ne (iterate_gaussMap_mem_Ico hy k).1 (Ne.symm hne)); omega
    rw [eq_foldr_gaussBranch_cfDigit hx k, eq_foldr_gaussBranch_cfDigit hy k, hgx, hgy]
    exact congrArg (List.foldr gaussBranch 0)
      (List.map_congr_left fun i _ ↦ congrArg (Nat.cast : ℕ → ℝ) (hdig i))

private lemma minkowskiQuestion_lt_of_first_digit_ne {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) (hxy : x < y) (hne : cfDigit x 1 ≠ cfDigit y 1) :
    minkowskiQuestion x < minkowskiQuestion y := by
  have hxIco := Ioo_subset_Ico_self hx; have hyIco := Ioo_subset_Ico_self hy
  let a := cfDigit x 1; let b := cfDigit y 1
  let tx := gaussMap x; let ty := gaussMap y
  have ha1 : 1 ≤ a := (one_le_cfDigit_succ_iff hxIco 0).mpr hx.1
  have hb1 : 1 ≤ b := (one_le_cfDigit_succ_iff hyIco 0).mpr hy.1
  have htx := gaussMap_mem_Ico x; have hty := gaussMap_mem_Ico y
  have hx_eq := eq_one_div_cfDigit_add_gaussMap hxIco
  have hy_eq := eq_one_div_cfDigit_add_gaussMap hyIco
  have hax_pos : 0 < (a : ℝ) + tx := by linarith [(by exact_mod_cast ha1 : (1 : ℝ) ≤ a), htx.1]
  have hby_pos : 0 < (b : ℝ) + ty := by linarith [(by exact_mod_cast hb1 : (1 : ℝ) ≤ b), hty.1]
  have hba_lt : b < a := by
    have hden : (b : ℝ) + ty < (a : ℝ) + tx := by
      rw [hx_eq, hy_eq, one_div_lt_one_div hax_pos hby_pos] at hxy; exact hxy
    have hlt_nat : b < a + 1 := by exact_mod_cast (by linarith [hty.1, htx.2] : (b : ℝ) < a + 1)
    exact Nat.lt_of_le_of_ne (by omega) (Ne.symm hne)
  have hqx : minkowskiQuestion x ≤ 1 / (2 : ℝ) ^ (a - 1) := by
    rw [hx_eq, minkowskiQuestion_one_div_natCast_add ha1 htx.1 htx.2.le]
    have hqtx := minkowskiQuestion_nonneg_of_mem_Ico htx
    have h2a : (0 : ℝ) < (2 : ℝ) ^ (a - 1) := by positivity
    rw [show a = (a - 1) + 1 by omega, pow_succ (2 : ℝ) (a - 1)]
    calc (2 - minkowskiQuestion tx) / ((2 : ℝ) ^ (a - 1) * 2)
        ≤ 2 / ((2 : ℝ) ^ (a - 1) * 2) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / (2 : ℝ) ^ (a - 1) := by field_simp [h2a.ne']
  have hqy : 1 / (2 : ℝ) ^ b < minkowskiQuestion y := by
    rw [hy_eq, minkowskiQuestion_one_div_natCast_add hb1 hty.1 hty.2.le]
    exact div_lt_div_of_pos_right (by linarith [minkowskiQuestion_lt_one_of_mem_Ico hty])
      (by positivity)
  have hpow : 1 / (2 : ℝ) ^ (a - 1) ≤ 1 / (2 : ℝ) ^ b :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  linarith

private lemma strictMono_aux :
    ∀ m : ℕ, ∀ x y : ℝ, x ∈ Ioo (0 : ℝ) 1 → y ∈ Ioo (0 : ℝ) 1 → x < y →
      cfDigit x (m + 1) ≠ cfDigit y (m + 1) → minkowskiQuestion x < minkowskiQuestion y := by
  intro m; induction m with
  | zero => exact fun x y hx hy hxy hne ↦ minkowskiQuestion_lt_of_first_digit_ne hx hy hxy hne
  | succ m ih =>
    intro x y hx hy hxy hne
    by_cases h1 : cfDigit x 1 ≠ cfDigit y 1
    · exact minkowskiQuestion_lt_of_first_digit_ne hx hy hxy h1
    · push Not at h1
      have hxIco := Ioo_subset_Ico_self hx; have hyIco := Ioo_subset_Ico_self hy
      let a := cfDigit x 1; let tx := gaussMap x; let ty := gaussMap y
      have ha1 : 1 ≤ a := (one_le_cfDigit_succ_iff hxIco 0).mpr hx.1
      have htx := gaussMap_mem_Ico x; have hty := gaussMap_mem_Ico y
      have hx_eq := eq_one_div_cfDigit_add_gaussMap hxIco
      have hy_eq : y = 1 / ((a : ℝ) + ty) := by
        dsimp only [a, ty]; rw [h1]; exact eq_one_div_cfDigit_add_gaussMap hyIco
      have hax_pos : 0 < (a : ℝ) + tx := by linarith [(by exact_mod_cast ha1 : (1 : ℝ) ≤ a), htx.1]
      have hay_pos : 0 < (a : ℝ) + ty := by linarith [(by exact_mod_cast ha1 : (1 : ℝ) ≤ a), hty.1]
      have hty_lt_tx : ty < tx := by
        rw [hx_eq, hy_eq, one_div_lt_one_div hax_pos hay_pos] at hxy; linarith
      have hq_tail : minkowskiQuestion ty < minkowskiQuestion tx := by
        rcases eq_or_lt_of_le hty.1 with h0 | hty_pos
        · have hty0 : ty = 0 := h0.symm
          rw [hty0, minkowskiQuestion_zero]
          exact minkowskiQuestion_pos_of_mem_Ioo ⟨by linarith, htx.2⟩
        · exact ih ty tx ⟨hty_pos, hty.2⟩ ⟨by linarith, htx.2⟩ hty_lt_tx
            (by dsimp only [tx, ty]; rw [cfDigit_gaussMap, cfDigit_gaussMap]; exact hne.symm)
      rw [hx_eq, hy_eq, minkowskiQuestion_one_div_natCast_add ha1 htx.1 htx.2.le,
        minkowskiQuestion_one_div_natCast_add ha1 hty.1 hty.2.le]
      exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- Strict monotonicity of `PaperLib.Real.minkowskiQuestion` on all of `ℝ`. -/
theorem strictMono_minkowskiQuestion : StrictMono minkowskiQuestion := by
  intro x y hxy
  have hunit : ∀ u v : ℝ, u ∈ Ico (0 : ℝ) 1 → v ∈ Ico (0 : ℝ) 1 → u < v →
      minkowskiQuestion u < minkowskiQuestion v := fun u v hu hv huv ↦ by
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · rw [minkowskiQuestion_zero]; exact minkowskiQuestion_pos_of_mem_Ioo ⟨huv, hv.2⟩
    · have hne : ∃ m, cfDigit u (m + 1) ≠ cfDigit v (m + 1) := by
        by_contra h; push Not at h; exact huv.ne (eq_of_cfDigit_eq hu hv h)
      obtain ⟨m, hm⟩ := hne
      exact strictMono_aux m u v ⟨hu_pos, hu.2⟩ ⟨hu_pos.trans huv, hv.2⟩ huv hm
  rcases eq_or_lt_of_le (Int.floor_mono hxy.le) with hfl | hfl
  · rw [minkowskiQuestion_eq_floor_add_minkowskiQuestion_fract x,
      minkowskiQuestion_eq_floor_add_minkowskiQuestion_fract y, hfl]
    linarith [hunit (Int.fract x) (Int.fract y) ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
      ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩ (by rw [Int.fract, Int.fract, hfl]; linarith)]
  · have hfl1 : (⌊x⌋ : ℝ) + 1 ≤ (⌊y⌋ : ℝ) := by exact_mod_cast (by omega : ⌊x⌋ + 1 ≤ ⌊y⌋)
    have hqx_lt := minkowskiQuestion_lt_one_of_mem_Ico ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
    have hqy_nonneg := minkowskiQuestion_nonneg_of_mem_Ico ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
    rw [minkowskiQuestion_eq_floor_add_minkowskiQuestion_fract x,
      minkowskiQuestion_eq_floor_add_minkowskiQuestion_fract y]
    linarith

/-- Monotonicity of `PaperLib.Real.minkowskiQuestion` on all of `ℝ`. -/
theorem monotone_minkowskiQuestion : Monotone minkowskiQuestion :=
  strictMono_minkowskiQuestion.monotone

/-- `?(x) ∈ [0, 1]` if and only if `x ∈ [0, 1]`. -/
theorem minkowskiQuestion_mem_Icc_iff (x : ℝ) :
    minkowskiQuestion x ∈ Icc (0 : ℝ) 1 ↔ x ∈ Icc (0 : ℝ) 1 := by
  simp only [mem_Icc]
  nth_rw 1 [← minkowskiQuestion_zero]
  nth_rw 1 [← minkowskiQuestion_one]
  simp only [strictMono_minkowskiQuestion.le_iff_le]

/-- `?(x) ∈ (0, 1)` if and only if `x ∈ (0, 1)`. -/
theorem minkowskiQuestion_mem_Ioo_iff (x : ℝ) :
    minkowskiQuestion x ∈ Ioo (0 : ℝ) 1 ↔ x ∈ Ioo (0 : ℝ) 1 := by
  simp only [mem_Ioo]
  nth_rw 1 [← minkowskiQuestion_zero]
  nth_rw 1 [← minkowskiQuestion_one]
  simp only [strictMono_minkowskiQuestion.lt_iff_lt]

/-- `?(x) ∈ [0, 1)` if and only if `x ∈ [0, 1)`. -/
theorem minkowskiQuestion_mem_Ico_iff (x : ℝ) :
    minkowskiQuestion x ∈ Ico (0 : ℝ) 1 ↔ x ∈ Ico (0 : ℝ) 1 := by
  simp only [mem_Ico]
  nth_rw 1 [← minkowskiQuestion_zero]
  nth_rw 1 [← minkowskiQuestion_one]
  simp only [strictMono_minkowskiQuestion.le_iff_le, strictMono_minkowskiQuestion.lt_iff_lt]

private lemma cylinderParamEval_zero_eq_finEvalList {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    cylinderParamEval a n 0 = finEvalList 0 ((List.range n).map fun i ↦ a (i + 1)) := by
  rw [cylinderParamEval_eq_foldr ha le_rfl, finEvalList_def, Int.cast_zero, zero_add,
    finEvalTail_eq_foldr, List.map_map]; rfl

private lemma cylinderParamEval_one_eq_finEvalList {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    cylinderParamEval a n 1 = finEvalList 0 (((List.range n).map fun i ↦ a (i + 1)) ++ [1]) := by
  rw [cylinderParamEval_eq_foldr ha zero_le_one, finEvalList_def, Int.cast_zero, zero_add,
    List.map_append, List.map_singleton, Nat.cast_one, finEvalTail_append, finEvalTail_cons,
    finEvalTail_nil, gaussBranch_zero_right, inv_one, List.map_map]; rfl

private lemma minkowskiQuestion_cylinderRight_sub_cylinderLeft {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    minkowskiQuestion (cylinderRight a n) - minkowskiQuestion (cylinderLeft a n) =
      1 / (2 : ℝ) ^ (∑ i ∈ Finset.range n, a (i + 1)) := by
  let l : List ℕ := (List.range n).map fun i ↦ a (i + 1)
  have hl : ∀ b ∈ l, 1 ≤ b := fun b hb ↦ by
    rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
    exact ha (i + 1) (by omega) (by have := List.mem_range.mp hi; omega)
  have hl1 : ∀ b ∈ l ++ [1], 1 ≤ b := fun b hb ↦ by
    rcases List.mem_append.mp hb with h | h
    · exact hl b h
    · rw [List.mem_singleton.mp h]
  have h10 : minkowskiQuestion (cylinderParamEval a n 1) -
      minkowskiQuestion (cylinderParamEval a n 0) =
      (-1 : ℝ) ^ n / (2 : ℝ) ^ (∑ i ∈ Finset.range n, a (i + 1)) := by
    have hlen1 : (l ++ [1]).length = n + 1 := by simp [l]
    have hlen0 : l.length = n := by simp [l]
    rw [cylinderParamEval_one_eq_finEvalList ha, cylinderParamEval_zero_eq_finEvalList ha,
      minkowskiQuestion_finEvalList hl1, minkowskiQuestion_finEvalList hl, hlen1, hlen0,
      Finset.sum_range_succ]
    have hpre : ∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ k / (2 : ℝ) ^ (((l ++ [1]).take (k + 1)).sum - 1) =
        ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / (2 : ℝ) ^ ((l.take (k + 1)).sum - 1) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk_lt : k < n := Finset.mem_range.mp hk
        have hk_le : k + 1 ≤ l.length := by simp [l]; omega
        rw [List.take_append_of_le_length hk_le]
    have htake : (l ++ [1]).take (n + 1) = l ++ [1] :=
      List.take_of_length_le (by simp [l])
    rw [hpre, add_sub_cancel_left, htake, List.sum_append, List.sum_singleton,
      Nat.add_sub_cancel, sum_map_range (fun i ↦ a (i + 1)) n]
  rcases Nat.even_or_odd n with he | ho
  · rw [cylinderRight_def, cylinderLeft_def]; simp only [he, ↓reduceIte]
    rw [h10, he.neg_one_pow]
  · rw [cylinderRight_def, cylinderLeft_def]; simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte]
    rw [← neg_sub (minkowskiQuestion (cylinderParamEval a n 1))
      (minkowskiQuestion (cylinderParamEval a n 0)), h10, ho.neg_one_pow, neg_div, neg_neg]

private lemma tendsto_minkowskiQuestion_nhdsWithin_Ici_zero :
    Tendsto minkowskiQuestion (𝓝[≥] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun y hy0 hy_dist ↦ ?_⟩
  have hy_lt_inv : y < 1 / ((N : ℝ) + 1) := by
    rw [_root_.Real.dist_eq, sub_zero, abs_of_nonneg hy0] at hy_dist; exact hy_dist
  have hy_lt_one : y < 1 := hy_lt_inv.trans_le ((div_le_one (by positivity)).mpr (by linarith))
  rw [_root_.Real.dist_eq, sub_zero]
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · simp [hε]
  · have hyIco : y ∈ Ico (0 : ℝ) 1 := ⟨hy0, hy_lt_one⟩
    have hge : N + 1 ≤ cfDigit y 1 := by
      have hinv : (N : ℝ) + 1 < y⁻¹ := by
        rw [one_div] at hy_lt_inv
        exact (lt_inv_comm₀ hy_pos (by positivity)).mp hy_lt_inv
      have hfl : ((N + 1 : ℕ) : ℤ) ≤ gaussDigit y := by
        rw [gaussDigit_eq_floor_inv, Int.le_floor]; push_cast; exact hinv.le
      rw [cfDigit_succ, Function.iterate_zero_apply]; omega
    have hzero := cfDigit_zero_of_prev_zero hyIco
    have hsub := minkowskiSeries_sub_sum_eq (cfDigit y) 0
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, one_mul, zero_add] at hsub
    have hq_nonneg := (minkowskiQuestion_pos_of_mem_Ioo ⟨hy_pos, hy_lt_one⟩).le
    rw [minkowskiQuestion_of_mem_Ico hyIco] at hq_nonneg ⊢
    rw [abs_of_nonneg hq_nonneg]
    have hmag_le : minkowskiMag (cfDigit y) 0 ≤ (1 / 2 : ℝ) ^ N := by
      have hne : cfDigit y 1 ≠ 0 := by omega
      rw [minkowskiMag]
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, hne, ↓reduceIte]
      rw [one_div, one_div, inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have hhi := (minkowskiSeries_tail_bounds hzero 0).2.2
    simp only [zero_add] at hhi
    rw [← hsub] at hhi; linarith

private lemma tendsto_minkowskiQuestion_nhdsWithin_Iic_one :
    Tendsto minkowskiQuestion (𝓝[≤] 1) (𝓝 1) := by
  have hc : ContinuousAt (fun y : ℝ ↦ 1 - y) 1 :=
    (continuousAt_const (y := (1 : ℝ))).sub continuousAt_id
  have ht1 : Tendsto (fun y : ℝ ↦ 1 - y) (𝓝[≤] 1) (𝓝 0) := by
    have h := hc.continuousWithinAt (s := Iic 1)
    rw [ContinuousWithinAt, sub_self] at h
    exact h
  have h1m : Tendsto (fun y : ℝ ↦ 1 - y) (𝓝[≤] 1) (𝓝[≥] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht1, eventually_nhdsWithin_of_forall fun _ hy ↦ sub_nonneg.mpr hy⟩
  simpa [Function.comp_def, minkowskiQuestion_one_sub] using
    (tendsto_minkowskiQuestion_nhdsWithin_Ici_zero.comp h1m).const_sub (1 : ℝ)

private lemma continuousAt_minkowskiQuestion_zero : ContinuousAt minkowskiQuestion 0 := by
  have hright : ContinuousWithinAt minkowskiQuestion (Ici 0) 0 := by
    simpa [ContinuousWithinAt, minkowskiQuestion_zero] using
      tendsto_minkowskiQuestion_nhdsWithin_Ici_zero
  have hleft : ContinuousWithinAt minkowskiQuestion (Iic 0) 0 := by
    have hc : ContinuousAt (fun y : ℝ ↦ y + 1) 0 :=
      continuousAt_id.add (continuousAt_const (y := (1 : ℝ)))
    have ht1 : Tendsto (fun y : ℝ ↦ y + 1) (𝓝[≤] 0) (𝓝 1) := by
      have h := hc.continuousWithinAt (s := Iic 0)
      rw [ContinuousWithinAt, zero_add] at h
      exact h
    have hadd : Tendsto (fun y : ℝ ↦ y + 1) (𝓝[≤] 0) (𝓝[≤] 1) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht1,
        eventually_nhdsWithin_of_forall fun _ hy ↦ by simpa using add_le_add_right hy 1⟩
    have hcomp := (tendsto_minkowskiQuestion_nhdsWithin_Iic_one.comp hadd).sub_const (1 : ℝ)
    have heq : (fun y : ℝ ↦ minkowskiQuestion (y + 1) - 1) = minkowskiQuestion := by
      ext y; have := minkowskiQuestion_add_intCast y 1; norm_num at this; linarith
    rw [ContinuousWithinAt, minkowskiQuestion_zero]
    simpa [Function.comp_def, heq] using hcomp
  exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩

private lemma continuousWithinAt_of_one_div_sub {b : ℕ} (hb : 1 ≤ b) {s t : Set ℝ} {x v : ℝ}
    (hmem : {y : ℝ | 1 / ((b : ℝ) + 1) ≤ y ∧ y ≤ 1 / (b : ℝ)} ∈ 𝓝[s] x)
    (hu : Tendsto (fun y : ℝ ↦ y⁻¹ - (b : ℝ)) (𝓝[s] x) (𝓝[t] v))
    (hv : Tendsto minkowskiQuestion (𝓝[t] v) (𝓝 (minkowskiQuestion v)))
    (hval : (2 - minkowskiQuestion v) / (2 : ℝ) ^ b = minkowskiQuestion x) :
    ContinuousWithinAt minkowskiQuestion s x := by
  have hcomp : Tendsto (fun y : ℝ ↦ (2 - minkowskiQuestion (y⁻¹ - (b : ℝ))) / (2 : ℝ) ^ b)
      (𝓝[s] x) (𝓝 ((2 - minkowskiQuestion v) / (2 : ℝ) ^ b)) :=
    ((hv.comp hu).const_sub (2 : ℝ)).div_const ((2 : ℝ) ^ b)
  have hfeq : (fun y : ℝ ↦ (2 - minkowskiQuestion (y⁻¹ - (b : ℝ))) / (2 : ℝ) ^ b)
      =ᶠ[𝓝[s] x] minkowskiQuestion := by
    filter_upwards [hmem] with y hy
    exact (minkowskiQuestion_eq_one_div_sub hb hy.1 hy.2).symm
  rw [ContinuousWithinAt, ← hval]
  exact hcomp.congr' hfeq

private lemma continuousAt_minkowskiQuestion_of_iterate_eq_zero :
    ∀ k : ℕ, ∀ x : ℝ, x ∈ Ico (0 : ℝ) 1 → gaussMap^[k] x = 0 →
      ContinuousAt minkowskiQuestion x := by
  intro k; induction k with
  | zero => intro x _ hx0; rw [Function.iterate_zero_apply] at hx0; subst hx0
            exact continuousAt_minkowskiQuestion_zero
  | succ k ih =>
    intro x hx hiter
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · exact continuousAt_minkowskiQuestion_zero
    · let a := cfDigit x 1; let t := gaussMap x
      have ha1 : 1 ≤ a := (one_le_cfDigit_succ_iff hx 0).mpr hx_pos
      have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
      have ht_mem := gaussMap_mem_Ico x
      have hct := ih t ht_mem (by dsimp only [t]; rwa [← Function.iterate_succ_apply])
      have hx_eq := eq_one_div_cfDigit_add_gaussMap hx
      rcases eq_or_lt_of_le ht_mem.1 with ht0 | ht_pos
      · have hx_inv : x = 1 / (a : ℝ) := by
          have ht_zero : t = 0 := ht0.symm
          dsimp only [t] at ht_zero; rw [hx_eq, ht_zero, add_zero]
        have ha2 : 2 ≤ a := by
          by_contra hlt; have ha_eq1 : a = 1 := by omega
          rw [hx_inv, ha_eq1, Nat.cast_one, div_one] at hx; exact lt_irrefl 1 hx.2
        have hleft : ContinuousWithinAt minkowskiQuestion (Iic x) x := by
          have hlt : 1 / ((a : ℝ) + 1) < x := by
            rw [hx_inv]; exact one_div_lt_one_div_of_lt ha_pos (by linarith)
          have hmem : Ioc (1 / ((a : ℝ) + 1)) x ∈ 𝓝[≤] x := by
            rw [← Ioi_inter_Iic, inter_comm]; exact inter_mem_nhdsWithin (Iic x) (Ioi_mem_nhds hlt)
          have hu_cont : ContinuousAt (fun y : ℝ ↦ y⁻¹ - (a : ℝ)) x :=
            (continuousAt_inv₀ hx_pos.ne').sub (continuousAt_const (y := (a : ℝ)))
          have hu_tend : Tendsto (fun y : ℝ ↦ y⁻¹ - (a : ℝ)) (𝓝[≤] x) (𝓝 0) := by
            have hval : x⁻¹ - (a : ℝ) = 0 := by rw [hx_inv, one_div, inv_inv, sub_self]
            have h := hu_cont.continuousWithinAt (s := Iic x)
            rw [ContinuousWithinAt, hval] at h; exact h
          have hu : Tendsto (fun y : ℝ ↦ y⁻¹ - (a : ℝ)) (𝓝[≤] x) (𝓝[≥] 0) :=
            tendsto_nhdsWithin_iff.mpr ⟨hu_tend,
              by filter_upwards [hmem] with y hy
                 exact sub_nonneg.mpr ((le_inv_comm₀ (lt_trans (by positivity) hy.1) ha_pos).mp
                   (by simpa [hx_inv, one_div] using hy.2))⟩
          have hval : (2 - minkowskiQuestion 0) / (2 : ℝ) ^ a = minkowskiQuestion x := by
            have h0 := minkowskiQuestion_eq_one_div_sub ha1
              (one_div_le_one_div_of_le ha_pos (by linarith)) le_rfl
            rw [one_div, inv_inv, sub_self, ← one_div, ← hx_inv] at h0; exact h0.symm
          exact continuousWithinAt_of_one_div_sub ha1
            (mem_of_superset hmem fun _ hy ↦ ⟨hy.1.le, hx_inv ▸ hy.2⟩) hu
            (by simpa [minkowskiQuestion_zero] using tendsto_minkowskiQuestion_nhdsWithin_Ici_zero)
            hval
        have hright : ContinuousWithinAt minkowskiQuestion (Ici x) x := by
          have hm1_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hm1_eq : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by
            exact_mod_cast (by omega : a - 1 + 1 = a)
          have hlt : x < 1 / ((a - 1 : ℕ) : ℝ) := by
            rw [hx_inv]; exact one_div_lt_one_div_of_lt hm1_pos (by linarith)
          have hmem : Ico x (1 / ((a - 1 : ℕ) : ℝ)) ∈ 𝓝[≥] x :=
            inter_mem_nhdsWithin (Ici x) (Iio_mem_nhds hlt)
          have hu_cont : ContinuousAt (fun y : ℝ ↦ y⁻¹ - ((a - 1 : ℕ) : ℝ)) x :=
            (continuousAt_inv₀ hx_pos.ne').sub (continuousAt_const (y := ((a - 1 : ℕ) : ℝ)))
          have hu_tend : Tendsto (fun y : ℝ ↦ y⁻¹ - ((a - 1 : ℕ) : ℝ)) (𝓝[≥] x) (𝓝 1) := by
            have hval : x⁻¹ - ((a - 1 : ℕ) : ℝ) = 1 := by rw [hx_inv, one_div, inv_inv]; linarith
            have h := hu_cont.continuousWithinAt (s := Ici x)
            rw [ContinuousWithinAt, hval] at h; exact h
          have hu : Tendsto (fun y : ℝ ↦ y⁻¹ - ((a - 1 : ℕ) : ℝ)) (𝓝[≥] x) (𝓝[≤] 1) :=
            tendsto_nhdsWithin_iff.mpr ⟨hu_tend,
              by filter_upwards [hmem] with y hy
                 have hle : y⁻¹ ≤ (a : ℝ) := (inv_le_comm₀ ha_pos
                   (lt_of_lt_of_le hx_pos hy.1)).mp (by simpa [hx_inv, one_div] using hy.1)
                 change y⁻¹ - ((a - 1 : ℕ) : ℝ) ≤ 1; linarith [hm1_eq]⟩
          have hval : (2 - minkowskiQuestion 1) / (2 : ℝ) ^ (a - 1) = minkowskiQuestion x := by
            have h1 := minkowskiQuestion_eq_one_div_sub (b := a - 1) (by omega)
              (y := 1 / (a : ℝ)) (by rw [hm1_eq]) (one_div_le_one_div_of_le hm1_pos (by linarith))
            rw [one_div, inv_inv, show (a : ℝ) - ((a - 1 : ℕ) : ℝ) = 1 by linarith,
              ← one_div, ← hx_inv] at h1
            exact h1.symm
          exact continuousWithinAt_of_one_div_sub (by omega)
            (mem_of_superset hmem fun _ hy ↦ ⟨by rw [hm1_eq, ← hx_inv]; exact hy.1, hy.2.le⟩)
            hu (by simpa [minkowskiQuestion_one] using tendsto_minkowskiQuestion_nhdsWithin_Iic_one)
            hval
        exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
      · have hmem : Ioo (1 / ((a : ℝ) + 1)) (1 / (a : ℝ)) ∈ 𝓝 x := Ioo_mem_nhds
          (by rw [hx_eq]; exact one_div_lt_one_div_of_lt (by linarith) (by linarith [ht_mem.2]))
          (by rw [hx_eq]; exact one_div_lt_one_div_of_lt ha_pos (by linarith))
        have hu_cont : ContinuousAt (fun y : ℝ ↦ y⁻¹ - (a : ℝ)) x :=
          (continuousAt_inv₀ hx_pos.ne').sub (continuousAt_const (y := (a : ℝ)))
        have hval : x⁻¹ - (a : ℝ) = t := by rw [hx_eq, one_div, inv_inv, add_sub_cancel_left]
        have hu_tend : Tendsto (fun y : ℝ ↦ y⁻¹ - (a : ℝ)) (𝓝[univ] x) (𝓝[univ] t) := by
          rw [nhdsWithin_univ, nhdsWithin_univ, ← hval]; exact hu_cont
        have hv_tend : Tendsto minkowskiQuestion (𝓝[univ] t) (𝓝 (minkowskiQuestion t)) := by
          rw [nhdsWithin_univ]; exact hct
        have hq_val : (2 - minkowskiQuestion t) / (2 : ℝ) ^ a = minkowskiQuestion x := by
          have := minkowskiQuestion_eq_one_div_sub ha1 (y := x)
            (by rw [hx_eq]; exact one_div_le_one_div_of_le (by linarith) (by linarith [ht_mem.2]))
            (by rw [hx_eq]; exact one_div_le_one_div_of_le ha_pos (by linarith [ht_mem.1]))
          rw [← hval]; exact this.symm
        rw [← continuousWithinAt_univ]
        refine continuousWithinAt_of_one_div_sub ha1 ?_ hu_tend hv_tend hq_val
        rw [nhdsWithin_univ]
        exact mem_of_superset hmem fun _ hy ↦ ⟨hy.1.le, hy.2.le⟩

private lemma continuousAt_minkowskiQuestion_of_irrational {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hirr : Irrational x) : ContinuousAt minkowskiQuestion x := by
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  let a := cfDigit x
  have ha : ∀ k, 1 ≤ k → 1 ≤ a k := (irrational_iff_forall_one_le_cfDigit hx).mp hirr
  have ha_n : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j := fun j hj _ ↦ ha j hj
  have hmem : x ∈ openCylinder a n :=
    (mem_openCylinder_iff_of_irrational hx hirr ha_n).mpr fun _ _ _ ↦ rfl
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp ((isOpen_openCylinder a n).mem_nhds hmem)
  refine ⟨δ, hδ, fun {y} hy ↦ ?_⟩
  have hx_cl := openCylinder_subset_closedCylinder a n hmem
  have hy_cl := openCylinder_subset_closedCylinder a n (hsub hy)
  rw [closedCylinder_def, mem_Icc] at hx_cl hy_cl
  have hle_sum : n ≤ ∑ i ∈ Finset.range n, a (i + 1) := by
    calc n = ∑ _ ∈ Finset.range n, 1 := by simp
      _ ≤ ∑ i ∈ Finset.range n, a (i + 1) := Finset.sum_le_sum fun i _ ↦ ha (i + 1) (Nat.succ_pos i)
  have habs : |minkowskiQuestion y - minkowskiQuestion x| ≤
      minkowskiQuestion (cylinderRight a n) - minkowskiQuestion (cylinderLeft a n) := by
    have hy_le := monotone_minkowskiQuestion hy_cl.2
    have hx_ge := monotone_minkowskiQuestion hx_cl.1
    have hx_le := monotone_minkowskiQuestion hx_cl.2
    have hy_ge := monotone_minkowskiQuestion hy_cl.1
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hdiff := minkowskiQuestion_cylinderRight_sub_cylinderLeft ha_n
  have hpow : 1 / (2 : ℝ) ^ (∑ i ∈ Finset.range n, a (i + 1)) ≤ (1 / 2 : ℝ) ^ n := by
    rw [one_div, one_div, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hle_sum)
  rw [_root_.Real.dist_eq]
  exact (habs.trans_eq hdiff).trans_lt (hpow.trans_lt hn)

/-- Continuity of `PaperLib.Real.minkowskiQuestion` on all of `ℝ`. -/
theorem continuous_minkowskiQuestion : Continuous minkowskiQuestion := by
  rw [continuous_iff_continuousAt]
  have hunit : ∀ u ∈ Ico (0 : ℝ) 1, ContinuousAt minkowskiQuestion u := fun u hu ↦ by
    by_cases hirr : Irrational u
    · exact continuousAt_minkowskiQuestion_of_irrational hu hirr
    · have hex : ∃ n, 1 ≤ n ∧ cfDigit u n = 0 := by
        by_contra h; push Not at h
        exact hirr ((irrational_iff_forall_one_le_cfDigit hu).mpr
          fun n hn ↦ Nat.one_le_iff_ne_zero.mpr (h n hn))
      obtain ⟨n, hn1, hdig0⟩ := hex
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
      have hgm0 : gaussMap^[k] u = 0 := by
        by_contra hne
        have := (one_le_cfDigit_succ_iff hu k).mpr
          (lt_of_le_of_ne (iterate_gaussMap_mem_Ico hu k).1 (Ne.symm hne))
        omega
      exact continuousAt_minkowskiQuestion_of_iterate_eq_zero k u hu hgm0
  intro x; let m : ℤ := ⌊x⌋
  have hcont_fr : ContinuousAt minkowskiQuestion (x - (m : ℝ)) :=
    hunit (x - (m : ℝ)) ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hsub : ContinuousAt (fun y : ℝ ↦ y - (m : ℝ)) x :=
    continuousAt_id.sub (continuousAt_const (y := (m : ℝ)))
  have hcomp : ContinuousAt (fun y : ℝ ↦ minkowskiQuestion (y - (m : ℝ)) + (m : ℝ)) x :=
    (ContinuousAt.comp (f := fun y : ℝ ↦ y - (m : ℝ)) hcont_fr hsub).add
      (continuousAt_const (y := (m : ℝ)))
  have heq : (fun y : ℝ ↦ minkowskiQuestion (y - (m : ℝ)) + (m : ℝ)) = minkowskiQuestion := by
    ext y; simpa [sub_add_cancel] using (minkowskiQuestion_add_intCast (y - (m : ℝ)) m).symm
  rwa [heq] at hcomp

/-! ### Dyadic Rational Values -/

/-- Every finite simple continued fraction `finEvalList 0 l` (`l ≠ []`, `l ≠ [1]`, entries `≥ 1`)
evaluates under `minkowskiQuestion` to an odd-numerator dyadic rational `u / 2 ^ (l.sum - 1)` in
`(0, 1)`. -/
theorem exists_odd_mul_div_two_pow_minkowskiQuestion {l : List ℕ} (hne : l ≠ [])
    (hl : ∀ b ∈ l, 1 ≤ b) (hle : l ≠ [1]) :
    ∃ u : ℤ, Odd u ∧ 0 < u ∧ u < (2 : ℤ) ^ (l.sum - 1) ∧
      minkowskiQuestion (finEvalList 0 l) = (u : ℝ) / (2 : ℝ) ^ (l.sum - 1) := by
  have hsum_ge_two : 2 ≤ l.sum := by
    rcases l with _ | ⟨b, _ | ⟨c, rest'⟩⟩
    · exact absurd rfl hne
    · have hb1 := hl b List.mem_cons_self
      have hne1 : b ≠ 1 := fun h ↦ hle (by subst h; rfl)
      simp; omega
    · have hb1 := hl b List.mem_cons_self
      have hc1 := hl c (List.mem_cons_of_mem b List.mem_cons_self)
      simp; omega
  let M : ℕ := l.sum - 1; have hM : 1 ≤ M := by dsimp only [M]; omega
  let E : ℕ → ℕ := fun k ↦ (l.take (k + 1)).sum - 1
  let n := l.length; have hn : 1 ≤ n := List.length_pos_of_ne_nil hne
  let u : ℤ := ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (2 : ℤ) ^ (M - E k)
  have hE_le : ∀ k < n, E k ≤ M := fun k _ ↦ by
    have htake : (l.take (k + 1)).sum ≤ l.sum := by
      conv_rhs => rw [← List.take_append_drop (k + 1) l]
      rw [List.sum_append]; exact Nat.le_add_right _ _
    dsimp only [E, M]; omega
  have hE_lt : ∀ k < n - 1, E k < M := fun k hk ↦ by
    have htake : (l.take (k + 1)).sum + l[k + 1] ≤ l.sum := by
      have hle_take : (l.take (k + 2)).sum ≤ l.sum := by
        conv_rhs => rw [← List.take_append_drop (k + 2) l]
        rw [List.sum_append]; exact Nat.le_add_right _ _
      rwa [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
        List.sum_append, List.sum_singleton] at hle_take
    have hl_pos : 1 ≤ l[k + 1] := hl _ (List.getElem_mem (by omega))
    have htake1 : 1 ≤ (l.take (k + 1)).sum := by
      have hdrop := (List.take_append_drop 1 (l.take (k + 1))).symm
      have h1 : (l.take (k + 1)).take 1 = [l[0]] := by
        rw [List.take_take, Nat.min_eq_left (Nat.succ_pos k), List.take_one,
          List.head?_eq_getElem?]
        simp
      rw [hdrop, h1, List.sum_append, List.sum_singleton]
      exact le_trans (hl _ (List.getElem_mem hn)) (Nat.le_add_right _ _)
    dsimp only [E, M]; omega
  have hodd : Odd u := by
    dsimp only [u]; rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ]
    have heven : Even (∑ k ∈ Finset.range (n - 1), (-1 : ℤ) ^ k * (2 : ℤ) ^ (M - E k)) := by
      apply Finset.even_sum
      intro k hk
      have hlt := hE_lt k (Finset.mem_range.mp hk)
      rw [show M - E k = (M - E k - 1) + 1 by omega, pow_succ]
      exact (even_two.mul_left _).mul_left _
    have hE_last : E (n - 1) = M := by
      dsimp only [E, M, n]; rw [Nat.sub_add_cancel hn, List.take_length]
    refine heven.add_odd ?_
    rw [hE_last, Nat.sub_self, pow_zero, mul_one]; exact (odd_one.neg).pow
  have heval : minkowskiQuestion (finEvalList 0 l) = (u : ℝ) / (2 : ℝ) ^ M := by
    rw [minkowskiQuestion_finEvalList hl, show (u : ℝ) =
        ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * (2 : ℝ) ^ (M - E k) by dsimp only [u]; push_cast; rfl,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have h2M : (2 : ℝ) ^ M = (2 : ℝ) ^ (E k) * (2 : ℝ) ^ (M - E k) := by
      rw [← pow_add, Nat.add_sub_cancel' (hE_le k (Finset.mem_range.mp hk))]
    have h2E : (2 : ℝ) ^ (E k) ≠ 0 := by positivity
    have h2S : (2 : ℝ) ^ (M - E k) ≠ 0 := by positivity
    dsimp only [E] at h2M h2E h2S ⊢
    rw [h2M]; field_simp [h2E, h2S]
  have hfin_mem : finEvalList 0 l ∈ Ioo (0 : ℝ) 1 := by
    rcases l with _ | ⟨b, _ | ⟨c, rest'⟩⟩
    · exact absurd rfl hne
    · have hb2 : (2 : ℝ) ≤ b := by
        have := hl b List.mem_cons_self
        have hne1 : b ≠ 1 := fun h ↦ hle (by subst h; rfl)
        exact_mod_cast (by omega : 2 ≤ b)
      rw [finEvalList_cons, finEvalList_nil, Int.cast_zero, zero_add, Int.cast_natCast]
      exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩
    · have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hl b List.mem_cons_self
      have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hl c (List.mem_cons_of_mem b List.mem_cons_self)
      have hrest : 0 ≤ finEvalTail (rest'.map (Nat.cast : ℕ → ℝ)) :=
        finEvalTail_nonneg fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
          exact Nat.cast_pos.mpr (hl d (List.mem_cons_of_mem b (List.mem_cons_of_mem c hd)))
      have htail : 0 < finEvalTail ((c :: rest').map (Nat.cast : ℕ → ℝ)) := by
        rw [List.map_cons, finEvalTail_cons, gaussBranch_eq_inv]; exact inv_pos.mpr (by linarith)
      rw [finEvalList_def, Int.cast_zero, zero_add, List.map_cons, finEvalTail_cons,
        gaussBranch_eq_inv]
      exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩
  have hq_mem := (minkowskiQuestion_mem_Ioo_iff _).mpr hfin_mem
  rw [heval] at hq_mem
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  exact ⟨u, hodd, by exact_mod_cast (div_pos_iff_of_pos_right h2M_pos).mp hq_mem.1,
    by exact_mod_cast (div_lt_one h2M_pos).mp hq_mem.2, heval⟩

/-- Every rational number `r : ℚ` evaluates under `minkowskiQuestion` to a dyadic rational
`u / 2 ^ m`. -/
theorem exists_int_div_two_pow_minkowskiQuestion (r : ℚ) :
    ∃ u : ℤ, ∃ m : ℕ, minkowskiQuestion (r : ℝ) = (u : ℝ) / (2 : ℝ) ^ m := by
  have hunit : ∀ n : ℕ, ∀ q : ℚ, q.den = n → 0 ≤ q → q < 1 →
      ∃ u : ℤ, ∃ m : ℕ, minkowskiQuestion (q : ℝ) = (u : ℝ) / (2 : ℝ) ^ m := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro q hden hq0 hq1
      rcases eq_or_lt_of_le hq0 with rfl | hq_pos
      · exact ⟨0, 0, by simp⟩
      · let a : ℤ := ⌊q⁻¹⌋
        have ha1_int : 1 ≤ a := Int.le_floor.mpr
          (by exact_mod_cast ((one_lt_inv₀ hq_pos).mpr hq1).le)
        let d : ℕ := a.toNat; have hd1 : 1 ≤ d := by omega
        have hd_cast : (d : ℤ) = a := Int.toNat_of_nonneg (by omega)
        let q' : ℚ := q⁻¹ - (d : ℚ)
        have hq'0 : 0 ≤ q' := by
          dsimp only [q', d]; rw [← Int.cast_natCast, hd_cast]; exact Int.fract_nonneg q⁻¹
        have hq'1 : q' < 1 := by
          dsimp only [q', d]; rw [← Int.cast_natCast, hd_cast]; exact Int.fract_lt_one q⁻¹
        have hq'_den : q'.den < n := by
          have h1 : q'.den = (q⁻¹).den := by
            dsimp only [q', d]; rw [← Int.cast_natCast]; exact Rat.sub_intCast_den q⁻¹ _
          have h2 : (q⁻¹).den = q.num.natAbs := Rat.den_inv_of_ne_zero hq_pos.ne'
          have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
          have hnum_lt : q.num < (q.den : ℤ) := by
            exact_mod_cast (div_lt_one (Nat.cast_pos (α := ℚ).mpr q.pos)).mp
              ((Rat.num_div_den q).symm ▸ hq1)
          rw [h1, h2, ← hden]; omega
        obtain ⟨u, m, hqm⟩ := ih q'.den hq'_den q' rfl hq'0 hq'1
        have hq_real : (q : ℝ) = 1 / ((d : ℝ) + (q' : ℝ)) := by
          have hsum : (d : ℝ) + (q' : ℝ) = (q : ℝ)⁻¹ := by
            exact_mod_cast (by dsimp only [q']; ring : (d : ℚ) + q' = q⁻¹)
          rw [hsum, one_div, inv_inv]
        rw [hq_real, minkowskiQuestion_one_div_natCast_add hd1 (by exact_mod_cast hq'0)
          (by exact_mod_cast hq'1.le), hqm]
        refine ⟨2 * (2 : ℤ) ^ m - u, m + d, ?_⟩
        have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
        have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
        rw [pow_add]; push_cast; field_simp [h2m, h2d]
  let m0 : ℤ := ⌊r⌋; let q : ℚ := Int.fract r
  obtain ⟨u, m, hqm⟩ := hunit q.den q rfl (Int.fract_nonneg r) (Int.fract_lt_one r)
  have hr_eq : (r : ℝ) = (q : ℝ) + (m0 : ℝ) := by
    exact_mod_cast (by dsimp only [q, m0]; linarith [Int.floor_add_fract r] : r = q + (m0 : ℚ))
  rw [hr_eq, minkowskiQuestion_add_intCast, hqm]
  refine ⟨u + m0 * (2 : ℤ) ^ m, m, ?_⟩
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  push_cast; field_simp [h2m]

/-! ### Alternating-Tail and Continued-Fraction Cylinder Difference Bounds -/

/-- Alternating-tail difference bound between `infEvalInt 0 a` and its `n`-th finite truncation
`finEvalList 0 l`, where `l = (List.range n).map (fun i ↦ a (i + 1))`. -/
theorem abs_minkowskiQuestion_infEvalInt_sub_finEvalList_le {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (n : ℕ) :
    let l := (List.range n).map fun i ↦ a (i + 1)
    |minkowskiQuestion (infEvalInt 0 a) - minkowskiQuestion (finEvalList 0 l)| ≤
      1 / (2 : ℝ) ^ (l.sum + a (n + 1) - 1) := by
  dsimp only; let l := (List.range n).map fun i ↦ a (i + 1)
  have hl : ∀ b ∈ l, 1 ≤ b := fun b hb ↦ by
    rcases List.mem_map.mp hb with ⟨i, _, rfl⟩; exact ha (i + 1) (Nat.succ_pos i)
  have hzero : ∀ k, a (k + 1) = 0 → a (k + 2) = 0 := fun k _ ↦ by
    have := ha (k + 1) (Nat.succ_pos k); omega
  have hinf : minkowskiQuestion (infEvalInt 0 a) = minkowskiSeries a := by
    rw [minkowskiQuestion_of_mem_Ico ⟨(infEvalInt_zero_pos ha).le, infEvalInt_zero_lt_one ha⟩,
      minkowskiSeries_def, minkowskiSeries_def]
    congr 1; ext k
    have hne_a : a (k + 1) ≠ 0 := Nat.ne_of_gt (ha (k + 1) (Nat.succ_pos k))
    have hne_c : cfDigit (infEvalInt 0 a) (k + 1) ≠ 0 := by
      rwa [cfDigit_infEvalInt_zero ha (Nat.succ_pos k)]
    rw [minkowskiTerm_of_ne_zero hne_c, minkowskiTerm_of_ne_zero hne_a]
    congr 3; exact Finset.sum_congr rfl fun i _ ↦ cfDigit_infEvalInt_zero ha (Nat.succ_pos i)
  have hfin : minkowskiQuestion (finEvalList 0 l) = ∑ k ∈ Finset.range n, minkowskiTerm a k := by
    rw [minkowskiQuestion_finEvalList hl, show l.length = n by simp [l]]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have htake := sum_take_map_range a (n := n) (k := k + 1)
      (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
    dsimp only [l]
    rw [minkowskiTerm_of_ne_zero (Nat.ne_of_gt (ha (k + 1) (Nat.succ_pos k))), htake]
  have hbounds := minkowskiSeries_tail_bounds hzero n
  have hmag : minkowskiMag a n = 1 / (2 : ℝ) ^ (l.sum + a (n + 1) - 1) := by
    rw [minkowskiMag]
    simp only [Nat.ne_of_gt (ha (n + 1) (Nat.succ_pos n)), ↓reduceIte, Finset.sum_range_succ]
    dsimp only [l]; rw [sum_map_range (fun i ↦ a (i + 1)) n]
  rw [hinf, hfin, minkowskiSeries_sub_sum_eq a n, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_nonneg hbounds.1, ← hmag]
  exact hbounds.2.2

/-- Simpler cylinder-sum bound between `infEvalInt 0 a` and its `n`-th finite truncation
`finEvalList 0 l` (`1 / 2 ^ l.sum`). -/
theorem abs_minkowskiQuestion_infEvalInt_sub_finEvalList_le_one_div_two_pow {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (n : ℕ) :
    let l := (List.range n).map fun i ↦ a (i + 1)
    |minkowskiQuestion (infEvalInt 0 a) - minkowskiQuestion (finEvalList 0 l)| ≤
      1 / (2 : ℝ) ^ l.sum := by
  dsimp only
  have h1 := abs_minkowskiQuestion_infEvalInt_sub_finEvalList_le ha n; dsimp only at h1
  have ha_n := ha (n + 1) (Nat.succ_pos n)
  exact h1.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega)))

/-- Alternating-tail difference bound between `finEvalList 0 (l ++ c)` and `finEvalList 0 l`
for nonempty `c` with entries `≥ 1`. -/
theorem abs_minkowskiQuestion_finEvalList_append_sub_le {l c : List ℕ} (hcne : c ≠ [])
    (hl : ∀ b ∈ l, 1 ≤ b) (hc : ∀ b ∈ c, 1 ≤ b) :
    |minkowskiQuestion (finEvalList 0 (l ++ c)) - minkowskiQuestion (finEvalList 0 l)| ≤
      1 / (2 : ℝ) ^ (l.sum + c.head! - 1) := by
  have hlc : ∀ b ∈ l ++ c, 1 ≤ b := fun b hb ↦ (List.mem_append.mp hb).elim (hl b) (hc b)
  rw [minkowskiQuestion_finEvalList hlc, minkowskiQuestion_finEvalList hl, List.length_append,
    Finset.sum_range_add]
  have hpre : ∑ k ∈ Finset.range l.length,
      (-1 : ℝ) ^ k / (2 : ℝ) ^ (((l ++ c).take (k + 1)).sum - 1) =
      ∑ k ∈ Finset.range l.length, (-1 : ℝ) ^ k / (2 : ℝ) ^ ((l.take (k + 1)).sum - 1) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [List.take_append_of_le_length (Nat.succ_le_of_lt (Finset.mem_range.mp hk))]
  rw [hpre, add_sub_cancel_left]
  let d : ℕ → ℝ := fun j ↦ 1 / (2 : ℝ) ^ (l.sum + (c.take (j + 1)).sum - 1)
  have hterm : (∑ j ∈ Finset.range c.length,
      (-1 : ℝ) ^ (l.length + j) / (2 : ℝ) ^ (((l ++ c).take (l.length + j + 1)).sum - 1)) =
      (-1 : ℝ) ^ l.length * ∑ j ∈ Finset.range c.length, (-1 : ℝ) ^ j * d j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have htake : (l ++ c).take (l.length + j + 1) = l ++ c.take (j + 1) := by
      rw [List.take_append, List.take_of_length_le (by omega),
        show l.length + j + 1 - l.length = j + 1 by omega]
    dsimp only [d]; rw [htake, List.sum_append, pow_add, mul_div_assoc, div_eq_mul_one_div]
  have hd_anti : ∀ j, d (j + 1) ≤ d j := fun j ↦ by
    have htake_le : (c.take (j + 1)).sum ≤ (c.take (j + 1 + 1)).sum := by
      rw [List.take_add_one (i := j + 1), List.sum_append]; exact Nat.le_add_right _ _
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hd_head : d 0 = 1 / (2 : ℝ) ^ (l.sum + c.head! - 1) := by
    cases c with | nil => exact absurd rfl hcne | cons _ _ => simp [d]
  rw [hterm, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← hd_head]
  exact abs_alt_finset_sum_le (fun _ ↦ by positivity) hd_anti c.length

/-- Cylinder oscillation bound: if `x, y ∈ closedCylinder a n` (`∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j`),
then `|?(x) - ?(y)| ≤ 1 / 2 ^ (∑ i ∈ Finset.range n, a (i + 1))`. -/
theorem abs_minkowskiQuestion_sub_le_of_mem_closedCylinder {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) {x y : ℝ}
    (hx : x ∈ closedCylinder a n) (hy : y ∈ closedCylinder a n) :
    |minkowskiQuestion x - minkowskiQuestion y| ≤
      1 / (2 : ℝ) ^ (∑ i ∈ Finset.range n, a (i + 1)) := by
  rw [closedCylinder_def, mem_Icc] at hx hy
  have habs : |minkowskiQuestion x - minkowskiQuestion y| ≤
      minkowskiQuestion (cylinderRight a n) - minkowskiQuestion (cylinderLeft a n) := by
    have hx_le := monotone_minkowskiQuestion hx.2
    have hy_ge := monotone_minkowskiQuestion hy.1
    have hy_le := monotone_minkowskiQuestion hy.2
    have hx_ge := monotone_minkowskiQuestion hx.1
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  rwa [minkowskiQuestion_cylinderRight_sub_cylinderLeft ha] at habs

/-! ### Non-Vacuity Witnesses and Counterexamples -/

/-- Domain-authentic positive and negative witnesses for `PaperLib.Real.minkowskiQuestion`:
concrete negative and dyadic evaluations (`-1 / 3`, `2 / 5`, `5 / 3`), evaluation at the golden
ratio `(√5 - 1) / 2` sending an irrational input to rational `2 / 3`, failure of the Stern–Brocot
functional equations outside `[0, 1]` (at `x = 2`), and non-additivity. -/
private theorem minkowskiQuestion_witnesses :
    minkowskiQuestion (-1 / 3 : ℝ) = -1 / 4 ∧
      minkowskiQuestion (2 / 5 : ℝ) = 3 / 8 ∧
      minkowskiQuestion (5 / 3 : ℝ) = 7 / 4 ∧
      minkowskiQuestion ((√5 - 1) / 2) = 2 / 3 ∧
      Irrational ((√5 - 1) / 2) ∧
      ¬ Irrational (minkowskiQuestion ((√5 - 1) / 2)) ∧
      minkowskiQuestion (2 / (2 + 1)) ≠ minkowskiQuestion 2 / 2 ∧
      minkowskiQuestion (1 / (2 + 1)) ≠ 1 - minkowskiQuestion 2 / 2 ∧
      minkowskiQuestion (1 / 3 + 1 / 3) ≠
        minkowskiQuestion (1 / 3) + minkowskiQuestion (1 / 3) := by
  have hm13 : minkowskiQuestion (-1 / 3 : ℝ) = -1 / 4 := by
    have h := minkowskiQuestion_add_intCast (2 / 3 : ℝ) (-1)
    rw [minkowskiQuestion_two_thirds] at h; norm_num at h ⊢; exact h
  have h25 : minkowskiQuestion (2 / 5 : ℝ) = 3 / 8 := by
    have h := minkowskiQuestion_finEvalList (l := [2, 2]) (by simp)
    rw [List.length_cons, List.length_singleton, Finset.sum_range_succ, Finset.sum_range_one] at h
    norm_num [finEvalList_cons, finEvalList_nil] at h; exact h
  have h53 : minkowskiQuestion (5 / 3 : ℝ) = 7 / 4 := by
    have h := minkowskiQuestion_add_intCast (2 / 3 : ℝ) 1
    rw [minkowskiQuestion_two_thirds] at h; norm_num at h ⊢; exact h
  have hgr : minkowskiQuestion ((√5 - 1) / 2) = 2 / 3 := by
    let φ : ℝ := (√5 - 1) / 2
    have h5 : (2 : ℝ) < √5 := by
      rw [← _root_.Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact _root_.Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h5hi : √5 < 3 := by
      rw [← _root_.Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact _root_.Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hrec : 1 / (φ + 1) = φ := by
      dsimp only [φ]
      have hsq : √5 ^ 2 = 5 := _root_.Real.sq_sqrt (by norm_num)
      rw [div_eq_iff (by linarith)]; nlinarith
    have hq := minkowskiQuestion_inv_add_one (show 0 ≤ φ by change 0 ≤ (√5 - 1) / 2; linarith)
      (show φ ≤ 1 by change (√5 - 1) / 2 ≤ 1; linarith)
    rw [hrec] at hq; linarith
  have hirr : Irrational ((√5 - 1) / 2) :=
    golden_ratio_infEval_witness.1 ▸ golden_ratio_infEval_witness.2.2.2.2.1
  have h2 : minkowskiQuestion 2 = 2 := by simpa using minkowskiQuestion_natCast 2
  refine ⟨hm13, h25, h53, hgr, hirr, fun h ↦ (hgr ▸ h) ⟨2 / 3, by norm_num⟩, ?_, ?_, ?_⟩
  · rw [show (2 : ℝ) / (2 + 1) = 2 / 3 by norm_num, minkowskiQuestion_two_thirds, h2]; norm_num
  · rw [show (1 : ℝ) / (2 + 1) = 1 / 3 by norm_num, minkowskiQuestion_one_third, h2]; norm_num
  · rw [show (1 : ℝ) / 3 + 1 / 3 = 2 / 3 by norm_num, minkowskiQuestion_two_thirds,
      minkowskiQuestion_one_third]; norm_num

end PaperLib.Real

