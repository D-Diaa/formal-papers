/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
public import TauCeti.NumberTheory.DiophantineApproximation.LinearFormExponent
public import TauCeti.NumberTheory.DiophantineApproximation.SimultaneousExponent

import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable
import TauCeti.NumberTheory.DiophantineApproximation.MahlerExponent
import TauCeti.NumberTheory.GeometryOfNumbers.LinearForms

/-!
# Khintchine's Transference Principle for Dual Diophantine Exponents

For a nonempty finite family of real numbers `θ : ι → ℝ` in dimension `n = Fintype.card ι ≥ 1`,
this module establishes Khintchine's two-sided transference inequalities connecting the
simultaneous Diophantine approximation exponent `TauCeti.simultaneousExponent θ` (`ω(θ)`) and the
dual homogeneous linear-form exponent `TauCeti.linearFormExponent θ` (`w(θ)`), proved under
standard Lean axioms via Minkowski's linear-forms theorem
(`Matrix.exists_ne_zero_int_abs_sum_mul_le`).

## Main definitions

* `PaperLib.NumberTheory.DiophantineApproximation.khintchineLower`: Khintchine's lower
  transference map `Φ_n : ℝ≥0∞ → ℝ≥0∞` given by `Φ_0(w) = ⊤`, `Φ_1(w) = w`,
  `Φ_n(⊤) = (n - 1)⁻¹` for `n ≥ 2`, and `Φ_n(w) = w / ((n - 1) * w + n)` otherwise.

## Main results

All results below live in `namespace PaperLib.NumberTheory.DiophantineApproximation`:

* `khintchineLower_ofReal`, `khintchineLower_strictMono`, `khintchineLower_mono`,
  `khintchineLower_le_khintchineLower`, `khintchineLower_le_iff`, `khintchineLower_lt_iff`,
  `khintchineLower_eq_iff`, `khintchineLower_pos_iff`, `khintchineLower_eq_zero_iff`: evaluation
  and order API for `khintchineLower`.
* `exists_nat_abs_mul_sub_le_of_linearForm`,
  `exists_ne_zero_abs_add_sum_mul_le_of_simultaneous`: finite-scale dual transference lemmas
  between homogeneous linear forms and simultaneous rational approximations.
* `khintchineLower_linearFormExponent_le_simultaneousExponent`,
  `ofReal_div_le_simultaneousExponent_of_le_linearFormExponent`,
  `inv_card_sub_one_le_simultaneousExponent_of_linearFormExponent_eq_top`: unconditional lower
  transference inequality `Φ_n(w(θ)) ≤ ω(θ)` and its finite-real and `w(θ) = ⊤` specializations.
* `add_card_mul_simultaneousExponent_le_linearFormExponent`,
  `intLinearRel_trivial_iff_linearIndependent_rat`,
  `add_card_mul_simultaneousExponent_le_linearFormExponent_of_linearIndependent`: upper transference
  inequality `(n - 1) + n * ω(θ) ≤ w(θ)` under `ℚ`-linear independence of `1` and `(θᵢ)ᵢ`,
  together with its canonical `LinearIndependent ℚ` carrier bridge.
* `simultaneousExponent_eq_inv_card_iff`,
  `linearFormExponent_eq_top_of_simultaneousExponent_eq_top`,
  `simultaneousExponent_eq_top_iff_linearFormExponent_eq_top_of_card_eq_one`: extremal
  characterizations `ω(θ) = 1 / n ↔ w(θ) = n` and `ω(θ) = ⊤ → w(θ) = ⊤` (iff when `n = 1`).
* `simultaneousExponent_singleton_sqrt_two_and_linearFormExponent`,
  `simultaneousExponent_singleton_liouvilleNumber_ten_and_linearFormExponent`,
  `exponents_pair_liouvilleNumber_ten_sqrt_two`, `exponents_pair_cubeRootTwo`,
  `simultaneousExponent_pair_half_third`, `linearFormExponent_pair_half_third`,
  `not_upper_transference_pair_half_third`: concrete realizations and sharpness examples on
  `Fin 1 → ℝ` and `Fin 2 → ℝ`.

## References

* Y. Bugeaud, *Exponents of Diophantine approximation*, in *Dynamics and Analytic Number Theory*,
  London Math. Soc. Lecture Note Ser. **437**, Cambridge University Press (2016), §2.
* J. W. S. Cassels, *An Introduction to Diophantine Approximation*, Cambridge Tracts in
  Mathematics and Mathematical Physics **45**, Cambridge University Press (1957).
* W. M. Schmidt, *Diophantine Approximation*, Lecture Notes in Mathematics **785**,
  Springer-Verlag (1980).

## Tags

Diophantine approximation, Khintchine transference, linear forms, simultaneous approximation
-/

public section

open Filter TauCeti
open scoped ENNReal Matrix

namespace PaperLib.NumberTheory.DiophantineApproximation

/-! ### The Khintchine lower transference map -/

section KhintchineLower

/-- The Khintchine lower transference map `Φ_n(w)` in `ℝ≥0∞`: `⊤` for `n = 0`, `w` for `n = 1`,
`((n - 1 : ℕ) : ℝ≥0∞)⁻¹` for `n ≥ 2` and `w = ⊤`, and `w / ((n - 1) * w + n)` otherwise. -/
noncomputable def khintchineLower (n : ℕ) (w : ℝ≥0∞) : ℝ≥0∞ :=
  if n = 0 then ⊤ else if n = 1 then w else if w = ⊤ then ((n - 1 : ℕ) : ℝ≥0∞)⁻¹
  else w / (((n - 1 : ℕ) : ℝ≥0∞) * w + n)

/-- Definitional unfolding of `khintchineLower`. -/
theorem khintchineLower_def (n : ℕ) (w : ℝ≥0∞) :
    khintchineLower n w = if n = 0 then ⊤ else if n = 1 then w else if w = ⊤ then
      ((n - 1 : ℕ) : ℝ≥0∞)⁻¹ else w / (((n - 1 : ℕ) : ℝ≥0∞) * w + n) := by
  rfl

/-- At dimension `n = 0`, `khintchineLower 0 w` equals `⊤`. -/
@[simp, grind =]
theorem khintchineLower_zero (w : ℝ≥0∞) : khintchineLower 0 w = ⊤ := by simp [khintchineLower_def]

/-- At dimension `n = 1`, `khintchineLower 1` is the identity on `ℝ≥0∞`. -/
@[simp, grind =]
theorem khintchineLower_one (w : ℝ≥0∞) : khintchineLower 1 w = w := by simp [khintchineLower_def]

/-- For `n ≥ 1` and `w ≠ ⊤`, `khintchineLower n w = w / ((n - 1) * w + n)`. -/
theorem khintchineLower_of_ne_top {n : ℕ} (hn : 1 ≤ n) {w : ℝ≥0∞} (hw : w ≠ ⊤) :
    khintchineLower n w = w / (((n - 1 : ℕ) : ℝ≥0∞) * w + n) := by
  rw [khintchineLower_def]; split_ifs with h0 h1; · omega
  · subst h1; simp
  · rfl

/-- For `n ≥ 1`, `khintchineLower n 0` equals `0`. -/
@[simp, grind =]
theorem khintchineLower_zero_right {n : ℕ} (hn : 1 ≤ n) : khintchineLower n 0 = 0 := by
  rw [khintchineLower_of_ne_top hn ENNReal.zero_ne_top]; simp

/-- For `n ≥ 2`, `khintchineLower n ⊤` equals `((n - 1 : ℕ) : ℝ≥0∞)⁻¹`. -/
@[simp, grind =]
theorem khintchineLower_top_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    khintchineLower n ⊤ = ((n - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  simp [khintchineLower_def, show n ≠ 0 by omega, show n ≠ 1 by omega]

/-- On finite nonnegative real arguments `w ≥ 0` in dimension `n ≥ 1`, `khintchineLower` commutes
with `ENNReal.ofReal` and evaluates to `w / ((n - 1) * w + n)`. -/
theorem khintchineLower_ofReal {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw : 0 ≤ w) :
    khintchineLower n (ENNReal.ofReal w) =
      ENNReal.ofReal (w / (((n - 1 : ℕ) : ℝ) * w + n)) := by
  rw [khintchineLower_of_ne_top hn ENNReal.ofReal_ne_top]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_add (by positivity) (Nat.cast_nonneg n),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- At the Dirichlet value `w = n`, `khintchineLower n n` equals `(n : ℝ≥0∞)⁻¹`. -/
@[simp, grind =]
theorem khintchineLower_natCast_self (n : ℕ) : khintchineLower n n = (n : ℝ≥0∞)⁻¹ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← ENNReal.ofReal_natCast, khintchineLower_ofReal hn (Nat.cast_nonneg n),
    ← ENNReal.ofReal_inv_of_pos hnR]
  congr 1
  rw [show ((n - 1 : ℕ) : ℝ) * n + n = (n : ℝ) * n by rw [Nat.cast_sub hn]; ring]; field_simp

/-- For every dimension `n ≥ 1`, `khintchineLower n` is strictly increasing on `ℝ≥0∞`. -/
theorem khintchineLower_strictMono {n : ℕ} (hn : 1 ≤ n) : StrictMono (khintchineLower n) := by
  intro w₁ w₂ hw
  have hw₁ : w₁ ≠ ⊤ := hw.ne_top
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simpa using hw
  rcases eq_or_ne w₂ ⊤ with rfl | hw₂
  · rw [khintchineLower_of_ne_top hn hw₁, khintchineLower_top_of_two_le hn2]
    have hm0 : ((n - 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmt : ((n - 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hd0 : ((n - 1 : ℕ) : ℝ≥0∞) * w₁ + n ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (Nat.cast_pos.mpr hn) le_add_self)
    have hdt : ((n - 1 : ℕ) : ℝ≥0∞) * w₁ + n ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hmt hw₁, ENNReal.natCast_ne_top n⟩
    rw [ENNReal.div_lt_iff (Or.inl hd0) (Or.inl hdt), mul_add, ← mul_assoc,
      ENNReal.inv_mul_cancel hm0 hmt, one_mul]
    exact ENNReal.lt_add_right hw₁
      (mul_ne_zero (ENNReal.inv_ne_zero.mpr hmt) (Nat.cast_ne_zero.mpr (by omega)))
  · have hlt : w₁.toReal < w₂.toReal := ENNReal.toReal_strict_mono hw₂ hw
    rw [← ENNReal.ofReal_toReal hw₁, ← ENNReal.ofReal_toReal hw₂,
      khintchineLower_ofReal hn ENNReal.toReal_nonneg,
      khintchineLower_ofReal hn ENNReal.toReal_nonneg]
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hw₂pos : 0 < w₂.toReal := ENNReal.toReal_nonneg.trans_lt hlt
    have hd₁ : 0 < ((n - 1 : ℕ) : ℝ) * w₁.toReal + n := by positivity
    have hd₂ : 0 < ((n - 1 : ℕ) : ℝ) * w₂.toReal + n := by positivity
    exact (ENNReal.ofReal_lt_ofReal_iff (div_pos hw₂pos hd₂)).mpr
      ((div_lt_div_iff₀ hd₁ hd₂).mpr (by nlinarith))

/-- For every dimension `n : ℕ`, `khintchineLower n` is monotone on `ℝ≥0∞`. -/
theorem khintchineLower_mono (n : ℕ) : Monotone (khintchineLower n) := by
  rcases eq_or_ne n 0 with rfl | hn0; · intro _ _ _; simp
  exact (khintchineLower_strictMono (Nat.one_le_iff_ne_zero.mpr hn0)).monotone

/-- Congruence-friendly monotonicity bound for `khintchineLower n`. -/
@[gcongr]
theorem khintchineLower_le_khintchineLower {n : ℕ} {w₁ w₂ : ℝ≥0∞} (h : w₁ ≤ w₂) :
    khintchineLower n w₁ ≤ khintchineLower n w₂ :=
  khintchineLower_mono n h

/-- Order-embedding inequality characterization for `khintchineLower n` when `n ≥ 1`. -/
theorem khintchineLower_le_iff {n : ℕ} (hn : 1 ≤ n) {w₁ w₂ : ℝ≥0∞} :
    khintchineLower n w₁ ≤ khintchineLower n w₂ ↔ w₁ ≤ w₂ :=
  (khintchineLower_strictMono hn).le_iff_le

/-- Strict order-embedding characterization for `khintchineLower n` when `n ≥ 1`. -/
theorem khintchineLower_lt_iff {n : ℕ} (hn : 1 ≤ n) {w₁ w₂ : ℝ≥0∞} :
    khintchineLower n w₁ < khintchineLower n w₂ ↔ w₁ < w₂ :=
  (khintchineLower_strictMono hn).lt_iff_lt

/-- Injectivity equality characterization for `khintchineLower n` when `n ≥ 1`. -/
theorem khintchineLower_eq_iff {n : ℕ} (hn : 1 ≤ n) {w₁ w₂ : ℝ≥0∞} :
    khintchineLower n w₁ = khintchineLower n w₂ ↔ w₁ = w₂ :=
  (khintchineLower_strictMono hn).injective.eq_iff

/-- Positivity characterization for `khintchineLower n` when `n ≥ 1`. -/
theorem khintchineLower_pos_iff {n : ℕ} (hn : 1 ≤ n) {w : ℝ≥0∞} :
    0 < khintchineLower n w ↔ 0 < w := by
  conv_lhs => rw [← khintchineLower_zero_right hn]
  exact khintchineLower_lt_iff hn

/-- Zero characterization for `khintchineLower n` when `n ≥ 1`. -/
theorem khintchineLower_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) {w : ℝ≥0∞} :
    khintchineLower n w = 0 ↔ w = 0 := by
  conv_lhs => rw [← khintchineLower_zero_right hn]
  exact khintchineLower_eq_iff hn

private theorem exists_lt_khintchineLower_of_lt {n : ℕ} (hn : 1 ≤ n) {W : ℝ≥0∞} {v : ℝ}
    (hv : 0 < v) (h : ENNReal.ofReal v < khintchineLower n W) :
    ∃ w : ℝ, 0 < w ∧ ENNReal.ofReal w < W ∧ v < w / (((n - 1 : ℕ) : ℝ) * w + n) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases eq_or_ne W ⊤ with rfl | hW
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · exact ⟨v + 1, by linarith, ENNReal.ofReal_lt_top, by simp⟩
    · have hmR : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      rw [khintchineLower_top_of_two_le hn2, ← ENNReal.ofReal_natCast (n - 1),
        ← ENNReal.ofReal_inv_of_pos hmR] at h
      have hv_inv := (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hmR)).mp h
      have hgap : 0 < 1 - ((n - 1 : ℕ) : ℝ) * v := by
        have hmul := mul_lt_mul_of_pos_right hv_inv hmR
        rw [inv_mul_cancel₀ hmR.ne'] at hmul; linarith
      set w : ℝ := v * n / (1 - ((n - 1 : ℕ) : ℝ) * v) + 1
      refine ⟨w, by positivity, ENNReal.ofReal_lt_top, (lt_div_iff₀ (by positivity)).mpr ?_⟩
      nlinarith [div_mul_cancel₀ (v * n) hgap.ne']
  · have hW0 : W ≠ 0 := by
      rintro rfl
      rw [khintchineLower_zero_right hn] at h
      exact not_lt_zero h
    have hw₀_pos : 0 < W.toReal := ENNReal.toReal_pos hW0 hW
    rw [← ENNReal.ofReal_toReal hW, khintchineLower_ofReal hn hw₀_pos.le] at h
    have hd₀ : 0 < ((n - 1 : ℕ) : ℝ) * W.toReal + n := by positivity
    have hv_lt := (ENNReal.ofReal_lt_ofReal_iff (div_pos hw₀_pos hd₀)).mp h
    have hvn : v * n < W.toReal * (1 - ((n - 1 : ℕ) : ℝ) * v) := by
      linarith [(lt_div_iff₀ hd₀).mp hv_lt]
    have hgap : 0 < 1 - ((n - 1 : ℕ) : ℝ) * v := by
      by_contra! hle; linarith [mul_nonpos_of_nonneg_of_nonpos hw₀_pos.le hle, mul_pos hv hnR]
    obtain ⟨w, hw_low, hw_high⟩ := exists_between ((div_lt_iff₀ hgap).mpr hvn)
    have hw_pos : 0 < w := lt_trans (by positivity) hw_low
    refine ⟨w, hw_pos, ?_, (lt_div_iff₀ (by positivity)).mpr ?_⟩
    · rw [← ENNReal.ofReal_toReal hW]; exact (ENNReal.ofReal_lt_ofReal_iff hw₀_pos).mpr hw_high
    · linarith [(div_lt_iff₀ hgap).mp hw_low]

end KhintchineLower

/-! ### Finite-scale dual transference via Minkowski's linear-forms theorem -/

section FiniteScale

private theorem int_eq_zero_of_abs_cast_le_half {k : ℤ} (hk : |(k : ℝ)| ≤ 1 / 2) : k = 0 :=
  Int.abs_lt_one_iff.mp (by exact_mod_cast hk.trans_lt (by norm_num : (1 / 2 : ℝ) < 1))

private theorem det_updateRow_neg_one {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (v : ι → ℝ) :
    (Matrix.updateRow (-1 : Matrix ι ι ℝ) i₀ v).det =
      (-1) ^ (Fintype.card ι - 1) * v i₀ := by
  have : Nonempty ι := ⟨i₀⟩
  have hv : v = ∑ k : ι, (-v k) • (-1 : Matrix ι ι ℝ) k := by ext j; simp [Matrix.one_apply]
  conv_lhs => rw [hv]
  rw [Matrix.det_updateRow_sum, Matrix.det_neg, Matrix.det_one, smul_eq_mul, mul_one]
  conv_lhs => rw [← Nat.sub_add_cancel Fintype.card_pos, pow_succ]
  ring

private theorem exists_orth_abs_mul_sub_le_off_coord {ι : Type*} [Fintype ι]
    (θ : ι → ℝ) {x₀ : ℤ} {x : ι → ℤ} {i₀ : ι} (hi₀ : |(x i₀ : ℝ)| = ‖x‖) (hx : 1 ≤ ‖x‖)
    {δ Q : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hQ : 0 < Q)
    (hvol : 2 * ‖x‖ ≤ Q * δ ^ (Fintype.card ι - 1)) :
    ∃ (q : ℕ) (p : ι → ℤ), 1 ≤ q ∧ (q : ℝ) ≤ Q ∧
      (q : ℤ) * x₀ + ∑ k : ι, x k * p k = 0 ∧
      ∀ j : ι, j ≠ i₀ → |(q : ℝ) * θ j - p j| ≤ δ := by
  classical
  -- Step 1: construct the `(1 + |ι|) × (1 + |ι|)` unimodularly reduced linear-form matrix.
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans_le hx
  set C : Matrix ι Unit ℝ := Matrix.of fun j _ ↦ if j = i₀ then (x₀ : ℝ) else θ j
  set D : Matrix ι ι ℝ := Matrix.updateRow (-1 : Matrix ι ι ℝ) i₀ (fun k ↦ (x k : ℝ))
  set A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := Matrix.fromBlocks 1 0 C D
  have hAdet_abs : |A.det| = ‖x‖ := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, det_updateRow_neg_one, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul, hi₀]
  have hAdet_ne : A.det ≠ 0 := abs_ne_zero.mp (hAdet_abs ▸ hx_pos.ne')
  set a : Unit ⊕ ι → ℝ := Sum.elim (fun _ ↦ Q) (fun j ↦ if j = i₀ then (1 / 2 : ℝ) else δ)
  have ha : 0 ≤ a := fun r ↦ by
    rw [Pi.zero_apply]; cases r with
    | inl _ => exact hQ.le
    | inr j => simp only [a, Sum.elim_inr]; by_cases hj : j = i₀ <;> simp [hj, hδ₀.le]
  have hprod : |A.det| ≤ ∏ r : Unit ⊕ ι, a r := by
    rw [hAdet_abs, Fintype.prod_sum_type, Fintype.univ_unit, Finset.prod_singleton]
    simp only [a, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]; simp only [↓reduceIte]
    have herase : ∏ j ∈ Finset.univ.erase i₀, (if j = i₀ then (1 / 2 : ℝ) else δ) =
        δ ^ (Fintype.card ι - 1) := by
      rw [Finset.prod_congr rfl (g := fun _ ↦ δ) fun j hj ↦ by simp [Finset.ne_of_mem_erase hj],
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
    rw [herase]; linarith
  -- Step 2: invoke Minkowski's linear-forms theorem and force exact orthogonality.
  obtain ⟨z, hz_ne, hz_le⟩ := Matrix.exists_ne_zero_int_abs_sum_mul_le A hAdet_ne ha hprod
  have hz₀_le : |(z (.inl ()) : ℝ)| ≤ Q := by
    simpa [A, a, Fintype.sum_sum_type, Matrix.one_apply] using hz_le (.inl ())
  have horth_int : z (.inl ()) * x₀ + ∑ k : ι, x k * z (.inr k) = 0 := by
    have horth_real : |(z (.inl ()) : ℝ) * x₀ + ∑ k : ι, (x k : ℝ) * z (.inr k)| ≤ 1 / 2 := by
      simpa [A, C, D, a, Fintype.sum_sum_type, mul_comm (x₀ : ℝ)] using hz_le (.inr i₀)
    exact int_eq_zero_of_abs_cast_le_half (by push_cast; exact horth_real)
  have hzj_le : ∀ j : ι, j ≠ i₀ → |(z (.inl ()) : ℝ) * θ j - z (.inr j)| ≤ δ := fun j hj ↦ by
    have hsum : ∑ k : ι, D j k * (z (.inr k) : ℝ) = -(z (.inr j) : ℝ) := by
      simp [D, Matrix.updateRow_ne hj, Matrix.one_apply]
    simpa [A, C, a, hj, Fintype.sum_sum_type, hsum, mul_comm (θ j), sub_eq_add_neg] using
      hz_le (.inr j)
  -- Step 3: deduce `z (.inl ()) ≠ 0` and normalize to `q ≥ 1`.
  have hz₀_ne : z (.inl ()) ≠ 0 := by
    intro hz0
    have hzr : ∀ j : ι, j ≠ i₀ → z (.inr j) = 0 := fun j hj ↦ by
      have h := (hzj_le j hj).trans_lt hδ₁
      simp only [hz0, Int.cast_zero, zero_mul, zero_sub, abs_neg] at h
      exact Int.abs_lt_one_iff.mp (by exact_mod_cast h)
    have hzi₀ : z (.inr i₀) = 0 := by
      have h := horth_int
      rw [hz0, zero_mul, zero_add,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        Finset.sum_eq_zero fun k hk ↦ by rw [hzr k (Finset.ne_of_mem_erase hk), mul_zero],
        add_zero, mul_eq_zero] at h
      exact h.resolve_left fun h0 ↦ by rw [h0, Int.cast_zero, abs_zero] at hi₀; linarith
    exact hz_ne (funext fun r ↦ by
      cases r with | inl u => cases u; exact hz0 | inr j => by_cases h : j = i₀ <;> simp [*])
  set q : ℕ := (z (.inl ())).natAbs
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hz₀_ne)
  have hqQ : (q : ℝ) ≤ Q := by simpa [q, Int.cast_abs] using hz₀_le
  rcases lt_or_gt_of_ne hz₀_ne with hneg | hpos
  · have hqz : (q : ℤ) = -z (.inl ()) := by rw [Int.natCast_natAbs, abs_of_neg hneg]
    refine ⟨q, fun k ↦ -z (.inr k), hq1, hqQ, ?_, fun j hj ↦ ?_⟩
    · simpa [hqz, Finset.sum_neg_distrib, mul_neg, neg_add_rev, add_comm] using
        congrArg Neg.neg horth_int
    · have hqR : (q : ℝ) = -(z (.inl ()) : ℝ) := by exact_mod_cast hqz
      rw [show (q : ℝ) * θ j - (-z (.inr j) : ℤ) = -((z (.inl ()) : ℝ) * θ j - z (.inr j)) by
        push_cast [hqR]; ring, abs_neg]
      exact hzj_le j hj
  · have hqz : (q : ℤ) = z (.inl ()) := by rw [Int.natCast_natAbs, abs_of_pos hpos]
    have hqR : (q : ℝ) = (z (.inl ()) : ℝ) := by exact_mod_cast hqz
    exact ⟨q, fun k ↦ z (.inr k), hq1, hqQ, by simpa [hqz] using horth_int,
      fun j hj ↦ by simpa [hqR] using hzj_le j hj⟩

/-- **Finite-scale transference from a linear form to simultaneous approximation.**
Given a nonempty finite family `θ : ι → ℝ`, an integer pair `(x₀, x)` with `1 ≤ ‖x‖`, and
parameters `0 < δ < 1` and `0 < Q` satisfying `2 * ‖x‖ ≤ Q * δ ^ (Fintype.card ι - 1)`, there
exist a positive denominator `1 ≤ q` with `(q : ℝ) ≤ Q` and numerators `p : ι → ℤ` satisfying the
orthogonality relation `q * x₀ + ∑ i, x i * p i = 0` and the uniform simultaneous approximation
bound `|q * θ i - p i| ≤ Q * |x₀ + ∑ j, x j * θ j| / ‖x‖ + (Fintype.card ι - 1) * δ`. -/
theorem exists_nat_abs_mul_sub_le_of_linearForm {ι : Type*} [Fintype ι] [Nonempty ι]
    (θ : ι → ℝ) {x₀ : ℤ} {x : ι → ℤ} (hx : 1 ≤ ‖x‖) {δ Q : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hQ : 0 < Q) (hvol : 2 * ‖x‖ ≤ Q * δ ^ (Fintype.card ι - 1)) :
    ∃ (q : ℕ) (p : ι → ℤ), 1 ≤ q ∧ (q : ℝ) ≤ Q ∧
      (q : ℤ) * x₀ + ∑ i, x i * p i = 0 ∧
      ∀ i, |(q : ℝ) * θ i - p i| ≤
        Q * |(x₀ : ℝ) + ∑ j, (x j : ℝ) * θ j| / ‖x‖ + (Fintype.card ι - 1 : ℕ) * δ := by
  classical
  -- Step 1: pick a coordinate `i₀` realizing `‖x‖` and apply off-coordinate Minkowski transference.
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans_le hx
  obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖x i‖)
    Finset.univ_nonempty
  have hi₀_abs : |(x i₀ : ℝ)| = ‖x‖ := by
    rw [← Int.norm_eq_abs]
    exact le_antisymm (norm_le_pi_norm x i₀)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ hi₀_max i (Finset.mem_univ i))
  obtain ⟨q, p, hq1, hqQ, horth_qp, hpj_le⟩ :=
    exists_orth_abs_mul_sub_le_off_coord θ hi₀_abs hx hδ₀ hδ₁ hQ hvol
  refine ⟨q, p, hq1, hqQ, horth_qp, fun i ↦ ?_⟩
  set L : ℝ := |(x₀ : ℝ) + ∑ j : ι, (x j : ℝ) * θ j|
  -- Step 2: deduce the bound at `i₀` via the orthogonality relation `q * x₀ + ∑ xᵢ pᵢ = 0`.
  by_cases hi : i = i₀
  · rw [hi]
    have horth_qpR : (q : ℝ) * x₀ + ∑ k : ι, (x k : ℝ) * p k = 0 := by exact_mod_cast horth_qp
    have hid : (x i₀ : ℝ) * ((q : ℝ) * θ i₀ - p i₀) =
        (q : ℝ) * ((x₀ : ℝ) + ∑ k : ι, (x k : ℝ) * θ k) -
          ∑ j ∈ Finset.univ.erase i₀, (x j : ℝ) * ((q : ℝ) * θ j - p j) := by
      have hsplit := (Finset.add_sum_erase Finset.univ
        (fun k ↦ (x k : ℝ) * ((q : ℝ) * θ k - p k)) (Finset.mem_univ i₀)).symm
      have hexpand : ∑ k : ι, (x k : ℝ) * ((q : ℝ) * θ k - p k) =
          (q : ℝ) * ((x₀ : ℝ) + ∑ k : ι, (x k : ℝ) * θ k) -
            ((q : ℝ) * x₀ + ∑ k : ι, (x k : ℝ) * p k) := by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (q : ℝ), ← Finset.mul_sum]; ring
      linarith
    have hprod_bound : ‖x‖ * |(q : ℝ) * θ i₀ - p i₀| ≤
        Q * L + (Fintype.card ι - 1 : ℕ) * (‖x‖ * δ) := by
      calc ‖x‖ * |(q : ℝ) * θ i₀ - p i₀|
          ≤ |(q : ℝ) * ((x₀ : ℝ) + ∑ k : ι, (x k : ℝ) * θ k)| +
              |∑ j ∈ Finset.univ.erase i₀, (x j : ℝ) * ((q : ℝ) * θ j - p j)| := by
            rw [← hi₀_abs, ← abs_mul, hid]; exact abs_sub _ _
        _ ≤ Q * L + ∑ _j ∈ Finset.univ.erase i₀, ‖x‖ * δ := add_le_add
            (by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
                exact mul_le_mul_of_nonneg_right hqQ (abs_nonneg _))
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ by
              rw [abs_mul, ← Int.norm_eq_abs]
              exact mul_le_mul (norm_le_pi_norm x j) (hpj_le j (Finset.ne_of_mem_erase hj))
                (abs_nonneg _) hx_pos.le))
        _ = Q * L + (Fintype.card ι - 1 : ℕ) * (‖x‖ * δ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
              Finset.card_univ, nsmul_eq_mul]
    refine ((le_div_iff₀' hx_pos).mpr hprod_bound).trans_eq ?_
    rw [add_div, mul_left_comm _ ‖x‖, mul_div_cancel_left₀ _ hx_pos.ne']
  · have hcard : 1 ≤ Fintype.card ι - 1 := by
      rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ i₀)]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
    have hcardR : (1 : ℝ) ≤ (Fintype.card ι - 1 : ℕ) := by exact_mod_cast hcard
    calc |(q : ℝ) * θ i - p i| ≤ δ := hpj_le i hi
      _ = 1 * δ := (one_mul δ).symm
      _ ≤ (Fintype.card ι - 1 : ℕ) * δ := mul_le_mul_of_nonneg_right hcardR hδ₀.le
      _ ≤ Q * L / ‖x‖ + (Fintype.card ι - 1 : ℕ) * δ := le_add_of_nonneg_left (by positivity)

/-- **Finite-scale transference from simultaneous approximation to a linear form.**
Given a nonempty finite family `θ : ι → ℝ`, a simultaneous approximation `(q, p)` with `1 ≤ q`
and `∀ i, |q * θ i - p i| ≤ ε`, and parameters `1 ≤ X` and `0 < η < 1` satisfying
`2 * q ≤ X ^ Fintype.card ι * η`, there exists an integer pair `x : ℤ × (ι → ℤ)` with `x.2 ≠ 0`,
`‖x.2‖ ≤ X`, `q * x.1 + ∑ i, x.2 i * p i = 0`, and
`|x.1 + ∑ i, x.2 i * θ i| ≤ Fintype.card ι * X * ε / q`. -/
theorem exists_ne_zero_abs_add_sum_mul_le_of_simultaneous {ι : Type*} [Fintype ι] [Nonempty ι]
    (θ : ι → ℝ) {q : ℕ} (hq : 1 ≤ q) (p : ι → ℤ) {ε : ℝ}
    (hp : ∀ i, |(q : ℝ) * θ i - p i| ≤ ε) {X η : ℝ} (hX : 1 ≤ X) (hη₀ : 0 < η) (hη₁ : η < 1)
    (hvol : 2 * (q : ℝ) ≤ X ^ Fintype.card ι * η) :
    ∃ x : ℤ × (ι → ℤ), x.2 ≠ 0 ∧ ‖x.2‖ ≤ X ∧
      (q : ℤ) * x.1 + ∑ i, x.2 i * p i = 0 ∧
      |(x.1 : ℝ) + ∑ i, (x.2 i : ℝ) * θ i| ≤ Fintype.card ι * X * ε / q := by
  classical
  -- Step 1: apply Minkowski's linear-forms theorem to the upper-triangular determinant-`q` system.
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hX₀ : 0 ≤ X := zero_le_one.trans hX
  set Qmat : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ (q : ℝ)
  set Pmat : Matrix Unit ι ℝ := Matrix.of fun _ i ↦ (p i : ℝ)
  set B : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := Matrix.fromBlocks Qmat Pmat 0 1
  have hBdet : B.det = (q : ℝ) := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique, Matrix.det_one, mul_one]; rfl
  set b : Unit ⊕ ι → ℝ := Sum.elim (fun _ ↦ η / 2) (fun _ ↦ X)
  have hb : 0 ≤ b := fun r ↦ by
    rw [Pi.zero_apply]; cases r with
    | inl _ => simp only [b, Sum.elim_inl]; positivity
    | inr _ => exact hX₀
  have hprod : |B.det| ≤ ∏ r : Unit ⊕ ι, b r := by
    rw [hBdet, abs_of_pos hqR, Fintype.prod_sum_type, Fintype.univ_unit, Finset.prod_singleton]
    simp only [b, Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ]; linarith
  obtain ⟨z, hz_ne, hz_le⟩ :=
    Matrix.exists_ne_zero_int_abs_sum_mul_le B (hBdet ▸ hqR.ne') hb hprod
  -- Step 2: force exact orthogonality `q * x.1 + ∑ x.2 i * p i = 0` and verify `x.2 ≠ 0`.
  set x : ℤ × (ι → ℤ) := (z (.inl ()), fun i ↦ z (.inr i))
  have horth_int : (q : ℤ) * x.1 + ∑ i : ι, x.2 i * p i = 0 := by
    have horth_real : |(q : ℝ) * x.1 + ∑ i : ι, (x.2 i : ℝ) * p i| ≤ η / 2 := by
      simpa [B, Qmat, Pmat, b, x, Fintype.sum_sum_type, mul_comm (p _ : ℝ)] using hz_le (.inl ())
    exact int_eq_zero_of_abs_cast_le_half
      (by push_cast; exact horth_real.trans (by linarith))
  have hx_le : ∀ i : ι, |(x.2 i : ℝ)| ≤ X := fun i ↦ by
    simpa [B, b, x, Fintype.sum_sum_type, Matrix.one_apply] using hz_le (.inr i)
  have hx_norm : ‖x.2‖ ≤ X :=
    (pi_norm_le_iff_of_nonneg hX₀).mpr fun i ↦ by simpa [Int.norm_eq_abs] using hx_le i
  have hx2_ne : x.2 ≠ 0 := fun hx2 ↦ by
    have hx1 : x.1 = 0 := by
      have h := horth_int
      simp only [hx2, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, mul_eq_zero] at h
      exact h.resolve_left (by omega)
    exact hz_ne (funext fun r ↦ by
      cases r with | inl u => cases u; exact hx1 | inr i => exact congrFun hx2 i)
  -- Step 3: eliminate `q * x.1` against `-∑ x.2 i * p i` to bound the linear form.
  refine ⟨x, hx2_ne, hx_norm, horth_int, ?_⟩
  have horth_R : (q : ℝ) * x.1 + ∑ i : ι, (x.2 i : ℝ) * p i = 0 := by exact_mod_cast horth_int
  have hid : (q : ℝ) * ((x.1 : ℝ) + ∑ i : ι, (x.2 i : ℝ) * θ i) =
      ∑ i : ι, (x.2 i : ℝ) * ((q : ℝ) * θ i - p i) := by
    have hexpand : ∑ i : ι, (x.2 i : ℝ) * ((q : ℝ) * θ i - p i) =
        (q : ℝ) * ((x.1 : ℝ) + ∑ i : ι, (x.2 i : ℝ) * θ i) -
          ((q : ℝ) * x.1 + ∑ i : ι, (x.2 i : ℝ) * p i) := by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (q : ℝ), ← Finset.mul_sum]; ring
    linarith
  rw [le_div_iff₀ hqR, mul_comm _ (q : ℝ), ← abs_of_pos hqR, ← abs_mul, hid]
  calc |∑ i : ι, (x.2 i : ℝ) * ((q : ℝ) * θ i - p i)|
      ≤ ∑ i : ι, |(x.2 i : ℝ) * ((q : ℝ) * θ i - p i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, X * ε := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul (hx_le i) (hp i) (abs_nonneg _) hX₀
    _ = Fintype.card ι * X * ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end FiniteScale

/-! ### Khintchine's lower and upper transference inequalities -/

section TransferenceInequalities

private theorem exists_mem_linearFormApproximations_lt_norm_snd {ι : Type*} [Fintype ι]
    {θ : ι → ℝ} {w : ℝ} (hw : 0 < w) (hinf : (linearFormApproximations θ w).Infinite) (M : ℝ) :
    ∃ x ∈ linearFormApproximations θ w, M < ‖x.2‖ := by
  by_contra! hle
  set B : ℝ := max (1 + M * ∑ i : ι, |θ i|) M
  refine hinf ((isCompact_closedBall (0 : ℤ × (ι → ℤ)) B).finite_of_discrete.subset fun x hx ↦ ?_)
  obtain ⟨hpos, hbound⟩ := mem_linearFormApproximations.mp hx
  have hx_ne : x ≠ 0 := by rintro rfl; simp at hpos
  have hint : ∀ {k : ℤ}, k ≠ 0 → (1 : ℝ) ≤ ‖k‖ := fun hk ↦ by
    rw [Int.norm_eq_abs, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
  have hx1 : 1 ≤ ‖x‖ := by
    by_cases h1 : x.1 = 0
    · obtain ⟨i, hi⟩ : ∃ i, x.2 i ≠ 0 := by by_contra! h2; exact hx_ne (Prod.ext h1 (funext h2))
      exact (hint hi).trans ((norm_le_pi_norm x.2 i).trans (norm_snd_le x))
    · exact (hint h1).trans (norm_fst_le x)
  have hL1 : |(x.1 : ℝ) + ∑ i : ι, (x.2 i : ℝ) * θ i| ≤ 1 :=
    hbound.trans (Real.rpow_le_one_of_one_le_of_nonpos hx1 (neg_nonpos.mpr hw.le))
  exact mem_closedBall_zero_iff.mpr (norm_le_max_of_abs_add_sum_mul_le hL1 (hle x hx))

private theorem infinite_simultaneousApproximationDenominators_of_lt_khintchine {ι : Type*}
    [Fintype ι] {θ : ι → ℝ} {iStar : ι} (hiStar : Irrational (θ iStar)) {w v : ℝ} (hw_pos : 0 < w)
    (hv_pos : 0 < v) (hinf_w : (linearFormApproximations θ w).Infinite)
    (hvw : v < w / (((Fintype.card ι - 1 : ℕ) : ℝ) * w + Fintype.card ι)) :
    (simultaneousApproximationDenominators θ v).Infinite := by
  have : Nonempty ι := ⟨iStar⟩
  set n : ℕ := Fintype.card ι
  have hn : 1 ≤ n := Fintype.card_pos
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  -- Step 1: lower-bound `‖k θ_{i*}‖_ℤ` for `1 ≤ k ≤ N` by `εN > 0` via irrationality.
  have hk_pos : ∀ k ∈ Finset.Icc 1 N, 0 < |(k : ℝ) * θ iStar - round ((k : ℝ) * θ iStar)| :=
    fun k hk ↦ abs_pos.mpr <| sub_ne_zero.mpr <|
      (hiStar.natCast_mul (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1)).ne_int _
  set εN : ℝ :=
    if hNE : (Finset.Icc 1 N).Nonempty then
      (Finset.Icc 1 N).inf' hNE (fun k ↦ |(k : ℝ) * θ iStar - round ((k : ℝ) * θ iStar)|)
    else 1
  have hεN_pos : 0 < εN := by
    simp only [εN]; split_ifs with hNE
    exacts [(Finset.lt_inf'_iff hNE).mpr hk_pos, zero_lt_one]
  -- Step 2: pick a large linear-form solution `(x₀, x)` so `δ(X)` and `Q(X)` satisfy all regimes.
  have hgap : 0 < (w - v * (((n - 1 : ℕ) : ℝ) * w + n)) / n :=
    div_pos (by linarith [(lt_div_iff₀ (by positivity)).mp hvw]) hnR
  set cδ : ℝ := (2 : ℝ) ^ ((n : ℝ)⁻¹)
  set cQ : ℝ := 2 / cδ ^ (n - 1)
  have hcQ_pos : 0 < cQ := by positivity
  have hev1 : ∀ᶠ X : ℝ in atTop, cδ * X ^ (-(w / n)) < min 1 (εN / n) := by
    have h0 : Tendsto (fun X : ℝ ↦ cδ * X ^ (-(w / n))) atTop (nhds 0) := by
      simpa [mul_zero] using (tendsto_rpow_neg_atTop (div_pos hw_pos hnR)).const_mul cδ
    exact h0.eventually (gt_mem_nhds (lt_min zero_lt_one (div_pos hεN_pos hnR)))
  have hev2 : ∀ᶠ X : ℝ in atTop,
      (n : ℝ) * cδ * cQ ^ v * X ^ (-((w - v * (((n - 1 : ℕ) : ℝ) * w + n)) / n)) ≤ 1 := by
    have h0 : Tendsto
        (fun X : ℝ ↦ (n : ℝ) * cδ * cQ ^ v *
          X ^ (-((w - v * (((n - 1 : ℕ) : ℝ) * w + n)) / n))) atTop (nhds 0) := by
      simpa [mul_zero] using (tendsto_rpow_neg_atTop hgap).const_mul ((n : ℝ) * cδ * cQ ^ v)
    exact (h0.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℝ)).and (hev1.and hev2))
  obtain ⟨x, hx_mem, hx_gt⟩ := exists_mem_linearFormApproximations_lt_norm_snd hw_pos hinf_w M₀
  set X : ℝ := ‖x.2‖
  obtain ⟨hX1, hX_δ, hX_Q⟩ := hM₀ X hx_gt.le
  have hX_pos : 0 < X := zero_lt_one.trans_le hX1
  set δ : ℝ := (2 * X ^ (-w)) ^ ((n : ℝ)⁻¹)
  have hδ_eq : δ = cδ * X ^ (-(w / n)) := by
    rw [show δ = (2 * X ^ (-w)) ^ ((n : ℝ)⁻¹) from rfl,
      Real.mul_rpow zero_le_two (Real.rpow_nonneg hX_pos.le _), ← Real.rpow_mul hX_pos.le]
    congr 1; ring_nf
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := (hδ_eq ▸ hX_δ).trans_le (min_le_left _ _)
  have hnδ_lt : (n : ℝ) * δ < εN :=
    (lt_div_iff₀' hnR).mp ((hδ_eq ▸ hX_δ).trans_le (min_le_right _ _))
  set Q : ℝ := 2 * X / δ ^ (n - 1)
  have hQ_pos : 0 < Q := by positivity
  -- Step 3: apply finite-scale transference and force `q > N` and `|q θᵢ - pᵢ| ≤ q⁻ᵛ`.
  obtain ⟨q, p, hq1, hqQ, -, hp_bound⟩ :=
    exists_nat_abs_mul_sub_le_of_linearForm θ hX1 hδ_pos hδ_lt1 hQ_pos
      (le_of_eq (div_mul_cancel₀ (2 * X) (pow_ne_zero _ hδ_pos.ne')).symm)
  have hL_le : |(x.1 : ℝ) + ∑ j : ι, (x.2 j : ℝ) * θ j| ≤ X ^ (-w) :=
    (mem_linearFormApproximations.mp hx_mem).2.trans
      (Real.rpow_le_rpow_of_nonpos hX_pos (norm_snd_le x) (neg_nonpos.mpr hw_pos.le))
  have hQ_term : Q * X ^ (-w) / X = δ := by
    have hδ_pow_n : δ ^ n = 2 * X ^ (-w) := by
      rw [show δ = (2 * X ^ (-w)) ^ ((n : ℝ)⁻¹) from rfl, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hnR.ne', Real.rpow_one]
    have hsplit : δ ^ n = δ ^ (n - 1) * δ := by
      conv_lhs => rw [← Nat.sub_add_cancel hn]; rw [pow_succ]
    calc Q * X ^ (-w) / X = 2 * X ^ (-w) / δ ^ (n - 1) := by simp only [Q]; field_simp
      _ = δ := by rw [← hδ_pow_n, hsplit, mul_div_cancel_left₀ δ (pow_ne_zero _ hδ_pos.ne')]
  have hp_le_nδ : ∀ i : ι, |(q : ℝ) * θ i - p i| ≤ (n : ℝ) * δ := fun i ↦ by
    calc |(q : ℝ) * θ i - p i|
        ≤ Q * X ^ (-w) / X + (n - 1 : ℕ) * δ :=
            add_le_add_left (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hL_le hQ_pos.le) hX_pos.le) _ |>.trans' (hp_bound i)
      _ = (n : ℝ) * δ := by rw [hQ_term, Nat.cast_sub hn]; ring
  have hQ_eq : Q = cQ * X ^ ((((n - 1 : ℕ) : ℝ) * w + n) / n) := by
    rw [show Q = 2 * X / δ ^ (n - 1) from rfl, hδ_eq, mul_pow,
      ← Real.rpow_natCast (X ^ (-(w / n))) (n - 1), ← Real.rpow_mul hX_pos.le, ← div_mul_div_comm]
    congr 1
    conv_lhs => rw [div_eq_mul_inv, ← Real.rpow_neg hX_pos.le]; lhs; rw [← Real.rpow_one X]
    rw [← Real.rpow_add hX_pos]; congr 1; field_simp; ring
  have hnδ_le_Qv : (n : ℝ) * δ ≤ Q ^ (-v) := by
    rw [Real.rpow_neg hQ_pos.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hQ_pos v)]
    refine le_trans (le_of_eq ?_) hX_Q
    rw [hδ_eq, hQ_eq, Real.mul_rpow hcQ_pos.le (by positivity), ← Real.rpow_mul hX_pos.le]
    calc (n : ℝ) * (cδ * X ^ (-(w / n))) * (cQ ^ v * X ^ ((((n - 1 : ℕ) : ℝ) * w + n) / n * v))
        = (n : ℝ) * cδ * cQ ^ v *
            (X ^ (-(w / n)) * X ^ ((((n - 1 : ℕ) : ℝ) * w + n) / n * v)) := by ring
      _ = (n : ℝ) * cδ * cQ ^ v * X ^ (-((w - v * (((n - 1 : ℕ) : ℝ) * w + n)) / n)) := by
          rw [← Real.rpow_add hX_pos]; congr 2; ring
  refine ⟨q, mem_simultaneousApproximationDenominators.mpr ⟨hq1, p, fun i ↦ ?_⟩, ?_⟩
  · exact (hp_le_nδ i).trans (hnδ_le_Qv.trans
      (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hq1) hqQ (neg_nonpos.mpr hv_pos.le)))
  · by_contra! hqN
    have hmem_Icc : q ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hq1, hqN⟩
    have hNE : (Finset.Icc 1 N).Nonempty := ⟨q, hmem_Icc⟩
    have hinf_le : εN ≤ |(q : ℝ) * θ iStar - round ((q : ℝ) * θ iStar)| := by
      simp only [εN, hNE, ↓reduceDIte]; exact Finset.inf'_le _ hmem_Icc
    exact hnδ_lt.not_ge ((hinf_le.trans (round_le _ (p iStar))).trans (hp_le_nδ iStar))

/-- **Khintchine's lower transference inequality (unconditional).** For any nonempty finite family
`θ : ι → ℝ`, `khintchineLower (Fintype.card ι) (linearFormExponent θ) ≤ simultaneousExponent θ`. -/
theorem khintchineLower_linearFormExponent_le_simultaneousExponent {ι : Type*} [Fintype ι]
    [Nonempty ι] (θ : ι → ℝ) :
    khintchineLower (Fintype.card ι) (linearFormExponent θ) ≤ simultaneousExponent θ := by
  by_cases hirr : ∃ i : ι, Irrational (θ i)
  swap
  · rw [simultaneousExponent_eq_top_of_forall_rat fun i ↦ by
      simpa [Irrational] using not_exists.mp hirr i]
    exact le_top
  obtain ⟨iStar, hiStar⟩ := hirr
  refine le_of_forall_lt fun c hc ↦ ?_
  rcases eq_or_ne c 0 with rfl | hc0
  · exact lt_of_lt_of_le (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))
      (inv_card_le_simultaneousExponent θ)
  have hct : c ≠ ⊤ := hc.ne_top
  have hv_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hct
  rw [← ENNReal.ofReal_toReal hct] at hc ⊢
  obtain ⟨w, hw_pos, hw_lt, hvw⟩ := exists_lt_khintchineLower_of_lt Fintype.card_pos hv_pos hc
  obtain ⟨v', hvv', hv'w⟩ := exists_between hvw
  have hv'_pos : 0 < v' := hv_pos.trans hvv'
  calc ENNReal.ofReal c.toReal
      < ENNReal.ofReal v' := (ENNReal.ofReal_lt_ofReal_iff hv'_pos).mpr hvv'
    _ ≤ simultaneousExponent θ := le_simultaneousExponent_of_infinite
          (infinite_simultaneousApproximationDenominators_of_lt_khintchine hiStar hw_pos hv'_pos
            (infinite_linearFormApproximations_of_lt hw_lt) hv'w)

/-- Finite-real specialization of Khintchine's lower transference inequality for `w ≥ 0` with
`ENNReal.ofReal w ≤ linearFormExponent θ`. -/
theorem ofReal_div_le_simultaneousExponent_of_le_linearFormExponent {ι : Type*} [Fintype ι]
    [Nonempty ι] {θ : ι → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (hle : ENNReal.ofReal w ≤ linearFormExponent θ) :
    ENNReal.ofReal (w / (((Fintype.card ι - 1 : ℕ) : ℝ) * w + Fintype.card ι)) ≤
      simultaneousExponent θ := by
  rw [← khintchineLower_ofReal Fintype.card_pos hw]
  exact (khintchineLower_le_khintchineLower hle).trans
    (khintchineLower_linearFormExponent_le_simultaneousExponent θ)

/-- Infinite-exponent specialization of Khintchine's lower transference inequality: when `2 ≤ n`
and `linearFormExponent θ = ⊤`, `((n - 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ simultaneousExponent θ`. -/
theorem inv_card_sub_one_le_simultaneousExponent_of_linearFormExponent_eq_top {ι : Type*}
    [Fintype ι] {θ : ι → ℝ} (hn : 2 ≤ Fintype.card ι) (hw : linearFormExponent θ = ⊤) :
    ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ simultaneousExponent θ := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have h := khintchineLower_linearFormExponent_le_simultaneousExponent θ
  rwa [hw, khintchineLower_top_of_two_le hn] at h

private theorem infinite_linearFormApproximations_of_lt_upper {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ι → ℝ} (hθ : ∀ x : ℤ × (ι → ℤ), (x.1 : ℝ) + ∑ i, (x.2 i : ℝ) * θ i = 0 → x = 0)
    {v u : ℝ} (hv_pos : 0 < v) (hu_pos : 0 < u)
    (hinf_v : (simultaneousApproximationDenominators θ v).Infinite)
    (huv : u < ((Fintype.card ι - 1 : ℕ) : ℝ) + Fintype.card ι * v) :
    (linearFormApproximations θ u).Infinite := by
  set n : ℕ := Fintype.card ι
  have hn : 1 ≤ n := Fintype.card_pos
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  intro hfin_u
  -- Step 1: assuming finiteness, extract the minimal positive linear-form gap `ρ`.
  obtain ⟨ρ, hρ_pos, hρ_min⟩ :
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ linearFormApproximations θ u,
        ρ ≤ |(x.1 : ℝ) + ∑ i : ι, (x.2 i : ℝ) * θ i| := by
    by_cases hNE : (linearFormApproximations θ u).Nonempty
    · obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := Set.exists_min_image (linearFormApproximations θ u)
        (fun x ↦ |(x.1 : ℝ) + ∑ i : ι, (x.2 i : ℝ) * θ i|) hfin_u hNE
      exact ⟨_, (mem_linearFormApproximations.mp hx₀_mem).1, hx₀_min⟩
    · exact ⟨1, zero_lt_one, fun x hx ↦ (hNE ⟨x, hx⟩).elim⟩
  -- Step 2: select a sufficiently large denominator `q ∈ 𝒟_sim(θ, v)`.
  set Cθ : ℝ := 1 + ∑ i : ι, |θ i|
  have hCθ1 : 1 ≤ Cθ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  set c₄ : ℝ := (4 : ℝ) ^ ((n : ℝ)⁻¹)
  set γ₁ : ℝ := (((n - 1 : ℕ) : ℝ) + n * v) / n
  have hγ₁_pos : 0 < γ₁ := by positivity
  set γ₂ : ℝ := (((n - 1 : ℕ) : ℝ) + n * v - u) / n
  have hγ₂_pos : 0 < γ₂ := div_pos (by linarith) hnR
  have hev1 : ∀ᶠ q : ℕ in atTop, (n : ℝ) * c₄ * (q : ℝ) ^ (-γ₁) < min 1 ρ := by
    have h0 : Tendsto (fun q : ℕ ↦ (n : ℝ) * c₄ * (q : ℝ) ^ (-γ₁)) atTop (nhds 0) := by
      simpa [mul_zero] using
        ((tendsto_rpow_neg_atTop hγ₁_pos).comp tendsto_natCast_atTop_atTop).const_mul ((n : ℝ) * c₄)
    exact h0.eventually (gt_mem_nhds (lt_min zero_lt_one hρ_pos))
  have hev2 : ∀ᶠ q : ℕ in atTop,
      (n : ℝ) * c₄ * (Cθ * c₄) ^ u * (q : ℝ) ^ (-γ₂) ≤ 1 := by
    have h0 : Tendsto
        (fun q : ℕ ↦ (n : ℝ) * c₄ * (Cθ * c₄) ^ u * (q : ℝ) ^ (-γ₂)) atTop (nhds 0) := by
      simpa [mul_zero] using
        ((tendsto_rpow_neg_atTop hγ₂_pos).comp tendsto_natCast_atTop_atTop).const_mul
          ((n : ℝ) * c₄ * (Cθ * c₄) ^ u)
    exact (h0.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  obtain ⟨q, ⟨hq_small, hq_u⟩, hq_mem⟩ :=
    ((hev1.and hev2).and_frequently (Nat.frequently_atTop_iff_infinite.mpr hinf_v)).exists
  obtain ⟨hq_pos, p, hp⟩ := mem_simultaneousApproximationDenominators.mp hq_mem
  have hqR_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  -- Step 3: apply finite-scale transference to produce `x ∈ ℒ(θ, u)` contradicting `ρ`.
  set X : ℝ := (4 * (q : ℝ)) ^ ((n : ℝ)⁻¹)
  have hX1 : 1 ≤ X := Real.one_le_rpow
    (by linarith [show (1 : ℝ) ≤ q by exact_mod_cast hq_pos]) (by positivity)
  have hX_pow : X ^ n = 4 * (q : ℝ) := by
    rw [show X = (4 * (q : ℝ)) ^ ((n : ℝ)⁻¹) from rfl, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hnR.ne', Real.rpow_one]
  obtain ⟨x, hx2_ne, hx_norm, -, hL_le⟩ :=
    exists_ne_zero_abs_add_sum_mul_le_of_simultaneous θ hq_pos p hp hX1 (η := 1 / 2)
      (by norm_num) (by norm_num) (by rw [hX_pow]; linarith)
  have hX_eq : X = c₄ * (q : ℝ) ^ ((n : ℝ)⁻¹) := Real.mul_rpow (by positivity) hqR_pos.le
  have hL_pos : 0 < |(x.1 : ℝ) + ∑ i : ι, (x.2 i : ℝ) * θ i| :=
    abs_pos.mpr fun h0 ↦ hx2_ne (congrArg Prod.snd (hθ x h0))
  have hterm_eq : (n : ℝ) * X * (q : ℝ) ^ (-v) / q = (n : ℝ) * c₄ * (q : ℝ) ^ (-γ₁) := by
    have hexp : (q : ℝ) ^ ((n : ℝ)⁻¹) * (q : ℝ) ^ (-v) / q = (q : ℝ) ^ (-γ₁) := by
      conv_lhs => rw [div_eq_mul_inv, ← Real.rpow_neg_one (q : ℝ), ← Real.rpow_add hqR_pos,
        ← Real.rpow_add hqR_pos]
      congr 1; simp only [γ₁]; rw [Nat.cast_sub hn]; field_simp; ring
    calc (n : ℝ) * X * (q : ℝ) ^ (-v) / q
        = (n : ℝ) * c₄ * ((q : ℝ) ^ ((n : ℝ)⁻¹) * (q : ℝ) ^ (-v) / q) := by rw [hX_eq]; ring
      _ = (n : ℝ) * c₄ * (q : ℝ) ^ (-γ₁) := by rw [hexp]
  have hL_bound1 : |(x.1 : ℝ) + ∑ i : ι, (x.2 i : ℝ) * θ i| < min 1 ρ :=
    (hL_le.trans_eq hterm_eq).trans_lt hq_small
  have hx_full_norm : ‖x‖ ≤ Cθ * X := by
    refine (norm_le_max_of_abs_add_sum_mul_le (hL_bound1.le.trans (min_le_left _ _)) hx_norm).trans
      (max_le ?_ (le_mul_of_one_le_left (zero_le_one.trans hX1) hCθ1))
    simp only [Cθ]; nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (θ i)]
  have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun hx0 ↦ hx2_ne (congrArg Prod.snd hx0)
  have hL_le_rpow : (n : ℝ) * c₄ * (q : ℝ) ^ (-γ₁) ≤ (Cθ * X) ^ (-u) := by
    rw [Real.rpow_neg (x := Cθ * X) (by positivity), ← one_div,
      le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) u)]
    refine le_trans (le_of_eq ?_) hq_u
    rw [hX_eq, ← mul_assoc Cθ c₄, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hqR_pos.le]
    calc (n : ℝ) * c₄ * (q : ℝ) ^ (-γ₁) * ((Cθ * c₄) ^ u * (q : ℝ) ^ ((n : ℝ)⁻¹ * u))
        = (n : ℝ) * c₄ * (Cθ * c₄) ^ u * ((q : ℝ) ^ (-γ₁) * (q : ℝ) ^ ((n : ℝ)⁻¹ * u)) := by ring
      _ = (n : ℝ) * c₄ * (Cθ * c₄) ^ u * (q : ℝ) ^ (-γ₂) := by
          rw [← Real.rpow_add hqR_pos]; congr 2; simp only [γ₁, γ₂]; field_simp; ring
  have hx_mem_u : x ∈ linearFormApproximations θ u :=
    mem_linearFormApproximations.mpr ⟨hL_pos, (hL_le.trans_eq hterm_eq).trans
      (hL_le_rpow.trans
        (Real.rpow_le_rpow_of_nonpos hx_norm_pos hx_full_norm (neg_nonpos.mpr hu_pos.le)))⟩
  exact (hL_bound1.trans_le (min_le_right _ _)).not_ge (hρ_min x hx_mem_u)

/-- **Khintchine's upper transference inequality.** If `1` and `(θᵢ)ᵢ` satisfy no nontrivial integer
linear relation, `((n - 1 : ℕ) : ℝ≥0∞) + n * simultaneousExponent θ ≤ linearFormExponent θ`. -/
theorem add_card_mul_simultaneousExponent_le_linearFormExponent {ι : Type*} [Fintype ι]
    [Nonempty ι] {θ : ι → ℝ}
    (hθ : ∀ x : ℤ × (ι → ℤ), (x.1 : ℝ) + ∑ i, (x.2 i : ℝ) * θ i = 0 → x = 0) :
    ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) + Fintype.card ι * simultaneousExponent θ ≤
      linearFormExponent θ := by
  set n : ℕ := Fintype.card ι
  have hn : 1 ≤ n := Fintype.card_pos
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hω_pos : 0 < simultaneousExponent θ :=
    lt_of_lt_of_le (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n))
      (inv_card_le_simultaneousExponent θ)
  refine le_of_forall_lt fun c hc ↦ ?_
  rcases eq_or_ne c 0 with rfl | hc0
  · exact lt_of_lt_of_le (Nat.cast_pos.mpr hn) (card_le_linearFormExponent hθ)
  have hct : c ≠ ⊤ := hc.ne_top
  set u : ℝ := c.toReal
  have hu_pos : 0 < u := ENNReal.toReal_pos hc0 hct
  rw [← ENNReal.ofReal_toReal hct] at hc ⊢
  obtain ⟨v, hv_pos, hv_lt, huv⟩ :
      ∃ v : ℝ, 0 < v ∧ ENNReal.ofReal v < simultaneousExponent θ ∧
        u < ((n - 1 : ℕ) : ℝ) + n * v := by
    rcases eq_or_ne (simultaneousExponent θ) ⊤ with htop | hfin
    · refine ⟨u + 1, by linarith, htop ▸ ENNReal.ofReal_lt_top, ?_⟩
      have hm_nn : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
    · set ω₀ : ℝ := (simultaneousExponent θ).toReal
      have hω₀_pos : 0 < ω₀ := ENNReal.toReal_pos hω_pos.ne' hfin
      have hc' : ENNReal.ofReal u < ENNReal.ofReal (((n - 1 : ℕ) : ℝ) + n * ω₀) := by
        rwa [ENNReal.ofReal_add (Nat.cast_nonneg _) (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
          ENNReal.ofReal_toReal hfin]
      have hu_lt := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hc'
      have hdiv_lt : (u - ((n - 1 : ℕ) : ℝ)) / n < ω₀ := (div_lt_iff₀ hnR).mpr (by linarith)
      obtain ⟨v, hv_low, hv_high⟩ := exists_between (max_lt hω₀_pos hdiv_lt)
      refine ⟨v, (le_max_left (0 : ℝ) _).trans_lt hv_low, ?_, ?_⟩
      · rw [← ENNReal.ofReal_toReal hfin]; exact (ENNReal.ofReal_lt_ofReal_iff hω₀_pos).mpr hv_high
      · have h1 : (u - ((n - 1 : ℕ) : ℝ)) / n < v := (le_max_right (0 : ℝ) _).trans_lt hv_low
        linarith [(div_lt_iff₀ hnR).mp h1]
  obtain ⟨u', huu', hu'v⟩ := exists_between huv
  have hu'_pos : 0 < u' := hu_pos.trans huu'
  calc ENNReal.ofReal u < ENNReal.ofReal u' := (ENNReal.ofReal_lt_ofReal_iff hu'_pos).mpr huu'
    _ ≤ linearFormExponent θ := le_linearFormExponent_of_infinite
          (infinite_linearFormApproximations_of_lt_upper hθ hv_pos hu'_pos
            (infinite_simultaneousApproximationDenominators_of_lt_simultaneousExponent hv_lt) hu'v)

/-- The triviality of integer linear relations among `1` and `(θᵢ)ᵢ` is equivalent to
`ℚ`-linear independence of the combined family `Sum.elim (fun _ : Unit ↦ (1 : ℝ)) θ`. -/
theorem intLinearRel_trivial_iff_linearIndependent_rat {ι : Type*} [Fintype ι] (θ : ι → ℝ) :
    (∀ x : ℤ × (ι → ℤ), (x.1 : ℝ) + ∑ i, (x.2 i : ℝ) * θ i = 0 → x = 0) ↔
      LinearIndependent ℚ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) θ) := by
  classical
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h g hg
    set D : ℕ := ∏ s : Unit ⊕ ι, (g s).den
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr <|
      Finset.prod_ne_zero_iff.mpr fun s _ ↦ (g s).den_nz
    set c : Unit ⊕ ι → ℤ := fun r ↦
      (g r).num * ((∏ s ∈ Finset.univ.erase r, (g s).den : ℕ) : ℤ)
    have hc_eq : ∀ r : Unit ⊕ ι, (c r : ℚ) = (D : ℚ) * g r := fun r ↦ by
      have hden : (D : ℚ) = ((g r).den : ℚ) * ∏ s ∈ Finset.univ.erase r, ((g s).den : ℚ) := by
        simp only [D, Nat.cast_prod]
        exact (Finset.mul_prod_erase Finset.univ (fun s ↦ ((g s).den : ℚ))
          (Finset.mem_univ r)).symm
      calc (c r : ℚ)
          = ((g r).num : ℚ) * ∏ s ∈ Finset.univ.erase r, ((g s).den : ℚ) := by
              simp [c, Nat.cast_prod]
        _ = ((g r).den : ℚ) * g r * ∏ s ∈ Finset.univ.erase r, ((g s).den : ℚ) := by
              rw [Rat.den_mul_eq_num]
        _ = (D : ℚ) * g r := by rw [hden]; ring
    have hc_real : ∀ r : Unit ⊕ ι, (c r : ℝ) = (D : ℝ) * (g r : ℝ) := fun r ↦ by
      have hq : ((c r : ℚ) : ℝ) = (((D : ℚ) * g r : ℚ) : ℝ) :=
        congrArg ((↑) : ℚ → ℝ) (hc_eq r)
      simpa using hq
    have hx_sum : (c (.inl ()) : ℝ) + ∑ i : ι, (c (.inr i) : ℝ) * θ i = 0 := by
      have hg' : (g (.inl ()) : ℝ) + ∑ i : ι, (g (.inr i) : ℝ) * θ i = 0 := by
        simpa [Fintype.sum_sum_type, Rat.smul_def] using hg
      calc (c (.inl ()) : ℝ) + ∑ i : ι, (c (.inr i) : ℝ) * θ i
          = (D : ℝ) * (g (.inl ()) : ℝ) + ∑ i : ι, (D : ℝ) * (g (.inr i) : ℝ) * θ i := by
              simp [hc_real]
        _ = (D : ℝ) * ((g (.inl ()) : ℝ) + ∑ i : ι, (g (.inr i) : ℝ) * θ i) := by
              simp [mul_add, Finset.mul_sum, mul_assoc]
        _ = 0 := by rw [hg', mul_zero]
    have hx0 := h (c (.inl ()), fun i ↦ c (.inr i)) hx_sum
    intro r
    have hcr : c r = 0 := by
      cases r with
      | inl u => cases u; exact congrArg Prod.fst hx0
      | inr i => exact congrFun (congrArg Prod.snd hx0) i
    have hmul : (D : ℚ) * g r = 0 := by rw [← hc_eq r, hcr, Int.cast_zero]
    exact (mul_eq_zero.mp hmul).resolve_left hD_ne
  · intro h x hx
    set g : Unit ⊕ ι → ℚ := Sum.elim (fun _ ↦ (x.1 : ℚ)) (fun i ↦ (x.2 i : ℚ))
    have hg : ∑ r : Unit ⊕ ι, g r • Sum.elim (fun _ : Unit ↦ (1 : ℝ)) θ r = 0 := by
      simpa [g, Fintype.sum_sum_type, Rat.smul_def] using hx
    have hg0 := h g hg
    have hx1 : x.1 = 0 := by simpa [g] using hg0 (.inl ())
    have hx2 : ∀ i : ι, x.2 i = 0 := fun i ↦ by simpa [g] using hg0 (.inr i)
    exact Prod.ext hx1 (funext hx2)

/-- **Khintchine's upper transference inequality (canonical `LinearIndependent ℚ` form).**
If `1` and `(θᵢ)ᵢ` are `ℚ`-linearly independent, then
`((n - 1 : ℕ) : ℝ≥0∞) + n * simultaneousExponent θ ≤ linearFormExponent θ`. -/
theorem add_card_mul_simultaneousExponent_le_linearFormExponent_of_linearIndependent
    {ι : Type*} [Fintype ι] [Nonempty ι] {θ : ι → ℝ}
    (hθ : LinearIndependent ℚ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) θ)) :
    ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) + Fintype.card ι * simultaneousExponent θ ≤
      linearFormExponent θ :=
  add_card_mul_simultaneousExponent_le_linearFormExponent
    ((intLinearRel_trivial_iff_linearIndependent_rat θ).mpr hθ)

/-! ### Extremal exponent corollaries -/

/-- **Extremal Dirichlet equality under `ℚ`-linear independence.**
For a nonempty finite family `θ : ι → ℝ` such that `1` and `(θᵢ)ᵢ` satisfy no nontrivial integer
linear relation, `simultaneousExponent θ = (Fintype.card ι : ℝ≥0∞)⁻¹` if and only if
`linearFormExponent θ = Fintype.card ι`. -/
theorem simultaneousExponent_eq_inv_card_iff {ι : Type*} [Fintype ι] [Nonempty ι] {θ : ι → ℝ}
    (hθ : ∀ x : ℤ × (ι → ℤ), (x.1 : ℝ) + ∑ i, (x.2 i : ℝ) * θ i = 0 → x = 0) :
    simultaneousExponent θ = (Fintype.card ι : ℝ≥0∞)⁻¹ ↔
      linearFormExponent θ = Fintype.card ι := by
  set n : ℕ := Fintype.card ι
  have hn : 1 ≤ n := Fintype.card_pos
  constructor
  · intro hω
    refine le_antisymm ?_ (card_le_linearFormExponent hθ)
    rw [← khintchineLower_le_iff hn, khintchineLower_natCast_self, ← hω]
    exact khintchineLower_linearFormExponent_le_simultaneousExponent θ
  · intro hw
    refine le_antisymm ?_ (inv_card_le_simultaneousExponent θ)
    have hup := add_card_mul_simultaneousExponent_le_linearFormExponent hθ
    rw [hw] at hup
    conv_rhs at hup => rw [show (n : ℝ≥0∞) = ((n - 1 : ℕ) : ℝ≥0∞) + 1 by norm_cast; omega]
    rw [ENNReal.add_le_add_iff_left (ENNReal.natCast_ne_top _)] at hup
    have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    calc simultaneousExponent θ
        = (n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) * simultaneousExponent θ) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hn0 hnt, one_mul]
      _ ≤ (n : ℝ≥0∞)⁻¹ * 1 := mul_le_mul_of_nonneg_left hup zero_le
      _ = (n : ℝ≥0∞)⁻¹ := mul_one _

/-- Under `ℚ`-linear independence of `1` and `(θᵢ)ᵢ`, `simultaneousExponent θ = ⊤` implies
`linearFormExponent θ = ⊤`. -/
theorem linearFormExponent_eq_top_of_simultaneousExponent_eq_top {ι : Type*} [Fintype ι]
    [Nonempty ι] {θ : ι → ℝ}
    (hθ : ∀ x : ℤ × (ι → ℤ), (x.1 : ℝ) + ∑ i, (x.2 i : ℝ) * θ i = 0 → x = 0)
    (hω : simultaneousExponent θ = ⊤) :
    linearFormExponent θ = ⊤ := by
  have hup := add_card_mul_simultaneousExponent_le_linearFormExponent hθ
  have hn0 : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hω, ENNReal.mul_top hn0, add_top, top_le_iff] at hup; exact hup

/-- In dimension `1` (`Fintype.card ι = 1`), under `ℚ`-linear independence of `1` and `θ`,
`simultaneousExponent θ = ⊤` is equivalent to `linearFormExponent θ = ⊤`. -/
theorem simultaneousExponent_eq_top_iff_linearFormExponent_eq_top_of_card_eq_one {ι : Type*}
    [Fintype ι] {θ : ι → ℝ} (hcard : Fintype.card ι = 1)
    (hθ : ∀ x : ℤ × (ι → ℤ), (x.1 : ℝ) + ∑ i, (x.2 i : ℝ) * θ i = 0 → x = 0) :
    simultaneousExponent θ = ⊤ ↔ linearFormExponent θ = ⊤ := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  refine ⟨linearFormExponent_eq_top_of_simultaneousExponent_eq_top hθ, fun hw ↦ ?_⟩
  have hlow := khintchineLower_linearFormExponent_le_simultaneousExponent θ
  rwa [hcard, hw, khintchineLower_one, top_le_iff] at hlow

end TransferenceInequalities

/-! ### Concrete realizations and sharpness examples -/

section Realizations

open Polynomial

private theorem int_linearIndependent_singleton_of_irrational {ξ : ℝ} (hξ : Irrational ξ) :
    ∀ x : ℤ × (Fin 1 → ℤ), (x.1 : ℝ) + ∑ i, (x.2 i : ℝ) * ![ξ] i = 0 → x = 0 := by
  intro x hx
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hx
  have hx2 : x.2 0 = 0 := by
    by_contra hne
    have hneR : (x.2 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
    have hrat : ξ = ((-x.1 : ℚ) / (x.2 0 : ℚ) : ℚ) := by push_cast; field_simp; linarith
    exact hξ ⟨(-x.1 : ℚ) / (x.2 0 : ℚ), hrat.symm⟩
  have hx1 : x.1 = 0 := by
    simp only [hx2, Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at hx; exact hx
  exact Prod.ext hx1 (funext fun i ↦ by fin_cases i; exact hx2)

/-- Badly approximable singleton `![√2]`: both dual exponents equal `1`. -/
theorem simultaneousExponent_singleton_sqrt_two_and_linearFormExponent :
    simultaneousExponent ![√2] = 1 ∧ linearFormExponent ![√2] = 1 := by
  have hsim := badlyApproximable_sqrt_two.simultaneousExponent_eq_one
  have hiff := simultaneousExponent_eq_inv_card_iff
    (int_linearIndependent_singleton_of_irrational irrational_sqrt_two)
  exact ⟨hsim, by simpa [Fintype.card_fin] using hiff.mp (by simpa [Fintype.card_fin] using hsim)⟩

/-- Liouville singleton `![liouvilleNumber 10]`: both dual exponents equal `⊤`. -/
theorem simultaneousExponent_singleton_liouvilleNumber_ten_and_linearFormExponent :
    simultaneousExponent ![liouvilleNumber 10] = ⊤ ∧
      linearFormExponent ![liouvilleNumber 10] = ⊤ := by
  have hL : Liouville (liouvilleNumber 10) := liouville_liouvilleNumber (by norm_num)
  have hlin := (linearFormExponent_eq_top_iff _).mpr hL
  exact ⟨(simultaneousExponent_eq_top_iff_linearFormExponent_eq_top_of_card_eq_one
    (Fintype.card_fin 1) (int_linearIndependent_singleton_of_irrational hL.irrational)).mpr hlin,
    hlin⟩

/-- Two-dimensional realization `![liouvilleNumber 10, √2]` on `Fin 2 → ℝ`:
(1) `1`, `liouvilleNumber 10`, and `√2` satisfy no nontrivial integer linear relation;
(2) `linearFormExponent ![liouvilleNumber 10, √2] = ⊤`;
(3) `simultaneousExponent ![liouvilleNumber 10, √2] = 1`, attaining `((2 - 1 : ℕ) : ℝ≥0∞)⁻¹ = 1`
and separating `linearFormExponent θ = ⊤` from `simultaneousExponent θ = ⊤` in dimension `2`. -/
theorem exponents_pair_liouvilleNumber_ten_sqrt_two :
    (∀ x : ℤ × (Fin 2 → ℤ),
        (x.1 : ℝ) + ∑ i, (x.2 i : ℝ) * ![liouvilleNumber 10, √2] i = 0 → x = 0) ∧
      linearFormExponent ![liouvilleNumber 10, √2] = ⊤ ∧
      simultaneousExponent ![liouvilleNumber 10, √2] = 1 := by
  set L : ℝ := liouvilleNumber 10
  have hL : Liouville L := liouville_liouvilleNumber (by norm_num)
  -- Step 1: prove `ℚ`-linear independence of `(1, L, √2)` via transcendence of `L`.
  have hind : ∀ x : ℤ × (Fin 2 → ℤ),
      (x.1 : ℝ) + ∑ i, (x.2 i : ℝ) * ![L, √2] i = 0 → x = 0 := by
    intro x hx
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hx
    have hx0 : x.2 0 = 0 := by
      by_contra h0
      set P : ℤ[X] :=
        C (x.2 0 ^ 2) * X ^ 2 + C (2 * x.1 * x.2 0) * X + C (x.1 ^ 2 - 2 * x.2 1 ^ 2)
      have hP_ne : P ≠ 0 := fun hP0 ↦ pow_ne_zero 2 h0 <| by
        have hc2 : P.coeff 2 = x.2 0 ^ 2 := by
          simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one, coeff_X,
            add_zero, coeff_C, OfNat.ofNat_ne_zero]; norm_num
        rw [hP0, coeff_zero] at hc2; exact hc2.symm
      have hP_eval : aeval L P = 0 := by
        have hsq : ((x.1 : ℝ) + (x.2 0 : ℝ) * L) ^ 2 = 2 * (x.2 1 : ℝ) ^ 2 := by
          have hlin : (x.1 : ℝ) + (x.2 0 : ℝ) * L = -((x.2 1 : ℝ) * √2) := by linarith
          rw [hlin, neg_sq, mul_pow, Real.sq_sqrt zero_le_two]; ring
        have hev : aeval L P = (x.2 0 : ℝ) ^ 2 * L ^ 2 + 2 * (x.1 : ℝ) * (x.2 0 : ℝ) * L +
            ((x.1 : ℝ) ^ 2 - 2 * (x.2 1 : ℝ) ^ 2) := by
          simp only [P, map_add, map_mul, map_pow, map_sub, map_intCast, map_ofNat, aeval_X,
            eq_intCast]
        rw [hev]; linarith
      exact hL.transcendental ⟨P, hP_ne, hP_eval⟩
    have hx' : (x.1 : ℝ) + ∑ i, (x.2 1 : ℝ) * ![√2] i = 0 := by
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
      simp only [hx0, Int.cast_zero, zero_mul, zero_add] at hx; exact hx
    have hpair := int_linearIndependent_singleton_of_irrational irrational_sqrt_two
      (x.1, fun _ ↦ x.2 1) hx'
    have hx1_0 : x.1 = 0 := congrArg Prod.fst hpair
    have hx2_1 : x.2 1 = 0 := congrFun (congrArg Prod.snd hpair) 0
    refine Prod.ext hx1_0 (funext fun i ↦ ?_)
    fin_cases i <;> assumption
  -- Step 2: lower-bound `w(L, √2)` by projection to `L`.
  have hlin : linearFormExponent ![L, √2] = ⊤ := by
    have hcomp := linearFormExponent_comp_le ![L, √2] (fun _ : Fin 1 ↦ 0)
    have heq : ![L, √2] ∘ (fun _ : Fin 1 ↦ (0 : Fin 2)) = ![L] := by ext i; fin_cases i; rfl
    rwa [heq, simultaneousExponent_singleton_liouvilleNumber_ten_and_linearFormExponent.2,
      top_le_iff] at hcomp
  -- Step 3: pinpoint `ω(L, √2) = 1` between projection to `√2` and lower transference.
  have hsim : simultaneousExponent ![L, √2] = 1 := le_antisymm
    ((simultaneousExponent_le_comp ![L, √2] (fun _ : Fin 1 ↦ (1 : Fin 2))).trans_eq <| by
      rw [show ![L, √2] ∘ (fun _ : Fin 1 ↦ (1 : Fin 2)) = ![√2] by ext i; fin_cases i; rfl]
      exact simultaneousExponent_singleton_sqrt_two_and_linearFormExponent.1)
    (by simpa [Fintype.card_fin] using
      inv_card_sub_one_le_simultaneousExponent_of_linearFormExponent_eq_top (by simp) hlin)
  exact ⟨hind, hlin, hsim⟩

/-- Two-dimensional cubic irrational realization `![2 ^ (1/3), 2 ^ (2/3)]` on `Fin 2 → ℝ`:
`1, 2 ^ (1/3), 2 ^ (2/3)` satisfy no nontrivial integer linear relation, and Khintchine's
extremal equivalence yields `simultaneousExponent = 2⁻¹` and `linearFormExponent = 2`. -/
theorem exponents_pair_cubeRootTwo :
    let ξ : ℝ := (2 : ℝ) ^ ((3 : ℝ)⁻¹)
    (∀ x : ℤ × (Fin 2 → ℤ), (x.1 : ℝ) + ∑ i, (x.2 i : ℝ) * ![ξ, ξ ^ 2] i = 0 → x = 0) ∧
      simultaneousExponent ![ξ, ξ ^ 2] = (2 : ℝ≥0∞)⁻¹ ∧
      linearFormExponent ![ξ, ξ ^ 2] = 2 := by
  intro ξ
  -- Step 1: establish irrationality of `ξ = 2^(1/3)` and `natDegree (minpoly ℚ ξ) = 3`.
  have hξ_cube : ξ ^ 3 = 2 := by
    rw [show ξ = (2 : ℝ) ^ ((3 : ℝ)⁻¹) from rfl, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two]; norm_num
  have hξ_irr : Irrational ξ := by
    simpa [one_div] using irrational_nrt_of_notint_nrt 3 2 (by exact_mod_cast hξ_cube)
      (fun ⟨m, hm⟩ ↦ by
        have hm3 : m * m * m = 2 := by
          have hmR : (m : ℝ) ^ 3 = 2 := hm.symm ▸ hξ_cube
          simpa [pow_succ] using (by exact_mod_cast hmR : m ^ 3 = 2)
        rcases le_or_gt m 0 with hm0 | hm0; · nlinarith
        rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr hm0) with h1 | hm2
        · subst h1; omega
        · nlinarith) (by omega)
  set P : ℚ[X] := X ^ 3 - C 2
  have hP_monic : P.Monic := monic_X_pow_sub_C (2 : ℚ) (by omega)
  have hP_deg : P.natDegree = 3 := natDegree_X_pow_sub_C (n := 3) (a := (2 : ℚ))
  have hP_aeval : aeval ξ P = 0 := by simp [P, hξ_cube]
  have hint : IsIntegral ℚ ξ := ⟨P, hP_monic, hP_aeval⟩
  have hdeg_min : (minpoly ℚ ξ).natDegree = 3 := by
    obtain ⟨G, hFG⟩ := minpoly.dvd ℚ ξ hP_aeval
    have hM_monic : (minpoly ℚ ξ).Monic := minpoly.monic hint
    have hG_ne : G ≠ 0 := fun h0 ↦ hP_monic.ne_zero (by simp [hFG, h0])
    have hsum : (minpoly ℚ ξ).natDegree + G.natDegree = 3 := by
      have hmul := Polynomial.natDegree_mul hM_monic.ne_zero hG_ne
      rw [← hFG, hP_deg] at hmul; exact hmul.symm
    have hM_gt1 : 1 < (minpoly ℚ ξ).natDegree := by
      have hpos : 0 < (minpoly ℚ ξ).natDegree := minpoly.natDegree_pos hint
      by_contra! hle1
      have h1 : (minpoly ℚ ξ).natDegree = 1 := by omega
      obtain ⟨r, hr⟩ := minpoly.natDegree_eq_one_iff.mp h1
      exact hξ_irr ⟨r, by simpa using hr⟩
    by_contra hne3
    have hG_deg : G.natDegree = 1 := by omega
    have hG1 : G.coeff 1 ≠ 0 := by
      rw [← hG_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by simp [h0] at hG_deg
    set r : ℚ := -G.coeff 0 / G.coeff 1
    have hG_eval : G.eval r = 0 := by
      rw [Polynomial.eq_X_add_C_of_natDegree_le_one hG_deg.le, eval_add, eval_mul, eval_C, eval_X,
        eval_C]; simp only [r]; field_simp; ring
    have hP_eval : P.eval r = 0 := by rw [hFG, eval_mul, hG_eval, mul_zero]
    simp only [P, eval_sub, eval_pow, eval_X, eval_C] at hP_eval
    have hr3 : (r : ℝ) ^ 3 = ξ ^ 3 := by
      rw [hξ_cube]; exact_mod_cast sub_eq_zero.mp hP_eval
    exact hξ_irr ⟨r, Odd.pow_injective (by decide : Odd 3) hr3⟩
  -- Step 2: deduce integer linear independence of `(1, ξ, ξ^2)` via degree divisibility.
  have hvec : (fun j : Fin 2 ↦ ξ ^ (j.val + 1)) = ![ξ, ξ ^ 2] := by
    ext j; fin_cases j <;> simp [pow_two]
  have hind : ∀ x : ℤ × (Fin 2 → ℤ),
      (x.1 : ℝ) + ∑ i, (x.2 i : ℝ) * ![ξ, ξ ^ 2] i = 0 → x = 0 := by
    intro x hx
    rw [← hvec, ← aeval_linearFormPoly] at hx
    set Q : ℤ[X] := linearFormPoly x
    have hdvd : minpoly ℚ ξ ∣ Q.map (algebraMap ℤ ℚ) :=
      minpoly.dvd ℚ ξ (by rwa [aeval_map_algebraMap])
    have hQ_map0 : Q.map (algebraMap ℤ ℚ) = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hdvd hne
      have hQ_deg : (Q.map (algebraMap ℤ ℚ)).natDegree ≤ 2 :=
        Polynomial.natDegree_map_le.trans (natDegree_linearFormPoly_le x)
      omega
    have hQ0 : linearFormPoly x = 0 :=
      Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective (by simpa using hQ_map0)
    rw [← coeffVec_linearFormPoly x, hQ0]
    exact Prod.ext (by simp) (funext fun j ↦ by simp)
  -- Step 3: evaluate `w(ξ, ξ^2) = 2` from Mahler's exponent and transfer to `ω(ξ, ξ^2) = 1/2`.
  have hlin : linearFormExponent ![ξ, ξ ^ 2] = 2 := by
    simpa [mahlerExponent_def, hvec] using mahlerExponent_eq_of_natDegree_minpoly_eq hdeg_min
  exact ⟨hind, by simpa [Fintype.card_fin] using
    (simultaneousExponent_eq_inv_card_iff hind).mpr (by simpa [Fintype.card_fin] using hlin), hlin⟩

/-- Rational pair `![1 / 2, 1 / 3]` on `Fin 2 → ℝ` has infinite simultaneous exponent `⊤`. -/
theorem simultaneousExponent_pair_half_third :
    simultaneousExponent ![(1 / 2 : ℝ), (1 / 3 : ℝ)] = ⊤ :=
  simultaneousExponent_eq_top_of_forall_rat fun i ↦ by
    fin_cases i; exacts [⟨1 / 2, by norm_num⟩, ⟨1 / 3, by norm_num⟩]

/-- Rational pair `![1 / 2, 1 / 3]` on `Fin 2 → ℝ` has homogeneous linear-form exponent `0`,
because every nonzero integer linear form `x₀ + x₁ / 2 + x₂ / 3` has absolute value at least
`1 / 6`. -/
theorem linearFormExponent_pair_half_third :
    linearFormExponent ![(1 / 2 : ℝ), (1 / 3 : ℝ)] = 0 := by
  refine le_antisymm (linearFormExponent_le_iff.mpr fun w hw ↦ ?_) zero_le
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
  by_contra! hw_pos
  refine hw ((isCompact_closedBall (0 : ℤ × (Fin 2 → ℤ)) ((6 : ℝ) ^ w⁻¹)).finite_of_discrete.subset
    fun x hx ↦ ?_)
  obtain ⟨hpos, hbound⟩ := mem_linearFormApproximations.mp hx
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hpos hbound
  set m : ℤ := 6 * x.1 + 3 * x.2 0 + 2 * x.2 1
  have hm_eq : (m : ℝ) / 6 = (x.1 : ℝ) + ((x.2 0 : ℝ) * (1 / 2) + (x.2 1 : ℝ) * (1 / 3)) := by
    simp only [m]; push_cast; ring
  have hm_ne : m ≠ 0 := fun hm0 ↦ by
    rw [← hm_eq, hm0, Int.cast_zero, zero_div, abs_zero] at hpos; exact lt_irrefl 0 hpos
  have h16 : (1 / 6 : ℝ) ≤ ‖x‖ ^ (-w) := by
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm_ne
    exact (show (1 / 6 : ℝ) ≤ |(m : ℝ) / 6| by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith).trans (hm_eq ▸ hbound)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun hx0 ↦ by rw [hx0] at hpos; simp at hpos
  rw [mem_closedBall_zero_iff]
  have h6 : ‖x‖ ^ w ≤ 6 := by
    rw [Real.rpow_neg hx_pos.le, one_div] at h16
    exact (inv_le_inv₀ (by norm_num) (Real.rpow_pos_of_pos hx_pos w)).mp h16
  calc ‖x‖ = (‖x‖ ^ w) ^ w⁻¹ := (Real.rpow_rpow_inv hx_pos.le hw_pos.ne').symm
    _ ≤ (6 : ℝ) ^ w⁻¹ := Real.rpow_le_rpow (by positivity) h6 (by positivity)

/-- Necessity of `ℚ`-linear independence in Khintchine's upper transference inequality: for
`θ = ![1 / 2, 1 / 3]`, `(n - 1) + n * ω(θ) = ⊤` while `w(θ) = 0`. -/
theorem not_upper_transference_pair_half_third :
    ¬ (((Fintype.card (Fin 2) - 1 : ℕ) : ℝ≥0∞) +
        Fintype.card (Fin 2) * simultaneousExponent ![(1 / 2 : ℝ), (1 / 3 : ℝ)] ≤
      linearFormExponent ![(1 / 2 : ℝ), (1 / 3 : ℝ)]) := by
  rw [simultaneousExponent_pair_half_third, linearFormExponent_pair_half_third]
  simp

end Realizations

end PaperLib.NumberTheory.DiophantineApproximation
