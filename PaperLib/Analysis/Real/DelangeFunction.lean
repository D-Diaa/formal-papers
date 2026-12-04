/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.TakagiFunction

/-!
# Base-q Delange Functions and Self-Similar Cell Expansions

This module develops the base-`q` Delange generator `Real.delangeGen` ($D_{q,0}$), the `n`-th
partial sum `Real.delangePartialSum`, and the continuous, `1`-periodic Delange function
`Real.delange` ($D_q$) for every integer base `q ≥ 2`:
$$D_q(x) = \sum_{j=0}^{\infty} q^{-j} D_{q,0}(q^j x),$$
where $D_{q,0}$ is the `1`-periodic continuous piecewise-linear function vanishing at integers with
slope $q - 1 - 2k$ on $[k / q, (k + 1) / q]$ for $0 \le k < q$. At $q = 2$ this recovers the
classical Takagi blancmange function, while at $q = 3$ the generator specializes to
$\tau(x) = 2 \min(d_{\mathbb{Z}}(x), 1 / 3)$ and $D_3$ governs the edge-isoperimetric profile of
ternary Hamming graphs.

## Main declarations

* `Real.delangeGen`: base-`q` Delange generator $D_{q,0}$, with piecewise-linear formula
  `Real.delangeGen_eq_on_Icc`, `1`-periodicity, evenness, symmetry about `1 / 2`, nonnegativity,
  concavity on `[0, 1]`, `(q - 1)`-Lipschitz regularity, continuity, subadditivity
  `Real.delangeGen_add_le`, Galkin–Galkina fractional-part identity
  `Real.delangeGen_eq_fract_sub_fract`, and exact specializations `Real.delangeGen_two_eq` and
  `Real.delangeGen_three_eq`.
* `Real.delangePartialSum`, `Real.delange`: base-`q` partial sums and Delange series, with
  termwise summability, uniform convergence `Real.tendstoUniformly_delangePartialSum`, continuity,
  periodicity, symmetry, functional equation `Real.delange_eq_delangeGen_add`, uniqueness among
  bounded solutions `Real.eq_delange_of_bounded_of_funcEq`, tail identity
  `Real.delange_sub_delangePartialSum`, and the Galkin–Galkina fractional-part series
  `Real.delange_eq_fract_add_tsum`.
* `Real.delangePartialSum_eq_on_cell`, `Real.delangePartialSum_div_pow`, `Real.delange_div_pow`,
  `Real.delange_cell_add`, `Real.delange_cell_sub`: piecewise linearity of partial sums on level-`n`
  `q`-adic cells with slope $(q - 1) n - 2 s_q(m)$, exact digit-sum sampling formula at $m / q^n$,
  and forward/backward cell self-similarity formulas for every base `q ≥ 2`.
* `Real.delangeGen_le_of_odd`, `Real.delangeGen_half_of_odd`, `Real.delange_le_of_odd`,
  `Real.delange_half_of_odd`, `Real.delange_eq_max_of_odd_iff`,
  `Real.iSup_abs_delange_sub_delangePartialSum_of_odd`: sharp maxima, unique maximizer at `1 / 2`
  on `[0, 1]`, and exact tail supremum for all odd bases `q ≥ 3`.
* `Real.delange_three_le_one`, `Real.delange_three_half`, `Real.delange_three_third`,
  `Real.delange_three_eq_one_iff`, `Real.iSup_abs_delange_three_sub_delangePartialSum`,
  `Real.delange_add_le`, `Real.abs_delange_add_sub_le`, `Real.iSup_abs_delange_add_sub`: base-`3`
  sharp bounds, unique maximizer, tail supremum, subadditivity, and exact increment supremum.
-/

public section

open Filter Set Topology

namespace Real

/-! ### Base-`q` Delange generator `Real.delangeGen` -/

/-- The `k`-th affine supporting line of the base-`q` Delange generator on `[0, 1]`. -/
private noncomputable def delangeLine (q k : ℕ) (u : ℝ) : ℝ :=
  ((q : ℝ) - 1 - 2 * (k : ℝ)) * u + (k : ℝ) * ((k : ℝ) + 1) / (q : ℝ)

/-- Unwrapped concave envelope of the `q` supporting lines on `ℝ` for `2 ≤ q`. -/
private noncomputable def delangeRaw {q : ℕ} (hq : 2 ≤ q) (u : ℝ) : ℝ :=
  (Finset.range q).inf' ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun k ↦ delangeLine q k u)

/-- The base-`q` Delange generator `D_{q,0}(x)` (`0` when `q < 2`), defined as the `1`-periodic
continuous piecewise-linear function vanishing at integers with slope `q - 1 - 2 * k` on
`[k / q, (k + 1) / q]` for `0 ≤ k < q`. -/
@[expose] noncomputable def delangeGen (q : ℕ) (x : ℝ) : ℝ :=
  if hq : 2 ≤ q then
    (Finset.range q).inf' ⟨0, Finset.mem_range.mpr (by omega)⟩
      fun k ↦ ((q : ℝ) - 1 - 2 * (k : ℝ)) * Int.fract x + (k : ℝ) * ((k : ℝ) + 1) / (q : ℝ)
  else 0

/-- Definitional unfolding lemma for `Real.delangeGen`. -/
theorem delangeGen_def (q : ℕ) (x : ℝ) :
    delangeGen q x =
      if hq : 2 ≤ q then
        (Finset.range q).inf' ⟨0, Finset.mem_range.mpr (by omega)⟩
          fun k ↦ ((q : ℝ) - 1 - 2 * (k : ℝ)) * Int.fract x + (k : ℝ) * ((k : ℝ) + 1) / (q : ℝ)
      else 0 :=
  rfl

private lemma delangeGen_eq_delangeRaw_fract {q : ℕ} (hq : 2 ≤ q) (x : ℝ) :
    delangeGen q x = delangeRaw hq (Int.fract x) := by
  simp [delangeGen, delangeRaw, delangeLine, hq]

/-- For degenerate bases `q < 2`, `Real.delangeGen q` vanishes identically. -/
@[simp, grind =]
theorem delangeGen_of_lt_two {q : ℕ} (hq : q < 2) (x : ℝ) : delangeGen q x = 0 := by
  simp [delangeGen, show ¬ 2 ≤ q by omega]

/-- The degenerate base-`0` Delange generator vanishes identically. -/
theorem delangeGen_zero_base (x : ℝ) : delangeGen 0 x = 0 :=
  delangeGen_of_lt_two (by omega) x

/-- The degenerate base-`1` Delange generator vanishes identically. -/
theorem delangeGen_one_base (x : ℝ) : delangeGen 1 x = 0 :=
  delangeGen_of_lt_two (by omega) x

private lemma delangeLine_succ_sub {q : ℕ} (hq : 2 ≤ q) (k : ℕ) (u : ℝ) :
    delangeLine q (k + 1) u - delangeLine q k u = 2 * (((k : ℝ) + 1) / (q : ℝ) - u) := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  simp only [delangeLine, Nat.cast_add, Nat.cast_one]
  field_simp [hq0]
  ring

private lemma delangeLine_le_of_le {q k j : ℕ} (hq : 2 ≤ q) (hkj : k ≤ j) {u : ℝ}
    (hu : u ≤ ((k : ℝ) + 1) / (q : ℝ)) : delangeLine q k u ≤ delangeLine q j u := by
  have hqpos : (0 : ℝ) < q := by positivity
  induction j, hkj using Nat.le_induction with
  | base => exact le_rfl
  | succ m hkm ih =>
    have hstep : 0 ≤ delangeLine q (m + 1) u - delangeLine q m u := by
      rw [delangeLine_succ_sub hq m u]
      have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
      have hdiv : ((k : ℝ) + 1) / (q : ℝ) ≤ ((m : ℝ) + 1) / (q : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hqpos.le
      linarith
    linarith

private lemma delangeLine_le_of_ge {q k j : ℕ} (hq : 2 ≤ q) (hjk : j ≤ k) {u : ℝ}
    (hu : (k : ℝ) / (q : ℝ) ≤ u) : delangeLine q k u ≤ delangeLine q j u := by
  have hqpos : (0 : ℝ) < q := by positivity
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ m hjm ih =>
    have hm1 : ((m + 1 : ℕ) : ℝ) / (q : ℝ) ≤ u := hu
    have hm1' : ((m : ℝ) + 1) / (q : ℝ) ≤ u := by
      simpa only [Nat.cast_add, Nat.cast_one] using hm1
    have hstep : delangeLine q (m + 1) u - delangeLine q m u ≤ 0 := by
      rw [delangeLine_succ_sub hq m u]
      linarith
    have hdiv : (m : ℝ) / (q : ℝ) ≤ ((m : ℝ) + 1) / (q : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hqpos.le
    have ih' := ih (le_trans hdiv hm1')
    linarith

private lemma delangeRaw_eq_delangeLine {q k : ℕ} (hq : 2 ≤ q) (hk : k < q) {u : ℝ}
    (hu : u ∈ Icc ((k : ℝ) / (q : ℝ)) (((k : ℝ) + 1) / (q : ℝ))) :
    delangeRaw hq u = delangeLine q k u := by
  apply le_antisymm
  · exact Finset.inf'_le _ (Finset.mem_range.mpr hk)
  · refine Finset.le_inf' _ _ fun j _ ↦ ?_
    rcases le_total k j with hkj | hjk
    · exact delangeLine_le_of_le hq hkj hu.2
    · exact delangeLine_le_of_ge hq hjk hu.1

private lemma delangeRaw_zero {q : ℕ} (hq : 2 ≤ q) : delangeRaw hq 0 = 0 := by
  have hmem : (0 : ℝ) ∈ Icc ((0 : ℕ) / (q : ℝ)) (((0 : ℕ) + 1 : ℝ) / (q : ℝ)) := by
    constructor
    · simp
    · positivity
  rw [delangeRaw_eq_delangeLine hq (by omega) hmem]
  simp [delangeLine]

private lemma delangeRaw_one {q : ℕ} (hq : 2 ≤ q) : delangeRaw hq 1 = 0 := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hmem : (1 : ℝ) ∈ Icc (((q - 1 : ℕ) : ℝ) / (q : ℝ)) ((((q - 1 : ℕ) : ℝ) + 1) / (q : ℝ)) := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    constructor
    · rw [div_le_one (by positivity)]; linarith
    · rw [sub_add_cancel, div_self hq0]
  rw [delangeRaw_eq_delangeLine hq (by omega) hmem]
  simp only [delangeLine, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  field_simp [hq0]
  ring

private lemma delangeLine_symm {q k : ℕ} (hq : 2 ≤ q) (hk : k < q) (u : ℝ) :
    delangeLine q (q - 1 - k) (1 - u) = delangeLine q k u := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hsub : ((q - 1 - k : ℕ) : ℝ) = (q : ℝ) - 1 - (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  simp only [delangeLine, hsub]
  field_simp [hq0]
  ring

private lemma delangeRaw_one_sub {q : ℕ} (hq : 2 ≤ q) (u : ℝ) :
    delangeRaw hq (1 - u) = delangeRaw hq u := by
  have hle : ∀ v : ℝ, delangeRaw hq (1 - v) ≤ delangeRaw hq v := fun v ↦ by
    refine Finset.le_inf' _ _ fun k hk ↦ ?_
    have hk' : k < q := Finset.mem_range.mp hk
    rw [← delangeLine_symm hq hk' v]
    exact Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
  exact le_antisymm (hle u) (by simpa only [sub_sub_cancel] using hle (1 - u))

private lemma delangeGen_eq_delangeRaw_of_mem_Icc {q : ℕ} (hq : 2 ≤ q) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : delangeGen q x = delangeRaw hq x := by
  rw [delangeGen_eq_delangeRaw_fract hq]
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rw [Int.fract_one, delangeRaw_zero, delangeRaw_one]
  · rw [Int.fract_eq_self.mpr ⟨hx.1, hlt⟩]

/-- On each subinterval `[k / q, (k + 1) / q]` (`0 ≤ k < q`), the base-`q` Delange generator is
affine with slope `q - 1 - 2 * k` and intercept `k * (k + 1) / q`. -/
theorem delangeGen_eq_on_Icc {q k : ℕ} (hq : 2 ≤ q) (hk : k < q) {x : ℝ}
    (hx : x ∈ Icc ((k : ℝ) / (q : ℝ)) (((k : ℝ) + 1) / (q : ℝ))) :
    delangeGen q x = ((q : ℝ) - 1 - 2 * (k : ℝ)) * x + (k : ℝ) * ((k : ℝ) + 1) / (q : ℝ) := by
  have hqpos : (0 : ℝ) < q := by positivity
  have hxIcc : x ∈ Icc (0 : ℝ) 1 := by
    refine ⟨le_trans (by positivity) hx.1, le_trans hx.2 ?_⟩
    rw [div_le_one hqpos]
    exact_mod_cast hk
  rw [delangeGen_eq_delangeRaw_of_mem_Icc hq hxIcc, delangeRaw_eq_delangeLine hq hk hx]
  rfl

/-- The base-`q` Delange generator is invariant under integer translations. -/
@[simp]
theorem delangeGen_add_intCast (q : ℕ) (x : ℝ) (n : ℤ) :
    delangeGen q (x + n) = delangeGen q x := by
  simp [delangeGen, Int.fract_add_intCast]

/-- The base-`q` Delange generator is `1`-periodic. -/
theorem delangeGen_periodic (q : ℕ) : Function.Periodic (delangeGen q) 1 := fun x ↦ by
  simpa only [Int.cast_one] using delangeGen_add_intCast q x 1

/-- The base-`q` Delange generator vanishes at every integer. -/
@[simp]
theorem delangeGen_intCast (q : ℕ) (n : ℤ) : delangeGen q n = 0 := by
  by_cases hq : 2 ≤ q
  · rw [delangeGen_eq_delangeRaw_fract hq, Int.fract_intCast, delangeRaw_zero]
  · exact delangeGen_of_lt_two (by omega) n

/-- The base-`q` Delange generator vanishes at `0`. -/
@[simp]
theorem delangeGen_zero (q : ℕ) : delangeGen q 0 = 0 := by
  simpa only [Int.cast_zero] using delangeGen_intCast q 0

/-- The base-`q` Delange generator vanishes at `1`. -/
@[simp]
theorem delangeGen_one (q : ℕ) : delangeGen q 1 = 0 := by
  simpa only [Int.cast_one] using delangeGen_intCast q 1

/-- The base-`q` Delange generator is an even function. -/
@[simp]
theorem delangeGen_neg (q : ℕ) (x : ℝ) : delangeGen q (-x) = delangeGen q x := by
  by_cases hq : 2 ≤ q
  · rw [delangeGen_eq_delangeRaw_fract hq, delangeGen_eq_delangeRaw_fract hq]
    by_cases hf : Int.fract x = 0
    · have hf' : Int.fract (-x) = 0 := by
        rw [Int.fract_neg_eq_zero]
        exact hf
      rw [hf, hf']
    · rw [Int.fract_neg hf, delangeRaw_one_sub]
  · simp [delangeGen_of_lt_two (by omega : q < 2)]

/-- Reflection symmetry of `Real.delangeGen` about `1 / 2`:
`delangeGen q (1 - x) = delangeGen q x`. -/
theorem delangeGen_one_sub (q : ℕ) (x : ℝ) : delangeGen q (1 - x) = delangeGen q x := by
  rw [show (1 : ℝ) - x = -x + (1 : ℤ) by push_cast; ring, delangeGen_add_intCast, delangeGen_neg]

private lemma delangeRaw_nonneg {q : ℕ} (hq : 2 ≤ q) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ delangeRaw hq u := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  refine Finset.le_inf' _ _ fun k hk ↦ ?_
  have hk' : k < q := Finset.mem_range.mp hk
  have h0 : 0 ≤ delangeLine q k 0 := by simp only [delangeLine, mul_zero, zero_add]; positivity
  have h1 : 0 ≤ delangeLine q k 1 := by
    have heq : delangeLine q k 1 =
        ((q : ℝ) - 1 - (k : ℝ)) * ((q : ℝ) - (k : ℝ)) / (q : ℝ) := by
      simp only [delangeLine, mul_one]
      field_simp [hq0]
      ring
    rw [heq]
    have hle1 : (k : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hk'
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have hlin : delangeLine q k u = (1 - u) * delangeLine q k 0 + u * delangeLine q k 1 := by
    simp only [delangeLine]; ring
  rw [hlin]
  nlinarith [hu.1, hu.2]

/-- The base-`q` Delange generator is nonnegative everywhere on `ℝ`. -/
theorem delangeGen_nonneg (q : ℕ) (x : ℝ) : 0 ≤ delangeGen q x := by
  by_cases hq : 2 ≤ q
  · rw [delangeGen_eq_delangeRaw_fract hq]
    exact delangeRaw_nonneg hq ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  · rw [delangeGen_of_lt_two (by omega)]

/-- Uniform upper bound `delangeGen q x ≤ q / 4` valid for every base `q : ℕ` and `x : ℝ`. -/
theorem delangeGen_le_div_four (q : ℕ) (x : ℝ) : delangeGen q x ≤ (q : ℝ) / 4 := by
  by_cases hq : 2 ≤ q
  · rw [delangeGen_eq_delangeRaw_fract hq]
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    rcases Nat.even_or_odd q with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hr_pos : 1 ≤ r := by omega
      have h1 : delangeRaw hq (Int.fract x) ≤ delangeLine q (r - 1) (Int.fract x) :=
        Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
      have h2 : delangeRaw hq (Int.fract x) ≤ delangeLine q r (Int.fract x) :=
        Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
      have hsum : delangeLine q (r - 1) (Int.fract x) + delangeLine q r (Int.fract x) =
          (q : ℝ) / 2 := by
        have hq' : (q : ℝ) = 2 * (r : ℝ) := by exact_mod_cast (show q = 2 * r by omega)
        have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [Nat.cast_sub hr_pos, Nat.cast_one]
        simp only [delangeLine, hr1, hq']
        have hr0 : (r : ℝ) ≠ 0 := by positivity
        field_simp [hr0]
        ring
      linarith
    · have hle : delangeRaw hq (Int.fract x) ≤ delangeLine q r (Int.fract x) :=
        Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
      have hval : delangeLine q r (Int.fract x) = ((q : ℝ) ^ 2 - 1) / (4 * (q : ℝ)) := by
        have hq' : (q : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hr
        simp only [delangeLine, hq']
        have hden : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hden]
        ring
      rw [hval] at hle
      have hcmp : ((q : ℝ) ^ 2 - 1) / (4 * (q : ℝ)) ≤ (q : ℝ) / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact hle.trans hcmp
  · rw [delangeGen_of_lt_two (by omega)]
    positivity

/-- Galkin–Galkina fractional-part identity for the base-`q` Delange generator (`2 ≤ q`):
`delangeGen q x = q * {x} * (1 - {x}) - q⁻¹ * {q * x} * (1 - {q * x})`. -/
theorem delangeGen_eq_fract_sub_fract {q : ℕ} (hq : 2 ≤ q) (x : ℝ) :
    delangeGen q x =
      (q : ℝ) * (Int.fract x * (1 - Int.fract x)) -
        (q : ℝ)⁻¹ * (Int.fract ((q : ℝ) * x) * (1 - Int.fract ((q : ℝ) * x))) := by
  have hqpos : (0 : ℝ) < q := by positivity
  have hq0 : (q : ℝ) ≠ 0 := hqpos.ne'
  set u : ℝ := Int.fract x
  have hu0 : 0 ≤ u := Int.fract_nonneg x
  have hu1 : u < 1 := Int.fract_lt_one x
  have hqfract : Int.fract ((q : ℝ) * x) = Int.fract ((q : ℝ) * u) := by
    have hdecomp : (q : ℝ) * x = (q : ℝ) * u + (((q : ℤ) * ⌊x⌋ : ℤ) : ℝ) := by
      simp only [u, Int.fract]
      push_cast
      ring
    rw [hdecomp, Int.fract_add_intCast]
  set k : ℕ := ⌊(q : ℝ) * u⌋₊
  have hk_lt : k < q := by
    rw [Nat.floor_lt (mul_nonneg hqpos.le hu0)]
    exact (mul_lt_iff_lt_one_right hqpos).mpr hu1
  have hk_le : (k : ℝ) ≤ (q : ℝ) * u := Nat.floor_le (mul_nonneg hqpos.le hu0)
  have hlt_k1 : (q : ℝ) * u < (k : ℝ) + 1 := Nat.lt_floor_add_one ((q : ℝ) * u)
  have hmem : u ∈ Icc ((k : ℝ) / (q : ℝ)) (((k : ℝ) + 1) / (q : ℝ)) :=
    ⟨(div_le_iff₀ hqpos).mpr (by linarith), (le_div_iff₀ hqpos).mpr (by linarith)⟩
  have hfract_qu : Int.fract ((q : ℝ) * u) = (q : ℝ) * u - (k : ℝ) := by
    rw [Int.fract, Int.floor_eq_iff.mpr ⟨hk_le, hlt_k1⟩, Int.cast_natCast]
  rw [delangeGen_eq_delangeRaw_fract hq, delangeRaw_eq_delangeLine hq hk_lt hmem,
    hqfract, hfract_qu, delangeLine]
  field_simp [hq0]
  ring

/-- The base-`q` Delange generator is concave on `[0, 1]`. -/
theorem concaveOn_delangeGen (q : ℕ) : ConcaveOn ℝ (Icc (0 : ℝ) 1) (delangeGen q) := by
  by_cases hq : 2 ≤ q
  · refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hxy : a • x + b • y ∈ Icc (0 : ℝ) 1 := (convex_Icc 0 1) hx hy ha hb hab
    rw [delangeGen_eq_delangeRaw_of_mem_Icc hq hx, delangeGen_eq_delangeRaw_of_mem_Icc hq hy,
      delangeGen_eq_delangeRaw_of_mem_Icc hq hxy]
    refine Finset.le_inf' _ _ fun k hk ↦ ?_
    have hxk : delangeRaw hq x ≤ delangeLine q k x := Finset.inf'_le _ hk
    have hyk : delangeRaw hq y ≤ delangeLine q k y := Finset.inf'_le _ hk
    have haff : delangeLine q k (a * x + b * y) =
        a * delangeLine q k x + b * delangeLine q k y := by
      simp only [delangeLine]
      have : (k : ℝ) * ((k : ℝ) + 1) / (q : ℝ) =
          (a + b) * ((k : ℝ) * ((k : ℝ) + 1) / (q : ℝ)) := by rw [hab, one_mul]
      linarith [show ((q : ℝ) - 1 - 2 * (k : ℝ)) * (a * x + b * y) =
          a * (((q : ℝ) - 1 - 2 * (k : ℝ)) * x) + b * (((q : ℝ) - 1 - 2 * (k : ℝ)) * y) by ring]
    simp only [smul_eq_mul]
    rw [haff]
    nlinarith
  · refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp [delangeGen_of_lt_two (by omega : q < 2)]

private lemma abs_delangeRaw_sub_le {q : ℕ} (hq : 2 ≤ q) (u v : ℝ) :
    |delangeRaw hq u - delangeRaw hq v| ≤ ((q - 1 : ℕ) : ℝ) * |u - v| := by
  have hsub : ∀ x y : ℝ, delangeRaw hq x - delangeRaw hq y ≤ ((q - 1 : ℕ) : ℝ) * |x - y| := by
    intro x y
    obtain ⟨k, hk, hky⟩ :=
      Finset.exists_mem_eq_inf' (s := Finset.range q) ⟨0, Finset.mem_range.mpr (by omega)⟩
        (fun k ↦ delangeLine q k y)
    have hk' : k < q := Finset.mem_range.mp hk
    have hkx : delangeRaw hq x ≤ delangeLine q k x := Finset.inf'_le _ hk
    have hy_eq : delangeRaw hq y = delangeLine q k y := hky
    have hdiff : delangeLine q k x - delangeLine q k y = ((q : ℝ) - 1 - 2 * (k : ℝ)) * (x - y) := by
      simp only [delangeLine]; ring
    have hslope : |(q : ℝ) - 1 - 2 * (k : ℝ)| ≤ ((q - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, abs_le]
      have hk_le : (k : ℝ) ≤ (q : ℝ) - 1 := by
        have : k + 1 ≤ q := hk'
        have : (k : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast this
        linarith
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
    calc delangeRaw hq x - delangeRaw hq y
        ≤ delangeLine q k x - delangeLine q k y := by rw [hy_eq]; linarith
      _ = ((q : ℝ) - 1 - 2 * (k : ℝ)) * (x - y) := hdiff
      _ ≤ |((q : ℝ) - 1 - 2 * (k : ℝ)) * (x - y)| := le_abs_self _
      _ = |(q : ℝ) - 1 - 2 * (k : ℝ)| * |x - y| := abs_mul _ _
      _ ≤ ((q - 1 : ℕ) : ℝ) * |x - y| :=
          mul_le_mul_of_nonneg_right hslope (abs_nonneg _)
  have h1 := hsub u v
  have h2 := hsub v u
  rw [abs_sub_comm] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- The base-`q` Delange generator is `(q - 1)`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_delangeGen (q : ℕ) : LipschitzWith (q - 1 : ℕ) (delangeGen q) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_natCast]
  by_cases hq : 2 ≤ q
  · have hle : ∀ a b : ℝ, a ≤ b →
        |delangeGen q a - delangeGen q b| ≤ ((q - 1 : ℕ) : ℝ) * (b - a) := by
      intro a b hab
      have hfloor_le : ⌊a⌋ ≤ ⌊b⌋ := Int.floor_mono hab
      rcases eq_or_lt_of_le hfloor_le with heq | hlt
      · rw [delangeGen_eq_delangeRaw_fract hq a, delangeGen_eq_delangeRaw_fract hq b]
        have hfd : Int.fract a - Int.fract b = a - b := by
          simp only [Int.fract, heq]; ring
        calc |delangeRaw hq (Int.fract a) - delangeRaw hq (Int.fract b)|
            ≤ ((q - 1 : ℕ) : ℝ) * |Int.fract a - Int.fract b| := abs_delangeRaw_sub_le hq _ _
          _ = ((q - 1 : ℕ) : ℝ) * (b - a) := by
              rw [hfd, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
      · have ha0 : 0 ≤ delangeGen q a := delangeGen_nonneg q a
        have hb0 : 0 ≤ delangeGen q b := delangeGen_nonneg q b
        have ha_bound : delangeGen q a ≤ ((q - 1 : ℕ) : ℝ) * (1 - Int.fract a) := by
          rw [delangeGen_eq_delangeRaw_fract hq a]
          have h1 := abs_delangeRaw_sub_le hq (Int.fract a) 1
          rw [delangeRaw_one, sub_zero, abs_of_nonneg (delangeRaw_nonneg hq
            ⟨Int.fract_nonneg a, (Int.fract_lt_one a).le⟩), abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (Int.fract_lt_one a).le)] at h1
          exact h1
        have hb_bound : delangeGen q b ≤ ((q - 1 : ℕ) : ℝ) * Int.fract b := by
          rw [delangeGen_eq_delangeRaw_fract hq b]
          have h0 := abs_delangeRaw_sub_le hq (Int.fract b) 0
          rw [delangeRaw_zero, sub_zero, sub_zero, abs_of_nonneg (delangeRaw_nonneg hq
            ⟨Int.fract_nonneg b, (Int.fract_lt_one b).le⟩),
            abs_of_nonneg (Int.fract_nonneg b)] at h0
          exact h0
        have hgap : (1 - Int.fract a) + Int.fract b ≤ b - a := by
          have hfl : (⌊a⌋ : ℝ) + 1 ≤ (⌊b⌋ : ℝ) := by exact_mod_cast hlt
          simp only [Int.fract]
          linarith
        have hq1 : (0 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have habs : |delangeGen q a - delangeGen q b| ≤ delangeGen q a + delangeGen q b := by
          rw [abs_le]; constructor <;> linarith
        calc |delangeGen q a - delangeGen q b|
            ≤ delangeGen q a + delangeGen q b := habs
          _ ≤ ((q - 1 : ℕ) : ℝ) * (1 - Int.fract a) + ((q - 1 : ℕ) : ℝ) * Int.fract b := by
              linarith
          _ = ((q - 1 : ℕ) : ℝ) * ((1 - Int.fract a) + Int.fract b) := by ring
          _ ≤ ((q - 1 : ℕ) : ℝ) * (b - a) := mul_le_mul_of_nonneg_left hgap hq1
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hle x y hxy
    · rw [abs_sub_comm (delangeGen q x), abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hle y x hyx
  · rw [delangeGen_of_lt_two (by omega : q < 2), delangeGen_of_lt_two (by omega : q < 2),
      sub_self, abs_zero]
    positivity

/-- The base-`q` Delange generator is continuous on `ℝ`. -/
theorem continuous_delangeGen (q : ℕ) : Continuous (delangeGen q) :=
  (lipschitzWith_delangeGen q).continuous

/-- At base `q = 2`, `Real.delangeGen 2` equals the nearest-integer distance `Real.distToInt`. -/
theorem delangeGen_two_eq (x : ℝ) : delangeGen 2 x = distToInt x := by
  rw [delangeGen_eq_delangeRaw_fract (by omega : 2 ≤ 2), distToInt_eq_min_fract]
  have h0 : delangeLine 2 0 (Int.fract x) = Int.fract x := by
    simp only [delangeLine, Nat.cast_ofNat, Nat.cast_zero]; ring
  have h1 : delangeLine 2 1 (Int.fract x) = 1 - Int.fract x := by
    simp only [delangeLine, Nat.cast_ofNat, Nat.cast_one]; ring
  have hle : delangeRaw (by omega : 2 ≤ 2) (Int.fract x) ≤
      min (Int.fract x) (1 - Int.fract x) := by
    refine le_min ?_ ?_
    · calc delangeRaw (by omega : 2 ≤ 2) (Int.fract x)
          ≤ delangeLine 2 0 (Int.fract x) :=
            Finset.inf'_le (fun k ↦ delangeLine 2 k (Int.fract x))
              (Finset.mem_range.mpr (by omega : 0 < 2))
        _ = Int.fract x := h0
    · calc delangeRaw (by omega : 2 ≤ 2) (Int.fract x)
          ≤ delangeLine 2 1 (Int.fract x) :=
            Finset.inf'_le (fun k ↦ delangeLine 2 k (Int.fract x))
              (Finset.mem_range.mpr (by omega : 1 < 2))
        _ = 1 - Int.fract x := h1
  have hge : min (Int.fract x) (1 - Int.fract x) ≤
      delangeRaw (by omega : 2 ≤ 2) (Int.fract x) := by
    refine Finset.le_inf' _ _ fun k hk ↦ ?_
    have hk' : k < 2 := Finset.mem_range.mp hk
    interval_cases k
    · rw [h0]; exact min_le_left _ _
    · rw [h1]; exact min_le_right _ _
  exact le_antisymm hle hge

/-- At base `q = 3`, `Real.delangeGen 3 x` equals `2 * min (distToInt x) (1 / 3)`. -/
theorem delangeGen_three_eq (x : ℝ) : delangeGen 3 x = 2 * min (distToInt x) (1 / 3) := by
  rw [delangeGen_eq_delangeRaw_fract (by omega : 2 ≤ 3), distToInt_eq_min_fract]
  have h0 : delangeLine 3 0 (Int.fract x) = 2 * Int.fract x := by
    simp only [delangeLine, Nat.cast_ofNat, Nat.cast_zero]; ring
  have h1 : delangeLine 3 1 (Int.fract x) = 2 / 3 := by
    simp only [delangeLine, Nat.cast_ofNat, Nat.cast_one]; ring
  have h2 : delangeLine 3 2 (Int.fract x) = 2 * (1 - Int.fract x) := by
    simp only [delangeLine, Nat.cast_ofNat]; ring
  have hle : delangeRaw (by omega : 2 ≤ 3) (Int.fract x) ≤
      2 * min (min (Int.fract x) (1 - Int.fract x)) (1 / 3) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    refine le_min (le_min ?_ ?_) ?_
    · rw [← h0]; exact Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
    · rw [← h2]; exact Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
    · rw [show (2 : ℝ) * (1 / 3) = 2 / 3 by norm_num, ← h1]
      exact Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
  have hge : 2 * min (min (Int.fract x) (1 - Int.fract x)) (1 / 3) ≤
      delangeRaw (by omega : 2 ≤ 3) (Int.fract x) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    refine Finset.le_inf' _ _ fun k hk ↦ ?_
    have hk' : k < 3 := Finset.mem_range.mp hk
    interval_cases k
    · rw [h0]; exact le_trans (min_le_left _ _) (min_le_left _ _)
    · rw [h1, show (2 : ℝ) / 3 = 2 * (1 / 3) by norm_num]; exact min_le_right _ _
    · rw [h2]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  exact le_antisymm hle hge

private lemma delangeGen_add_le_of_sum_le_one (q : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v ≤ 1) : delangeGen q (u + v) ≤ delangeGen q u + delangeGen q v := by
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h0 | hpos
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0]
  · have hcc := (concaveOn_delangeGen q).2
    have hmem0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hmem : u + v ∈ Icc (0 : ℝ) 1 := ⟨hpos.le, huv⟩
    have h1 := hcc hmem hmem0 (a := u / (u + v)) (b := v / (u + v))
      (div_nonneg hu hpos.le) (div_nonneg hv hpos.le) (by field_simp [hpos.ne'])
    have h2 := hcc hmem hmem0 (a := v / (u + v)) (b := u / (u + v))
      (div_nonneg hv hpos.le) (div_nonneg hu hpos.le) (by field_simp [hpos.ne']; ring)
    simp only [smul_eq_mul, mul_zero, add_zero, delangeGen_zero,
      div_mul_cancel₀ _ hpos.ne'] at h1 h2
    have hsum : u / (u + v) * delangeGen q (u + v) + v / (u + v) * delangeGen q (u + v) =
        delangeGen q (u + v) := by
      field_simp [hpos.ne']
    linarith

/-- Subadditivity of the base-`q` Delange generator for every base `q : ℕ`:
`delangeGen q (x + y) ≤ delangeGen q x + delangeGen q y`. -/
theorem delangeGen_add_le (q : ℕ) (x y : ℝ) :
    delangeGen q (x + y) ≤ delangeGen q x + delangeGen q y := by
  set u : ℝ := Int.fract x
  set v : ℝ := Int.fract y
  have hx : delangeGen q x = delangeGen q u := by
    have : x = u + (⌊x⌋ : ℤ) := by simp only [u, Int.fract]; ring
    conv_lhs => rw [this, delangeGen_add_intCast]
  have hy : delangeGen q y = delangeGen q v := by
    have : y = v + (⌊y⌋ : ℤ) := by simp only [v, Int.fract]; ring
    conv_lhs => rw [this, delangeGen_add_intCast]
  have hxy : delangeGen q (x + y) = delangeGen q (u + v) := by
    have : x + y = (u + v) + ((⌊x⌋ + ⌊y⌋ : ℤ) : ℝ) := by
      simp only [u, v, Int.fract]; push_cast; ring
    rw [this, delangeGen_add_intCast]
  rw [hx, hy, hxy]
  rcases le_or_gt (u + v) 1 with hle | hgt
  · exact delangeGen_add_le_of_sum_le_one q (Int.fract_nonneg x) (Int.fract_nonneg y) hle
  · have hu' : 0 ≤ 1 - u := sub_nonneg.mpr (Int.fract_lt_one x).le
    have hv' : 0 ≤ 1 - v := sub_nonneg.mpr (Int.fract_lt_one y).le
    have huv' : (1 - u) + (1 - v) ≤ 1 := by linarith
    have hsymm : delangeGen q (u + v) = delangeGen q ((1 - u) + (1 - v)) := by
      rw [show (1 - u) + (1 - v) = -(u + v) + (2 : ℤ) by push_cast; ring,
        delangeGen_add_intCast, delangeGen_neg]
    rw [hsymm, ← delangeGen_one_sub q u, ← delangeGen_one_sub q v]
    exact delangeGen_add_le_of_sum_le_one q hu' hv' huv'

/-- Increment bound for `Real.delangeGen` (valid for every base `q : ℕ`):
`|delangeGen q (x + h) - delangeGen q x| ≤ delangeGen q h`. -/
theorem abs_delangeGen_add_sub_le (q : ℕ) (x h : ℝ) :
    |delangeGen q (x + h) - delangeGen q x| ≤ delangeGen q h := by
  rw [abs_le]
  constructor
  · have h2 := delangeGen_add_le q (x + h) (-h)
    rw [add_neg_cancel_right, delangeGen_neg] at h2
    linarith
  · linarith [delangeGen_add_le q x h]

/-! ### Partial sums `Real.delangePartialSum` and Delange series `Real.delange` -/

/-- The `n`-th partial sum of the base-`q` Delange series:
`∑ j ∈ Finset.range n, (q⁻¹) ^ j * delangeGen q (q ^ j * x)`. -/
@[expose] noncomputable def delangePartialSum (q n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, ((q : ℝ)⁻¹) ^ j * delangeGen q ((q : ℝ) ^ j * x)

/-- The base-`q` Delange function:
`D_q(x) = ∑' j : ℕ, (q⁻¹) ^ j * delangeGen q (q ^ j * x)`. -/
@[expose] noncomputable def delange (q : ℕ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, ((q : ℝ)⁻¹) ^ j * delangeGen q ((q : ℝ) ^ j * x)

/-- Definitional unfolding lemma for `Real.delangePartialSum`. -/
theorem delangePartialSum_def (q n : ℕ) (x : ℝ) :
    delangePartialSum q n x =
      ∑ j ∈ Finset.range n, ((q : ℝ)⁻¹) ^ j * delangeGen q ((q : ℝ) ^ j * x) :=
  rfl

/-- Definitional unfolding lemma for `Real.delange`. -/
theorem delange_def (q : ℕ) (x : ℝ) :
    delange q x = ∑' j : ℕ, ((q : ℝ)⁻¹) ^ j * delangeGen q ((q : ℝ) ^ j * x) :=
  rfl

/-- The `0`-th partial sum of the base-`q` Delange series vanishes identically. -/
@[simp, grind =]
theorem delangePartialSum_zero (q : ℕ) (x : ℝ) : delangePartialSum q 0 x = 0 := by
  simp [delangePartialSum]

/-- Recurrence relating successive partial sums of the base-`q` Delange series. -/
theorem delangePartialSum_succ (q n : ℕ) (x : ℝ) :
    delangePartialSum q (n + 1) x =
      delangePartialSum q n x + ((q : ℝ)⁻¹) ^ n * delangeGen q ((q : ℝ) ^ n * x) :=
  Finset.sum_range_succ _ n

/-- For degenerate bases `q < 2`, every partial sum `Real.delangePartialSum q n` vanishes. -/
@[simp]
theorem delangePartialSum_of_lt_two {q : ℕ} (hq : q < 2) (n : ℕ) (x : ℝ) :
    delangePartialSum q n x = 0 := by
  simp [delangePartialSum, delangeGen_of_lt_two hq]

/-- For degenerate bases `q < 2`, `Real.delange q` vanishes identically. -/
@[simp]
theorem delange_of_lt_two {q : ℕ} (hq : q < 2) (x : ℝ) : delange q x = 0 := by
  simp [delange, delangeGen_of_lt_two hq]

private lemma delange_term_nonneg (q : ℕ) (x : ℝ) (j : ℕ) :
    0 ≤ ((q : ℝ)⁻¹) ^ j * delangeGen q ((q : ℝ) ^ j * x) :=
  mul_nonneg (by positivity) (delangeGen_nonneg q _)

private lemma delange_term_le (q : ℕ) (x : ℝ) (j : ℕ) :
    ((q : ℝ)⁻¹) ^ j * delangeGen q ((q : ℝ) ^ j * x) ≤ ((q : ℝ) / 4) * ((q : ℝ)⁻¹) ^ j := by
  rw [mul_comm ((q : ℝ) / 4)]
  exact mul_le_mul_of_nonneg_left (delangeGen_le_div_four q _) (by positivity)

private lemma inv_lt_one_of_two_le {q : ℕ} (hq : 2 ≤ q) : (q : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < q by omega))

/-- For `2 ≤ q`, the defining series of `Real.delange q x` is summable at every `x : ℝ`. -/
theorem summable_delange_term {q : ℕ} (hq : 2 ≤ q) (x : ℝ) :
    Summable fun j : ℕ ↦ ((q : ℝ)⁻¹) ^ j * delangeGen q ((q : ℝ) ^ j * x) :=
  Summable.of_nonneg_of_le (delange_term_nonneg q x) (delange_term_le q x)
    ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_two_le hq)).mul_left _)

/-- For `2 ≤ q`, the defining series of `Real.delange q x` has sum `Real.delange q x`. -/
theorem hasSum_delange {q : ℕ} (hq : 2 ≤ q) (x : ℝ) :
    HasSum (fun j : ℕ ↦ ((q : ℝ)⁻¹) ^ j * delangeGen q ((q : ℝ) ^ j * x)) (delange q x) :=
  (summable_delange_term hq x).hasSum

/-- For `2 ≤ q`, the partial sums `Real.delangePartialSum q n` converge uniformly on `ℝ` to
`Real.delange q`. -/
theorem tendstoUniformly_delangePartialSum {q : ℕ} (hq : 2 ≤ q) :
    TendstoUniformly (delangePartialSum q) (delange q) atTop := by
  refine tendstoUniformly_tsum_nat
    ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_two_le hq)).mul_left
      ((q : ℝ) / 4))
    fun j x ↦ ?_
  rw [Real.norm_of_nonneg (delange_term_nonneg q x j)]
  exact delange_term_le q x j

/-- Each partial sum `Real.delangePartialSum q n` is continuous on `ℝ`. -/
theorem continuous_delangePartialSum (q n : ℕ) : Continuous (delangePartialSum q n) := by
  induction n with
  | zero =>
    have h0 : delangePartialSum q 0 = fun _ ↦ (0 : ℝ) := funext (delangePartialSum_zero q)
    rw [h0]
    exact continuous_const
  | succ n ih =>
    have hfn : delangePartialSum q (n + 1) = fun x ↦
        delangePartialSum q n x + ((q : ℝ)⁻¹) ^ n * delangeGen q ((q : ℝ) ^ n * x) :=
      funext (delangePartialSum_succ q n)
    rw [hfn]
    exact ih.add
      (continuous_const.mul ((continuous_delangeGen q).comp (continuous_const.mul continuous_id)))

/-- The base-`q` Delange function is continuous on `ℝ` for every `q : ℕ`. -/
theorem continuous_delange (q : ℕ) : Continuous (delange q) := by
  by_cases hq : 2 ≤ q
  · exact (tendstoUniformly_delangePartialSum hq).continuous
      (Eventually.of_forall (continuous_delangePartialSum q)).frequently
  · simp only [show delange q = fun _ ↦ (0 : ℝ) from funext (delange_of_lt_two (by omega))]
    exact continuous_const

/-- Each partial sum `Real.delangePartialSum q n` is invariant under integer translations. -/
@[simp]
theorem delangePartialSum_add_intCast (q n : ℕ) (x : ℝ) (m : ℤ) :
    delangePartialSum q n (x + m) = delangePartialSum q n x := by
  unfold delangePartialSum
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have harg : (q : ℝ) ^ j * (x + m) = (q : ℝ) ^ j * x + (((q : ℤ) ^ j * m : ℤ) : ℝ) := by
    push_cast; ring
  rw [harg, delangeGen_add_intCast]

/-- Each partial sum `Real.delangePartialSum q n` is `1`-periodic. -/
theorem delangePartialSum_periodic (q n : ℕ) : Function.Periodic (delangePartialSum q n) 1 :=
  fun x ↦ by simpa only [Int.cast_one] using delangePartialSum_add_intCast q n x 1

/-- Each partial sum `Real.delangePartialSum q n` vanishes at every integer. -/
@[simp]
theorem delangePartialSum_intCast (q n : ℕ) (m : ℤ) : delangePartialSum q n m = 0 := by
  unfold delangePartialSum
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have harg : (q : ℝ) ^ j * (m : ℝ) = (((q : ℤ) ^ j * m : ℤ) : ℝ) := by push_cast; rfl
  rw [harg, delangeGen_intCast, mul_zero]

/-- Each partial sum `Real.delangePartialSum q n` vanishes at `0`. -/
@[simp]
theorem delangePartialSum_zero_arg (q n : ℕ) : delangePartialSum q n 0 = 0 := by
  simpa only [Int.cast_zero] using delangePartialSum_intCast q n 0

/-- Each partial sum `Real.delangePartialSum q n` vanishes at `1`. -/
@[simp]
theorem delangePartialSum_one_arg (q n : ℕ) : delangePartialSum q n 1 = 0 := by
  simpa only [Int.cast_one] using delangePartialSum_intCast q n 1

/-- Each partial sum `Real.delangePartialSum q n` is an even function. -/
@[simp]
theorem delangePartialSum_neg (q n : ℕ) (x : ℝ) :
    delangePartialSum q n (-x) = delangePartialSum q n x := by
  unfold delangePartialSum
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_neg, delangeGen_neg]

/-- Reflection symmetry of `Real.delangePartialSum q n` about `1 / 2`. -/
theorem delangePartialSum_one_sub (q n : ℕ) (x : ℝ) :
    delangePartialSum q n (1 - x) = delangePartialSum q n x := by
  rw [show (1 : ℝ) - x = -x + (1 : ℤ) by push_cast; ring, delangePartialSum_add_intCast,
    delangePartialSum_neg]

/-- Every partial sum `Real.delangePartialSum q n` is nonnegative everywhere on `ℝ`. -/
theorem delangePartialSum_nonneg (q n : ℕ) (x : ℝ) : 0 ≤ delangePartialSum q n x :=
  Finset.sum_nonneg fun j _ ↦ delange_term_nonneg q x j

/-- The base-`q` Delange function is invariant under integer translations. -/
@[simp]
theorem delange_add_intCast (q : ℕ) (x : ℝ) (m : ℤ) : delange q (x + m) = delange q x := by
  unfold delange
  refine tsum_congr fun j ↦ ?_
  have harg : (q : ℝ) ^ j * (x + m) = (q : ℝ) ^ j * x + (((q : ℤ) ^ j * m : ℤ) : ℝ) := by
    push_cast; ring
  rw [harg, delangeGen_add_intCast]

/-- The base-`q` Delange function is `1`-periodic. -/
theorem delange_periodic (q : ℕ) : Function.Periodic (delange q) 1 := fun x ↦ by
  simpa only [Int.cast_one] using delange_add_intCast q x 1

/-- The base-`q` Delange function vanishes at every integer. -/
@[simp]
theorem delange_intCast (q : ℕ) (m : ℤ) : delange q m = 0 := by
  unfold delange
  have h0 : ∀ j : ℕ, ((q : ℝ)⁻¹) ^ j * delangeGen q ((q : ℝ) ^ j * (m : ℝ)) = 0 := fun j ↦ by
    have harg : (q : ℝ) ^ j * (m : ℝ) = (((q : ℤ) ^ j * m : ℤ) : ℝ) := by push_cast; rfl
    rw [harg, delangeGen_intCast, mul_zero]
  simp_rw [h0]
  simp

/-- The base-`q` Delange function vanishes at `0`. -/
@[simp]
theorem delange_zero (q : ℕ) : delange q 0 = 0 := by
  simpa only [Int.cast_zero] using delange_intCast q 0

/-- The base-`q` Delange function vanishes at `1`. -/
@[simp]
theorem delange_one (q : ℕ) : delange q 1 = 0 := by
  simpa only [Int.cast_one] using delange_intCast q 1

/-- The base-`q` Delange function is an even function. -/
@[simp]
theorem delange_neg (q : ℕ) (x : ℝ) : delange q (-x) = delange q x := by
  unfold delange
  refine tsum_congr fun j ↦ ?_
  rw [mul_neg, delangeGen_neg]

/-- Reflection symmetry of `Real.delange q` about `1 / 2`: `delange q (1 - x) = delange q x`. -/
theorem delange_one_sub (q : ℕ) (x : ℝ) : delange q (1 - x) = delange q x := by
  rw [show (1 : ℝ) - x = -x + (1 : ℤ) by push_cast; ring, delange_add_intCast, delange_neg]

/-- The base-`q` Delange function is nonnegative everywhere on `ℝ`. -/
theorem delange_nonneg (q : ℕ) (x : ℝ) : 0 ≤ delange q x :=
  tsum_nonneg (delange_term_nonneg q x)

/-- Uniform upper bound `delange q x ≤ q ^ 2 / (4 * (q - 1))` for every base `2 ≤ q`. -/
theorem delange_le_of_two_le {q : ℕ} (hq : 2 ≤ q) (x : ℝ) :
    delange q x ≤ (q : ℝ) ^ 2 / (4 * ((q : ℝ) - 1)) := by
  have hgeom := summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹)
    (inv_lt_one_of_two_le hq)
  calc delange q x
      ≤ ∑' j : ℕ, ((q : ℝ) / 4) * ((q : ℝ)⁻¹) ^ j :=
        (summable_delange_term hq x).tsum_le_tsum (delange_term_le q x) (hgeom.mul_left _)
    _ = ((q : ℝ) / 4) * (1 - (q : ℝ)⁻¹)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_two_le hq)]
    _ = (q : ℝ) ^ 2 / (4 * ((q : ℝ) - 1)) := by
        have hq0 : (q : ℝ) ≠ 0 := by positivity
        have hq1 : (q : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show q ≠ 1 by omega))
        field_simp [hq0, hq1]

/-- Self-similar functional equation for the base-`q` Delange function (`2 ≤ q`):
`delange q x = delangeGen q x + q⁻¹ * delange q (q * x)`. -/
theorem delange_eq_delangeGen_add {q : ℕ} (hq : 2 ≤ q) (x : ℝ) :
    delange q x = delangeGen q x + (q : ℝ)⁻¹ * delange q ((q : ℝ) * x) := by
  rw [delange_def, (summable_delange_term hq x).tsum_eq_zero_add]
  simp only [pow_zero, one_mul]
  congr 1
  rw [delange_def, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  have harg : (q : ℝ) ^ (j + 1) * x = (q : ℝ) ^ j * ((q : ℝ) * x) := by rw [pow_succ]; ring
  rw [harg, pow_succ, mul_assoc, mul_left_comm ((q : ℝ)⁻¹)]

/-- Uniqueness of bounded solutions to the base-`q` Delange functional equation (`2 ≤ q`):
any bounded function `f : ℝ → ℝ` satisfying `f x = delangeGen q x + q⁻¹ * f (q * x)` for all `x`
coincides identically with `Real.delange q`. -/
theorem eq_delange_of_bounded_of_funcEq {q : ℕ} (hq : 2 ≤ q) {f : ℝ → ℝ}
    (hbdd : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    (hfeq : ∀ x, f x = delangeGen q x + (q : ℝ)⁻¹ * f ((q : ℝ) * x)) :
    f = delange q := by
  obtain ⟨B, hB⟩ := hbdd
  let C : ℝ := |B| + (q : ℝ) ^ 2 / (4 * ((q : ℝ) - 1))
  have hdiff_bdd : ∀ x, |f x - delange q x| ≤ C := fun x ↦ by
    have hD0 : 0 ≤ delange q x := delange_nonneg q x
    have hD1 : delange q x ≤ (q : ℝ) ^ 2 / (4 * ((q : ℝ) - 1)) := delange_le_of_two_le hq x
    calc |f x - delange q x|
        ≤ |f x| + |delange q x| := abs_sub _ _
      _ ≤ B + (q : ℝ) ^ 2 / (4 * ((q : ℝ) - 1)) := by rw [abs_of_nonneg hD0]; linarith [hB x]
      _ ≤ C := by dsimp [C]; linarith [le_abs_self B]
  have hiter : ∀ (n : ℕ) (x : ℝ),
      f x - delange q x =
        ((q : ℝ)⁻¹) ^ n * (f ((q : ℝ) ^ n * x) - delange q ((q : ℝ) ^ n * x)) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      have h1 : f x - delange q x = (q : ℝ)⁻¹ * (f ((q : ℝ) * x) - delange q ((q : ℝ) * x)) := by
        rw [hfeq x, delange_eq_delangeGen_add hq x]; ring
      have harg : (q : ℝ) ^ n * ((q : ℝ) * x) = (q : ℝ) ^ (n + 1) * x := by rw [pow_succ]; ring
      rw [h1, ih ((q : ℝ) * x), harg, ← mul_assoc, ← pow_succ']
  funext x
  have hbound : ∀ n : ℕ, |f x - delange q x| ≤ C * ((q : ℝ)⁻¹) ^ n := fun n ↦ by
    rw [hiter n x, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((q : ℝ)⁻¹) ^ n), mul_comm]
    exact mul_le_mul_of_nonneg_right (hdiff_bdd _) (by positivity)
  have htend : Tendsto (fun n : ℕ ↦ C * ((q : ℝ)⁻¹) ^ n) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_two_le hq)).const_mul C
  have hle : |f x - delange q x| ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hbound)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- Exact tail identity for `Real.delange q` (`2 ≤ q`):
`delange q x - delangePartialSum q n x = (q⁻¹) ^ n * delange q (q ^ n * x)`. -/
theorem delange_sub_delangePartialSum {q : ℕ} (hq : 2 ≤ q) (n : ℕ) (x : ℝ) :
    delange q x - delangePartialSum q n x = ((q : ℝ)⁻¹) ^ n * delange q ((q : ℝ) ^ n * x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hstep := ih ((q : ℝ) * x)
    have hmul : delangePartialSum q (n + 1) x =
        delangeGen q x + (q : ℝ)⁻¹ * delangePartialSum q n ((q : ℝ) * x) := by
      unfold delangePartialSum
      rw [Finset.sum_range_succ', pow_zero, pow_zero, one_mul, one_mul, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have harg : (q : ℝ) ^ (j + 1) * x = (q : ℝ) ^ j * ((q : ℝ) * x) := by rw [pow_succ]; ring
      rw [harg, pow_succ', mul_assoc]
    rw [delange_eq_delangeGen_add hq x, hmul]
    have harg : (q : ℝ) ^ n * ((q : ℝ) * x) = (q : ℝ) ^ (n + 1) * x := by rw [pow_succ]; ring
    calc delangeGen q x + (q : ℝ)⁻¹ * delange q ((q : ℝ) * x) -
            (delangeGen q x + (q : ℝ)⁻¹ * delangePartialSum q n ((q : ℝ) * x))
        = (q : ℝ)⁻¹ * (delange q ((q : ℝ) * x) - delangePartialSum q n ((q : ℝ) * x)) := by ring
      _ = (q : ℝ)⁻¹ * (((q : ℝ)⁻¹) ^ n * delange q ((q : ℝ) ^ n * ((q : ℝ) * x))) := by rw [hstep]
      _ = ((q : ℝ)⁻¹) ^ (n + 1) * delange q ((q : ℝ) ^ (n + 1) * x) := by
          rw [harg, ← mul_assoc, ← pow_succ']

/-- Galkin–Galkina fractional-part series representation of `Real.delange q` (`2 ≤ q`):
`delange q x = {x} (1 - {x}) + (q - 1) ∑' j, q⁻ʲ {qʲ x} (1 - {qʲ x})`. -/
theorem delange_eq_fract_add_tsum {q : ℕ} (hq : 2 ≤ q) (x : ℝ) :
    delange q x =
      Int.fract x * (1 - Int.fract x) +
        ((q : ℝ) - 1) *
          ∑' j : ℕ, ((q : ℝ)⁻¹) ^ j * (Int.fract ((q : ℝ) ^ j * x) *
            (1 - Int.fract ((q : ℝ) ^ j * x))) := by
  have hquad_nonneg : ∀ y : ℝ, 0 ≤ Int.fract y * (1 - Int.fract y) := fun y ↦
    mul_nonneg (Int.fract_nonneg y) (sub_nonneg.mpr (Int.fract_lt_one y).le)
  have hquad_le : ∀ y : ℝ, Int.fract y * (1 - Int.fract y) ≤ 1 / 4 := fun y ↦ by
    nlinarith [sq_nonneg (Int.fract y - 1 / 2)]
  have hgeom := summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹)
    (inv_lt_one_of_two_le hq)
  have hsumm : ∀ y : ℝ, Summable fun j : ℕ ↦
      ((q : ℝ)⁻¹) ^ j * (Int.fract ((q : ℝ) ^ j * y) * (1 - Int.fract ((q : ℝ) ^ j * y))) :=
    fun y ↦ Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (by positivity) (hquad_nonneg _))
      (fun j ↦ by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hquad_le _) (by positivity))
      (hgeom.mul_left (1 / 4))
  let h : ℝ → ℝ := fun y ↦
    Int.fract y * (1 - Int.fract y) +
      ((q : ℝ) - 1) *
        ∑' j : ℕ, ((q : ℝ)⁻¹) ^ j * (Int.fract ((q : ℝ) ^ j * y) *
          (1 - Int.fract ((q : ℝ) ^ j * y)))
  have h_eq : h = delange q := by
    refine eq_delange_of_bounded_of_funcEq hq ?_ ?_
    · refine ⟨1 / 4 + ((q : ℝ) - 1) * ((1 / 4) * (1 - (q : ℝ)⁻¹)⁻¹), fun y ↦ ?_⟩
      have htsum_nonneg : 0 ≤ ∑' j : ℕ, ((q : ℝ)⁻¹) ^ j *
          (Int.fract ((q : ℝ) ^ j * y) * (1 - Int.fract ((q : ℝ) ^ j * y))) :=
        tsum_nonneg fun j ↦ mul_nonneg (by positivity) (hquad_nonneg _)
      have htsum_le : (∑' j : ℕ, ((q : ℝ)⁻¹) ^ j *
          (Int.fract ((q : ℝ) ^ j * y) * (1 - Int.fract ((q : ℝ) ^ j * y)))) ≤
          (1 / 4) * (1 - (q : ℝ)⁻¹)⁻¹ := by
        calc _ ≤ ∑' j : ℕ, (1 / 4 : ℝ) * ((q : ℝ)⁻¹) ^ j :=
              (hsumm y).tsum_le_tsum (fun j ↦ by
                rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hquad_le _) (by positivity))
                (hgeom.mul_left _)
          _ = (1 / 4) * (1 - (q : ℝ)⁻¹)⁻¹ := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_two_le hq)]
      have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
        have : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
        linarith
      have hy_nonneg : 0 ≤ h y := add_nonneg (hquad_nonneg y) (mul_nonneg hq1 htsum_nonneg)
      rw [abs_of_nonneg hy_nonneg]
      dsimp only [h]
      nlinarith [hquad_le y]
    · intro y
      dsimp only [h]
      rw [(hsumm y).tsum_eq_zero_add]
      simp only [pow_zero, one_mul]
      have hshift : (∑' j : ℕ, ((q : ℝ)⁻¹) ^ (j + 1) *
          (Int.fract ((q : ℝ) ^ (j + 1) * y) * (1 - Int.fract ((q : ℝ) ^ (j + 1) * y)))) =
          (q : ℝ)⁻¹ * ∑' j : ℕ, ((q : ℝ)⁻¹) ^ j *
            (Int.fract ((q : ℝ) ^ j * ((q : ℝ) * y)) *
              (1 - Int.fract ((q : ℝ) ^ j * ((q : ℝ) * y)))) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        have harg : (q : ℝ) ^ (j + 1) * y = (q : ℝ) ^ j * ((q : ℝ) * y) := by rw [pow_succ]; ring
        rw [harg, pow_succ', mul_assoc]
      rw [hshift, delangeGen_eq_fract_sub_fract hq y]
      ring
  exact (congrFun h_eq x).symm

/-! ### Piecewise linearity, digit-sum sampling, and cell self-similarity -/

private lemma sum_digits_range_eq {q n m : ℕ} (hq : 2 ≤ q) (hm : m < q ^ n) :
    ∑ j ∈ Finset.range n, (m / q ^ (n - 1 - j) % q) = (q.digits m).sum := by
  have hlen : (q.digits m).length ≤ n :=
    (Nat.digits_length_le_iff (by omega : 1 < q) m).mpr hm
  have hrev : ∑ j ∈ Finset.range n, (m / q ^ (n - 1 - j) % q) =
      ∑ i ∈ Finset.range n, (m / q ^ i % q) := by
    refine Finset.sum_nbij (fun j ↦ n - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      dsimp only at heq
      omega
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_range] at hi
      exact ⟨n - 1 - i, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
    · intro _ _; rfl
  rw [hrev]
  have hgetD : ∑ i ∈ Finset.range n, (m / q ^ i % q) =
      ∑ i ∈ Finset.range n, (q.digits m).getD i 0 :=
    Finset.sum_congr rfl fun i _ ↦ (Nat.getD_digits m i hq).symm
  rw [hgetD]
  have hsplit : ∑ i ∈ Finset.range n, (q.digits m).getD i 0 =
      ∑ i ∈ Finset.range (q.digits m).length, (q.digits m).getD i 0 := by
    symm
    refine Finset.sum_subset (Finset.range_mono hlen) fun i hi hnot ↦ ?_
    rw [Finset.mem_range] at hi hnot
    simp [List.getD_eq_getElem?_getD, hnot]
  rw [hsplit]
  have hof : List.ofFn (fun i : Fin (q.digits m).length ↦ (q.digits m)[i]) = q.digits m :=
    List.ofFn_getElem (xs := q.digits m)
  calc ∑ i ∈ Finset.range (q.digits m).length, (q.digits m).getD i 0
      = ∑ i : Fin (q.digits m).length, (q.digits m).getD i 0 :=
        (Fin.sum_univ_eq_sum_range (fun i ↦ (q.digits m).getD i 0) (q.digits m).length).symm
    _ = ∑ i : Fin (q.digits m).length, (q.digits m)[i] := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [List.getD_eq_getElem?_getD, i.isLt]
    _ = (List.ofFn (fun i : Fin (q.digits m).length ↦ (q.digits m)[i])).sum := by
        rw [List.sum_ofFn]
    _ = (q.digits m).sum := by rw [hof]

private lemma delangeGen_cell_step {q n m j : ℕ} (hq : 2 ≤ q) (hj : j < n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ((q : ℝ)⁻¹) ^ j * delangeGen q ((q : ℝ) ^ j * (((m : ℝ) + t) / (q : ℝ) ^ n)) =
      ((q : ℝ)⁻¹) ^ j * delangeGen q ((q : ℝ) ^ j * ((m : ℝ) / (q : ℝ) ^ n)) +
        ((q : ℝ)⁻¹) ^ n * (((q : ℝ) - 1 - 2 * ((m / q ^ (n - 1 - j) % q : ℕ) : ℝ)) * t) := by
  have hqpos : (0 : ℝ) < q := by positivity
  have hq0 : (q : ℝ) ≠ 0 := hqpos.ne'
  set i : ℕ := n - 1 - j
  have hni : n = j + (i + 1) := by omega
  set a : ℕ := m / q ^ (i + 1)
  set d : ℕ := (m / q ^ i) % q
  set r : ℕ := m % q ^ i
  have hd_lt : d < q := Nat.mod_lt _ (by omega)
  have hr_lt : r < q ^ i := Nat.mod_lt _ (pow_pos (by omega) i)
  have hm_decomp : m = a * q ^ (i + 1) + d * q ^ i + r := by
    have h1 : m = (m / q ^ i) * q ^ i + r := by
      have h := Nat.div_add_mod m (q ^ i)
      rw [Nat.mul_comm] at h
      exact h.symm
    have h2 : m / q ^ i = a * q + d := by
      have hdiv : m / q ^ i / q = a := by
        dsimp only [a]; rw [Nat.div_div_eq_div_mul, ← pow_succ]
      have h := Nat.div_add_mod (m / q ^ i) q
      rw [hdiv, Nat.mul_comm] at h
      exact h.symm
    calc m = (a * q + d) * q ^ i + r := by rw [← h2]; exact h1
      _ = a * (q ^ i * q) + d * q ^ i + r := by ring
      _ = a * q ^ (i + 1) + d * q ^ i + r := by rw [pow_succ]
  set u₀ : ℝ := (r : ℝ) / (q : ℝ) ^ i
  set u₁ : ℝ := ((r : ℝ) + t) / (q : ℝ) ^ i
  have hu₀_mem : u₀ ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
    exact_mod_cast hr_lt.le
  have hu₁_mem : u₁ ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg r) ht.1) (by positivity),
      (div_le_one (by positivity)).mpr ?_⟩
    have hr1 : (r : ℝ) + 1 ≤ (q : ℝ) ^ i := by exact_mod_cast hr_lt
    linarith [ht.2]
  have harg : ∀ s : ℝ, (q : ℝ) ^ j * (((m : ℝ) + s) / (q : ℝ) ^ n) =
      (((d : ℝ) + ((r : ℝ) + s) / (q : ℝ) ^ i) / (q : ℝ)) + ((a : ℤ) : ℝ) := fun s ↦ by
    have hm' : (m : ℝ) = (a : ℝ) * (q : ℝ) ^ (i + 1) + (d : ℝ) * (q : ℝ) ^ i + (r : ℝ) := by
      exact_mod_cast hm_decomp
    rw [hm', hni, pow_add, pow_succ]
    have hqi : (q : ℝ) ^ i ≠ 0 := by positivity
    have hqj : (q : ℝ) ^ j ≠ 0 := by positivity
    push_cast
    field_simp [hq0, hqi, hqj]
    ring
  have hmem_int : ∀ u : ℝ, u ∈ Icc (0 : ℝ) 1 →
      ((d : ℝ) + u) / (q : ℝ) ∈ Icc ((d : ℝ) / (q : ℝ)) (((d : ℝ) + 1) / (q : ℝ)) := fun u hu ↦
    ⟨div_le_div_of_nonneg_right (by linarith [hu.1]) hqpos.le,
     div_le_div_of_nonneg_right (by linarith [hu.2]) hqpos.le⟩
  have hval_t : delangeGen q ((q : ℝ) ^ j * (((m : ℝ) + t) / (q : ℝ) ^ n)) =
      ((q : ℝ) - 1 - 2 * (d : ℝ)) * (((d : ℝ) + u₁) / (q : ℝ)) +
        (d : ℝ) * ((d : ℝ) + 1) / (q : ℝ) := by
    rw [harg t, delangeGen_add_intCast, delangeGen_eq_on_Icc hq hd_lt (hmem_int u₁ hu₁_mem)]
  have hval_0 : delangeGen q ((q : ℝ) ^ j * ((m : ℝ) / (q : ℝ) ^ n)) =
      ((q : ℝ) - 1 - 2 * (d : ℝ)) * (((d : ℝ) + u₀) / (q : ℝ)) +
        (d : ℝ) * ((d : ℝ) + 1) / (q : ℝ) := by
    have h0 := harg 0
    simp only [add_zero] at h0
    rw [h0, delangeGen_add_intCast, delangeGen_eq_on_Icc hq hd_lt (hmem_int u₀ hu₀_mem)]
  rw [hval_t, hval_0, hni]
  dsimp only [u₁, u₀]
  have hqi : (q : ℝ) ^ i ≠ 0 := by positivity
  have hqj : (q : ℝ) ^ j ≠ 0 := by positivity
  simp only [inv_pow]
  rw [pow_add, pow_succ]
  field_simp [hq0, hqi, hqj]
  ring

/-- Parameterized piecewise linearity of `Real.delangePartialSum q n` on the level-`n` cell
`[m / q ^ n, (m + 1) / q ^ n]` (`2 ≤ q`, `m < q ^ n`, `t ∈ [0, 1]`). -/
theorem delangePartialSum_cell_eq {q n m : ℕ} (hq : 2 ≤ q) (hm : m < q ^ n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    delangePartialSum q n (((m : ℝ) + t) / (q : ℝ) ^ n) =
      delangePartialSum q n ((m : ℝ) / (q : ℝ) ^ n) +
        ((q : ℝ)⁻¹) ^ n * ((((q : ℝ) - 1) * (n : ℝ) - 2 * ((q.digits m).sum : ℝ)) * t) := by
  unfold delangePartialSum
  have hsum : ∑ j ∈ Finset.range n,
        ((q : ℝ)⁻¹) ^ j * delangeGen q ((q : ℝ) ^ j * (((m : ℝ) + t) / (q : ℝ) ^ n)) =
      ∑ j ∈ Finset.range n,
        (((q : ℝ)⁻¹) ^ j * delangeGen q ((q : ℝ) ^ j * ((m : ℝ) / (q : ℝ) ^ n)) +
          ((q : ℝ)⁻¹) ^ n * (((q : ℝ) - 1 - 2 * ((m / q ^ (n - 1 - j) % q : ℕ) : ℝ)) * t)) :=
    Finset.sum_congr rfl fun j hj ↦ delangeGen_cell_step hq (Finset.mem_range.mp hj) ht
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  congr 2
  have hdig : (∑ j ∈ Finset.range n, ((m / q ^ (n - 1 - j) % q : ℕ) : ℝ)) =
      ((q.digits m).sum : ℝ) := by
    exact_mod_cast sum_digits_range_eq hq hm
  have hlin : ∑ j ∈ Finset.range n, ((q : ℝ) - 1 - 2 * ((m / q ^ (n - 1 - j) % q : ℕ) : ℝ)) =
      ((q : ℝ) - 1) * (n : ℝ) - 2 * ∑ j ∈ Finset.range n, ((m / q ^ (n - 1 - j) % q : ℕ) : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm,
      ← Finset.mul_sum]
  rw [hlin, hdig]

/-- On each level-`n` cell `[m / q ^ n, (m + 1) / q ^ n]` (`2 ≤ q`, `m < q ^ n`),
`Real.delangePartialSum q n` is affine with slope `(q - 1) * n - 2 * (q.digits m).sum`. -/
theorem delangePartialSum_eq_on_cell {q n m : ℕ} (hq : 2 ≤ q) (hm : m < q ^ n) {x : ℝ}
    (hx : x ∈ Icc ((m : ℝ) / (q : ℝ) ^ n) (((m : ℝ) + 1) / (q : ℝ) ^ n)) :
    delangePartialSum q n x =
      delangePartialSum q n ((m : ℝ) / (q : ℝ) ^ n) +
        (((q : ℝ) - 1) * (n : ℝ) - 2 * ((q.digits m).sum : ℝ)) *
          (x - (m : ℝ) / (q : ℝ) ^ n) := by
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  set t : ℝ := (q : ℝ) ^ n * x - (m : ℝ)
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    constructor
    · linarith [(div_le_iff₀ hqn_pos).mp hx.1]
    · linarith [(le_div_iff₀ hqn_pos).mp hx.2]
  have hx_eq : x = ((m : ℝ) + t) / (q : ℝ) ^ n := by
    dsimp only [t]
    field_simp [hqn_pos.ne']
    ring
  have hdiff : x - (m : ℝ) / (q : ℝ) ^ n = ((q : ℝ)⁻¹) ^ n * t := by
    rw [hx_eq, inv_pow]
    field_simp [hqn_pos.ne']
    ring
  rw [hx_eq, delangePartialSum_cell_eq hq hm ht, ← hx_eq, hdiff]
  ring

/-- Exact digit-sum sampling formula for `Real.delangePartialSum q n` at `m / q ^ n`
(`2 ≤ q`, `0 ≤ m ≤ q ^ n`). -/
theorem delangePartialSum_div_pow {q n m : ℕ} (hq : 2 ≤ q) (hm : m ≤ q ^ n) :
    delangePartialSum q n ((m : ℝ) / (q : ℝ) ^ n) =
      (((q : ℝ) - 1) * (n : ℝ) * (m : ℝ) -
        2 * ∑ k ∈ Finset.range m, ((q.digits k).sum : ℝ)) / (q : ℝ) ^ n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < q ^ n := by omega
    have hstep := delangePartialSum_cell_eq hq hm_lt (t := 1) ⟨zero_le_one, le_rfl⟩
    rw [ih hm_lt.le] at hstep
    rw [Nat.cast_succ, hstep, Finset.sum_range_succ, inv_pow]
    have hqn0 : (q : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hqn0]
    ring

/-- At every `q`-adic rational `m / q ^ n` (`2 ≤ q`, `m : ℤ`), the Delange series agrees with its
`n`-th partial sum because all tail terms vanish. -/
theorem delange_div_pow_eq_delangePartialSum {q n : ℕ} (hq : 2 ≤ q) (m : ℤ) :
    delange q ((m : ℝ) / (q : ℝ) ^ n) = delangePartialSum q n ((m : ℝ) / (q : ℝ) ^ n) := by
  have htail := delange_sub_delangePartialSum hq n ((m : ℝ) / (q : ℝ) ^ n)
  have hqn0 : (q : ℝ) ^ n ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hqn0, delange_intCast, mul_zero] at htail
  linarith

/-- Exact digit-sum sampling formula for `Real.delange q` at `m / q ^ n`
(`2 ≤ q`, `0 ≤ m ≤ q ^ n`). -/
theorem delange_div_pow {q n m : ℕ} (hq : 2 ≤ q) (hm : m ≤ q ^ n) :
    delange q ((m : ℝ) / (q : ℝ) ^ n) =
      (((q : ℝ) - 1) * (n : ℝ) * (m : ℝ) -
        2 * ∑ k ∈ Finset.range m, ((q.digits k).sum : ℝ)) / (q : ℝ) ^ n := by
  have h := delange_div_pow_eq_delangePartialSum (n := n) hq (m : ℤ)
  rw [Int.cast_natCast] at h
  rw [h, delangePartialSum_div_pow hq hm]

/-- Forward cell self-similarity of `Real.delange q` (`2 ≤ q`, `m < q ^ n`, `t ∈ [0, 1]`):
on `[m / q ^ n, (m + 1) / q ^ n]`, `delange q` is the affine interpolant of slope
`(q - 1) * n - 2 * (q.digits m).sum` plus a copy of `delange q` scaled by `q⁻ⁿ`. -/
theorem delange_cell_add {q n m : ℕ} (hq : 2 ≤ q) (hm : m < q ^ n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    delange q (((m : ℝ) + t) / (q : ℝ) ^ n) =
      delange q ((m : ℝ) / (q : ℝ) ^ n) +
        ((q : ℝ)⁻¹) ^ n *
          ((((q : ℝ) - 1) * (n : ℝ) - 2 * ((q.digits m).sum : ℝ)) * t + delange q t) := by
  have hqn0 : (q : ℝ) ^ n ≠ 0 := by positivity
  have htail := delange_sub_delangePartialSum hq n (((m : ℝ) + t) / (q : ℝ) ^ n)
  rw [mul_div_cancel₀ _ hqn0, add_comm (m : ℝ) t, ← Int.cast_natCast m, delange_add_intCast,
    Int.cast_natCast, add_comm t (m : ℝ)] at htail
  have hpart := delangePartialSum_cell_eq hq hm ht
  have hsamp := delange_div_pow_eq_delangePartialSum (n := n) hq (m : ℤ)
  rw [Int.cast_natCast] at hsamp
  linarith

/-- Backward cell self-similarity of `Real.delange q` (`2 ≤ q`, `1 ≤ m ≤ q ^ n`, `t ∈ [0, 1]`):
expanding leftward from the right endpoint `m / q ^ n` of `[(m - 1) / q ^ n, m / q ^ n]`. -/
theorem delange_cell_sub {q n m : ℕ} (hq : 2 ≤ q) (hm1 : 1 ≤ m) (hm : m ≤ q ^ n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    delange q (((m : ℝ) - t) / (q : ℝ) ^ n) =
      delange q ((m : ℝ) / (q : ℝ) ^ n) +
        ((q : ℝ)⁻¹) ^ n *
          ((2 * ((q.digits (m - 1)).sum : ℝ) - ((q : ℝ) - 1) * (n : ℝ)) * t + delange q t) := by
  have hm_sub : m - 1 < q ^ n := by omega
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
  have h1 := delange_cell_add hq hm_sub (t := 1 - t) ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  have h2 := delange_cell_add hq hm_sub (t := 1) ⟨zero_le_one, le_rfl⟩
  rw [hcast] at h1 h2
  have harg1 : ((m : ℝ) - 1 + (1 - t)) / (q : ℝ) ^ n = ((m : ℝ) - t) / (q : ℝ) ^ n := by ring
  have harg2 : ((m : ℝ) - 1 + 1) / (q : ℝ) ^ n = (m : ℝ) / (q : ℝ) ^ n := by ring
  rw [harg1, delange_one_sub] at h1
  rw [harg2, delange_one, add_zero, mul_one] at h2
  linarith

/-! ### Odd-base and base-`3` sharp bounds, unique maximizer, and increment supremum -/

/-- For every odd base `q ≥ 3`, `Real.delangeGen q x ≤ (q ^ 2 - 1) / (4 * q)`. -/
theorem delangeGen_le_of_odd {q : ℕ} (hq : 2 ≤ q) (hodd : Odd q) (x : ℝ) :
    delangeGen q x ≤ ((q : ℝ) ^ 2 - 1) / (4 * (q : ℝ)) := by
  obtain ⟨r, hr⟩ := hodd
  rw [delangeGen_eq_delangeRaw_fract hq]
  have hle : delangeRaw hq (Int.fract x) ≤ delangeLine q r (Int.fract x) :=
    Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
  have hval : delangeLine q r (Int.fract x) = ((q : ℝ) ^ 2 - 1) / (4 * (q : ℝ)) := by
    have hq' : (q : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hr
    simp only [delangeLine, hq']
    have hden : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hden]
    ring
  rwa [hval] at hle

/-- For every odd base `q ≥ 3`, `Real.delangeGen q (1 / 2) = (q ^ 2 - 1) / (4 * q)`. -/
theorem delangeGen_half_of_odd {q : ℕ} (hq : 2 ≤ q) (hodd : Odd q) :
    delangeGen q (1 / 2) = ((q : ℝ) ^ 2 - 1) / (4 * (q : ℝ)) := by
  obtain ⟨r, hr⟩ := hodd
  have hq' : (q : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hr
  have hqpos : (0 : ℝ) < q := by positivity
  have hmem : (1 / 2 : ℝ) ∈ Icc ((r : ℝ) / (q : ℝ)) (((r : ℝ) + 1) / (q : ℝ)) := by
    constructor
    · rw [div_le_div_iff₀ hqpos zero_lt_two]; linarith
    · rw [div_le_div_iff₀ zero_lt_two hqpos]; linarith
  rw [delangeGen_eq_on_Icc hq (by omega) hmem, hq']
  have hden : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- For every odd base `q ≥ 3`, `Real.delange q x ≤ (q + 1) / 4` for all `x : ℝ`. -/
theorem delange_le_of_odd {q : ℕ} (hq : 2 ≤ q) (hodd : Odd q) (x : ℝ) :
    delange q x ≤ ((q : ℝ) + 1) / 4 := by
  have hgeom := summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹)
    (inv_lt_one_of_two_le hq)
  calc delange q x
      ≤ ∑' j : ℕ, (((q : ℝ) ^ 2 - 1) / (4 * (q : ℝ))) * ((q : ℝ)⁻¹) ^ j :=
        (summable_delange_term hq x).tsum_le_tsum
          (fun j ↦ by
            rw [mul_comm (((q : ℝ) ^ 2 - 1) / (4 * (q : ℝ)))]
            exact mul_le_mul_of_nonneg_left (delangeGen_le_of_odd hq hodd _) (by positivity))
          (hgeom.mul_left _)
    _ = (((q : ℝ) ^ 2 - 1) / (4 * (q : ℝ))) * (1 - (q : ℝ)⁻¹)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_two_le hq)]
    _ = ((q : ℝ) + 1) / 4 := by
        have hq0 : (q : ℝ) ≠ 0 := by positivity
        have hq1 : (q : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show q ≠ 1 by omega))
        field_simp [hq0, hq1]
        ring

/-- For every odd base `q ≥ 3`, `Real.delange q (1 / 2) = (q + 1) / 4`. -/
theorem delange_half_of_odd {q : ℕ} (hq : 2 ≤ q) (hodd : Odd q) :
    delange q (1 / 2) = ((q : ℝ) + 1) / 4 := by
  unfold delange
  have hterm : ∀ j : ℕ, ((q : ℝ)⁻¹) ^ j * delangeGen q ((q : ℝ) ^ j * (1 / 2)) =
      (((q : ℝ) ^ 2 - 1) / (4 * (q : ℝ))) * ((q : ℝ)⁻¹) ^ j := fun j ↦ by
    obtain ⟨m, hm⟩ := hodd.pow (n := j)
    have harg : (q : ℝ) ^ j * (1 / 2) = (1 / 2 : ℝ) + ((m : ℤ) : ℝ) := by
      have hpow : (q : ℝ) ^ j = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
      rw [hpow]
      push_cast
      ring
    rw [harg, delangeGen_add_intCast, delangeGen_half_of_odd hq hodd, mul_comm]
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_two_le hq)]
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hq1 : (q : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show q ≠ 1 by omega))
  field_simp [hq0, hq1]
  ring

private lemma mem_middle_cell_of_delangeGen_eq_max {q r : ℕ} (hq : 2 ≤ q) (hr : q = 2 * r + 1)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (heq : delangeGen q y = ((q : ℝ) ^ 2 - 1) / (4 * (q : ℝ))) :
    (r : ℝ) / (q : ℝ) ≤ y ∧ y ≤ ((r : ℝ) + 1) / (q : ℝ) := by
  have hr_pos : 1 ≤ r := by omega
  have hqpos : (0 : ℝ) < q := by positivity
  have hq' : (q : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hr
  have hleft : ∀ u : ℝ, u ∈ Icc (0 : ℝ) 1 → u < (r : ℝ) / (q : ℝ) →
      delangeGen q u < ((q : ℝ) ^ 2 - 1) / (4 * (q : ℝ)) := by
    intro u hu hlt
    rw [delangeGen_eq_delangeRaw_of_mem_Icc hq hu]
    have hle : delangeRaw hq u ≤ delangeLine q (r - 1) u :=
      Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
    have hline : delangeLine q (r - 1) u =
        2 * u + ((r : ℝ) - 1) * (r : ℝ) / (q : ℝ) := by
      have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr_pos, Nat.cast_one]
      simp only [delangeLine, hr1, hq']
      ring
    have hmax : ((q : ℝ) ^ 2 - 1) / (4 * (q : ℝ)) =
        2 * ((r : ℝ) / (q : ℝ)) + ((r : ℝ) - 1) * (r : ℝ) / (q : ℝ) := by
      rw [hq']
      have hden : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hden]
      ring
    linarith
  constructor
  · by_contra hlt
    push Not at hlt
    exact (hleft y hy hlt).ne heq
  · by_contra hgt
    push Not at hgt
    have h1y : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hy.2, by linarith [hy.1]⟩
    have h1y_lt : 1 - y < (r : ℝ) / (q : ℝ) := by
      have hsum : (r : ℝ) / (q : ℝ) + ((r : ℝ) + 1) / (q : ℝ) = 1 := by
        rw [hq']
        have hden : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hden]
        ring
      linarith
    have hsymm : delangeGen q (1 - y) = ((q : ℝ) ^ 2 - 1) / (4 * (q : ℝ)) := by
      rw [delangeGen_one_sub, heq]
    exact (hleft (1 - y) h1y h1y_lt).ne hsymm

/-- Unique global maximizer of `Real.delange q` on `[0, 1]` for every odd base `q ≥ 3`:
`delange q x = (q + 1) / 4 ↔ x = 1 / 2`. -/
theorem delange_eq_max_of_odd_iff {q : ℕ} (hq : 2 ≤ q) (hodd : Odd q) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : delange q x = ((q : ℝ) + 1) / 4 ↔ x = 1 / 2 := by
  constructor
  · intro heq
    obtain ⟨r, hr⟩ := hodd
    have hqpos : (0 : ℝ) < q := by positivity
    have hq' : (q : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hr
    have hdist : ∀ n : ℕ, ∀ y ∈ Icc (0 : ℝ) 1, delange q y = ((q : ℝ) + 1) / 4 →
        |y - 1 / 2| ≤ (1 / 2) * ((q : ℝ)⁻¹) ^ n := by
      intro n
      induction n with
      | zero =>
        intro y hy _
        rw [pow_zero, mul_one, abs_le]
        constructor <;> linarith [hy.1, hy.2]
      | succ n ih =>
        intro y hy hyeq
        have hfeq := delange_eq_delangeGen_add hq y
        have hgen_le := delangeGen_le_of_odd hq ⟨r, hr⟩ y
        have hdel_le := delange_le_of_odd hq ⟨r, hr⟩ ((q : ℝ) * y)
        have hcomb : ((q : ℝ) ^ 2 - 1) / (4 * (q : ℝ)) + (q : ℝ)⁻¹ * (((q : ℝ) + 1) / 4) =
            ((q : ℝ) + 1) / 4 := by
          field_simp [hqpos.ne']
          ring
        have hgen_eq : delangeGen q y = ((q : ℝ) ^ 2 - 1) / (4 * (q : ℝ)) := by
          have : (q : ℝ)⁻¹ * delange q ((q : ℝ) * y) ≤ (q : ℝ)⁻¹ * (((q : ℝ) + 1) / 4) :=
            mul_le_mul_of_nonneg_left hdel_le (by positivity)
          linarith
        have hdel_eq : delange q ((q : ℝ) * y) = ((q : ℝ) + 1) / 4 := by
          have hmul_eq : (q : ℝ)⁻¹ * delange q ((q : ℝ) * y) =
              (q : ℝ)⁻¹ * (((q : ℝ) + 1) / 4) := by linarith
          exact mul_left_cancel₀ (inv_ne_zero hqpos.ne') hmul_eq
        have hmid := mem_middle_cell_of_delangeGen_eq_max hq hr hy hgen_eq
        set y' : ℝ := (q : ℝ) * y - (r : ℝ)
        have hy' : y' ∈ Icc (0 : ℝ) 1 := by
          constructor
          · linarith [(div_le_iff₀ hqpos).mp hmid.1]
          · linarith [(le_div_iff₀ hqpos).mp hmid.2]
        have hy'eq : delange q y' = ((q : ℝ) + 1) / 4 := by
          have hsub : y' = (q : ℝ) * y + (((- (r : ℤ)) : ℤ) : ℝ) := by
            dsimp only [y']; push_cast; ring
          rw [hsub, delange_add_intCast, hdel_eq]
        have hscale : y' - 1 / 2 = (q : ℝ) * (y - 1 / 2) := by
          dsimp only [y']; rw [hq']; ring
        have hih := ih y' hy' hy'eq
        rw [hscale, abs_mul, abs_of_pos hqpos] at hih
        calc |y - 1 / 2| = (q : ℝ)⁻¹ * ((q : ℝ) * |y - 1 / 2|) := by field_simp [hqpos.ne']
          _ ≤ (q : ℝ)⁻¹ * ((1 / 2) * ((q : ℝ)⁻¹) ^ n) :=
              mul_le_mul_of_nonneg_left hih (by positivity)
          _ = (1 / 2) * ((q : ℝ)⁻¹) ^ (n + 1) := by rw [pow_succ']; ring
    have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ((q : ℝ)⁻¹) ^ n) atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (inv_lt_one_of_two_le hq)).const_mul (1 / 2 : ℝ)
    have hle : |x - 1 / 2| ≤ 0 :=
      ge_of_tendsto htend (Eventually.of_forall fun n ↦ hdist n x hx heq)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  · rintro rfl
    exact delange_half_of_odd hq hodd

/-- Exact uniform tail error of `Real.delangePartialSum q n` for every odd base `q ≥ 3`:
`⨆ y : ℝ, |delange q y - delangePartialSum q n y| = (q⁻¹) ^ n * ((q + 1) / 4)`. -/
theorem iSup_abs_delange_sub_delangePartialSum_of_odd {q : ℕ} (hq : 2 ≤ q) (hodd : Odd q) (n : ℕ) :
    (⨆ y : ℝ, |delange q y - delangePartialSum q n y|) =
      ((q : ℝ)⁻¹) ^ n * (((q : ℝ) + 1) / 4) := by
  have hle : ∀ y : ℝ, |delange q y - delangePartialSum q n y| ≤
      ((q : ℝ)⁻¹) ^ n * (((q : ℝ) + 1) / 4) := fun y ↦ by
    rw [delange_sub_delangePartialSum hq n y,
      abs_of_nonneg (mul_nonneg (by positivity) (delange_nonneg q _))]
    exact mul_le_mul_of_nonneg_left (delange_le_of_odd hq hodd _) (by positivity)
  have hbdd : BddAbove (range fun y : ℝ ↦ |delange q y - delangePartialSum q n y|) :=
    ⟨((q : ℝ)⁻¹) ^ n * (((q : ℝ) + 1) / 4), by rintro _ ⟨y, rfl⟩; exact hle y⟩
  refine le_antisymm (ciSup_le hle) ?_
  have hqn0 : (q : ℝ) ^ n ≠ 0 := by positivity
  have hpt : |delange q ((1 / 2 : ℝ) / (q : ℝ) ^ n) -
      delangePartialSum q n ((1 / 2 : ℝ) / (q : ℝ) ^ n)| =
      ((q : ℝ)⁻¹) ^ n * (((q : ℝ) + 1) / 4) := by
    rw [delange_sub_delangePartialSum hq n, mul_div_cancel₀ _ hqn0,
      delange_half_of_odd hq hodd, abs_of_nonneg (by positivity)]
  rw [← hpt]
  exact le_ciSup hbdd ((1 / 2 : ℝ) / (q : ℝ) ^ n)

/-- Sharp global upper bound for the base-`3` Delange function: `delange 3 x ≤ 1`. -/
theorem delange_three_le_one (x : ℝ) : delange 3 x ≤ 1 := by
  have h := delange_le_of_odd (q := 3) (by omega) ⟨1, rfl⟩ x
  norm_num at h
  exact h

/-- Peak value of the base-`3` Delange function: `delange 3 (1 / 2) = 1`. -/
theorem delange_three_half : delange 3 (1 / 2) = 1 := by
  have h := delange_half_of_odd (q := 3) (by omega) ⟨1, rfl⟩
  norm_num at h
  exact h

/-- Value of the base-`3` Delange function at `1 / 3`: `delange 3 (1 / 3) = 2 / 3`. -/
theorem delange_three_third : delange 3 (1 / 3) = 2 / 3 := by
  rw [delange_eq_delangeGen_add (by omega : 2 ≤ 3) (1 / 3),
    show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, delange_one, mul_zero, add_zero,
    delangeGen_three_eq, distToInt_eq_of_mem_Icc_zero_half (by norm_num)]
  norm_num

/-- Unique global maximizer of `Real.delange 3` on `[0, 1]`:
`delange 3 x = 1 ↔ x = 1 / 2`. -/
theorem delange_three_eq_one_iff {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    delange 3 x = 1 ↔ x = 1 / 2 := by
  have h := delange_eq_max_of_odd_iff (q := 3) (by omega) ⟨1, rfl⟩ hx
  norm_num at h
  exact h

/-- Exact uniform tail error for the base-`3` Delange function:
`⨆ y : ℝ, |delange 3 y - delangePartialSum 3 n y| = (3⁻¹) ^ n`. -/
theorem iSup_abs_delange_three_sub_delangePartialSum (n : ℕ) :
    (⨆ y : ℝ, |delange 3 y - delangePartialSum 3 n y|) = ((3 : ℝ)⁻¹) ^ n := by
  have h := iSup_abs_delange_sub_delangePartialSum_of_odd (q := 3) (by omega) ⟨1, rfl⟩ n
  norm_num at h
  simpa only [one_div] using h

private lemma delangePartialSum_add_le (q n : ℕ) (x y : ℝ) :
    delangePartialSum q n (x + y) ≤ delangePartialSum q n x + delangePartialSum q n y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [delangePartialSum_succ, delangePartialSum_succ, delangePartialSum_succ]
    have hstep : ((q : ℝ)⁻¹) ^ n * delangeGen q ((q : ℝ) ^ n * (x + y)) ≤
        ((q : ℝ)⁻¹) ^ n * delangeGen q ((q : ℝ) ^ n * x) +
          ((q : ℝ)⁻¹) ^ n * delangeGen q ((q : ℝ) ^ n * y) := by
      rw [mul_add ((q : ℝ) ^ n), ← mul_add (((q : ℝ)⁻¹) ^ n)]
      exact mul_le_mul_of_nonneg_left (delangeGen_add_le q _ _) (by positivity)
    linarith

/-- Subadditivity of the base-`q` Delange function for every base `q : ℕ`:
`delange q (x + y) ≤ delange q x + delange q y`. -/
theorem delange_add_le (q : ℕ) (x y : ℝ) :
    delange q (x + y) ≤ delange q x + delange q y := by
  by_cases hq : 2 ≤ q
  · have hx := (tendstoUniformly_delangePartialSum hq).tendsto_at x
    have hy := (tendstoUniformly_delangePartialSum hq).tendsto_at y
    have hxy := (tendstoUniformly_delangePartialSum hq).tendsto_at (x + y)
    exact le_of_tendsto_of_tendsto' hxy (hx.add hy) fun n ↦ delangePartialSum_add_le q n x y
  · simp [delange_of_lt_two (by omega : q < 2)]

/-- Sharp increment bound for the base-`q` Delange function (`q : ℕ`):
`|delange q (x + h) - delange q x| ≤ delange q h`. -/
theorem abs_delange_add_sub_le (q : ℕ) (x h : ℝ) :
    |delange q (x + h) - delange q x| ≤ delange q h := by
  rw [abs_le]
  constructor
  · have h2 := delange_add_le q (x + h) (-h)
    rw [add_neg_cancel_right, delange_neg] at h2
    linarith
  · linarith [delange_add_le q x h]

/-- Exact increment supremum for the base-`q` Delange function (`q : ℕ`, including `q = 3`):
`⨆ x : ℝ, |delange q (x + h) - delange q x| = delange q h`. -/
theorem iSup_abs_delange_add_sub (q : ℕ) (h : ℝ) :
    (⨆ x : ℝ, |delange q (x + h) - delange q x|) = delange q h := by
  have hbdd : BddAbove (range fun x : ℝ ↦ |delange q (x + h) - delange q x|) :=
    ⟨delange q h, by rintro _ ⟨x, rfl⟩; exact abs_delange_add_sub_le q x h⟩
  refine le_antisymm (ciSup_le fun x ↦ abs_delange_add_sub_le q x h) ?_
  have h0 : |delange q (0 + h) - delange q 0| = delange q h := by
    rw [zero_add, delange_zero, sub_zero, abs_of_nonneg (delange_nonneg q h)]
  rw [← h0]
  exact le_ciSup hbdd 0

end Real
