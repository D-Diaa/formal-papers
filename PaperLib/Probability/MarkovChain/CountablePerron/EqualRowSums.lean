/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.CountablePerron.Basic

import PaperLib.Probability.MarkovChain.CountablePerron.LimitTheorems

/-!
# Equal-Row-Sum Perron Bridge, Periodic Walk Witness, and `ℤ` Counterexample

This module develops the equal-row-sum Perron bridge for irreducible countable nonnegative
matrices, together with two canonical `ℤ` separation examples, all proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Equal-row-sum Perron bridge (`ProbabilityTheory.Kernel.IsEqualRowSumMat`)**: if
   `F : V → V → ℝ` is nonnegative with equal row sums `c ≥ 0`, then `F` has finite powers with
   `nonnegMatPow F n i j ≤ c ^ n`, so any Perron value satisfies `lam ≤ c`; when `F` is
   irreducible, a Perron value exists; and if `F` admits a summable strictly positive left
   `lam`-eigenvector, then `lam = c`, `F` is positive recurrent at `lam`, and every positive right
   `lam`-eigenvector is constant.
2. **Period-2 null-recurrent witness (`ProbabilityTheory.Kernel.symmIntWalkMat`)**: the symmetric
   nearest-neighbor matrix on `ℤ` has equal row sums `2`, period `2`, Perron value `2`, and is null
   recurrent (not positive recurrent) at `2`.
3. **Summability sharpness counterexample (`ProbabilityTheory.Kernel.sharpRowSumMat`)**: an explicit
   irreducible aperiodic matrix on `ℤ` with equal row sums `20` that is positive recurrent at
   Perron value `15 < 20` and admits no summable strictly positive left `15`-eigenvector.

## Main definitions

- `ProbabilityTheory.Kernel.IsEqualRowSumMat`: predicate asserting every row of `F` is summable
  with constant sum `c`.
- `ProbabilityTheory.Kernel.symmIntWalkMat`: symmetric nearest-neighbor transition matrix on `ℤ`.
- `ProbabilityTheory.Kernel.sharpCoeff`, `ProbabilityTheory.Kernel.sharpRowSumMat`: decay
  weights and equal-row-sum-`20` sharpness matrix on `ℤ`.

## Main results

- `ProbabilityTheory.Kernel.isEqualRowSumMat_def`,
  `ProbabilityTheory.Kernel.isEqualRowSumMat_iff`: unfolding and iff characterizations of
  `IsEqualRowSumMat`.
- `ProbabilityTheory.Kernel.IsEqualRowSumMat.hasFiniteMatPowers`,
  `ProbabilityTheory.Kernel.IsEqualRowSumMat.nonnegMatPow_le`,
  `ProbabilityTheory.Kernel.IsEqualRowSumMat.perronValue_le`,
  `ProbabilityTheory.Kernel.IsEqualRowSumMat.exists_hasPerronValue`: finite powers, entrywise
  bound `c ^ n`, existence of a Perron value, and `lam ≤ c`.
- `ProbabilityTheory.Kernel.IsEqualRowSumMat.perronValue_eq_and_isPositiveRecurrentMat_of_summable`:
  summable left-eigenvector bridge forcing `lam = c`, positive recurrence, and constant positive
  right eigenvectors.
- `ProbabilityTheory.Kernel.symmIntWalkMat_nontrivial_nullRecurrent_period_two`: period-`2`
  null-recurrent witness at `lam = 2`.
- `PaperLib.ProbabilityTheory.Kernel.sharpRowSumMat_nontrivial_positiveRecurrent_strict_perron_lt`,
  `ProbabilityTheory.Kernel.exists_nontrivial_equalRowSum_positiveRecurrent_strict_perron_lt`:
  concrete and existential sharpness counterexamples with `sharpRowSumMat`, `lam = 15 < 20`, and
  no summable positive left `15`-eigenvector.

## References

- E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer, New York, 1981,
  `doi:10.1007/0-387-32792-4`.
- D. Vere-Jones, "Geometric Ergodicity in Denumerable Markov Chains", *Quart. J. Math.* **13**
  (1962), 7–28, `doi:10.1093/qmath/13.1.7`.
- D. Vere-Jones, "Ergodic properties of nonnegative matrices. II", *Pacific J. Math.* **26**
  (1968), 601–620, `doi:10.2140/pjm.1968.26.601`.
- G. Fayolle, V. A. Malyshev, and M. V. Menshikov, *Topics in the Constructive Theory of
  Countable Markov Chains*, Cambridge University Press, 1995, `doi:10.1017/cbo9780511984020`.
- W. Woess, *Denumerable Markov Chains*, EMS Press, 2009, `doi:10.4171/071`.

## Tags

Markov chain, countable nonnegative matrix, Perron value, equal row sums, positive recurrence,
null recurrence
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal BigOperators Topology

namespace ProbabilityTheory.Kernel

/-! ### 1. Equal-row-sum bridge for Perron values and summable eigenvectors -/

section EqualRowSumBridge

variable {V : Type*}

/-- Predicate asserting that every row of `F : V → V → ℝ` is summable with constant sum `c`. -/
@[expose] def IsEqualRowSumMat (F : V → V → ℝ) (c : ℝ) : Prop :=
  ∀ i : V, Summable (F i) ∧ ∑' j : V, F i j = c

/-- Definitional unfolding of `ProbabilityTheory.Kernel.IsEqualRowSumMat`. -/
theorem isEqualRowSumMat_def (F : V → V → ℝ) (c : ℝ) :
    IsEqualRowSumMat F c = (∀ i : V, Summable (F i) ∧ ∑' j : V, F i j = c) := rfl

/-- Characterization of `ProbabilityTheory.Kernel.IsEqualRowSumMat` in terms of row summability
and constant row sums. -/
@[simp, grind =] theorem isEqualRowSumMat_iff {F : V → V → ℝ} {c : ℝ} :
    IsEqualRowSumMat F c ↔ ∀ i : V, Summable (F i) ∧ ∑' j : V, F i j = c := Iff.rfl

private lemma rpow_pow_one_div_eq_self {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 0 < m) :
    (x ^ m) ^ (1 / (m : ℝ)) = x := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [← Real.rpow_natCast x m, ← Real.rpow_mul hx, mul_one_div_cancel hm_pos.ne', Real.rpow_one]

private lemma tsum_nonnegMatPowENNReal_eq_ofReal_pow {F : V → V → ℝ} {c : ℝ}
    (hF : ∀ i j, 0 ≤ F i j) (hc : 0 ≤ c) (hrow : IsEqualRowSumMat F c)
    (n : ℕ) (i : V) :
    ∑' j : V, nonnegMatPowENNReal F n i j = ENNReal.ofReal (c ^ n) := by
  induction n generalizing i with
  | zero =>
    classical
    rw [tsum_eq_single i]
    · simp only [nonnegMatPowENNReal_zero_self, pow_zero, ENNReal.ofReal_one]
    · intro j hji
      exact nonnegMatPowENNReal_zero_of_ne F (Ne.symm hji)
  | succ n ih =>
    simp_rw [nonnegMatPowENNReal_succ_left]
    have hrow_enn : ∑' k : V, ENNReal.ofReal (F i k) = ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (hF i) (hrow i).1, (hrow i).2]
    calc ∑' j : V, ∑' k : V, ENNReal.ofReal (F i k) * nonnegMatPowENNReal F n k j
        = ∑' k : V, ∑' j : V, ENNReal.ofReal (F i k) * nonnegMatPowENNReal F n k j :=
          tsum_comm
      _ = ∑' k : V, ENNReal.ofReal (F i k) * ENNReal.ofReal (c ^ n) :=
          tsum_congr fun k ↦ by rw [ENNReal.tsum_mul_left, ih k]
      _ = ENNReal.ofReal c * ENNReal.ofReal (c ^ n) := by rw [ENNReal.tsum_mul_right, hrow_enn]
      _ = ENNReal.ofReal (c ^ (n + 1)) := by rw [← ENNReal.ofReal_mul hc, pow_succ']

/-- Any nonnegative matrix with equal row sums `c ≥ 0` has finite matrix powers. -/
theorem IsEqualRowSumMat.hasFiniteMatPowers {F : V → V → ℝ} {c : ℝ}
    (hF : ∀ i j, 0 ≤ F i j) (hc : 0 ≤ c) (hrow : IsEqualRowSumMat F c) :
    HasFiniteMatPowers F := fun n i j ↦
  lt_of_le_of_lt (le_tsum (fun k ↦ nonnegMatPowENNReal F n i k) j)
    (by
      rw [tsum_nonnegMatPowENNReal_eq_ofReal_pow hF hc hrow n i]
      exact ENNReal.ofReal_lt_top)

/-- Entrywise power bound `F^n(i, j) ≤ c^n` for a nonnegative equal-row-sum matrix. -/
theorem IsEqualRowSumMat.nonnegMatPow_le {F : V → V → ℝ} {c : ℝ}
    (hF : ∀ i j, 0 ≤ F i j) (hc : 0 ≤ c) (hrow : IsEqualRowSumMat F c)
    (n : ℕ) (i j : V) : nonnegMatPow F n i j ≤ c ^ n :=
  ENNReal.toReal_le_of_le_ofReal (pow_nonneg hc n)
    ((le_tsum (fun k ↦ nonnegMatPowENNReal F n i k) j).trans_eq
      (tsum_nonnegMatPowENNReal_eq_ofReal_pow hF hc hrow n i))

private lemma nonnegMatPow_rpow_one_div_le {F : V → V → ℝ} {c : ℝ}
    (hF : ∀ i j, 0 ≤ F i j) (hc : 0 ≤ c) (hrow : IsEqualRowSumMat F c)
    {m : ℕ} (hm : 0 < m) (i j : V) :
    nonnegMatPow F m i j ^ (1 / (m : ℝ)) ≤ c := by
  calc nonnegMatPow F m i j ^ (1 / (m : ℝ))
      ≤ (c ^ m) ^ (1 / (m : ℝ)) :=
        Real.rpow_le_rpow (nonnegMatPow_nonneg _ _ _ _)
          (hrow.nonnegMatPow_le hF hc m i j) (by positivity)
    _ = c := rpow_pow_one_div_eq_self hc hm

/-- Every Perron value of a nonnegative matrix with equal row sums `c ≥ 0` satisfies `lam ≤ c`. -/
theorem IsEqualRowSumMat.perronValue_le [Nonempty V] {F : V → V → ℝ} {c lam : ℝ}
    (hF : ∀ i j, 0 ≤ F i j) (hc : 0 ≤ c) (hrow : IsEqualRowSumMat F c)
    (hlam : HasPerronValue F lam) : lam ≤ c := by
  obtain ⟨i⟩ := ‹Nonempty V›
  have hp : 0 < matPeriod F := hlam.2.1 ⟨i⟩
  have hle : ∀ᶠ k : ℕ in atTop,
      nonnegMatPow F (k * matPeriod F) i i ^ (1 / ((k * matPeriod F : ℕ) : ℝ)) ≤ c :=
    eventually_atTop.mpr ⟨1, fun k hk ↦
      nonnegMatPow_rpow_one_div_le hF hc hrow (Nat.mul_pos (by omega) hp) i i⟩
  exact le_of_tendsto (hlam.2.2 i) hle

/-- Every irreducible matrix with equal row sums `c ≥ 0` admits a Perron value `lam ≤ c`. -/
theorem IsEqualRowSumMat.exists_hasPerronValue [Nonempty V] {F : V → V → ℝ} {c : ℝ}
    (hF : IsIrreducibleMat F) (hc : 0 ≤ c) (hrow : IsEqualRowSumMat F c) :
    ∃ lam : ℝ, HasPerronValue F lam ∧ lam ≤ c := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hfin := hrow.hasFiniteMatPowers hF.nonneg hc
  have hp : 0 < matPeriod F := one_le_matPeriod_of_isIrreducibleMat hfin hF
  obtain ⟨lam, hlam⟩ := exists_hasPerronValue_of_bddAbove hfin hF i₀ (B := c) fun k hk ↦
    nonnegMatPow_rpow_one_div_le hF.nonneg hc hrow (Nat.mul_pos hk hp) i₀ i₀
  exact ⟨lam, hlam, hrow.perronValue_le hF.nonneg hc hlam⟩

/-- **Equal-row-sum summability bridge**: if `F` is irreducible with equal row sums `c`, Perron
value `lam`, and admits a **summable** strictly positive left `lam`-eigenvector `l`, then `lam = c`,
every positive right `lam`-eigenvector is constant, and `F` is positive recurrent at `lam`. -/
theorem IsEqualRowSumMat.perronValue_eq_and_isPositiveRecurrentMat_of_summable [Countable V]
    [Nonempty V] {F : V → V → ℝ} {c lam : ℝ} (hF : IsIrreducibleMat F) (hc : 0 ≤ c)
    (hrow : IsEqualRowSumMat F c) (hlam : HasPerronValue F lam) {l : V → ℝ} (hl : ∀ i, 0 < l i)
    (hl_eig : ∀ j, Summable (fun i ↦ l i * F i j) ∧ ∑' i, l i * F i j = lam * l j)
    (hl_sum : Summable l) :
    lam = c ∧ IsPositiveRecurrentMat F lam ∧
      ∀ r : V → ℝ, (∀ i, 0 < r i) →
        (∀ i, Summable (fun j ↦ F i j * r j) ∧ ∑' j, F i j * r j = lam * r i) →
        ∀ i j : V, r i = r j := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hfin := hrow.hasFiniteMatPowers hF.nonneg hc
  -- Step 1: exchange the double sum `∑_{i, j} l i * F i j` to prove `lam = c`.
  have hl_pos_sum : 0 < ∑' i : V, l i :=
    lt_of_lt_of_le (hl i₀) (hl_sum.le_tsum i₀ fun k _ ↦ (hl k).le)
  have hswap : lam * ∑' j : V, l j = c * ∑' i : V, l i := by
    have hsum_rows : Summable (fun p : V × V ↦ l p.1 * F p.1 p.2) :=
      (summable_prod_of_nonneg (fun p ↦ mul_nonneg (hl p.1).le (hF.nonneg p.1 p.2))).mpr
        ⟨fun i ↦ (hrow i).1.mul_left (l i), by
          simp_rw [tsum_mul_left, (hrow _).2]
          exact hl_sum.mul_right c⟩
    have h1 := hsum_rows.tsum_prod
    have h2 : ∑' p : V × V, l p.1 * F p.1 p.2 = ∑' j : V, ∑' i : V, l i * F i j := by
      rw [← Equiv.tsum_eq (Equiv.prodComm V V) (fun p : V × V ↦ l p.1 * F p.1 p.2)]
      exact (hsum_rows.comp_injective (Equiv.prodComm V V).injective).tsum_prod
    simp_rw [tsum_mul_left, (hrow _).2] at h1
    rw [tsum_congr fun j ↦ (hl_eig j).2, tsum_mul_left] at h2
    rw [tsum_mul_right] at h1
    calc lam * ∑' j : V, l j = ∑' p : V × V, l p.1 * F p.1 p.2 := h2.symm
      _ = (∑' i : V, l i) * c := h1
      _ = c * ∑' i : V, l i := mul_comm _ _
  have hlam_eq : lam = c := mul_right_cancel₀ hl_pos_sum.ne' hswap
  -- Step 2: deduce positive recurrence using the constant right eigenvector `1`.
  have hconst_eig : ∀ i, Summable (fun j ↦ F i j * (1 : ℝ)) ∧ ∑' j, F i j * (1 : ℝ) = lam * 1 :=
    fun i ↦ by
      simp only [mul_one]
      exact ⟨(hrow i).1, (hrow i).2.trans hlam_eq.symm⟩
  obtain ⟨_, hpos⟩ := hasPerronValue_and_isPositiveRecurrentMat_of_eigenvectors hfin hF hlam.pos hl
    (fun _ ↦ one_pos) hl_eig hconst_eig (by simpa using hl_sum)
  -- Step 3: deduce uniqueness up to scaling of positive right `lam`-eigenvectors.
  refine ⟨hlam_eq, hpos, fun r hr hr_eig i j ↦ ?_⟩
  obtain ⟨d, _, hd⟩ := eq_smul_of_right_eigenvector_of_isRecurrentMat hfin hF hlam.pos
    hpos.isRecurrentMat (fun _ ↦ one_pos) hconst_eig (fun k ↦ (hr k).le)
    (fun h ↦ (hr i₀).ne' (congrFun h i₀)) hr_eig
  rw [hd i, hd j]

end EqualRowSumBridge

/-! ### 2. Period-2 null-recurrent witness on `ℤ` -/

section PeriodicNullRecurrentWitness

/-- Symmetric nearest-neighbor integer random walk matrix on `ℤ` with equal row sums `2`. -/
@[expose] noncomputable def symmIntWalkMat (i j : ℤ) : ℝ :=
  if j = i + 1 ∨ j = i - 1 then 1 else 0

private lemma symmIntWalkMat_nonneg (i j : ℤ) : 0 ≤ symmIntWalkMat i j := by
  dsimp [symmIntWalkMat]
  split_ifs <;> norm_num

private lemma symmIntWalkMat_isEqualRowSumMat : IsEqualRowSumMat symmIntWalkMat 2 := fun i ↦ by
  have hfin_supp : ∀ j ∉ ({i + 1, i - 1} : Finset ℤ), symmIntWalkMat i j = 0 := fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [symmIntWalkMat, hj.1, hj.2]
  refine ⟨summable_of_ne_finset_zero hfin_supp, ?_⟩
  rw [tsum_eq_sum hfin_supp, Finset.sum_pair (by omega)]
  simp [symmIntWalkMat, show i + 1 ≠ i - 1 by omega]
  norm_num

private lemma hTransformKernel_symmIntWalkMat_eq :
    hTransformKernel symmIntWalkMat 2 (fun _ ↦ 1) =
      TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num⟩ := by
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  ext x : 1
  refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
  rw [hTransformKernel_apply_singleton, hTransformMatrix_apply]
  by_cases hy1 : y = x + 1
  · subst hy1
    have hm : symmIntWalkMat x (x + 1) = 1 := by simp [symmIntWalkMat]
    rw [hm, TauCeti.Probability.integerWalk_apply_add_one]
    norm_num [half]
  · by_cases hy2 : y = x - 1
    · subst hy2
      have hm : symmIntWalkMat x (x - 1) = 1 := by simp [symmIntWalkMat]
      rw [hm, TauCeti.Probability.integerWalk_apply_sub_one]
      norm_num [half]
    · have hm : symmIntWalkMat x y = 0 := by simp [symmIntWalkMat, hy1, hy2]
      rw [hm, zero_mul, zero_div, ENNReal.ofReal_zero, TauCeti.Probability.integerWalk_apply]
      exact (bernoulliMeasure_apply_of_notMem_of_notMem half (measurableSet_singleton y)
        (by simpa using Ne.symm hy1) (by simpa using Ne.symm hy2)).symm

private lemma symmIntWalkMat_pow_eq (hfin : HasFiniteMatPowers symmIntWalkMat)
    (n : ℕ) (i j : ℤ) :
    nonnegMatPow symmIntWalkMat n i j =
      2 ^ n * ((TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num⟩ ^ n) i {j}).toReal := by
  have h1 := hTransformKernel_pow_apply_singleton symmIntWalkMat_nonneg (by norm_num : (0 : ℝ) < 2)
    (fun _ ↦ one_pos) n i j
  rw [hTransformKernel_symmIntWalkMat_eq, div_one, ENNReal.ofReal_one, mul_one,
    ← ofReal_nonnegMatPow hfin, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    ← ENNReal.ofReal_mul (nonnegMatPow_nonneg _ _ _ _)] at h1
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_ofReal (mul_nonneg (nonnegMatPow_nonneg _ _ _ _)
    (pow_nonneg (by norm_num) _))] at h2
  rw [h2, inv_pow]
  field_simp

private lemma symmIntWalkMat_isIrreducibleMat (hfin : HasFiniteMatPowers symmIntWalkMat) :
    IsIrreducibleMat symmIntWalkMat := ⟨symmIntWalkMat_nonneg, fun i j ↦ by
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  have hex : ∃ n k : ℕ, 0 < n ∧ k ≤ n ∧ i + 2 * (k : ℤ) - (n : ℤ) = j := by
    by_cases hij : i = j
    · subst hij; exact ⟨2, 1, by norm_num, by norm_num, by ring⟩
    · by_cases hle : i ≤ j
      · refine ⟨(j - i).natAbs, (j - i).natAbs, ?_, le_rfl, ?_⟩
        · exact Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hij))
        · have : ((j - i).natAbs : ℤ) = j - i := Int.natAbs_of_nonneg (sub_nonneg.mpr hle)
          linarith
      · refine ⟨(i - j).natAbs, 0, ?_, Nat.zero_le _, ?_⟩
        · exact Int.natAbs_pos.mpr (sub_ne_zero.mpr (by omega))
        · have : ((i - j).natAbs : ℤ) = i - j := Int.natAbs_of_nonneg (by omega)
          rw [this]; push_cast; ring
  obtain ⟨n, k, hn0, hkn, hpos⟩ := hex
  refine ⟨n, hn0, ?_⟩
  rw [symmIntWalkMat_pow_eq hfin n i j, ← hpos, TauCeti.Probability.integerWalk_pow_apply_singleton]
  have hhalf : (half : ℝ) = 1 / 2 := rfl
  have hterm_pos : 0 < (n.choose k : ℝ) * (half : ℝ) ^ k * (1 - (half : ℝ)) ^ (n - k) := by
    have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
    rw [hhalf]; positivity
  rw [ENNReal.toReal_ofReal hterm_pos.le]
  positivity⟩

private lemma symmIntWalkMat_pow_zero_zero_pos_iff (hfin : HasFiniteMatPowers symmIntWalkMat)
    (n : ℕ) :
    0 < nonnegMatPow symmIntWalkMat n 0 0 ↔ ∃ k : ℕ, n = 2 * k := by
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  constructor
  · intro hpos
    rw [symmIntWalkMat_pow_eq hfin n 0 0] at hpos
    have hp0 : ((TauCeti.Probability.integerWalk half ^ n) 0 {0}).toReal ≠ 0 := by
      intro h0
      have h0' : ((TauCeti.Probability.integerWalk half ^ n) 0 {0}).toReal = 0 := h0
      change 0 < (2 : ℝ) ^ n * ((TauCeti.Probability.integerWalk half ^ n) 0 {0}).toReal at hpos
      simp [h0'] at hpos
    have hne0 : (TauCeti.Probability.integerWalk half ^ n) 0 {0} ≠ 0 :=
      fun h0 ↦ hp0 (by simp [h0])
    rw [TauCeti.Probability.integerWalk_pow_apply,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0)] at hne0
    by_contra hnot
    have hemp : (fun k : ℕ ↦ (0 : ℤ) + 2 * (k : ℤ) - n) ⁻¹' {0} = ∅ := by
      ext k
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hk
      exact hnot ⟨k, by omega⟩
    rw [hemp, measure_empty] at hne0
    exact hne0 rfl
  · rintro ⟨k, rfl⟩
    rw [symmIntWalkMat_pow_eq hfin (2 * k) 0 0]
    nth_rw 2 [show (0 : ℤ) = 0 + 2 * (k : ℤ) - (2 * k : ℕ) by push_cast; ring]
    rw [TauCeti.Probability.integerWalk_pow_apply_singleton]
    have hc : 0 < ((2 * k).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hhalf : (half : ℝ) = 1 / 2 := rfl
    have hterm :
        0 < ((2 * k).choose k : ℝ) * (half : ℝ) ^ k * (1 - (half : ℝ)) ^ (2 * k - k) := by
      rw [hhalf]; positivity
    rw [ENNReal.toReal_ofReal hterm.le]
    positivity

private lemma symmIntWalkMat_pow_two_mul_self (hfin : HasFiniteMatPowers symmIntWalkMat) (k : ℕ) :
    nonnegMatPow symmIntWalkMat (k * 2) 0 0 = ((2 * k).choose k : ℝ) := by
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  rw [mul_comm k 2, symmIntWalkMat_pow_eq hfin (2 * k) 0 0]
  nth_rw 2 [show (0 : ℤ) = 0 + 2 * (k : ℤ) - (2 * k : ℕ) by push_cast; ring]
  rw [TauCeti.Probability.integerWalk_pow_apply_singleton]
  have hhalf : (half : ℝ) = 1 / 2 := rfl
  have hterm :
      0 ≤ ((2 * k).choose k : ℝ) * (half : ℝ) ^ k * (1 - (half : ℝ)) ^ (2 * k - k) := by
    rw [hhalf]; positivity
  rw [ENNReal.toReal_ofReal hterm, show 2 * k - k = k by omega, hhalf]
  have h1 : (2 : ℝ) ^ (2 * k) * ((4 : ℝ)⁻¹) ^ k = 1 := by
    rw [show (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ 2) ^ k by rw [← pow_mul], ← mul_pow]
    norm_num
  have h2 : (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ k = ((4 : ℝ)⁻¹) ^ k := by
    rw [← mul_pow]; norm_num
  calc (2 : ℝ) ^ (2 * k) * (((2 * k).choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ k)
      = ((2 * k).choose k : ℝ) *
          ((2 : ℝ) ^ (2 * k) * ((1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ k)) := by ring
    _ = ((2 * k).choose k : ℝ) := by rw [h2, h1, mul_one]

private lemma tendsto_two_mul_add_one_rpow_one_div :
    Tendsto (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ) ^ (1 / ((k * 2 : ℕ) : ℝ))) atTop (𝓝 1) := by
  have hroot : Tendsto (fun k : ℕ ↦
      (((2 * k + 1 : ℕ) : ℝ) ^ (1 / ((2 * k + 1 : ℕ) : ℝ))) ^ 2) atTop (𝓝 1) := by
    have hnat : Tendsto (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k ↦ by change k ≤ 2 * k + 1; omega)
        tendsto_id)
    simpa using (tendsto_rpow_div.comp hnat).pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hroot
    (eventually_atTop.mpr ⟨1, fun k hk ↦ Real.one_le_rpow
      (by exact_mod_cast (by omega : 1 ≤ 2 * k + 1)) (by positivity)⟩)
    (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  have hk_base : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
  have hexp_le : (1 / ((k * 2 : ℕ) : ℝ)) ≤ 2 * (1 / ((2 * k + 1 : ℕ) : ℝ)) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by omega : 1 * (2 * k + 1) ≤ 2 * (k * 2))
  calc ((2 * k + 1 : ℕ) : ℝ) ^ (1 / ((k * 2 : ℕ) : ℝ))
      ≤ ((2 * k + 1 : ℕ) : ℝ) ^ ((1 / ((2 * k + 1 : ℕ) : ℝ)) * (2 : ℕ)) := by
        refine Real.rpow_le_rpow_of_exponent_le hk_base ?_
        simpa [mul_comm] using hexp_le
    _ = (((2 * k + 1 : ℕ) : ℝ) ^ (1 / ((2 * k + 1 : ℕ) : ℝ))) ^ 2 := by
        rw [Real.rpow_mul (by positivity), Real.rpow_natCast]

private lemma symmIntWalkMat_hasPerronValue (hfin : HasFiniteMatPowers symmIntWalkMat)
    (hirr : IsIrreducibleMat symmIntWalkMat) (hper : matPeriod symmIntWalkMat = 2) :
    HasPerronValue symmIntWalkMat 2 := by
  refine hasPerronValue_of_tendsto_at hfin hirr (i₀ := (0 : ℤ)) (by norm_num) ?_
  rw [hper]
  have hlo : ∀ k : ℕ, 1 ≤ k →
      (2 : ℝ) * ((1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) ^ (1 / ((k * 2 : ℕ) : ℝ)) ≤
        nonnegMatPow symmIntWalkMat (k * 2) 0 0 ^ (1 / ((k * 2 : ℕ) : ℝ)) := fun k hk ↦ by
    have hle_nat : 2 ^ (2 * k) ≤ (2 * k + 1) * (2 * k).choose k := by
      calc 2 ^ (2 * k) = ∑ j ∈ Finset.range (2 * k + 1), (2 * k).choose j :=
            (Nat.sum_range_choose (2 * k)).symm
        _ ≤ ∑ _ ∈ Finset.range (2 * k + 1), (2 * k).choose k :=
            Finset.sum_le_sum fun j _ ↦ by
              have h := Nat.choose_le_middle j (2 * k)
              rwa [Nat.mul_div_cancel_left k (by norm_num)] at h
        _ = (2 * k + 1) * (2 * k).choose k := by simp
    have hle_real : (2 : ℝ) ^ (k * 2) / ((2 * k + 1 : ℕ) : ℝ) ≤
        nonnegMatPow symmIntWalkMat (k * 2) 0 0 := by
      rw [symmIntWalkMat_pow_two_mul_self hfin k, div_le_iff₀ (by positivity)]
      have hcast := (Nat.cast_le (α := ℝ)).mpr hle_nat
      push_cast at hcast ⊢
      linarith [show (2 : ℝ) ^ (k * 2) = 2 ^ (2 * k) by rw [mul_comm]]
    have hrpow := Real.rpow_le_rpow (div_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
      hle_real (by positivity : (0 : ℝ) ≤ 1 / ((k * 2 : ℕ) : ℝ))
    have hlhs : (2 : ℝ) * ((1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) ^ (1 / ((k * 2 : ℕ) : ℝ)) =
        ((2 : ℝ) ^ (k * 2) / ((2 * k + 1 : ℕ) : ℝ)) ^ (1 / ((k * 2 : ℕ) : ℝ)) := by
      rw [Real.div_rpow (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _),
        rpow_pow_one_div_eq_self (by norm_num) (Nat.mul_pos hk Nat.zero_lt_two),
        one_div ((2 * k + 1 : ℕ) : ℝ), Real.inv_rpow (Nat.cast_nonneg _), ← div_eq_mul_inv]
    rwa [hlhs]
  have hhi : ∀ k : ℕ, 1 ≤ k →
      nonnegMatPow symmIntWalkMat (k * 2) 0 0 ^ (1 / ((k * 2 : ℕ) : ℝ)) ≤ 2 := fun k hk ↦
    nonnegMatPow_rpow_one_div_le symmIntWalkMat_nonneg (by norm_num)
      symmIntWalkMat_isEqualRowSumMat (Nat.mul_pos hk Nat.zero_lt_two) 0 0
  have hinv : Tendsto
      (fun k : ℕ ↦ ((1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) ^ (1 / ((k * 2 : ℕ) : ℝ))) atTop (𝓝 1) := by
    have hinv0 : Tendsto
        (fun k : ℕ ↦ (((2 * k + 1 : ℕ) : ℝ) ^ (1 / ((k * 2 : ℕ) : ℝ)))⁻¹) atTop (𝓝 1) := by
      simpa [inv_one] using tendsto_two_mul_add_one_rpow_one_div.inv₀ one_ne_zero
    refine hinv0.congr fun k ↦ ?_
    rw [one_div ((2 * k + 1 : ℕ) : ℝ)]
    exact (Real.inv_rpow (Nat.cast_nonneg _) _).symm
  have hlo_lim : Tendsto (fun k : ℕ ↦
      (2 : ℝ) * ((1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) ^ (1 / ((k * 2 : ℕ) : ℝ)))
      atTop (𝓝 2) := by
    simpa [mul_one] using hinv.const_mul (2 : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds
    (eventually_atTop.mpr ⟨1, hlo⟩) (eventually_atTop.mpr ⟨1, hhi⟩)

/-- **Period-2 null-recurrent witness on `ℤ`**: symmetric integer random walk matrix
`symmIntWalkMat` has `matPeriod = 2`, `HasPerronValue symmIntWalkMat 2`, and
`IsNullRecurrentMat symmIntWalkMat 2` (illustrating the periodic null-recurrent case). -/
theorem symmIntWalkMat_nontrivial_nullRecurrent_period_two :
    Nontrivial ℤ ∧ IsEqualRowSumMat symmIntWalkMat 2 ∧ IsIrreducibleMat symmIntWalkMat ∧
      matPeriod symmIntWalkMat = 2 ∧ HasPerronValue symmIntWalkMat 2 ∧
      IsNullRecurrentMat symmIntWalkMat 2 ∧ ¬ IsPositiveRecurrentMat symmIntWalkMat 2 := by
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  have hrow : IsEqualRowSumMat symmIntWalkMat 2 := symmIntWalkMat_isEqualRowSumMat
  have hfin := hrow.hasFiniteMatPowers symmIntWalkMat_nonneg (by norm_num)
  have hirr := symmIntWalkMat_isIrreducibleMat hfin
  -- Step 1: compute the period `matPeriod = 2` and Perron value `lam = 2`.
  have hper : matPeriod symmIntWalkMat = 2 := by
    rw [matPeriod_eq_matStatePeriod hfin hirr 0]
    refine Nat.dvd_antisymm ?_ ?_
    · exact matStatePeriod_dvd_of_pow_pos (by norm_num)
        ((symmIntWalkMat_pow_zero_zero_pos_iff hfin 2).mpr ⟨1, rfl⟩)
    · rw [dvd_matStatePeriod_iff]
      intro n _ hn
      obtain ⟨k, rfl⟩ := (symmIntWalkMat_pow_zero_zero_pos_iff hfin n).mp hn
      exact dvd_mul_right 2 k
  have hlam := symmIntWalkMat_hasPerronValue hfin hirr hper
  -- Step 2: bridge to `TauCeti.Probability.integerWalk (1 / 2)` for recurrence and non-positivity.
  have hconst_eig : ∀ i : ℤ,
      Summable (fun j ↦ symmIntWalkMat i j * (1 : ℝ)) ∧
        ∑' j : ℤ, symmIntWalkMat i j * (1 : ℝ) = 2 * 1 :=
    fun i ↦ by simpa using hrow i
  have : IsMarkovKernel (hTransformKernel symmIntWalkMat 2 (fun _ ↦ 1)) :=
    isMarkovKernel_hTransformKernel symmIntWalkMat_nonneg (by norm_num : (0 : ℝ) < 2)
      (fun _ ↦ one_pos) hconst_eig
  have hrec : IsRecurrentMat symmIntWalkMat 2 := by
    rw [isRecurrentMat_iff_tsum_zero_eq_top hfin hirr (by norm_num) 0]
    have h0 := (TauCeti.Probability.integerWalk_isNullRecurrent_iff half 0).mpr rfl
    have hrec_w := Kernel.isRecurrent_iff_tsum_eq_top.mp h0.1
    rw [← hTransformKernel_symmIntWalkMat_eq] at hrec_w
    simpa [hTransformKernel_pow_apply_singleton symmIntWalkMat_nonneg (by norm_num : (0 : ℝ) < 2)
      (fun _ ↦ one_pos)] using hrec_w
  have hnot_pos : ¬ IsPositiveRecurrentMat symmIntWalkMat 2 := by
    intro hpos
    have hpos_w := (isPositiveRecurrent_hTransformKernel_iff hfin hirr (by norm_num : (0 : ℝ) < 2)
      (fun _ ↦ one_pos) hrec).mp hpos 0
    have hnot_w : ¬ (hTransformKernel symmIntWalkMat 2 (fun _ ↦ 1)).IsPositiveRecurrent 0 := by
      simpa only [Kernel.isPositiveRecurrent_iff, Kernel.meanReturnTime_def,
        hTransformKernel_symmIntWalkMat_eq] using
        TauCeti.Probability.integerWalk_not_isPositiveRecurrent half 0
    exact hnot_w hpos_w
  refine ⟨inferInstance, hrow, hirr, hper, hlam, ?_, hnot_pos⟩
  by_contra hnot
  exact hnot_pos ((isPositiveRecurrentMat_iff_not_isNullRecurrentMat hfin hirr hlam hrec).mpr hnot)

end PeriodicNullRecurrentWitness

/-! ### 3. Summability sharpness counterexample on `ℤ` -/

section EqualRowSumSharpnessCounterexample

/-- Auxiliary decay coefficient `10 / (2 ^ (n + 1) - 1)` for `sharpRowSumMat`. -/
@[expose] noncomputable def sharpCoeff (n : ℕ) : ℝ :=
  10 / ((2 : ℝ) ^ (n + 1) - 1)

/-- Explicit equal-row-sum-`20` irreducible aperiodic matrix on `ℤ` that is positive recurrent at
Perron value `15 < 20` and admits no summable positive left `15`-eigenvector. -/
@[expose] noncomputable def sharpRowSumMat (i j : ℤ) : ℝ :=
  if i = 0 then
    if j = 0 then 10 else if j = 1 ∨ j = -1 then 5 else 0
  else if 0 < i then
    if j = 0 then sharpCoeff i.natAbs
    else if j = i + 1 then 20 - sharpCoeff i.natAbs else 0
  else
    if j = 0 then sharpCoeff i.natAbs
    else if j = i - 1 then 20 - sharpCoeff i.natAbs else 0

private noncomputable def sharpLNat : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 3
  | n + 2 => ((20 - sharpCoeff (n + 1)) / 15) * sharpLNat (n + 1)

private noncomputable def sharpL (i : ℤ) : ℝ := sharpLNat i.natAbs

private noncomputable def sharpR (i : ℤ) : ℝ := (2 : ℝ)⁻¹ ^ i.natAbs

private lemma sharpCoeff_bounds (n : ℕ) (hn : 1 ≤ n) :
    0 < sharpCoeff n ∧ sharpCoeff n ≤ 10 / 3 := by
  have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this
    exact this
  refine ⟨div_pos (by norm_num) (by linarith), ?_⟩
  rw [sharpCoeff, div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

private lemma sharpLNat_bounds (n : ℕ) :
    (n = 0 → sharpLNat n = 1) ∧
      (1 ≤ n → 1 / 3 ≤ sharpLNat n ∧ sharpLNat n ≤ (4 / 3 : ℝ) ^ n) := by
  induction n with
  | zero => exact ⟨fun _ ↦ rfl, fun h ↦ by omega⟩
  | succ n ih =>
    rcases n with _ | n
    · refine ⟨fun h ↦ by omega, fun _ ↦ ⟨le_rfl, ?_⟩⟩
      simp [sharpLNat]; norm_num
    · refine ⟨fun h ↦ by omega, fun _ ↦ ?_⟩
      have hc := sharpCoeff_bounds (n + 1) (by omega)
      have ihn := ih.2 (by omega)
      have hfac_lo : 1 ≤ (20 - sharpCoeff (n + 1)) / 15 := by linarith
      have hfac_hi : (20 - sharpCoeff (n + 1)) / 15 ≤ 4 / 3 := by linarith
      rw [sharpLNat]
      refine ⟨?_, ?_⟩
      · calc (1 / 3 : ℝ) = 1 * (1 / 3) := (one_mul _).symm
          _ ≤ ((20 - sharpCoeff (n + 1)) / 15) * sharpLNat (n + 1) :=
              mul_le_mul hfac_lo ihn.1 (by norm_num) (by linarith)
      · calc ((20 - sharpCoeff (n + 1)) / 15) * sharpLNat (n + 1)
            ≤ (4 / 3 : ℝ) * (4 / 3 : ℝ) ^ (n + 1) :=
              mul_le_mul hfac_hi ihn.2 (by linarith) (by norm_num)
          _ = (4 / 3 : ℝ) ^ (n + 2) := by ring

private lemma hasSum_int_of_nat {f : ℤ → ℝ} {a s₁ s₂ : ℝ} (h0 : f 0 = a)
    (hpos : HasSum (fun n : ℕ ↦ f (n + 1 : ℤ)) s₁)
    (hneg : HasSum (fun n : ℕ ↦ f (-(n + 1 : ℤ))) s₂) :
    HasSum f (a + s₁ + s₂) := by
  classical
  have hs0 : HasSum (fun i : ℤ ↦ if i = 0 then f 0 else 0) a := h0 ▸ hasSum_ite_eq 0 (f 0)
  have hinj1 : Function.Injective (fun n : ℕ ↦ (n + 1 : ℤ)) := fun _ _ h ↦
    Nat.cast_injective (add_right_cancel h)
  have hinj2 : Function.Injective (fun n : ℕ ↦ -(n + 1 : ℤ)) := fun _ _ h ↦
    Nat.cast_injective (add_right_cancel (neg_injective h))
  have hspos : HasSum (fun i : ℤ ↦ if 0 < i then f i else 0) s₁ :=
    (hinj1.hasSum_iff fun x hx ↦ by
      rw [ite_eq_right_iff]; intro _; exact (hx ⟨x.natAbs - 1, by dsimp only; omega⟩).elim).mp
      (hpos.congr_fun fun n ↦
        ite_eq_left_iff.mpr fun h : ¬ (0 : ℤ) < (n + 1 : ℤ) ↦ absurd (by omega) h)
  have hsneg : HasSum (fun i : ℤ ↦ if i < 0 then f i else 0) s₂ :=
    (hinj2.hasSum_iff fun x hx ↦ by
      rw [ite_eq_right_iff]; intro _; exact (hx ⟨x.natAbs - 1, by dsimp only; omega⟩).elim).mp
      (hneg.congr_fun fun n ↦
        ite_eq_left_iff.mpr fun h : ¬ -((n + 1 : ℤ)) < 0 ↦ absurd (by omega) h)
  refine ((hs0.add hspos).add hsneg).congr_fun fun i ↦ ?_
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · simp [hi.ne, not_lt.mpr hi.le, hi]
  · simp
  · simp [hi.ne', not_lt.mpr hi.le, hi]

private lemma sharpRowSumMat_pos_step (k : ℕ) (hk : 1 ≤ k) :
    sharpRowSumMat (k : ℤ) (k + 1 : ℤ) = 20 - sharpCoeff k := by
  dsimp [sharpRowSumMat]
  split_ifs <;> try omega
  rfl

private lemma sharpRowSumMat_neg_step (k : ℕ) (hk : 1 ≤ k) :
    sharpRowSumMat (-(k : ℤ)) (-(k + 1 : ℤ)) = 20 - sharpCoeff k := by
  dsimp [sharpRowSumMat]
  split_ifs <;> try omega
  congr 2
  exact (Int.natAbs_neg (k : ℤ)).trans (Int.natAbs_natCast k)

private lemma sharpRowSumMat_nonneg (i j : ℤ) : 0 ≤ sharpRowSumMat i j := by
  dsimp [sharpRowSumMat]
  split_ifs
  · norm_num
  · norm_num
  · norm_num
  · exact (sharpCoeff_bounds i.natAbs (by omega)).1.le
  · linarith [(sharpCoeff_bounds i.natAbs (by omega)).2]
  · norm_num
  · exact (sharpCoeff_bounds i.natAbs (by omega)).1.le
  · linarith [(sharpCoeff_bounds i.natAbs (by omega)).2]
  · norm_num

private lemma sharpRowSumMat_isEqualRowSumMat : IsEqualRowSumMat sharpRowSumMat 20 := fun i ↦ by
  by_cases h0 : i = 0
  · subst h0
    have hsupp : ∀ j ∉ ({0, 1, -1} : Finset ℤ), sharpRowSumMat 0 j = 0 := fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [sharpRowSumMat, hj.1, hj.2.1, hj.2.2]
    refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
    rw [tsum_eq_sum hsupp]; simp [sharpRowSumMat]; norm_num
  · by_cases hp : 0 < i
    · have hsupp : ∀ j ∉ ({0, i + 1} : Finset ℤ), sharpRowSumMat i j = 0 := fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [sharpRowSumMat, h0, hp, hj.1, hj.2]
      refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
      rw [tsum_eq_sum hsupp, Finset.sum_pair (by omega)]
      simp [sharpRowSumMat, h0, hp, show i + 1 ≠ 0 by omega]
    · have hsupp : ∀ j ∉ ({0, i - 1} : Finset ℤ), sharpRowSumMat i j = 0 := fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [sharpRowSumMat, h0, hp, hj.1, hj.2]
      refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
      rw [tsum_eq_sum hsupp, Finset.sum_pair (by omega)]
      simp [sharpRowSumMat, h0, hp, show i - 1 ≠ 0 by omega]

private lemma sharpRowSumMat_isIrreducibleMat (hfin : HasFiniteMatPowers sharpRowSumMat) :
    IsIrreducibleMat sharpRowSumMat := by
  have hpos_step : ∀ {a b : ℤ}, 0 < sharpRowSumMat a b → 0 < nonnegMatPow sharpRowSumMat 1 a b :=
    fun h ↦ by rwa [nonnegMatPow_one sharpRowSumMat_nonneg]
  have hto0 : ∀ i : ℤ, 0 < sharpRowSumMat i 0 := fun i ↦ by
    by_cases h0 : i = 0
    · subst h0; simp [sharpRowSumMat]
    · by_cases hp : 0 < i
      · simpa [sharpRowSumMat, h0, hp] using (sharpCoeff_bounds i.natAbs (by omega)).1
      · simpa [sharpRowSumMat, h0, hp] using (sharpCoeff_bounds i.natAbs (by omega)).1
  have hfrom0 : ∀ j : ℤ, ∃ n : ℕ, 0 < n ∧ 0 < nonnegMatPow sharpRowSumMat n 0 j := fun j ↦ by
    have hpos_nat : ∀ k : ℕ, 0 < nonnegMatPow sharpRowSumMat (k + 1) 0 (k + 1 : ℤ) := fun k ↦ by
      induction k with
      | zero => exact hpos_step (by simp [sharpRowSumMat])
      | succ k ih =>
        have hstep : 0 < sharpRowSumMat (k + 1 : ℤ) (k + 2 : ℤ) := by
          have hc := (sharpCoeff_bounds (k + 1) (Nat.succ_pos k)).2
          rw [show (k + 2 : ℤ) = ((k + 1 : ℕ) + 1 : ℤ) by push_cast; ring,
            show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
            sharpRowSumMat_pos_step (k + 1) (Nat.succ_pos k)]
          linarith
        exact lt_of_lt_of_le (mul_pos ih (hpos_step hstep))
          (mul_le_nonnegMatPow_add hfin (k + 1) 1 0 (k + 1 : ℤ) (k + 2 : ℤ))
    have hneg_nat :
        ∀ k : ℕ, 0 < nonnegMatPow sharpRowSumMat (k + 1) 0 (-(k + 1 : ℤ)) := fun k ↦ by
      induction k with
      | zero => exact hpos_step (by simp [sharpRowSumMat])
      | succ k ih =>
        have hstep : 0 < sharpRowSumMat (-(k + 1 : ℤ)) (-(k + 2 : ℤ)) := by
          have hc := (sharpCoeff_bounds (k + 1) (Nat.succ_pos k)).2
          rw [show -(k + 2 : ℤ) = -(((k + 1 : ℕ) + 1 : ℤ)) by push_cast; ring,
            show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; rfl,
            sharpRowSumMat_neg_step (k + 1) (Nat.succ_pos k)]
          linarith
        exact lt_of_lt_of_le (mul_pos ih (hpos_step hstep))
          (mul_le_nonnegMatPow_add hfin (k + 1) 1 0 (-(k + 1 : ℤ)) (-(k + 2 : ℤ)))
    by_cases h0 : j = 0
    · subst h0; exact ⟨1, one_pos, hpos_step (hto0 0)⟩
    · by_cases hp : 0 < j
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k + 1 : ℤ) = j := ⟨j.natAbs - 1, by omega⟩
        rw [← hk]; exact ⟨k + 1, Nat.succ_pos k, hpos_nat k⟩
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, -(k + 1 : ℤ) = j := ⟨j.natAbs - 1, by omega⟩
        rw [← hk]; exact ⟨k + 1, Nat.succ_pos k, hneg_nat k⟩
  refine ⟨sharpRowSumMat_nonneg, fun i j ↦ ?_⟩
  obtain ⟨n, _, h0j⟩ := hfrom0 j
  exact ⟨1 + n, by omega, lt_of_lt_of_le (mul_pos (hpos_step (hto0 i)) h0j)
    (mul_le_nonnegMatPow_add hfin 1 n i 0 j)⟩

private lemma sharpR_step_eval (k : ℕ) (hk : 1 ≤ k) :
    sharpCoeff k + (20 - sharpCoeff k) * (2 : ℝ)⁻¹ ^ (k + 1) = 15 * (2 : ℝ)⁻¹ ^ k := by
  have ht0 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have ht1 : (2 : ℝ) ^ (k + 1) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  rw [sharpCoeff, inv_pow, inv_pow]
  rw [pow_succ] at ht1 ⊢
  field_simp [ht0, ht1]
  ring

private lemma sharpRowSumMat_sharpR_eig (i : ℤ) :
    Summable (fun j ↦ sharpRowSumMat i j * sharpR j) ∧
      ∑' j : ℤ, sharpRowSumMat i j * sharpR j = 15 * sharpR i := by
  by_cases h0 : i = 0
  · subst h0
    have hsupp : ∀ j ∉ ({0, 1, -1} : Finset ℤ), sharpRowSumMat 0 j * sharpR j = 0 := fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [sharpRowSumMat, hj.1, hj.2.1, hj.2.2]
    refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
    rw [tsum_eq_sum hsupp]; simp [sharpRowSumMat, sharpR]; norm_num
  · by_cases hp : 0 < i
    · have hsupp : ∀ j ∉ ({0, i + 1} : Finset ℤ), sharpRowSumMat i j * sharpR j = 0 :=
        fun j hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [sharpRowSumMat, h0, hp, hj.1, hj.2]
      refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
      rw [tsum_eq_sum hsupp, Finset.sum_pair (by omega)]
      have hnat : (i + 1).natAbs = i.natAbs + 1 := by omega
      dsimp only [sharpRowSumMat, sharpR]
      split_ifs <;> try omega
      rw [show Int.natAbs 0 = 0 from rfl, pow_zero, mul_one, hnat]
      exact sharpR_step_eval i.natAbs (by omega)
    · have hsupp : ∀ j ∉ ({0, i - 1} : Finset ℤ), sharpRowSumMat i j * sharpR j = 0 :=
        fun j hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [sharpRowSumMat, h0, hp, hj.1, hj.2]
      refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
      rw [tsum_eq_sum hsupp, Finset.sum_pair (by omega)]
      have hnat : (i - 1).natAbs = i.natAbs + 1 := by omega
      dsimp only [sharpRowSumMat, sharpR]
      split_ifs <;> try omega
      rw [show Int.natAbs 0 = 0 from rfl, pow_zero, mul_one, hnat]
      exact sharpR_step_eval i.natAbs (by omega)

private lemma sharpRowSumMat_sharpL_eig :
    ∀ j : ℤ, Summable (fun i ↦ sharpL i * sharpRowSumMat i j) ∧
      ∑' i : ℤ, sharpL i * sharpRowSumMat i j = 15 * sharpL j := by
  have htel : ∀ n : ℕ,
      sharpLNat (n + 1) * sharpCoeff (n + 1) =
        15 * (sharpLNat (n + 1) * (2 : ℝ)⁻¹ ^ (n + 1) -
          sharpLNat (n + 2) * (2 : ℝ)⁻¹ ^ (n + 2)) := fun n ↦ by
    rw [sharpLNat, sharpCoeff]
    have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
      have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this
      exact this
    have ht1 : (2 : ℝ) ^ (n + 2) - 1 ≠ 0 := by linarith
    have ht2 : (2 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [show (2 : ℝ) ^ (n + 2) = 2 * (2 : ℝ) ^ (n + 1) by rw [pow_succ]; ring] at ht1 ⊢
    rw [inv_pow, inv_pow, show (2 : ℝ) ^ (n + 2) = 2 * (2 : ℝ) ^ (n + 1) by rw [pow_succ]; ring]
    field_simp [ht1, ht2]
    ring
  have hcol0_nat : HasSum (fun n : ℕ ↦ sharpLNat (n + 1) * sharpCoeff (n + 1)) (5 / 2 : ℝ) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun n ↦ mul_nonneg
      (by linarith [(sharpLNat_bounds (n + 1)).2 (Nat.succ_pos n)])
      (sharpCoeff_bounds (n + 1) (Nat.succ_pos n)).1.le]
    have hsum_N : ∀ N : ℕ, ∑ n ∈ Finset.range N, sharpLNat (n + 1) * sharpCoeff (n + 1) =
        5 / 2 - 15 * (sharpLNat (N + 1) * (2 : ℝ)⁻¹ ^ (N + 1)) := fun N ↦ by
      simp_rw [htel, ← Finset.mul_sum]
      rw [Finset.sum_range_sub' (fun n ↦ sharpLNat (n + 1) * (2 : ℝ)⁻¹ ^ (n + 1)) N]
      simp [sharpLNat]; ring
    simp_rw [hsum_N]
    have htail_lim :
        Tendsto (fun N : ℕ ↦ sharpLNat (N + 1) * (2 : ℝ)⁻¹ ^ (N + 1)) atTop (𝓝 0) := by
      refine squeeze_zero (fun N ↦ mul_nonneg
        (by linarith [(sharpLNat_bounds (N + 1)).2 (Nat.succ_pos N)]) (by positivity))
        (fun N ↦ ?_) ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (2 / 3 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1))
      calc sharpLNat (N + 1) * (2 : ℝ)⁻¹ ^ (N + 1)
          ≤ (4 / 3 : ℝ) ^ (N + 1) * (2 : ℝ)⁻¹ ^ (N + 1) :=
            mul_le_mul_of_nonneg_right ((sharpLNat_bounds (N + 1)).2 (Nat.succ_pos N)).2
              (by positivity)
        _ = (2 / 3 : ℝ) ^ (N + 1) := by rw [← mul_pow]; norm_num
    simpa using (tendsto_const_nhds (x := (5 / 2 : ℝ))).sub (htail_lim.const_mul 15)
  intro j
  by_cases h0 : j = 0
  · subst h0
    have htot := hasSum_int_of_nat (f := fun i ↦ sharpL i * sharpRowSumMat i 0)
      (a := 10) (by simp [sharpL, sharpLNat, sharpRowSumMat])
      (hcol0_nat.congr_fun fun n ↦ by
        dsimp [sharpL, sharpRowSumMat]; split_ifs <;> try omega
        congr 2)
      (hcol0_nat.congr_fun fun n ↦ by
        dsimp [sharpL, sharpRowSumMat]; split_ifs <;> try omega
        congr 2)
    have hval : (10 : ℝ) + 5 / 2 + 5 / 2 = 15 * sharpL 0 := by
      simp [sharpL, sharpLNat]; norm_num
    rw [hval] at htot
    exact ⟨htot.summable, htot.tsum_eq⟩
  · by_cases hj1 : j = 1
    · subst hj1
      have hsupp : ∀ i ∉ ({0} : Finset ℤ), sharpL i * sharpRowSumMat i 1 = 0 := fun i hi ↦ by
        have hi0 : i ≠ 0 := by simpa using hi
        by_cases hp : 0 < i
        · simp [sharpRowSumMat, hi0, hp, show (1 : ℤ) ≠ i + 1 by omega]
        · simp [sharpRowSumMat, hi0, hp, show (1 : ℤ) ≠ i - 1 by omega]
      refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
      rw [tsum_eq_sum hsupp]; simp [sharpL, sharpLNat, sharpRowSumMat]; norm_num
    · by_cases hjm1 : j = -1
      · subst hjm1
        have hsupp : ∀ i ∉ ({0} : Finset ℤ), sharpL i * sharpRowSumMat i (-1) = 0 := fun i hi ↦ by
          have hi0 : i ≠ 0 := by simpa using hi
          by_cases hp : 0 < i
          · simp [sharpRowSumMat, hi0, hp, show (-1 : ℤ) ≠ i + 1 by omega]
          · simp [sharpRowSumMat, hi0, hp, show (-1 : ℤ) ≠ i - 1 by omega]
        refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
        rw [tsum_eq_sum hsupp]; simp [sharpL, sharpLNat, sharpRowSumMat]; norm_num
      · by_cases hp : 0 < j
        · have hsupp : ∀ i ∉ ({j - 1} : Finset ℤ),
              sharpL i * sharpRowSumMat i j = 0 := fun i hi ↦ by
            have hij : i ≠ j - 1 := by simpa using hi
            by_cases hi0 : i = 0
            · subst hi0; simp [sharpRowSumMat, h0, hj1, hjm1]
            · by_cases hip : 0 < i
              · simp [sharpRowSumMat, hi0, hip, h0, show j ≠ i + 1 by omega]
              · simp [sharpRowSumMat, hi0, hip, h0, show j ≠ i - 1 by omega]
          refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
          rw [tsum_eq_sum hsupp, Finset.sum_singleton]
          obtain ⟨k, hk⟩ : ∃ k : ℕ, 1 ≤ k ∧ (k : ℤ) = j - 1 :=
            ⟨(j - 1).natAbs, by omega, by omega⟩
          rw [show j - 1 = (k : ℤ) by omega, show j = ((k : ℤ) + 1) by omega,
            sharpRowSumMat_pos_step k hk.1]
          dsimp [sharpL]
          rw [show ((k : ℤ) + 1).natAbs = k + 1 by omega]
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          rw [Nat.succ_eq_add_one, sharpLNat]; ring
        · have hsupp : ∀ i ∉ ({j + 1} : Finset ℤ),
              sharpL i * sharpRowSumMat i j = 0 := fun i hi ↦ by
            have hij : i ≠ j + 1 := by simpa using hi
            by_cases hi0 : i = 0
            · subst hi0; simp [sharpRowSumMat, h0, hj1, hjm1]
            · by_cases hip : 0 < i
              · simp [sharpRowSumMat, hi0, hip, h0, show j ≠ i + 1 by omega]
              · simp [sharpRowSumMat, hi0, hip, h0, show j ≠ i - 1 by omega]
          refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
          rw [tsum_eq_sum hsupp, Finset.sum_singleton]
          obtain ⟨k, hk⟩ : ∃ k : ℕ, 1 ≤ k ∧ -(k : ℤ) = j + 1 :=
            ⟨(j + 1).natAbs, by omega, by omega⟩
          rw [show j + 1 = -(k : ℤ) by omega, show j = -((k : ℤ) + 1) by omega,
            sharpRowSumMat_neg_step k hk.1]
          dsimp [sharpL]
          rw [show (-((k : ℤ) + 1)).natAbs = k + 1 by omega]
          simp only [Int.natAbs_neg, Int.natAbs_natCast]
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          rw [Nat.succ_eq_add_one, sharpLNat]; ring

private lemma summable_sharpL_mul_sharpR : Summable (fun i : ℤ ↦ sharpL i * sharpR i) := by
  have hgeom : Summable (fun n : ℕ ↦ sharpLNat (n + 1) * (2 : ℝ)⁻¹ ^ (n + 1)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg
      (by linarith [(sharpLNat_bounds (n + 1)).2 (Nat.succ_pos n)]) (by positivity))
      (fun n ↦ ?_) ((summable_geometric_of_lt_one (by norm_num)
        (by norm_num : (2 / 3 : ℝ) < 1)).comp_injective
        (fun a b (h : a + 1 = b + 1) ↦ by omega))
    calc sharpLNat (n + 1) * (2 : ℝ)⁻¹ ^ (n + 1)
        ≤ (4 / 3 : ℝ) ^ (n + 1) * (2 : ℝ)⁻¹ ^ (n + 1) :=
          mul_le_mul_of_nonneg_right
            ((sharpLNat_bounds (n + 1)).2 (Nat.succ_pos n)).2 (by positivity)
      _ = (2 / 3 : ℝ) ^ (n + 1) := by rw [← mul_pow]; norm_num
  obtain ⟨s, hs⟩ := hgeom
  refine (hasSum_int_of_nat (f := fun i : ℤ ↦ sharpL i * sharpR i) (a := 1)
    (by simp [sharpL, sharpLNat, sharpR])
    (hs.congr_fun fun n ↦ by dsimp [sharpL, sharpR]; congr 2)
    (hs.congr_fun fun n ↦ by dsimp [sharpL, sharpR]; congr 2)).summable

end EqualRowSumSharpnessCounterexample

end ProbabilityTheory.Kernel

namespace PaperLib

section

open ProbabilityTheory.Kernel

/-- **Sharpness counterexample on `ℤ`**: `sharpRowSumMat` is irreducible, aperiodic, has equal row
sums `20`, and is positive recurrent at `lam = 15 < 20`, while NO strictly positive left
`15`-eigenvector of `sharpRowSumMat` is summable. -/
theorem ProbabilityTheory.Kernel.sharpRowSumMat_nontrivial_positiveRecurrent_strict_perron_lt :
    Nontrivial ℤ ∧ IsEqualRowSumMat sharpRowSumMat 20 ∧ IsIrreducibleMat sharpRowSumMat ∧
      IsAperiodicMat sharpRowSumMat ∧ HasPerronValue sharpRowSumMat 15 ∧
      IsPositiveRecurrentMat sharpRowSumMat 15 ∧ (15 : ℝ) < 20 ∧
      ∀ l : ℤ → ℝ, (∀ i, 0 < l i) →
        (∀ j, Summable (fun i ↦ l i * sharpRowSumMat i j) ∧
          ∑' i, l i * sharpRowSumMat i j = 15 * l j) →
        ¬ Summable l := by
  -- Step 1: establish equal row sums `20`, finite powers, irreducibility, and aperiodicity.
  have hrow := sharpRowSumMat_isEqualRowSumMat
  have hfin := hrow.hasFiniteMatPowers sharpRowSumMat_nonneg (by norm_num)
  have hirr := sharpRowSumMat_isIrreducibleMat hfin
  have hap : IsAperiodicMat sharpRowSumMat :=
    isAperiodicMat_of_pos_diag hfin hirr (i₀ := 0) (by simp [sharpRowSumMat])
  -- Step 2: deduce Perron value `15 < 20` and positive recurrence from paired `15`-eigenvectors.
  have hr_pos : ∀ i : ℤ, 0 < sharpR i := fun i ↦ pow_pos (by norm_num) _
  have hl_pos : ∀ i : ℤ, 0 < sharpL i := fun i ↦ by
    dsimp [sharpL]
    rcases Nat.eq_zero_or_pos i.natAbs with h0 | h1
    · rw [h0, (sharpLNat_bounds 0).1 rfl]; norm_num
    · linarith [(sharpLNat_bounds i.natAbs).2 h1]
  obtain ⟨hlam, hpos⟩ := hasPerronValue_and_isPositiveRecurrentMat_of_eigenvectors hfin hirr
    (by norm_num : (0 : ℝ) < 15) hl_pos hr_pos sharpRowSumMat_sharpL_eig
    sharpRowSumMat_sharpR_eig summable_sharpL_mul_sharpR
  -- Step 3: conclude non-summability of every positive left `15`-eigenvector by uniqueness.
  refine ⟨inferInstance, hrow, hirr, hap, hlam, hpos, by norm_num, ?_⟩
  intro l hl hleig hlsum
  obtain ⟨c, hc_pos, hc⟩ := eq_smul_of_left_eigenvector_of_isRecurrentMat hfin hirr
    (by norm_num : (0 : ℝ) < 15) hpos.isRecurrentMat hl_pos hr_pos sharpRowSumMat_sharpL_eig
    sharpRowSumMat_sharpR_eig (fun i ↦ (hl i).le) (fun h ↦ (hl 0).ne' (congrFun h 0)) hleig
  have hsum_nat : Summable (fun n : ℕ ↦ sharpL (n + 1 : ℤ)) := by
    have hsm : Summable (fun i : ℤ ↦ sharpL i) :=
      (hlsum.mul_left c⁻¹).congr fun i ↦ by
        rw [hc i, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
    exact hsm.comp_injective (fun _ _ h ↦ Nat.cast_injective (add_right_cancel h))
  have hge : ∀ n : ℕ, 1 / 3 ≤ sharpL (n + 1 : ℤ) := fun n ↦ by
    simpa [sharpL, show ((n + 1 : ℤ)).natAbs = n + 1 by omega] using
      ((sharpLNat_bounds (n + 1)).2 (Nat.succ_pos n)).1
  have hle0 := ge_of_tendsto hsum_nat.tendsto_atTop_zero (Eventually.of_forall hge)
  norm_num at hle0

end

end PaperLib

namespace ProbabilityTheory.Kernel

/-- Existential sharpness corollary derived from
`PaperLib.ProbabilityTheory.Kernel.sharpRowSumMat_nontrivial_positiveRecurrent_strict_perron_lt`. -/
theorem exists_nontrivial_equalRowSum_positiveRecurrent_strict_perron_lt :
    ∃ (F : ℤ → ℤ → ℝ) (c lam : ℝ),
      Nontrivial ℤ ∧ IsEqualRowSumMat F c ∧ IsIrreducibleMat F ∧ IsAperiodicMat F ∧
      HasPerronValue F lam ∧ IsPositiveRecurrentMat F lam ∧ lam < c ∧
      ∀ l : ℤ → ℝ, (∀ i, 0 < l i) →
        (∀ j, Summable (fun i ↦ l i * F i j) ∧ ∑' i, l i * F i j = lam * l j) →
        ¬ Summable l :=
  ⟨sharpRowSumMat, 20, 15,
    PaperLib.ProbabilityTheory.Kernel.sharpRowSumMat_nontrivial_positiveRecurrent_strict_perron_lt⟩

end ProbabilityTheory.Kernel
