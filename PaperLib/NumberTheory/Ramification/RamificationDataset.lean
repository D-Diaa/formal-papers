module

public import PaperLib.NumberTheory.ArithmeticFunction.KthRadical
public import PaperLib.NumberTheory.LocalField.LogShellVolume
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Max

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Ramification Datasets and Explicit Log-Volume Bounds

This module defines finite ramification datasets and the associated explicit $p$-adic and
Archimedean log-volume bounds, verified under standard Lean axioms:

1. **Ramification datasets**: `NumberTheory.RamificationDataset`, packaging an odd base prime
   $l_0 \ge 5$, base ramification index $e_0 \ge 1$, generic multiplicative ramification set
   $S_{\mathrm{gen}}^{\mathrm{multi}}$, finite set of special primes $S_0$, and per-prime good
   and multiplicative ramification index sets $S_p^{\mathrm{good}}$ and $S_p^{\mathrm{multi}}$.
2. **Numerical log-volume algorithm**: `lStar`, `lFactor`, `scaleFactor`, `B0`, `B1`, `allowedU`,
   `allowedTuples`, `B2`, `activePrimes`, `logVol`, `maxIndexAt`, and `maxDiffAt`.
3. **Positivity, lower bounds, and large-prime vanishing**: nonnegativity of `B0`, `B1`, `B2`, and
   `logVol`; the strict inequality `Real.log Real.pi < R.logVol` whenever each special prime has
   at least one good ramification index; and vanishing `R.B2 p = 0` for non-special primes
   $p \ge e_0 l_0 + 2$.
4. **Concrete witnesses**: `trivialDataset` for any prime $l \ge 5$, strict positivity of `logVol`
   at $l = 5$, and negative witnesses ruling out $l_0 = 3$ or $e_0 = 0$.
-/

public section

namespace NumberTheory

/-! ### 1. Ramification datasets -/

/-- Finite ramification dataset controlling local $p$-adic log-shell bounds and global
normalized log-volume estimates. -/
@[ext]
structure RamificationDataset where
  /-- Odd base prime $l_0 \ge 5$. -/
  basePrime : ℕ
  /-- Base ramification index $e_0 \ge 1$. -/
  baseIndex : ℕ
  /-- Generic multiplicative ramification indices $S_{\mathrm{gen}}^{\mathrm{multi}}$. -/
  genMultIndices : Finset ℕ
  /-- Finite set of special primes $S_0$. -/
  specialPrimes : Finset ℕ
  /-- Good ramification indices $S_p^{\mathrm{good}}$ for each prime $p$. -/
  goodIndices : ℕ → Finset ℕ
  /-- Multiplicative ramification indices $S_p^{\mathrm{multi}}$ for each prime $p$. -/
  multIndices : ℕ → Finset ℕ
  /-- Primality of $l_0$. -/
  basePrime_prime : basePrime.Prime
  /-- Lower bound $l_0 \ge 5$. -/
  five_le_basePrime : 5 ≤ basePrime
  /-- Positivity of $e_0$. -/
  baseIndex_pos : 0 < baseIndex
  /-- Nonemptiness of $S_{\mathrm{gen}}^{\mathrm{multi}}$. -/
  genMultIndices_nonempty : genMultIndices.Nonempty
  /-- Structure of elements of $S_{\mathrm{gen}}^{\mathrm{multi}}$: each $m$ equals $e$ or
  $e l_0$ for some $1 \le e \le e_0$ with $l_0 \nmid e$. -/
  genMultIndices_spec : ∀ m ∈ genMultIndices,
    ∃ e, 1 ≤ e ∧ e ≤ baseIndex ∧ ¬ basePrime ∣ e ∧ (m = e ∨ m = e * basePrime)
  /-- Every element of $S_0$ is prime. -/
  specialPrimes_prime : ∀ p ∈ specialPrimes, p.Prime
  /-- Positivity of good ramification indices at special primes. -/
  goodIndices_pos : ∀ p ∈ specialPrimes, ∀ e ∈ goodIndices p, 0 < e
  /-- Positivity of multiplicative ramification indices at special primes. -/
  multIndices_pos : ∀ p ∈ specialPrimes, ∀ e ∈ multIndices p, 0 < e

/-! ### 2. Numerical helpers for the log-volume algorithm -/

/-- Half-interval parameter $l^* = (l_0 - 1) / 2$. -/
@[expose]
def RamificationDataset.lStar (R : RamificationDataset) : ℕ :=
  Nat.oddPrimeHalf R.basePrime

/-- Unfolding lemma for `RamificationDataset.lStar`. -/
theorem RamificationDataset.lStar_def (R : RamificationDataset) :
    R.lStar = Nat.oddPrimeHalf R.basePrime := rfl

/-- Prime factor $l_0(e)$, equal to $l_0$ if $l_0 \mid e$ and $1$ otherwise. -/
@[expose]
def RamificationDataset.lFactor (R : RamificationDataset) (e : ℕ) : ℕ :=
  if R.basePrime ∣ e then R.basePrime else 1

/-- Unfolding lemma for `RamificationDataset.lFactor`. -/
theorem RamificationDataset.lFactor_def (R : RamificationDataset) (e : ℕ) :
    R.lFactor e = if R.basePrime ∣ e then R.basePrime else 1 := rfl

/-- Global scaling factor $(l_0^2 + 5 l_0) / (l_0^2 + l_0 - 12)$. -/
@[expose]
noncomputable def RamificationDataset.scaleFactor (R : RamificationDataset) : ℝ :=
  ((R.basePrime : ℝ) ^ 2 + 5 * (R.basePrime : ℝ)) /
    ((R.basePrime : ℝ) ^ 2 + (R.basePrime : ℝ) - 12)

/-- Unfolding lemma for `RamificationDataset.scaleFactor`. -/
theorem RamificationDataset.scaleFactor_def (R : RamificationDataset) :
    R.scaleFactor =
      ((R.basePrime : ℝ) ^ 2 + 5 * (R.basePrime : ℝ)) /
        ((R.basePrime : ℝ) ^ 2 + (R.basePrime : ℝ) - 12) := rfl

/-- Inner ceiling-maximum term $B_0(p, e, u, j)$ at level $j$. -/
@[expose]
noncomputable def RamificationDataset.B0 (R : RamificationDataset) (p e u j : ℕ) : ℝ :=
  max
    ((⌈-(((j : ℝ) ^ 2) / (2 * (R.basePrime : ℝ))) * (u : ℝ) +
        (j : ℝ) * (LocalField.padicDifferentBound p e : ℝ) +
        ((j + 1 : ℕ) : ℝ) * (LocalField.padicLogShellParamA p e : ℝ)⌉ : ℝ) +
      ((j : ℝ) ^ 2) / (2 * (R.basePrime : ℝ)) * (u : ℝ))
    ((padicValNat p (2 * p) : ℝ) * ((j + 1 : ℕ) : ℝ)) +
    ((j + 1 : ℕ) : ℝ) * LocalField.padicLogShellParamB p e

/-- Unfolding lemma for `RamificationDataset.B0`. -/
theorem RamificationDataset.B0_def (R : RamificationDataset) (p e u j : ℕ) :
    R.B0 p e u j =
      max
        ((⌈-(((j : ℝ) ^ 2) / (2 * (R.basePrime : ℝ))) * (u : ℝ) +
            (j : ℝ) * (LocalField.padicDifferentBound p e : ℝ) +
            ((j + 1 : ℕ) : ℝ) * (LocalField.padicLogShellParamA p e : ℝ)⌉ : ℝ) +
          ((j : ℝ) ^ 2) / (2 * (R.basePrime : ℝ)) * (u : ℝ))
        ((padicValNat p (2 * p) : ℝ) * ((j + 1 : ℕ) : ℝ)) +
        ((j + 1 : ℕ) : ℝ) * LocalField.padicLogShellParamB p e := rfl

/-- Averaged local exponent $B_1(p, e, \delta, u)$. -/
@[expose]
noncomputable def RamificationDataset.B1 (R : RamificationDataset) (p e : ℕ) (δ : Bool)
    (u : ℕ) : ℝ :=
  (1 / (R.lStar : ℝ)) * (∑ j ∈ Finset.Icc 1 R.lStar, R.B0 p e u j) *
      (4 / ((R.basePrime : ℝ) + 5)) -
    (if δ then (1 - 1 / ((R.baseIndex : ℝ) * (R.lFactor e : ℝ))) else 0)

/-- Unfolding lemma for `RamificationDataset.B1`. -/
theorem RamificationDataset.B1_def (R : RamificationDataset) (p e : ℕ) (δ : Bool) (u : ℕ) :
    R.B1 p e δ u =
      (1 / (R.lStar : ℝ)) * (∑ j ∈ Finset.Icc 1 R.lStar, R.B0 p e u j) *
          (4 / ((R.basePrime : ℝ) + 5)) -
        (if δ then (1 - 1 / ((R.baseIndex : ℝ) * (R.lFactor e : ℝ))) else 0) := rfl

/-- Allowed congruence parameters $u \in \{0, \dots, 2 l_0 - 1\}$ with $2 l_0 \mid e u$. -/
@[expose]
def RamificationDataset.allowedU (R : RamificationDataset) (e : ℕ) : Finset ℕ :=
  (Finset.range (2 * R.basePrime)).filter (fun u ↦ 2 * R.basePrime ∣ e * u)

/-- Unfolding lemma for `RamificationDataset.allowedU`. -/
theorem RamificationDataset.allowedU_def (R : RamificationDataset) (e : ℕ) :
    R.allowedU e = (Finset.range (2 * R.basePrime)).filter (fun u ↦ 2 * R.basePrime ∣ e * u) :=
  rfl

/-- Allowed triples $(e, \delta, u)$ at a prime $p$. -/
@[expose]
def RamificationDataset.allowedTuples (R : RamificationDataset) (p : ℕ) :
    Finset (ℕ × Bool × ℕ) :=
  if p ∈ R.specialPrimes then
    ((R.goodIndices p).image (fun e ↦ (e, false, 0))) ∪
      ((R.multIndices p).biUnion (fun e ↦ (R.allowedU e).image (fun u ↦ (e, true, u))))
  else
    {(1, false, 0)} ∪
      (R.genMultIndices.biUnion (fun e ↦ (R.allowedU e).image (fun u ↦ (e, true, u))))

/-- Unfolding lemma for `RamificationDataset.allowedTuples`. -/
theorem RamificationDataset.allowedTuples_def (R : RamificationDataset) (p : ℕ) :
    R.allowedTuples p =
      if p ∈ R.specialPrimes then
        ((R.goodIndices p).image (fun e ↦ (e, false, 0))) ∪
          ((R.multIndices p).biUnion (fun e ↦ (R.allowedU e).image (fun u ↦ (e, true, u))))
      else
        {(1, false, 0)} ∪
          (R.genMultIndices.biUnion (fun e ↦ (R.allowedU e).image (fun u ↦ (e, true, u)))) :=
  rfl

/-- Local prime exponent $B_2(p)$, the supremum of $B_1(p, e, \delta, u)$ over allowed triples
(or $0$ if empty). -/
@[expose]
noncomputable def RamificationDataset.B2 (R : RamificationDataset) (p : ℕ) : ℝ :=
  if h : (R.allowedTuples p).Nonempty then
    (R.allowedTuples p).sup' h (fun t ↦ R.B1 p t.1 t.2.1 t.2.2)
  else
    0

/-- Unfolding lemma for `RamificationDataset.B2`. -/
theorem RamificationDataset.B2_def (R : RamificationDataset) (p : ℕ) :
    R.B2 p =
      if h : (R.allowedTuples p).Nonempty then
        (R.allowedTuples p).sup' h (fun t ↦ R.B1 p t.1 t.2.1 t.2.2)
      else
        0 := rfl

/-- Finite set of active primes: all primes $p \le e_0 l_0 + 1$ together with $S_0$. -/
@[expose]
def RamificationDataset.activePrimes (R : RamificationDataset) : Finset ℕ :=
  ((Finset.range (R.baseIndex * R.basePrime + 2)).filter Nat.Prime) ∪ R.specialPrimes

/-- Unfolding lemma for `RamificationDataset.activePrimes`. -/
theorem RamificationDataset.activePrimes_def (R : RamificationDataset) :
    R.activePrimes =
      ((Finset.range (R.baseIndex * R.basePrime + 2)).filter Nat.Prime) ∪ R.specialPrimes := rfl

/-- Global log-volume bound associated with `R`. -/
@[expose]
noncomputable def RamificationDataset.logVol (R : RamificationDataset) : ℝ :=
  max 0 (R.scaleFactor * (Real.log Real.pi + ∑ p ∈ R.activePrimes, R.B2 p * Real.log (p : ℝ)))

/-- Unfolding lemma for `RamificationDataset.logVol`. -/
theorem RamificationDataset.logVol_def (R : RamificationDataset) :
    R.logVol =
      max 0
        (R.scaleFactor * (Real.log Real.pi + ∑ p ∈ R.activePrimes, R.B2 p * Real.log (p : ℝ))) :=
  rfl

/-- Maximum ramification index tracked by `R` at prime $p$. -/
@[expose]
def RamificationDataset.maxIndexAt (R : RamificationDataset) (p : ℕ) : ℕ :=
  if p ∈ R.specialPrimes then
    ((R.goodIndices p) ∪ (R.multIndices p)).sup id
  else
    R.baseIndex * R.basePrime

/-- Unfolding lemma for `RamificationDataset.maxIndexAt`. -/
theorem RamificationDataset.maxIndexAt_def (R : RamificationDataset) (p : ℕ) :
    R.maxIndexAt p =
      if p ∈ R.specialPrimes then
        ((R.goodIndices p) ∪ (R.multIndices p)).sup id
      else
        R.baseIndex * R.basePrime := rfl

/-- Maximum wild different bound $1 + v_p(e)$ tracked by `R` at prime $p$. -/
@[expose]
def RamificationDataset.maxDiffAt (R : RamificationDataset) (p : ℕ) : ℕ :=
  ((R.goodIndices p) ∪ (R.multIndices p)).sup (fun e ↦ 1 + padicValNat p e)

/-- Unfolding lemma for `RamificationDataset.maxDiffAt`. -/
theorem RamificationDataset.maxDiffAt_def (R : RamificationDataset) (p : ℕ) :
    R.maxDiffAt p =
      ((R.goodIndices p) ∪ (R.multIndices p)).sup (fun e ↦ 1 + padicValNat p e) := rfl

/-! ### 3. Structural and algebraic properties -/

/-- `R.basePrime` is an odd prime. -/
theorem RamificationDataset.basePrime_odd (R : RamificationDataset) : Odd R.basePrime :=
  R.basePrime_prime.odd_of_ne_two (by have := R.five_le_basePrime; omega)

/-- `R.lStar` is strictly positive. -/
theorem RamificationDataset.lStar_pos (R : RamificationDataset) : 0 < R.lStar :=
  Nat.oddPrimeHalf_pos (by have := R.five_le_basePrime; omega)

/-- Identity `2 * R.lStar = R.basePrime - 1`. -/
theorem RamificationDataset.two_mul_lStar (R : RamificationDataset) :
    2 * R.lStar = R.basePrime - 1 :=
  Nat.two_mul_oddPrimeHalf R.basePrime_odd

/-- `R.lFactor e` is strictly positive for all $e$. -/
theorem RamificationDataset.lFactor_pos (R : RamificationDataset) (e : ℕ) :
    0 < R.lFactor e := by
  rw [lFactor_def]
  split_ifs
  · exact R.basePrime_prime.pos
  · exact zero_lt_one

/-- `R.lFactor e ≤ R.basePrime` for all $e$. -/
theorem RamificationDataset.lFactor_le_basePrime (R : RamificationDataset) (e : ℕ) :
    R.lFactor e ≤ R.basePrime := by
  rw [lFactor_def]
  split_ifs
  · exact le_rfl
  · exact R.basePrime_prime.pos

/-- Every element of `R.genMultIndices` is strictly positive. -/
theorem RamificationDataset.genMultIndices_pos (R : RamificationDataset) {e : ℕ}
    (he : e ∈ R.genMultIndices) : 0 < e := by
  obtain ⟨k, hk1, _, _, rfl | rfl⟩ := R.genMultIndices_spec e he
  · exact hk1
  · exact mul_pos hk1 R.basePrime_prime.pos

/-- Every element of `R.genMultIndices` is at most `R.baseIndex * R.basePrime`. -/
theorem RamificationDataset.le_baseIndex_mul_basePrime (R : RamificationDataset) {e : ℕ}
    (he : e ∈ R.genMultIndices) : e ≤ R.baseIndex * R.basePrime := by
  obtain ⟨k, _, hk_le, _, rfl | rfl⟩ := R.genMultIndices_spec e he
  · exact hk_le.trans (Nat.le_mul_of_pos_right R.baseIndex R.basePrime_prime.pos)
  · exact Nat.mul_le_mul_right R.basePrime hk_le

/-- Every element $e \in S_{\mathrm{gen}}^{\mathrm{multi}}$ satisfies $e \le e_0 \, l_0(e)$. -/
theorem RamificationDataset.le_baseIndex_mul_lFactor (R : RamificationDataset) {e : ℕ}
    (he : e ∈ R.genMultIndices) : e ≤ R.baseIndex * R.lFactor e := by
  obtain ⟨k, _, hk_le, _, rfl | rfl⟩ := R.genMultIndices_spec e he
  · exact hk_le.trans (Nat.le_mul_of_pos_right R.baseIndex (R.lFactor_pos e))
  · have hdvd : R.basePrime ∣ k * R.basePrime := dvd_mul_left R.basePrime k
    rw [lFactor_def]
    simp only [hdvd, ↓reduceIte]
    exact Nat.mul_le_mul_right R.basePrime hk_le

/-- The denominator `l_0^2 + l_0 - 12` of `R.scaleFactor` is strictly positive. -/
theorem RamificationDataset.scaleFactor_denom_pos (R : RamificationDataset) :
    0 < (R.basePrime : ℝ) ^ 2 + (R.basePrime : ℝ) - 12 := by
  have hl5 : (5 : ℝ) ≤ R.basePrime := Nat.ofNat_le_cast.mpr R.five_le_basePrime
  nlinarith

/-- The scaling factor `R.scaleFactor` satisfies `1 < R.scaleFactor`. -/
theorem RamificationDataset.scaleFactor_gt_one (R : RamificationDataset) :
    1 < R.scaleFactor := by
  rw [scaleFactor_def, one_lt_div R.scaleFactor_denom_pos]
  have hl5 : (5 : ℝ) ≤ R.basePrime := Nat.ofNat_le_cast.mpr R.five_le_basePrime
  linarith

/-- `0` always belongs to `R.allowedU e`. -/
theorem RamificationDataset.zero_mem_allowedU (R : RamificationDataset) (e : ℕ) :
    0 ∈ R.allowedU e := by
  rw [allowedU_def, Finset.mem_filter, Finset.mem_range]
  exact ⟨mul_pos two_pos R.basePrime_prime.pos, by simp⟩

/-- For $p \notin S_0$, `(1, false, 0)` belongs to `R.allowedTuples p`. -/
theorem RamificationDataset.mem_allowedTuples_of_notMem (R : RamificationDataset) {p : ℕ}
    (hpS : p ∉ R.specialPrimes) : (1, false, 0) ∈ R.allowedTuples p := by
  rw [allowedTuples_def]
  simp only [hpS, ↓reduceIte, Finset.mem_union, Finset.mem_singleton, true_or]

/-- For $p \in S_0$ and $e \in S_p^{\mathrm{good}}$, `(e, false, 0)` belongs to
`R.allowedTuples p`. -/
theorem RamificationDataset.mem_allowedTuples_of_mem_good (R : RamificationDataset) {p e : ℕ}
    (hpS : p ∈ R.specialPrimes) (he : e ∈ R.goodIndices p) :
    (e, false, 0) ∈ R.allowedTuples p := by
  rw [allowedTuples_def]
  simp only [hpS, ↓reduceIte, Finset.mem_union, Finset.mem_image]
  exact Or.inl ⟨e, he, rfl⟩

/-- For $p \in S_0$, $e \in S_p^{\mathrm{multi}}$, and $u \in \mathrm{allowedU}(e)$,
`(e, true, u)` belongs to `R.allowedTuples p`. -/
theorem RamificationDataset.mem_allowedTuples_of_mem_mult (R : RamificationDataset) {p e u : ℕ}
    (hpS : p ∈ R.specialPrimes) (he : e ∈ R.multIndices p) (hu : u ∈ R.allowedU e) :
    (e, true, u) ∈ R.allowedTuples p := by
  rw [allowedTuples_def]
  simp only [hpS, ↓reduceIte, Finset.mem_union, Finset.mem_biUnion]
  exact Or.inr ⟨e, he, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩

/-- For $p \in S_0$ and $e \in S_p^{\mathrm{good}} \cup S_p^{\mathrm{multi}}$,
$e \le \mathrm{maxIndexAt}(p)$. -/
theorem RamificationDataset.le_maxIndexAt_of_mem (R : RamificationDataset) {p e : ℕ}
    (hpS : p ∈ R.specialPrimes) (he : e ∈ R.goodIndices p ∪ R.multIndices p) :
    e ≤ R.maxIndexAt p := by
  rw [maxIndexAt_def]
  simp only [hpS, ↓reduceIte]
  exact Finset.le_sup (f := id) he

/-- For $p \notin S_0$ and $e \in S_{\mathrm{gen}}^{\mathrm{multi}}$,
$e \le \mathrm{maxIndexAt}(p)$. -/
theorem RamificationDataset.le_maxIndexAt_of_notMem (R : RamificationDataset) {p e : ℕ}
    (hpS : p ∉ R.specialPrimes) (he : e ∈ R.genMultIndices) :
    e ≤ R.maxIndexAt p := by
  rw [maxIndexAt_def]
  simp only [hpS, ↓reduceIte]
  exact R.le_baseIndex_mul_basePrime he

/-- For $e \in S_p^{\mathrm{good}} \cup S_p^{\mathrm{multi}}$,
$1 + v_p(e) \le \mathrm{maxDiffAt}(p)$. -/
theorem RamificationDataset.one_add_padicValNat_le_maxDiffAt (R : RamificationDataset) {p e : ℕ}
    (he : e ∈ R.goodIndices p ∪ R.multIndices p) :
    1 + padicValNat p e ≤ R.maxDiffAt p := by
  rw [maxDiffAt_def]
  exact Finset.le_sup (f := fun k ↦ 1 + padicValNat p k) he

/-! ### 4. Positivity, lower bounds, and large-prime vanishing -/

private lemma padicValNat_two_mul_of_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    padicValNat p (2 * p) = 1 := by
  have hcop : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun h ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hfin : FiniteMultiplicity p (p * 2) :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, mul_pos hp.pos two_pos⟩
  rw [Nat.padicValNat_def, mul_comm, multiplicity_mul hp.prime hfin,
    Nat.multiplicity_self hp.one_lt,
    multiplicity_eq_zero_of_not_dvd (Nat.Prime.coprime_iff_not_dvd hp |>.1 hcop), add_zero]

private lemma one_le_padicValNat_two_mul {p : ℕ} (hp : p.Prime) :
    1 ≤ padicValNat p (2 * p) := by
  by_cases hp2 : p = 2
  · subst hp2
    have hfin : FiniteMultiplicity 2 (2 * 2) :=
      Nat.finiteMultiplicity_iff.mpr ⟨by decide, by decide⟩
    rw [Nat.padicValNat_def, show (2 * 2 : ℕ) = 2 ^ 2 from rfl, Nat.multiplicity_prime_pow 2]
    omega
  · rw [padicValNat_two_mul_of_ne_two hp hp2]

/-- Nonnegativity `0 ≤ R.B0 p e u j` for prime $p$ and $e > 0$. -/
theorem RamificationDataset.B0_nonneg (R : RamificationDataset) {p e : ℕ}
    (hp : p.Prime) (he : 0 < e) (u j : ℕ) : 0 ≤ R.B0 p e u j := by
  rw [B0_def]
  have hval : (1 : ℝ) ≤ (padicValNat p (2 * p) : ℝ) := by
    exact_mod_cast one_le_padicValNat_two_mul hp
  have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  have hinv_le : (1 : ℝ) / (e : ℝ) ≤ 1 := div_le_one_of_le₀ he1 (by positivity)
  have hB : -(1 : ℝ) ≤ LocalField.padicLogShellParamB p e :=
    (by linarith : -(1 : ℝ) ≤ -(1 / (e : ℝ))).trans
      (LocalField.neg_inv_le_padicLogShellParamB hp he)
  have hj : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by positivity
  have hmax : ((j + 1 : ℕ) : ℝ) ≤
      max
        ((⌈-(((j : ℝ) ^ 2) / (2 * (R.basePrime : ℝ))) * (u : ℝ) +
            (j : ℝ) * (LocalField.padicDifferentBound p e : ℝ) +
            ((j + 1 : ℕ) : ℝ) * (LocalField.padicLogShellParamA p e : ℝ)⌉ : ℝ) +
          ((j : ℝ) ^ 2) / (2 * (R.basePrime : ℝ)) * (u : ℝ))
        ((padicValNat p (2 * p) : ℝ) * ((j + 1 : ℕ) : ℝ)) :=
    (by nlinarith : ((j + 1 : ℕ) : ℝ) ≤ (padicValNat p (2 * p) : ℝ) * ((j + 1 : ℕ) : ℝ)).trans
      (le_max_right _ _)
  have hprod : -((j + 1 : ℕ) : ℝ) ≤
      ((j + 1 : ℕ) : ℝ) * LocalField.padicLogShellParamB p e := by
    nlinarith
  linarith

/-- Nonnegativity `0 ≤ R.B1 p e false u` for prime $p$ and $e > 0$. -/
theorem RamificationDataset.B1_ge_of_good (R : RamificationDataset) {p e : ℕ}
    (hp : p.Prime) (he : 0 < e) (u : ℕ) : 0 ≤ R.B1 p e false u := by
  rw [B1_def]
  simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
  have hsum : 0 ≤ ∑ j ∈ Finset.Icc 1 R.lStar, R.B0 p e u j :=
    Finset.sum_nonneg fun j _ ↦ R.B0_nonneg hp he u j
  positivity

/-- Nonnegativity `0 ≤ R.B2 p` for any prime $p \notin S_0$. -/
theorem RamificationDataset.B2_nonneg_of_notMem (R : RamificationDataset) {p : ℕ}
    (hp : p.Prime) (hpS : p ∉ R.specialPrimes) : 0 ≤ R.B2 p := by
  have hmem : (1, false, 0) ∈ R.allowedTuples p := R.mem_allowedTuples_of_notMem hpS
  have hne : (R.allowedTuples p).Nonempty := ⟨(1, false, 0), hmem⟩
  rw [B2_def]
  split_ifs
  exact (R.B1_ge_of_good hp zero_lt_one 0).trans
    (Finset.le_sup' (fun t : ℕ × Bool × ℕ ↦ R.B1 p t.1 t.2.1 t.2.2) hmem)

/-- Nonnegativity `0 ≤ R.B2 p` for any prime $p \in S_0$ with $S_p^{\mathrm{good}}$ nonempty. -/
theorem RamificationDataset.B2_nonneg_of_goodIndices_nonempty (R : RamificationDataset) {p : ℕ}
    (hp : p.Prime) (hpS : p ∈ R.specialPrimes) (hg : (R.goodIndices p).Nonempty) :
    0 ≤ R.B2 p := by
  obtain ⟨e, he⟩ := hg
  have hmem : (e, false, 0) ∈ R.allowedTuples p := R.mem_allowedTuples_of_mem_good hpS he
  have hne : (R.allowedTuples p).Nonempty := ⟨(e, false, 0), hmem⟩
  rw [B2_def]
  split_ifs
  exact (R.B1_ge_of_good hp (R.goodIndices_pos p hpS e he) 0).trans
    (Finset.le_sup' (fun t : ℕ × Bool × ℕ ↦ R.B1 p t.1 t.2.1 t.2.2) hmem)

/-- Nonnegativity `0 ≤ R.logVol` for every ramification dataset. -/
theorem RamificationDataset.logVol_nonneg (R : RamificationDataset) : 0 ≤ R.logVol := by
  rw [logVol_def]
  exact le_max_left 0 _

/-- Strict inequality `Real.log Real.pi < R.logVol` whenever every special prime has at least one
good ramification index. -/
theorem RamificationDataset.log_pi_lt_logVol (R : RamificationDataset)
    (hgood : ∀ p ∈ R.specialPrimes, (R.goodIndices p).Nonempty) :
    Real.log Real.pi < R.logVol := by
  have hpi : 1 < Real.pi := by linarith [Real.two_le_pi]
  have hlogpi : 0 < Real.log Real.pi := Real.log_pos hpi
  have hsum : 0 ≤ ∑ p ∈ R.activePrimes, R.B2 p * Real.log (p : ℝ) := by
    refine Finset.sum_nonneg fun p hp ↦ ?_
    have hp_prime : p.Prime := by
      rw [activePrimes_def, Finset.mem_union, Finset.mem_filter] at hp
      rcases hp with ⟨_, hp1⟩ | hp2
      · exact hp1
      · exact R.specialPrimes_prime p hp2
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hp_prime.one_lt)
    have hB2 : 0 ≤ R.B2 p := by
      by_cases hpS : p ∈ R.specialPrimes
      · exact R.B2_nonneg_of_goodIndices_nonempty hp_prime hpS (hgood p hpS)
      · exact R.B2_nonneg_of_notMem hp_prime hpS
    exact mul_nonneg hB2 hlogp.le
  have hscale : 1 < R.scaleFactor := R.scaleFactor_gt_one
  have hlt1 : Real.log Real.pi < R.scaleFactor * Real.log Real.pi := by
    simpa using mul_lt_mul_of_pos_right hscale hlogpi
  have hle2 : R.scaleFactor * Real.log Real.pi ≤
      R.scaleFactor * (Real.log Real.pi + ∑ p ∈ R.activePrimes, R.B2 p * Real.log (p : ℝ)) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hsum) (by linarith)
  rw [logVol_def]
  exact (hlt1.trans_le hle2).trans_le (le_max_right _ _)

private lemma ceil_div_nat_le (k : ℤ) {e : ℕ} (he : 0 < e) :
    (⌈(k : ℝ) / (e : ℝ)⌉ : ℝ) ≤ (k : ℝ) / (e : ℝ) + (1 - 1 / (e : ℝ)) := by
  set m : ℤ := ⌈(k : ℝ) / (e : ℝ)⌉
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he
  have hlt_r : ((m - 1 : ℤ) : ℝ) < (k : ℝ) / (e : ℝ) := by
    by_contra hle
    push Not at hle
    have hcm : m ≤ m - 1 := Int.ceil_le.mpr hle
    omega
  have hlt_mul_r : ((m - 1 : ℤ) : ℝ) * (e : ℝ) < (k : ℝ) := (lt_div_iff₀ he_pos).1 hlt_r
  have hlt_z : (m - 1) * (e : ℤ) < k := by exact_mod_cast hlt_mul_r
  have hle_z : m * (e : ℤ) ≤ k + ((e : ℤ) - 1) := by
    have h1 : (m - 1) * (e : ℤ) = m * (e : ℤ) - (e : ℤ) := by ring
    omega
  have hle_r : (m : ℝ) * (e : ℝ) ≤ (k : ℝ) + ((e : ℝ) - 1) := by exact_mod_cast hle_z
  have hdiv : (m : ℝ) ≤ ((k : ℝ) + ((e : ℝ) - 1)) / (e : ℝ) := (le_div_iff₀ he_pos).2 hle_r
  refine hdiv.trans_eq ?_
  field_simp

private lemma B0_one_zero_eq_zero (R : RamificationDataset) {p : ℕ}
    (hp : p.Prime) (hpge : R.baseIndex * R.basePrime + 2 ≤ p) (j : ℕ) :
    R.B0 p 1 0 j = 0 := by
  have hp3 : 3 ≤ p := by
    have := R.baseIndex_pos
    have := R.five_le_basePrime
    nlinarith
  have hp2 : p ≠ 2 := by omega
  have hle : 1 ≤ p - 2 := by omega
  have hA : LocalField.padicLogShellParamA p 1 = 1 := by
    rw [LocalField.padicLogShellParamA_eq_inv_of_le hp zero_lt_one hle, Nat.cast_one, div_one]
  have hB : LocalField.padicLogShellParamB p 1 = -1 := by
    rw [LocalField.padicLogShellParamB_eq_neg_inv_of_le hp zero_lt_one hle, Nat.cast_one, div_one]
  have hD : LocalField.padicDifferentBound p 1 = 0 := by
    rw [LocalField.padicDifferentBound_def]
    simp only [hp.not_dvd_one, ↓reduceIte, Nat.cast_one, div_one, sub_self]
  have hval : padicValNat p (2 * p) = 1 := padicValNat_two_mul_of_ne_two hp hp2
  rw [RamificationDataset.B0_def, hA, hB, hD, hval]
  have harg :
      -(((j : ℝ) ^ 2) / (2 * (R.basePrime : ℝ))) * ((0 : ℕ) : ℝ) +
          (j : ℝ) * ((0 : ℚ) : ℝ) +
          ((j + 1 : ℕ) : ℝ) * ((1 : ℚ) : ℝ) =
        (((j + 1 : ℕ) : ℤ) : ℝ) := by
    simp
  rw [harg, Int.ceil_intCast]
  push_cast
  simp

private lemma B0_le_of_allowedU (R : RamificationDataset) {p e u : ℕ}
    (hp : p.Prime) (he_pos : 0 < e) (hep : e ≤ p - 2) (hp3 : 3 ≤ p)
    (hu : u ∈ R.allowedU e) (j : ℕ) :
    R.B0 p e u j ≤ ((j + 1 : ℕ) : ℝ) * (1 - 1 / (e : ℝ)) := by
  have hp2 : p ≠ 2 := by omega
  have hndvd_pe : ¬ p ∣ e := Nat.not_dvd_of_pos_of_lt he_pos (by omega)
  have hA : (LocalField.padicLogShellParamA p e : ℝ) = 1 / (e : ℝ) := by
    rw [LocalField.padicLogShellParamA_eq_inv_of_le hp he_pos hep]; push_cast; rfl
  have hB : LocalField.padicLogShellParamB p e = -(1 / (e : ℝ)) :=
    LocalField.padicLogShellParamB_eq_neg_inv_of_le hp he_pos hep
  have hD : (LocalField.padicDifferentBound p e : ℝ) = 1 - 1 / (e : ℝ) := by
    rw [LocalField.padicDifferentBound_def]
    simp only [hndvd_pe, ↓reduceIte]
    push_cast; rfl
  have hval : padicValNat p (2 * p) = 1 := padicValNat_two_mul_of_ne_two hp hp2
  rw [RamificationDataset.B0_def, hA, hB, hD, hval]
  have he_ne : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
  have hl_ne : (R.basePrime : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr R.basePrime_prime.ne_zero
  rw [RamificationDataset.allowedU_def, Finset.mem_filter] at hu
  obtain ⟨q, hq⟩ := hu.2
  set x : ℝ :=
    -(((j : ℝ) ^ 2) / (2 * (R.basePrime : ℝ))) * (u : ℝ) +
      (j : ℝ) * (1 - 1 / (e : ℝ)) +
      ((j + 1 : ℕ) : ℝ) * (1 / (e : ℝ))
  let k : ℤ := ((e * j + 1 : ℕ) : ℤ) - ((j ^ 2 * q : ℕ) : ℤ)
  have hx_eq : x = (k : ℝ) / (e : ℝ) := by
    have hq_r : (e : ℝ) * (u : ℝ) = 2 * (R.basePrime : ℝ) * (q : ℝ) := by
      exact_mod_cast hq
    have hk_r : (k : ℝ) = (e : ℝ) * (j : ℝ) + 1 - (j : ℝ) ^ 2 * (q : ℝ) := by
      simp only [k]; push_cast; ring
    rw [eq_div_iff he_ne, hk_r]
    calc
      x * (e : ℝ)
          = -(((j : ℝ) ^ 2 * ((e : ℝ) * (u : ℝ))) / (2 * (R.basePrime : ℝ))) +
              ((j : ℝ) * (1 - 1 / (e : ℝ)) + ((j + 1 : ℕ) : ℝ) * (1 / (e : ℝ))) * (e : ℝ) := by
            ring
      _ = -(((j : ℝ) ^ 2 * (2 * (R.basePrime : ℝ) * (q : ℝ))) / (2 * (R.basePrime : ℝ))) +
              ((j : ℝ) * (1 - 1 / (e : ℝ)) + ((j + 1 : ℕ) : ℝ) * (1 / (e : ℝ))) * (e : ℝ) := by
            rw [hq_r]
      _ = (e : ℝ) * (j : ℝ) + 1 - (j : ℝ) ^ 2 * (q : ℝ) := by
            push_cast; field_simp; ring
  have hceil : (⌈x⌉ : ℝ) ≤ x + (1 - 1 / (e : ℝ)) := by
    rw [hx_eq]; exact ceil_div_nat_le k he_pos
  have hbranch1 :
      (⌈x⌉ : ℝ) + ((j : ℝ) ^ 2) / (2 * (R.basePrime : ℝ)) * (u : ℝ) ≤
        ((j + 1 : ℕ) : ℝ) := by
    have hsimp :
        x + (1 - 1 / (e : ℝ)) + ((j : ℝ) ^ 2) / (2 * (R.basePrime : ℝ)) * (u : ℝ) =
          ((j + 1 : ℕ) : ℝ) := by
      simp only [x]; push_cast; field_simp; ring
    linarith
  have hbranch2 : (1 : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
    rw [one_mul]
  have hmax :
      max
        ((⌈x⌉ : ℝ) + ((j : ℝ) ^ 2) / (2 * (R.basePrime : ℝ)) * (u : ℝ))
        ((1 : ℝ) * ((j + 1 : ℕ) : ℝ)) ≤
        ((j + 1 : ℕ) : ℝ) :=
    max_le hbranch1 hbranch2
  have hrhs :
      ((j + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) * -(1 / (e : ℝ)) =
        ((j + 1 : ℕ) : ℝ) * (1 - 1 / (e : ℝ)) := by
    ring
  linarith

/-- For any non-special prime $p \ge e_0 l_0 + 2$, the local prime exponent `R.B2 p` vanishes. -/
theorem RamificationDataset.B2_eq_zero_of_large (R : RamificationDataset) {p : ℕ}
    (hp : p.Prime) (hpS : p ∉ R.specialPrimes)
    (hpge : R.baseIndex * R.basePrime + 2 ≤ p) :
    R.B2 p = 0 := by
  refine le_antisymm ?_ (R.B2_nonneg_of_notMem hp hpS)
  have hne : (R.allowedTuples p).Nonempty := ⟨(1, false, 0), R.mem_allowedTuples_of_notMem hpS⟩
  rw [B2_def]
  split_ifs
  refine Finset.sup'_le _ _ fun t ht ↦ ?_
  rw [allowedTuples_def] at ht
  simp only [hpS, ↓reduceIte, Finset.mem_union, Finset.mem_singleton] at ht
  rcases ht with rfl | ht
  · rw [B1_def]
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    have hsum0 : ∑ j ∈ Finset.Icc 1 R.lStar, R.B0 p 1 0 j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ B0_one_zero_eq_zero R hp hpge j
    rw [hsum0, mul_zero, zero_mul]
  · rw [Finset.mem_biUnion] at ht
    obtain ⟨e, he, ht⟩ := ht
    rw [Finset.mem_image] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    have he_pos : 0 < e := R.genMultIndices_pos he
    have he_le : e ≤ R.baseIndex * R.basePrime := R.le_baseIndex_mul_basePrime he
    have hep : e ≤ p - 2 := by omega
    have hp3 : 3 ≤ p := by omega
    have hsum_le :
        ∑ j ∈ Finset.Icc 1 R.lStar, R.B0 p e u j ≤
          (∑ j ∈ Finset.Icc 1 R.lStar, ((j + 1 : ℕ) : ℝ)) * (1 - 1 / (e : ℝ)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ B0_le_of_allowedU R hp he_pos hep hp3 hu j
    have hl3 : 3 ≤ R.basePrime := by have := R.five_le_basePrime; omega
    have havg :
        (∑ j ∈ Finset.Icc 1 R.lStar, ((j + 1 : ℕ) : ℝ)) / (R.lStar : ℝ) =
          ((R.basePrime : ℝ) + 5) / 4 :=
      Nat.sum_Icc_oddPrimeHalf_add_one R.basePrime_odd hl3
    have hl5_ne : (R.basePrime : ℝ) + 5 ≠ 0 := by positivity
    have hprod_avg :
        (1 / (R.lStar : ℝ)) * (∑ j ∈ Finset.Icc 1 R.lStar, ((j + 1 : ℕ) : ℝ)) *
            (4 / ((R.basePrime : ℝ) + 5)) = 1 := by
      have h1 :
          (1 / (R.lStar : ℝ)) * (∑ j ∈ Finset.Icc 1 R.lStar, ((j + 1 : ℕ) : ℝ)) =
            (∑ j ∈ Finset.Icc 1 R.lStar, ((j + 1 : ℕ) : ℝ)) / (R.lStar : ℝ) := by
        ring
      rw [h1, havg]
      field_simp
    have hcoeff_nonneg :
        0 ≤ (1 / (R.lStar : ℝ)) * (4 / ((R.basePrime : ℝ) + 5)) := by positivity
    have hterm1 :
        (1 / (R.lStar : ℝ)) * (∑ j ∈ Finset.Icc 1 R.lStar, R.B0 p e u j) *
            (4 / ((R.basePrime : ℝ) + 5)) ≤
          1 - 1 / (e : ℝ) := by
      calc
        (1 / (R.lStar : ℝ)) * (∑ j ∈ Finset.Icc 1 R.lStar, R.B0 p e u j) *
              (4 / ((R.basePrime : ℝ) + 5))
            = ((1 / (R.lStar : ℝ)) * (4 / ((R.basePrime : ℝ) + 5))) *
                ∑ j ∈ Finset.Icc 1 R.lStar, R.B0 p e u j := by ring
        _ ≤ ((1 / (R.lStar : ℝ)) * (4 / ((R.basePrime : ℝ) + 5))) *
                ((∑ j ∈ Finset.Icc 1 R.lStar, ((j + 1 : ℕ) : ℝ)) * (1 - 1 / (e : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_le hcoeff_nonneg
        _ = ((1 / (R.lStar : ℝ)) * (∑ j ∈ Finset.Icc 1 R.lStar, ((j + 1 : ℕ) : ℝ)) *
                (4 / ((R.basePrime : ℝ) + 5))) * (1 - 1 / (e : ℝ)) := by ring
        _ = 1 - 1 / (e : ℝ) := by rw [hprod_avg, one_mul]
    have hle_prod : e ≤ R.baseIndex * R.lFactor e := R.le_baseIndex_mul_lFactor he
    have he_r : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he_pos
    have hprod_r : (e : ℝ) ≤ (R.baseIndex : ℝ) * (R.lFactor e : ℝ) := by exact_mod_cast hle_prod
    have hinv_le : 1 / ((R.baseIndex : ℝ) * (R.lFactor e : ℝ)) ≤ 1 / (e : ℝ) :=
      one_div_le_one_div_of_le he_r hprod_r
    rw [B1_def]
    simp only [↓reduceIte]
    linarith

/-! ### 5. Concrete positive and negative witnesses -/

/-- Explicit ramification dataset for any prime $l \ge 5$ with $e_0 = 1$,
$S_{\mathrm{gen}}^{\mathrm{multi}} = \{1, l\}$, and $S_0 = \emptyset$. -/
@[expose]
def trivialDataset (l : ℕ) (hl : l.Prime) (hl5 : 5 ≤ l) : RamificationDataset where
  basePrime := l
  baseIndex := 1
  genMultIndices := {1, l}
  specialPrimes := ∅
  goodIndices := fun _ ↦ ∅
  multIndices := fun _ ↦ ∅
  basePrime_prime := hl
  five_le_basePrime := hl5
  baseIndex_pos := zero_lt_one
  genMultIndices_nonempty := ⟨1, Finset.mem_insert_self 1 {l}⟩
  genMultIndices_spec := fun m hm ↦ by
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact ⟨1, le_rfl, le_rfl, hl.not_dvd_one, Or.inl rfl⟩
    · rw [Finset.mem_singleton.mp hm]
      exact ⟨1, le_rfl, le_rfl, hl.not_dvd_one, Or.inr (one_mul l).symm⟩
  specialPrimes_prime := fun p hp ↦ (Finset.notMem_empty p hp).elim
  goodIndices_pos := fun p hp ↦ (Finset.notMem_empty p hp).elim
  multIndices_pos := fun p hp ↦ (Finset.notMem_empty p hp).elim

/-- Base prime projection of `trivialDataset`. -/
@[simp]
theorem trivialDataset_basePrime (l : ℕ) (hl : l.Prime) (hl5 : 5 ≤ l) :
    (trivialDataset l hl hl5).basePrime = l := rfl

/-- Base index projection of `trivialDataset`. -/
@[simp]
theorem trivialDataset_baseIndex (l : ℕ) (hl : l.Prime) (hl5 : 5 ≤ l) :
    (trivialDataset l hl hl5).baseIndex = 1 := rfl

/-- Generic multiplicative indices projection of `trivialDataset`. -/
@[simp]
theorem trivialDataset_genMultIndices (l : ℕ) (hl : l.Prime) (hl5 : 5 ≤ l) :
    (trivialDataset l hl hl5).genMultIndices = {1, l} := rfl

/-- Special primes projection of `trivialDataset`. -/
@[simp]
theorem trivialDataset_specialPrimes (l : ℕ) (hl : l.Prime) (hl5 : 5 ≤ l) :
    (trivialDataset l hl hl5).specialPrimes = ∅ := rfl

/-- Positive witness: `Real.log Real.pi < (trivialDataset l hl hl5).logVol` for every prime
$l \ge 5$. -/
theorem log_pi_lt_trivialDataset_logVol (l : ℕ) (hl : l.Prime) (hl5 : 5 ≤ l) :
    Real.log Real.pi < (trivialDataset l hl hl5).logVol :=
  (trivialDataset l hl hl5).log_pi_lt_logVol fun p hp ↦
    (Finset.notMem_empty p hp).elim

/-- Concrete numerical witness at $l = 5$:
`Real.log Real.pi < (trivialDataset 5 Nat.prime_five (by decide)).logVol`. -/
theorem log_pi_lt_trivialDataset_five_logVol :
    Real.log Real.pi < (trivialDataset 5 Nat.prime_five (by decide)).logVol :=
  log_pi_lt_trivialDataset_logVol 5 Nat.prime_five (by decide)

/-- Negative witness: no ramification dataset can have `basePrime = 3`. -/
theorem no_ramificationDataset_basePrime_three :
    ¬ ∃ R : RamificationDataset, R.basePrime = 3 := by
  rintro ⟨R, hR⟩
  have := R.five_le_basePrime
  omega

/-- Negative witness: no ramification dataset can have `baseIndex = 0`. -/
theorem no_ramificationDataset_baseIndex_zero :
    ¬ ∃ R : RamificationDataset, R.baseIndex = 0 := by
  rintro ⟨R, hR⟩
  have := R.baseIndex_pos
  omega

/-- Negative witness: no ramification dataset can have an even `basePrime`. -/
theorem no_ramificationDataset_even_basePrime :
    ¬ ∃ R : RamificationDataset, Even R.basePrime := by
  rintro ⟨R, hEven⟩
  obtain ⟨k, hk⟩ := hEven
  obtain ⟨m, hm⟩ := R.basePrime_odd
  omega

/-- Negative witness: no ramification dataset can have `genMultIndices = ∅`. -/
theorem no_ramificationDataset_genMultIndices_empty :
    ¬ ∃ R : RamificationDataset, R.genMultIndices = ∅ := by
  rintro ⟨R, hEmpty⟩
  obtain ⟨m, hm⟩ := R.genMultIndices_nonempty
  rw [hEmpty] at hm
  exact Finset.notMem_empty m hm

end NumberTheory

end
