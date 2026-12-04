module

public import PaperLib.NumberTheory.Analytic.LargeSieve.Basic
public import PaperLib.NumberTheory.RestrictedDigits.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mod-`q` Missing-Digit Fourier Discrepancy and 1D `L^1` Gallagher–Sobolev Inequality

This module establishes the foundational congruence-to-Fourier reduction, the one-dimensional
`L^1` Gallagher–Sobolev inequality on well-spaced Farey fractions, and the pointwise minor-arc
exponential saving for small coprime moduli underlying Sub-Pillar 3 of J. Maynard (2019), §5,
Proposition 4.1.

## Main Definitions and Results

1. **Missing-Digit Congruence Counts and Exact Mod-`q` Fourier Discrepancy**:
   - `omitsDigitModFinset`, `strictZeroFreeModFinset`, `omitsDigitModError`,
     `strictZeroFreeModError`, `singleDigitSum`, `digitFourierProd`.
   - `omitsDigitModError_le_fourier_sum`, `strictZeroFreeModError_le_fourier_sum`: exact mod-`q`
     Fourier discrepancy upper bounds via finite character orthogonality and digit factorization.
   - `not_coprime_ten_modError_obstruction`, `strictZeroFree_not_coprime_ten_obstruction`:
     sharpness of the coprimality hypothesis `q.Coprime 10` at `q = 10`.
2. **1D `L^1` Gallagher–Sobolev Inequality on Well-Spaced Farey Points**:
   - `l1_gallagher_sobolev`, `l1_gallagher_farey_dyadic`.
3. **Small Coprime Modulus Pointwise Exponential Saving**:
   - `exists_pow_ten_mul_div_distInt_ge`, `seven_add_two_mul_cos_pi_div_twenty_lt`,
     `norm_singleDigitSum_ten_le_cos`, `norm_digitFourierProd_ten_le_geom`,
     `norm_digitFourierProd_ten_le_of_le`.
-/

@[expose] public section

namespace Nat.RestrictedDigits.GallagherCongruence

/-! ### 1. Missing-Digit Congruence Counts and Exact Mod-`q` Fourier Discrepancy -/

/-- Integers `n < b ^ k` omitting digit `d` in base `b` with `n ≡ c [MOD q]`
(`\label{def:rd-gc-omits-mod-finset}`). -/
def omitsDigitModFinset (b d k q c : ℕ) : Finset ℕ :=
  (Finset.range (b ^ k)).filter fun n ↦ Nat.OmitsDigit b d n ∧ n % q = c % q

/-- Definitional equality for `omitsDigitModFinset` (`\label{lem:rd-gc-omits-mod-finset-def}`). -/
theorem omitsDigitModFinset_def (b d k q c : ℕ) :
    omitsDigitModFinset b d k q c =
      (Finset.range (b ^ k)).filter fun n ↦ Nat.OmitsDigit b d n ∧ n % q = c % q := rfl

/-- Membership in `omitsDigitModFinset` (`\label{lem:rd-gc-mem-omits-mod-finset}`). -/
@[scoped simp]
theorem mem_omitsDigitModFinset {b d k q c n : ℕ} :
    n ∈ omitsDigitModFinset b d k q c ↔
      n < b ^ k ∧ Nat.OmitsDigit b d n ∧ n % q = c % q := by
  simp only [omitsDigitModFinset_def, Finset.mem_filter, Finset.mem_range]

/-- Strict `k`-digit integers `b ^ (k - 1) ≤ n < b ^ k` omitting `0` in base `b` with
`n ≡ c [MOD q]` (`\label{def:rd-gc-zero-free-mod-finset}`). -/
def strictZeroFreeModFinset (b k q c : ℕ) : Finset ℕ :=
  (Finset.Ico (b ^ (k - 1)) (b ^ k)).filter fun n ↦ Nat.OmitsDigit b 0 n ∧ n % q = c % q

/-- Definitional equality for `strictZeroFreeModFinset`
(`\label{lem:rd-gc-zero-free-mod-finset-def}`). -/
theorem strictZeroFreeModFinset_def (b k q c : ℕ) :
    strictZeroFreeModFinset b k q c =
      (Finset.Ico (b ^ (k - 1)) (b ^ k)).filter fun n ↦ Nat.OmitsDigit b 0 n ∧ n % q = c % q := rfl

/-- Membership in `strictZeroFreeModFinset` (`\label{lem:rd-gc-mem-zero-free-mod-finset}`). -/
@[scoped simp]
theorem mem_strictZeroFreeModFinset {b k q c n : ℕ} :
    n ∈ strictZeroFreeModFinset b k q c ↔
      (b ^ (k - 1) ≤ n ∧ n < b ^ k) ∧ Nat.OmitsDigit b 0 n ∧ n % q = c % q := by
  simp only [strictZeroFreeModFinset_def, Finset.mem_filter, Finset.mem_Ico]

/-- Congruence discrepancy `|#(omitsDigitModFinset b d k q c) - (b - 1) ^ k / q|` for `1 ≤ d < b`
(`\label{def:rd-gc-omits-mod-error}`). -/
noncomputable def omitsDigitModError (b d k q c : ℕ) : ℝ :=
  if 1 ≤ q then |((omitsDigitModFinset b d k q c).card : ℝ) - ((b - 1 : ℕ) : ℝ) ^ k / (q : ℝ)|
  else 0

/-- Definitional equality for `omitsDigitModError` (`\label{lem:rd-gc-omits-mod-error-def}`). -/
theorem omitsDigitModError_def (b d k q c : ℕ) :
    omitsDigitModError b d k q c =
      if 1 ≤ q then |((omitsDigitModFinset b d k q c).card : ℝ) - ((b - 1 : ℕ) : ℝ) ^ k / (q : ℝ)|
      else 0 := rfl

/-- At `q = 0`, `omitsDigitModError` vanishes (`\label{lem:rd-gc-omits-mod-error-zero}`). -/
@[scoped simp]
theorem omitsDigitModError_zero (b d k c : ℕ) : omitsDigitModError b d k 0 c = 0 := by
  simp [omitsDigitModError_def]

/-- Congruence discrepancy `|#(strictZeroFreeModFinset b k q c) - (b - 1) ^ k / q|` for `d = 0`
(`\label{def:rd-gc-zero-free-mod-error}`). -/
noncomputable def strictZeroFreeModError (b k q c : ℕ) : ℝ :=
  if 1 ≤ q then |((strictZeroFreeModFinset b k q c).card : ℝ) - ((b - 1 : ℕ) : ℝ) ^ k / (q : ℝ)|
  else 0

/-- Definitional equality for `strictZeroFreeModError`
(`\label{lem:rd-gc-zero-free-mod-error-def}`). -/
theorem strictZeroFreeModError_def (b k q c : ℕ) :
    strictZeroFreeModError b k q c =
      if 1 ≤ q then
        |((strictZeroFreeModFinset b k q c).card : ℝ) - ((b - 1 : ℕ) : ℝ) ^ k / (q : ℝ)|
      else 0 := rfl

/-- At `q = 0`, `strictZeroFreeModError` vanishes (`\label{lem:rd-gc-zero-free-mod-error-zero}`). -/
@[scoped simp]
theorem strictZeroFreeModError_zero (b k c : ℕ) : strictZeroFreeModError b k 0 c = 0 := by
  simp [strictZeroFreeModError_def]

/-- Single-digit exponential sum `∑_{r ∈ {0,…,b-1} \ {d}} e(r α)`
(`\label{def:rd-gc-single-digit-sum}`). -/
noncomputable def singleDigitSum (b d : ℕ) (α : ℝ) : ℂ :=
  ∑ r ∈ (Finset.range b).erase d, CircleMethod.stdExp ((r : ℝ) * α)

/-- Definitional equality for `singleDigitSum` (`\label{lem:rd-gc-single-digit-sum-def}`). -/
theorem singleDigitSum_def (b d : ℕ) (α : ℝ) :
    singleDigitSum b d α =
      ∑ r ∈ (Finset.range b).erase d, CircleMethod.stdExp ((r : ℝ) * α) := rfl

/-- Trivial upper bound `‖singleDigitSum b d α‖ ≤ b - 1` for `d < b`
(`\label{lem:rd-gc-norm-single-digit-sum-le}`). -/
theorem norm_singleDigitSum_le {b d : ℕ} (hdb : d < b) (α : ℝ) :
    ‖singleDigitSum b d α‖ ≤ ((b - 1 : ℕ) : ℝ) := by
  have hcard : ((Finset.range b).erase d).card = b - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hdb), Finset.card_range]
  refine (norm_sum_le _ _).trans ?_
  simp only [CircleMethod.norm_stdExp, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, le_rfl]

/-- Missing-digit `k`-fold Fourier product `∏_{j < k} singleDigitSum b d (b ^ j * α)`
(`\label{def:rd-gc-digit-fourier-prod}`). -/
noncomputable def digitFourierProd (b d k : ℕ) (α : ℝ) : ℂ :=
  ∏ j ∈ Finset.range k, singleDigitSum b d ((b : ℝ) ^ j * α)

/-- Definitional equality for `digitFourierProd` (`\label{lem:rd-gc-digit-fourier-prod-def}`). -/
theorem digitFourierProd_def (b d k : ℕ) (α : ℝ) :
    digitFourierProd b d k α = ∏ j ∈ Finset.range k, singleDigitSum b d ((b : ℝ) ^ j * α) := rfl

/-- At `k = 0`, `digitFourierProd b d 0 α = 1` (`\label{lem:rd-gc-digit-fourier-prod-zero}`). -/
@[scoped simp]
theorem digitFourierProd_zero (b d : ℕ) (α : ℝ) : digitFourierProd b d 0 α = 1 := by
  simp only [digitFourierProd_def, Finset.range_zero, Finset.prod_empty]

/-- Periodicity of `digitFourierProd b d k` with period `1`
(`\label{lem:rd-gc-digit-fourier-prod-periodic}`). -/
theorem digitFourierProd_periodic (b d k : ℕ) :
    Function.Periodic (digitFourierProd b d k) 1 := fun α ↦ by
  simp only [digitFourierProd_def, singleDigitSum_def]
  refine Finset.prod_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  have hshift : (r : ℝ) * ((b : ℝ) ^ j * (α + 1)) =
      (r : ℝ) * ((b : ℝ) ^ j * α) + ((r * b ^ j : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hshift, CircleMethod.stdExp_add_intCast]

private lemma contDiff_stdExp_const_mul (c : ℝ) :
    ContDiff ℝ 1 (fun t : ℝ ↦ CircleMethod.stdExp (c * t)) := by
  have heq : (fun t : ℝ ↦ CircleMethod.stdExp (c * t)) =
      fun t : ℝ ↦ Complex.exp ((2 * Real.pi * Complex.I * c) * (t : ℂ)) := by
    ext t
    rw [CircleMethod.stdExp_def]
    push_cast
    ring_nf
  rw [heq]
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

private lemma contDiff_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, ContDiff ℝ 1 (f i)) : ContDiff ℝ 1 (fun t : ℝ ↦ ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ ↦ (1 : ℂ)))
  | insert a s ha ih =>
    simpa only [Finset.prod_insert ha] using (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuous differentiability (`C^1`) of `digitFourierProd b d k` on `ℝ`
(`\label{lem:rd-gc-contdiff-digit-fourier-prod}`). -/
theorem contDiff_digitFourierProd (b d k : ℕ) : ContDiff ℝ 1 (digitFourierProd b d k) := by
  have heq : digitFourierProd b d k = fun t : ℝ ↦ ∏ j ∈ Finset.range k,
      ∑ r ∈ (Finset.range b).erase d, CircleMethod.stdExp (((r : ℝ) * (b : ℝ) ^ j) * t) := by
    ext t
    simp only [digitFourierProd_def, singleDigitSum_def, mul_assoc]
  rw [heq]
  exact contDiff_finset_prod (Finset.range k) _ fun j _ ↦
    ContDiff.sum fun r _ ↦ contDiff_stdExp_const_mul ((r : ℝ) * (b : ℝ) ^ j)

private lemma norm_prod_range_singleDigitSum_le {b d : ℕ} (hdb : d < b) (m : ℕ) (f : ℕ → ℝ) :
    ‖∏ x ∈ Finset.range m, singleDigitSum b d (f x)‖ ≤ ((b - 1 : ℕ) : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, norm_mul, _root_.pow_succ]
    exact mul_le_mul ih (norm_singleDigitSum_le hdb (f m)) (norm_nonneg _)
      (pow_nonneg (Nat.cast_nonneg _) m)

/-- Prefix-suffix product inequality `‖F_k(α)‖ ≤ (b - 1) ^ (k - r) * ‖F_r(α)‖` for `r ≤ k`
(`\label{lem:rd-gc-norm-digit-fourier-prod-split-le}`). -/
theorem norm_digitFourierProd_split_le {b d k r : ℕ} (hdb : d < b) (hrk : r ≤ k) (α : ℝ) :
    ‖digitFourierProd b d k α‖ ≤
      ((b - 1 : ℕ) : ℝ) ^ (k - r) * ‖digitFourierProd b d r α‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hrk
  rw [Nat.add_sub_cancel_left, digitFourierProd_def, Finset.prod_range_add, norm_mul,
    ← digitFourierProd_def, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (norm_prod_range_singleDigitSum_le hdb m fun x ↦ (b : ℝ) ^ (r + x) * α) (norm_nonneg _)

private lemma sum_stdExp_digit_step {b d : ℕ} {S T : Finset ℕ} (hb : 2 ≤ b)
    (hfwd : ∀ m ∈ S, ∀ r ∈ (Finset.range b).erase d, b * m + r ∈ T)
    (hbwd : ∀ n ∈ T, n / b ∈ S ∧ n % b ∈ (Finset.range b).erase d) (α : ℝ) :
    ∑ n ∈ T, CircleMethod.stdExp ((n : ℝ) * α) =
      (∑ m ∈ S, CircleMethod.stdExp ((m : ℝ) * ((b : ℝ) * α))) * singleDigitSum b d α := by
  let R := (Finset.range b).erase d
  have hbij : ∑ p ∈ S ×ˢ R, CircleMethod.stdExp (((b * p.1 + p.2 : ℕ) : ℝ) * α) =
      ∑ n ∈ T, CircleMethod.stdExp ((n : ℝ) * α) := by
    refine Finset.sum_bij (fun p _ ↦ b * p.1 + p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · exact fun p hp ↦ hfwd p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
    · intro p₁ hp₁ p₂ hp₂ heq
      have hr₁ : p₁.2 < b :=
        Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_product.mp hp₁).2)
      have hr₂ : p₂.2 < b :=
        Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_product.mp hp₂).2)
      have hmod : (b * p₁.1 + p₁.2) % b = (b * p₂.1 + p₂.2) % b := congrArg (· % b) heq
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₂] at hmod
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) (by omega)) hmod
    · exact fun n hn ↦ ⟨(n / b, n % b), Finset.mem_product.mpr (hbwd n hn), Nat.div_add_mod n b⟩
  rw [← hbij, Finset.sum_product, singleDigitSum_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← CircleMethod.stdExp_add]
  congr 1
  push_cast
  ring

/-- Exact factorization of the exponential sum over `n < b ^ k` omitting `d` (`1 ≤ d < b`) into
`digitFourierProd b d k α` (`\label{lem:rd-gc-sum-omits-stdexp-eq-prod}`). -/
theorem sum_omitsDigit_stdExp_eq_prod {b d : ℕ} (hb : 2 ≤ b) (hd0 : 1 ≤ d) (hdb : d < b)
    (k : ℕ) (α : ℝ) :
    ∑ n ∈ (Finset.range (b ^ k)).filter (Nat.OmitsDigit b d),
      CircleMethod.stdExp ((n : ℝ) * α) = digitFourierProd b d k α := by
  have hdb_pos : 0 < b - d := Nat.sub_pos_of_lt hdb
  clear hdb_pos
  induction k generalizing α with
  | zero =>
    have hfilter : (Finset.range (b ^ 0)).filter (Nat.OmitsDigit b d) = {0} := by
      ext n
      simp only [pow_zero, Finset.mem_filter, Finset.mem_range, Nat.lt_one_iff,
        Finset.mem_singleton]
      exact ⟨And.left, fun hn ↦ ⟨hn, hn ▸ Nat.omitsDigit_zero b d⟩⟩
    rw [hfilter, Finset.sum_singleton, Nat.cast_zero, zero_mul, CircleMethod.stdExp_zero,
      digitFourierProd_zero]
  | succ k ih =>
    have hstep := sum_stdExp_digit_step (d := d)
      (S := (Finset.range (b ^ k)).filter (Nat.OmitsDigit b d))
      (T := (Finset.range (b ^ (k + 1))).filter (Nat.OmitsDigit b d)) hb
      (fun m hm r hr ↦ by
        obtain ⟨hm_lt, hm_om⟩ := Finset.mem_filter.mp hm
        have hm_b : m + 1 ≤ b ^ k := Finset.mem_range.mp hm_lt
        have hr_lt : r < b := Finset.mem_range.mp (Finset.mem_of_mem_erase hr)
        have h1 : b * m + r < b * (m + 1) := by
          rw [Nat.mul_succ]
          omega
        have hlt_top : b * m + r < b ^ (k + 1) :=
          h1.trans_le ((Nat.mul_le_mul_left b hm_b).trans_eq pow_succ'.symm)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_top,
          (Nat.omitsDigit_mul_add_iff hb hd0 hr_lt).mpr ⟨Finset.ne_of_mem_erase hr, hm_om⟩⟩)
      (fun n hn ↦ by
        obtain ⟨hn_lt, hn_om⟩ := Finset.mem_filter.mp hn
        have hn_b : n < b ^ (k + 1) := Finset.mem_range.mp hn_lt
        have hr_lt : n % b < b := Nat.mod_lt n (by omega)
        obtain ⟨hr_ne, hq_om⟩ :=
          (Nat.omitsDigit_mul_add_iff hb hd0 hr_lt).mp ((Nat.div_add_mod n b).symm ▸ hn_om)
        have hq_lt : n / b < b ^ k := Nat.div_lt_of_lt_mul (by simpa only [pow_succ'] using hn_b)
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, hq_om⟩,
          Finset.mem_erase.mpr ⟨hr_ne, Finset.mem_range.mpr hr_lt⟩⟩) α
    rw [hstep, ih ((b : ℝ) * α), digitFourierProd_def, digitFourierProd_def,
      Finset.prod_range_succ']
    simp only [pow_zero, one_mul, pow_succ, mul_assoc]

private lemma strictZeroFree_Ico_one_eq_erase {b : ℕ} :
    (Finset.Ico 1 b).filter (Nat.OmitsDigit b 0) = (Finset.range b).erase 0 := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase, Finset.mem_range]
  exact ⟨fun ⟨⟨hn1, hnb⟩, _⟩ ↦ ⟨by omega, hnb⟩,
    fun ⟨hne, hnb⟩ ↦ ⟨⟨by omega, hnb⟩, Nat.omitsDigit_of_lt hnb hne⟩⟩

/-- Exact factorization of the exponential sum over `k`-digit zero-free integers in
`[b ^ (k - 1), b ^ k)` into `digitFourierProd b 0 k α`
(`\label{lem:rd-gc-sum-zero-free-stdexp-eq-prod}`). -/
theorem sum_strictZeroFree_stdExp_eq_prod {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) (α : ℝ) :
    ∑ n ∈ (Finset.Ico (b ^ (k - 1)) (b ^ k)).filter (Nat.OmitsDigit b 0),
      CircleMethod.stdExp ((n : ℝ) * α) = digitFourierProd b 0 k α := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m generalizing α with
  | zero =>
    rw [Nat.add_zero, Nat.sub_self, pow_zero, pow_one, strictZeroFree_Ico_one_eq_erase,
      digitFourierProd_def, Finset.range_one, Finset.prod_singleton, pow_zero, one_mul,
      singleDigitSum_def]
  | succ m ih =>
    have hm1 : 1 ≤ 1 + m := Nat.le_add_right 1 m
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega, Nat.add_sub_cancel]
    have hstep := sum_stdExp_digit_step (d := 0)
      (S := (Finset.Ico (b ^ (1 + m - 1)) (b ^ (1 + m))).filter (Nat.OmitsDigit b 0))
      (T := (Finset.Ico (b ^ (1 + m)) (b ^ ((1 + m) + 1))).filter (Nat.OmitsDigit b 0)) hb
      (fun x hx r hr ↦ by
        obtain ⟨hx_Ico, hx_om⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx_lo, hx_hi⟩ := Finset.mem_Ico.mp hx_Ico
        have hr_ne : r ≠ 0 := Finset.ne_of_mem_erase hr
        have hr_lt : r < b := Finset.mem_range.mp (Finset.mem_of_mem_erase hr)
        have hbk : b * b ^ (1 + m - 1) = b ^ (1 + m) := by
          conv_rhs => rw [← Nat.sub_add_cancel hm1]
          rw [pow_succ']
        have hlo : b ^ (1 + m) ≤ b * x + r :=
          hbk.symm.le.trans ((Nat.mul_le_mul_left b hx_lo).trans (Nat.le_add_right _ _))
        have h1 : b * x + r < b * (x + 1) := by
          rw [Nat.mul_succ]
          omega
        have hhi : b * x + r < b ^ ((1 + m) + 1) :=
          h1.trans_le ((Nat.mul_le_mul_left b hx_hi).trans_eq pow_succ'.symm)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩,
          (Nat.omitsDigit_zero_mul_add_iff hb (by omega) hr_lt).mpr hx_om⟩)
      (fun n hn ↦ by
        obtain ⟨hn_Ico, hn_om⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hn_Ico
        have hb_pos : 0 < b := by omega
        have hn_pos : 0 < n := lt_of_lt_of_le (pow_pos hb_pos (1 + m)) hn_lo
        obtain ⟨hr_ne, hq_om⟩ := (Nat.omitsDigit_iff_mod_and_div hb hn_pos).mp hn_om
        have hq_lo : b ^ (1 + m - 1) ≤ n / b := by
          rw [Nat.le_div_iff_mul_le hb_pos]
          have hmul : b ^ (1 + m - 1) * b = b ^ (1 + m) := by
            conv_rhs => rw [← Nat.sub_add_cancel hm1]
            rw [pow_succ]
          omega
        have hq_hi : n / b < b ^ (1 + m) :=
          Nat.div_lt_of_lt_mul (by simpa only [pow_succ'] using hn_hi)
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq_lo, hq_hi⟩, hq_om⟩,
          Finset.mem_erase.mpr ⟨hr_ne, Finset.mem_range.mpr (Nat.mod_lt n hb_pos)⟩⟩) α
    rw [hstep, ih ((b : ℝ) * α) hm1, digitFourierProd_def, digitFourierProd_def,
      Finset.prod_range_succ']
    simp only [pow_zero, one_mul, pow_succ, mul_assoc]

/-- Cardinality `#((Finset.Ico (b ^ (k - 1)) (b ^ k)).filter (Nat.OmitsDigit b 0)) = (b - 1) ^ k`
(`\label{lem:rd-gc-card-zero-free}`). -/
theorem card_strictZeroFree_Ico_pow {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) :
    ((Finset.Ico (b ^ (k - 1)) (b ^ k)).filter (Nat.OmitsDigit b 0)).card = (b - 1) ^ k := by
  have hzero := sum_strictZeroFree_stdExp_eq_prod hb hk 0
  have hR : ((Finset.range b).erase 0).card = b - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
  simp only [mul_zero, CircleMethod.stdExp_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    digitFourierProd_def, singleDigitSum_def, hR, Finset.prod_const, Finset.card_range] at hzero
  exact Nat.cast_injective (R := ℂ) (by simpa only [Nat.cast_pow] using hzero)

private lemma sum_range_stdExp_div_eq_ite {q : ℕ} (hq : 1 ≤ q) (m : ℤ) :
    ∑ u ∈ Finset.range q, CircleMethod.stdExp ((u : ℝ) * ((m : ℝ) / (q : ℝ))) =
      if (q : ℤ) ∣ m then (q : ℂ) else 0 := by
  have hqR_ne : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  simp_rw [fun u : ℕ ↦ CircleMethod.stdExp_nat_mul u ((m : ℝ) / (q : ℝ))]
  split_ifs with hdvd
  · obtain ⟨t, rfl⟩ := hdvd
    have hdiv : (((q : ℤ) * t : ℤ) : ℝ) / (q : ℝ) = (t : ℝ) := by
      push_cast
      exact mul_div_cancel_left₀ (t : ℝ) hqR_ne
    rw [hdiv, CircleMethod.stdExp_intCast]
    simp
  · set ζ : ℂ := CircleMethod.stdExp ((m : ℝ) / (q : ℝ))
    have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      have h4 := CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one ((m : ℝ) / (q : ℝ))
      rw [show CircleMethod.stdExp ((m : ℝ) / (q : ℝ)) = ζ from rfl, h1, sub_self, norm_zero] at h4
      obtain ⟨t, ht⟩ := Real.distInt_eq_zero_iff.mp
        (le_antisymm (by linarith) (Real.distInt_nonneg _))
      have hmul : ((m : ℝ) / (q : ℝ)) * (q : ℝ) = (t : ℝ) * (q : ℝ) := congrArg (· * (q : ℝ)) ht
      rw [div_mul_cancel₀ _ hqR_ne] at hmul
      have hm_eq : (m : ℝ) = (((q : ℤ) * t : ℤ) : ℝ) := by
        push_cast
        linarith
      exact hdvd ⟨t, Int.cast_injective hm_eq⟩
    have hζ_pow : ζ ^ q = 1 := by
      dsimp only [ζ]
      rw [← CircleMethod.stdExp_nat_mul, mul_div_cancel₀ _ hqR_ne, CircleMethod.stdExp_intCast]
    rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]

private lemma nat_mod_eq_iff_int_dvd_sub {q n c : ℕ} :
    n % q = c % q ↔ (q : ℤ) ∣ ((n : ℤ) - (c : ℤ)) := by
  rw [← Nat.ModEq, Nat.modEq_iff_dvd, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast,
    ← Int.natAbs_neg ((c : ℤ) - (n : ℤ)), neg_sub]
  exact Int.ofNat_dvd_left.symm

private lemma finite_set_mod_discrepancy_le_fourier {S : Finset ℕ} {q c : ℕ} (hq : 1 ≤ q) :
    |(((S.filter fun n ↦ n % q = c % q).card : ℝ) - (S.card : ℝ) / (q : ℝ))| ≤
      (1 / (q : ℝ)) * ∑ u ∈ Finset.Ico 1 q,
        ‖∑ n ∈ S, CircleMethod.stdExp ((n : ℝ) * ((u : ℝ) / (q : ℝ)))‖ := by
  have hqC_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcardC : (((S.filter fun n ↦ n % q = c % q).card : ℝ) : ℂ) =
      (1 / (q : ℂ)) * ∑ u ∈ Finset.range q,
        CircleMethod.stdExp (-((c : ℝ) * ((u : ℝ) / (q : ℝ)))) *
          ∑ n ∈ S, CircleMethod.stdExp ((n : ℝ) * ((u : ℝ) / (q : ℝ))) := by
    have hsum_ind : (((S.filter fun n ↦ n % q = c % q).card : ℝ) : ℂ) =
        ∑ n ∈ S, if (q : ℤ) ∣ ((n : ℤ) - (c : ℤ)) then (1 : ℂ) else 0 := by
      simp_rw [← nat_mod_eq_iff_int_dvd_sub, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        mul_one, Complex.ofReal_natCast]
    rw [hsum_ind]
    have horth : ∀ n ∈ S, (if (q : ℤ) ∣ ((n : ℤ) - (c : ℤ)) then (1 : ℂ) else 0) =
        (1 / (q : ℂ)) * ∑ u ∈ Finset.range q,
          CircleMethod.stdExp (-(c : ℝ) * ((u : ℝ) / (q : ℝ)) + (n : ℝ) * ((u : ℝ) / (q : ℝ))) :=
      fun n _ ↦ by
        have heq : ∀ u : ℕ,
            CircleMethod.stdExp (-(c : ℝ) * ((u : ℝ) / (q : ℝ)) + (n : ℝ) * ((u : ℝ) / (q : ℝ))) =
              CircleMethod.stdExp ((u : ℝ) * ((((n : ℤ) - (c : ℤ) : ℤ) : ℝ) / (q : ℝ))) :=
          fun u ↦ by
            congr 1
            push_cast
            ring
        simp_rw [heq, sum_range_stdExp_div_eq_ite hq]
        split_ifs
        · exact (one_div_mul_cancel hqC_ne).symm
        · rw [mul_zero]
    rw [Finset.sum_congr rfl horth, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [← CircleMethod.stdExp_add, neg_mul]
  have hrange_split : Finset.range q = insert 0 (Finset.Ico 1 q) := by
    ext u
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange_split, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 q), mul_add] at hcardC
  have hu0 : (1 / (q : ℂ)) * (CircleMethod.stdExp (-((c : ℝ) * (((0 : ℕ) : ℝ) / (q : ℝ)))) *
        ∑ n ∈ S, CircleMethod.stdExp ((n : ℝ) * (((0 : ℕ) : ℝ) / (q : ℝ)))) =
      ((S.card : ℝ) / (q : ℝ) : ℝ) := by
    simp only [Nat.cast_zero, zero_div, mul_zero, neg_zero, CircleMethod.stdExp_zero, one_mul,
      Finset.sum_const, nsmul_eq_mul, Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  rw [hu0] at hcardC
  have hdiffC : ((((S.filter fun n ↦ n % q = c % q).card : ℝ) - (S.card : ℝ) / (q : ℝ) : ℝ) : ℂ) =
      (1 / (q : ℂ)) * ∑ u ∈ Finset.Ico 1 q,
        CircleMethod.stdExp (-((c : ℝ) * ((u : ℝ) / (q : ℝ)))) *
          ∑ n ∈ S, CircleMethod.stdExp ((n : ℝ) * ((u : ℝ) / (q : ℝ))) := by
    rw [Complex.ofReal_sub, hcardC, add_sub_cancel_left]
  have hnorm := congrArg (‖·‖) hdiffC
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    at hnorm
  rw [hnorm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun u _ ↦ ?_))
  rw [norm_mul, CircleMethod.norm_stdExp, one_mul]

/-- **Exact mod-`q` Fourier discrepancy upper bound** (`1 ≤ d < b`, `1 ≤ q`)
(`\label{thm:rd-gc-omits-fourier-bound}`). -/
theorem omitsDigitModError_le_fourier_sum {b d : ℕ} (hb : 2 ≤ b) (hd0 : 1 ≤ d) (hdb : d < b)
    (k : ℕ) {q : ℕ} (hq : 1 ≤ q) (c : ℕ) :
    omitsDigitModError b d k q c ≤
      (1 / (q : ℝ)) * ∑ u ∈ Finset.Ico 1 q,
        ‖∏ j ∈ Finset.range k, ∑ r ∈ (Finset.range b).erase d,
          CircleMethod.stdExp ((r : ℝ) * ((b : ℝ) ^ j * ((u : ℝ) / (q : ℝ))))‖ := by
  let S := (Finset.range (b ^ k)).filter (Nat.OmitsDigit b d)
  have hfilt : omitsDigitModFinset b d k q c = S.filter fun n ↦ n % q = c % q := by
    ext n
    simp only [S, mem_omitsDigitModFinset, Finset.mem_filter, Finset.mem_range, and_assoc]
  have hcard : (S.card : ℝ) = ((b - 1 : ℕ) : ℝ) ^ k := by
    exact_mod_cast Nat.card_filter_omitsDigit_range_pow hb hd0 hdb k
  simp only [omitsDigitModError_def, hq, ↓reduceIte, hfilt, ← hcard]
  refine (finite_set_mod_discrepancy_le_fourier hq).trans (le_of_eq ?_)
  refine congrArg ((1 / (q : ℝ)) * ·) (Finset.sum_congr rfl fun u _ ↦ ?_)
  rw [sum_omitsDigit_stdExp_eq_prod hb hd0 hdb k ((u : ℝ) / (q : ℝ)), digitFourierProd_def]
  rfl

/-- **Exact mod-`q` Fourier discrepancy upper bound for `d = 0`** (`1 ≤ k`, `1 ≤ q`)
(`\label{thm:rd-gc-zero-free-fourier-bound}`). -/
theorem strictZeroFreeModError_le_fourier_sum {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    {q : ℕ} (hq : 1 ≤ q) (c : ℕ) :
    strictZeroFreeModError b k q c ≤
      (1 / (q : ℝ)) * ∑ u ∈ Finset.Ico 1 q,
        ‖∏ j ∈ Finset.range k, ∑ r ∈ (Finset.range b).erase 0,
          CircleMethod.stdExp ((r : ℝ) * ((b : ℝ) ^ j * ((u : ℝ) / (q : ℝ))))‖ := by
  let Z := (Finset.Ico (b ^ (k - 1)) (b ^ k)).filter (Nat.OmitsDigit b 0)
  have hfilt : strictZeroFreeModFinset b k q c = Z.filter fun n ↦ n % q = c % q := by
    ext n
    simp only [Z, mem_strictZeroFreeModFinset, Finset.mem_filter, Finset.mem_Ico, and_assoc]
  have hcard : (Z.card : ℝ) = ((b - 1 : ℕ) : ℝ) ^ k := by
    exact_mod_cast card_strictZeroFree_Ico_pow hb hk
  simp only [strictZeroFreeModError_def, hq, ↓reduceIte, hfilt, ← hcard]
  refine (finite_set_mod_discrepancy_le_fourier hq).trans (le_of_eq ?_)
  refine congrArg ((1 / (q : ℝ)) * ·) (Finset.sum_congr rfl fun u _ ↦ ?_)
  rw [sum_strictZeroFree_stdExp_eq_prod hb hk ((u : ℝ) / (q : ℝ)), digitFourierProd_def]
  rfl

/-- Sharpness of `q.Coprime 10` for `1 ≤ d < 10`: at `q = 10, c = d`,
`omitsDigitModFinset 10 d k 10 d = ∅` and `omitsDigitModError 10 d k 10 d = 9 ^ k / 10`
(`\label{thm:rd-gc-not-coprime-obstruction}`). -/
theorem not_coprime_ten_modError_obstruction {d : ℕ} (hd0 : 1 ≤ d) (hdb : d < 10) (k : ℕ) :
    ¬ (10 : ℕ).Coprime 10 ∧ omitsDigitModFinset 10 d k 10 d = ∅ ∧
      omitsDigitModError 10 d k 10 d = (9 : ℝ) ^ k / 10 := by
  have hempty : omitsDigitModFinset 10 d k 10 d = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro n hn
    obtain ⟨_, hn_omit, hn_mod⟩ := mem_omitsDigitModFinset.mp hn
    rw [Nat.mod_eq_of_lt hdb] at hn_mod
    exact ((Nat.omitsDigit_iff_mod_and_div (by decide) (by omega)).mp hn_omit).1 hn_mod
  refine ⟨by decide, hempty, ?_⟩
  have h10 : 1 ≤ 10 := by decide
  simp only [omitsDigitModError_def, h10, ↓reduceIte, hempty, Finset.card_empty, Nat.cast_zero,
    zero_sub, abs_neg]
  norm_num
  positivity

/-- Sharpness of `q.Coprime 10` for `d = 0`: at `q = 10, c = 0`,
`strictZeroFreeModFinset 10 k 10 0 = ∅` and `strictZeroFreeModError 10 k 10 0 = 9 ^ k / 10`
(`\label{thm:rd-gc-zero-free-not-coprime-obstruction}`). -/
theorem strictZeroFree_not_coprime_ten_obstruction (k : ℕ) :
    strictZeroFreeModFinset 10 k 10 0 = ∅ ∧
      strictZeroFreeModError 10 k 10 0 = (9 : ℝ) ^ k / 10 := by
  have hempty : strictZeroFreeModFinset 10 k 10 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro n hn
    obtain ⟨⟨hn_lo, _⟩, hn_omit, hn_mod⟩ := mem_strictZeroFreeModFinset.mp hn
    have hpos_pow : 0 < 10 ^ (k - 1) := by positivity
    exact ((Nat.omitsDigit_iff_mod_and_div (by decide)
      (lt_of_lt_of_le hpos_pow hn_lo)).mp hn_omit).1 (by simpa using hn_mod)
  refine ⟨hempty, ?_⟩
  have h10 : 1 ≤ 10 := by decide
  simp only [strictZeroFreeModError_def, h10, ↓reduceIte, hempty, Finset.card_empty, Nat.cast_zero,
    zero_sub, abs_neg]
  norm_num
  positivity

/-! ### 2. 1D `L^1` Gallagher–Sobolev Inequality on Well-Spaced Farey Points -/

private lemma norm_sub_le_integral_norm_deriv {F : ℝ → ℂ} (hF : ContDiff ℝ 1 F)
    {a b : ℝ} (hab : a ≤ b) : ‖F b - F a‖ ≤ ∫ s in a..b, ‖deriv F s‖ := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ (hF.differentiable one_ne_zero s).hasDerivAt)
    ((hF.continuous_deriv le_rfl).intervalIntegrable (μ := MeasureTheory.volume) a b)
  rw [← hftc]
  exact intervalIntegral.norm_integral_le_integral_norm
    (μ := MeasureTheory.volume) (f := deriv F) hab

private lemma local_l1_gallagher_bound {F : ℝ → ℂ} (hF : ContDiff ℝ 1 F)
    {δ : ℝ} (hδ0 : 0 < δ) (x : ℝ) :
    ‖F x‖ ≤ δ⁻¹ * (∫ t in (x - δ / 2)..(x + δ / 2), ‖F t‖) +
      ∫ t in (x - δ / 2)..(x + δ / 2), ‖deriv F t‖ := by
  set h : ℝ := δ / 2
  have hh_pos : 0 < h := half_pos hδ0
  have hnF_c : Continuous fun t ↦ ‖F t‖ := continuous_norm.comp hF.continuous
  have hnF'_c : Continuous fun t ↦ ‖deriv F t‖ :=
    continuous_norm.comp (hF.continuous_deriv le_rfl)
  set D : ℝ := ∫ s in (x - h)..(x + h), ‖deriv F s‖
  have hpt : ∀ y ∈ Set.Icc (x - h) (x + h), ‖F x‖ ≤ ‖F y‖ + D := fun y hy ↦ by
    have hadj_all := intervalIntegral.integral_add_adjacent_intervals
      (hnF'_c.intervalIntegrable (μ := MeasureTheory.volume) (x - h) x)
      (hnF'_c.intervalIntegrable (μ := MeasureTheory.volume) x (x + h))
    rcases le_total y x with hyx | hxy
    · have hn1 : ‖F x‖ ≤ ‖F y‖ + ∫ s in y..x, ‖deriv F s‖ := by
        have htri : ‖F x‖ ≤ ‖F y‖ + ‖F x - F y‖ := by
          simpa only [add_sub_cancel] using norm_add_le (F y) (F x - F y)
        linarith [norm_sub_le_integral_norm_deriv hF hyx]
      have hadj1 := intervalIntegral.integral_add_adjacent_intervals
        (hnF'_c.intervalIntegrable (μ := MeasureTheory.volume) (x - h) y)
        (hnF'_c.intervalIntegrable (μ := MeasureTheory.volume) y x)
      have hnn1 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hy.1
        (fun s _ ↦ norm_nonneg (deriv F s))
      have hnn2 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume)
        (by linarith : x ≤ x + h) (fun s _ ↦ norm_nonneg (deriv F s))
      dsimp only [D]
      linarith
    · have hn1 : ‖F x‖ ≤ ‖F y‖ + ∫ s in x..y, ‖deriv F s‖ := by
        have htri : ‖F x‖ ≤ ‖F y‖ + ‖F y - F x‖ := by
          simpa only [sub_sub_cancel] using norm_sub_le (F y) (F y - F x)
        linarith [norm_sub_le_integral_norm_deriv hF hxy]
      have hadj1 := intervalIntegral.integral_add_adjacent_intervals
        (hnF'_c.intervalIntegrable (μ := MeasureTheory.volume) x y)
        (hnF'_c.intervalIntegrable (μ := MeasureTheory.volume) y (x + h))
      have hnn1 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume)
        (by linarith : x - h ≤ x) (fun s _ ↦ norm_nonneg (deriv F s))
      have hnn2 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hy.2
        (fun s _ ↦ norm_nonneg (deriv F s))
      dsimp only [D]
      linarith
  have hm := intervalIntegral.integral_mono_on (g := fun y ↦ ‖F y‖ + D) (by linarith)
    (intervalIntegrable_const :
      IntervalIntegrable (fun _ ↦ ‖F x‖) MeasureTheory.volume (x - h) (x + h))
    ((hnF_c.intervalIntegrable (x - h) (x + h)).add intervalIntegrable_const) hpt
  have hlen : (x + h) - (x - h) = δ := by
    dsimp only [h]
    ring
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add (hnF_c.intervalIntegrable (x - h) (x + h))
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, hlen] at hm
  have hdiv := (le_div_iff₀' hδ0).mpr hm
  rwa [add_div, mul_div_cancel_left₀ _ hδ0.ne', div_eq_inv_mul] at hdiv

private lemma wrapped_interval_integral_l1 {w : ℝ → ℝ}
    (hw_per : Function.Periodic w 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (α₀ : ℝ) :
    ∫ t in (α₀ - δ / 2)..(α₀ + δ / 2), w t =
      ∫ u in {u : ℝ | u ∈ Set.Ico 0 1 ∧ Real.distInt (u - α₀) < δ / 2}, w u := by
  set h : ℝ := δ / 2
  have hh_pos : 0 < h := half_pos hδ0
  have hh_half : h ≤ 1 / 2 := by
    dsimp only [h]
    linarith
  set D : Set ℝ := {u : ℝ | Real.distInt (u - α₀) < h}
  have hmeas_D : MeasurableSet D :=
    (by fun_prop : Continuous fun u : ℝ ↦ Real.distInt (u - α₀)).measurable measurableSet_Iio
  set psi : ℝ → ℝ := D.indicator w
  have hpsi_per : Function.Periodic psi 1 := fun u ↦ by
    have hd : Real.distInt (u + 1 - α₀) = Real.distInt (u - α₀) := by
      rw [show u + 1 - α₀ = (u - α₀) + 1 by ring, Real.distInt_add_one]
    simp [psi, D, Set.indicator_apply, hd, hw_per u]
  have hpsi_shift : ∫ u in (0 : ℝ)..1, psi u = ∫ u in (α₀ - h)..(α₀ - h + 1), psi u := by
    simpa [zero_add] using hpsi_per.intervalIntegral_add_eq 0 (α₀ - h)
  have hinter : Set.Ioo (α₀ - h) (α₀ - h + 1) ∩ D = Set.Ioo (α₀ - h) (α₀ + h) := by
    ext u
    simp only [D, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq]
    refine ⟨fun ⟨⟨hu1, hu2⟩, hd⟩ ↦ ⟨hu1, ?_⟩, fun ⟨hu1, hu2⟩ ↦ ⟨⟨hu1, by linarith⟩, ?_⟩⟩
    · obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq (u - α₀)
      have habs := abs_lt.mp (hk ▸ hd)
      have hk_le : k ≤ 0 := by
        by_contra! hc
        have hcR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hc
        linarith
      have hk_ge : (0 : ℤ) ≤ k := by
        by_contra! hc
        have hcR : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hc
        linarith
      obtain rfl : k = 0 := by omega
      simp only [Int.cast_zero, sub_zero] at habs
      linarith
    · refine (Real.distInt_le_abs_sub_int (u - α₀) 0).trans_lt ?_
      rw [Int.cast_zero, sub_zero, abs_lt]
      exact ⟨by linarith, by linarith⟩
  calc
    ∫ t in (α₀ - h)..(α₀ + h), w t
      = ∫ u in Set.Ioo (α₀ - h) (α₀ + h), w u := by
          rw [intervalIntegral.integral_of_le (by linarith),
            MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    _ = ∫ u in (α₀ - h)..(α₀ - h + 1), psi u := by
          rw [← hinter, ← MeasureTheory.setIntegral_indicator hmeas_D,
            MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
            ← intervalIntegral.integral_of_le (by linarith)]
    _ = ∫ u in (0 : ℝ)..1, psi u := hpsi_shift.symm
    _ = ∫ u in {u : ℝ | u ∈ Set.Ico 0 1 ∧ Real.distInt (u - α₀) < h}, w u := by
          rw [intervalIntegral.integral_of_le zero_le_one,
            ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc,
            MeasureTheory.setIntegral_indicator hmeas_D]
          rfl

private lemma sum_integral_le_of_wellSpaced {ι : Type*} [Fintype ι] {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {α : ι → ℝ} (hα : LargeSieve.IsWellSpacedModOne δ α)
    {w : ℝ → ℝ} (hw_cont : Continuous w) (hw_nn : ∀ t, 0 ≤ w t) (hw_per : Function.Periodic w 1) :
    ∑ i : ι, ∫ t in (α i - δ / 2)..(α i + δ / 2), w t ≤ ∫ t in (0 : ℝ)..1, w t := by
  set S : ι → Set ℝ := fun i ↦ {u : ℝ | u ∈ Set.Ico 0 1 ∧ Real.distInt (u - α i) < δ / 2}
  have hS_sub : ∀ i, S i ⊆ Set.Ico 0 1 := fun _ _ h ↦ h.1
  have hS_meas : ∀ i, MeasurableSet (S i) := fun i ↦ measurableSet_Ico.inter
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.distInt (u - α i)).measurable measurableSet_Iio)
  have hS_disj : Pairwise (Function.onFun Disjoint S) := fun i j hij ↦
    Set.disjoint_left.mpr fun u hui huj ↦ by
      have hspac := LargeSieve.isWellSpacedModOne_iff.mp hα hij
      have htri : Real.distInt (α i - α j) ≤
          Real.distInt (u - α i) + Real.distInt (u - α j) := by
        rw [← Real.distInt_sub_comm (α i) u]
        exact Real.distInt_sub_le (α i) u (α j)
      linarith [hui.2, huj.2]
  have hw_Ico : MeasureTheory.IntegrableOn w (Set.Ico 0 1) :=
    (hw_cont.continuousOn.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  simp_rw [fun i ↦ wrapped_interval_integral_l1 hw_per hδ0 hδ1 (α i)]
  rw [← MeasureTheory.integral_iUnion_fintype hS_meas hS_disj (fun i ↦ hw_Ico.mono_set (hS_sub i))]
  have hmono := MeasureTheory.setIntegral_mono_set hw_Ico (Filter.Eventually.of_forall hw_nn)
    (Filter.Eventually.of_forall fun _ hu ↦ by
      rcases Set.mem_iUnion.mp hu with ⟨i, hi⟩
      exact hS_sub i hi)
  rwa [MeasureTheory.setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one] at hmono

private lemma deriv_periodic_of_periodic {F : ℝ → ℂ} (hF : ContDiff ℝ 1 F)
    (hper : Function.Periodic F 1) : Function.Periodic (deriv F) 1 := fun t ↦ by
  have hd_comp := HasDerivAt.scomp (h := fun s : ℝ ↦ s + 1) t
    ((hF.differentiable one_ne_zero (t + 1)).hasDerivAt) ((hasDerivAt_id' t).add_const 1)
  rw [one_smul, show (F ∘ fun s : ℝ ↦ s + 1) = F from funext hper] at hd_comp
  exact hd_comp.deriv.symm

/-- **1D `L^1` Gallagher–Sobolev inequality** on `δ`-well-spaced points modulo `1`
(`\label{thm:rd-gc-l1-gallagher-sobolev}`). -/
theorem l1_gallagher_sobolev {ι : Type*} [Fintype ι] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {α : ι → ℝ} (hα : LargeSieve.IsWellSpacedModOne δ α) {F : ℝ → ℂ} (hF : ContDiff ℝ 1 F)
    (hper : Function.Periodic F 1) :
    ∑ i : ι, ‖F (α i)‖ ≤
      δ⁻¹ * (∫ t in (0 : ℝ)..1, ‖F t‖) + ∫ t in (0 : ℝ)..1, ‖deriv F t‖ := by
  have hloc : ∑ i : ι, ‖F (α i)‖ ≤
      δ⁻¹ * (∑ i : ι, ∫ t in (α i - δ / 2)..(α i + δ / 2), ‖F t‖) +
        ∑ i : ι, ∫ t in (α i - δ / 2)..(α i + δ / 2), ‖deriv F t‖ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ local_l1_gallagher_bound hF hδ0 (α i)
  have hper' : Function.Periodic (deriv F) 1 := deriv_periodic_of_periodic hF hper
  have hsum1 := sum_integral_le_of_wellSpaced (w := fun t ↦ ‖F t‖) hδ0 hδ1 hα
    (continuous_norm.comp hF.continuous) (fun _ ↦ norm_nonneg _) (fun t ↦ congrArg (‖·‖) (hper t))
  have hsum2 := sum_integral_le_of_wellSpaced (w := fun t ↦ ‖deriv F t‖) hδ0 hδ1 hα
    (continuous_norm.comp (hF.continuous_deriv le_rfl)) (fun _ ↦ norm_nonneg _)
    (fun t ↦ congrArg (‖·‖) (hper' t))
  linarith [mul_le_mul_of_nonneg_left hsum1 (inv_nonneg.mpr hδ0.le)]

/-- **Dyadic Farey `L^1` Gallagher–Sobolev inequality** for `Q₁ < q₁ ≤ 2 * Q₁` (`1 ≤ Q₁`)
(`\label{thm:rd-gc-l1-gallagher-farey-dyadic}`). -/
theorem l1_gallagher_farey_dyadic {Q₁ : ℕ} (hQ₁ : 1 ≤ Q₁) {F : ℝ → ℂ} (hF : ContDiff ℝ 1 F)
    (hper : Function.Periodic F 1) :
    ∑ q₁ ∈ Finset.Ioc Q₁ (2 * Q₁),
      ∑ u₁ ∈ (Finset.Ico 1 q₁).filter (Nat.Coprime · q₁), ‖F ((u₁ : ℝ) / q₁)‖ ≤
        4 * ((Q₁ : ℝ) ^ 2) * (∫ t in (0 : ℝ)..1, ‖F t‖) + ∫ t in (0 : ℝ)..1, ‖deriv F t‖ := by
  let T : Finset (Σ _q₁ : ℕ, ℕ) :=
    (Finset.Ioc Q₁ (2 * Q₁)).sigma fun q₁ ↦ (Finset.Ico 1 q₁).filter (Nat.Coprime · q₁)
  set δ : ℝ := (4 * ((Q₁ : ℝ) ^ 2))⁻¹
  have hQ₁_pos : (1 : ℝ) ≤ (Q₁ : ℝ) := by exact_mod_cast hQ₁
  have h4Q_ge : (4 : ℝ) ≤ 4 * ((Q₁ : ℝ) ^ 2) := by nlinarith
  let α : {p // p ∈ T} → ℝ := fun p ↦ (p.1.2 : ℝ) / (p.1.1 : ℝ)
  have hwell : LargeSieve.IsWellSpacedModOne δ α := by
    rw [LargeSieve.isWellSpacedModOne_iff]
    intro p p' hne
    obtain ⟨hp_q, hp_u⟩ := Finset.mem_sigma.mp p.2
    obtain ⟨hp'_q, hp'_u⟩ := Finset.mem_sigma.mp p'.2
    obtain ⟨hq_gt, hq_le⟩ := Finset.mem_Ioc.mp hp_q
    obtain ⟨hq'_gt, hq'_le⟩ := Finset.mem_Ioc.mp hp'_q
    obtain ⟨hu_Ico, hcop⟩ := Finset.mem_filter.mp hp_u
    obtain ⟨hu'_Ico, hcop'⟩ := Finset.mem_filter.mp hp'_u
    obtain ⟨hu_lo, hu_hi⟩ := Finset.mem_Ico.mp hu_Ico
    obtain ⟨hu'_lo, hu'_hi⟩ := Finset.mem_Ico.mp hu'_Ico
    have hpair_ne : (p.1.1, p.1.2) ≠ (p'.1.1, p'.1.2) := fun heq ↦ hne <| Subtype.ext <| by
      rcases p with ⟨⟨_, _⟩, _⟩
      rcases p' with ⟨⟨_, _⟩, _⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rfl
    have hspac := CircleMethod.inv_mul_le_distInt_div_sub_div
      (by omega : 1 ≤ p.1.1) (by omega : 1 ≤ p'.1.1) hu_lo hu_hi.le hu'_lo hu'_hi.le
      hcop hcop' hpair_ne
    have h1 : (p.1.1 : ℝ) ≤ 2 * (Q₁ : ℝ) := by exact_mod_cast hq_le
    have h2 : (p'.1.1 : ℝ) ≤ 2 * (Q₁ : ℝ) := by exact_mod_cast hq'_le
    have hprod_le : (p.1.1 : ℝ) * (p'.1.1 : ℝ) ≤ 4 * ((Q₁ : ℝ) ^ 2) := by
      have h1_nn : (0 : ℝ) ≤ p.1.1 := Nat.cast_nonneg _
      nlinarith
    have hprod_pos : (0 : ℝ) < (p.1.1 : ℝ) * (p'.1.1 : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    have hδ_eq : δ = 1 / (4 * ((Q₁ : ℝ) ^ 2)) := by
      dsimp only [δ]
      rw [one_div]
    exact (hδ_eq ▸ one_div_le_one_div_of_le hprod_pos hprod_le).trans hspac
  have hgal := l1_gallagher_sobolev (inv_pos.mpr (by linarith))
    (inv_le_one_of_one_le₀ (by linarith)) hwell hF hper
  rw [show δ⁻¹ = 4 * ((Q₁ : ℝ) ^ 2) from inv_inv _] at hgal
  have hsum_eq : ∑ q₁ ∈ Finset.Ioc Q₁ (2 * Q₁),
      ∑ u₁ ∈ (Finset.Ico 1 q₁).filter (Nat.Coprime · q₁), ‖F ((u₁ : ℝ) / q₁)‖ =
      ∑ p : {x // x ∈ T}, ‖F (α p)‖ := by
    dsimp only [α]
    rw [Finset.sum_coe_sort T (fun p ↦ ‖F ((p.2 : ℝ) / (p.1 : ℝ))‖)]
    exact (Finset.sum_sigma (Finset.Ioc Q₁ (2 * Q₁))
      (fun q₁ ↦ (Finset.Ico 1 q₁).filter (Nat.Coprime · q₁))
      (fun p ↦ ‖F ((p.2 : ℝ) / (p.1 : ℝ))‖)).symm
  rwa [hsum_eq]

/-! ### 3. Small Coprime Modulus Pointwise Exponential Saving -/

private lemma one_div_le_distInt_div_of_lt {q₁ v : ℕ} (hv0 : 1 ≤ v) (hvq : v < q₁) :
    1 / (q₁ : ℝ) ≤ Real.distInt ((v : ℝ) / (q₁ : ℝ)) := by
  have hq_pos : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (by omega)
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((v : ℝ) / (q₁ : ℝ))
  rw [hm]
  set N : ℤ := (v : ℤ) - m * (q₁ : ℤ)
  have hfrac : (v : ℝ) / (q₁ : ℝ) - (m : ℝ) = (N : ℝ) / (q₁ : ℝ) := by
    dsimp only [N]
    have hq_ne : (q₁ : ℝ) ≠ 0 := hq_pos.ne'
    field_simp [hq_ne]
    push_cast
    ring
  rw [hfrac, abs_div, abs_of_pos hq_pos]
  refine div_le_div_of_nonneg_right ?_ hq_pos.le
  have hN_ne : N ≠ 0 := fun hN0 ↦ by
    dsimp only [N] at hN0
    exact Nat.not_dvd_of_pos_of_lt (by omega) hvq (Int.ofNat_dvd.mp ⟨m, by linarith⟩)
  exact_mod_cast Int.one_le_abs hN_ne

private lemma distInt_eq_abs_sub_int_of_lt_half {x : ℝ} {z : ℤ} (hz : |x - (z : ℝ)| < 1 / 2) :
    Real.distInt x = |x - (z : ℝ)| := by
  refine le_antisymm (Real.distInt_le_abs_sub_int x z) ?_
  obtain ⟨w, hw⟩ := Real.exists_int_distInt_eq x
  have hw_le : |x - (w : ℝ)| ≤ 1 / 2 := hw ▸ Real.distInt_le_half x
  have hwz : w = z := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(w : ℝ) - (z : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
    have htri : |(w : ℝ) - (z : ℝ)| ≤ |x - (z : ℝ)| + |x - (w : ℝ)| := by
      rw [show (w : ℝ) - (z : ℝ) = (x - (z : ℝ)) - (x - (w : ℝ)) by ring]
      exact abs_sub _ _
    linarith
  rw [hw, hwz]

private lemma distInt_ten_mul_of_lt {β : ℝ} (hβ : Real.distInt β < 1 / 20) :
    Real.distInt (10 * β) = 10 * Real.distInt β := by
  have h10_abs : |10 * β - ((10 * round β : ℤ) : ℝ)| = 10 * Real.distInt β := by
    rw [Real.distInt_def β]
    have hlin : 10 * β - ((10 * round β : ℤ) : ℝ) = (10 : ℝ) * (β - (round β : ℝ)) := by
      push_cast
      ring
    rw [hlin, abs_mul]
    norm_num
  exact (distInt_eq_abs_sub_int_of_lt_half (by linarith)).trans h10_abs

/-- In every block of `Nat.log 10 q₁ + 2` decimal shifts of `u₁ / q₁` (`2 ≤ q₁`, `1 ≤ u₁ < q₁`),
some index `j₀ < Nat.log 10 q₁ + 2` satisfies `1 / 20 ≤ Real.distInt (10 ^ j₀ * (u₁ / q₁))`
(`\label{lem:rd-gc-exists-pow-ten-distint-ge}`). -/
theorem exists_pow_ten_mul_div_distInt_ge {q₁ u₁ : ℕ} (hq₁ : 2 ≤ q₁) (hu₁_lo : 1 ≤ u₁)
    (hu₁_hi : u₁ < q₁) :
    ∃ j₀ < Nat.log 10 q₁ + 2,
      1 / 20 ≤ Real.distInt ((10 : ℝ) ^ j₀ * ((u₁ : ℝ) / (q₁ : ℝ))) := by
  by_contra! hsmall
  set α₀ : ℝ := (u₁ : ℝ) / (q₁ : ℝ)
  have hscale : ∀ j ≤ Nat.log 10 q₁ + 1,
      Real.distInt ((10 : ℝ) ^ j * α₀) = (10 : ℝ) ^ j * Real.distInt α₀ := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show (10 : ℝ) ^ (j + 1) * α₀ = 10 * ((10 : ℝ) ^ j * α₀) by ring,
        distInt_ten_mul_of_lt (hsmall j (by omega)), ih (by omega)]
      ring
  let j_top : ℕ := Nat.log 10 q₁ + 1
  have hlt20 : Real.distInt ((10 : ℝ) ^ j_top * α₀) < 1 / 20 := hsmall j_top (by omega)
  have hge_inv : 1 / (q₁ : ℝ) ≤ Real.distInt α₀ := one_div_le_distInt_div_of_lt hu₁_lo hu₁_hi
  have hpow_gt : (q₁ : ℝ) < (10 : ℝ) ^ j_top := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 10) q₁
  have hq_pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr (by omega : 0 < q₁)
  have hprod_gt : (1 : ℝ) < (10 : ℝ) ^ j_top * Real.distInt α₀ :=
    (mul_one_div_cancel hq_pos.ne').symm.trans_lt
      ((mul_lt_mul_of_pos_right hpow_gt (one_div_pos.mpr hq_pos)).trans_le
        (mul_le_mul_of_nonneg_left hge_inv (by positivity)))
  rw [hscale j_top le_rfl] at hlt20
  linarith

private lemma norm_one_add_stdExp_eq_two_abs_cos (δ : ℝ) :
    ‖(1 : ℂ) + CircleMethod.stdExp δ‖ = 2 * |Real.cos (Real.pi * δ)| := by
  have he1 : CircleMethod.stdExp (δ / 2) =
      (Real.cos (Real.pi * δ) : ℂ) + (Real.sin (Real.pi * δ) : ℂ) * Complex.I := by
    rw [CircleMethod.stdExp_def]
    have harg : 2 * Real.pi * Complex.I * ((δ / 2 : ℝ) : ℂ) =
        ((Real.pi * δ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have he2 : CircleMethod.stdExp (-(δ / 2)) =
      (Real.cos (Real.pi * δ) : ℂ) - (Real.sin (Real.pi * δ) : ℂ) * Complex.I := by
    rw [CircleMethod.stdExp_def]
    have harg : 2 * Real.pi * Complex.I * ((-(δ / 2) : ℝ) : ℂ) =
        ((-(Real.pi * δ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Complex.ofReal_neg]
    ring
  have hsum : CircleMethod.stdExp (-(δ / 2)) + CircleMethod.stdExp (δ / 2) =
      ((2 * Real.cos (Real.pi * δ) : ℝ) : ℂ) := by
    rw [he1, he2]
    push_cast
    ring
  have hfac : (1 : ℂ) + CircleMethod.stdExp δ =
      CircleMethod.stdExp (δ / 2) * ((2 * Real.cos (Real.pi * δ) : ℝ) : ℂ) := by
    rw [← hsum, mul_add, ← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add,
      show δ / 2 + -(δ / 2) = 0 by ring, show δ / 2 + δ / 2 = δ by ring,
      CircleMethod.stdExp_zero]
  rw [hfac, norm_mul, CircleMethod.norm_stdExp, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]

/-- Explicit numerical enclosure `7 + 2 * cos(π / 20) < 899 / 100`
(`\label{lem:rd-gc-cos-pi-div-twenty-bound}`). -/
theorem seven_add_two_mul_cos_pi_div_twenty_lt :
    7 + 2 * Real.cos (Real.pi / 20) < 899 / 100 := by
  set y : ℝ := Real.pi / 40
  have hy_lo : (3 : ℝ) / 40 < y := by
    dsimp only [y]
    linarith [Real.pi_gt_three]
  have hy_hi : y < 1 / 10 := by
    dsimp only [y]
    linarith [Real.pi_lt_four]
  have hy_pos : 0 < y := by linarith
  have hsin_gt : y - y ^ 3 / 6 < Real.sin y := Real.sin_gt_sub_cube hy_pos
  have hy3_lt : y ^ 3 < (1 / 10 : ℝ) ^ 3 := pow_lt_pow_left₀ hy_hi hy_pos.le (by decide)
  have hsin_lb : (74 : ℝ) / 1000 < Real.sin y := by linarith
  have hcos2 : Real.cos (Real.pi / 20) = 1 - 2 * Real.sin y ^ 2 := by
    have h2y : Real.pi / 20 = 2 * y := by
      dsimp only [y]
      ring
    rw [h2y]
    linarith [Real.cos_two_mul y, Real.sin_sq_add_cos_sq y]
  rw [hcos2]
  nlinarith

/-- Pointwise base-`10` single-digit saving outside the `1 / 20` major arc
(`\label{lem:rd-gc-norm-single-digit-sum-cos-le}`). -/
theorem norm_singleDigitSum_ten_le_cos {d : ℕ} (hd : d < 10) {β : ℝ}
    (hdist : 1 / 20 ≤ Real.distInt β) :
    ‖singleDigitSum 10 d β‖ ≤ 7 + 2 * Real.cos (Real.pi / 20) := by
  set δ : ℝ := β - round β
  have hδ_abs : |δ| = Real.distInt β := (Real.distInt_def β).symm
  have hδ_lo : 1 / 20 ≤ |δ| := hδ_abs.symm ▸ hdist
  have hδ_hi : |δ| ≤ 1 / 2 := hδ_abs.symm ▸ Real.distInt_le_half β
  have hpair_norm : ‖(1 : ℂ) + CircleMethod.stdExp β‖ ≤ 2 * Real.cos (Real.pi / 20) := by
    rw [(CircleMethod.stdExp_sub_intCast β (round β)).symm, norm_one_add_stdExp_eq_two_abs_cos]
    have hcos_abs : Real.cos (Real.pi * δ) = Real.cos (Real.pi * |δ|) := by
      rcases le_or_gt 0 δ with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_neg h0, mul_neg, Real.cos_neg]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hcos_nn : 0 ≤ Real.cos (Real.pi * |δ|) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
    have hcos_le : Real.cos (Real.pi * |δ|) ≤ Real.cos (Real.pi / 20) := by
      refine Real.antitoneOn_cos ⟨by positivity, by linarith⟩ ⟨by positivity, by nlinarith⟩ ?_
      rw [show Real.pi / 20 = Real.pi * (1 / 20) by ring]
      exact mul_le_mul_of_nonneg_left hδ_lo hpi_pos.le
    rw [hcos_abs, abs_of_nonneg hcos_nn]
    linarith
  let a : ℕ := if d < 2 then 2 else 0
  let R := (Finset.range 10).erase d
  have ha_mem : a ∈ R := by
    dsimp only [a, R]
    split_ifs
    · exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by decide)⟩
    · exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by decide)⟩
  have ha1_mem : a + 1 ∈ R.erase a := by
    refine Finset.mem_erase.mpr ⟨by omega, ?_⟩
    dsimp only [a, R]
    split_ifs
    · exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by decide)⟩
    · exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by decide)⟩
  let T := (R.erase a).erase (a + 1)
  have hT_card : T.card = 7 := by
    dsimp only [T, R]
    rw [Finset.card_erase_of_mem ha1_mem, Finset.card_erase_of_mem ha_mem,
      Finset.card_erase_of_mem (Finset.mem_range.mpr hd), Finset.card_range]
  have hsum_split : singleDigitSum 10 d β =
      CircleMethod.stdExp ((a : ℝ) * β) * ((1 : ℂ) + CircleMethod.stdExp β) +
        ∑ r ∈ T, CircleMethod.stdExp ((r : ℝ) * β) := by
    rw [singleDigitSum_def]
    change ∑ r ∈ R, CircleMethod.stdExp ((r : ℝ) * β) = _
    rw [← Finset.insert_erase ha_mem, Finset.sum_insert (Finset.notMem_erase a R),
      ← Finset.insert_erase ha1_mem, Finset.sum_insert (Finset.notMem_erase (a + 1) _),
      mul_add, mul_one, ← CircleMethod.stdExp_add]
    have hadd_arg : (a : ℝ) * β + β = ((a + 1 : ℕ) : ℝ) * β := by
      push_cast
      ring
    rw [hadd_arg]
    dsimp only [T]
    ring
  have hT_norm : ‖∑ r ∈ T, CircleMethod.stdExp ((r : ℝ) * β)‖ ≤ 7 := by
    refine (norm_sum_le _ _).trans ?_
    simp only [CircleMethod.norm_stdExp, Finset.sum_const, nsmul_eq_mul, mul_one, hT_card]
    norm_num
  rw [hsum_split]
  have htri := norm_add_le
    (CircleMethod.stdExp ((a : ℝ) * β) * ((1 : ℂ) + CircleMethod.stdExp β))
    (∑ r ∈ T, CircleMethod.stdExp ((r : ℝ) * β))
  rw [norm_mul, CircleMethod.norm_stdExp, one_mul] at htri
  linarith

private lemma norm_prod_finset_singleDigitSum_le {d : ℕ} (hd : d < 10) {ι : Type*}
    (s : Finset ι) (f : ι → ℝ) :
    ‖∏ i ∈ s, singleDigitSum 10 d (f i)‖ ≤ (9 : ℝ) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, _root_.pow_succ', norm_mul]
    exact mul_le_mul (by simpa using norm_singleDigitSum_le hd (f x)) ih
      (norm_nonneg _) (by positivity)

private lemma norm_block_singleDigitSum_le {d q₁ u₁ : ℕ} (hd : d < 10) (hq₁ : 2 ≤ q₁)
    (hcop10 : q₁.Coprime 10) (hu₁_lo : 1 ≤ u₁) (hu₁_hi : u₁ < q₁) (s : ℕ) :
    ‖∏ j ∈ Finset.range (Nat.log 10 q₁ + 2),
        singleDigitSum 10 d ((10 : ℝ) ^ (s + j) * ((u₁ : ℝ) / (q₁ : ℝ)))‖ ≤
      (899 / 900 : ℝ) * (9 : ℝ) ^ (Nat.log 10 q₁ + 2) := by
  set L : ℕ := Nat.log 10 q₁ + 2
  let v : ℕ := (10 ^ s * u₁) % q₁
  have hv_hi : v < q₁ := Nat.mod_lt _ (by omega)
  have hv_lo : 1 ≤ v := by
    by_contra! hv0
    exact Nat.not_dvd_of_pos_of_lt (by omega) hu₁_hi
      ((hcop10.pow_right s).dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero (by omega)))
  obtain ⟨j₀, hj₀_lt, hj₀_dist⟩ := exists_pow_ten_mul_div_distInt_ge hq₁ hv_lo hv_hi
  have hshift_dist :
      Real.distInt ((10 : ℝ) ^ (s + j₀) * ((u₁ : ℝ) / (q₁ : ℝ))) =
        Real.distInt ((10 : ℝ) ^ j₀ * ((v : ℝ) / (q₁ : ℝ))) := by
    let m_div : ℕ := (10 ^ s * u₁) / q₁
    have hcast : ((10 ^ s * u₁ : ℕ) : ℝ) = (q₁ : ℝ) * (m_div : ℝ) + (v : ℝ) := by
      exact_mod_cast (Nat.div_add_mod (10 ^ s * u₁) q₁).symm
    have hqR_ne : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : (10 : ℝ) ^ s * (10 : ℝ) ^ j₀ * ((u₁ : ℝ) / (q₁ : ℝ)) =
        (10 : ℝ) ^ j₀ * ((((10 ^ s * u₁ : ℕ) : ℝ)) / (q₁ : ℝ)) := by
      push_cast
      ring
    have hdiff : (10 : ℝ) ^ (s + j₀) * ((u₁ : ℝ) / (q₁ : ℝ)) =
        (10 : ℝ) ^ j₀ * ((v : ℝ) / (q₁ : ℝ)) + ((10 ^ j₀ * m_div : ℕ) : ℤ) := by
      rw [pow_add, h1, hcast]
      push_cast
      field_simp [hqR_ne]
      ring
    rw [hdiff, Real.distInt_add_intCast]
  have hj₀_mem : j₀ ∈ Finset.range L := Finset.mem_range.mpr hj₀_lt
  have hj₀_bound :
      ‖singleDigitSum 10 d ((10 : ℝ) ^ (s + j₀) * ((u₁ : ℝ) / (q₁ : ℝ)))‖ ≤ 899 / 100 :=
    (norm_singleDigitSum_ten_le_cos hd (hshift_dist ▸ hj₀_dist)).trans
      seven_add_two_mul_cos_pi_div_twenty_lt.le
  have hrest_card : ((Finset.range L).erase j₀).card = L - 1 := by
    rw [Finset.card_erase_of_mem hj₀_mem, Finset.card_range]
  have hrest_bound :
      ‖∏ j ∈ (Finset.range L).erase j₀,
          singleDigitSum 10 d ((10 : ℝ) ^ (s + j) * ((u₁ : ℝ) / (q₁ : ℝ)))‖ ≤
        (9 : ℝ) ^ (L - 1) := hrest_card ▸ norm_prod_finset_singleDigitSum_le hd _ _
  rw [← Finset.insert_erase hj₀_mem, Finset.prod_insert (Finset.notMem_erase _ _), norm_mul]
  have hL_pos : 1 ≤ L := by
    dsimp only [L]
    omega
  have hpowL : (9 : ℝ) ^ L = 9 * (9 : ℝ) ^ (L - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hL_pos]
    rw [_root_.pow_succ']
  refine (mul_le_mul hj₀_bound hrest_bound (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [hpowL]
  ring

/-- **Pointwise geometric decay across `Nat.log 10 q₁ + 2` blocks** (`2 ≤ q₁`, `q₁.Coprime 10`)
(`\label{thm:rd-gc-small-mod-geom-decay}`). -/
theorem norm_digitFourierProd_ten_le_geom {d q₁ u₁ : ℕ} (hd : d < 10) (hq₁ : 2 ≤ q₁)
    (hcop10 : q₁.Coprime 10) (hu₁_lo : 1 ≤ u₁) (hu₁_hi : u₁ < q₁) (k : ℕ) :
    ‖digitFourierProd 10 d k ((u₁ : ℝ) / (q₁ : ℝ))‖ ≤
      (9 : ℝ) ^ k * (899 / 900 : ℝ) ^ (k / (Nat.log 10 q₁ + 2)) := by
  set L : ℕ := Nat.log 10 q₁ + 2
  have hblocks : ∀ m : ℕ,
      ‖∏ j ∈ Finset.range (m * L),
          singleDigitSum 10 d ((10 : ℝ) ^ j * ((u₁ : ℝ) / (q₁ : ℝ)))‖ ≤
        (9 : ℝ) ^ (m * L) * (899 / 900 : ℝ) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.prod_range_add, norm_mul]
      refine (mul_le_mul ih (norm_block_singleDigitSum_le hd hq₁ hcop10 hu₁_lo hu₁_hi (m * L))
        (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [pow_add, _root_.pow_succ]
      ring
  let m : ℕ := k / L
  let r : ℕ := k % L
  have hk_eq : m * L + r = k := by
    dsimp only [m, r]
    rw [mul_comm]
    exact Nat.div_add_mod k L
  conv_lhs => rw [digitFourierProd_def, ← hk_eq]
  rw [Finset.prod_range_add, norm_mul]
  have hrem : ‖∏ x ∈ Finset.range r,
      singleDigitSum 10 d ((10 : ℝ) ^ (m * L + x) * ((u₁ : ℝ) / (q₁ : ℝ)))‖ ≤ (9 : ℝ) ^ r := by
    simpa using norm_prod_range_singleDigitSum_le hd r
      (fun x ↦ (10 : ℝ) ^ (m * L + x) * ((u₁ : ℝ) / (q₁ : ℝ)))
  refine (mul_le_mul (hblocks m) hrem (norm_nonneg _) (by positivity)).trans_eq ?_
  have halg : ((9 : ℝ) ^ (m * L) * (899 / 900 : ℝ) ^ m) * (9 : ℝ) ^ r =
      (9 : ℝ) ^ (m * L + r) * (899 / 900 : ℝ) ^ m := by
    rw [pow_add]
    ring
  rw [halg]
  exact congrArg (fun n ↦ (9 : ℝ) ^ n * (899 / 900 : ℝ) ^ m) hk_eq

/-- Uniform geometric saving across all coprime moduli `2 ≤ q₁ ≤ Q₀`
(`\label{cor:rd-gc-uniform-small-mod-decay}`). -/
theorem norm_digitFourierProd_ten_le_of_le {d q₁ Q₀ u₁ : ℕ} (hd : d < 10) (hq₁ : 2 ≤ q₁)
    (hqQ₀ : q₁ ≤ Q₀) (hcop10 : q₁.Coprime 10) (hu₁_lo : 1 ≤ u₁) (hu₁_hi : u₁ < q₁) (k : ℕ) :
    ‖digitFourierProd 10 d k ((u₁ : ℝ) / (q₁ : ℝ))‖ ≤
      (9 : ℝ) ^ k * (899 / 900 : ℝ) ^ (k / (Nat.log 10 Q₀ + 2)) := by
  refine (norm_digitFourierProd_ten_le_geom hd hq₁ hcop10 hu₁_lo hu₁_hi k).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hlog_le : Nat.log 10 q₁ + 2 ≤ Nat.log 10 Q₀ + 2 :=
    Nat.add_le_add_right (Nat.log_mono_right hqQ₀) 2
  exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.div_le_div_left hlog_le (by omega))


/-- Global norm bound `‖digitFourierProd b d k α‖ ≤ (b - 1) ^ k` for `d < b`
(`\label{lem:rd-gc-norm-digit-fourier-prod-le}`). -/
theorem norm_digitFourierProd_le {b d : ℕ} (hdb : d < b) (k : ℕ) (α : ℝ) :
    ‖digitFourierProd b d k α‖ ≤ ((b - 1 : ℕ) : ℝ) ^ k := by
  simpa only [Nat.sub_zero, digitFourierProd_zero, norm_one, mul_one] using
    norm_digitFourierProd_split_le hdb (Nat.zero_le k) α

/-- Periodicity of `deriv (digitFourierProd b d k)` with period `1`
(`\label{lem:rd-gc-deriv-digit-fourier-prod-periodic}`). -/
theorem deriv_digitFourierProd_periodic (b d k : ℕ) :
    Function.Periodic (deriv (digitFourierProd b d k)) 1 :=
  deriv_periodic_of_periodic (contDiff_digitFourierProd b d k) (digitFourierProd_periodic b d k)

end Nat.RestrictedDigits.GallagherCongruence
