module

public import PaperLib.NumberTheory.RestrictedDigits.Basic
public import PaperLib.NumberTheory.Analytic.LargeSieve.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Missing-Digit Transfer Operator and Sub-Half Decimal $L^1$ Fourier Bound

Formalizes the missing-digit transfer operator, shifted $L^1$ iteration, continuous $L^1$ and
derivative $L^1$ Fourier bounds, and $\sup_t (\mathcal{T}_{10,d}\mathbf{1})(t) \le 28 < 9\sqrt{10}$
from J. Maynard, *Primes with restricted digits*, Invent. Math. 217 (2019), 127–218 (§§9–10).

## Main declarations

* `Nat.RestrictedDigits.MarkovBound.singleDigitSum`, `digitProductTrig`,
  `sum_filter_omitsDigit_stdExp_eq_digitProductTrig`,
  `sum_filter_omitsDigit_zero_stdExp_eq_sum_digitProductTrig`.
* `Nat.RestrictedDigits.MarkovBound.digitTransferOp`, `digitTransferProfile`,
  `sum_range_norm_sq_singleDigitSum_shift`, `sum_range_pow_norm_digitProductTrig_shift`,
  `integral_norm_digitProductTrig_le`, `integral_norm_deriv_digitProductTrig_le`.
* `Nat.RestrictedDigits.MarkovBound.digitTransferProfile_ten_le_twentyEight`,
  `twentyEight_lt_nine_mul_sqrt_ten`, `decimal_l1_fourier_exponent_lt`,
  `half_lt_maynard_typeI_exponent`, `integral_norm_digitProductTrig_ten_le`,
  `nine_le_digitTransferProfile_ten`.

## Source correspondence

* J. Maynard, *Primes with restricted digits*, Invent. Math. **217** (2019), 127–218, §§9–10;
  companion blueprint subsections on missing-digit trigonometric polynomials, the missing-digit
  transfer operator and $L^1$ moment bounds, and the sub-$9\sqrt{10}$ decimal bound.
-/

@[expose] public section
namespace Nat.RestrictedDigits.MarkovBound

/-! ### 1. Missing-Digit Trigonometric Polynomials and Exponential-Sum Factorization -/

/-- Single-digit sum $g_{b,d}(t) = \sum_{r \in \{0, \dots, b - 1\} \setminus \{d\}} e(r t)$. -/
noncomputable def singleDigitSum (b d : ℕ) (t : ℝ) : ℂ :=
  ∑ r ∈ (Finset.range b).erase d, CircleMethod.stdExp ((r : ℝ) * t)

/-- At frequency $t = 0$, `singleDigitSum b d 0` equals $b - 1$ whenever $d < b$. -/
@[scoped simp]
theorem singleDigitSum_zero_right {b d : ℕ} (hdb : d < b) :
    singleDigitSum b d 0 = ((b - 1 : ℕ) : ℂ) := by
  simp only [singleDigitSum, mul_zero, CircleMethod.stdExp_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one, Finset.card_erase_of_mem (Finset.mem_range.mpr hdb), Finset.card_range]

/-- Unit periodicity $g_{b,d}(t + 1) = g_{b,d}(t)$ of `singleDigitSum`. -/
theorem singleDigitSum_periodic (b d : ℕ) : Function.Periodic (singleDigitSum b d) 1 := fun t ↦
  Finset.sum_congr rfl fun r _ ↦ by
    rw [show (r : ℝ) * (t + 1) = (r : ℝ) * t + (r : ℝ) by ring]
    exact CircleMethod.stdExp_add_intCast ((r : ℝ) * t) (r : ℤ)

private lemma singleDigitSum_add_natCast (b d : ℕ) (t : ℝ) (n : ℕ) :
    singleDigitSum b d (t + (n : ℝ)) = singleDigitSum b d t := by
  simpa using (singleDigitSum_periodic b d).nat_mul n t

/-- Pointwise triangle-inequality bound $\|g_{b,d}(t)\| \le b - 1$ for $d < b$. -/
theorem norm_singleDigitSum_le {b d : ℕ} (hdb : d < b) (t : ℝ) :
    ‖singleDigitSum b d t‖ ≤ ((b - 1 : ℕ) : ℝ) :=
  (norm_sum_le _ _).trans_eq (by simp [Finset.card_erase_of_mem (Finset.mem_range.mpr hdb)])

private lemma contDiff_singleDigitSum (b d : ℕ) : ContDiff ℝ 1 (singleDigitSum b d) := by
  unfold singleDigitSum
  refine ContDiff.sum fun r _ ↦ ?_
  have heq : (fun t : ℝ ↦ CircleMethod.stdExp ((r : ℝ) * t)) =
      fun t : ℝ ↦ Complex.exp ((2 * Real.pi * Complex.I * (r : ℝ)) * (t : ℂ)) := by
    ext t
    rw [CircleMethod.stdExp_def]
    push_cast
    ring_nf
  rw [heq]
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

/-- Product trigonometric polynomial $F_{b,d,k}(t) = \prod_{j=0}^{k-1} g_{b,d}(b^j t)$. -/
noncomputable def digitProductTrig (b d k : ℕ) (t : ℝ) : ℂ :=
  ∏ j ∈ Finset.range k, singleDigitSum b d ((b : ℝ) ^ j * t)

/-- At $k = 0$, the empty product `digitProductTrig b d 0 t` equals $1$. -/
@[scoped simp]
theorem digitProductTrig_zero (b d : ℕ) (t : ℝ) : digitProductTrig b d 0 t = 1 := by
  simp [digitProductTrig]

/-- Bottom-digit multiplicative recursion $F_{b,d,k+1}(t) = g_{b,d}(t)\, F_{b,d,k}(b t)$. -/
@[scoped simp]
theorem digitProductTrig_succ (b d k : ℕ) (t : ℝ) :
    digitProductTrig b d (k + 1) t =
      singleDigitSum b d t * digitProductTrig b d k ((b : ℝ) * t) := by
  unfold digitProductTrig
  rw [Finset.prod_range_succ', pow_zero, one_mul, mul_comm]
  exact congrArg (singleDigitSum b d t * ·)
    (Finset.prod_congr rfl fun j _ ↦ by rw [pow_succ, mul_assoc])

private lemma digitProductTrig_succ_top (b d k : ℕ) (t : ℝ) :
    digitProductTrig b d (k + 1) t =
      digitProductTrig b d k t * singleDigitSum b d ((b : ℝ) ^ k * t) :=
  Finset.prod_range_succ _ k

/-- Unit periodicity $F_{b,d,k}(t + 1) = F_{b,d,k}(t)$ of `digitProductTrig`. -/
theorem digitProductTrig_periodic (b d k : ℕ) : Function.Periodic (digitProductTrig b d k) 1 :=
  fun t ↦ Finset.prod_congr rfl fun j _ ↦ by
    have hshift : (b : ℝ) ^ j * (t + 1) = (b : ℝ) ^ j * t + ((b ^ j : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hshift, singleDigitSum_add_natCast]

/-- Continuous differentiability ($C^1$) of `digitProductTrig b d k` on $\mathbb{R}$. -/
theorem contDiff_digitProductTrig (b d k : ℕ) : ContDiff ℝ 1 (digitProductTrig b d k) := by
  induction k with
  | zero =>
    rw [show digitProductTrig b d 0 = fun _ ↦ (1 : ℂ) from funext (digitProductTrig_zero b d)]
    exact contDiff_const
  | succ k ih =>
    rw [show digitProductTrig b d (k + 1) =
      fun t ↦ singleDigitSum b d t * digitProductTrig b d k ((b : ℝ) * t) from
        funext (digitProductTrig_succ b d k)]
    exact (contDiff_singleDigitSum b d).mul (ih.comp (contDiff_const.mul contDiff_id))

private lemma sum_range_pow_succ_eq {α : Type*} [AddCommMonoid α] {b : ℕ} (hb : 1 ≤ b)
    (k : ℕ) (f : ℕ → α) : ∑ n ∈ Finset.range (b ^ (k + 1)), f n =
      ∑ q ∈ Finset.range (b ^ k), ∑ r ∈ Finset.range b, f (b * q + r) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ ↦ b * p.1 + p.2) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro p hp
    obtain ⟨hq, hr⟩ := Finset.mem_product.mp hp
    refine Finset.mem_range.mpr ?_
    calc
      b * p.1 + p.2 < b * p.1 + b := Nat.add_lt_add_left (Finset.mem_range.mp hr) _
      _ = b * (p.1 + 1) := by ring
      _ ≤ b * b ^ k := Nat.mul_le_mul_left b (Finset.mem_range.mp hq)
      _ = b ^ (k + 1) := Nat.pow_succ'.symm
  · intro p₁ hp₁ p₂ hp₂ heq
    have hr₁ : p₁.2 < b := Finset.mem_range.mp (Finset.mem_product.mp hp₁).2
    have hr₂ : p₂.2 < b := Finset.mem_range.mp (Finset.mem_product.mp hp₂).2
    have hmod : (b * p₁.1 + p₁.2) % b = (b * p₂.1 + p₂.2) % b := congrArg (· % b) heq
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₂] at hmod
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hb (by omega)) hmod
  · intro n hn
    have hq_lt : n / b < b ^ k :=
      Nat.div_lt_of_lt_mul (by simpa only [pow_succ'] using Finset.mem_range.mp hn)
    exact ⟨(n / b, n % b), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hq_lt, Finset.mem_range.mpr (Nat.mod_lt n hb)⟩, Nat.div_add_mod n b⟩

/-- Exact Fourier product identity for $b \ge 2$ and $d \ge 1$: the exponential sum over integers
$n < b^k$ omitting $d$ in base $b$ equals `digitProductTrig b d k t`. -/
theorem sum_filter_omitsDigit_stdExp_eq_digitProductTrig {b d : ℕ}
    (hb : 2 ≤ b) (hd : 1 ≤ d) (k : ℕ) (t : ℝ) :
    ∑ n ∈ (Finset.range (b ^ k)).filter (Nat.OmitsDigit b d),
      CircleMethod.stdExp ((n : ℝ) * t) = digitProductTrig b d k t := by
  induction k generalizing t with
  | zero =>
    have hf : (Finset.range (b ^ 0)).filter (Nat.OmitsDigit b d) = {0} := by
      ext n
      simp only [pow_zero, Finset.mem_filter, Finset.mem_range, Nat.lt_one_iff,
        Finset.mem_singleton]
      exact ⟨And.left, fun hn ↦ ⟨hn, hn ▸ Nat.omitsDigit_zero b d⟩⟩
    rw [hf, Finset.sum_singleton, Nat.cast_zero, zero_mul, CircleMethod.stdExp_zero,
      digitProductTrig_zero]
  | succ k ih =>
    rw [Finset.sum_filter, sum_range_pow_succ_eq (by omega) k]
    have hinner : ∀ q ∈ Finset.range (b ^ k),
        (∑ r ∈ Finset.range b, if Nat.OmitsDigit b d (b * q + r) then
            CircleMethod.stdExp (((b * q + r : ℕ) : ℝ) * t) else 0) =
          if Nat.OmitsDigit b d q then
            CircleMethod.stdExp ((q : ℝ) * ((b : ℝ) * t)) * singleDigitSum b d t else 0 := by
      intro q _
      have hrw : ∀ r ∈ Finset.range b,
          (if Nat.OmitsDigit b d (b * q + r) then
              CircleMethod.stdExp (((b * q + r : ℕ) : ℝ) * t) else 0) =
            if Nat.OmitsDigit b d q then (if r ≠ d then
              CircleMethod.stdExp ((q : ℝ) * ((b : ℝ) * t)) *
                CircleMethod.stdExp ((r : ℝ) * t) else 0) else 0 := by
        intro r hr
        have hiff := Nat.omitsDigit_mul_add_iff (q := q) hb hd (Finset.mem_range.mp hr)
        by_cases hq : Nat.OmitsDigit b d q
        · by_cases hrd : r ≠ d
          · have hexp : CircleMethod.stdExp (((b : ℝ) * (q : ℝ) + (r : ℝ)) * t) =
                CircleMethod.stdExp ((q : ℝ) * ((b : ℝ) * t)) *
                  CircleMethod.stdExp ((r : ℝ) * t) := by
              rw [← CircleMethod.stdExp_add]
              exact congrArg CircleMethod.stdExp (by ring)
            simp [hiff.mpr ⟨hrd, hq⟩, hq, hrd, hexp]
          · simp [show ¬ Nat.OmitsDigit b d (b * q + r) from fun h ↦ hrd (hiff.mp h).1, hq, hrd]
        · simp [show ¬ Nat.OmitsDigit b d (b * q + r) from fun h ↦ hq (hiff.mp h).2, hq]
      rw [Finset.sum_congr rfl hrw]
      split_ifs with hq
      · rw [← Finset.sum_filter, ← Finset.mul_sum, singleDigitSum]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext r
        simp [and_comm]
      · simp
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, ← Finset.sum_mul, ih ((b : ℝ) * t),
      mul_comm, digitProductTrig_succ]

/-- Exact Fourier decomposition for omitting the digit $0$: for $b \ge 2$, the exponential sum over
integers $n < b^k$ omitting $0$ in base $b$ equals $\sum_{j=0}^k F_{b,0,j}(t)$. -/
theorem sum_filter_omitsDigit_zero_stdExp_eq_sum_digitProductTrig {b : ℕ}
    (hb : 2 ≤ b) (k : ℕ) (t : ℝ) :
    ∑ n ∈ (Finset.range (b ^ k)).filter (Nat.OmitsDigit b 0),
      CircleMethod.stdExp ((n : ℝ) * t) = ∑ j ∈ Finset.range (k + 1), digitProductTrig b 0 j t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ b)
  rw [Nat.add_comm 1 m] at hb ⊢
  induction k generalizing t with
  | zero =>
    have hf : (Finset.range ((m + 1) ^ 0)).filter (Nat.OmitsDigit (m + 1) 0) = {0} := by
      ext n
      simp only [pow_zero, Finset.mem_filter, Finset.mem_range, Nat.lt_one_iff,
        Finset.mem_singleton]
      exact ⟨And.left, fun hn ↦ ⟨hn, hn ▸ Nat.omitsDigit_zero (m + 1) 0⟩⟩
    rw [hf, Finset.sum_singleton, Nat.cast_zero, zero_mul, CircleMethod.stdExp_zero,
      Finset.range_one, Finset.sum_singleton, digitProductTrig_zero]
  | succ k ih =>
    rw [Finset.sum_filter, sum_range_pow_succ_eq (by omega) k]
    have hsplit_r : ∀ q ∈ Finset.range ((m + 1) ^ k),
        (∑ r ∈ Finset.range (m + 1), if Nat.OmitsDigit (m + 1) 0 ((m + 1) * q + r) then
            CircleMethod.stdExp ((((m + 1) * q + r : ℕ) : ℝ) * t) else 0) =
          (if q = 0 then (1 : ℂ) else 0) + if Nat.OmitsDigit (m + 1) 0 q then
            CircleMethod.stdExp ((q : ℝ) * (((m + 1 : ℕ) : ℝ) * t)) *
              singleDigitSum (m + 1) 0 t else 0 := by
      intro q _
      rw [Finset.sum_range_succ' _ m, add_comm]
      congr 1
      · rcases eq_or_ne q 0 with rfl | hq0
        · simp
        · simp [Nat.not_omitsDigit_zero_mul_of_pos hb (Nat.pos_of_ne_zero hq0), hq0]
      · have hr_pos : ∀ a ∈ Finset.range m,
            (if Nat.OmitsDigit (m + 1) 0 ((m + 1) * q + (a + 1)) then
                CircleMethod.stdExp ((((m + 1) * q + (a + 1) : ℕ) : ℝ) * t) else 0) =
              if Nat.OmitsDigit (m + 1) 0 q then
                CircleMethod.stdExp ((q : ℝ) * (((m + 1 : ℕ) : ℝ) * t)) *
                  CircleMethod.stdExp (((a + 1 : ℕ) : ℝ) * t) else 0 := by
          intro a ha
          have hiff := Nat.omitsDigit_zero_mul_add_iff (q := q) hb (by omega)
            (Nat.succ_lt_succ (Finset.mem_range.mp ha))
          by_cases hq : Nat.OmitsDigit (m + 1) 0 q
          · simp only [hiff.mpr hq, hq, ↓reduceIte, ← CircleMethod.stdExp_add]
            congr 1
            push_cast
            ring
          · simp [mt hiff.mp hq, hq]
        rw [Finset.sum_congr rfl hr_pos]
        split_ifs with hq
        · rw [← Finset.mul_sum]
          congr 1
          have her := Finset.sum_erase_add (Finset.range (m + 1))
            (fun r : ℕ ↦ CircleMethod.stdExp ((r : ℝ) * t))
            (Finset.mem_range.mpr (Nat.zero_lt_succ m))
          rw [Finset.sum_range_succ' _ m] at her
          rw [singleDigitSum, add_right_cancel her]
        · simp
    have hq0_sum : (∑ q ∈ Finset.range ((m + 1) ^ k), if q = 0 then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_ite_eq']
      simp [pow_pos (Nat.succ_pos m)]
    rw [Finset.sum_congr rfl hsplit_r, Finset.sum_add_distrib, hq0_sum, ← Finset.sum_filter,
      ← Finset.sum_mul, ih (((m + 1 : ℕ) : ℝ) * t),
      Finset.sum_range_succ' (fun j ↦ digitProductTrig (m + 1) 0 j t) (k + 1),
      digitProductTrig_zero, Finset.sum_mul, add_comm (1 : ℂ)]
    refine congrArg (· + (1 : ℂ)) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [mul_comm, digitProductTrig_succ]

/-! ### 2. Missing-Digit Transfer Operator and $L^1$ / Derivative $L^1$ Moment Bounds -/
/-- Missing-digit transfer operator $(\mathcal{T}_{b,d} f)(t) = \sum_{a<b} \|g_{b,d}((t+a)/b)\|
f((t+a)/b)$. -/
noncomputable def digitTransferOp (b d : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ a ∈ Finset.range b, ‖singleDigitSum b d ((t + (a : ℝ)) / (b : ℝ))‖ * f ((t + (a : ℝ)) / (b : ℝ))

/-- One-step transfer profile $(\mathcal{T}_{b,d}\mathbf{1})(t) = \sum_{a<b}
\|g_{b,d}((t+a)/b)\|$. -/
noncomputable def digitTransferProfile (b d : ℕ) (t : ℝ) : ℝ :=
  digitTransferOp b d (fun _ ↦ 1) t

/-- Explicit sum expansion of `digitTransferProfile`. -/
@[scoped simp]
theorem digitTransferProfile_apply (b d : ℕ) (t : ℝ) : digitTransferProfile b d t =
    ∑ a ∈ Finset.range b, ‖singleDigitSum b d ((t + (a : ℝ)) / (b : ℝ))‖ := by
  simp [digitTransferProfile, digitTransferOp]

/-- Positivity-preserving monotonicity of `digitTransferOp b d`. -/
theorem digitTransferOp_mono {b d : ℕ} {f g : ℝ → ℝ} (hfg : ∀ t : ℝ, f t ≤ g t) (t : ℝ) :
    digitTransferOp b d f t ≤ digitTransferOp b d g t :=
  Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left (hfg _) (norm_nonneg _)

private lemma digitTransferOp_const (b d : ℕ) (c t : ℝ) :
    digitTransferOp b d (fun _ ↦ c) t = digitTransferProfile b d t * c := by
  rw [digitTransferOp, digitTransferProfile_apply, Finset.sum_mul]

private lemma star_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    star (∑ i ∈ s, f i) = ∑ i ∈ s, star (f i) := by simp only [Complex.star_def, map_sum]

private lemma sum_range_stdExp_int_div_eq_zero {b : ℕ} (hb : 1 ≤ b) {m : ℤ}
    (hm_ne : m ≠ 0) (hm_lt : |m| < (b : ℤ)) :
    ∑ a ∈ Finset.range b, CircleMethod.stdExp ((m : ℝ) * (a : ℝ) / (b : ℝ)) = 0 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  set z : ℂ := CircleMethod.stdExp ((m : ℝ) / (b : ℝ))
  have hpow : ∀ a : ℕ, CircleMethod.stdExp ((m : ℝ) * (a : ℝ) / (b : ℝ)) = z ^ a := fun a ↦ by
    rw [show (m : ℝ) * (a : ℝ) / (b : ℝ) = (a : ℝ) * ((m : ℝ) / (b : ℝ)) by ring]
    exact CircleMethod.stdExp_nat_mul a ((m : ℝ) / (b : ℝ))
  have hz_ne : z ≠ 1 := by
    intro hz1
    have h4 := CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one ((m : ℝ) / (b : ℝ))
    rw [show CircleMethod.stdExp ((m : ℝ) / (b : ℝ)) = z from rfl, hz1, sub_self, norm_zero] at h4
    obtain ⟨k, hk⟩ :=
      Real.distInt_eq_zero_iff.mp (le_antisymm (by linarith) (Real.distInt_nonneg _))
    have hm_int : m = k * (b : ℤ) := by exact_mod_cast (div_eq_iff hb_pos.ne').mp hk
    have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs fun hk0 ↦ hm_ne (by rw [hm_int, hk0, zero_mul])
    have hge : (b : ℤ) ≤ |m| := by
      rw [hm_int, abs_mul, abs_of_nonneg (Int.natCast_nonneg b)]
      nlinarith
    omega
  have hzb : z ^ b = 1 := by
    dsimp only [z]
    rw [← CircleMethod.stdExp_nat_mul, mul_div_cancel₀ _ hb_pos.ne', CircleMethod.stdExp_intCast]
  simp_rw [hpow]
  rw [geom_sum_eq hz_ne, hzb, sub_self, zero_div]

/-- Discrete Parseval identity $\sum_{a<b} \|g_{b,d}((t + a)/b)\|^2 = b(b - 1)$ for $d < b$. -/
theorem sum_range_norm_sq_singleDigitSum_shift {b d : ℕ} (hb : 1 ≤ b) (hdb : d < b) (t : ℝ) :
    ∑ a ∈ Finset.range b, ‖singleDigitSum b d ((t + (a : ℝ)) / (b : ℝ))‖ ^ 2 =
      (b : ℝ) * ((b - 1 : ℕ) : ℝ) := by
  let S := (Finset.range b).erase d
  have hnorm_re : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.star_def]
    simp
  simp_rw [hnorm_re]
  have hre_sum : ∑ a ∈ Finset.range b, (singleDigitSum b d ((t + (a : ℝ)) / (b : ℝ)) *
        star (singleDigitSum b d ((t + (a : ℝ)) / (b : ℝ)))).re =
      (∑ a ∈ Finset.range b, singleDigitSum b d ((t + (a : ℝ)) / (b : ℝ)) *
        star (singleDigitSum b d ((t + (a : ℝ)) / (b : ℝ)))).re := by simp
  rw [hre_sum]
  have hexpand : ∀ a : ℕ, singleDigitSum b d ((t + (a : ℝ)) / (b : ℝ)) *
        star (singleDigitSum b d ((t + (a : ℝ)) / (b : ℝ))) =
      ∑ r₁ ∈ S, ∑ r₂ ∈ S, CircleMethod.stdExp ((((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℝ) * t / (b : ℝ)) *
        CircleMethod.stdExp ((((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℝ) * (a : ℝ) / (b : ℝ)) := fun a ↦ by
    dsimp only [singleDigitSum]
    rw [star_finset_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ ↦ (Finset.mul_sum _ _ _).trans
      (Finset.sum_congr rfl fun r₂ _ ↦ ?_)
    rw [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add]
    congr 1
    push_cast
    ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hswap : ∑ r₁ ∈ S, ∑ a ∈ Finset.range b, ∑ r₂ ∈ S,
        CircleMethod.stdExp ((((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℝ) * t / (b : ℝ)) *
          CircleMethod.stdExp ((((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℝ) * (a : ℝ) / (b : ℝ)) =
      ∑ r₁ ∈ S, ∑ r₂ ∈ S, CircleMethod.stdExp ((((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℝ) * t / (b : ℝ)) *
        ∑ a ∈ Finset.range b,
          CircleMethod.stdExp ((((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℝ) * (a : ℝ) / (b : ℝ)) :=
    Finset.sum_congr rfl fun _ _ ↦
      (Finset.sum_comm).trans (Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm)
  rw [hswap]
  have hinner : ∀ r₁ ∈ S, ∀ r₂ ∈ S,
      CircleMethod.stdExp ((((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℝ) * t / (b : ℝ)) *
        (∑ a ∈ Finset.range b,
          CircleMethod.stdExp ((((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℝ) * (a : ℝ) / (b : ℝ))) =
        if r₂ = r₁ then (b : ℂ) else 0 := by
    intro r₁ hr₁ r₂ hr₂
    rcases eq_or_ne r₂ r₁ with rfl | hne
    · simp
    · simp only [hne, ↓reduceIte]
      have hr₁_lt : r₁ < b := Finset.mem_range.mp (Finset.mem_of_mem_erase hr₁)
      have hr₂_lt : r₂ < b := Finset.mem_range.mp (Finset.mem_of_mem_erase hr₂)
      have hlt : |(r₁ : ℤ) - (r₂ : ℤ)| < (b : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
      rw [sum_range_stdExp_int_div_eq_zero hb (by omega) hlt, mul_zero]
  have h1 : ∀ r₁ ∈ S, ∑ r₂ ∈ S,
      CircleMethod.stdExp ((((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℝ) * t / (b : ℝ)) *
        (∑ a ∈ Finset.range b,
          CircleMethod.stdExp ((((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℝ) * (a : ℝ) / (b : ℝ))) =
      (b : ℂ) := fun r₁ hr₁ ↦ by
    rw [Finset.sum_congr rfl (hinner r₁ hr₁), Finset.sum_ite_eq' S r₁]
    simp [hr₁]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  dsimp only [S]
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hdb), Finset.card_range]
  simp [mul_comm]

/-- Exact $k$-fold discrete shifted $L^1$ transfer identity:
$\sum_{a=0}^{b^k - 1} \|F_{b,d,k}(\beta + a / b^k)\| = (\mathcal{T}_{b,d}^k \mathbf{1})(b^k \beta)$.
-/
theorem sum_range_pow_norm_digitProductTrig_shift {b : ℕ} (hb : 1 ≤ b) (d k : ℕ) (β : ℝ) :
    ∑ a ∈ Finset.range (b ^ k), ‖digitProductTrig b d k (β + (a : ℝ) / ((b : ℝ) ^ k))‖ =
      ((digitTransferOp b d)^[k] (fun _ ↦ 1)) ((b : ℝ) ^ k * β) := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction k generalizing β with
  | zero => simp
  | succ k ih =>
    rw [sum_range_pow_succ_eq hb k, Finset.sum_comm, Function.iterate_succ_apply', digitTransferOp]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    let β_r : ℝ := β + (r : ℝ) / ((b : ℝ) ^ (k + 1))
    have harg : ((b : ℝ) ^ (k + 1) * β + (r : ℝ)) / (b : ℝ) = (b : ℝ) ^ k * β_r := by
      dsimp only [β_r]
      rw [pow_add, pow_one]
      field_simp [hb_ne]
    rw [harg, ← ih β_r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hu_eq : β + ((b * q + r : ℕ) : ℝ) / ((b : ℝ) ^ (k + 1)) =
        β_r + (q : ℝ) / ((b : ℝ) ^ k) := by
      dsimp only [β_r]
      rw [pow_add, pow_one]
      field_simp [hb_ne]
      push_cast
      ring
    have htop_shift : (b : ℝ) ^ k * (β_r + (q : ℝ) / ((b : ℝ) ^ k)) =
        (b : ℝ) ^ k * β_r + (q : ℝ) := by
      rw [mul_add, mul_div_cancel₀ _ (pow_ne_zero k hb_ne)]
    rw [hu_eq, digitProductTrig_succ_top, norm_mul, htop_shift, singleDigitSum_add_natCast,
      mul_comm]

private lemma iterate_digitTransferOp_le_pow {b d : ℕ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ t : ℝ, digitTransferProfile b d t ≤ M) (k : ℕ) (t : ℝ) :
    ((digitTransferOp b d)^[k] (fun _ ↦ 1)) t ≤ M ^ k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc
      digitTransferOp b d ((digitTransferOp b d)^[k] (fun _ ↦ 1)) t
        ≤ digitTransferOp b d (fun _ ↦ M ^ k) t := digitTransferOp_mono (ih ·) t
      _ = digitTransferProfile b d t * M ^ k := digitTransferOp_const b d (M ^ k) t
      _ ≤ M * M ^ k := mul_le_mul_of_nonneg_right (hM t) (pow_nonneg hM0 k)
      _ = M ^ (k + 1) := by ring

/-- Submultiplicative discrete shifted $L^1$ bound $\sum_{a<b^k} \|F_{b,d,k}(\beta + a/b^k)\| \le
M^k$. -/
theorem sum_range_pow_norm_digitProductTrig_le_pow {b d : ℕ} {M : ℝ}
    (hb : 1 ≤ b) (hM0 : 0 ≤ M) (hM : ∀ t : ℝ, digitTransferProfile b d t ≤ M) (k : ℕ) (β : ℝ) :
    ∑ a ∈ Finset.range (b ^ k), ‖digitProductTrig b d k (β + (a : ℝ) / ((b : ℝ) ^ k))‖ ≤ M ^ k := by
  rw [sum_range_pow_norm_digitProductTrig_shift hb d k β]
  exact iterate_digitTransferOp_le_pow hM0 hM k ((b : ℝ) ^ k * β)

private lemma continuous_sum_range (n : ℕ) (f : ℕ → ℝ → ℝ) (hf : ∀ a < n, Continuous (f a)) :
    Continuous (fun u ↦ ∑ a ∈ Finset.range n, f a u) := by
  induction n with
  | zero => simpa using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
  | succ n ih =>
    rw [show (fun u ↦ ∑ a ∈ Finset.range (n + 1), f a u) =
      fun u ↦ (∑ a ∈ Finset.range n, f a u) + f n u from
        funext fun u ↦ Finset.sum_range_succ (fun a ↦ f a u) n]
    exact (ih fun a ha ↦ hf a (Nat.lt_succ_of_lt ha)).add (hf n (Nat.lt_succ_self n))

private lemma intervalIntegral_finset_range_sum (n : ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ a < n, Continuous (f a)) :
    ∫ u in (0 : ℝ)..1, (∑ a ∈ Finset.range n, f a u) =
      ∑ a ∈ Finset.range n, ∫ u in (0 : ℝ)..1, f a u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcs := continuous_sum_range n f fun a ha ↦ hf a (Nat.lt_succ_of_lt ha)
    have hcn : Continuous (f n) := hf n (Nat.lt_succ_self n)
    rw [show (fun u ↦ ∑ a ∈ Finset.range (n + 1), f a u) =
      fun u ↦ (∑ a ∈ Finset.range n, f a u) + f n u from
        funext fun u ↦ Finset.sum_range_succ (fun a ↦ f a u) n,
      intervalIntegral.integral_add (hcs.intervalIntegrable _ _) (hcn.intervalIntegrable _ _),
      ih (fun a ha ↦ hf a (Nat.lt_succ_of_lt ha)), Finset.sum_range_succ]

private lemma integral_mul_comp_mul_periodic {b : ℕ} (hb : 1 ≤ b) {h Φ : ℝ → ℝ}
    (hh : Continuous h) (hΦ : Continuous Φ) (hΦ_per : Function.Periodic Φ 1) :
    ∫ t in (0 : ℝ)..1, h t * Φ ((b : ℝ) * t) = (b : ℝ)⁻¹ * ∫ u in (0 : ℝ)..1,
      (∑ a ∈ Finset.range b, h ((u + (a : ℝ)) / (b : ℝ))) * Φ u := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let f : ℝ → ℝ := fun t ↦ h t * Φ ((b : ℝ) * t)
  have hf_cont : Continuous f := hh.mul (hΦ.comp (continuous_const.mul continuous_id))
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (f := f) (μ := MeasureTheory.volume) (a := fun k : ℕ ↦ (k : ℝ) / (b : ℝ)) (n := b)
    (fun k _ ↦ hf_cont.intervalIntegrable _ _)
  rw [Nat.cast_zero, zero_div, div_self hb_ne] at hadj
  rw [← hadj]
  have hpiece : ∀ a ∈ Finset.range b,
      ∫ t in ((a : ℝ) / (b : ℝ))..(((a + 1 : ℕ) : ℝ) / (b : ℝ)), f t =
        (b : ℝ)⁻¹ * ∫ u in (0 : ℝ)..1, h ((u + (a : ℝ)) / (b : ℝ)) * Φ u := by
    intro a _
    have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      (c := (b : ℝ)⁻¹) f (inv_ne_zero hb_ne) ((a : ℝ) / (b : ℝ))
    rw [inv_inv, mul_zero, zero_add, mul_one,
      show (b : ℝ)⁻¹ + (a : ℝ) / (b : ℝ) = ((a + 1 : ℕ) : ℝ) / (b : ℝ) by
        push_cast
        field_simp [hb_ne]
        ring, smul_eq_mul] at hsub
    have hbody : (fun u : ℝ ↦ f ((b : ℝ)⁻¹ * u + (a : ℝ) / (b : ℝ))) =
        fun u : ℝ ↦ h ((u + (a : ℝ)) / (b : ℝ)) * Φ u := by
      ext u
      dsimp only [f]
      have hper_a : Φ (u + (a : ℝ)) = Φ u := by simpa using (hΦ_per.nat_mul a) u
      rw [show (b : ℝ)⁻¹ * u + (a : ℝ) / (b : ℝ) = (u + (a : ℝ)) / (b : ℝ) by field_simp [hb_ne],
        mul_div_cancel₀ _ hb_ne, hper_a]
    rw [hbody] at hsub
    have hmul := congrArg ((b : ℝ)⁻¹ * ·) hsub.symm
    rwa [inv_mul_cancel_left₀ hb_ne] at hmul
  rw [Finset.sum_congr rfl hpiece, ← Finset.mul_sum]
  congr 1
  rw [← intervalIntegral_finset_range_sum b (fun a u ↦ h ((u + (a : ℝ)) / (b : ℝ)) * Φ u)
    (fun a _ ↦ (hh.comp ((continuous_id.add continuous_const).div_const (b : ℝ))).mul hΦ)]
  exact congrArg (fun g : ℝ → ℝ ↦ ∫ u in (0 : ℝ)..1, g u)
    (funext fun u ↦ (Finset.sum_mul (Finset.range b)
      (fun a ↦ h ((u + (a : ℝ)) / (b : ℝ))) (Φ u)).symm)

/-- Continuous $L^1$ Fourier moment bound: for $b \ge 2$ and $\mathcal{T}_{b,d}\mathbf{1} \le M$
with $M \ge 0$, $\int_0^1 \|F_{b,d,k}(t)\|\,dt \le (M / b)^k$. -/
theorem integral_norm_digitProductTrig_le {b d : ℕ} {M : ℝ}
    (hb : 2 ≤ b) (hM0 : 0 ≤ M) (hM : ∀ t : ℝ, digitTransferProfile b d t ≤ M) (k : ℕ) :
    ∫ t in (0 : ℝ)..1, ‖digitProductTrig b d k t‖ ≤ (M / (b : ℝ)) ^ k := by
  have hb1 : 1 ≤ b := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  induction k with
  | zero => simp
  | succ k ih =>
    have hg_cont : Continuous (fun t : ℝ ↦ ‖singleDigitSum b d t‖) :=
      continuous_norm.comp (contDiff_singleDigitSum b d).continuous
    have hF_cont : Continuous (fun u : ℝ ↦ ‖digitProductTrig b d k u‖) :=
      continuous_norm.comp (contDiff_digitProductTrig b d k).continuous
    have hF_per : Function.Periodic (fun u : ℝ ↦ ‖digitProductTrig b d k u‖) 1 :=
      fun u ↦ by simp [digitProductTrig_periodic b d k u]
    rw [show (fun t : ℝ ↦ ‖digitProductTrig b d (k + 1) t‖) =
      fun t : ℝ ↦ ‖singleDigitSum b d t‖ * ‖digitProductTrig b d k ((b : ℝ) * t)‖ from
        funext fun t ↦ by rw [digitProductTrig_succ, norm_mul],
      integral_mul_comp_mul_periodic hb1 hg_cont hF_cont hF_per]
    have hprof : (fun u : ℝ ↦
          (∑ a ∈ Finset.range b, ‖singleDigitSum b d ((u + (a : ℝ)) / (b : ℝ))‖) *
            ‖digitProductTrig b d k u‖) =
        fun u : ℝ ↦ digitTransferProfile b d u * ‖digitProductTrig b d k u‖ :=
      funext fun u ↦ by rw [digitTransferProfile_apply]
    have hprof_cont : Continuous (fun u : ℝ ↦
        digitTransferProfile b d u * ‖digitProductTrig b d k u‖) := by
      rw [← hprof]
      refine (continuous_sum_range b _ fun a _ ↦ ?_).mul hF_cont
      exact hg_cont.comp ((continuous_id.add continuous_const).div_const (b : ℝ))
    rw [hprof]
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      (hprof_cont.intervalIntegrable _ _) ((hF_cont.const_mul M).intervalIntegrable _ _)
      fun u _ ↦ mul_le_mul_of_nonneg_right (hM u) (norm_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hmono
    calc
      (b : ℝ)⁻¹ * ∫ u in (0 : ℝ)..1, digitTransferProfile b d u * ‖digitProductTrig b d k u‖
        ≤ (b : ℝ)⁻¹ * (M * ∫ u in (0 : ℝ)..1, ‖digitProductTrig b d k u‖) :=
          mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hb_pos.le)
      _ = (M / (b : ℝ)) * ∫ u in (0 : ℝ)..1, ‖digitProductTrig b d k u‖ := by ring
      _ ≤ (M / (b : ℝ)) * (M / (b : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_left ih (div_nonneg hM0 hb_pos.le)
      _ = (M / (b : ℝ)) ^ (k + 1) := by ring

private lemma norm_deriv_singleDigitSum_le {b d : ℕ} (hdb : d < b) (t : ℝ) :
    ‖deriv (singleDigitSum b d) t‖ ≤ 2 * Real.pi * ((b : ℝ) ^ 2) := by
  have hd_sum : HasDerivAt (singleDigitSum b d) (∑ r ∈ (Finset.range b).erase d,
      (r : ℝ) • (2 * Real.pi * Complex.I * CircleMethod.stdExp ((r : ℝ) * t))) t := by
    unfold singleDigitSum
    exact HasDerivAt.fun_sum fun r _ ↦ (CircleMethod.hasDerivAt_stdExp ((r : ℝ) * t)).scomp t
      (by simpa using (hasDerivAt_id t).const_mul (r : ℝ))
  rw [hd_sum.deriv]
  calc
    ‖∑ r ∈ (Finset.range b).erase d,
        (r : ℝ) • (2 * Real.pi * Complex.I * CircleMethod.stdExp ((r : ℝ) * t))‖
      ≤ ∑ _r ∈ (Finset.range b).erase d, 2 * Real.pi * (b : ℝ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
        have hr_le : (r : ℝ) ≤ (b : ℝ) := by
          exact_mod_cast (Finset.mem_range.mp (Finset.mem_of_mem_erase hr)).le
        have hnorm_fac : ‖(2 : ℂ) * (Real.pi : ℂ) * Complex.I *
            CircleMethod.stdExp ((r : ℝ) * t)‖ = 2 * Real.pi := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, CircleMethod.norm_stdExp]
          ring
        rw [norm_smul, Real.norm_natCast, hnorm_fac]
        nlinarith [Real.pi_pos]
    _ = (((b - 1 : ℕ) : ℝ) * (2 * Real.pi * (b : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_range.mpr hdb),
          Finset.card_range]
    _ ≤ (b : ℝ) * (2 * Real.pi * (b : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le b 1) (by positivity)
    _ = 2 * Real.pi * ((b : ℝ) ^ 2) := by ring

private lemma deriv_periodic_of_periodic {F : ℝ → ℂ} (hF : Differentiable ℝ F)
    (hper : Function.Periodic F 1) : Function.Periodic (deriv F) 1 := fun u ↦ by
  have hd : HasDerivAt (fun x : ℝ ↦ F (x + 1)) (deriv F (u + 1)) u :=
    (hF (u + 1)).hasDerivAt.comp_add_const u 1
  rw [show (fun x : ℝ ↦ F (x + 1)) = F from funext hper] at hd
  exact hd.deriv.symm

/-- Derivative $L^1$ moment bound $\int_0^1 \|F_{b,d,k}'(t)\|\,dt \le 4\pi b^2 M^k$ ($b \le M$). -/
theorem integral_norm_deriv_digitProductTrig_le {b d : ℕ} {M : ℝ} (hb : 2 ≤ b) (hdb : d < b)
    (hM1 : (b : ℝ) ≤ M) (hM : ∀ t : ℝ, digitTransferProfile b d t ≤ M) (k : ℕ) :
    ∫ t in (0 : ℝ)..1, ‖deriv (digitProductTrig b d k) t‖ ≤
      4 * Real.pi * ((b : ℝ) ^ 2) * M ^ k := by
  have hb1 : 1 ≤ b := by omega
  have hb_ge2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hM0 : 0 ≤ M := by linarith
  suffices hstrong : ∀ m : ℕ, ∫ t in (0 : ℝ)..1, ‖deriv (digitProductTrig b d m) t‖ ≤
      4 * Real.pi * ((b : ℝ) ^ 2) * (M ^ m - (M / (b : ℝ)) ^ m) by
    have hnn : 0 ≤ 4 * Real.pi * ((b : ℝ) ^ 2) * (M / (b : ℝ)) ^ k :=
      mul_nonneg (by positivity) (pow_nonneg (div_nonneg hM0 hb_pos.le) k)
    linarith [hstrong k]
  intro m
  induction m with
  | zero =>
    rw [show digitProductTrig b d 0 = fun _ ↦ (1 : ℂ) from funext (digitProductTrig_zero b d)]
    simp
  | succ m ih =>
    let g := singleDigitSum b d
    let F := digitProductTrig b d m
    have hg_cd : ContDiff ℝ 1 g := contDiff_singleDigitSum b d
    have hF_cd : ContDiff ℝ 1 F := contDiff_digitProductTrig b d m
    have hg_diff : Differentiable ℝ g := hg_cd.differentiable one_ne_zero
    have hF_diff : Differentiable ℝ F := hF_cd.differentiable one_ne_zero
    have hpt : ∀ t : ℝ, ‖deriv (digitProductTrig b d (m + 1)) t‖ ≤
        (2 * Real.pi * ((b : ℝ) ^ 2)) * ‖F ((b : ℝ) * t)‖ +
          (b : ℝ) * (‖g t‖ * ‖deriv F ((b : ℝ) * t)‖) := fun t ↦ by
      have hdF_comp : HasDerivAt (fun s : ℝ ↦ F ((b : ℝ) * s))
          ((b : ℝ) • deriv F ((b : ℝ) * t)) t :=
        (hF_diff ((b : ℝ) * t)).hasDerivAt.scomp t
          (by simpa using (hasDerivAt_id t).const_mul (b : ℝ))
      have hd_prod : HasDerivAt (digitProductTrig b d (m + 1))
          (deriv g t * F ((b : ℝ) * t) + g t * ((b : ℝ) • deriv F ((b : ℝ) * t))) t := by
        rw [show digitProductTrig b d (m + 1) = fun s ↦ g s * F ((b : ℝ) * s) from
          funext (digitProductTrig_succ b d m)]
        exact (hg_diff t).hasDerivAt.mul hdF_comp
      rw [hd_prod.deriv]
      have htri := norm_add_le (deriv g t * F ((b : ℝ) * t))
        (g t * ((b : ℝ) • deriv F ((b : ℝ) * t)))
      rw [norm_mul, norm_mul, norm_smul, Real.norm_natCast] at htri
      linarith [mul_le_mul_of_nonneg_right (norm_deriv_singleDigitSum_le hdb t)
        (norm_nonneg (F ((b : ℝ) * t)))]
    have hL_c : Continuous (fun t : ℝ ↦ ‖deriv (digitProductTrig b d (m + 1)) t‖) :=
      continuous_norm.comp ((contDiff_digitProductTrig b d (m + 1)).continuous_deriv le_rfl)
    have hF_c : Continuous (fun u : ℝ ↦ ‖F u‖) := continuous_norm.comp hF_cd.continuous
    have hdF_c : Continuous (fun u : ℝ ↦ ‖deriv F u‖) :=
      continuous_norm.comp (hF_cd.continuous_deriv le_rfl)
    have hg_c : Continuous (fun t : ℝ ↦ ‖g t‖) := continuous_norm.comp hg_cd.continuous
    have hR1_c : Continuous (fun t : ℝ ↦ (2 * Real.pi * ((b : ℝ) ^ 2)) * ‖F ((b : ℝ) * t)‖) :=
      continuous_const.mul (hF_c.comp (continuous_const.mul continuous_id))
    have hR2_c : Continuous (fun t : ℝ ↦ (b : ℝ) * (‖g t‖ * ‖deriv F ((b : ℝ) * t)‖)) :=
      continuous_const.mul (hg_c.mul (hdF_c.comp (continuous_const.mul continuous_id)))
    have hint_le : ∫ t in (0 : ℝ)..1, ‖deriv (digitProductTrig b d (m + 1)) t‖ ≤
        ∫ t in (0 : ℝ)..1, ((2 * Real.pi * ((b : ℝ) ^ 2)) * ‖F ((b : ℝ) * t)‖ +
          (b : ℝ) * (‖g t‖ * ‖deriv F ((b : ℝ) * t)‖)) :=
      intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
        (hL_c.intervalIntegrable _ _) ((hR1_c.add hR2_c).intervalIntegrable _ _) fun t _ ↦ hpt t
    rw [intervalIntegral.integral_add (hR1_c.intervalIntegrable _ _)
      (hR2_c.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hint_le
    have hf1 := integral_mul_comp_mul_periodic hb1 (h := fun _ ↦ (1 : ℝ)) (Φ := fun u ↦ ‖F u‖)
      continuous_const hF_c (fun u ↦ by simp [F, digitProductTrig_periodic b d m u])
    simp only [one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← intervalIntegral.integral_const_mul, inv_mul_cancel_left₀ hb_pos.ne'] at hf1
    have hterm1_le : ∫ t in (0 : ℝ)..1, ‖F ((b : ℝ) * t)‖ ≤ (M / (b : ℝ)) ^ m :=
      hf1 ▸ integral_norm_digitProductTrig_le hb hM0 hM m
    have hdF_per : Function.Periodic (fun u : ℝ ↦ ‖deriv F u‖) 1 :=
      fun u ↦ by simp [deriv_periodic_of_periodic hF_diff (digitProductTrig_periodic b d m) u]
    have hterm2_fold := integral_mul_comp_mul_periodic hb1 hg_c hdF_c hdF_per
    have hprof_eq : (fun u : ℝ ↦
          (∑ a ∈ Finset.range b, ‖g ((u + (a : ℝ)) / (b : ℝ))‖) * ‖deriv F u‖) =
        fun u : ℝ ↦ digitTransferProfile b d u * ‖deriv F u‖ :=
      funext fun u ↦ by rw [digitTransferProfile_apply]
    have hprof_c : Continuous (fun u : ℝ ↦ digitTransferProfile b d u * ‖deriv F u‖) := by
      rw [← hprof_eq]
      refine (continuous_sum_range b _ fun a _ ↦ ?_).mul hdF_c
      exact hg_c.comp ((continuous_id.add continuous_const).div_const (b : ℝ))
    have hterm2_le : (b : ℝ) * ∫ t in (0 : ℝ)..1, ‖g t‖ * ‖deriv F ((b : ℝ) * t)‖ ≤
        M * ∫ u in (0 : ℝ)..1, ‖deriv F u‖ := by
      rw [hterm2_fold, mul_inv_cancel_left₀ hb_pos.ne', hprof_eq,
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
        (hprof_c.intervalIntegrable _ _) ((hdF_c.const_mul M).intervalIntegrable _ _)
        fun u _ ↦ mul_le_mul_of_nonneg_right (hM u) (norm_nonneg _)
    have hc_nn : (0 : ℝ) ≤ 2 * Real.pi * ((b : ℝ) ^ 2) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hterm1_le hc_nn
    have h2 := hterm2_le.trans (mul_le_mul_of_nonneg_left ih hM0)
    have hdiv_le : M / (b : ℝ) ≤ M / 2 := div_le_div_of_nonneg_left hM0 (by norm_num) hb_ge2
    have hcoeff : 2 * Real.pi * ((b : ℝ) ^ 2) +
        4 * Real.pi * ((b : ℝ) ^ 2) * (M / (b : ℝ)) ≤ 4 * Real.pi * ((b : ℝ) ^ 2) * M := by
      linarith [mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ 2 * (M - M / (b : ℝ))) hc_nn]
    have hmul_pow := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (div_nonneg hM0 hb_pos.le) m)
    have halg : 2 * Real.pi * ((b : ℝ) ^ 2) * (M / (b : ℝ)) ^ m +
          M * (4 * Real.pi * ((b : ℝ) ^ 2) * (M ^ m - (M / (b : ℝ)) ^ m)) =
        4 * Real.pi * ((b : ℝ) ^ 2) * (M ^ (m + 1) - (M / (b : ℝ)) ^ (m + 1)) +
          ((2 * Real.pi * ((b : ℝ) ^ 2) + 4 * Real.pi * ((b : ℝ) ^ 2) * (M / (b : ℝ))) *
            (M / (b : ℝ)) ^ m - 4 * Real.pi * ((b : ℝ) ^ 2) * M * (M / (b : ℝ)) ^ m) := by ring
    linarith

/-! ### 3. Symmetries, Lipschitz Regularity, and the Unconditional Sub-$9\sqrt{10}$ Decimal Bound -/
/-- Unit periodicity $(\mathcal{T}_{b,d}\mathbf{1})(t + 1) = (\mathcal{T}_{b,d}\mathbf{1})(t)$ for
$b \ge 1$. -/
theorem digitTransferProfile_periodic {b : ℕ} (hb : 1 ≤ b) (d : ℕ) :
    Function.Periodic (digitTransferProfile b d) 1 := fun t ↦ by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [Nat.add_comm 1 m, digitTransferProfile_apply, digitTransferProfile_apply,
    Finset.sum_range_succ, Finset.sum_range_succ' _ m]
  have hb_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hwrap : (t + 1 + (m : ℝ)) / ((m + 1 : ℕ) : ℝ) =
      (t + (0 : ℕ)) / ((m + 1 : ℕ) : ℝ) + (1 : ℕ) := by
    push_cast
    field_simp [hb_ne]
    ring
  have hshift : ∀ a : ℕ, (t + 1 + (a : ℝ)) / ((m + 1 : ℕ) : ℝ) =
      (t + ((a + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) := fun a ↦ by
    push_cast
    ring
  simp_rw [hwrap, singleDigitSum_add_natCast, hshift]

private lemma norm_singleDigitSum_neg (b d : ℕ) (u : ℝ) :
    ‖singleDigitSum b d (-u)‖ = ‖singleDigitSum b d u‖ := by
  have hstar : singleDigitSum b d (-u) = star (singleDigitSum b d u) := by
    dsimp only [singleDigitSum]
    rw [star_finset_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_neg, CircleMethod.star_stdExp]
  rw [hstar, norm_star]

/-- Evenness $(\mathcal{T}_{b,d}\mathbf{1})(-t) = (\mathcal{T}_{b,d}\mathbf{1})(t)$ ($b \ge 1$). -/
theorem digitTransferProfile_neg {b : ℕ} (hb : 1 ≤ b) (d : ℕ) (t : ℝ) :
    digitTransferProfile b d (-t) = digitTransferProfile b d t := by
  rw [← (digitTransferProfile_periodic hb d) (-t), digitTransferProfile_apply,
    digitTransferProfile_apply, ← Finset.sum_range_reflect]
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_lt : a < b := Finset.mem_range.mp ha
  have harg : (-t + 1 + ((b - 1 - a : ℕ) : ℝ)) / (b : ℝ) =
      -((t + (a : ℝ)) / (b : ℝ)) + (1 : ℕ) := by
    rw [Nat.cast_sub (by omega : a ≤ b - 1), Nat.cast_sub hb, Nat.cast_one]
    field_simp [hb_ne]
    ring
  rw [harg, singleDigitSum_add_natCast, norm_singleDigitSum_neg]

/-- Digit reflection $(\mathcal{T}_{b,b-1-d}\mathbf{1})(t) = (\mathcal{T}_{b,d}\mathbf{1})(t)$. -/
theorem digitTransferProfile_reflect_digit {b d : ℕ} (hdb : d < b) (t : ℝ) :
    digitTransferProfile b (b - 1 - d) t = digitTransferProfile b d t := by
  have hnorm_eq : ∀ u : ℝ, ‖singleDigitSum b (b - 1 - d) u‖ = ‖singleDigitSum b d u‖ := fun u ↦ by
    have hbij : singleDigitSum b (b - 1 - d) u =
        CircleMethod.stdExp (((b - 1 : ℕ) : ℝ) * u) * star (singleDigitSum b d u) := by
      dsimp only [singleDigitSum]
      rw [star_finset_sum, Finset.mul_sum]
      refine Finset.sum_bij (fun r _ ↦ b - 1 - r) ?_ ?_ ?_ ?_
      · intro r hr
        have hr_ne : r ≠ b - 1 - d := Finset.ne_of_mem_erase hr
        have hr_lt : r < b := Finset.mem_range.mp (Finset.mem_of_mem_erase hr)
        exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        have h1 : r₁ < b := Finset.mem_range.mp (Finset.mem_of_mem_erase hr₁)
        have h2 : r₂ < b := Finset.mem_range.mp (Finset.mem_of_mem_erase hr₂)
        omega
      · intro s hs
        have hs_ne : s ≠ d := Finset.ne_of_mem_erase hs
        have hs_lt : s < b := Finset.mem_range.mp (Finset.mem_of_mem_erase hs)
        exact ⟨b - 1 - s,
          Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩, by omega⟩
      · intro r hr
        have hr_lt : r < b := Finset.mem_range.mp (Finset.mem_of_mem_erase hr)
        rw [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]
        congr 1
        rw [Nat.cast_sub (by omega : r ≤ b - 1), Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
        ring
    rw [hbij, norm_mul, CircleMethod.norm_stdExp, one_mul, norm_star]
  simp only [digitTransferProfile_apply, hnorm_eq]

private lemma norm_singleDigitSum_ten_eq_centered (d : ℕ) (u : ℝ) :
    ‖singleDigitSum 10 d u‖ =
      ‖∑ r ∈ (Finset.range 10).erase d, CircleMethod.stdExp (((r : ℝ) - 9 / 2) * u)‖ := by
  have hfac : singleDigitSum 10 d u = CircleMethod.stdExp (9 / 2 * u) *
      ∑ r ∈ (Finset.range 10).erase d, CircleMethod.stdExp (((r : ℝ) - 9 / 2) * u) := by
    dsimp only [singleDigitSum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← CircleMethod.stdExp_add]
    exact congrArg CircleMethod.stdExp (by ring)
  rw [hfac, norm_mul, CircleMethod.norm_stdExp, one_mul]

/-- Centered $50\pi$-Lipschitz bound for the decimal transfer profile:
$|(\mathcal{T}_{10,d}\mathbf{1})(t) - (\mathcal{T}_{10,d}\mathbf{1})(s)| \le 50\pi |t - s|$. -/
theorem abs_digitTransferProfile_ten_sub_le (d : ℕ) (t s : ℝ) :
    |digitTransferProfile 10 d t - digitTransferProfile 10 d s| ≤ 50 * Real.pi * |t - s| := by
  have hsingle : ∀ u v : ℝ,
      |‖singleDigitSum 10 d u‖ - ‖singleDigitSum 10 d v‖| ≤ 50 * Real.pi * |u - v| := fun u v ↦ by
    rw [norm_singleDigitSum_ten_eq_centered d u, norm_singleDigitSum_ten_eq_centered d v]
    have h25 : ∑ r ∈ Finset.range 10, |(r : ℝ) - 9 / 2| = 25 := by norm_num [Finset.sum_range_succ]
    calc
      |‖∑ r ∈ (Finset.range 10).erase d, CircleMethod.stdExp (((r : ℝ) - 9 / 2) * u)‖ -
          ‖∑ r ∈ (Finset.range 10).erase d, CircleMethod.stdExp (((r : ℝ) - 9 / 2) * v)‖|
        ≤ ‖∑ r ∈ (Finset.range 10).erase d, (CircleMethod.stdExp (((r : ℝ) - 9 / 2) * u) -
            CircleMethod.stdExp (((r : ℝ) - 9 / 2) * v))‖ := by
          rw [Finset.sum_sub_distrib]
          exact abs_norm_sub_norm_le _ _
      _ ≤ ∑ r ∈ (Finset.range 10).erase d, 2 * Real.pi * |((r : ℝ) - 9 / 2) * (u - v)| := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
          simpa [mul_sub] using
            CircleMethod.norm_stdExp_sub_stdExp_le (((r : ℝ) - 9 / 2) * u) (((r : ℝ) - 9 / 2) * v)
      _ ≤ ∑ r ∈ Finset.range 10, 2 * Real.pi * |((r : ℝ) - 9 / 2) * (u - v)| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset d (Finset.range 10))
            fun _ _ _ ↦ by positivity
      _ = 2 * Real.pi * (∑ r ∈ Finset.range 10, |(r : ℝ) - 9 / 2|) * |u - v| := by
          simp_rw [abs_mul, ← mul_assoc]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = 50 * Real.pi * |u - v| := by
          rw [h25]
          ring
  rw [digitTransferProfile_apply, digitTransferProfile_apply, ← Finset.sum_sub_distrib]
  calc
    |∑ a ∈ Finset.range 10, (‖singleDigitSum 10 d ((t + (a : ℝ)) / 10)‖ -
        ‖singleDigitSum 10 d ((s + (a : ℝ)) / 10)‖)|
      ≤ ∑ _a ∈ Finset.range 10, 5 * Real.pi * |t - s| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
        have h := hsingle ((t + (a : ℝ)) / 10) ((s + (a : ℝ)) / 10)
        rw [show (t + (a : ℝ)) / 10 - (s + (a : ℝ)) / 10 = (t - s) / 10 by ring, abs_div,
          show |(10 : ℝ)| = 10 by norm_num] at h
        linarith
    _ = 50 * Real.pi * |t - s| := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-! #### Internal Taylor–Cosine and 40-Midpoint Rational Certificate Helpers -/

private lemma nonneg_of_deriv_nonneg_on_Ici (f f' : ℝ → ℝ) (hf0 : f 0 = 0)
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x) (hf' : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hdiff : Differentiable ℝ f := fun y ↦ (hd y).differentiableAt
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn hdiff.differentiableOn
      fun y hy ↦ (hd y).deriv ▸ hf' y (interior_subset hy)
  exact hf0 ▸ hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx

private lemma one_sub_sq_div_two_le_cos_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  suffices h : 0 ≤ Real.cos x - (1 - x ^ 2 / 2) by linarith
  refine nonneg_of_deriv_nonneg_on_Ici (fun y ↦ Real.cos y - (1 - y ^ 2 / 2))
    (fun y ↦ y - Real.sin y) (by norm_num) (fun y ↦ ?_) (fun y hy ↦ by linarith [Real.sin_le hy]) hx
  convert (Real.hasDerivAt_cos y).sub
    ((hasDerivAt_const y 1).sub ((hasDerivAt_pow 2 y).div_const 2)) using 1
  ring

private lemma sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  suffices h : 0 ≤ Real.sin x - (x - x ^ 3 / 6) by linarith
  refine nonneg_of_deriv_nonneg_on_Ici (fun y ↦ Real.sin y - (y - y ^ 3 / 6))
    (fun y ↦ Real.cos y - (1 - y ^ 2 / 2)) (by norm_num) (fun y ↦ ?_)
    (fun y hy ↦ by linarith [one_sub_sq_div_two_le_cos_nonneg hy]) hx
  convert (Real.hasDerivAt_sin y).sub
    ((hasDerivAt_id' y).sub ((hasDerivAt_pow 3 y).div_const 6)) using 1
  ring

private lemma cos_le_deg_four_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  suffices h : 0 ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x by linarith
  refine nonneg_of_deriv_nonneg_on_Ici (fun y ↦ 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y)
    (fun y ↦ Real.sin y - (y - y ^ 3 / 6)) (by norm_num) (fun y ↦ ?_)
    (fun y hy ↦ by linarith [sub_cube_div_six_le_sin hy]) hx
  convert (((hasDerivAt_const y 1).sub ((hasDerivAt_pow 2 y).div_const 2)).add
    ((hasDerivAt_pow 4 y).div_const 24)).sub (Real.hasDerivAt_cos y) using 1
  ring

private lemma sin_le_deg_five {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  suffices h : 0 ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x by linarith
  refine nonneg_of_deriv_nonneg_on_Ici (fun y ↦ y - y ^ 3 / 6 + y ^ 5 / 120 - Real.sin y)
    (fun y ↦ 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y) (by norm_num) (fun y ↦ ?_)
    (fun y hy ↦ by linarith [cos_le_deg_four_nonneg hy]) hx
  convert (((hasDerivAt_id' y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
    ((hasDerivAt_pow 5 y).div_const 120)).sub (Real.hasDerivAt_sin y) using 1
  ring

private lemma deg_six_le_cos_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  suffices h : 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) by linarith
  refine nonneg_of_deriv_nonneg_on_Ici
    (fun y ↦ Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720))
    (fun y ↦ y - y ^ 3 / 6 + y ^ 5 / 120 - Real.sin y) (by norm_num) (fun y ↦ ?_)
    (fun y hy ↦ by linarith [sin_le_deg_five hy]) hx
  convert (Real.hasDerivAt_cos y).sub
    ((((hasDerivAt_const y 1).sub ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_pow 4 y).div_const 24)).sub ((hasDerivAt_pow 6 y).div_const 720)) using 1
  ring

private lemma int_ediv_le_real_div (A : ℤ) {B : ℤ} (hB : 0 < B) :
    ((A / B : ℤ) : ℝ) ≤ (A : ℝ) / (B : ℝ) := by
  rw [le_div_iff₀' (by exact_mod_cast hB)]
  have hdiv := Int.mul_ediv_add_emod A B
  have hmod := Int.emod_nonneg A hB.ne'
  exact_mod_cast (by linarith : B * (A / B) ≤ A)

private lemma real_div_le_int_ediv_add_one (A : ℤ) {B : ℤ} (hB : 0 < B) :
    (A : ℝ) / (B : ℝ) ≤ ((A / B + 1 : ℤ) : ℝ) := by
  rw [div_le_iff₀' (by exact_mod_cast hB)]
  have hdiv := Int.mul_ediv_add_emod A B
  have hmod := Int.emod_lt_of_pos A hB
  exact_mod_cast (by linarith : A ≤ B * (A / B + 1))

private def cosScaledLoBase (r : ℕ) : ℤ :=
  let aLo : ℤ := (314 * (r : ℤ)) / 160
  let aHi : ℤ := (315 * (r : ℤ)) / 160 + 1
  let cHi : ℤ := (aHi ^ 3) / 1000 + 1
  10000 - ((aHi * aHi) / 200 + 1) + (aLo ^ 4) / 2400000000 - ((cHi * cHi) / 72000000000 + 1)

private def cosScaledHiBase (r : ℕ) : ℤ :=
  let aLo : ℤ := (314 * (r : ℤ)) / 160
  let aHi : ℤ := (315 * (r : ℤ)) / 160 + 1
  10000 - (aLo * aLo) / 200 + ((aHi ^ 4) / 2400000000 + 1)

private def reduceMod3200 (p : ℕ) : ℕ := if p % 3200 ≤ 1600 then p % 3200 else 3200 - p % 3200

private def cosScaledLo (p : ℕ) : ℤ :=
  if reduceMod3200 p ≤ 800 then cosScaledLoBase (reduceMod3200 p)
  else -cosScaledHiBase (1600 - reduceMod3200 p)

private def cosScaledHi (p : ℕ) : ℤ :=
  if reduceMod3200 p ≤ 800 then cosScaledHiBase (reduceMod3200 p)
  else -cosScaledLoBase (1600 - reduceMod3200 p)

private lemma cosScaledBase_spec {r : ℕ} :
    (cosScaledLoBase r : ℝ) ≤ 10000 * Real.cos (Real.pi * (r : ℝ) / 1600) ∧
      10000 * Real.cos (Real.pi * (r : ℝ) / 1600) ≤ (cosScaledHiBase r : ℝ) := by
  set x : ℝ := Real.pi * (r : ℝ) / 1600
  have hx0 : 0 ≤ x := by positivity
  set aLo : ℤ := (314 * (r : ℤ)) / 160
  set aHi : ℤ := (315 * (r : ℤ)) / 160 + 1
  have haLo_nn : 0 ≤ aLo := Int.ediv_nonneg (by positivity) (by norm_num)
  have hr_div_nn : (0 : ℝ) ≤ (r : ℝ) / 1600 := by positivity
  have hx_lo : (aLo : ℝ) / 1000 ≤ x := by
    have h1 : (aLo : ℝ) ≤ (314 * (r : ℝ)) / 160 := by
      simpa using int_ediv_le_real_div (314 * (r : ℤ)) (B := 160) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right Real.pi_gt_d2.le hr_div_nn
    dsimp only [x]
    linarith
  have hx_hi : x ≤ (aHi : ℝ) / 1000 := by
    have h1 : (315 * (r : ℝ)) / 160 ≤ (aHi : ℝ) := by
      simpa [aHi] using real_div_le_int_ediv_add_one (315 * (r : ℤ)) (B := 160) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le hr_div_nn
    dsimp only [x]
    linarith
  have haLo_r_nn : (0 : ℝ) ≤ (aLo : ℝ) / 1000 := by positivity
  set cHi : ℤ := (aHi ^ 3) / 1000 + 1
  have hcHi_ge : x ^ 3 ≤ (cHi : ℝ) / 1000000 := by
    have hcube := pow_le_pow_left₀ hx0 hx_hi 3
    have hc := real_div_le_int_ediv_add_one (aHi ^ 3) (B := 1000) (by norm_num)
    have hdiv : ((aHi : ℝ) / 1000) ^ 3 = (((aHi ^ 3 : ℤ) : ℝ) / 1000) / 1000000 := by
      push_cast
      ring
    linarith
  have hx6_le : 10000 * (x ^ 6 / 720) ≤ (((cHi * cHi) / 72000000000 + 1 : ℤ) : ℝ) := by
    have hsq := pow_le_pow_left₀ (pow_nonneg hx0 3) hcHi_ge 2
    have heq : 10000 * (((cHi : ℝ) / 1000000) ^ 2 / 720) = ((cHi * cHi : ℤ) : ℝ) / 72000000000 := by
      push_cast
      ring
    rw [show x ^ 6 = (x ^ 3) ^ 2 by ring]
    exact (by linarith : 10000 * ((x ^ 3) ^ 2 / 720) ≤ _).trans
      (real_div_le_int_ediv_add_one (cHi * cHi) (B := 72000000000) (by norm_num))
  have hx2_hi : 10000 * (x ^ 2 / 2) ≤ (((aHi * aHi) / 200 + 1 : ℤ) : ℝ) := by
    have hsq := pow_le_pow_left₀ hx0 hx_hi 2
    have heq : 10000 * (((aHi : ℝ) / 1000) ^ 2 / 2) = ((aHi * aHi : ℤ) : ℝ) / 200 := by
      push_cast
      ring
    exact (by linarith : 10000 * (x ^ 2 / 2) ≤ _).trans
      (real_div_le_int_ediv_add_one (aHi * aHi) (B := 200) (by norm_num))
  have hx2_lo : (((aLo * aLo) / 200 : ℤ) : ℝ) ≤ 10000 * (x ^ 2 / 2) := by
    have hsq := pow_le_pow_left₀ haLo_r_nn hx_lo 2
    have heq : 10000 * (((aLo : ℝ) / 1000) ^ 2 / 2) = ((aLo * aLo : ℤ) : ℝ) / 200 := by
      push_cast
      ring
    exact (int_ediv_le_real_div (aLo * aLo) (B := 200) (by norm_num)).trans (by linarith)
  have hx4_lo : (((aLo ^ 4) / 2400000000 : ℤ) : ℝ) ≤ 10000 * (x ^ 4 / 24) := by
    have h4 := pow_le_pow_left₀ haLo_r_nn hx_lo 4
    have heq : 10000 * (((aLo : ℝ) / 1000) ^ 4 / 24) = ((aLo ^ 4 : ℤ) : ℝ) / 2400000000 := by
      push_cast
      ring
    exact (int_ediv_le_real_div (aLo ^ 4) (B := 2400000000) (by norm_num)).trans (by linarith)
  have hx4_hi : 10000 * (x ^ 4 / 24) ≤ (((aHi ^ 4) / 2400000000 + 1 : ℤ) : ℝ) := by
    have h4 := pow_le_pow_left₀ hx0 hx_hi 4
    have heq : 10000 * (((aHi : ℝ) / 1000) ^ 4 / 24) = ((aHi ^ 4 : ℤ) : ℝ) / 2400000000 := by
      push_cast
      ring
    exact (by linarith : 10000 * (x ^ 4 / 24) ≤ _).trans
      (real_div_le_int_ediv_add_one (aHi ^ 4) (B := 2400000000) (by norm_num))
  have hcos_lo := deg_six_le_cos_nonneg hx0
  have hcos_hi := cos_le_deg_four_nonneg hx0
  have hlo_eq : (cosScaledLoBase r : ℝ) =
      10000 - (((aHi * aHi) / 200 + 1 : ℤ) : ℝ) + (((aLo ^ 4) / 2400000000 : ℤ) : ℝ) -
        (((cHi * cHi) / 72000000000 + 1 : ℤ) : ℝ) := by
    change ((10000 - ((aHi * aHi) / 200 + 1) + (aLo ^ 4) / 2400000000 -
      ((cHi * cHi) / 72000000000 + 1) : ℤ) : ℝ) = _
    push_cast
    rfl
  have hhi_eq : (cosScaledHiBase r : ℝ) =
      10000 - (((aLo * aLo) / 200 : ℤ) : ℝ) + (((aHi ^ 4) / 2400000000 + 1 : ℤ) : ℝ) := by
    change ((10000 - (aLo * aLo) / 200 + ((aHi ^ 4) / 2400000000 + 1) : ℤ) : ℝ) = _
    push_cast
    rfl
  rw [hlo_eq, hhi_eq]
  exact ⟨by linarith, by linarith⟩

private lemma cosScaled_spec (p : ℕ) :
    (cosScaledLo p : ℝ) ≤ 10000 * Real.cos (Real.pi * (p : ℝ) / 1600) ∧
      10000 * Real.cos (Real.pi * (p : ℝ) / 1600) ≤ (cosScaledHi p : ℝ) := by
  let pm := p % 3200
  have hpm_lt : pm < 3200 := Nat.mod_lt p (by decide)
  have hp_eq : p = 3200 * (p / 3200) + pm := (Nat.div_add_mod p 3200).symm
  have hcos_pm : Real.cos (Real.pi * (p : ℝ) / 1600) = Real.cos (Real.pi * (pm : ℝ) / 1600) := by
    have harg : Real.pi * (p : ℝ) / 1600 =
        Real.pi * (pm : ℝ) / 1600 + ((p / 3200 : ℕ) : ℝ) * (2 * Real.pi) := by
      conv_lhs => rw [hp_eq]
      push_cast
      ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
  have hr_le : reduceMod3200 p ≤ 1600 := by
    dsimp only [reduceMod3200]
    split_ifs with h1600
    · exact h1600
    · omega
  have hcos_r : Real.cos (Real.pi * (pm : ℝ) / 1600) =
      Real.cos (Real.pi * (reduceMod3200 p : ℝ) / 1600) := by
    dsimp only [reduceMod3200]
    change _ = Real.cos (Real.pi * ((if pm ≤ 1600 then pm else 3200 - pm : ℕ) : ℝ) / 1600)
    split_ifs with h1600
    · rfl
    · have harg : Real.pi * (pm : ℝ) / 1600 =
          -(Real.pi * ((3200 - pm : ℕ) : ℝ) / 1600) + (1 : ℕ) * (2 * Real.pi) := by
        rw [Nat.cast_sub hpm_lt.le]
        push_cast
        ring
      rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
  rw [hcos_pm, hcos_r]
  dsimp only [cosScaledLo, cosScaledHi]
  split_ifs
  · exact cosScaledBase_spec
  · obtain ⟨hlo, hhi⟩ := cosScaledBase_spec (r := 1600 - reduceMod3200 p)
    have hsub : Real.cos (Real.pi * (reduceMod3200 p : ℝ) / 1600) =
        -Real.cos (Real.pi * ((1600 - reduceMod3200 p : ℕ) : ℝ) / 1600) := by
      rw [show Real.pi * (reduceMod3200 p : ℝ) / 1600 =
        Real.pi - Real.pi * ((1600 - reduceMod3200 p : ℕ) : ℝ) / 1600 by
          rw [Nat.cast_sub hr_le]
          ring, Real.cos_pi_sub]
    rw [hsub]
    push_cast
    exact ⟨by linarith, by linarith⟩

private lemma fiveCos_norm_sq_le {d : ℕ} (hd5 : d < 5) (u : ℝ) :
    ‖singleDigitSum 10 d u‖ ^ 2 ≤ (∑ k ∈ Finset.range 5,
      (if k = 4 - d then (1 : ℝ) else 2) * Real.cos ((2 * (k : ℝ) + 1) * Real.pi * u)) ^ 2 + 1 := by
  have hd10 : d < 10 := by omega
  rw [norm_singleDigitSum_ten_eq_centered d u]
  have herase : ∑ r ∈ (Finset.range 10).erase d, CircleMethod.stdExp (((r : ℝ) - 9 / 2) * u) =
      (∑ r ∈ Finset.range 10, CircleMethod.stdExp (((r : ℝ) - 9 / 2) * u)) -
        CircleMethod.stdExp (((d : ℝ) - 9 / 2) * u) :=
    eq_sub_of_add_eq (Finset.sum_erase_add (Finset.range 10) _ (Finset.mem_range.mpr hd10))
  have hpair : ∀ k : ℕ, k < 5 →
      CircleMethod.stdExp ((((4 - k : ℕ) : ℝ) - 9 / 2) * u) +
        CircleMethod.stdExp ((((5 + k : ℕ) : ℝ) - 9 / 2) * u) =
          ((2 * Real.cos ((2 * (k : ℝ) + 1) * Real.pi * u) : ℝ) : ℂ) := fun k hk ↦ by
    rw [CircleMethod.stdExp_def, CircleMethod.stdExp_def, Nat.cast_sub (by omega : k ≤ 4)]
    have ha1 : 2 * (Real.pi : ℂ) * Complex.I * ((((4 : ℕ) - (k : ℝ) - 9 / 2) * u : ℝ) : ℂ) =
        ((-((2 * (k : ℝ) + 1) * Real.pi * u) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have ha2 : 2 * (Real.pi : ℂ) * Complex.I * (((((5 + k : ℕ) : ℝ) - 9 / 2) * u : ℝ) : ℂ) =
        (((2 * (k : ℝ) + 1) * Real.pi * u : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [ha1, ha2, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    push_cast
    ring
  have hfull : ∑ r ∈ Finset.range 10, CircleMethod.stdExp (((r : ℝ) - 9 / 2) * u) =
      ((2 * ∑ k ∈ Finset.range 5, Real.cos ((2 * (k : ℝ) + 1) * Real.pi * u) : ℝ) : ℂ) := by
    have hp0 := hpair 0 (by decide)
    have hp1 := hpair 1 (by decide)
    have hp2 := hpair 2 (by decide)
    have hp3 := hpair 3 (by decide)
    have hp4 := hpair 4 (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at *
    push_cast at *
    linear_combination hp4 + hp3 + hp2 + hp1 + hp0
  let θ : ℝ := (9 - 2 * (d : ℝ)) * Real.pi * u
  have hd_term : CircleMethod.stdExp (((d : ℝ) - 9 / 2) * u) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [CircleMethod.stdExp_def]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((((d : ℝ) - 9 / 2) * u : ℝ) : ℂ) =
        ((-θ : ℝ) : ℂ) * Complex.I := by
      dsimp only [θ]
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [herase, hfull, hd_term]
  let S : ℝ := 2 * ∑ k ∈ Finset.range 5, Real.cos ((2 * (k : ℝ) + 1) * Real.pi * u)
  rw [show ((S : ℂ) - ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I)) =
    ((S - Real.cos θ : ℝ) : ℂ) + (Real.sin θ : ℂ) * Complex.I by
      push_cast
      ring, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, zero_add,
    Complex.mul_im]
  have hθ_eq : S - Real.cos θ = ∑ k ∈ Finset.range 5,
      (if k = 4 - d then (1 : ℝ) else 2) * Real.cos ((2 * (k : ℝ) + 1) * Real.pi * u) := by
    have hmem : 4 - d ∈ Finset.range 5 := Finset.mem_range.mpr (by omega)
    have hk_arg : (2 * ((4 - d : ℕ) : ℝ) + 1) * Real.pi * u = θ := by
      dsimp only [θ]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have her_eq : ∑ k ∈ (Finset.range 5).erase (4 - d),
          (if k = 4 - d then (1 : ℝ) else 2) * Real.cos ((2 * (k : ℝ) + 1) * Real.pi * u) =
        ∑ k ∈ (Finset.range 5).erase (4 - d),
          2 * Real.cos ((2 * (k : ℝ) + 1) * Real.pi * u) :=
      Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
    dsimp only [S]
    rw [Finset.mul_sum, ← hk_arg,
      ← Finset.sum_erase_add (Finset.range 5)
        (fun k ↦ 2 * Real.cos ((2 * (k : ℝ) + 1) * Real.pi * u)) hmem,
      ← Finset.sum_erase_add (Finset.range 5)
        (fun k ↦ (if k = 4 - d then (1 : ℝ) else 2) *
          Real.cos ((2 * (k : ℝ) + 1) * Real.pi * u)) hmem, her_eq]
    simp only [↓reduceIte]
    ring
  rw [← sq (S - Real.cos θ), ← sq (Real.sin θ), hθ_eq]
  linarith [Real.sin_sq_le_one θ]

private def cosPairFive (base : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
  ((cosScaledLo (1 * base), cosScaledHi (1 * base)),
   (cosScaledLo (3 * base), cosScaledHi (3 * base)),
   (cosScaledLo (5 * base), cosScaledHi (5 * base)),
   (cosScaledLo (7 * base), cosScaledHi (7 * base)),
   (cosScaledLo (9 * base), cosScaledHi (9 * base)))

private def weightZ (idx k : ℕ) : ℤ := if k = idx then 1 else 2

private def weightedLo (idx : ℕ)
    (v : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) : ℤ :=
  weightZ idx 0 * v.1.1 + weightZ idx 1 * v.2.1.1 + weightZ idx 2 * v.2.2.1.1 +
    weightZ idx 3 * v.2.2.2.1.1 + weightZ idx 4 * v.2.2.2.2.1

private def weightedHi (idx : ℕ)
    (v : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) : ℤ :=
  weightZ idx 0 * v.1.2 + weightZ idx 1 * v.2.1.2 + weightZ idx 2 * v.2.2.1.2 +
    weightZ idx 3 * v.2.2.2.1.2 + weightZ idx 4 * v.2.2.2.2.2

private def isqrtCand (n : ℕ) : ℕ :=
  let s1 := (300 + n / 300) / 2 + 1
  let s2 := (s1 + n / s1) / 2 + 1
  let s3 := (s2 + n / s2) / 2 + 1
  let s4 := (s3 + n / s3) / 2 + 1
  (s4 + n / s4) / 2 + 1

private def termBoundAndOk (idx : ℕ)
    (v : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) : ℕ × Bool :=
  let reLo := weightedLo idx v
  let reHi := weightedHi idx v
  let reAbs := if -reLo ≤ reHi then reHi else -reLo
  let q : ℤ := (reAbs * reAbs + 100000000) / 10000 + 1
  let s : ℕ := isqrtCand q.toNat
  (s, decide (q ≤ (s : ℤ) * (s : ℤ)))

private def checkMidpoint (m : ℕ) : Bool :=
  let vs := (List.range 10).map fun a ↦ cosPairFive (2 * m + 1 + 160 * a)
  (List.range 5).all fun d ↦
    let res := vs.map (termBoundAndOk (4 - d))
    (res.all Prod.snd) && decide ((res.map Prod.fst).sum ≤ 2700)

private theorem all_midpoints_certified : ((List.range 40).all checkMidpoint) = true := by decide

private lemma singleDigitSum_midpoint_term_le {d m a : ℕ} (hd5 : d < 5)
    (hok : (termBoundAndOk (4 - d) (cosPairFive (2 * m + 1 + 160 * a))).2 = true) :
    100 * ‖singleDigitSum 10 d ((((2 * (m : ℝ) + 1) / 160) + (a : ℝ)) / 10)‖ ≤
      ((termBoundAndOk (4 - d) (cosPairFive (2 * m + 1 + 160 * a))).1 : ℝ) := by
  let base := 2 * m + 1 + 160 * a
  let v := cosPairFive base
  let idx := 4 - d
  let u : ℝ := (((2 * (m : ℝ) + 1) / 160) + (a : ℝ)) / 10
  have hu_arg : ∀ k : ℕ, (2 * (k : ℝ) + 1) * Real.pi * u =
      Real.pi * (((2 * k + 1) * base : ℕ) : ℝ) / 1600 := fun k ↦ by
    dsimp only [u, base]
    push_cast
    ring
  have hw_cast : ∀ k : ℕ, (weightZ idx k : ℝ) = if k = idx then (1 : ℝ) else 2 := fun k ↦ by
    dsimp only [weightZ]
    split_ifs
    · norm_num
    · norm_num
  have hw_pos : ∀ k : ℕ, (0 : ℝ) ≤ (weightZ idx k : ℝ) := fun k ↦ by
    rw [hw_cast]
    split_ifs
    · norm_num
    · norm_num
  let W : ℝ := ∑ k ∈ Finset.range 5,
    (if k = idx then (1 : ℝ) else 2) * Real.cos ((2 * (k : ℝ) + 1) * Real.pi * u)
  let cTerm (j : ℕ) : ℝ := 10000 * Real.cos (Real.pi * ((j * base : ℕ) : ℝ) / 1600)
  have hW_expand : 10000 * W =
      (weightZ idx 0 : ℝ) * cTerm 1 + (weightZ idx 1 : ℝ) * cTerm 3 +
        (weightZ idx 2 : ℝ) * cTerm 5 + (weightZ idx 3 : ℝ) * cTerm 7 +
        (weightZ idx 4 : ℝ) * cTerm 9 := by
    have hsum : W = ∑ k ∈ Finset.range 5, (weightZ idx k : ℝ) *
        Real.cos (Real.pi * (((2 * k + 1) * base : ℕ) : ℝ) / 1600) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hw_cast, hu_arg]
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    change 10000 * ((weightZ idx 0 : ℝ) * Real.cos (Real.pi * ((1 * base : ℕ) : ℝ) / 1600) +
      (weightZ idx 1 : ℝ) * Real.cos (Real.pi * ((3 * base : ℕ) : ℝ) / 1600) +
      (weightZ idx 2 : ℝ) * Real.cos (Real.pi * ((5 * base : ℕ) : ℝ) / 1600) +
      (weightZ idx 3 : ℝ) * Real.cos (Real.pi * ((7 * base : ℕ) : ℝ) / 1600) +
      (weightZ idx 4 : ℝ) * Real.cos (Real.pi * ((9 * base : ℕ) : ℝ) / 1600)) = _
    dsimp only [cTerm]
    ring
  have hW_lo : (weightedLo idx v : ℝ) ≤ 10000 * W := by
    rw [hW_expand]
    dsimp only [weightedLo, v, cosPairFive, cTerm]
    simp only [Int.cast_add, Int.cast_mul]
    linarith [mul_le_mul_of_nonneg_left (cosScaled_spec (1 * base)).1 (hw_pos 0),
      mul_le_mul_of_nonneg_left (cosScaled_spec (3 * base)).1 (hw_pos 1),
      mul_le_mul_of_nonneg_left (cosScaled_spec (5 * base)).1 (hw_pos 2),
      mul_le_mul_of_nonneg_left (cosScaled_spec (7 * base)).1 (hw_pos 3),
      mul_le_mul_of_nonneg_left (cosScaled_spec (9 * base)).1 (hw_pos 4)]
  have hW_hi : 10000 * W ≤ (weightedHi idx v : ℝ) := by
    rw [hW_expand]
    dsimp only [weightedHi, v, cosPairFive, cTerm]
    simp only [Int.cast_add, Int.cast_mul]
    linarith [mul_le_mul_of_nonneg_left (cosScaled_spec (1 * base)).2 (hw_pos 0),
      mul_le_mul_of_nonneg_left (cosScaled_spec (3 * base)).2 (hw_pos 1),
      mul_le_mul_of_nonneg_left (cosScaled_spec (5 * base)).2 (hw_pos 2),
      mul_le_mul_of_nonneg_left (cosScaled_spec (7 * base)).2 (hw_pos 3),
      mul_le_mul_of_nonneg_left (cosScaled_spec (9 * base)).2 (hw_pos 4)]
  let reLo := weightedLo idx v
  let reHi := weightedHi idx v
  let reAbs : ℤ := if -reLo ≤ reHi then reHi else -reLo
  have habs_le : |10000 * W| ≤ (reAbs : ℝ) := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hle : -reAbs ≤ reLo := by
        dsimp only [reAbs]
        split_ifs
        · omega
        · omega
      exact (by exact_mod_cast hle : (-(reAbs : ℝ)) ≤ (reLo : ℝ)).trans hW_lo
    · have hle : reHi ≤ reAbs := by
        dsimp only [reAbs]
        split_ifs
        · omega
        · omega
      exact hW_hi.trans (by exact_mod_cast hle)
  have hW_sq : (10000 * W) ^ 2 ≤ (reAbs : ℝ) ^ 2 :=
    (sq_abs (10000 * W)) ▸ pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  have h1 := mul_le_mul_of_nonneg_left (fiveCos_norm_sq_le hd5 u) (by norm_num : (0 : ℝ) ≤ 10000)
  have hscaled_sq : (100 * ‖singleDigitSum 10 d u‖) ^ 2 ≤
      ((reAbs * reAbs + 100000000 : ℤ) : ℝ) / 10000 := by
    push_cast
    linarith
  let q : ℤ := (reAbs * reAbs + 100000000) / 10000 + 1
  let s : ℕ := isqrtCand q.toNat
  have hq_ge := real_div_le_int_ediv_add_one (reAbs * reAbs + 100000000) (B := 10000) (by norm_num)
  have hok_r : (q : ℝ) ≤ (s : ℝ) ^ 2 := by
    have hcast : (q : ℝ) ≤ ((s : ℤ) * (s : ℤ) : ℝ) := by exact_mod_cast of_decide_eq_true hok
    have hsq_s : ((s : ℤ) * (s : ℤ) : ℝ) = (s : ℝ) ^ 2 := by
      push_cast
      ring
    linarith
  exact le_of_sq_le_sq ((hscaled_sq.trans hq_ge).trans hok_r) (Nat.cast_nonneg s)

private lemma sum_range_natCast_eq_list_sum (n : ℕ) (f : ℕ → ℕ) :
    ∑ a ∈ Finset.range n, (f a : ℝ) = ((((List.range n).map f).sum : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]
    simp

private lemma digitTransferProfile_ten_midpoint_le {d m : ℕ} (hd5 : d < 5) (hm : m < 40) :
    digitTransferProfile 10 d ((2 * (m : ℝ) + 1) / 160) ≤ 27 := by
  have hcm := (List.all_eq_true.mp all_midpoints_certified) m (List.mem_range.mpr hm)
  have hcd := (List.all_eq_true.mp hcm) d (List.mem_range.mpr hd5)
  dsimp only at hcd
  rw [Bool.and_eq_true] at hcd
  obtain ⟨hall_ok, hsum_le⟩ := hcd
  have hdec := of_decide_eq_true hsum_le
  rw [List.map_map, List.map_map] at hdec
  have ha_ok : ∀ a ∈ Finset.range 10,
      100 * ‖singleDigitSum 10 d ((((2 * (m : ℝ) + 1) / 160) + (a : ℝ)) / 10)‖ ≤
        ((termBoundAndOk (4 - d) (cosPairFive (2 * m + 1 + 160 * a))).1 : ℝ) := fun a ha ↦ by
    have hmem_res : termBoundAndOk (4 - d) (cosPairFive (2 * m + 1 + 160 * a)) ∈
        ((List.range 10).map fun x ↦ cosPairFive (2 * m + 1 + 160 * x)).map
          (termBoundAndOk (4 - d)) := by
      rw [List.map_map]
      exact List.mem_map_of_mem (List.mem_range.mpr (Finset.mem_range.mp ha))
    exact singleDigitSum_midpoint_term_le hd5 ((List.all_eq_true.mp hall_ok) _ hmem_res)
  have h100 : 100 * digitTransferProfile 10 d ((2 * (m : ℝ) + 1) / 160) ≤ 2700 := by
    rw [digitTransferProfile_apply, Finset.mul_sum]
    refine (Finset.sum_le_sum ha_ok).trans ?_
    rw [sum_range_natCast_eq_list_sum]
    exact_mod_cast hdec
  linarith

private lemma exists_midpoint_forty_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ∃ m : ℕ, m < 40 ∧ |t - (2 * (m : ℝ) + 1) / 160| ≤ 1 / 160 := by
  let k := min 39 ⌊80 * t⌋₊
  refine ⟨k, Nat.lt_succ_of_le (Nat.min_le_left 39 _), ?_⟩
  rcases lt_or_ge (80 * t) 40 with hlt | hge
  · have hfl_lt : ⌊80 * t⌋₊ < 40 := (Nat.floor_lt (by positivity)).mpr (by exact_mod_cast hlt)
    have hk_eq : k = ⌊80 * t⌋₊ := Nat.min_eq_right (by omega)
    have hlo : (k : ℝ) ≤ 80 * t := hk_eq ▸ Nat.floor_le (by positivity)
    have hhi : 80 * t ≤ (k : ℝ) + 1 := hk_eq ▸ (Nat.lt_floor_add_one (80 * t)).le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hfl_ge : 39 ≤ ⌊80 * t⌋₊ := by
      rw [show 80 * t = 40 by linarith]
      norm_num
    rw [show k = 39 from Nat.min_eq_left hfl_ge]
    norm_num [show t = 1 / 2 by linarith]

/-- **Unconditional base-$10$ transfer supremum bound**: $(\mathcal{T}_{10,d}\mathbf{1})(t) \le 28$
for all $d < 10$ and $t \in \mathbb{R}$. -/
theorem digitTransferProfile_ten_le_twentyEight {d : ℕ} (hd : d < 10) (t : ℝ) :
    digitTransferProfile 10 d t ≤ 28 := by
  have hIcc : ∀ d' : ℕ, d' < 5 → ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 →
      digitTransferProfile 10 d' u ≤ 28 := fun d' hd5 u hu0 hu1 ↦ by
    obtain ⟨m, hm, hdist⟩ := exists_midpoint_forty_Icc hu0 hu1
    have hmid := digitTransferProfile_ten_midpoint_le hd5 hm
    have hlip := abs_digitTransferProfile_ten_sub_le d' u ((2 * (m : ℝ) + 1) / 160)
    have habs_nn : 0 ≤ |u - (2 * (m : ℝ) + 1) / 160| := abs_nonneg _
    have hpi_le : 50 * Real.pi ≤ 50 * (3.15 : ℝ) := by linarith [Real.pi_lt_d2]
    have hprod_le : 50 * Real.pi * |u - (2 * (m : ℝ) + 1) / 160| ≤ 1 := by nlinarith
    linarith [(le_abs_self _).trans (hlip.trans hprod_le)]
  have hd_red : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → digitTransferProfile 10 d u ≤ 28 := fun u hu0 hu1 ↦ by
    rcases lt_or_ge d 5 with hd5 | hd5
    · exact hIcc d hd5 u hu0 hu1
    · rw [← digitTransferProfile_reflect_digit hd u]
      exact hIcc (10 - 1 - d) (by omega) u hu0 hu1
  let δ : ℝ := t - round t
  have hper_int : digitTransferProfile 10 d t = digitTransferProfile 10 d δ := by
    have h := (digitTransferProfile_periodic (by decide : 1 ≤ 10) d).int_mul (round t) δ
    rwa [mul_one, sub_add_cancel] at h
  have hδ_abs : |δ| ≤ 1 / 2 := abs_sub_round t
  rw [hper_int]
  rcases le_or_gt 0 δ with hδ0 | hδ0
  · exact hd_red δ hδ0 (abs_of_nonneg hδ0 ▸ hδ_abs)
  · rw [← digitTransferProfile_neg (by decide : 1 ≤ 10) d δ]
    exact hd_red (-δ) (by linarith) (abs_of_neg hδ0 ▸ hδ_abs)

/-- The decimal bound $28$ is strictly below Maynard's threshold $9\sqrt{10} = \sqrt{810}$. -/
theorem twentyEight_lt_nine_mul_sqrt_ten : (28 : ℝ) < 9 * Real.sqrt 10 := by
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
  norm_num

/-- Sub-$1/2$ decimal $L^1$ Fourier exponent bound $\frac{\log(14/5)}{\log 10} < 0.448 < 1/2$. -/
theorem decimal_l1_fourier_exponent_lt :
    Real.log (14 / 5) / Real.log 10 < (0.448 : ℝ) ∧ (0.448 : ℝ) < 1 / 2 := by
  refine ⟨?_, by norm_num⟩
  have hlog : 125 * Real.log (14 / 5) < 56 * Real.log 10 := by
    simpa [Real.log_pow] using
      Real.log_lt_log (by positivity) (by norm_num : (14 / 5 : ℝ) ^ 125 < (10 : ℝ) ^ 56)
  rw [div_lt_iff₀ (Real.log_pos (by norm_num))]
  linarith

/-- Maynard's Type-I level-of-distribution exponent $1 - \frac{\log(28/9)}{\log 10} > \frac{1}{2}$.
-/
theorem half_lt_maynard_typeI_exponent :
    (1 / 2 : ℝ) < 1 - Real.log (28 / 9) / Real.log 10 := by
  have hlog : 2 * Real.log (28 / 9) < Real.log 10 := by
    simpa [Real.log_pow] using
      Real.log_lt_log (by positivity) (by norm_num : (28 / 9 : ℝ) ^ 2 < (10 : ℝ))
  have hdiv : Real.log (28 / 9) / Real.log 10 < 1 / 2 :=
    (div_lt_iff₀ (Real.log_pos (by norm_num))).mpr (by linarith)
  linarith

/-- Unconditional decimal continuous $L^1$ bound $\int_0^1 \|F_{10,d,k}(t)\|\,dt \le (14/5)^k$. -/
theorem integral_norm_digitProductTrig_ten_le {d : ℕ} (hd : d < 10) (k : ℕ) :
    ∫ t in (0 : ℝ)..1, ‖digitProductTrig 10 d k t‖ ≤ (14 / 5 : ℝ) ^ k := by
  have h := integral_norm_digitProductTrig_le (b := 10) (d := d) (M := 28)
    (by decide) (by norm_num) (digitTransferProfile_ten_le_twentyEight hd) k
  rwa [show (28 : ℝ) / (10 : ℕ) = 14 / 5 by norm_num] at h

/-- Unconditional decimal derivative $L^1$ bound $\int_0^1 \|F_{10,d,k}'(t)\|\,dt \le 400\pi 28^k$.
-/
theorem integral_norm_deriv_digitProductTrig_ten_le {d : ℕ} (hd : d < 10) (k : ℕ) :
    ∫ t in (0 : ℝ)..1, ‖deriv (digitProductTrig 10 d k) t‖ ≤ 400 * Real.pi * (28 : ℝ) ^ k := by
  refine (integral_norm_deriv_digitProductTrig_le (b := 10) (d := d) (M := 28)
    (by decide) hd (by norm_num) (digitTransferProfile_ten_le_twentyEight hd) k).trans_eq ?_
  push_cast
  ring

/-- Unconditional decimal discrete shifted $L^1$ bound $\sum_{a<10^k} \|F_{10,d,k}(\beta+a/10^k)\|
\le 28^k$. -/
theorem sum_range_pow_norm_digitProductTrig_ten_le {d : ℕ} (hd : d < 10) (k : ℕ) (β : ℝ) :
    ∑ a ∈ Finset.range (10 ^ k),
      ‖digitProductTrig 10 d k (β + (a : ℝ) / ((10 : ℝ) ^ k))‖ ≤ (28 : ℝ) ^ k :=
  sum_range_pow_norm_digitProductTrig_le_pow (by decide) (by norm_num)
    (digitTransferProfile_ten_le_twentyEight hd) k β

/-- Exact zero-frequency evaluation $(\mathcal{T}_{b,d}\mathbf{1})(0) = 2(b - 1)$ for $d < b$. -/
theorem digitTransferProfile_zero_eq {b d : ℕ} (hb : 2 ≤ b) (hdb : d < b) :
    digitTransferProfile b d 0 = 2 * ((b - 1 : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ b)
  rw [Nat.add_comm 1 m] at hb hdb ⊢
  rw [digitTransferProfile_apply, Finset.sum_range_succ' _ m]
  have ha0 : ‖singleDigitSum (m + 1) d ((0 + ((0 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ))‖ = (m : ℝ) := by
    rw [Nat.cast_zero, add_zero, zero_div, singleDigitSum_zero_right hdb]
    simp
  have ha_pos : ∀ a ∈ Finset.range m,
      ‖singleDigitSum (m + 1) d ((0 + ((a + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ))‖ = 1 := fun a ha ↦ by
    have ha_lt : a + 1 < m + 1 := Nat.succ_lt_succ (Finset.mem_range.mp ha)
    have hfull_zero : ∑ r ∈ Finset.range (m + 1),
        CircleMethod.stdExp ((r : ℝ) * ((0 + ((a + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ))) = 0 := by
      have hm_lt : |((a + 1 : ℕ) : ℤ)| < ((m + 1 : ℕ) : ℤ) := by
        rw [abs_of_nonneg (Int.natCast_nonneg _)]
        exact_mod_cast ha_lt
      have h0 := sum_range_stdExp_int_div_eq_zero (by omega : 1 ≤ m + 1) (by omega) hm_lt
      refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans h0
      congr 1
      push_cast
      ring
    have herase := Finset.sum_erase_add (Finset.range (m + 1))
      (fun r : ℕ ↦ CircleMethod.stdExp ((r : ℝ) * ((0 + ((a + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ))))
      (Finset.mem_range.mpr hdb)
    rw [hfull_zero] at herase
    dsimp only [singleDigitSum]
    rw [eq_neg_of_add_eq_zero_left herase, norm_neg, CircleMethod.norm_stdExp]
  rw [ha0, Finset.sum_congr rfl ha_pos, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, Nat.add_sub_cancel]
  ring

/-- Sharpness lower bound $9 \le (\mathcal{T}_{10,d}\mathbf{1})(0)$ for every $d < 10$. -/
theorem nine_le_digitTransferProfile_ten {d : ℕ} (hd : d < 10) :
    (9 : ℝ) ≤ digitTransferProfile 10 d 0 := by
  rw [digitTransferProfile_zero_eq (by decide) hd]
  norm_num

end Nat.RestrictedDigits.MarkovBound
