module

public import PaperLib.NumberTheory.Pretentious.Basic
public import PaperLib.NumberTheory.Pretentious.MaynardTaoCore.EntropyDecrement

import PaperLib.NumberTheory.Pretentious.LogarithmicBound
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Core Components for Multiplicative Entropy-Decrement

Provides the four foundational ingredients for the multiplicative entropy-decrement reduction
theorem in `PaperLib.NumberTheory.Multiplicative.Pretentious.MultiplicativeEntropyDecrement`:

1. Pillar 0 amplitude-defect dichotomy via Granville–Soundararajan logarithmic mean-value bounds;
2. Explicit finite quantization of the closed complex unit disk;
3. Single-prime and averaged prime-shift entropy reduction for general $1$-bounded multiplicative
   arithmetic functions;
4. Chinese Remainder Theorem multi-information vanishing and shift-invariance of conditional
   entropy under `Pretentious.logProbMeasure`.

## Main declarations

* `PaperLib.Pretentious.exists_amplitude_defect_dichotomy`
* `PaperLib.Pretentious.unitDiskQuantVal`, `PaperLib.Pretentious.unitDiskQuantMap`,
  `PaperLib.Pretentious.norm_unitDiskQuantVal_le_one`,
  `PaperLib.Pretentious.norm_sub_unitDiskQuantVal_le`
* `PaperLib.Pretentious.norm_logCorrelationSum_le_avg_primeShift_of_multiplicative`
* `PaperLib.Pretentious.exists_threshold_multiInfo_le`
* `PaperLib.Pretentious.exists_threshold_condEntropy_shift_le`
-/

public section

open Filter Topology MeasureTheory InformationTheory _root_.Pretentious
open scoped BigOperators ENNReal NNReal

namespace PaperLib.Pretentious

/-! ### Section 1: Pillar 0 — Amplitude defect reduction -/

section AmplitudeDefect

private noncomputable def absArith (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ where
  toFun n := (‖f n‖ : ℂ)
  map_zero' := by simp

private lemma isMultiplicative_absArith {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative) :
    (absArith f).IsMultiplicative :=
  ⟨by simp [absArith, hf.1], fun hmn ↦ by
    simp only [absArith, ArithmeticFunction.coe_mk, hf.2 hmn, norm_mul, Complex.ofReal_mul]⟩

/-- **Pillar 0 amplitude-defect dichotomy**: there is an absolute constant $C_{\mathrm{abs}} > 0$
such that for every $\varepsilon > 0$, every $1$-bounded multiplicative function $f$, and every
$x \ge 2$, either $\|\mathrm{logCorrelationSum}(f, h, x)\| \le \varepsilon \log x$ or the
amplitude defect $\sum_{p \le x} (1 - \|f(p)\|)/p$ is bounded by
$2 \max(1, \log(C_{\mathrm{abs}}/\varepsilon))$. -/
theorem exists_amplitude_defect_dichotomy :
    ∃ C_abs : ℝ, 0 < C_abs ∧ ∀ (ε : ℝ), 0 < ε →
      ∀ (f : ArithmeticFunction ℂ), f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
        ∀ (h : ℕ) (x : ℝ), 2 ≤ x →
          ‖logCorrelationSum f h x‖ ≤ ε * Real.log x ∨
            ∑ p ∈ primesInRange 0 x, (1 - ‖f p‖) / (p : ℝ) ≤
              2 * max 1 (Real.log (C_abs / ε)) := by
  obtain ⟨C_abs, hC_pos, hbound⟩ := exists_norm_sum_Icc_div_le_log_mul_exp_neg_half_distanceSq
  refine ⟨C_abs, hC_pos, fun ε hε f hf_mult hb h x hx ↦ ?_⟩
  set K₀ : ℝ := 2 * max 1 (Real.log (C_abs / ε))
  by_cases hD : K₀ ≤ ∑ p ∈ primesInRange 0 x, (1 - ‖f p‖) / (p : ℝ)
  · left
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have h1 : ‖logCorrelationSum f h x‖ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n‖ / (n : ℝ) := by
      rw [logCorrelationSum_def]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg _) (hb (n + h))) (Nat.cast_nonneg n)
    have h2 : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n‖ / (n : ℝ) =
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, absArith f n / (n : ℂ)‖ := by
      have hcast : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, absArith f n / (n : ℂ) =
          ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n‖ / (n : ℝ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun n _ ↦ by simp [absArith]
      rw [hcast, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun n _ ↦ by positivity)]
    have h3 := hbound (isMultiplicative_absArith hf_mult) (fun n ↦ by
      simp only [absArith, ArithmeticFunction.coe_mk, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]; exact hb n) hx
    have hdist : distanceSq (absArith f) (fun _ ↦ 1) x =
        ∑ p ∈ primesInRange 0 x, (1 - ‖f p‖) / (p : ℝ) := by
      rw [distanceSq_def, distanceSqOn_def]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [absArith]
    rw [hdist] at h3
    have h4 : Real.exp (-(1 / 2 : ℝ) *
        ∑ p ∈ primesInRange 0 x, (1 - ‖f p‖) / (p : ℝ)) ≤ ε / C_abs := by
      have hK : Real.log (C_abs / ε) ≤ K₀ / 2 := by
        dsimp only [K₀]; linarith [le_max_right (1 : ℝ) (Real.log (C_abs / ε))]
      calc Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ primesInRange 0 x, (1 - ‖f p‖) / (p : ℝ))
          ≤ Real.exp (-Real.log (C_abs / ε)) := Real.exp_le_exp.mpr (by linarith)
        _ = ε / C_abs := by rw [Real.exp_neg, Real.exp_log (div_pos hC_pos hε), inv_div]
    have h5 : (Real.log x)⁻¹ * ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, absArith f n / (n : ℂ)‖ ≤ ε :=
      h3.trans ((mul_le_mul_of_nonneg_left h4 hC_pos.le).trans_eq (mul_div_cancel₀ ε hC_pos.ne'))
    have h6 := mul_le_mul_of_nonneg_right h5 hlogx.le
    rw [mul_comm (Real.log x)⁻¹, mul_assoc, inv_mul_cancel₀ hlogx.ne', mul_one] at h6
    linarith
  · exact Or.inr (le_of_not_ge hD)

end AmplitudeDefect

/-! ### Section 2: Finite quantization of the closed unit disk -/

section DiskQuantization

private noncomputable def gridCoord (N : ℕ) (i : Fin N) : ℝ :=
  -1 + (2 * (i.1 : ℝ) + 1) / (N : ℝ)

private noncomputable def gridIndex (N : ℕ) (hN : 1 ≤ N) (t : ℝ) : Fin N :=
  ⟨min (N - 1) ⌊(t + 1) * (N : ℝ) / 2⌋₊, by omega⟩

private lemma abs_sub_gridCoord_le {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    |t - gridCoord N (gridIndex N hN t)| ≤ 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set u : ℝ := (t + 1) * (N : ℝ) / 2
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg (by linarith) hNpos.le) zero_le_two
  have huN : u ≤ (N : ℝ) := by dsimp only [u]; nlinarith
  have hdiff_eq : ∀ i : Fin N,
      t - gridCoord N i = (2 / (N : ℝ)) * (u - ((i.1 : ℝ) + 1 / 2)) := fun i ↦ by
    dsimp only [gridCoord, u]; field_simp [hNpos.ne']; ring
  rw [hdiff_eq, abs_mul, abs_of_pos (div_pos two_pos hNpos)]
  have habs_u : |u - (((gridIndex N hN t).1 : ℝ) + 1 / 2)| ≤ 1 / 2 := by
    by_cases hlt : ⌊u⌋₊ ≤ N - 1
    · have hfl1 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0
      have hfl2 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
      have hidx : (gridIndex N hN t).1 = ⌊u⌋₊ := min_eq_right hlt
      rw [hidx, abs_le]; constructor <;> linarith
    · push Not at hlt
      have hfl : N ≤ ⌊u⌋₊ := by
        have h1 : N - 1 + 1 ≤ ⌊u⌋₊ := Nat.succ_le_of_lt hlt
        rwa [Nat.sub_add_cancel hN] at h1
      have hu_eq : u = (N : ℝ) := le_antisymm huN ((Nat.le_floor_iff hu0).mp hfl)
      have hidx : (gridIndex N hN t).1 = N - 1 := min_eq_left hlt.le
      rw [hidx, hu_eq, Nat.cast_sub hN, Nat.cast_one, abs_le]
      constructor <;> linarith
  calc (2 / (N : ℝ)) * |u - (((gridIndex N hN t).1 : ℝ) + 1 / 2)|
      ≤ (2 / (N : ℝ)) * (1 / 2) := mul_le_mul_of_nonneg_left habs_u (by positivity)
    _ = 1 / (N : ℝ) := by ring

private noncomputable def quantRaw (N : ℕ) (a : Fin N × Fin N) : ℂ :=
  ⟨gridCoord N a.1, gridCoord N a.2⟩

/-- Representative value in the closed unit disk for grid cell `a : Fin N × Fin N`. -/
noncomputable def unitDiskQuantVal (N : ℕ) (a : Fin N × Fin N) : ℂ :=
  if ‖quantRaw N a‖ ≤ 1 then quantRaw N a else quantRaw N a / (‖quantRaw N a‖ : ℂ)

/-- Quantization map sending a complex number `z` to a grid cell in `Fin N × Fin N`. -/
noncomputable def unitDiskQuantMap (N : ℕ) (hN : 1 ≤ N) (z : ℂ) : Fin N × Fin N :=
  (gridIndex N hN z.re, gridIndex N hN z.im)

/-- Every representative `unitDiskQuantVal N a` lies in the closed complex unit disk. -/
theorem norm_unitDiskQuantVal_le_one (N : ℕ) (a : Fin N × Fin N) :
    ‖unitDiskQuantVal N a‖ ≤ 1 := by
  dsimp only [unitDiskQuantVal]; split_ifs with hw
  · exact hw
  · have hw0 : (0 : ℝ) < ‖quantRaw N a‖ := by linarith
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hw0.le, div_self hw0.ne']

/-- Every `z : ℂ` with `‖z‖ ≤ 1` is approximated to within `4 / N` by
`unitDiskQuantVal N (unitDiskQuantMap N hN z)`. -/
theorem norm_sub_unitDiskQuantVal_le {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖z - unitDiskQuantVal N (unitDiskQuantMap N hN z)‖ ≤ 4 / (N : ℝ) := by
  set w := quantRaw N (unitDiskQuantMap N hN z)
  have hre : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hz
  have him : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans hz
  have hzw : ‖z - w‖ ≤ 2 / (N : ℝ) := by
    have hsplit : z - w = ((z.re - w.re : ℝ) : ℂ) + ((z.im - w.im : ℝ) : ℂ) * Complex.I :=
      Complex.ext (by simp) (by simp)
    rw [hsplit]
    calc ‖((z.re - w.re : ℝ) : ℂ) + ((z.im - w.im : ℝ) : ℂ) * Complex.I‖
        ≤ |z.re - w.re| + |z.im - w.im| := (norm_add_le _ _).trans_eq (by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs])
      _ ≤ 1 / (N : ℝ) + 1 / (N : ℝ) :=
            add_le_add (abs_sub_gridCoord_le hN (abs_le.mp hre).1 (abs_le.mp hre).2)
              (abs_sub_gridCoord_le hN (abs_le.mp him).1 (abs_le.mp him).2)
      _ = 2 / (N : ℝ) := by ring
  change ‖z - (if ‖w‖ ≤ 1 then w else w / (‖w‖ : ℂ))‖ ≤ 4 / (N : ℝ)
  split_ifs with hw
  · exact hzw.trans (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg N))
  · push Not at hw
    have hwpos : 0 < ‖w‖ := by linarith
    have hwv : ‖w - w / (‖w‖ : ℂ)‖ = ‖w‖ - 1 := by
      have hEq : w - w / (‖w‖ : ℂ) = (((‖w‖ - 1) / ‖w‖ : ℝ) : ℂ) * w := by
        have hnc : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwpos.ne'
        rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]; field_simp [hnc]
      rw [hEq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact div_mul_cancel₀ (‖w‖ - 1) hwpos.ne'
    have h1 : ‖w‖ - ‖z‖ ≤ ‖z - w‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le w z
    have htri := norm_sub_le_norm_sub_add_norm_sub z w (w / (‖w‖ : ℂ))
    calc ‖z - w / (‖w‖ : ℂ)‖ ≤ ‖z - w‖ + ‖w - w / (‖w‖ : ℂ)‖ := htri
      _ ≤ 2 / (N : ℝ) + 2 / (N : ℝ) := by linarith
      _ = 4 / (N : ℝ) := by ring

end DiskQuantization

/-! ### Section 3: General multiplicative prime-dilation and entropy reduction -/

section MultiplicativePrimeDilation

private lemma sum_Icc_inv_eq_harmonic_real (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) = (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc]; push_cast
  exact Finset.sum_congr rfl fun n _ ↦ one_div (n : ℝ)

private lemma harmonic_real_mono {a b : ℕ} (hab : a ≤ b) :
    (harmonic a : ℝ) ≤ (harmonic b : ℝ) := by
  rw [← sum_Icc_inv_eq_harmonic_real, ← sum_Icc_inv_eq_harmonic_real]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
    fun _ _ _ ↦ by positivity

private lemma div_inj_on_dvd_add {p h m₁ m₂ : ℕ} (hp : 1 ≤ p)
    (h1 : p ∣ m₁ + h) (h2 : p ∣ m₂ + h) (hdiv : m₁ / p = m₂ / p) : m₁ = m₂ := by
  rcases h1 with ⟨k₁, hk₁⟩; rcases h2 with ⟨k₂, hk₂⟩
  have hm1 := Nat.div_add_mod m₁ p; have hm2 := Nat.div_add_mod m₂ p
  rw [hdiv] at hm1
  have hr1 := Nat.mod_lt m₁ (by omega : 0 < p); have hr2 := Nat.mod_lt m₂ (by omega : 0 < p)
  have hdiff1 : m₂ < m₁ + p := by omega
  have hdiff2 : m₁ < m₂ + p := by omega
  have hk : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have : p * k₁ + p ≤ p * k₂ := by nlinarith
      omega
    · rfl
    · have : p * k₂ + p ≤ p * k₁ := by nlinarith
      omega
  subst hk; omega

private lemma sum_filter_dvd_add_inv_le (N h : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m ↦ p ∣ m + h), (1 : ℝ) / (m : ℝ) ≤
      1 + (1 / (p : ℝ)) * (harmonic N : ℝ) := by
  set S := (Finset.Icc 1 N).filter (fun m ↦ p ∣ m + h)
  set S0 := S.filter (fun m ↦ m / p = 0)
  set S1 := S.filter (fun m ↦ ¬ m / p = 0)
  have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun m ↦ m / p = 0)
    (f := fun m : ℕ ↦ (1 : ℝ) / (m : ℝ))).symm
  have hS0 : ∑ m ∈ S0, (1 : ℝ) / (m : ℝ) ≤ 1 := by
    have hcard : S0.card ≤ 1 := Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ by
      have h1 := Finset.mem_filter.mp hm₁; have h2 := Finset.mem_filter.mp hm₂
      exact div_inj_on_dvd_add hp (Finset.mem_filter.mp h1.1).2
        (Finset.mem_filter.mp h2.1).2 (h1.2.trans h2.2.symm)
    calc ∑ m ∈ S0, (1 : ℝ) / (m : ℝ)
        ≤ ∑ _m ∈ S0, (1 : ℝ) := Finset.sum_le_sum fun m hm ↦
          div_le_one_of_le₀ (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp hm).1).1).1) (by positivity)
      _ = (S0.card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hcard
  have hS1 : ∑ m ∈ S1, (1 : ℝ) / (m : ℝ) ≤ (1 / (p : ℝ)) * (harmonic N : ℝ) := by
    rw [← sum_Icc_inv_eq_harmonic_real, Finset.mul_sum]
    have hle_pt : ∑ m ∈ S1, (1 : ℝ) / (m : ℝ) ≤
        ∑ m ∈ S1, (1 / (p : ℝ)) * ((1 : ℝ) / ((m / p : ℕ) : ℝ)) :=
      Finset.sum_le_sum fun m hm ↦ by
        have hpos : (0 : ℝ) < (p : ℝ) * ((m / p : ℕ) : ℝ) := by
          have : 0 < m / p := Nat.pos_of_ne_zero (Finset.mem_filter.mp hm).2; positivity
        exact (one_div_le_one_div_of_le hpos (by exact_mod_cast Nat.mul_div_le m p)).trans_eq
          (by ring)
    refine hle_pt.trans ?_
    have hinj : Set.InjOn (fun m : ℕ ↦ m / p) (S1 : Set ℕ) := fun m₁ hm₁ m₂ hm₂ heq ↦
      div_inj_on_dvd_add hp
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hm₁)).1).2
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hm₂)).1).2 heq
    rw [← Finset.sum_image (f := fun k : ℕ ↦ (1 / (p : ℝ)) * ((1 : ℝ) / (k : ℝ))) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ by positivity)
    rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Finset.mem_filter.mp hm).2,
      (Nat.div_le_self m p).trans
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).2⟩
  linarith

private lemma norm_logCorrelationSum_sub_divisible_le
    {f : ArithmeticFunction ℂ} (hf_mult : f.IsMultiplicative) (hb : ∀ n, ‖f n‖ ≤ 1)
    (h : ℕ) {p : ℕ} (hp : p.Prime) {x : ℝ} (_hx : 1 ≤ x) :
    ‖logCorrelationSum f h x -
      (p : ℂ) * ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (p ∣ ·),
        f n * starRingEnd ℂ (f (n + p * h)) / (n : ℂ)‖ ≤
      (2 * (1 - ‖f p‖) + 4 / (p : ℝ)) * logHarmonicSum x + (Real.log (p : ℝ) + 5) := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbij : (p : ℂ) * ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (p ∣ ·),
      f n * starRingEnd ℂ (f (n + p * h)) / (n : ℂ) =
      ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / p),
        f (p * m) * starRingEnd ℂ (f (p * (m + h))) / (m : ℂ) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_nbij (fun m ↦ p * m) (fun m hm ↦ ?_)
      (fun _ _ _ _ heq ↦ Nat.eq_of_mul_eq_mul_left (by omega) heq)
      (fun n hn ↦ ?_) (fun m _ ↦ ?_)).symm
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      exact ⟨⟨Nat.mul_pos (by omega) hm.1,
        (mul_comm p m).trans_le ((Nat.le_div_iff_mul_le (by omega)).mp hm.2)⟩, dvd_mul_right p m⟩
    · rcases Finset.mem_filter.mp hn with ⟨hnI, m, rfl⟩
      have hnI' := Finset.mem_Icc.mp hnI
      exact ⟨m, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (fun hm0 ↦ by simp [hm0] at hnI'),
        (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith [hnI'.2])⟩, rfl⟩
    · rw [← mul_add, Nat.cast_mul]; field_simp [hpC]
  have hsplit_set : Finset.Icc 1 ⌊x⌋₊ =
      Finset.Icc 1 (⌊x⌋₊ / p) ∪ Finset.Ioc (⌊x⌋₊ / p) ⌊x⌋₊ := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
    have hdiv : ⌊x⌋₊ / p ≤ ⌊x⌋₊ := Nat.div_le_self ⌊x⌋₊ p
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_or_gt m (⌊x⌋₊ / p) with hle | hgt
      · exact Or.inl ⟨h1, hle⟩
      · exact Or.inr ⟨hgt, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans hdiv⟩
      · exact ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) h1), h2⟩
  have hdisj : Disjoint (Finset.Icc 1 (⌊x⌋₊ / p)) (Finset.Ioc (⌊x⌋₊ / p) ⌊x⌋₊) :=
    Finset.disjoint_left.mpr fun m h1 h2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hdiff : logCorrelationSum f h x -
      (p : ℂ) * ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (p ∣ ·),
        f n * starRingEnd ℂ (f (n + p * h)) / (n : ℂ) =
      (∑ m ∈ Finset.Ioc (⌊x⌋₊ / p) ⌊x⌋₊, f m * starRingEnd ℂ (f (m + h)) / (m : ℂ)) +
      ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / p),
        (f m * starRingEnd ℂ (f (m + h)) - f (p * m) * starRingEnd ℂ (f (p * (m + h)))) /
          (m : ℂ) := by
    rw [logCorrelationSum_def, hbij, hsplit_set, Finset.sum_union hdisj]
    have hsub : (∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / p), f m * starRingEnd ℂ (f (m + h)) / (m : ℂ)) -
        (∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / p),
          f (p * m) * starRingEnd ℂ (f (p * (m + h))) / (m : ℂ)) =
        ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / p),
          (f m * starRingEnd ℂ (f (m + h)) - f (p * m) * starRingEnd ℂ (f (p * (m + h)))) /
            (m : ℂ) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [sub_div]
    linear_combination hsub
  have htail : ‖∑ m ∈ Finset.Ioc (⌊x⌋₊ / p) ⌊x⌋₊, f m * starRingEnd ℂ (f (m + h)) / (m : ℂ)‖ ≤
      Real.log (p : ℝ) + 1 :=
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ by
      rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul (hb m) (hb (m + h)) (norm_nonneg _) zero_le_one)
        (Nat.cast_nonneg m))).trans (sum_Ioc_inv_le_log_add_one ⌊x⌋₊ hp1)
  let bad : ℕ → Prop := fun m ↦ p ∣ m ∨ p ∣ m + h
  have hmain : ‖∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / p),
      (f m * starRingEnd ℂ (f (m + h)) - f (p * m) * starRingEnd ℂ (f (p * (m + h)))) /
        (m : ℂ)‖ ≤
      (2 * (1 - ‖f p‖) + 4 / (p : ℝ)) * logHarmonicSum x + 4 := by
    classical
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (⌊x⌋₊ / p)) bad]
    have hgood : ∑ m ∈ (Finset.Icc 1 (⌊x⌋₊ / p)).filter (fun m ↦ ¬ bad m),
        ‖(f m * starRingEnd ℂ (f (m + h)) - f (p * m) * starRingEnd ℂ (f (p * (m + h)))) /
          (m : ℂ)‖ ≤ 2 * (1 - ‖f p‖) * logHarmonicSum x := by
      have hterm : ∀ m ∈ (Finset.Icc 1 (⌊x⌋₊ / p)).filter (fun m ↦ ¬ bad m),
          ‖(f m * starRingEnd ℂ (f (m + h)) - f (p * m) * starRingEnd ℂ (f (p * (m + h)))) /
            (m : ℂ)‖ ≤ 2 * (1 - ‖f p‖) * ((1 : ℝ) / (m : ℝ)) := fun m hm ↦ by
        have hnb := not_or.mp (Finset.mem_filter.mp hm).2
        have hfac : f m * starRingEnd ℂ (f (m + h)) -
            f (p * m) * starRingEnd ℂ (f (p * (m + h))) =
            ((1 - ‖f p‖ ^ 2 : ℝ) : ℂ) * (f m * starRingEnd ℂ (f (m + h))) := by
          rw [hf_mult.2 (hp.coprime_iff_not_dvd.mpr hnb.1),
            hf_mult.2 (hp.coprime_iff_not_dvd.mpr hnb.2), map_mul,
            Complex.ofReal_sub, Complex.ofReal_one]
          have hfp : f p * starRingEnd ℂ (f p) = ((‖f p‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          linear_combination -(f m * starRingEnd ℂ (f (m + h))) * hfp
        rw [hfac, norm_div, norm_mul, Complex.norm_real, Complex.norm_natCast,
          Real.norm_of_nonneg (by nlinarith [hb p, norm_nonneg (f p)])]
        have hfm : ‖f m * starRingEnd ℂ (f (m + h))‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_conj]
          simpa only [mul_one] using mul_le_mul (hb m) (hb (m + h)) (norm_nonneg _) zero_le_one
        have hnum : (1 - ‖f p‖ ^ 2) * ‖f m * starRingEnd ℂ (f (m + h))‖ ≤ 2 * (1 - ‖f p‖) :=
          (mul_le_of_le_one_right (by nlinarith [hb p, norm_nonneg (f p)]) hfm).trans
            (by nlinarith [hb p, norm_nonneg (f p)])
        exact (div_le_div_of_nonneg_right hnum (Nat.cast_nonneg m)).trans_eq (by ring)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum, logHarmonicSum_def]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        ((Finset.filter_subset _ _).trans (Finset.Icc_subset_Icc_right (Nat.div_le_self ⌊x⌋₊ p)))
        fun _ _ _ ↦ by positivity) (by linarith [hb p])
    have hbad : ∑ m ∈ (Finset.Icc 1 (⌊x⌋₊ / p)).filter bad,
        ‖(f m * starRingEnd ℂ (f (m + h)) - f (p * m) * starRingEnd ℂ (f (p * (m + h)))) /
          (m : ℂ)‖ ≤ (4 / (p : ℝ)) * logHarmonicSum x + 4 := by
      have hterm : ∀ m ∈ (Finset.Icc 1 (⌊x⌋₊ / p)).filter bad,
          ‖(f m * starRingEnd ℂ (f (m + h)) - f (p * m) * starRingEnd ℂ (f (p * (m + h)))) /
            (m : ℂ)‖ ≤ 2 * ((1 : ℝ) / (m : ℝ)) := fun m _ ↦ by
        rw [norm_div, Complex.norm_natCast]
        have ha : ‖f m * starRingEnd ℂ (f (m + h))‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_conj]
          simpa only [mul_one] using mul_le_mul (hb m) (hb (m + h)) (norm_nonneg _) zero_le_one
        have hb' : ‖f (p * m) * starRingEnd ℂ (f (p * (m + h)))‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_conj]
          simpa only [mul_one] using mul_le_mul (hb _) (hb _) (norm_nonneg _) zero_le_one
        have hdiff2 : ‖f m * starRingEnd ℂ (f (m + h)) -
            f (p * m) * starRingEnd ℂ (f (p * (m + h)))‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by linarith)
        exact (div_le_div_of_nonneg_right hdiff2 (Nat.cast_nonneg m)).trans_eq (by ring)
      let S_a := (Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ p ∣ m + 0)
      let S_b := (Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ p ∣ m + h)
      have hsub_u : (Finset.Icc 1 (⌊x⌋₊ / p)).filter bad ⊆ S_a ∪ S_b := fun m hm ↦ by
        rcases Finset.mem_filter.mp hm with ⟨hmI, h1 | h2⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.Icc_subset_Icc_right (Nat.div_le_self ⌊x⌋₊ p) hmI, by simpa using h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.Icc_subset_Icc_right (Nat.div_le_self ⌊x⌋₊ p) hmI, h2⟩)
      have hunion_le : ∑ m ∈ S_a ∪ S_b, (1 : ℝ) / (m : ℝ) ≤
          (∑ m ∈ S_a, (1 : ℝ) / (m : ℝ)) + ∑ m ∈ S_b, (1 : ℝ) / (m : ℝ) := by
        have h := Finset.sum_union_inter (s₁ := S_a) (s₂ := S_b)
          (f := fun m : ℕ ↦ (1 : ℝ) / (m : ℝ))
        linarith [Finset.sum_nonneg (s := S_a ∩ S_b) fun m _ ↦
          show (0 : ℝ) ≤ (1 : ℝ) / (m : ℝ) by positivity]
      calc ∑ m ∈ (Finset.Icc 1 (⌊x⌋₊ / p)).filter bad,
            ‖(f m * starRingEnd ℂ (f (m + h)) - f (p * m) * starRingEnd ℂ (f (p * (m + h)))) /
              (m : ℂ)‖
          ≤ 2 * ∑ m ∈ (Finset.Icc 1 (⌊x⌋₊ / p)).filter bad, (1 : ℝ) / (m : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ 2 * ((∑ m ∈ S_a, (1 : ℝ) / (m : ℝ)) + ∑ m ∈ S_b, (1 : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub_u
              fun _ _ _ ↦ by positivity).trans hunion_le) zero_le_two
        _ ≤ 2 * ((1 + (1 / (p : ℝ)) * (harmonic ⌊x⌋₊ : ℝ)) +
              (1 + (1 / (p : ℝ)) * (harmonic ⌊x⌋₊ : ℝ))) :=
            mul_le_mul_of_nonneg_left (add_le_add (sum_filter_dvd_add_inv_le ⌊x⌋₊ 0 hp1)
              (sum_filter_dvd_add_inv_le ⌊x⌋₊ h hp1)) zero_le_two
        _ = (4 / (p : ℝ)) * logHarmonicSum x + 4 := by rw [logHarmonicSum_eq_harmonic]; ring
    linarith
  rw [hdiff]; linarith [norm_add_le
    (∑ m ∈ Finset.Ioc (⌊x⌋₊ / p) ⌊x⌋₊, f m * starRingEnd ℂ (f (m + h)) / (m : ℂ))
    (∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / p),
      (f m * starRingEnd ℂ (f (m + h)) - f (p * m) * starRingEnd ℂ (f (p * (m + h)))) / (m : ℂ))]

private lemma integral_logProbMeasure_complex (x : ℝ) (g : ℕ → ℂ) :
    ∫ n, g n ∂(logProbMeasure x) =
      ((logHarmonicSum x : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n / (n : ℂ) := by
  rw [integral_logProbMeasure, Complex.real_smul, Complex.ofReal_inv, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
    one_div, mul_comm ((n : ℂ)⁻¹) (g n), div_eq_mul_inv]

private lemma norm_integral_sub_logProbMeasure_le {x : ℝ} (hx : 1 ≤ x) {f g : ℕ → ℂ} {C : ℝ}
    (hfg : ∀ n, ‖f n - g n‖ ≤ C) :
    ‖(∫ n, f n ∂(logProbMeasure x)) - (∫ n, g n ∂(logProbMeasure x))‖ ≤ C := by
  have hL : 0 < logHarmonicSum x := logHarmonicSum_pos hx
  rw [integral_logProbMeasure_complex, integral_logProbMeasure_complex, ← mul_sub,
    ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hL, inv_mul_eq_div, div_le_iff₀ hL]
  calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (f n / (n : ℂ) - g n / (n : ℂ))‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, C * ((1 : ℝ) / (n : ℝ)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by
          rw [← sub_div, norm_div, Complex.norm_natCast, mul_one_div]
          exact div_le_div_of_nonneg_right (hfg n) (Nat.cast_nonneg n))
    _ = C * logHarmonicSum x := by rw [← Finset.mul_sum, ← logHarmonicSum_def]

private def residueShift (p : ℕ) (b : Fin (max p 1)) : ℕ :=
  if b.1 = 0 then 0 else max p 1 - b.1

private lemma residueShift_lt {p : ℕ} (hp : 1 ≤ p) (b : Fin (max p 1)) :
    residueShift p b < p := by
  have hmax : max p 1 = p := max_eq_left hp
  unfold residueShift; split_ifs <;> have := b.2 <;> omega

private lemma dvd_add_residueShift {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    p ∣ n + residueShift p (modResidue p n) := by
  have hmax : max p 1 = p := max_eq_left hp
  unfold residueShift; rw [modResidue_val hp n, hmax]
  split_ifs with hmod
  · rw [add_zero]; exact Nat.dvd_of_mod_eq_zero hmod
  · have hlt := Nat.mod_lt n (by omega : 0 < p); have hdiv := Nat.div_add_mod n p
    exact ⟨n / p + 1, by rw [mul_add, mul_one]; omega⟩

private lemma dvd_add_iff_eq_residueShift {p : ℕ} (hp : 1 ≤ p) (n : ℕ) {r : ℕ} (hr : r < p) :
    p ∣ n + r ↔ r = residueShift p (modResidue p n) := by
  refine ⟨fun ⟨k₁, hk₁⟩ ↦ ?_, fun h ↦ h ▸ dvd_add_residueShift hp n⟩
  obtain ⟨k₂, hk₂⟩ := dvd_add_residueShift hp n
  have hr₂ := residueShift_lt hp (modResidue p n)
  have hk : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have : p * k₁ + p ≤ p * k₂ := by nlinarith
      omega
    · rfl
    · have : p * k₂ + p ≤ p * k₁ := by nlinarith
      omega
  subst hk; omega

private lemma norm_mul_conj_approx_sub_le {a b a' b' : ℂ} {δ : ℝ}
    (ha' : ‖a'‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hda : ‖a - a'‖ ≤ δ) (hdb : ‖b - b'‖ ≤ δ) :
    ‖a * starRingEnd ℂ b - a' * starRingEnd ℂ b'‖ ≤ 2 * δ := by
  rw [show a * starRingEnd ℂ b - a' * starRingEnd ℂ b' =
    (a - a') * starRingEnd ℂ b + a' * starRingEnd ℂ (b - b') by rw [map_sub]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_conj]
  have h1 : ‖a - a'‖ * ‖b‖ ≤ δ := by
    simpa only [mul_one] using mul_le_mul hda hb (norm_nonneg _) (le_trans (norm_nonneg _) hda)
  have h2 : ‖a'‖ * ‖b - b'‖ ≤ δ := by
    simpa only [one_mul] using mul_le_mul ha' hdb (norm_nonneg _) zero_le_one
  linarith

private lemma sum_measureReal_singleton_univ {γ : Type*} [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (μ : Measure γ) [IsProbabilityMeasure μ] :
    ∑ x : γ, μ.real {x} = 1 := by
  have h := measureReal_biUnion_finset (μ := μ) (s := Finset.univ) (f := fun x : γ ↦ ({x} : Set γ))
    (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy) (fun x _ ↦ measurableSet_singleton x)
  rw [show (⋃ x ∈ (Finset.univ : Finset γ), ({x} : Set γ)) = Set.univ by ext x; simp,
    probReal_univ] at h
  exact h.symm

private lemma norm_single_prime_reduction_mult
    {A : Type*} [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {f : ArithmeticFunction ℂ} (hf_mult : f.IsMultiplicative) (hb : ∀ n, ‖f n‖ ≤ 1)
    (q : ℕ → A) (v : A → ℂ) (hv : ∀ s, ‖v s‖ ≤ 1)
    {δ : ℝ} (hδ : ∀ n, ‖f n - v (q n)‖ ≤ δ)
    {p B : ℕ} (hp : p.Prime) (h : ℕ) (hB : p * (h + 1) ≤ B) {x : ℝ} (hx : 1 ≤ x) :
    ‖logCorrelationSum f h x / (logHarmonicSum x : ℂ) -
      logCorrelationSum f (p * h) x / (logHarmonicSum x : ℂ)‖ ≤
      4 * δ + 2 * (1 - ‖f p‖) + 4 / (p : ℝ) +
        Real.sqrt (2 * (mutualInfoRV (fun n (i : Fin B) ↦ q (n + i.1))
          (modResidue p) (logProbMeasure x)).toReal) +
        ((2 * (p : ℝ) + 3) * (Real.log (p : ℝ) + 1) + 4) / logHarmonicSum x := by
  have : Fintype A := Fintype.ofFinite A
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hP : IsProbabilityMeasure (logProbMeasure x) := isProbabilityMeasure_logProbMeasure hx
  have hL : 0 < logHarmonicSum x := logHarmonicSum_pos hx
  let gA : ℕ → ℂ := fun n ↦ f n * starRingEnd ℂ (f (n + p * h))
  have hgA_norm : ∀ n, ‖gA n‖ ≤ 1 := fun n ↦ by
    rw [norm_mul, Complex.norm_conj]
    simpa only [mul_one] using mul_le_mul (hb n) (hb (n + p * h)) (norm_nonneg _) zero_le_one
  let gDiv : ℕ → ℂ := fun n ↦ if p ∣ n then gA n else 0
  have hgDiv_norm : ∀ n, ‖gDiv n‖ ≤ 1 := fun n ↦ by
    dsimp only [gDiv]; split_ifs <;> [exact hgA_norm n; simp]
  let U : ℕ → (Fin B → A) := fun n i ↦ q (n + i.1)
  let V : ℕ → Fin (max p 1) := modResidue p
  let Φ : (Fin B → A) × Fin (max p 1) → ℂ := fun z ↦
    let r := residueShift p z.2
    have hr1 : r < B := lt_of_lt_of_le (residueShift_lt hp1 z.2)
      ((Nat.le_mul_of_pos_right p (Nat.succ_pos h)).trans hB)
    have hr2 : r + p * h < B := by have := residueShift_lt hp1 z.2; nlinarith
    v (z.1 ⟨r, hr1⟩) * starRingEnd ℂ (v (z.1 ⟨r + p * h, hr2⟩))
  have hΦ_norm : ∀ u b, ‖Φ (u, b)‖ ≤ 1 := fun u b ↦ by
    dsimp only [Φ]; rw [norm_mul, Complex.norm_conj]
    simpa only [mul_one] using mul_le_mul (hv _) (hv _) (norm_nonneg _) zero_le_one
  have hΦ_eval : ∀ n b, Φ (U n, b) = v (q (n + residueShift p b)) *
      starRingEnd ℂ (v (q (n + residueShift p b + p * h))) := fun n b ↦ by
    dsimp only [Φ, U]; rw [add_assoc]
  let T0 : ℂ := logCorrelationSum f h x / (logHarmonicSum x : ℂ)
  let T1 : ℂ := (p : ℂ) * ∫ n, gDiv n ∂(logProbMeasure x)
  let T2 : ℂ := ∫ n, gA (n + residueShift p (V n)) ∂(logProbMeasure x)
  let T3 : ℂ := ∫ n, Φ (U n, V n) ∂(logProbMeasure x)
  let T4 : ℂ := ∫ z, Φ z ∂(((logProbMeasure x).map U).prod ((logProbMeasure x).map V))
  let T5 : ℂ := logCorrelationSum f (p * h) x / (logHarmonicSum x : ℂ)
  have hStep1 : ‖T0 - T1‖ ≤ 2 * (1 - ‖f p‖) + 4 / (p : ℝ) +
      (Real.log (p : ℝ) + 5) / logHarmonicSum x := by
    have hT1_eq : T1 = ((p : ℂ) * ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (p ∣ ·),
        f n * starRingEnd ℂ (f (n + p * h)) / (n : ℂ)) / (logHarmonicSum x : ℂ) := by
      simp only [T1, integral_logProbMeasure_complex, gDiv, gA]
      have hfilt : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (if p ∣ n then f n * starRingEnd ℂ (f (n + p * h)) else 0) / (n : ℂ) =
          ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (p ∣ ·),
            f n * starRingEnd ℂ (f (n + p * h)) / (n : ℂ) := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      rw [hfilt, div_eq_inv_mul]; ring
    rw [hT1_eq]; dsimp only [T0]
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    exact (div_le_div_of_nonneg_right
      (norm_logCorrelationSum_sub_divisible_le hf_mult hb h hp hx) hL.le).trans_eq
      (by field_simp [hL.ne'])
  have hStep2 : ‖T1 - T2‖ ≤ 2 * (p : ℝ) * (Real.log (p : ℝ) + 1) / logHarmonicSum x := by
    have hdecomp : ∀ n : ℕ, gA (n + residueShift p (V n)) = ∑ r : Fin p, gDiv (n + r.1) :=
      fun n ↦ by
        simp_rw [show ∀ r : Fin p, gDiv (n + r.1) =
          if r.1 = residueShift p (V n) then gA (n + r.1) else 0 from
          fun r ↦ by simp only [gDiv, V, dvd_add_iff_eq_residueShift hp1 n r.2]]
        let r0 : Fin p := ⟨residueShift p (V n), residueShift_lt hp1 (V n)⟩
        rw [Finset.sum_eq_single r0 (fun r _ hr ↦ by
          simp [show r.1 ≠ residueShift p (V n) from fun h' ↦ hr (Fin.ext h')])
          (fun hm ↦ absurd (Finset.mem_univ r0) hm)]
        dsimp only [r0]; simp only [↓reduceIte]
    have hT2_sum : T2 = ∑ r : Fin p, ∫ n, gDiv (n + r.1) ∂(logProbMeasure x) := by
      dsimp only [T2]; simp_rw [hdecomp, integral_logProbMeasure_complex, Finset.sum_div,
        ← Finset.mul_sum]; congr 1; exact Finset.sum_comm
    have hT12 : T1 - T2 = ∑ r : Fin p,
        ((∫ n, gDiv n ∂(logProbMeasure x)) - (∫ n, gDiv (n + r.1) ∂(logProbMeasure x))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← hT2_sum]
    rw [hT12]
    have hsum_step : ∑ r : Fin p, ‖(∫ n, gDiv n ∂(logProbMeasure x)) -
          (∫ n, gDiv (n + r.1) ∂(logProbMeasure x))‖ ≤
        ∑ _r : Fin p, (2 * (Real.log (p : ℝ) + 1) / logHarmonicSum x) :=
      Finset.sum_le_sum fun r _ ↦ by
        rw [norm_sub_rev]
        have h1 := norm_integral_shift_sub_logProbMeasure_le_harmonic hx r.1 gDiv zero_le_one
          hgDiv_norm
        have h2 := harmonic_real_mono r.2.le
        have h3 := harmonic_le_one_add_log p
        exact h1.trans (div_le_div_of_nonneg_right (by linarith) hL.le)
    refine ((norm_sum_le _ _).trans hsum_step).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hStep3 : ‖T2 - T3‖ ≤ 2 * δ :=
    norm_integral_sub_logProbMeasure_le hx fun n ↦ by
      rw [hΦ_eval n (V n)]; exact norm_mul_conj_approx_sub_le (hv _) (hb _) (hδ _) (hδ _)
  have hStep4 : ‖T3 - T4‖ ≤ Real.sqrt (2 * (mutualInfoRV U V (logProbMeasure x)).toReal) := by
    simpa only [one_mul] using norm_integral_sub_prod_le_sqrt_mutualInfoRV
      (P := logProbMeasure x) Measurable.of_discrete Measurable.of_discrete Φ zero_le_one hΦ_norm
  have hStep5 : ‖T4 - T5‖ ≤ 2 * δ + 2 * (Real.log (p : ℝ) + 1) / logHarmonicSum x := by
    let μU := (logProbMeasure x).map U; let μV := (logProbMeasure x).map V
    have hμU : IsProbabilityMeasure μU :=
      (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
    have hμV : IsProbabilityMeasure μV :=
      (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
    have hprod_sum : T4 = ∑ b : Fin (max p 1),
        μV.real {b} • ∫ n, Φ (U n, b) ∂(logProbMeasure x) := by
      dsimp only [T4]
      rw [integral_fintype (μ := μU.prod μV) Integrable.of_finite, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hint_b : ∫ n, Φ (U n, b) ∂(logProbMeasure x) = ∑ u, μU.real {u} • Φ (u, b) := by
        rw [← integral_fintype (μ := μU) Integrable.of_finite]
        exact (integral_map (φ := U) (f := fun u ↦ Φ (u, b))
          Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable).symm
      rw [hint_b, Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [smul_smul, mul_comm (μV.real {b}) (μU.real {u}), Measure.real,
        ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul]; rfl
    have hsum_V : ∑ b : Fin (max p 1), μV.real {b} = 1 := sum_measureReal_singleton_univ μV
    have hT5_eq : T5 = ∑ b : Fin (max p 1), μV.real {b} • ∫ n, gA n ∂(logProbMeasure x) := by
      rw [← Finset.sum_smul, hsum_V, one_smul]
      simpa only [logCorrelationSumTwo_self] using
        logCorrelationSumTwo_div_eq_integral f f (p * h) x
    rw [hprod_sum, hT5_eq, ← Finset.sum_sub_distrib]
    simp_rw [← smul_sub]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun b _ ↦ ?_).trans_eq (by
      rw [← Finset.sum_mul, hsum_V, one_mul]))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    let r := residueShift p b
    have h1 : ‖(∫ n, Φ (U n, b) ∂(logProbMeasure x)) -
        (∫ n, gA (n + r) ∂(logProbMeasure x))‖ ≤ 2 * δ :=
      norm_integral_sub_logProbMeasure_le hx fun n ↦ by
        rw [norm_sub_rev, hΦ_eval n b]
        exact norm_mul_conj_approx_sub_le (hv _) (hb _) (hδ _) (hδ _)
    have h2 : ‖(∫ n, gA (n + r) ∂(logProbMeasure x)) - (∫ n, gA n ∂(logProbMeasure x))‖ ≤
        2 * (Real.log (p : ℝ) + 1) / logHarmonicSum x :=
      (norm_integral_shift_sub_logProbMeasure_le_harmonic hx r gA zero_le_one hgA_norm).trans
        (div_le_div_of_nonneg_right
          (by linarith [harmonic_real_mono (residueShift_lt hp1 b).le, harmonic_le_one_add_log p])
          hL.le)
    linarith [norm_sub_le_norm_sub_add_norm_sub (∫ n, Φ (U n, b) ∂(logProbMeasure x))
      (∫ n, gA (n + r) ∂(logProbMeasure x)) (∫ n, gA n ∂(logProbMeasure x))]
  have htri : ‖T0 - T5‖ ≤ ‖T0 - T1‖ + ‖T1 - T2‖ + ‖T2 - T3‖ + ‖T3 - T4‖ + ‖T4 - T5‖ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub T0 T1 T5,
      norm_sub_le_norm_sub_add_norm_sub T1 T2 T5,
      norm_sub_le_norm_sub_add_norm_sub T2 T3 T5,
      norm_sub_le_norm_sub_add_norm_sub T3 T4 T5]
  have halg : (Real.log (p : ℝ) + 5) / logHarmonicSum x +
      2 * (p : ℝ) * (Real.log (p : ℝ) + 1) / logHarmonicSum x +
      2 * (Real.log (p : ℝ) + 1) / logHarmonicSum x =
      ((2 * (p : ℝ) + 3) * (Real.log (p : ℝ) + 1) + 4) / logHarmonicSum x := by ring
  change ‖T0 - T5‖ ≤ _; linarith

/-- **Averaged prime-shift entropy reduction for general $1$-bounded multiplicative functions**:
reduces the normalized two-point logarithmic correlation at shift $h$ to the logarithmic average
of the short prime-shift sum over $\mathcal{P} = \mathrm{primesInRange}(H, 2H)$, up to
quantization, amplitude-defect, prime-power, Pinsker mutual-information, and shift errors. -/
theorem norm_logCorrelationSum_le_avg_primeShift_of_multiplicative
    {A : Type*} [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {f : ArithmeticFunction ℂ} (hf_mult : f.IsMultiplicative) (hb : ∀ n, ‖f n‖ ≤ 1)
    (q : ℕ → A) (v : A → ℂ) (hv : ∀ s, ‖v s‖ ≤ 1)
    {δ : ℝ} (hδ : ∀ n, ‖f n - v (q n)‖ ≤ δ)
    {H h : ℕ} (hH : 2 ≤ H)
    (hPne : (primesInRange (H : ℝ) (2 * (H : ℝ))).Nonempty) {x : ℝ} (hx : 1 ≤ x) :
    let P := primesInRange (H : ℝ) (2 * (H : ℝ))
    let B := 2 * (h + 1) * H
    ‖logCorrelationSum f h x / (logHarmonicSum x : ℂ)‖ ≤
      (∫ n, ‖(1 / (P.card : ℂ)) * ∑ p ∈ P, starRingEnd ℂ (f (n + p * h))‖ ∂(logProbMeasure x)) +
      4 * δ + (2 / (P.card : ℝ)) * ∑ p ∈ P, (1 - ‖f p‖) + 4 / (H : ℝ) +
      (1 / (P.card : ℝ)) * ∑ p ∈ P, Real.sqrt (2 * (mutualInfoRV
        (fun n (i : Fin B) ↦ q (n + i.1)) (modResidue p) (logProbMeasure x)).toReal) +
      ((4 * (H : ℝ) + 3) * (Real.log (2 * (H : ℝ)) + 1) + 4) / logHarmonicSum x := by
  intro P B
  have hL : 0 < logHarmonicSum x := logHarmonicSum_pos hx
  have hcard_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hPne.card_pos
  have hcard_C : (P.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hPne.card_pos.ne'
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  let lhs : ℂ := logCorrelationSum f h x / (logHarmonicSum x : ℂ)
  let rhs : ℂ := (1 / (P.card : ℂ)) * ∑ p ∈ P,
    logCorrelationSum f (p * h) x / (logHarmonicSum x : ℂ)
  have havg : lhs - rhs = (1 / (P.card : ℂ)) * ∑ p ∈ P,
      (logCorrelationSum f h x / (logHarmonicSum x : ℂ) -
        logCorrelationSum f (p * h) x / (logHarmonicSum x : ℂ)) := by
    dsimp only [lhs, rhs]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]; field_simp [hcard_C]
  have hdiff_le : ‖lhs - rhs‖ ≤
      4 * δ + (2 / (P.card : ℝ)) * ∑ p ∈ P, (1 - ‖f p‖) + 4 / (H : ℝ) +
      (1 / (P.card : ℝ)) * ∑ p ∈ P, Real.sqrt (2 * (mutualInfoRV
        (fun n (i : Fin B) ↦ q (n + i.1)) (modResidue p) (logProbMeasure x)).toReal) +
      ((4 * (H : ℝ) + 3) * (Real.log (2 * (H : ℝ)) + 1) + 4) / logHarmonicSum x := by
    rw [havg, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hsum_le : ∑ p ∈ P, ‖logCorrelationSum f h x / (logHarmonicSum x : ℂ) -
          logCorrelationSum f (p * h) x / (logHarmonicSum x : ℂ)‖ ≤
        ∑ p ∈ P, (4 * δ + 2 * (1 - ‖f p‖) + 4 / (H : ℝ) +
          Real.sqrt (2 * (mutualInfoRV (fun n (i : Fin B) ↦ q (n + i.1))
            (modResidue p) (logProbMeasure x)).toReal) +
          ((4 * (H : ℝ) + 3) * (Real.log (2 * (H : ℝ)) + 1) + 4) / logHarmonicSum x) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      rcases mem_primesInRange.mp hp with ⟨hprime, hHp, hp2H⟩
      have hB_le : p * (h + 1) ≤ B := by
        have hp2H_nat : p ≤ 2 * H := by exact_mod_cast hp2H
        dsimp only [B]; nlinarith
      have hsp := norm_single_prime_reduction_mult hf_mult hb q v hv hδ hprime h hB_le hx
      have h4p : 4 / (p : ℝ) ≤ 4 / (H : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hH_pos hHp.le
      have hlog_p : Real.log (p : ℝ) ≤ Real.log (2 * (H : ℝ)) :=
        Real.log_le_log (Nat.cast_pos.mpr hprime.pos) hp2H
      have hlog_nn : 0 ≤ Real.log (p : ℝ) + 1 := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hprime.one_lt.le)]
      have hmul : (2 * (p : ℝ) + 3) * (Real.log (p : ℝ) + 1) ≤
          (4 * (H : ℝ) + 3) * (Real.log (2 * (H : ℝ)) + 1) :=
        mul_le_mul (by linarith) (by linarith) hlog_nn (by positivity)
      have herr_p : ((2 * (p : ℝ) + 3) * (Real.log (p : ℝ) + 1) + 4) / logHarmonicSum x ≤
          ((4 * (H : ℝ) + 3) * (Real.log (2 * (H : ℝ)) + 1) + 4) / logHarmonicSum x :=
        div_le_div_of_nonneg_right (by linarith) hL.le
      linarith
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hsum_le) (by positivity)).trans_eq ?_
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp [hcard_pos.ne']
  have hswap : rhs = ((logHarmonicSum x : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (f n / (n : ℂ)) * ((1 / (P.card : ℂ)) * ∑ p ∈ P, starRingEnd ℂ (f (n + p * h))) := by
    dsimp only [rhs]; simp only [logCorrelationSum_def]; simp_rw [Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hbilin : ‖rhs‖ ≤ ∫ n, ‖(1 / (P.card : ℂ)) * ∑ p ∈ P, starRingEnd ℂ (f (n + p * h))‖
      ∂(logProbMeasure x) := by
    rw [hswap, integral_logProbMeasure, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hL]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_))
      (inv_nonneg.mpr hL.le)
    rw [smul_eq_mul, norm_mul, norm_div, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hb n) (Nat.cast_nonneg n))
      (norm_nonneg _)
  have htri : ‖lhs‖ ≤ ‖rhs‖ + ‖lhs - rhs‖ := by
    calc ‖lhs‖ = ‖rhs + (lhs - rhs)‖ := by congr 1; ring
      _ ≤ ‖rhs‖ + ‖lhs - rhs‖ := norm_add_le _ _
  linarith

end MultiplicativePrimeDilation

/-! ### Section 4: CRT multi-information and shift-invariance under `logProbMeasure` -/

section CRTAndShiftInvariance

private lemma integral_indicator_eq_map_real {γ : Type*} [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {x : ℝ} (Z : ℕ → γ) (b : γ) :
    ∫ n, (Z ⁻¹' ({b} : Set γ)).indicator (fun _ ↦ (1 : ℂ)) n ∂(logProbMeasure x) =
      ((((logProbMeasure x).map Z).real {b} : ℝ) : ℂ) := by
  rw [integral_indicator_const _ (Measurable.of_discrete (measurableSet_singleton b)),
    Complex.real_smul, mul_one, Measure.real, Measure.real,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton b)]

private lemma abs_map_shift_singleton_sub_le {γ : Type*} [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {x : ℝ} (hx : 1 ≤ x) (Z : ℕ → γ) (s : ℕ) (b : γ) :
    |((logProbMeasure x).map (fun n ↦ Z (n + s))).real {b} -
      ((logProbMeasure x).map Z).real {b}| ≤ 2 * (harmonic s : ℝ) / logHarmonicSum x := by
  let g : ℕ → ℂ := (Z ⁻¹' ({b} : Set γ)).indicator (fun _ ↦ (1 : ℂ))
  have hg : ∀ n, ‖g n‖ ≤ 1 := fun n ↦ by
    dsimp only [g, Set.indicator]; split_ifs <;> simp
  have hbound := norm_integral_shift_sub_logProbMeasure_le_harmonic hx s g zero_le_one hg
  have hshift_fn : (fun n : ℕ ↦ g (n + s)) =
      ((fun n ↦ Z (n + s)) ⁻¹' ({b} : Set γ)).indicator (fun _ ↦ (1 : ℂ)) := rfl
  rw [hshift_fn, integral_indicator_eq_map_real (fun n ↦ Z (n + s)) b,
    integral_indicator_eq_map_real Z b, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, mul_one] at hbound
  exact hbound

private lemma abs_map_modResidue_singleton_sub_inv_le {Q : ℕ} (hQ : 1 ≤ Q)
    (r : Fin (max Q 1)) {x : ℝ} (hx : 1 ≤ x) :
    |((logProbMeasure x).map (modResidue Q)).real {r} - 1 / (Q : ℝ)| ≤
      2 * (Real.log (Q : ℝ) + 1) / logHarmonicSum x := by
  have hP : IsProbabilityMeasure (logProbMeasure x) := isProbabilityMeasure_logProbMeasure hx
  have hL : 0 < logHarmonicSum x := logHarmonicSum_pos hx
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQC : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let g : ℕ → ℂ := (modResidue Q ⁻¹' ({r} : Set (Fin (max Q 1)))).indicator (fun _ ↦ (1 : ℂ))
  have hg : ∀ n, ‖g n‖ ≤ 1 := fun n ↦ by dsimp only [g, Set.indicator]; split_ifs <;> simp
  have hsum_one : ∀ n : ℕ, ∑ s : Fin Q, g (n + s.1) = 1 := fun n ↦ by
    have hrQ : r.1 < Q := by have := r.2; have : max Q 1 = Q := max_eq_left hQ; omega
    let s0 : Fin Q := ⟨(r.1 + Q - n % Q) % Q, Nat.mod_lt _ (by omega)⟩
    have hs0 : modResidue Q (n + s0.1) = r := by
      apply Fin.ext; rw [modResidue_val hQ]
      have hnm : n % Q < Q := Nat.mod_lt n (by omega)
      calc (n + (r.1 + Q - n % Q) % Q) % Q
          = ((r.1 + Q - n % Q) % Q + n) % Q := by rw [add_comm]
        _ = ((r.1 + Q - n % Q) + n) % Q := Nat.mod_add_mod _ _ _
        _ = (n + (r.1 + Q - n % Q)) % Q := by rw [add_comm]
        _ = (n % Q + (r.1 + Q - n % Q)) % Q := (Nat.mod_add_mod _ _ _).symm
        _ = (r.1 + Q) % Q := by rw [show n % Q + (r.1 + Q - n % Q) = r.1 + Q by omega]
        _ = r.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hrQ]
    rw [Finset.sum_eq_single s0]
    · simp [g, hs0]
    · intro s _ hne
      refine Set.indicator_of_notMem (fun hmem ↦ hne (Fin.ext ?_)) _
      have h1 : (n + s.1) % Q = r.1 := by
        have := congrArg Fin.val hmem; rwa [modResidue_val hQ] at this
      have h2 : (n + s0.1) % Q = r.1 := by
        have := congrArg Fin.val hs0; rwa [modResidue_val hQ] at this
      have hmod : s.1 ≡ s0.1 [MOD Q] :=
        Nat.ModEq.add_left_cancel' n (show (n + s.1) % Q = (n + s0.1) % Q from h1.trans h2.symm)
      rw [Nat.ModEq, Nat.mod_eq_of_lt s.2, Nat.mod_eq_of_lt s0.2] at hmod; exact hmod
    · intro hm; exact absurd (Finset.mem_univ s0) hm
  have hint_sum : ∑ s : Fin Q, ∫ n, g (n + s.1) ∂(logProbMeasure x) = 1 := by
    have h1 : ∑ s : Fin Q, ∫ n, g (n + s.1) ∂(logProbMeasure x) =
        ∫ n, (∑ s : Fin Q, g (n + s.1)) ∂(logProbMeasure x) := by
      simp_rw [integral_logProbMeasure_complex, Finset.sum_div, ← Finset.mul_sum]
      congr 1; exact Finset.sum_comm
    rw [h1]; simp_rw [hsum_one]; rw [integral_const, probReal_univ, one_smul]
  have hdiff : (1 / (Q : ℂ)) - ∫ n, g n ∂(logProbMeasure x) =
      (1 / (Q : ℂ)) * ∑ s : Fin Q,
        ((∫ n, g (n + s.1) ∂(logProbMeasure x)) - (∫ n, g n ∂(logProbMeasure x))) := by
    rw [Finset.sum_sub_distrib, hint_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]; field_simp [hQC]
  have hnorm : ‖(1 / (Q : ℂ)) - ∫ n, g n ∂(logProbMeasure x)‖ ≤
      2 * (Real.log (Q : ℝ) + 1) / logHarmonicSum x := by
    rw [hdiff, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hsum_b : ∑ s : Fin Q, ‖(∫ n, g (n + s.1) ∂(logProbMeasure x)) -
          (∫ n, g n ∂(logProbMeasure x))‖ ≤
        ∑ _s : Fin Q, (2 * (Real.log (Q : ℝ) + 1) / logHarmonicSum x) :=
      Finset.sum_le_sum fun s _ ↦ by
        have h1 := norm_integral_shift_sub_logProbMeasure_le_harmonic hx s.1 g zero_le_one hg
        have h2 := harmonic_real_mono s.2.le
        have h3 := harmonic_le_one_add_log Q
        exact h1.trans (div_le_div_of_nonneg_right (by linarith) hL.le)
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hsum_b) (by positivity)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hQpos.ne']
  rw [integral_indicator_eq_map_real (modResidue Q) r] at hnorm
  rw [show (1 / (Q : ℂ)) - ((((logProbMeasure x).map (modResidue Q)).real {r} : ℝ) : ℂ) =
      (((1 / (Q : ℝ) - ((logProbMeasure x).map (modResidue Q)).real {r} : ℝ)) : ℂ) by
    push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at hnorm
  exact hnorm

private lemma exists_crtEquiv {r : ℕ} (p : Fin r → ℕ) (hinj : Function.Injective p)
    (hprime : ∀ i, (p i).Prime) :
    1 ≤ ∏ i : Fin r, p i ∧
      ∃ e : Fin (max (∏ i : Fin r, p i) 1) ≃ (∀ i : Fin r, Fin (max (p i) 1)),
        ∀ n : ℕ, e (modResidue (∏ i : Fin r, p i) n) = fun i ↦ modResidue (p i) n := by
  set Q : ℕ := ∏ i : Fin r, p i
  have hQ1 : 1 ≤ Q := Finset.prod_pos fun i _ ↦ (hprime i).pos
  let φ : Fin (max Q 1) → (∀ i : Fin r, Fin (max (p i) 1)) :=
    fun a i ↦ modResidue (p i) a.1
  have hφ_comp : ∀ n : ℕ, φ (modResidue Q n) = fun i ↦ modResidue (p i) n := fun n ↦ by
    funext i; apply Fin.ext
    rw [modResidue_val (hprime i).one_lt.le, modResidue_val (hprime i).one_lt.le,
      modResidue_val hQ1]
    exact Nat.mod_mod_of_dvd n (Finset.dvd_prod_of_mem p (Finset.mem_univ i))
  have hprod_dvd : ∀ s : Finset (Fin r), ∀ n : ℕ, (∀ i ∈ s, p i ∣ n) → (∏ i ∈ s, p i) ∣ n := by
    intro s n hdiv
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [Finset.prod_cons]
      refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (hdiv a (Finset.mem_cons_self a t))
        (ih fun i hi ↦ hdiv i (Finset.mem_cons_of_mem hi))
      exact Nat.Coprime.prod_right fun i hi ↦
        (Nat.coprime_primes (hprime a) (hprime i)).mpr (fun heq ↦ ha (hinj heq ▸ hi))
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    have hmod : ∀ i : Fin r, a.1 % p i = b.1 % p i := fun i ↦ by
      have hi := congrArg (fun g ↦ (g i).1) hab
      simpa only [φ, modResidue_val (hprime i).one_lt.le] using hi
    have hdvd_diff : ∀ {u v : ℕ}, u ≤ v → (∀ i : Fin r, u % p i = v % p i) → Q ∣ v - u :=
      fun huv hmv ↦ hprod_dvd Finset.univ _ fun i _ ↦ (Nat.modEq_iff_dvd' huv).mp (hmv i)
    have haQ : a.1 < Q := by have := a.2; have : max Q 1 = Q := max_eq_left hQ1; omega
    have hbQ : b.1 < Q := by have := b.2; have : max Q 1 = Q := max_eq_left hQ1; omega
    apply Fin.ext
    rcases le_total a.1 b.1 with hle | hle
    · rcases eq_or_ne (b.1 - a.1) 0 with h0 | hne
      · omega
      · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (hdvd_diff hle hmod); omega
    · rcases eq_or_ne (a.1 - b.1) 0 with h0 | hne
      · omega
      · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne)
          (hdvd_diff hle (fun i ↦ (hmod i).symm)); omega
  have hcard : Fintype.card (Fin (max Q 1)) = Fintype.card (∀ i : Fin r, Fin (max (p i) 1)) := by
    rw [Fintype.card_fin, Fintype.card_pi, max_eq_left hQ1]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [Fintype.card_fin, max_eq_left (hprime i).one_lt.le]
  exact ⟨hQ1, Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨hφ_inj, hcard⟩), hφ_comp⟩

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma multiInfo_ne_top_and_toReal_fin :
    ∀ (r : ℕ) {β : Fin r → Type*} [∀ i, Fintype (β i)] [∀ i, MeasurableSpace (β i)]
      [∀ i, MeasurableSingletonClass (β i)]
      (μ : Measure (∀ i : Fin r, β i)) [IsProbabilityMeasure μ],
      multiInfo μ ≠ ∞ ∧
        (multiInfo μ).toReal =
          (∑ i : Fin r, shannonEntropyReal (μ.map (Function.eval i))) - shannonEntropyReal μ
  | 0, β, _, _, _, μ, _ => by
    have huniq : Unique (∀ i : Fin 0, β i) := inferInstance
    have heq_prob : ∀ ν : Measure (∀ i : Fin 0, β i), IsProbabilityMeasure ν → μ = ν :=
      fun ν _ ↦ by
        ext s _; rcases s.eq_empty_or_nonempty with rfl | hne
        · simp
        · rw [Subsingleton.eq_univ_of_nonempty hne, measure_univ, measure_univ]
    have hmi : multiInfo μ = 0 := multiInfo_eq_zero_iff.mpr (heq_prob _ inferInstance)
    refine ⟨by simp [hmi], ?_⟩
    rw [hmi, ENNReal.toReal_zero, Finset.univ_eq_empty, Finset.sum_empty,
      heq_prob (Measure.dirac default) inferInstance, shannonEntropyReal_dirac, sub_self]
  | r + 1, β, _, _, _, μ, _ => by
    let e := MeasurableEquiv.piFinSuccAbove β 0; let ρ := μ.map e
    have hfst : ρ.fst = μ.map (Function.eval 0) := by
      rw [Measure.fst, Measure.map_map measurable_fst e.measurable]; rfl
    have hsnd_eval : ∀ j : Fin r,
        ρ.snd.map (Function.eval j) = μ.map (Function.eval (Fin.succAbove 0 j)) := fun j ↦ by
      rw [Measure.snd, Measure.map_map (measurable_pi_apply j) measurable_snd,
        Measure.map_map ((measurable_pi_apply j).comp measurable_snd) e.measurable]; rfl
    have hpi_μ : (Measure.pi fun i ↦ μ.map (Function.eval i)).map e =
        ρ.fst.prod (Measure.pi fun j : Fin r ↦ ρ.snd.map (Function.eval j)) := by
      rw [(measurePreserving_piFinSuccAbove (fun i ↦ μ.map (Function.eval i)) 0).map_eq, hfst]
      congr 2; funext j; exact (hsnd_eval j).symm
    have hmi_eq : multiInfo μ = mutualInfo ρ + multiInfo ρ.snd := by
      rw [multiInfo_def, ← klDiv_map_measurableEquiv μ _ e, hpi_μ,
        klDiv_fst_prod_eq_mutualInfo_add, ← multiInfo_def]
    have hfin_ρ : mutualInfo ρ ≠ ∞ := mutualInfo_ne_top_of_fintype ρ
    obtain ⟨hfin_snd, htoReal_snd⟩ := multiInfo_ne_top_and_toReal_fin r ρ.snd
    refine ⟨by rw [hmi_eq]; exact ENNReal.add_ne_top.mpr ⟨hfin_ρ, hfin_snd⟩, ?_⟩
    rw [hmi_eq, ENNReal.toReal_add hfin_ρ hfin_snd, toReal_mutualInfo_eq ρ, htoReal_snd, hfst,
      show shannonEntropyReal ρ = shannonEntropyReal μ from shannonEntropyReal_map_equiv e μ,
      Fin.sum_univ_succAbove _ 0]
    simp_rw [hsnd_eval]; ring

private lemma exists_delta_shannonEntropyReal_sub_le (γ : Type*) [Fintype γ] [MeasurableSpace γ]
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (μ ν : Measure γ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      (∀ a : γ, |μ.real {a} - ν.real {a}| < δ) →
        |shannonEntropyReal μ - shannonEntropyReal ν| ≤ τ := by
  set c : ℕ := max (Fintype.card γ) 1
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
  have huc : UniformContinuousOn Real.negMulLog (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_negMulLog.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp huc (τ / (c : ℝ)) (div_pos hτ hc_pos)
  refine ⟨δ, hδ, fun μ ν _ _ hclose ↦ ?_⟩
  rw [shannonEntropyReal_def, shannonEntropyReal_def, ← Finset.sum_sub_distrib]
  have hmem : ∀ (ρ : Measure γ) [IsProbabilityMeasure ρ] (a : γ),
      ρ.real {a} ∈ Set.Icc (0 : ℝ) 1 := fun ρ _ a ↦
    ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  calc |∑ a : γ, (Real.negMulLog (μ.real {a}) - Real.negMulLog (ν.real {a}))|
      ≤ ∑ a : γ, |Real.negMulLog (μ.real {a}) - Real.negMulLog (ν.real {a})| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : γ, (τ / (c : ℝ)) := Finset.sum_le_sum fun a _ ↦ by
        have hlt := h _ (hmem μ a) _ (hmem ν a) (by rw [Real.dist_eq]; exact hclose a)
        rw [Real.dist_eq] at hlt; exact hlt.le
    _ = (Fintype.card γ : ℝ) * (τ / (c : ℝ)) := by simp [nsmul_eq_mul]
    _ ≤ (c : ℝ) * (τ / (c : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left _ _) (by positivity)
    _ = τ := mul_div_cancel₀ τ hc_pos.ne'

/-- **CRT multi-information vanishing**: for any finite family of distinct primes $p_1, \dots, p_r$
and any $\tau > 0$, there exists $X_{\mathrm{mi}} \ge 2$ such that for all $x \ge X_{\mathrm{mi}}$
the multi-information of $(n \bmod p_1, \dots, n \bmod p_r)$ under `logProbMeasure x` is at most
$\tau$. -/
theorem exists_threshold_multiInfo_le {r : ℕ} (p : Fin r → ℕ)
    (hinj : Function.Injective p) (hprime : ∀ i, (p i).Prime) {τ : ℝ} (hτ : 0 < τ) :
    ∃ X_mi : ℝ, 2 ≤ X_mi ∧ ∀ x : ℝ, X_mi ≤ x →
      (multiInfo ((logProbMeasure x).map (fun n (i : Fin r) ↦ modResidue (p i) n))).toReal ≤
        τ := by
  let Γ := ∀ i : Fin r, Fin (max (p i) 1)
  let Q : ℕ := ∏ i : Fin r, p i
  obtain ⟨hQ1, e, he⟩ := exists_crtEquiv p hinj hprime
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcardΓ : Fintype.card Γ = Q := by
    rw [Fintype.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [Fintype.card_fin, max_eq_left (hprime i).one_lt.le]
  have hΓ_ne : Nonempty Γ := Fintype.card_pos_iff.mp (by rw [hcardΓ]; omega)
  let uΓ : Measure Γ := (PMF.uniformFintype Γ).toMeasure
  have huΓ_real : ∀ w : Γ, uΓ.real {w} = 1 / (Q : ℝ) := fun w ↦ by
    dsimp only [uΓ]
    rw [Measure.real, PMF.toMeasure_apply_singleton _ w (measurableSet_singleton w),
      PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcardΓ, one_div]
  have huΓ_ent : shannonEntropyReal uΓ = Real.log (Q : ℝ) := by
    rw [shannonEntropyReal_def]; simp_rw [huΓ_real]
    rw [Finset.sum_const, Finset.card_univ, hcardΓ, nsmul_eq_mul, Real.negMulLog, one_div,
      Real.log_inv]; field_simp [hQpos.ne']
  obtain ⟨δ, hδ, hclose⟩ := exists_delta_shannonEntropyReal_sub_le Γ hτ
  refine ⟨max 2 (Real.exp (2 * (Real.log (Q : ℝ) + 1) / δ + 1)), le_max_left _ _, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx; have hx1 : 1 ≤ x := by linarith
  have hP : IsProbabilityMeasure (logProbMeasure x) := isProbabilityMeasure_logProbMeasure hx1
  let W : ℕ → Γ := fun n i ↦ modResidue (p i) n
  let μW : Measure Γ := (logProbMeasure x).map W
  have hμW_prob : IsProbabilityMeasure μW :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have hLpos : 0 < logHarmonicSum x := logHarmonicSum_pos hx1
  have herr_lt : 2 * (Real.log (Q : ℝ) + 1) / logHarmonicSum x < δ := by
    have hlog_ge : 2 * (Real.log (Q : ℝ) + 1) / δ + 1 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx)
      rwa [Real.log_exp] at this
    have hLgt : 2 * (Real.log (Q : ℝ) + 1) / δ < logHarmonicSum x := by
      linarith [log_le_logHarmonicSum (by linarith : (0 : ℝ) ≤ x)]
    rw [div_lt_iff₀ hLpos]; linarith [(div_lt_iff₀ hδ).mp hLgt]
  have hpt : ∀ w : Γ, |μW.real {w} - uΓ.real {w}| < δ := fun w ↦ by
    rw [huΓ_real w]
    have hmap_eq : μW.real {w} = ((logProbMeasure x).map (modResidue Q)).real {e.symm w} := by
      rw [Measure.real, Measure.real]; dsimp only [μW]
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton w),
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton (e.symm w))]
      congr 2; ext n
      simp only [Set.mem_preimage, Set.mem_singleton_iff, W, ← he n, e.eq_symm_apply]; rfl
    rw [hmap_eq]
    exact (abs_map_modResidue_singleton_sub_inv_le hQ1 (e.symm w) hx1).trans_lt herr_lt
  have hent_close : |shannonEntropyReal μW - Real.log (Q : ℝ)| ≤ τ := by
    rw [← huΓ_ent]; exact hclose μW uΓ hpt
  have hmi_eq := (multiInfo_ne_top_and_toReal_fin r μW).2
  have hmarg_le : ∑ i : Fin r, shannonEntropyReal (μW.map (Function.eval i)) ≤
      Real.log (Q : ℝ) := by
    rw [show Real.log (Q : ℝ) = ∑ i : Fin r, Real.log (p i : ℝ) by
      dsimp only [Q]; rw [Nat.cast_prod, Real.log_prod fun i _ ↦
        Nat.cast_ne_zero.mpr (hprime i).ne_zero]]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have : IsProbabilityMeasure (μW.map (Function.eval i)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
    exact (shannonEntropyReal_le_log_card _).trans_eq (by
      rw [Fintype.card_fin, max_eq_left (hprime i).one_lt.le])
  linarith [(abs_le.mp hent_close).1]

/-- **Uniform shift-invariance of conditional entropy under `logProbMeasure`**: for any finite
alphabet $A$, block length $B$, modulus tuple $p$, shift bound $S_{\max}$, and $\tau > 0$, there
exists $X_{\mathrm{sh}} \ge 2$ (independent of $q : \mathbb{N} \to A$) such that shifting a
length-$B$ block by any $s \le S_{\max}$ increases conditional entropy given
$(n \bmod p_1, \dots, n \bmod p_r)$ by at most $\tau$ for all $x \ge X_{\mathrm{sh}}$. -/
theorem exists_threshold_condEntropy_shift_le
    (A : Type*) [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (B r : ℕ) (p : Fin r → ℕ) (hp1 : ∀ i, 1 ≤ p i) (S_max : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ X_sh : ℝ, 2 ≤ X_sh ∧
      ∀ (q : ℕ → A) (s : ℕ), s ≤ S_max → ∀ x : ℝ, X_sh ≤ x →
        condEntropyRVReal (fun n (i : Fin B) ↦ q (n + (s + i.1)))
          (fun n (i : Fin r) ↦ modResidue (p i) n) (logProbMeasure x) ≤
        condEntropyRVReal (fun n (i : Fin B) ↦ q (n + i.1))
          (fun n (i : Fin r) ↦ modResidue (p i) n) (logProbMeasure x) + τ := by
  let Γ := ∀ i : Fin r, Fin (max (p i) 1)
  obtain ⟨δ₁, hδ₁, hclose₁⟩ :=
    exists_delta_shannonEntropyReal_sub_le ((Fin B → A) × Γ) (half_pos hτ)
  obtain ⟨δ₂, hδ₂, hclose₂⟩ := exists_delta_shannonEntropyReal_sub_le Γ (half_pos hτ)
  set δ : ℝ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set H_s : ℝ := (harmonic S_max : ℝ)
  refine ⟨max 2 (Real.exp (2 * H_s / δ + 1)), le_max_left _ _, fun q s hs x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx; have hx1 : 1 ≤ x := by linarith
  have hP : IsProbabilityMeasure (logProbMeasure x) := isProbabilityMeasure_logProbMeasure hx1
  have hLpos : 0 < logHarmonicSum x := logHarmonicSum_pos hx1
  have herr_lt : 2 * (harmonic s : ℝ) / logHarmonicSum x < δ := by
    have hlog_ge : 2 * H_s / δ + 1 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx)
      rwa [Real.log_exp] at this
    have hLgt : 2 * H_s / δ < logHarmonicSum x := by
      linarith [log_le_logHarmonicSum (by linarith : (0 : ℝ) ≤ x)]
    have h1 : 2 * H_s / logHarmonicSum x < δ := by
      rw [div_lt_iff₀ hLpos]; linarith [(div_lt_iff₀ hδ).mp hLgt]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (harmonic_real_mono hs) zero_le_two) hLpos.le).trans_lt h1
  let W : ℕ → Γ := fun n i ↦ modResidue (p i) n
  let X0 : ℕ → (Fin B → A) := fun n i ↦ q (n + i.1)
  let σ : Γ ≃ᵐ Γ :=
    ⟨{ toFun := fun w i ↦ ⟨((w i).1 + s) % max (p i) 1,
          Nat.mod_lt _ (lt_max_of_lt_right Nat.zero_lt_one)⟩
       invFun := fun w i ↦ ⟨((w i).1 + (max (p i) 1 - s % max (p i) 1)) % max (p i) 1,
          Nat.mod_lt _ (lt_max_of_lt_right Nat.zero_lt_one)⟩
       left_inv := fun w ↦ by
          funext i; apply Fin.ext; dsimp only
          set m := max (p i) 1
          have hm : 0 < m := lt_max_of_lt_right Nat.zero_lt_one
          have hsm : s % m < m := Nat.mod_lt s hm
          have h1 : ((w i).1 + s) % m + (m - s % m) ≡ (w i).1 + (s % m + (m - s % m)) [MOD m] :=
            ((Nat.mod_modEq _ m).add_right _).trans <| by
              rw [Nat.add_assoc]
              exact Nat.ModEq.add_left _ ((Nat.mod_modEq s m).symm.add_right _)
          rw [Nat.add_sub_cancel' hsm.le, Nat.ModEq, Nat.add_mod_right,
            Nat.mod_eq_of_lt (w i).2] at h1
          exact h1
       right_inv := fun w ↦ by
          funext i; apply Fin.ext; dsimp only
          set m := max (p i) 1
          have hm : 0 < m := lt_max_of_lt_right Nat.zero_lt_one
          have hsm : s % m < m := Nat.mod_lt s hm
          have h1 : ((w i).1 + (m - s % m)) % m + s ≡ (w i).1 + ((m - s % m) + s % m) [MOD m] :=
            ((Nat.mod_modEq _ m).add_right _).trans <| by
              rw [Nat.add_assoc]
              exact Nat.ModEq.add_left _ (Nat.ModEq.add_left _ (Nat.mod_modEq s m).symm)
          rw [Nat.sub_add_cancel hsm.le, Nat.ModEq, Nat.add_mod_right,
            Nat.mod_eq_of_lt (w i).2] at h1
          exact h1 },
      Measurable.of_discrete, Measurable.of_discrete⟩
  have hσW : σ ∘ W = fun n ↦ W (n + s) := by
    funext n i; apply Fin.ext
    change ((modResidue (p i) n).1 + s) % max (p i) 1 = (modResidue (p i) (n + s)).1
    rw [modResidue_val (hp1 i), modResidue_val (hp1 i), max_eq_left (hp1 i)]
    exact Nat.mod_add_mod n (p i) s
  have hXs_eq : (fun n (i : Fin B) ↦ q (n + (s + i.1))) = fun n ↦ X0 (n + s) := by
    funext n i; dsimp only [X0]; rw [add_assoc]
  have hcond_eq : condEntropyRVReal (fun n (i : Fin B) ↦ q (n + (s + i.1))) W (logProbMeasure x) =
      shannonEntropyRVReal (fun n ↦ (X0 (n + s), W (n + s))) (logProbMeasure x) -
      shannonEntropyRVReal (fun n ↦ W (n + s)) (logProbMeasure x) := by
    rw [← condEntropyRVReal_comp_equiv_right σ Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable, hσW, hXs_eq]
    linarith [shannonEntropyRVReal_prod_eq_right (P := logProbMeasure x)
      (U := fun n ↦ X0 (n + s)) (V := fun n ↦ W (n + s))
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  have hcond0_eq : condEntropyRVReal X0 W (logProbMeasure x) =
      shannonEntropyRVReal (fun n ↦ (X0 n, W n)) (logProbMeasure x) -
      shannonEntropyRVReal W (logProbMeasure x) := by
    linarith [shannonEntropyRVReal_prod_eq_right (P := logProbMeasure x) (U := X0) (V := W)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  have hprob1 : IsProbabilityMeasure ((logProbMeasure x).map fun n ↦ (X0 (n + s), W (n + s))) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have hprob2 : IsProbabilityMeasure ((logProbMeasure x).map fun n ↦ (X0 n, W n)) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have hprob3 : IsProbabilityMeasure ((logProbMeasure x).map fun n ↦ W (n + s)) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have hprob4 : IsProbabilityMeasure ((logProbMeasure x).map W) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have hdiff1 := hclose₁ ((logProbMeasure x).map fun n ↦ (X0 (n + s), W (n + s)))
    ((logProbMeasure x).map fun n ↦ (X0 n, W n)) fun z ↦
      (abs_map_shift_singleton_sub_le hx1 (fun n ↦ (X0 n, W n)) s z).trans_lt
        (herr_lt.trans_le (min_le_left _ _))
  have hdiff2 := hclose₂ ((logProbMeasure x).map fun n ↦ W (n + s)) ((logProbMeasure x).map W)
    fun w ↦ (abs_map_shift_singleton_sub_le hx1 W s w).trans_lt
      (herr_lt.trans_le (min_le_right _ _))
  rw [← shannonEntropyRVReal_def, ← shannonEntropyRVReal_def] at hdiff1 hdiff2
  change condEntropyRVReal (fun n (i : Fin B) ↦ q (n + (s + i.1))) W (logProbMeasure x) ≤
    condEntropyRVReal X0 W (logProbMeasure x) + τ
  linarith [(abs_le.mp hdiff1).2, (abs_le.mp hdiff2).1]

end CRTAndShiftInvariance

end PaperLib.Pretentious
