module

public import PaperLib.Analysis.Fourier.ShiftInvariantSampling.BeurlingDensity
public import PaperLib.Analysis.Fourier.ShiftInvariantSampling.GaussianSpace

import Mathlib.Analysis.Complex.JensenFormula

/-!
# Supercritical Zero-Density Uniqueness for Gaussian Shift-Invariant Series

Supercritical zero-density uniqueness above the critical linear Beurling threshold `β⁻¹` for
Gaussian shift-invariant series with polynomially growing coefficients, proved via the `1`-periodic
Gaussian-Fourier entire factorization and Jensen's formula on large disks.

## Main declarations

- `PaperLib.Real.eq_zero_of_gaussianShiftSeries_eq_zero_on`: supercritical zero-density uniqueness
  for `PaperLib.Real.gaussianShiftSeries` with polynomial-growth coefficients when
  `ENNReal.ofReal β⁻¹ < PaperLib.Real.lowerBeurlingDensity Γ`.
- `PaperLib.Real.gaussianShiftSeries_eq_of_eqOn`: uniqueness of polynomial-growth coefficient
  sequences from agreement on a supercritical set `Γ ⊆ ℝ`.
- `PaperLib.Real.gaussianShiftSeries_inj_memℓp`: injectivity of
  `PaperLib.Real.gaussianShiftSeries β lam` on `ℓ^∞(ℤ)`.

## References

- K. Gröchenig, J. L. Romero, and J. Stöckler, *Sampling theorems for shift-invariant spaces,
  Gabor frames, and totally positive functions*, Invent. Math. **211** (2018), no. 3,
  1119–1148, `doi:10.1007/s00222-017-0760-2`.
- B. Ya. Levin, *Distribution of Zeros of Entire Functions*, Translations of Mathematical
  Monographs, vol. 5, American Mathematical Society, 1964, `doi:10.1090/mmono/005`.
- P. Koosis, *The Logarithmic Integral I*, Cambridge Studies in Advanced Mathematics, vol. 12,
  Cambridge University Press, 1988, `doi:10.1017/cbo9780511566196`.
-/

public section

open _root_.Complex _root_.Real Filter MeasureTheory MeromorphicOn Metric Set
open PaperLib.Complex
open scoped ENNReal Topology

namespace PaperLib.Real

/-! ### 1. Periodic Zero Lattice and Local Interval Finiteness -/

private lemma one_le_divisor_closedBall_of_eq_zero {g : ℂ → ℂ} {R : ℝ}
    (hg : AnalyticOnNhd ℂ g Set.univ) (hg0 : g 0 ≠ 0) {u : ℂ}
    (huR : u ∈ Metric.closedBall 0 R) (hu0 : g u = 0) :
    1 ≤ MeromorphicOn.divisor g (Metric.closedBall 0 R) u := by
  have hball : AnalyticOnNhd ℂ g (Metric.closedBall 0 R) := hg.mono (Set.subset_univ _)
  rw [hball.divisor_apply huR]
  have h_ne_top : analyticOrderAt g u ≠ ⊤ := by
    intro htop
    have hev : g =ᶠ[𝓝 u] 0 := analyticOrderAt_eq_top.mp htop
    exact hg0 (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ u) hev (Set.mem_univ 0))
  have h_ne_zero : analyticOrderAt g u ≠ 0 := by
    intro h0
    exact ((hg u (Set.mem_univ u)).analyticOrderAt_eq_zero.mp h0) hu0
  cases hord : analyticOrderAt g u with
  | top => exact absurd hord h_ne_top
  | coe n =>
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun hn0 ↦ h_ne_zero (by simp [hord, hn0])
    simpa using hn

private noncomputable def fourierZeroMap (lam : ℝ) (w₀ : ℂ) (p : ℤ × ℝ) : ℂ :=
  ((p.1 : ℝ) - w₀.re : ℝ) + _root_.Complex.I * (-((lam / _root_.Real.pi) * p.2 + w₀.im) : ℝ)

private lemma fourierZeroMap_re (lam : ℝ) (w₀ : ℂ) (p : ℤ × ℝ) :
    (fourierZeroMap lam w₀ p).re = (p.1 : ℝ) - w₀.re := by
  simp [fourierZeroMap]

private lemma fourierZeroMap_im (lam : ℝ) (w₀ : ℂ) (p : ℤ × ℝ) :
    (fourierZeroMap lam w₀ p).im = -((lam / _root_.Real.pi) * p.2 + w₀.im) := by
  simp [fourierZeroMap]

private lemma norm_sq_fourierZeroMap (lam : ℝ) (w₀ : ℂ) (p : ℤ × ℝ) :
    ‖fourierZeroMap lam w₀ p‖ ^ 2 =
      ((p.1 : ℝ) - w₀.re) ^ 2 + ((lam / _root_.Real.pi) * p.2 + w₀.im) ^ 2 := by
  rw [_root_.Complex.sq_norm, _root_.Complex.normSq_apply, fourierZeroMap_re, fourierZeroMap_im]
  ring

private lemma fourierZeroMap_injective {lam : ℝ} (hlam : 0 < lam) (w₀ : ℂ) :
    Function.Injective (fourierZeroMap lam w₀) := by
  rintro ⟨m₁, x₁⟩ ⟨m₂, x₂⟩ heq
  have hre : (m₁ : ℝ) - w₀.re = (m₂ : ℝ) - w₀.re := by
    simpa [fourierZeroMap_re] using congrArg _root_.Complex.re heq
  have him : -((lam / _root_.Real.pi) * x₁ + w₀.im) = -((lam / _root_.Real.pi) * x₂ + w₀.im) := by
    simpa [fourierZeroMap_im] using congrArg _root_.Complex.im heq
  have hm : m₁ = m₂ := Int.cast_injective (α := ℝ) (by linarith)
  have hcoef : lam / _root_.Real.pi ≠ 0 := div_ne_zero hlam.ne' _root_.Real.pi_ne_zero
  have hx : x₁ = x₂ := mul_left_cancel₀ hcoef (by linarith)
  exact Prod.ext hm hx

private lemma eval_shifted_fourier_at_fourierZeroMap {lam : ℝ} (hlam : 0 < lam)
    {c : ℤ → ℂ} (hc : PaperLib.Complex.HasPolyGrowthSeq c) (w₀ : ℂ) {x : ℝ}
    (hx : gaussianShiftSeries 1 lam c x = 0) (m : ℤ) :
    PaperLib.Complex.gaussianFourierEntire lam c (fourierZeroMap lam w₀ (m, x) + w₀) = 0 := by
  have hent : PaperLib.Complex.gaussianShiftEntire 1 lam c (x : ℂ) = 0 := by
    rw [PaperLib.Complex.gaussianShiftEntire_ofReal, hx]
  rw [PaperLib.Complex.gaussianShiftEntire_eq_exp_mul_gaussianFourierEntire
    zero_lt_one hlam hc] at hent
  have hexp_ne : _root_.Complex.exp (-(lam : ℂ) * (x : ℂ) ^ 2) ≠ 0 := _root_.Complex.exp_ne_zero _
  have hC0 : PaperLib.Complex.gaussianFourierEntire lam c
      (((lam / _root_.Real.pi : ℝ) : ℂ) * (-_root_.Complex.I * (x : ℂ))) = 0 := by
    have hmul := (mul_eq_zero.mp hent).resolve_left hexp_ne
    simpa using hmul
  have harg : fourierZeroMap lam w₀ (m, x) + w₀ =
      (((lam / _root_.Real.pi : ℝ) : ℂ) * (-_root_.Complex.I * (x : ℂ))) + (m : ℂ) := by
    apply _root_.Complex.ext
    · simp [fourierZeroMap_re]
    · simp [fourierZeroMap_im]
  rw [harg, PaperLib.Complex.gaussianFourierEntire_add_intCast, hC0]

private lemma analyticOnNhd_shifted_fourier {lam : ℝ} (hlam : 0 < lam)
    {c : ℤ → ℂ} (hc : PaperLib.Complex.HasPolyGrowthSeq c) (w₀ : ℂ) :
    AnalyticOnNhd ℂ (fun w ↦ PaperLib.Complex.gaussianFourierEntire lam c (w + w₀)) Set.univ :=
  analyticOnNhd_univ_iff_differentiable.mpr
    ((PaperLib.Complex.differentiable_gaussianFourierEntire hlam hc).comp
      (differentiable_id.add_const w₀))

private lemma finite_inter_Icc_of_shifted_fourier_ne_zero {lam : ℝ} (hlam : 0 < lam)
    {c : ℤ → ℂ} (hc : PaperLib.Complex.HasPolyGrowthSeq c) {w₀ : ℂ}
    (hw₀ : PaperLib.Complex.gaussianFourierEntire lam c w₀ ≠ 0) {Γ : Set ℝ}
    (hzero : ∀ γ ∈ Γ, gaussianShiftSeries 1 lam c γ = 0) (x r : ℝ) :
    (Γ ∩ Set.Icc (x - r) (x + r)).Finite := by
  rcases lt_or_ge r 0 with hr | hr
  · have hemp : Set.Icc (x - r) (x + r) = ∅ := Set.Icc_eq_empty (by linarith)
    simp [hemp]
  · let g : ℂ → ℂ := fun w ↦ PaperLib.Complex.gaussianFourierEntire lam c (w + w₀)
    have hg_an : AnalyticOnNhd ℂ g Set.univ := analyticOnNhd_shifted_fourier hlam hc w₀
    have hg0 : g 0 ≠ 0 := by simpa [g] using hw₀
    let B : ℝ := |w₀.re| + (lam / _root_.Real.pi) * (|x| + r) + |w₀.im| + 1
    let φ : ℝ → ℂ := fun y ↦ fourierZeroMap lam w₀ (0, y)
    have hφ_inj : Function.Injective φ := fun y₁ y₂ h ↦
      congrArg Prod.snd (fourierZeroMap_injective hlam w₀ h)
    have hD_fin : (MeromorphicOn.divisor g (Metric.closedBall 0 B)).support.Finite :=
      (MeromorphicOn.divisor g (Metric.closedBall 0 B)).finiteSupport (isCompact_closedBall 0 B)
    refine (hD_fin.subset ?_).of_finite_image hφ_inj.injOn
    rintro _ ⟨y, ⟨hyΓ, hy1, hy2⟩, rfl⟩
    have hy_abs : |y| ≤ |x| + r := abs_le.mpr ⟨by linarith [neg_abs_le x],
      by linarith [le_abs_self x]⟩
    have hnorm : ‖φ y‖ ≤ B := by
      have hsq : ‖φ y‖ ^ 2 ≤ B ^ 2 := by
        simp only [φ, norm_sq_fourierZeroMap, Int.cast_zero]
        have h1 : |(0 : ℝ) - w₀.re| ≤ |w₀.re| := by simp
        have h2 : |(lam / _root_.Real.pi) * y + w₀.im| ≤
          (lam / _root_.Real.pi) * (|x| + r) + |w₀.im| := by
          calc |(lam / _root_.Real.pi) * y + w₀.im|
              ≤ |(lam / _root_.Real.pi) * y| + |w₀.im| := abs_add_le _ _
            _ = (lam / _root_.Real.pi) * |y| + |w₀.im| := by
                rw [abs_mul, abs_of_pos (div_pos hlam _root_.Real.pi_pos)]
            _ ≤ (lam / _root_.Real.pi) * (|x| + r) + |w₀.im| := by gcongr
        have hsum : |(0 : ℝ) - w₀.re| + |(lam / _root_.Real.pi) * y + w₀.im| ≤ B := by
          dsimp [B]; linarith
        calc ((0 : ℝ) - w₀.re) ^ 2 + ((lam / _root_.Real.pi) * y + w₀.im) ^ 2
            ≤ (|(0 : ℝ) - w₀.re| + |(lam / _root_.Real.pi) * y + w₀.im|) ^ 2 := by
              nlinarith [abs_nonneg ((0 : ℝ) - w₀.re),
                abs_nonneg ((lam / _root_.Real.pi) * y + w₀.im),
                sq_abs ((0 : ℝ) - w₀.re), sq_abs ((lam / _root_.Real.pi) * y + w₀.im)]
          _ ≤ B ^ 2 := pow_le_pow_left₀ (by positivity) hsum 2
      nlinarith [norm_nonneg (φ y), show (0 : ℝ) ≤ B by positivity]
    have hmem : φ y ∈ Metric.closedBall 0 B := by simpa [Metric.mem_closedBall] using hnorm
    have hgy : g (φ y) = 0 := eval_shifted_fourier_at_fourierZeroMap hlam hc w₀ (hzero y hyΓ) 0
    have hdiv := one_le_divisor_closedBall_of_eq_zero hg_an hg0 hmem hgy
    exact Function.mem_support.mpr (zero_lt_one.trans_le hdiv).ne'

/-! ### 2. Disk Zero-Count Lower Bound and Radial-Shell Jensen Comparison -/

private lemma integral_zero_sqrt_sub_sq {t : ℝ} (ht : 0 < t) :
    ∫ s in (0 : ℝ)..t, _root_.Real.sqrt (t ^ 2 - s ^ 2) = _root_.Real.pi / 4 * t ^ 2 := by
  have hfull : ∫ s in (-t)..t, _root_.Real.sqrt (t ^ 2 - s ^ 2) = _root_.Real.pi / 2 * t ^ 2 := by
    have hcongr : ∀ s : ℝ, _root_.Real.sqrt (t ^ 2 - s ^ 2) =
      t * _root_.Real.sqrt (1 - (s / t) ^ 2) := by
      intro s
      have heq : t ^ 2 - s ^ 2 = t ^ 2 * (1 - (s / t) ^ 2) := by field_simp [ht.ne']
      rw [heq, _root_.Real.sqrt_mul (sq_nonneg t), _root_.Real.sqrt_sq ht.le]
    simp_rw [hcongr]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div (fun x ↦ _root_.Real.sqrt (1 - x ^ 2)) ht.ne',
      neg_div, div_self ht.ne', integral_sqrt_one_sub_sq, smul_eq_mul]
    ring
  have hcont : Continuous fun s : ℝ ↦ _root_.Real.sqrt (t ^ 2 - s ^ 2) := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-t) 0) (hcont.intervalIntegrable (μ := volume) 0 t)
  have hsymm : ∫ s in (-t)..0, _root_.Real.sqrt (t ^ 2 - s ^ 2) =
      ∫ s in (0 : ℝ)..t, _root_.Real.sqrt (t ^ 2 - s ^ 2) := by
    have hneg := intervalIntegral.integral_comp_neg (fun s : ℝ ↦ _root_.Real.sqrt (t ^ 2 - s ^ 2))
      (a := -t) (b := 0)
    simpa using hneg
  linarith

private lemma integral_zero_le_sum_pos_sqrt (ξ : ℝ) {t : ℝ} (ht : 2 ≤ t) :
    (∫ s in (0 : ℝ)..t, _root_.Real.sqrt (t ^ 2 - s ^ 2)) - 2 * t ≤
      ∑ j ∈ Finset.range (⌊t⌋₊ - 1),
        _root_.Real.sqrt (t ^ 2 - (((⌊ξ⌋ + (j + 1 : ℕ) : ℤ) : ℝ) - ξ) ^ 2) := by
  have ht_pos : 0 < t := by linarith
  let N : ℕ := ⌊t⌋₊ - 1
  have hfloor_ge : 2 ≤ ⌊t⌋₊ := Nat.le_floor ht
  have hN1_eq : N + 1 = ⌊t⌋₊ := Nat.sub_add_cancel (by omega)
  have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ t := by
    rw [hN1_eq]; exact Nat.floor_le ht_pos.le
  have ht_lt : t < ((N + 1 : ℕ) : ℝ) + 1 := by
    rw [hN1_eq]; exact Nat.lt_floor_add_one t
  let h : ℝ → ℝ := fun s ↦ _root_.Real.sqrt (t ^ 2 - s ^ 2)
  have hh_cont : Continuous h := by fun_prop
  have hh_le_t : ∀ s : ℝ, h s ≤ t := fun s ↦ by
    dsimp [h]
    calc _root_.Real.sqrt (t ^ 2 - s ^ 2) ≤ _root_.Real.sqrt (t ^ 2) :=
          _root_.Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])
      _ = t := _root_.Real.sqrt_sq ht_pos.le
  have hint_01 : ∫ s in (0 : ℝ)..1, h s ≤ t := by
    calc ∫ s in (0 : ℝ)..1, h s ≤ ∫ _s in (0 : ℝ)..1, t :=
          intervalIntegral.integral_mono_on zero_le_one
            (hh_cont.intervalIntegrable (μ := volume) 0 1)
            intervalIntegrable_const (fun s _ ↦ hh_le_t s)
      _ = t := by simp
  have hint_tail : ∫ s in ((N + 1 : ℕ) : ℝ)..t, h s ≤ t := by
    calc ∫ s in ((N + 1 : ℕ) : ℝ)..t, h s ≤ ∫ _s in ((N + 1 : ℕ) : ℝ)..t, t :=
          intervalIntegral.integral_mono_on hN1_le (hh_cont.intervalIntegrable (μ := volume) _ _)
            intervalIntegrable_const (fun s _ ↦ hh_le_t s)
      _ = (t - ((N + 1 : ℕ) : ℝ)) * t := by simp [smul_eq_mul]
      _ ≤ 1 * t := mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
      _ = t := one_mul t
  have hint_mid : ∫ s in (1 : ℝ)..((N + 1 : ℕ) : ℝ), h s ≤
      ∑ j ∈ Finset.range N, h (((⌊ξ⌋ + (j + 1 : ℕ) : ℤ) : ℝ) - ξ) := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ)) (n := N)
      (fun j _ ↦ hh_cont.intervalIntegrable (μ := volume) _ _)
    simp only [Nat.zero_add, Nat.cast_one] at hadj
    rw [← hadj]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let a : ℝ := ((⌊ξ⌋ + (j + 1 : ℕ) : ℤ) : ℝ) - ξ
    have ha_nn : 0 ≤ a := by
      dsimp [a]; push_cast
      linarith [Int.lt_floor_add_one ξ, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have ha_le : a ≤ ((j + 1 : ℕ) : ℝ) := by
      dsimp [a]; push_cast
      linarith [Int.floor_le ξ]
    have hstep : ((j + 1 : ℕ) : ℝ) ≤ ((j + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    calc ∫ s in ((j + 1 : ℕ) : ℝ)..((j + 1 + 1 : ℕ) : ℝ), h s
        ≤ ∫ _s in ((j + 1 : ℕ) : ℝ)..((j + 1 + 1 : ℕ) : ℝ), h a := by
          refine intervalIntegral.integral_mono_on hstep
            (hh_cont.intervalIntegrable (μ := volume) _ _)
            intervalIntegrable_const fun s hs ↦ ?_
          have hsa : a ≤ s := ha_le.trans hs.1
          exact _root_.Real.sqrt_le_sqrt (by nlinarith)
      _ = h a := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          push_cast
          ring
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hh_cont.intervalIntegrable (μ := volume) (0 : ℝ) 1)
    (hh_cont.intervalIntegrable (μ := volume) 1 ((N + 1 : ℕ) : ℝ))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hh_cont.intervalIntegrable (μ := volume) (0 : ℝ) ((N + 1 : ℕ) : ℝ))
    (hh_cont.intervalIntegrable (μ := volume) ((N + 1 : ℕ) : ℝ) t)
  dsimp only [h] at hint_01 hint_tail hint_mid hsplit1 hsplit2
  linarith

private lemma exists_finset_sum_sqrt_sub_sq_ge (ξ₀ : ℝ) {t : ℝ} (ht : 2 ≤ t) :
    ∃ M : Finset ℤ, (∀ m ∈ M, |(m : ℝ) - ξ₀| ≤ t) ∧
      _root_.Real.pi / 2 * t ^ 2 - 4 * t ≤
        ∑ m ∈ M, _root_.Real.sqrt (t ^ 2 - ((m : ℝ) - ξ₀) ^ 2) := by
  have ht_pos : 0 < t := by linarith
  let N : ℕ := ⌊t⌋₊ - 1
  have hN_le_t : (N : ℝ) ≤ t := by
    have h1 : N ≤ ⌊t⌋₊ := Nat.sub_le _ _
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le ht_pos.le)
  have hinj_pos : Function.Injective (fun j : ℕ ↦ ⌊ξ₀⌋ + (j + 1 : ℕ)) := fun j₁ j₂ h ↦
    Nat.add_right_cancel (Int.ofNat.inj (add_left_cancel h))
  have hinj_neg : Function.Injective (fun j : ℕ ↦ -(⌊-ξ₀⌋ + (j + 1 : ℕ))) := fun j₁ j₂ h ↦
    Nat.add_right_cancel (Int.ofNat.inj (add_left_cancel (neg_inj.mp h)))
  let M_pos : Finset ℤ := (Finset.range N).map ⟨_, hinj_pos⟩
  let M_neg : Finset ℤ := (Finset.range N).map ⟨_, hinj_neg⟩
  have hpos_gt : ∀ m ∈ M_pos, ξ₀ < (m : ℝ) ∧ (m : ℝ) - ξ₀ ≤ t := by
    intro m hm
    rcases Finset.mem_map.mp hm with ⟨j, hj, rfl⟩
    simp only [Function.Embedding.coeFn_mk]
    have hjN : (j + 1 : ℕ) ≤ N := Finset.mem_range.mp hj
    have hj_real : ((j + 1 : ℕ) : ℝ) ≤ t := (Nat.cast_le.mpr hjN).trans hN_le_t
    push_cast at hj_real ⊢
    exact ⟨by linarith [Int.lt_floor_add_one ξ₀, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)],
      by linarith [Int.floor_le ξ₀]⟩
  have hneg_lt : ∀ m ∈ M_neg, (m : ℝ) < ξ₀ ∧ ξ₀ - (m : ℝ) ≤ t := by
    intro m hm
    rcases Finset.mem_map.mp hm with ⟨j, hj, rfl⟩
    simp only [Function.Embedding.coeFn_mk]
    have hjN : (j + 1 : ℕ) ≤ N := Finset.mem_range.mp hj
    have hj_real : ((j + 1 : ℕ) : ℝ) ≤ t := (Nat.cast_le.mpr hjN).trans hN_le_t
    push_cast at hj_real ⊢
    exact ⟨by linarith [Int.lt_floor_add_one (-ξ₀), (Nat.cast_nonneg j : (0 : ℝ) ≤ j)],
      by linarith [Int.floor_le (-ξ₀)]⟩
  have hdisj : Disjoint M_pos M_neg := Finset.disjoint_left.mpr fun m hp hn ↦
    (lt_irrefl (m : ℝ)) ((hneg_lt m hn).1.trans (hpos_gt m hp).1)
  refine ⟨M_pos ∪ M_neg, ?_, ?_⟩
  · intro m hm
    rcases Finset.mem_union.mp hm with hp | hn
    · obtain ⟨h1, h2⟩ := hpos_gt m hp
      exact abs_le.mpr ⟨by linarith, h2⟩
    · obtain ⟨h1, h2⟩ := hneg_lt m hn
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hsum1 := integral_zero_le_sum_pos_sqrt ξ₀ ht
    have hsum2 := integral_zero_le_sum_pos_sqrt (-ξ₀) ht
    have heq2 : (∑ j ∈ Finset.range N,
        _root_.Real.sqrt (t ^ 2 - (((-(⌊-ξ₀⌋ + (j + 1 : ℕ)) : ℤ) : ℝ) - ξ₀) ^ 2)) =
      ∑ j ∈ Finset.range N,
        _root_.Real.sqrt (t ^ 2 - (((⌊-ξ₀⌋ + (j + 1 : ℕ) : ℤ) : ℝ) - (-ξ₀)) ^ 2) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2
      push_cast
      ring
    rw [heq2]
    have hint := integral_zero_sqrt_sub_sq ht_pos
    linarith

private lemma sum_divisor_closedBall_ge {lam D R₀ : ℝ} (hlam : 0 < lam) (hD : 0 < D)
    (hR₀ : 0 < R₀) {c : ℤ → ℂ} (hc : PaperLib.Complex.HasPolyGrowthSeq c) {w₀ : ℂ}
    (hw₀ : PaperLib.Complex.gaussianFourierEntire lam c w₀ ≠ 0) {Γ : Set ℝ}
    (hzero : ∀ γ ∈ Γ, gaussianShiftSeries 1 lam c γ = 0)
    (hcard : ∀ r ≥ R₀, ∀ x : ℝ,
      (⌈2 * D * r⌉₊ : ℕ∞) ≤ (Γ ∩ Set.Icc (x - r) (x + r)).encard) :
    ∃ T₀ ≥ 1, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ r ≥ T₀,
      _root_.Real.pi ^ 2 * D / lam * r ^ 2 - C₁ * r - C₂ ≤
        ((∑ᶠ u, MeromorphicOn.divisor (fun w ↦ PaperLib.Complex.gaussianFourierEntire lam c (w +
          w₀))
          (Metric.closedBall 0 r) u : ℤ) : ℝ) := by
  let g : ℂ → ℂ := fun w ↦ PaperLib.Complex.gaussianFourierEntire lam c (w + w₀)
  have hg_an : AnalyticOnNhd ℂ g Set.univ := analyticOnNhd_shifted_fourier hlam hc w₀
  have hg0 : g 0 ≠ 0 := by simpa [g] using hw₀
  let a₀ : ℝ := lam * R₀ / _root_.Real.pi
  have ha₀ : 0 < a₀ := by positivity
  let T₀ : ℝ := a₀ + 3
  refine ⟨T₀, by linarith, 8 * _root_.Real.pi * D / lam, by positivity,
    _root_.Real.pi ^ 2 * D * a₀ ^ 2 / lam, by positivity, fun r hr ↦ ?_⟩
  have _hr_pos : 0 < r := by linarith
  let t' : ℝ := _root_.Real.sqrt (r ^ 2 - a₀ ^ 2)
  have ht'_sq : t' ^ 2 = r ^ 2 - a₀ ^ 2 :=
    _root_.Real.sq_sqrt (by nlinarith [show a₀ + 3 ≤ r from hr])
  have ht'_ge2 : 2 ≤ t' := by
    have _h4 : (2 : ℝ) ^ 2 ≤ t' ^ 2 := by nlinarith [show a₀ + 3 ≤ r from hr]
    nlinarith [_root_.Real.sqrt_nonneg (r ^ 2 - a₀ ^ 2)]
  have ht'_le_r : t' ≤ r := by
    have : t' ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg a₀]
    nlinarith [_root_.Real.sqrt_nonneg (r ^ 2 - a₀ ^ 2)]
  obtain ⟨M, hM_bound, hM_sum⟩ := exists_finset_sum_sqrt_sub_sq_ge w₀.re ht'_ge2
  classical
  let x₀ : ℝ := -(_root_.Real.pi / lam) * w₀.im
  let rm : ℤ → ℝ :=
    fun m ↦ (_root_.Real.pi / lam) * _root_.Real.sqrt (r ^ 2 - ((m : ℝ) - w₀.re) ^ 2)
  have hrm_ge : ∀ m ∈ M, R₀ ≤ rm m := fun m hm ↦ by
    have hm_le : |(m : ℝ) - w₀.re| ≤ t' := hM_bound m hm
    have hm_sq : ((m : ℝ) - w₀.re) ^ 2 ≤ r ^ 2 - a₀ ^ 2 := by
      rw [← ht'_sq]
      nlinarith [abs_nonneg ((m : ℝ) - w₀.re), sq_abs ((m : ℝ) - w₀.re)]
    have hsqrt_ge : a₀ ≤ _root_.Real.sqrt (r ^ 2 - ((m : ℝ) - w₀.re) ^ 2) := by
      rw [← _root_.Real.sqrt_sq ha₀.le]
      exact _root_.Real.sqrt_le_sqrt (by linarith)
    calc R₀ = (_root_.Real.pi / lam) * a₀ := by
          dsimp [a₀]; field_simp [hlam.ne', _root_.Real.pi_ne_zero]
      _ ≤ (_root_.Real.pi / lam) * _root_.Real.sqrt (r ^ 2 - ((m : ℝ) - w₀.re) ^ 2) := by gcongr
  have hfin_slice : ∀ m : ℤ, (Γ ∩ Set.Icc (x₀ - rm m) (x₀ + rm m)).Finite := fun m ↦
    finite_inter_Icc_of_shifted_fourier_ne_zero hlam hc hw₀ hzero x₀ (rm m)
  let P : Finset (ℤ × ℝ) := M.biUnion fun m ↦
    (hfin_slice m).toFinset.map ⟨fun γ ↦ (m, γ), fun _ _ h ↦ Prod.mk.inj h |>.2⟩
  let Z : Finset ℂ := P.map ⟨fourierZeroMap lam w₀, fourierZeroMap_injective hlam w₀⟩
  have hZ_sub : ∀ u ∈ Z, u ∈ Metric.closedBall (0 : ℂ) r ∧ g u = 0 := by
    intro u hu
    rcases Finset.mem_map.mp hu with ⟨⟨m, γ⟩, hp, rfl⟩
    rcases Finset.mem_biUnion.mp hp with ⟨m', hm'M, hmem_map⟩
    rcases Finset.mem_map.mp hmem_map with ⟨γ', hγ'fin, hpair⟩
    cases hpair
    obtain ⟨hγΓ, hγ1, hγ2⟩ := (hfin_slice m).mem_toFinset.mp hγ'fin
    refine ⟨?_, eval_shifted_fourier_at_fourierZeroMap hlam hc w₀ (hzero γ hγΓ) m⟩
    have hm_le : |(m : ℝ) - w₀.re| ≤ t' := hM_bound m hm'M
    have hm_sq : ((m : ℝ) - w₀.re) ^ 2 ≤ r ^ 2 - a₀ ^ 2 := by
      rw [← ht'_sq]; nlinarith [abs_nonneg ((m : ℝ) - w₀.re), sq_abs ((m : ℝ) - w₀.re)]
    have hγ_abs : |(lam / _root_.Real.pi) * γ + w₀.im| ≤
      _root_.Real.sqrt (r ^ 2 - ((m : ℝ) - w₀.re) ^ 2) := by
      have heq_lin : (lam / _root_.Real.pi) * γ + w₀.im = (lam / _root_.Real.pi) * (γ - x₀) := by
        dsimp [x₀]; field_simp [hlam.ne', _root_.Real.pi_ne_zero]; ring
      rw [heq_lin, abs_mul, abs_of_pos (div_pos hlam _root_.Real.pi_pos)]
      have hγx : |γ - x₀| ≤ rm m := abs_le.mpr ⟨by linarith, by linarith⟩
      calc (lam / _root_.Real.pi) * |γ - x₀| ≤ (lam / _root_.Real.pi) * rm m := by gcongr
        _ = _root_.Real.sqrt (r ^ 2 - ((m : ℝ) - w₀.re) ^ 2) := by
            dsimp [rm]; field_simp [hlam.ne', _root_.Real.pi_ne_zero]
    have hnorm_sq : ‖fourierZeroMap lam w₀ (m, γ)‖ ^ 2 ≤ r ^ 2 := by
      rw [norm_sq_fourierZeroMap]
      have hsq2 : ((lam / _root_.Real.pi) * γ + w₀.im) ^ 2 ≤ r ^ 2 - ((m : ℝ) - w₀.re) ^ 2 := by
        calc ((lam / _root_.Real.pi) * γ + w₀.im) ^ 2
            = |(lam / _root_.Real.pi) * γ + w₀.im| ^ 2 := (sq_abs _).symm
          _ ≤ (_root_.Real.sqrt (r ^ 2 - ((m : ℝ) - w₀.re) ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hγ_abs 2
          _ = r ^ 2 - ((m : ℝ) - w₀.re) ^ 2 := _root_.Real.sq_sqrt (by linarith [sq_nonneg a₀])
      linarith
    have hnorm : ‖fourierZeroMap lam w₀ (m, γ)‖ ≤ r := by
      nlinarith [norm_nonneg (fourierZeroMap lam w₀ (m, γ))]
    simpa [Metric.mem_closedBall] using hnorm
  have hZ_le_div : (Z.card : ℝ) ≤
      ((∑ᶠ u, MeromorphicOn.divisor g (Metric.closedBall 0 r) u : ℤ) : ℝ) := by
    let D_r := MeromorphicOn.divisor g (Metric.closedBall 0 r)
    have hDr_fin : Function.HasFiniteSupport D_r := D_r.finiteSupport (isCompact_closedBall 0 r)
    have hball : AnalyticOnNhd ℂ g (Metric.closedBall 0 r) := hg_an.mono (Set.subset_univ _)
    have hZ_supp : (Z : Set ℂ) ⊆ D_r.support := fun u hu ↦ by
      obtain ⟨huR, hu0⟩ := hZ_sub u hu
      have h1 := one_le_divisor_closedBall_of_eq_zero hg_an hg0 huR hu0
      exact Function.mem_support.mpr (zero_lt_one.trans_le h1).ne'
    let F_supp : Finset ℂ := hDr_fin.toFinset
    have hZ_F : Z ⊆ F_supp := fun u hu ↦ hDr_fin.mem_toFinset.mpr (hZ_supp hu)
    have hfinsum : ∑ᶠ u, D_r u = ∑ u ∈ F_supp, D_r u :=
      finsum_eq_sum _ hDr_fin
    rw [hfinsum, Int.cast_sum]
    calc (Z.card : ℝ) = ∑ _u ∈ Z, (1 : ℝ) := by simp
      _ ≤ ∑ u ∈ Z, (D_r u : ℝ) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          obtain ⟨huR, hu0⟩ := hZ_sub u hu
          exact_mod_cast one_le_divisor_closedBall_of_eq_zero hg_an hg0 huR hu0
      _ ≤ ∑ u ∈ F_supp, (D_r u : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hZ_F fun u _ _ ↦ by
            exact_mod_cast hball.divisor_nonneg u
  have hZ_card : (Z.card : ℝ) = ∑ m ∈ M, ((Γ ∩ Set.Icc (x₀ - rm m) (x₀ + rm m)).ncard : ℝ) := by
    have hdisj : (M : Set ℤ).PairwiseDisjoint fun m ↦
        (hfin_slice m).toFinset.map ⟨fun γ ↦ (m, γ), fun _ _ h ↦ Prod.mk.inj h |>.2⟩ := by
      intro m₁ _ m₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
      rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hp₂ with ⟨_, _, heq⟩
      exact (Prod.mk.inj heq).1.symm
    rw [Finset.card_map, Finset.card_biUnion hdisj, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.card_map, Set.ncard_eq_toFinset_card _ (hfin_slice m)]
  have hslice_lb : (2 * _root_.Real.pi * D / lam) * ∑ m ∈ M, _root_.Real.sqrt (t' ^ 2 - ((m : ℝ) -
    w₀.re) ^ 2) ≤
      (Z.card : ℝ) := by
    rw [hZ_card, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have henc := hcard (rm m) (hrm_ge m hm) x₀
    rw [← (hfin_slice m).cast_ncard_eq] at henc
    have hnat : ⌈2 * D * rm m⌉₊ ≤ (Γ ∩ Set.Icc (x₀ - rm m) (x₀ + rm m)).ncard :=
      WithTop.coe_le_coe.mp henc
    have hreal : 2 * D * rm m ≤ ((Γ ∩ Set.Icc (x₀ - rm m) (x₀ + rm m)).ncard : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hnat)
    have hsqrt_le : _root_.Real.sqrt (t' ^ 2 - ((m : ℝ) - w₀.re) ^ 2) ≤
        _root_.Real.sqrt (r ^ 2 - ((m : ℝ) - w₀.re) ^ 2) :=
      _root_.Real.sqrt_le_sqrt (by linarith [ht'_sq, sq_nonneg a₀])
    calc (2 * _root_.Real.pi * D / lam) * _root_.Real.sqrt (t' ^ 2 - ((m : ℝ) - w₀.re) ^ 2)
        ≤ (2 * _root_.Real.pi * D / lam) * _root_.Real.sqrt (r ^ 2 - ((m : ℝ) - w₀.re) ^ 2) := by
          gcongr
      _ = 2 * D * rm m := by dsimp [rm]; ring
      _ ≤ ((Γ ∩ Set.Icc (x₀ - rm m) (x₀ + rm m)).ncard : ℝ) := hreal
  have hmain_lb : _root_.Real.pi ^ 2 * D / lam * r ^ 2 - (8 * _root_.Real.pi * D / lam) * r -
      _root_.Real.pi ^ 2 * D * a₀ ^ 2 / lam ≤ (Z.card : ℝ) := by
    have h1 : (2 * _root_.Real.pi * D / lam) * (_root_.Real.pi / 2 * t' ^ 2 - 4 * t') ≤
      (Z.card : ℝ) :=
      (mul_le_mul_of_nonneg_left hM_sum (by positivity)).trans hslice_lb
    have h2 : (2 * _root_.Real.pi * D / lam) * (_root_.Real.pi / 2 * t' ^ 2 - 4 * t') =
        _root_.Real.pi ^ 2 * D / lam * r ^ 2 - (8 * _root_.Real.pi * D / lam) * t' -
          _root_.Real.pi ^ 2 * D * a₀ ^ 2 / lam := by
      rw [ht'_sq]; ring
    have h3 : (8 * _root_.Real.pi * D / lam) * t' ≤ (8 * _root_.Real.pi * D / lam) * r := by gcongr
    linarith
  exact hmain_lb.trans hZ_le_div

private lemma radial_shell_sum_le_log {K : ℕ} (hK : 2 ≤ K) {R ρ : ℝ} (hρ : 0 < ρ)
    (hρR : ρ ≤ R) :
    ∑ j ∈ (Finset.Ico 1 K).filter (fun j : ℕ ↦ ρ ≤ ((j : ℝ) / K) * R),
      _root_.Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) ≤ _root_.Real.log (R * ρ⁻¹) := by
  have hR_pos : 0 < R := hρ.trans_le hρR
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  let j₀ : ℕ := max 1 ⌈(ρ / R) * K⌉₊
  rcases le_or_gt K j₀ with hKj₀ | hj₀K
  · have hemp : (Finset.Ico 1 K).filter (fun j : ℕ ↦ ρ ≤ ((j : ℝ) / K) * R) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j hj hle
      have hjK : j < K := (Finset.mem_Ico.mp hj).2
      have hmul : (ρ / R) * K ≤ j := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hR_pos]
        have hle' : ρ * K ≤ (j : ℝ) * R := by
          have := mul_le_mul_of_nonneg_right hle hK_pos.le
          calc ρ * K = ρ * K := rfl
            _ ≤ (((j : ℝ) / K) * R) * K := this
            _ = (j : ℝ) * R := by field_simp [hK_pos.ne']
        linarith
      have hceil : ⌈(ρ / R) * K⌉₊ ≤ j := Nat.ceil_le.mpr hmul
      have hj₀_le : j₀ ≤ j := max_le (Finset.mem_Ico.mp hj).1 hceil
      omega
    rw [hemp, Finset.sum_empty]
    exact _root_.Real.log_nonneg (by rw [← div_eq_mul_inv]; exact (one_le_div hρ).mpr hρR)
  · have hfilt : (Finset.Ico 1 K).filter (fun j : ℕ ↦ ρ ≤ ((j : ℝ) / K) * R) =
        Finset.Ico j₀ K := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨fun ⟨⟨hj1, hjK⟩, hle⟩ ↦ ⟨?_, hjK⟩, fun ⟨hj₀, hjK⟩ ↦ ⟨⟨?_, hjK⟩, ?_⟩⟩
      · refine max_le hj1 (Nat.ceil_le.mpr ?_)
        rw [div_mul_eq_mul_div, div_le_iff₀ hR_pos]
        have hle' := mul_le_mul_of_nonneg_right hle hK_pos.le
        have heq : (((j : ℝ) / K) * R) * K = (j : ℝ) * R := by field_simp [hK_pos.ne']
        linarith
      · exact (le_max_left 1 _).trans hj₀
      · have hceil : (ρ / R) * K ≤ j :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hj₀))
        have hmul := mul_le_mul_of_nonneg_right hceil (div_nonneg hR_pos.le hK_pos.le)
        calc ρ = ((ρ / R) * K) * (R / K) := by field_simp [hR_pos.ne', hK_pos.ne']
          _ ≤ (j : ℝ) * (R / K) := hmul
          _ = ((j : ℝ) / K) * R := by ring
    rw [hfilt]
    have htele : (∑ j ∈ Finset.Ico j₀ K, _root_.Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ))) =
        _root_.Real.log (K : ℝ) - _root_.Real.log (j₀ : ℝ) := by
      have hcongr : ∀ j ∈ Finset.Ico j₀ K,
          _root_.Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) =
            _root_.Real.log ((j + 1 : ℕ) : ℝ) - _root_.Real.log (j : ℝ) := by
        intro j hj
        have hj1 : 1 ≤ j := (le_max_left 1 _).trans (Finset.mem_Ico.mp hj).1
        have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
        exact _root_.Real.log_div (by positivity) hj_pos.ne'
      rw [Finset.sum_congr rfl hcongr]
      exact Finset.sum_Ico_sub (fun n : ℕ ↦ _root_.Real.log (n : ℝ)) hj₀K.le
    have hj₀_pos : (0 : ℝ) < j₀ := by exact_mod_cast (le_max_left 1 ⌈(ρ / R) * K⌉₊)
    rw [htele, ← _root_.Real.log_div hK_pos.ne' hj₀_pos.ne']
    refine _root_.Real.log_le_log (div_pos hK_pos hj₀_pos) ?_
    have hceil : (ρ / R) * K ≤ j₀ :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    rw [div_le_iff₀ hj₀_pos]
    have hmul := mul_le_mul_of_nonneg_left hceil (mul_nonneg hR_pos.le (inv_nonneg.mpr hρ.le))
    calc (K : ℝ) = (R * ρ⁻¹) * ((ρ / R) * K) := by field_simp [hR_pos.ne', hρ.ne']
      _ ≤ (R * ρ⁻¹) * (j₀ : ℝ) := hmul

private lemma radial_shell_sum_divisor_le {g : ℂ → ℂ} {R : ℝ} {K : ℕ}
    (hg : AnalyticOnNhd ℂ g Set.univ) (hg0 : g 0 ≠ 0) (hR : 0 < R) (hK : 2 ≤ K) :
    ∑ j ∈ Finset.Ico 1 K, _root_.Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) *
        ((∑ᶠ u, MeromorphicOn.divisor g (Metric.closedBall 0 (((j : ℝ) / K) * R)) u : ℤ) : ℝ) ≤
      ∑ᶠ u, (MeromorphicOn.divisor g (Metric.closedBall 0 R) u : ℝ) *
        _root_.Real.log (R * ‖(0 : ℂ) - u‖⁻¹) := by
  let D_R := MeromorphicOn.divisor g (Metric.closedBall 0 R)
  have hDR_fin : Function.HasFiniteSupport D_R := D_R.finiteSupport (isCompact_closedBall 0 R)
  have hball_R : AnalyticOnNhd ℂ g (Metric.closedBall 0 R) := hg.mono (Set.subset_univ _)
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  let F : Finset ℂ := hDR_fin.toFinset
  have hrhs : (∑ᶠ u, (D_R u : ℝ) * _root_.Real.log (R * ‖(0 : ℂ) - u‖⁻¹)) =
      ∑ u ∈ F, (D_R u : ℝ) * _root_.Real.log (R * ‖(0 : ℂ) - u‖⁻¹) := by
    refine finsum_eq_sum_of_support_subset _ fun u hu ↦ ?_
    rw [Finset.mem_coe, hDR_fin.mem_toFinset]
    intro h0
    exact hu (by simp [h0])
  have hlhs_each : ∀ j ∈ Finset.Ico 1 K,
      ((∑ᶠ u, MeromorphicOn.divisor g (Metric.closedBall 0 (((j : ℝ) / K) * R)) u : ℤ) : ℝ) =
        ∑ u ∈ F, (if ‖u‖ ≤ ((j : ℝ) / K) * R then (D_R u : ℝ) else 0) := by
    intro j hj
    have hjK : j < K := (Finset.mem_Ico.mp hj).2
    let rj : ℝ := ((j : ℝ) / K) * R
    have hrj_le : rj ≤ R := by
      dsimp [rj]
      have hdiv : (j : ℝ) / K ≤ 1 := (div_le_one hK_pos).mpr (Nat.cast_le.mpr hjK.le)
      nlinarith
    let D_j := MeromorphicOn.divisor g (Metric.closedBall 0 rj)
    have hball_j : AnalyticOnNhd ℂ g (Metric.closedBall 0 rj) := hg.mono (Set.subset_univ _)
    have hsupp_sub : (D_j : ℂ → ℤ).support ⊆ F := by
      intro u hu
      rw [Finset.mem_coe, hDR_fin.mem_toFinset, Function.mem_support]
      have hu_mem : u ∈ Metric.closedBall 0 rj := D_j.supportWithinDomain hu
      have hu_R : u ∈ Metric.closedBall 0 R := Metric.closedBall_subset_closedBall hrj_le hu_mem
      rw [hball_R.meromorphicOn.divisor_apply hu_R, ← hball_j.meromorphicOn.divisor_apply hu_mem]
      exact hu
    rw [finsum_eq_sum_of_support_subset _ hsupp_sub, Int.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs with hurj
    · have hu_mem : u ∈ Metric.closedBall 0 rj := by simpa [Metric.mem_closedBall] using hurj
      have hu_R : u ∈ Metric.closedBall 0 R := Metric.closedBall_subset_closedBall hrj_le hu_mem
      rw [hball_j.meromorphicOn.divisor_apply hu_mem,
        hball_R.meromorphicOn.divisor_apply hu_R]
    · have hu_not : u ∉ Metric.closedBall 0 rj := by simpa [Metric.mem_closedBall] using hurj
      rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu_not, Int.cast_zero]
  rw [hrhs, Finset.sum_congr rfl fun j hj ↦ by rw [hlhs_each j hj]]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  have hu_supp : u ∈ (D_R : ℂ → ℤ).support := hDR_fin.mem_toFinset.mp hu
  have hu_R : u ∈ Metric.closedBall 0 R := D_R.supportWithinDomain hu_supp
  have hu_ne0 : u ≠ 0 := by
    intro rfl
    have h0_mem : (0 : ℂ) ∈ Metric.closedBall 0 R := Metric.mem_closedBall_self hR.le
    have h0_ord : D_R 0 = 0 := by
      rw [hball_R.divisor_apply h0_mem, (hg 0 (Set.mem_univ 0)).analyticOrderAt_eq_zero.mpr hg0]
      simp
    exact hu_supp h0_ord
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne0
  have hu_le_R : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall] using hu_R
  have hDR_nn : 0 ≤ (D_R u : ℝ) := by exact_mod_cast hball_R.divisor_nonneg u
  have hsum_eq : (∑ j ∈ Finset.Ico 1 K, _root_.Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) *
      (if ‖u‖ ≤ ((j : ℝ) / K) * R then (D_R u : ℝ) else 0)) =
    (D_R u : ℝ) * ∑ j ∈ (Finset.Ico 1 K).filter (fun j : ℕ ↦ ‖u‖ ≤ ((j : ℝ) / K) * R),
      _root_.Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hsum_eq, zero_sub, norm_neg]
  exact mul_le_mul_of_nonneg_left (radial_shell_sum_le_log hK hu_pos hu_le_R) hDR_nn

private lemma two_mul_sum_shell_weights_ge {K : ℕ} (hK : 2 ≤ K) :
    1 - 3 / (K : ℝ) ≤
      2 * ∑ j ∈ Finset.Ico 1 K,
        ((j : ℝ) / (K : ℝ)) ^ 2 * _root_.Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hterm : ∀ j ∈ Finset.Ico 1 K,
      ((j : ℝ) - 1) / (K : ℝ) ^ 2 ≤
        ((j : ℝ) / (K : ℝ)) ^ 2 * _root_.Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by linarith
    have hexp := _root_.Real.add_one_le_exp (-(1 / ((j : ℝ) + 1)))
    have hfrac : -(1 / ((j : ℝ) + 1)) + 1 = (j : ℝ) / ((j : ℝ) + 1) := by
      field_simp [hj1_pos.ne']; ring
    rw [hfrac] at hexp
    have hlog1 : _root_.Real.log ((j : ℝ) / ((j : ℝ) + 1)) ≤ -(1 / ((j : ℝ) + 1)) := by
      calc _root_.Real.log ((j : ℝ) / ((j : ℝ) + 1))
          ≤ _root_.Real.log (_root_.Real.exp (-(1 / ((j : ℝ) + 1)))) :=
            _root_.Real.log_le_log (div_pos hj_pos hj1_pos) hexp
        _ = -(1 / ((j : ℝ) + 1)) := _root_.Real.log_exp _
    have hlog2 : 1 / ((j : ℝ) + 1) ≤ _root_.Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) := by
      have hneg : _root_.Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) =
          -_root_.Real.log ((j : ℝ) / ((j : ℝ) + 1)) := by
        push_cast
        rw [_root_.Real.log_div hj1_pos.ne' hj_pos.ne', _root_.Real.log_div hj_pos.ne' hj1_pos.ne']
        ring
      linarith
    have halg : ((j : ℝ) - 1) ≤ (j : ℝ) ^ 2 * (1 / ((j : ℝ) + 1)) := by
      rw [mul_one_div, le_div_iff₀ hj1_pos]
      nlinarith
    calc ((j : ℝ) - 1) / (K : ℝ) ^ 2
        ≤ ((j : ℝ) ^ 2 * (1 / ((j : ℝ) + 1))) / (K : ℝ) ^ 2 := by gcongr
      _ = ((j : ℝ) / (K : ℝ)) ^ 2 * (1 / ((j : ℝ) + 1)) := by ring
      _ ≤ ((j : ℝ) / (K : ℝ)) ^ 2 * _root_.Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) := by gcongr
  have hsum_range : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range m, (i : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hsum_lb : (((K : ℝ) - 1) * ((K : ℝ) - 2)) / (K : ℝ) ^ 2 ≤
      2 * ∑ j ∈ Finset.Ico 1 K,
        ((j : ℝ) / (K : ℝ)) ^ 2 * _root_.Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) := by
    have hreindex : (∑ j ∈ Finset.Ico 1 K, ((j : ℝ) - 1) / (K : ℝ) ^ 2) =
        (1 / (K : ℝ) ^ 2) * ∑ i ∈ Finset.range (K - 1), (i : ℝ) := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      ring
    have hm_cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    calc (((K : ℝ) - 1) * ((K : ℝ) - 2)) / (K : ℝ) ^ 2
        = (1 / (K : ℝ) ^ 2) * (((K - 1 : ℕ) : ℝ) * (((K - 1 : ℕ) : ℝ) - 1)) := by
            rw [hm_cast]; ring
      _ = 2 * ((1 / (K : ℝ) ^ 2) * ∑ i ∈ Finset.range (K - 1), (i : ℝ)) := by
            rw [← hsum_range (K - 1)]; ring
      _ = 2 * ∑ j ∈ Finset.Ico 1 K, ((j : ℝ) - 1) / (K : ℝ) ^ 2 := by rw [hreindex]
      _ ≤ 2 * ∑ j ∈ Finset.Ico 1 K,
            ((j : ℝ) / (K : ℝ)) ^ 2 * _root_.Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) zero_le_two
  have hrat : 1 - 3 / (K : ℝ) ≤ (((K : ℝ) - 1) * ((K : ℝ) - 2)) / (K : ℝ) ^ 2 := by
    rw [show 1 - 3 / (K : ℝ) = ((K : ℝ) ^ 2 - 3 * (K : ℝ)) / (K : ℝ) ^ 2 by
      field_simp [hK_pos.ne']]
    gcongr
    nlinarith
  exact hrat.trans hsum_lb

/-! ### 3. Circle-Average Growth Bound and Supercritical Uniqueness -/

private lemma circleAverage_log_norm_shifted_fourier_le {lam : ℝ} (hlam : 0 < lam)
    {c : ℤ → ℂ} (hc : PaperLib.Complex.HasPolyGrowthSeq c) (w₀ : ℂ) :
    ∃ K₁ ≥ 0, ∃ K₀ ≥ 0, ∀ R ≥ 1,
      circleAverage (fun w ↦ _root_.Real.log ‖PaperLib.Complex.gaussianFourierEntire lam c (w +
        w₀)‖) 0 R ≤
        (_root_.Real.pi ^ 2 / (2 * lam)) * R ^ 2 + K₁ * R + K₀ := by
  obtain ⟨M, hM1, N, hbound⟩ := PaperLib.Complex.exists_norm_gaussianFourierEntire_le hlam hc
  let g : ℂ → ℂ := fun w ↦ PaperLib.Complex.gaussianFourierEntire lam c (w + w₀)
  have hg_an : AnalyticOnNhd ℂ g Set.univ := analyticOnNhd_shifted_fourier hlam hc w₀
  let K₁ : ℝ := (N : ℝ) + (_root_.Real.pi ^ 2 / lam) * (2 * |w₀.im|)
  let K₀ : ℝ := _root_.Real.log M + (N : ℝ) * |w₀.im| + (_root_.Real.pi ^ 2 / lam) * w₀.im ^ 2
  have hK₁_nn : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hK₀_nn : 0 ≤ K₀ :=
    add_nonneg (add_nonneg (_root_.Real.log_nonneg hM1) (by positivity)) (by positivity)
  refine ⟨K₁, hK₁_nn, K₀, hK₀_nn, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  let C_R : ℝ := K₁ * R + K₀
  have hCR_nn : 0 ≤ C_R := add_nonneg (mul_nonneg hK₁_nn hR_pos.le) hK₀_nn
  let V : ℂ → ℝ := fun w ↦ C_R + (_root_.Real.pi ^ 2 / lam) * w.im ^ 2
  have hV_cont : Continuous V := by fun_prop
  have hg_cint : CircleIntegrable (fun w ↦ _root_.Real.log ‖g w‖) 0 R :=
    (hg_an.mono (Set.subset_univ _)).meromorphicOn.circleIntegrable_log_norm
  have hV_cint : CircleIntegrable V 0 R := hV_cont.continuousOn.circleIntegrable'
  have hpt : ∀ w ∈ Metric.sphere (0 : ℂ) |R|, _root_.Real.log ‖g w‖ ≤ V w := by
    intro w hw
    have hwnorm : ‖w‖ = R := by
      rw [abs_of_pos hR_pos] at hw; simpa using hw
    have hwim : |w.im| ≤ R := (_root_.Complex.abs_im_le_norm w).trans_eq hwnorm
    rcases eq_or_ne (g w) 0 with hgw0 | hgw_ne
    · rw [hgw0, norm_zero, _root_.Real.log_zero]
      exact add_nonneg hCR_nn (by positivity)
    · have hgw_pos : 0 < ‖g w‖ := norm_pos_iff.mpr hgw_ne
      have h1_pos : 0 < 1 + |(w + w₀).im| := by positivity
      have hlog_bd : _root_.Real.log ‖g w‖ ≤
          _root_.Real.log M + (N : ℝ) * _root_.Real.log (1 + |(w + w₀).im|) +
            _root_.Real.pi ^ 2 * (w + w₀).im ^ 2 / lam := by
        have hb := _root_.Real.log_le_log hgw_pos (hbound (w + w₀))
        have hM_pos : 0 < M := by linarith
        rw [_root_.Real.log_mul (mul_pos hM_pos (pow_pos h1_pos N)).ne' (_root_.Real.exp_pos _).ne',
          _root_.Real.log_mul hM_pos.ne' (pow_pos h1_pos N).ne', _root_.Real.log_pow,
            _root_.Real.log_exp] at hb
        exact hb
      have hlog_lin : _root_.Real.log (1 + |(w + w₀).im|) ≤ R + |w₀.im| := by
        have htri : |(w + w₀).im| ≤ R + |w₀.im| := by
          rw [_root_.Complex.add_im]
          exact (abs_add_le _ _).trans (by linarith)
        calc _root_.Real.log (1 + |(w + w₀).im|)
            ≤ _root_.Real.log (_root_.Real.exp |(w + w₀).im|) :=
              _root_.Real.log_le_log h1_pos (by linarith [_root_.Real.add_one_le_exp |(w + w₀).im|])
          _ = |(w + w₀).im| := _root_.Real.log_exp _
          _ ≤ R + |w₀.im| := htri
      have hsq_exp : (w + w₀).im ^ 2 ≤ w.im ^ 2 + 2 * |w₀.im| * R + w₀.im ^ 2 := by
        rw [_root_.Complex.add_im]
        have hprod : w.im * w₀.im ≤ |w₀.im| * R := by
          calc w.im * w₀.im ≤ |w.im * w₀.im| := le_abs_self _
            _ = |w.im| * |w₀.im| := abs_mul _ _
            _ ≤ R * |w₀.im| := mul_le_mul_of_nonneg_right hwim (abs_nonneg _)
            _ = |w₀.im| * R := mul_comm _ _
        nlinarith
      have hterm2 : (N : ℝ) * _root_.Real.log (1 + |(w + w₀).im|) ≤ (N : ℝ) * (R + |w₀.im|) :=
        mul_le_mul_of_nonneg_left hlog_lin (Nat.cast_nonneg N)
      have hterm3 : _root_.Real.pi ^ 2 * (w + w₀).im ^ 2 / lam ≤
          (_root_.Real.pi ^ 2 / lam) * (w.im ^ 2 + 2 * |w₀.im| * R + w₀.im ^ 2) := by
        rw [show _root_.Real.pi ^ 2 * (w + w₀).im ^ 2 / lam =
          (_root_.Real.pi ^ 2 / lam) * (w + w₀).im ^ 2 by
          ring]
        exact mul_le_mul_of_nonneg_left hsq_exp (by positivity)
      dsimp [V, C_R, K₁, K₀]
      linarith
  have hmono := circleAverage_mono hg_cint hV_cint hpt
  have havg_V : circleAverage V 0 R = (_root_.Real.pi ^ 2 / (2 * lam)) * R ^ 2 + K₁ * R + K₀ := by
    rw [circleAverage_def, smul_eq_mul]
    have hfun : (fun θ : ℝ ↦ V (circleMap 0 R θ)) =
        fun θ : ℝ ↦ C_R + ((_root_.Real.pi ^ 2 / lam) * R ^ 2) * _root_.Real.sin θ ^ 2 := by
      ext θ
      dsimp [V]
      rw [circleMap_zero_im]
      ring
    have hsin_int : IntervalIntegrable
        (fun θ : ℝ ↦ ((_root_.Real.pi ^ 2 / lam) * R ^ 2) * _root_.Real.sin θ ^ 2)
        volume 0 (2 * _root_.Real.pi) :=
      (((_root_.Real.continuous_sin.pow 2).const_mul _).intervalIntegrable (μ :=
        volume) 0 (2 * _root_.Real.pi))
    rw [hfun, intervalIntegral.integral_add intervalIntegrable_const hsin_int,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_sin_sq]
    simp only [_root_.Real.sin_zero, zero_mul, _root_.Real.sin_two_pi, sub_zero, smul_eq_mul]
    dsimp [C_R]
    field_simp [_root_.Real.pi_ne_zero, hlam.ne']
    ring
  exact hmono.trans_eq havg_V

private lemma eq_zero_of_gaussianShiftSeries_one_eq_zero_on {lam : ℝ} (hlam : 0 < lam)
    {c : ℤ → ℂ} (hc : PaperLib.Complex.HasPolyGrowthSeq c) {Γ : Set ℝ}
    (hdens : (1 : ℝ≥0∞) < lowerBeurlingDensity Γ)
    (hzero : ∀ γ ∈ Γ, gaussianShiftSeries 1 lam c γ = 0) : c = 0 := by
  by_contra hc_ne
  have hC_zero : PaperLib.Complex.gaussianFourierEntire lam 0 = 0 := by
    ext z; simp [PaperLib.Complex.gaussianFourierEntire_def]
  have hC_ne : PaperLib.Complex.gaussianFourierEntire lam c ≠ 0 := fun hC0 ↦
    hc_ne (PaperLib.Complex.gaussianFourierEntire_inj hlam hc PaperLib.Complex.hasPolyGrowthSeq_zero
      (hC0.trans hC_zero.symm))
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ℂ, PaperLib.Complex.gaussianFourierEntire lam c w₀ ≠ 0 :=
    Function.ne_iff.mp hC_ne
  obtain ⟨D, hD1, R₀, hR₀, hcard⟩ :=
    exists_uniform_encard_ge_of_lt_lowerBeurlingDensity zero_le_one
      (by simpa using hdens)
  have hD_pos : 0 < D := by linarith
  obtain ⟨T₀, hT₀, C₁, _hC₁, C₂, _hC₂, hdiv_lb⟩ :=
    sum_divisor_closedBall_ge hlam hD_pos hR₀ hc hw₀ hzero hcard
  obtain ⟨K₁, _hK₁, K₀, hK₀, havg_ub⟩ :=
    circleAverage_log_norm_shifted_fourier_le hlam hc w₀
  let K : ℕ := max 2 (⌈6 * D / (D - 1)⌉₊ + 1)
  have hK2 : 2 ≤ K := le_max_left _ _
  have hK_gt : 6 * D / (D - 1) < (K : ℝ) := by
    have h1 : ⌈6 * D / (D - 1)⌉₊ + 1 ≤ K := le_max_right _ _
    have h2 : 6 * D / (D - 1) < (⌈6 * D / (D - 1)⌉₊ : ℝ) + 1 :=
      lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
    exact h2.trans_le (by exact_mod_cast h1)
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  let S₂ : ℝ := ∑ j ∈ Finset.Ico 1 K,
    ((j : ℝ) / (K : ℝ)) ^ 2 * _root_.Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ))
  have hS₂_lb : (D + 1) / 2 < D * (2 * S₂) := by
    have h3K : 3 / (K : ℝ) < (D - 1) / (2 * D) := by
      rw [div_lt_div_iff₀ hK_pos (by positivity)]
      have hmul := (div_lt_iff₀ (by linarith : 0 < D - 1)).mp hK_gt
      linarith
    have h2S : (D + 1) / (2 * D) < 2 * S₂ := by
      have hw := two_mul_sum_shell_weights_ge hK2
      have halg : 1 - (D - 1) / (2 * D) = (D + 1) / (2 * D) := by field_simp; ring
      linarith
    calc (D + 1) / 2 = D * ((D + 1) / (2 * D)) := by field_simp
      _ < D * (2 * S₂) := mul_lt_mul_of_pos_left h2S hD_pos
  let S₁ : ℝ := ∑ j ∈ Finset.Ico 1 K,
    ((j : ℝ) / (K : ℝ)) * _root_.Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ))
  let S₀ : ℝ := ∑ j ∈ Finset.Ico 1 K, _root_.Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ))
  let g : ℂ → ℂ := fun w ↦ PaperLib.Complex.gaussianFourierEntire lam c (w + w₀)
  have hg_an : AnalyticOnNhd ℂ g Set.univ := analyticOnNhd_shifted_fourier hlam hc w₀
  have hg0 : g 0 ≠ 0 := by simpa [g] using hw₀
  let δ₂ : ℝ := (_root_.Real.pi ^ 2 / (2 * lam)) * ((D - 1) / 2)
  have hδ₂_pos : 0 < δ₂ := by dsimp [δ₂]; positivity
  let L₁ : ℝ := K₁ + |C₁ * S₁|
  let L₀ : ℝ := K₀ + |C₂ * S₀| + |_root_.Real.log ‖g 0‖|
  let R : ℝ := max (K * T₀) (max 1 ((L₁ + L₀ + 1) / δ₂))
  have hR_ge_KT₀ : (K : ℝ) * T₀ ≤ R := le_max_left _ _
  have hR_ge1 : 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR_pos : 0 < R := by linarith
  have hR_big : (L₁ + L₀ + 1) / δ₂ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hjensen : circleAverage (fun w ↦ _root_.Real.log ‖g w‖) 0 R =
      (∑ᶠ u, (MeromorphicOn.divisor g (Metric.closedBall 0 R) u : ℝ) *
        _root_.Real.log (R * ‖(0 : ℂ) - u‖⁻¹)) + _root_.Real.log ‖g 0‖ := by
    have hj := (hg_an.mono (Set.subset_univ (s := Metric.closedBall 0 |R|))).circleAverage_log_norm
      hg0
    rw [abs_of_pos hR_pos] at hj
    exact hj
  have hshell_le := radial_shell_sum_divisor_le hg_an hg0 hR_pos hK2
  have hshell_lb : (_root_.Real.pi ^ 2 * D / lam) * S₂ * R ^ 2 - C₁ * S₁ * R - C₂ * S₀ ≤
      ∑ j ∈ Finset.Ico 1 K, _root_.Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) *
        ((∑ᶠ u, MeromorphicOn.divisor g (Metric.closedBall 0 (((j : ℝ) / K) * R)) u : ℤ) : ℝ) := by
    have hterm_lb : ∀ j ∈ Finset.Ico 1 K,
        _root_.Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) *
          (_root_.Real.pi ^ 2 * D / lam * (((j : ℝ) / K) * R) ^ 2 -
            C₁ * (((j : ℝ) / K) * R) - C₂) ≤
        _root_.Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) *
          ((∑ᶠ u,
            MeromorphicOn.divisor g (Metric.closedBall 0 (((j : ℝ) / K) * R)) u : ℤ) : ℝ) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
      have hw_nn : 0 ≤ _root_.Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) :=
        _root_.Real.log_nonneg ((one_le_div hj_pos).mpr (by exact_mod_cast Nat.le_succ j))
      have hrj_ge : T₀ ≤ ((j : ℝ) / K) * R := by
        have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
        calc T₀ = (1 / (K : ℝ)) * ((K : ℝ) * T₀) := by field_simp [hK_pos.ne']
          _ ≤ ((j : ℝ) / K) * R :=
            mul_le_mul (div_le_div_of_nonneg_right h1 hK_pos.le) hR_ge_KT₀
              (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (hdiv_lb _ hrj_ge) hw_nn
    have hsum_alg : (∑ j ∈ Finset.Ico 1 K, _root_.Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) *
        (_root_.Real.pi ^ 2 * D / lam * (((j : ℝ) / K) * R) ^ 2 -
          C₁ * (((j : ℝ) / K) * R) - C₂)) =
        (_root_.Real.pi ^ 2 * D / lam) * S₂ * R ^ 2 - C₁ * S₁ * R - C₂ * S₀ := by
      calc ∑ j ∈ Finset.Ico 1 K, _root_.Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) *
            (_root_.Real.pi ^ 2 * D / lam * (((j : ℝ) / K) * R) ^ 2 -
              C₁ * (((j : ℝ) / K) * R) - C₂)
          = ∑ j ∈ Finset.Ico 1 K,
              ((_root_.Real.pi ^ 2 * D / lam) *
                  (((j : ℝ) / (K : ℝ)) ^ 2 * _root_.Real.log (((j +
                    1 : ℕ) : ℝ) / (j : ℝ))) * R ^ 2 -
                C₁ * (((j : ℝ) / (K : ℝ)) * _root_.Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ))) * R -
                C₂ * _root_.Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ))) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (_root_.Real.pi ^ 2 * D / lam) * S₂ * R ^ 2 - C₁ * S₁ * R - C₂ * S₀ := by
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
            dsimp [S₂, S₁, S₀]
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [← hsum_alg]
    exact Finset.sum_le_sum hterm_lb
  have havg_R : circleAverage (fun w ↦ _root_.Real.log ‖g w‖) 0 R ≤
      (_root_.Real.pi ^ 2 / (2 * lam)) * R ^ 2 + K₁ * R + K₀ := havg_ub R hR_ge1
  have hdiv_ub : (_root_.Real.pi ^ 2 * D / lam) * S₂ * R ^ 2 - C₁ * S₁ * R - C₂ * S₀ ≤
      (_root_.Real.pi ^ 2 / (2 * lam)) * R ^ 2 + K₁ * R + K₀ - _root_.Real.log ‖g 0‖ := by
    have h1 := hshell_lb.trans hshell_le
    have h2 : (∑ᶠ u, (MeromorphicOn.divisor g (Metric.closedBall 0 R) u : ℝ) *
        _root_.Real.log (R * ‖(0 : ℂ) - u‖⁻¹)) =
        circleAverage (fun w ↦ _root_.Real.log ‖g w‖) 0 R - _root_.Real.log ‖g 0‖ := by
      linarith [hjensen]
    rw [h2] at h1
    linarith [h1, havg_R]
  have hquad_le : δ₂ * R ^ 2 ≤ L₁ * R + L₀ := by
    have hcoeff : (_root_.Real.pi ^ 2 / (2 * lam)) * ((D + 1) / 2) ≤
      (_root_.Real.pi ^ 2 * D / lam) * S₂ := by
      have h1 : (_root_.Real.pi ^ 2 / (2 * lam)) * ((D + 1) / 2) ≤
          (_root_.Real.pi ^ 2 / (2 * lam)) * (D * (2 * S₂)) :=
        mul_le_mul_of_nonneg_left hS₂_lb.le (by positivity)
      exact h1.trans_eq (by ring)
    have hR2_lb : (_root_.Real.pi ^ 2 / (2 * lam)) * ((D + 1) / 2) * R ^ 2 ≤
        (_root_.Real.pi ^ 2 * D / lam) * S₂ * R ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff (sq_nonneg R)
    have hdiff_eq : (_root_.Real.pi ^ 2 / (2 * lam)) * ((D + 1) / 2) * R ^ 2 -
        (_root_.Real.pi ^ 2 / (2 * lam)) * R ^ 2 = δ₂ * R ^ 2 := by
      dsimp [δ₂]; ring
    have habs1 : C₁ * S₁ * R ≤ |C₁ * S₁| * R :=
      mul_le_mul_of_nonneg_right (le_abs_self (C₁ * S₁)) hR_pos.le
    have habs2 : C₂ * S₀ ≤ |C₂ * S₀| := le_abs_self (C₂ * S₀)
    have habs3 : -_root_.Real.log ‖g 0‖ ≤ |_root_.Real.log ‖g 0‖| := neg_le_abs _
    calc δ₂ * R ^ 2
        = (_root_.Real.pi ^ 2 / (2 * lam)) * ((D + 1) / 2) * R ^ 2 -
            (_root_.Real.pi ^ 2 / (2 * lam)) * R ^ 2 := hdiff_eq.symm
      _ ≤ (_root_.Real.pi ^ 2 * D / lam) * S₂ * R ^ 2 -
            (_root_.Real.pi ^ 2 / (2 * lam)) * R ^ 2 := by linarith
      _ ≤ K₁ * R + C₁ * S₁ * R + K₀ + C₂ * S₀ - _root_.Real.log ‖g 0‖ := by linarith [hdiv_ub]
      _ ≤ K₁ * R + |C₁ * S₁| * R + K₀ + |C₂ * S₀| + |_root_.Real.log ‖g 0‖| := by linarith
      _ = L₁ * R + L₀ := by dsimp [L₁, L₀]; ring
  have hquad_gt : L₁ * R + L₀ < δ₂ * R ^ 2 := by
    have hmul : L₁ + L₀ + 1 ≤ R * δ₂ := (div_le_iff₀ hδ₂_pos).mp hR_big
    have hL₀_nn : 0 ≤ L₀ := by dsimp [L₀]; positivity
    have hR_mul : (L₁ + L₀ + 1) * R ≤ δ₂ * R ^ 2 := by nlinarith
    nlinarith
  exact hquad_le.not_gt hquad_gt

/-- **Supercritical Zero-Density Uniqueness**: if a Gaussian shift-invariant series with
polynomial-growth coefficients `c : ℤ → ℂ` vanishes on a subset `Γ ⊆ ℝ` whose lower linear
Beurling density strictly exceeds `β⁻¹`, then `c = 0`. -/
theorem eq_zero_of_gaussianShiftSeries_eq_zero_on {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    {c : ℤ → ℂ} (hc : PaperLib.Complex.HasPolyGrowthSeq c) {Γ : Set ℝ}
    (hdens : ENNReal.ofReal β⁻¹ < lowerBeurlingDensity Γ)
    (hzero : ∀ γ ∈ Γ, gaussianShiftSeries β lam c γ = 0) : c = 0 := by
  let Γ' : Set ℝ := (β⁻¹ * ·) '' Γ
  have hdens' : (1 : ℝ≥0∞) < lowerBeurlingDensity Γ' := by
    rw [lowerBeurlingDensity_image_mul_left (inv_pos.mpr hβ), inv_inv]
    have hβ_pos : (0 : ℝ≥0∞) < ENNReal.ofReal β := ENNReal.ofReal_pos.mpr hβ
    calc (1 : ℝ≥0∞) = ENNReal.ofReal β⁻¹ * ENNReal.ofReal β := by
          rw [← ENNReal.ofReal_mul (inv_pos.mpr hβ).le, inv_mul_cancel₀ hβ.ne', ENNReal.ofReal_one]
      _ < lowerBeurlingDensity Γ * ENNReal.ofReal β :=
          ENNReal.mul_lt_mul_left hβ_pos.ne' ENNReal.ofReal_ne_top hdens
      _ = ENNReal.ofReal β * lowerBeurlingDensity Γ := mul_comm _ _
  have hzero' : ∀ u ∈ Γ', gaussianShiftSeries 1 (β ^ 2 * lam) c u = 0 := by
    rintro _ ⟨γ, hγ, rfl⟩
    rw [← gaussianShiftSeries_mul β lam c (β⁻¹ * γ), mul_inv_cancel_left₀ hβ.ne', hzero γ hγ]
  exact eq_zero_of_gaussianShiftSeries_one_eq_zero_on (mul_pos (sq_pos_of_pos hβ) hlam) hc
    hdens' hzero'

/-- Two Gaussian shift-invariant series with polynomial-growth coefficients that agree on a subset
`Γ ⊆ ℝ` with `ENNReal.ofReal β⁻¹ < PaperLib.Real.lowerBeurlingDensity Γ` have identical coefficient
sequences. -/
theorem gaussianShiftSeries_eq_of_eqOn {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    {c₁ c₂ : ℤ → ℂ} (hc₁ : PaperLib.Complex.HasPolyGrowthSeq c₁)
    (hc₂ : PaperLib.Complex.HasPolyGrowthSeq c₂)
    {Γ : Set ℝ} (hdens : ENNReal.ofReal β⁻¹ < lowerBeurlingDensity Γ)
    (heq : ∀ γ ∈ Γ,
      gaussianShiftSeries β lam c₁ γ = gaussianShiftSeries β lam c₂ γ) :
    c₁ = c₂ := by
  have hsub : c₁ - c₂ = 0 :=
    eq_zero_of_gaussianShiftSeries_eq_zero_on hβ hlam (hc₁.sub hc₂) hdens fun γ hγ ↦ by
      rw [gaussianShiftSeries_sub hβ hlam hc₁ hc₂, heq γ hγ, sub_self]
  exact sub_eq_zero.mp hsub

/-- Injectivity of `PaperLib.Real.gaussianShiftSeries β lam` on bounded coefficient sequences
`ℓ^∞(ℤ)`. -/
theorem gaussianShiftSeries_inj_memℓp {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    {c₁ c₂ : ℤ → ℂ} (hc₁ : Memℓp c₁ ∞) (hc₂ : Memℓp c₂ ∞)
    (heq : gaussianShiftSeries β lam c₁ = gaussianShiftSeries β lam c₂) :
    c₁ = c₂ :=
  gaussianShiftSeries_eq_of_eqOn hβ hlam
    (PaperLib.Complex.HasPolyGrowthSeq.of_memℓp_infty hc₁)
    (PaperLib.Complex.HasPolyGrowthSeq.of_memℓp_infty hc₂)
    (Γ := Set.univ) (by simp [ENNReal.ofReal_lt_top])
    (fun γ _ ↦ congrFun heq γ)

end PaperLib.Real
