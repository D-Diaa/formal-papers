module

public import PaperLib.NumberTheory.Pretentious.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula
public import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne

import PaperLib.Dynamics.NilfactorGowers.LandauLogDeriv
import PaperLib.Dynamics.NilfactorGowers.ZeroFreeRegion
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroFree
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Vinogradov Zero-Free Strip, Prime-Power Error, and Shifted Perron Support

Support lemmas for `PaperLib.NumberTheory.Multiplicative.Pretentious.PrimeZetaBound`:

1. `PaperLib.Pretentious.exists_logDeriv_riemannZeta₁_vinogradov_bound`: explicit Vinogradov
   zero-free region (exponent `9/10`) and strip bound for `logDeriv riemannZeta₁`.
2. `PaperLib.Pretentious.norm_sum_primesInRange_sub_vonMangoldt_le`: prime-power error
   comparing `Pretentious.primesInRange P Q` with `vonMangoldt` on `Ioc ⌊P⌋₊ ⌊Q⌋₊`.
3. `PaperLib.Pretentious.sum_inv_Icc_le_one_add_log`: elementary harmonic sum bound.
4. `PaperLib.Pretentious.exists_perron_shifted_vonMangoldt_le`: truncated Perron formula error
   bound for the shifted von Mangoldt series `Λ(n) n^{-s}` at half-integers.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ComplexConjugate ArithmeticFunction

namespace PaperLib.Pretentious

/-! ### Section 1: Vinogradov Zero-Free Region (`α = 9/10`) and `ζ₁'/ζ₁` Strip Bound -/

private lemma exists_zero_free_on_box (T : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ s : ℂ, |s.im| ≤ T → 1 - δ ≤ s.re → riemannZeta s ≠ 0 := by
  set S : Finset ℂ := RiemannZeta.zetaZerosInBox 0 T
  rcases S.eq_empty_or_nonempty with hE | hne
  · refine ⟨1 / 2, by norm_num, le_rfl, fun s him hre h0 ↦ ?_⟩
    by_cases h1 : 1 ≤ s.re
    · exact riemannZeta_ne_zero_of_one_le_re h1 h0
    · have hm : s ∈ S := RiemannZeta.mem_zetaZerosInBox.mpr ⟨h0, by linarith, by linarith, him⟩
      rw [hE] at hm; exact Finset.notMem_empty s hm
  · set M : Finset ℝ := S.image (fun ρ ↦ 1 - ρ.re)
    have hMne : M.Nonempty := hne.image _
    have hm_pos : 0 < M.min' hMne := by
      rcases mem_image.mp (M.min'_mem hMne) with ⟨ρ, hρ, hEq⟩
      linarith [(RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ).2]
    refine ⟨min (1 / 2) (M.min' hMne / 2), by positivity, min_le_left _ _, fun s him hre h0 ↦ ?_⟩
    by_cases h1 : 1 ≤ s.re
    · exact riemannZeta_ne_zero_of_one_le_re h1 h0
    · have hm : s ∈ S := RiemannZeta.mem_zetaZerosInBox.mpr
        ⟨h0, by linarith [min_le_left (1 / 2 : ℝ) (M.min' hMne / 2)], by linarith, him⟩
      linarith [M.min'_le _ (mem_image.mpr ⟨s, hm, rfl⟩),
        min_le_right (1 / 2 : ℝ) (M.min' hMne / 2)]

private lemma ball_ratio_bound_nine_tenths {T₀ C_ζ' γ : ℝ} (hT₀ : 32 ≤ T₀)
    (hγ_T₀ : T₀ + 1 ≤ γ) (hγ_100 : 100 ≤ γ)
    (hstrip : ∀ s : ℂ, T₀ ≤ |s.im| → 1 - (Real.log |s.im|) ^ (-(4 / 5 : ℝ)) ≤ s.re →
      s.re ≤ 2 → ‖riemannZeta s‖ ≤ C_ζ' * Real.log |s.im|)
    {R η : ℝ} (hR_pos : 0 < R) (hR_le : R ≤ 1 / 4) (hη_pos : 0 < η) (hη_half : η ≤ 1 / 2)
    (hR_eq : R = (1 / 2 : ℝ) * (Real.log (3 * γ)) ^ (-(4 / 5 : ℝ)))
    (hη_eq : η = (1 / 10000 : ℝ) * (Real.log (3 * γ)) ^ (-(9 / 10 : ℝ)))
    {t₀ : ℝ} (ht₀_lo : γ ≤ t₀) (ht₀_hi : t₀ ≤ 2 * γ)
    {z : ℂ} (hz : z ∈ closedBall (((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) R) :
    ‖riemannZeta z‖ ≤
      (30000 * max 1 C_ζ' * (Real.log (3 * γ)) ^ (19 / 10 : ℝ)) *
        ‖riemannZeta (((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I)‖ := by
  set C_ζ : ℝ := max 1 C_ζ'
  set L : ℝ := Real.log (3 * γ)
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  set s₀ : ℂ := ((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I
  have hdist : ‖z - s₀‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hz
  have hre_d : |z.re - (1 + η)| ≤ R := by
    simpa [s₀] using (Complex.abs_re_le_norm (z - s₀)).trans hdist
  have him_d : |z.im - t₀| ≤ R := by
    simpa [s₀] using (Complex.abs_im_le_norm (z - s₀)).trans hdist
  have hzim_lo : T₀ ≤ z.im := by linarith [(abs_le.mp him_d).1]
  have hzim_hi : z.im ≤ 3 * γ := by linarith [(abs_le.mp him_d).2]
  have hz_im_abs : |z.im| = z.im := abs_of_pos (by linarith)
  have hlog_z_le : Real.log |z.im| ≤ L := by
    rw [hz_im_abs]; exact Real.log_le_log (by linarith) hzim_hi
  have hz_re_lo : 1 - (Real.log |z.im|) ^ (-(4 / 5 : ℝ)) ≤ z.re := by
    have hlog_z_pos : 0 < Real.log |z.im| := by rw [hz_im_abs]; exact Real.log_pos (by linarith)
    have h1 : L ^ (-(4 / 5 : ℝ)) ≤ (Real.log |z.im|) ^ (-(4 / 5 : ℝ)) := by
      rw [Real.rpow_neg hL_pos.le, Real.rpow_neg hlog_z_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hlog_z_pos _)
        (Real.rpow_le_rpow hlog_z_pos.le hlog_z_le (by norm_num))
    linarith [(abs_le.mp hre_d).1, hR_eq, Real.rpow_pos_of_pos hL_pos (-(4 / 5 : ℝ))]
  have hζz : ‖riemannZeta z‖ ≤ C_ζ * L :=
    (hstrip z (by rwa [hz_im_abs]) hz_re_lo (by linarith [(abs_le.mp hre_d).2])).trans
      (mul_le_mul (le_max_right 1 C_ζ') hlog_z_le
        (Real.log_nonneg (by rw [hz_im_abs]; linarith)) (by positivity))
  have hs₀_re : 1 < s₀.re := by simp [s₀]; linarith
  have hζs₀_inv : ‖(riemannZeta s₀)⁻¹‖ ≤ 3 / η := by
    have h1 := MeasureTheory.PolynomialSiegelWalfisz.norm_inv_riemannZeta_le hs₀_re
    rw [show s₀.re - 1 = η by simp [s₀]] at h1
    have h2 : (2 : ℝ) ≤ 2 / η := (le_div_iff₀ hη_pos).mpr (by linarith)
    have h3 : η⁻¹ + 2 ≤ 3 / η := by
      rw [← one_div]; linarith [show (3 : ℝ) / η = 1 / η + 2 / η by ring]
    exact h1.trans h3
  refine (div_le_iff₀ (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hs₀_re))).mp ?_
  rw [div_eq_mul_inv, ← norm_inv]
  calc ‖riemannZeta z‖ * ‖(riemannZeta s₀)⁻¹‖
      ≤ (C_ζ * L) * (3 / η) := mul_le_mul hζz hζs₀_inv (norm_nonneg _) (by positivity)
    _ = 30000 * C_ζ * L ^ (19 / 10 : ℝ) := by
          rw [hη_eq, Real.rpow_neg hL_pos.le, show (19 / 10 : ℝ) = 1 + 9 / 10 by norm_num,
            Real.rpow_add hL_pos, Real.rpow_one]
          field_simp [(Real.rpow_pos_of_pos hL_pos (9 / 10 : ℝ)).ne']; ring

/-- Explicit Vinogradov zero-free region with exponent `9 / 10`. -/
private lemma exists_vinogradov_zero_free_nine_tenths :
    ∃ c : ℝ, 0 < c ∧
      ∀ s : ℂ, 1 - c / (Real.log (|s.im| + 3)) ^ (9 / 10 : ℝ) ≤ s.re → riemannZeta s ≠ 0 := by
  obtain ⟨T₀, hT₀, C_ζ', hC_ζ', hstrip⟩ :=
    RiemannZeta.exists_norm_riemannZeta_le_log_vinogradov_strip
  obtain ⟨C₁, hC₁, hld_bound⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_norm_logDeriv_LFunction_le_inv_add
  set C_ζ : ℝ := max 1 C_ζ'
  have hC_ζ1 : 1 ≤ C_ζ := le_max_left _ _
  have hev : ∀ᶠ γ : ℝ in atTop,
      max (T₀ + 1) 100 ≤ γ ∧
      (1 / 2 : ℝ) * (Real.log (3 * γ)) ^ (-(4 / 5 : ℝ)) ≤ 1 / 4 ∧
      (1 / 10000 : ℝ) * (Real.log (3 * γ)) ^ (-(9 / 10 : ℝ)) ≤
        (1 / 8 : ℝ) * (Real.log (3 * γ)) ^ (-(4 / 5 : ℝ)) ∧
      3 * C₁ + 500 * (Real.log (30000 * C_ζ) + (19 / 10 : ℝ) * Real.log (Real.log (3 * γ))) *
        (Real.log (3 * γ)) ^ (4 / 5 : ℝ) ≤ 5000 * (Real.log (3 * γ)) ^ (9 / 10 : ℝ) := by
    have htL : Tendsto (fun γ : ℝ ↦ Real.log (3 * γ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
    have hR_ev : ∀ᶠ L : ℝ in atTop, (1 / 2 : ℝ) * L ^ (-(4 / 5 : ℝ)) ≤ 1 / 4 := by
      have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 4 / 5 by norm_num)).eventually_le_const
        (by norm_num : (0 : ℝ) < 1 / 2)
      filter_upwards [h] with L hL; linarith
    have hη_ev : ∀ᶠ L : ℝ in atTop,
        (1 / 10000 : ℝ) * L ^ (-(9 / 10 : ℝ)) ≤ (1 / 8 : ℝ) * L ^ (-(4 / 5 : ℝ)) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
      have h1 := Real.rpow_le_rpow_of_exponent_le hL (show -(9 / 10 : ℝ) ≤ -(4 / 5) by norm_num)
      linarith [Real.rpow_nonneg (by linarith : 0 ≤ L) (-(4 / 5 : ℝ))]
    have hmain_ev : ∀ᶠ L : ℝ in atTop,
        3 * C₁ + 500 * (Real.log (30000 * C_ζ) + (19 / 10 : ℝ) * Real.log L) *
          L ^ (4 / 5 : ℝ) ≤ 5000 * L ^ (9 / 10 : ℝ) := by
      have ho := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)
      filter_upwards [ho.bound (show (0 : ℝ) < 1 by norm_num),
        (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).eventually_ge_atTop
          (max (|Real.log (30000 * C_ζ)| + 1) 1),
        (tendsto_rpow_atTop (show (0 : ℝ) < 9 / 10 by norm_num)).eventually_ge_atTop C₁,
        eventually_ge_atTop (1 : ℝ)] with L hLo hL10 hL90 hL1
      have hL_pos : 0 < L := by linarith
      rw [Real.norm_of_nonneg (Real.log_nonneg hL1),
        Real.norm_of_nonneg (Real.rpow_nonneg hL_pos.le _), one_mul] at hLo
      have hsum : Real.log (30000 * C_ζ) + (19 / 10 : ℝ) * Real.log L ≤ 3 * L ^ (1 / 10 : ℝ) := by
        linarith [le_abs_self (Real.log (30000 * C_ζ)),
          le_max_left (|Real.log (30000 * C_ζ)| + 1) 1, Real.rpow_nonneg hL_pos.le (1 / 10 : ℝ)]
      have hmul : 500 * (Real.log (30000 * C_ζ) + (19 / 10 : ℝ) * Real.log L) *
          L ^ (4 / 5 : ℝ) ≤ 1500 * L ^ (9 / 10 : ℝ) := by
        calc _ ≤ 500 * (3 * L ^ (1 / 10 : ℝ)) * L ^ (4 / 5 : ℝ) := by gcongr
          _ = 1500 * (L ^ (1 / 10 : ℝ) * L ^ (4 / 5 : ℝ)) := by ring
          _ = 1500 * L ^ (9 / 10 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
      linarith
    filter_upwards [eventually_ge_atTop (max (T₀ + 1) 100),
      htL.eventually hR_ev, htL.eventually hη_ev, htL.eventually hmain_ev]
      with γ h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  rcases eventually_atTop.mp hev with ⟨T₁, hT₁⟩
  obtain ⟨δ_box, hδ_pos, _, hbox⟩ := exists_zero_free_on_box T₁
  set c : ℝ := min (1 / 200000 : ℝ) (δ_box * (Real.log 3) ^ (9 / 10 : ℝ))
  have hc_pos : 0 < c := by have : 0 < Real.log 3 := Real.log_pos (by norm_num); positivity
  have hpos_im : ∀ ρ : ℂ, T₁ ≤ ρ.im → ρ.re < 1 →
      1 - (1 / 200000 : ℝ) / (Real.log (ρ.im + 3)) ^ (9 / 10 : ℝ) ≤ ρ.re →
      riemannZeta ρ ≠ 0 := by
    intro ρ hγ_ge hβ_lt hβ_lo hζρ
    rcases hT₁ ρ.im hγ_ge with ⟨hγ_max, hR_le, hη_le, hkey⟩
    have hγ_T₀ : T₀ + 1 ≤ ρ.im := (le_max_left _ _).trans hγ_max
    have hγ_100 : 100 ≤ ρ.im := (le_max_right _ _).trans hγ_max
    set β : ℝ := ρ.re
    set γ : ℝ := ρ.im
    set L : ℝ := Real.log (3 * γ)
    have hL_ge : 1 ≤ L := (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
    have hL_pos : 0 < L := by linarith
    set R : ℝ := (1 / 2 : ℝ) * L ^ (-(4 / 5 : ℝ))
    set η : ℝ := (1 / 10000 : ℝ) * L ^ (-(9 / 10 : ℝ))
    have hR_pos : 0 < R := by positivity
    have hη_pos : 0 < η := by positivity
    have hη_le_R : η ≤ R / 4 := by
      rwa [show R / 4 = (1 / 8 : ℝ) * L ^ (-(4 / 5 : ℝ)) by dsimp only [R]; ring]
    have hη_half : η ≤ 1 / 2 := by linarith
    set M_val : ℝ := 30000 * C_ζ * L ^ (19 / 10 : ℝ)
    set M : ℝ := Real.log M_val
    have hMval_ge : 2 ≤ M_val := by
      have : (1 : ℝ) ≤ L ^ (19 / 10 : ℝ) := Real.one_le_rpow hL_ge (by norm_num)
      dsimp only [M_val]; nlinarith
    have hM_pos : 0 < M := Real.log_pos (by linarith)
    have hexpM : Real.exp M = M_val := Real.exp_log (by linarith)
    have hkey' : 3 * C₁ + 250 * M / R ≤ 1 / (2 * η) := by
      have hM_eq : M = Real.log (30000 * C_ζ) + (19 / 10 : ℝ) * Real.log L := by
        dsimp only [M, M_val]
        rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hL_pos _).ne', Real.log_rpow hL_pos]
      have h250 : 250 * M / R =
          500 * (Real.log (30000 * C_ζ) + (19 / 10 : ℝ) * Real.log L) * L ^ (4 / 5 : ℝ) := by
        rw [hM_eq]; dsimp only [R]; rw [Real.rpow_neg hL_pos.le]; field_simp; ring
      have h1_2η : 1 / (2 * η) = 5000 * L ^ (9 / 10 : ℝ) := by
        dsimp only [η]; rw [Real.rpow_neg hL_pos.le]; field_simp; ring
      rw [h250, h1_2η]; exact hkey
    have h1mβ_le : 1 - β ≤ (1 / 10 : ℝ) * η := by
      have hlog3γ : L ≤ 2 * Real.log (γ + 3) := by
        calc L ≤ Real.log ((γ + 3) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
          _ = 2 * Real.log (γ + 3) := by rw [Real.log_pow, Nat.cast_ofNat]
      have hpow : L ^ (9 / 10 : ℝ) ≤ 2 * (Real.log (γ + 3)) ^ (9 / 10 : ℝ) := by
        calc L ^ (9 / 10 : ℝ) ≤ (2 * Real.log (γ + 3)) ^ (9 / 10 : ℝ) :=
              Real.rpow_le_rpow hL_pos.le hlog3γ (by norm_num)
          _ = (2 : ℝ) ^ (9 / 10 : ℝ) * (Real.log (γ + 3)) ^ (9 / 10 : ℝ) :=
              Real.mul_rpow (by norm_num) (Real.log_nonneg (by linarith))
          _ ≤ 2 * (Real.log (γ + 3)) ^ (9 / 10 : ℝ) := mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq
                (Real.rpow_one _)) (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
      have hη_ge : (1 / 200000 : ℝ) / (Real.log (γ + 3)) ^ (9 / 10 : ℝ) ≤ (1 / 10 : ℝ) * η := by
        dsimp only [η]; rw [Real.rpow_neg hL_pos.le]
        have hpos' : 0 < (Real.log (γ + 3)) ^ (9 / 10 : ℝ) :=
          Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
        rw [show (1 / 10 : ℝ) * ((1 / 10000 : ℝ) * (L ^ (9 / 10 : ℝ))⁻¹) =
            (1 / 100000 : ℝ) / L ^ (9 / 10 : ℝ) by ring,
          div_le_div_iff₀ hpos' (Real.rpow_pos_of_pos hL_pos _)]; linarith
      linarith
    set s₁ : ℂ := ((1 + η : ℝ) : ℂ) + (γ : ℂ) * I
    set s₂ : ℂ := ((1 + η : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * I
    have han_ball : ∀ t₀ : ℝ, γ ≤ t₀ → AnalyticOnNhd ℂ riemannZeta
        (closedBall (((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) R) := fun t₀ ht₀ z hz ↦ by
      have him_d : |z.im - t₀| ≤ R := by
        simpa using (Complex.abs_im_le_norm (z - (((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I))).trans
          (by simpa only [mem_closedBall, dist_eq_norm] using hz)
      exact analyticOn_riemannZeta z (fun h ↦ by
        rw [h, one_im] at him_d; linarith [(abs_le.mp him_d).1])
    have hre_zeros : ∀ (s₀ : ℂ), 1 < s₀.re → ∀ w ∈ closedBall s₀ (R / 2),
        riemannZeta w = 0 → w.re ≤ s₀.re := fun s₀ hs₀ w _ hw0 ↦ by
      by_contra hgt; push Not at hgt; exact riemannZeta_ne_zero_of_one_lt_re (hs₀.trans hgt) hw0
    have hs₁_sub : s₁ - ρ = ((1 + η - β : ℝ) : ℂ) := by apply Complex.ext <;> simp [s₁, β, γ]
    have hρ_ball : ρ ∈ closedBall s₁ (R / 2) := by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev, hs₁_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]; linarith
    have hbd1 := MeasureTheory.PolynomialSiegelWalfisz.neg_re_logDeriv_le_sub_sum_of_re_le
      (f := riemannZeta) (s₀ := s₁) hR_pos hM_pos (han_ball γ le_rfl)
      (riemannZeta_ne_zero_of_one_lt_re (by simp [s₁]; linarith))
      (fun z hz ↦ by
        rw [hexpM]
        exact ball_ratio_bound_nine_tenths hT₀ hγ_T₀ hγ_100 hstrip hR_pos hR_le hη_pos hη_half
          rfl rfl le_rfl (by linarith) hz)
      (hre_zeros s₁ (by simp [s₁]; linarith)) {ρ}
      (fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; exact ⟨hρ_ball, hζρ⟩)
    have hbd2 := MeasureTheory.PolynomialSiegelWalfisz.neg_re_logDeriv_le_sub_sum_of_re_le
      (f := riemannZeta) (s₀ := s₂) hR_pos hM_pos (han_ball (2 * γ) (by linarith))
      (riemannZeta_ne_zero_of_one_lt_re (by simp [s₂]; linarith))
      (fun z hz ↦ by
        rw [hexpM]
        exact ball_ratio_bound_nine_tenths hT₀ hγ_T₀ hγ_100 hstrip hR_pos hR_le hη_pos hη_half
          rfl rfl (by linarith) le_rfl hz)
      (hre_zeros s₂ (by simp [s₂]; linarith)) ∅ (by simp)
    simp only [Finset.sum_singleton, Finset.sum_empty, sub_zero] at hbd1 hbd2
    rw [show ((s₁ - ρ)⁻¹).re = 1 / (1 + η - β) by
      rw [hs₁_sub, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]] at hbd1
    have h0_bd : -(logDeriv riemannZeta ((1 + η : ℝ) : ℂ)).re ≤ 1 / η + C₁ := by
      have h1 := hld_bound 1 (1 : DirichletCharacter ℂ 1) ((1 + η : ℝ) : ℂ) (by simp; linarith)
      rw [DirichletCharacter.LFunction_modOne_eq] at h1
      simp only [ofReal_re, add_sub_cancel_left] at h1
      have h2 : (-logDeriv riemannZeta ((1 + η : ℝ) : ℂ)).re ≤ η⁻¹ + C₁ :=
        (Complex.re_le_norm _).trans (by rw [norm_neg]; exact h1)
      simpa only [neg_re, one_div] using h2
    have h341 := MeasureTheory.PolynomialSiegelWalfisz.threeFourOne_neg_re_logDeriv_nonneg
      (1 : DirichletCharacter ℂ 1) (σ := 1 + η) (by linarith) γ
    simp only [one_pow, DirichletCharacter.LFunction_modOne_eq, neg_re] at h341
    have hcomb : 4 / (1 + η - β) ≤ 7 / (2 * η) := by
      have h1 : 3 * (1 / η) + 1 / (2 * η) = 7 / (2 * η) := by field_simp [hη_pos.ne']; ring
      have h2 : 4 * (50 * M / R) + 50 * M / R = 250 * M / R := by ring
      have h3 : 4 / (1 + η - β) = 4 * (1 / (1 + η - β)) := by ring
      have h341' : 0 ≤ 3 * -(logDeriv riemannZeta ((1 + η : ℝ) : ℂ)).re +
          4 * -(logDeriv riemannZeta s₁).re + -(logDeriv riemannZeta s₂).re := h341
      linarith only [h0_bd, hbd1, hbd2, h341', hkey', h1, h2, h3]
    rw [div_le_div_iff₀ (by linarith) (by positivity)] at hcomb; linarith
  refine ⟨c, hc_pos, fun s hs_re ↦ ?_⟩
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1
  · by_cases hsmall : |s.im| ≤ T₁
    · have hpow_ge : (Real.log 3) ^ (9 / 10 : ℝ) ≤ (Real.log (|s.im| + 3)) ^ (9 / 10 : ℝ) :=
        Real.rpow_le_rpow (Real.log_nonneg (by norm_num))
          (Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])) (by norm_num)
      have hpos3 : 0 < (Real.log 3) ^ (9 / 10 : ℝ) :=
        Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _
      have hc_le : c / (Real.log (|s.im| + 3)) ^ (9 / 10 : ℝ) ≤ δ_box := by
        calc c / (Real.log (|s.im| + 3)) ^ (9 / 10 : ℝ)
            ≤ (δ_box * (Real.log 3) ^ (9 / 10 : ℝ)) / (Real.log 3) ^ (9 / 10 : ℝ) :=
              div_le_div₀ (by positivity) (min_le_right _ _) hpos3 hpow_ge
          _ = δ_box := mul_div_cancel_right₀ _ hpos3.ne'
      exact hbox s hsmall (by linarith)
    · push Not at hsmall
      have hc_le' : c / (Real.log (|s.im| + 3)) ^ (9 / 10 : ℝ) ≤
          (1 / 200000 : ℝ) / (Real.log (|s.im| + 3)) ^ (9 / 10 : ℝ) :=
        div_le_div_of_nonneg_right (min_le_left _ _)
          (Real.rpow_nonneg (Real.log_nonneg (by linarith [abs_nonneg s.im])) _)
      rcases le_or_gt 0 s.im with h | h
      · rw [abs_of_nonneg h] at hsmall hs_re hc_le'
        exact hpos_im s hsmall.le (by linarith) (by linarith)
      · rw [abs_of_neg h] at hsmall hs_re hc_le'
        intro h0
        exact hpos_im (conj s) (by simpa using hsmall.le) (by simpa using lt_of_not_ge h1)
          (by simpa using (by linarith :
            1 - (1 / 200000 : ℝ) / (Real.log (-s.im + 3)) ^ (9 / 10 : ℝ) ≤ s.re))
          (by rw [riemannZeta_conj, h0, map_zero])

/-- Uniform zero-free region and `logDeriv riemannZeta₁` bound in the Vinogradov strip
with exponent `9/10`. -/
theorem exists_logDeriv_riemannZeta₁_vinogradov_bound :
    ∃ c_zf C_ld : ℝ, 0 < c_zf ∧ c_zf ≤ 1 / 20 ∧ 0 < C_ld ∧
      ∀ T : ℝ, 1 ≤ T →
        let r : ℝ := c_zf / (Real.log (T + 4)) ^ (9 / 10 : ℝ)
        (∀ w : ℂ, 1 - 3 * r ≤ w.re → |w.im| ≤ T + 1 → riemannZeta₁ w ≠ 0) ∧
        (∀ z : ℂ, 1 - r ≤ z.re → z.re ≤ 2 → |z.im| ≤ T →
          ‖logDeriv riemannZeta₁ z‖ ≤ C_ld * (Real.log (T + 4)) ^ 2) := by
  obtain ⟨c, hc_pos, hzf⟩ := exists_vinogradov_zero_free_nine_tenths
  obtain ⟨C₀, hC₀_pos, hld⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_logDeriv_riemannZeta₁_bound_of_zeroFree
  set c_zf : ℝ := min (c / 3) (1 / 20)
  have hc_zf_pos : 0 < c_zf := by positivity
  set C_ld : ℝ := C₀ * ((3 + |Real.log (1 / c_zf)|) / c_zf)
  refine ⟨c_zf, C_ld, hc_zf_pos, min_le_right _ _, by positivity, fun T hT ↦ ?_⟩
  have hL_ge1 : 1 ≤ Real.log (T + 4) := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
  have hL_pos : 0 < Real.log (T + 4) := by linarith
  set r : ℝ := c_zf / (Real.log (T + 4)) ^ (9 / 10 : ℝ)
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 / 20 :=
    (div_le_div_of_nonneg_left hc_zf_pos.le one_pos
      (Real.one_le_rpow hL_ge1 (by norm_num))).trans (by rw [div_one]; exact min_le_right _ _)
  have hzf₁ : ∀ w : ℂ, 1 - 3 * r ≤ w.re → |w.im| ≤ T + 1 → riemannZeta₁ w ≠ 0 := by
    intro w hw_re hw_im
    rcases eq_or_ne w 1 with rfl | hw1
    · rw [riemannZeta₁_one]; exact one_ne_zero
    · rw [ne_eq, RiemannZeta.riemannZeta₁_eq_zero_iff hw1]
      have hpow_le : (Real.log (|w.im| + 3)) ^ (9 / 10 : ℝ) ≤ (Real.log (T + 4)) ^ (9 / 10 : ℝ) :=
        Real.rpow_le_rpow (Real.log_nonneg (by linarith [abs_nonneg w.im]))
          (Real.log_le_log (by linarith [abs_nonneg w.im]) (by linarith)) (by norm_num)
      have h3r_le : 3 * r ≤ c / (Real.log (|w.im| + 3)) ^ (9 / 10 : ℝ) := by
        calc 3 * r = (3 * c_zf) / (Real.log (T + 4)) ^ (9 / 10 : ℝ) := by dsimp only [r]; ring
          _ ≤ c / (Real.log (|w.im| + 3)) ^ (9 / 10 : ℝ) :=
              div_le_div₀ hc_pos.le (by linarith [min_le_left (c / 3) (1 / 20 : ℝ)])
                (Real.rpow_pos_of_pos (Real.log_pos (by linarith [abs_nonneg w.im])) _) hpow_le
      exact hzf w (by linarith)
  refine ⟨hzf₁, fun z hz_lo hz_hi hz_im ↦ ?_⟩
  have hlog_div : Real.log ((T + 4) / r) + 1 ≤ (3 + |Real.log (1 / c_zf)|) * Real.log (T + 4) := by
    rw [show (T + 4) / r = (T + 4) * ((1 / c_zf) * (Real.log (T + 4)) ^ (9 / 10 : ℝ)) by
        dsimp only [r]; field_simp [hc_zf_pos.ne', (Real.rpow_pos_of_pos hL_pos _).ne'],
      Real.log_mul (by linarith) (by positivity),
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hL_pos _).ne', Real.log_rpow hL_pos]
    have hlogL : Real.log (Real.log (T + 4)) ≤ Real.log (T + 4) :=
      (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
    have hconst : Real.log (1 / c_zf) ≤ |Real.log (1 / c_zf)| * Real.log (T + 4) :=
      (le_abs_self _).trans (by nlinarith [abs_nonneg (Real.log (1 / c_zf))])
    linarith [Real.log_nonneg hL_ge1]
  have hL19 : (Real.log (T + 4)) ^ (19 / 10 : ℝ) ≤ (Real.log (T + 4)) ^ 2 := by
    rw [show ((Real.log (T + 4)) ^ 2 : ℝ) = (Real.log (T + 4)) ^ (2 : ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
  calc ‖logDeriv riemannZeta₁ z‖
      ≤ C₀ * (Real.log ((T + 4) / r) + 1) / r := hld r T hr_pos hr_le hT hzf₁ z hz_lo hz_hi hz_im
    _ ≤ C₀ * ((3 + |Real.log (1 / c_zf)|) * Real.log (T + 4)) / r := by gcongr
    _ = C_ld * (Real.log (T + 4) * (Real.log (T + 4)) ^ (9 / 10 : ℝ)) := by
          dsimp only [C_ld, r]; field_simp [hc_zf_pos.ne']
    _ = C_ld * (Real.log (T + 4)) ^ (19 / 10 : ℝ) := by
          rw [show (19 / 10 : ℝ) = 1 + 9 / 10 by norm_num, Real.rpow_add hL_pos, Real.rpow_one]
    _ ≤ C_ld * (Real.log (T + 4)) ^ 2 := by gcongr

/-! ### Section 2: Prime-Power Error Comparing `primesInRange` with `vonMangoldt` -/

private lemma sum_inv_sq_Ioc_le {M N : ℕ} (hM : 2 ≤ M) :
    ∑ m ∈ Finset.Ioc M N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
  by_cases hMN : N ≤ M
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
  · push Not at hMN
    have hstep : ∀ m ∈ Finset.Ioc M N,
        (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := fun m hm ↦ by
      have hm_gt : M < m := (Finset.mem_Ioc.mp hm).1
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hm_sub_pos : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
        linarith
      rw [hm_sub, show (1 : ℝ) / ((m : ℝ) - 1) - 1 / (m : ℝ) = 1 / (((m : ℝ) - 1) * (m : ℝ)) by
        field_simp [hm_sub_pos.ne', hm_pos.ne']; ring]
      exact div_le_div_of_nonneg_left zero_le_one (mul_pos hm_sub_pos hm_pos) (by nlinarith)
    refine (Finset.sum_le_sum hstep).trans ?_
    have htele : ∀ k : ℕ, ∑ m ∈ Finset.Ioc M (M + k),
        (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) = 1 / (M : ℝ) - 1 / ((M + k : ℕ) : ℝ) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [show Finset.Ioc M (M + (k + 1)) = insert (M + k + 1) (Finset.Ioc M (M + k)) by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), ih, show M + k + 1 - 1 = M + k by omega]
        push_cast; ring
    obtain ⟨k, rfl⟩ : ∃ k, N = M + k := ⟨N - M, by omega⟩
    rw [htele k]; linarith [show (0 : ℝ) ≤ 1 / ((M + k : ℕ) : ℝ) by positivity]

/-- Comparing `primesInRange P Q` with `vonMangoldt` on `Ioc ⌊P⌋₊ ⌊Q⌋₊` incurs at most
`6 * (Real.log Q) ^ 2 / Real.sqrt P`. -/
theorem norm_sum_primesInRange_sub_vonMangoldt_le {P Q σ τ : ℝ}
    (hP : 4 ≤ P) (hPQ : P ≤ Q) (hσ : 1 ≤ σ) :
    ‖(∑ p ∈ Pretentious.primesInRange P Q,
        ((Real.log p : ℝ) : ℂ) * (p : ℂ) ^ (-(σ : ℂ) - Complex.I * (τ : ℂ))) -
      (∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊Q⌋₊,
        ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-(σ : ℂ) - Complex.I * (τ : ℂ)))‖ ≤
      6 * (Real.log Q) ^ 2 / Real.sqrt P := by
  have hQ4 : 4 ≤ Q := hP.trans hPQ
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos (by linarith)
  have hsqrtP_ge2 : 2 ≤ Real.sqrt P := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact Real.sqrt_le_sqrt hP
  have hsqrtP_pos : 0 < Real.sqrt P := by linarith
  have hsub_pr : Pretentious.primesInRange P Q = (Finset.Ioc ⌊P⌋₊ ⌊Q⌋₊).filter Nat.Prime := by
    ext p; simp only [Pretentious.mem_primesInRange, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨fun ⟨hp, hPp, hpQ⟩ ↦ ⟨⟨(Nat.floor_lt (by linarith)).mpr hPp,
      (Nat.le_floor_iff (by linarith)).mpr hpQ⟩, hp⟩,
      fun ⟨⟨hPp, hpQ⟩, hp⟩ ↦ ⟨hp, (Nat.floor_lt (by linarith)).mp hPp,
        (Nat.le_floor_iff (by linarith)).mp hpQ⟩⟩
  have hsum_split :
      (∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊Q⌋₊,
        ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-(σ : ℂ) - Complex.I * (τ : ℂ))) =
      (∑ p ∈ Pretentious.primesInRange P Q,
        ((Real.log p : ℝ) : ℂ) * (p : ℂ) ^ (-(σ : ℂ) - Complex.I * (τ : ℂ))) +
      (∑ n ∈ (Finset.Ioc ⌊P⌋₊ ⌊Q⌋₊).filter (fun n ↦ ¬ n.Prime),
        ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-(σ : ℂ) - Complex.I * (τ : ℂ))) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc ⌊P⌋₊ ⌊Q⌋₊) Nat.Prime, ← hsub_pr]
    congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Pretentious.mem_primesInRange.mp hp).1]
  rw [hsum_split, sub_add_cancel_left, norm_neg]
  set S_pp : Finset ℕ := (Finset.Ioc ⌊P⌋₊ ⌊Q⌋₊).filter (fun n ↦ ¬ n.Prime ∧ IsPrimePow n)
  have hnorm_le :
      ‖∑ n ∈ (Finset.Ioc ⌊P⌋₊ ⌊Q⌋₊).filter (fun n ↦ ¬ n.Prime),
        ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-(σ : ℂ) - Complex.I * (τ : ℂ))‖ ≤
      ∑ n ∈ S_pp, Real.log Q / (n : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_filter_of_ne (p := fun n ↦ IsPrimePow n) (fun n _ hne ↦ by
      by_contra hnot; exact hne (by simp [ArithmeticFunction.vonMangoldt_apply, hnot])),
      Finset.filter_filter]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn_mem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    have hn_pos_nat : 0 < n := by omega
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos hn_pos_nat]
    simp only [sub_re, neg_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
      sub_self, sub_zero]
    have hΛ_le : Λ n ≤ Real.log Q := ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by positivity) ((Nat.le_floor_iff (by linarith)).mp hn_mem.2))
    have hpow_le : (n : ℝ) ^ (-σ) ≤ 1 / (n : ℝ) := by
      rw [Real.rpow_neg (by positivity), one_div]
      exact inv_anti₀ (by positivity)
        ((Real.rpow_one (n : ℝ)).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hn1 hσ))
    calc Λ n * (n : ℝ) ^ (-σ) ≤ Real.log Q * (1 / (n : ℝ)) :=
          mul_le_mul hΛ_le hpow_le (Real.rpow_nonneg (by positivity) _) hlogQ_pos.le
      _ = Real.log Q / (n : ℝ) := by ring
  refine hnorm_le.trans ?_
  set K : ℕ := ⌊Real.log Q / Real.log 2⌋₊
  have hK_le : (K : ℝ) ≤ 2 * Real.log Q :=
    (Nat.floor_le (by positivity)).trans
      ((div_le_div_of_nonneg_left hlogQ_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
        (by linarith [Real.log_two_gt_d9])).trans_eq (by ring))
  set M : ℕ := ⌊Real.sqrt P⌋₊
  have hM2 : 2 ≤ M := Nat.le_floor hsqrtP_ge2
  have hM_le : (M : ℝ) ≤ Real.sqrt P := Nat.floor_le hsqrtP_pos.le
  have hM_inv : 1 / (M : ℝ) ≤ 2 / Real.sqrt P := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    rw [div_le_div_iff₀ (by positivity) hsqrtP_pos]; linarith [Nat.lt_floor_add_one (Real.sqrt P)]
  set Pair : Finset (ℕ × ℕ) :=
    (Finset.Icc 2 ⌊Q⌋₊ ×ˢ Finset.Icc 2 K).filter (fun pk ↦ P < ((pk.1 ^ pk.2 : ℕ) : ℝ))
  have hS_sub : S_pp ⊆ Pair.image (fun pk ↦ pk.1 ^ pk.2) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_Ioc, hnp, hpp⟩
    rcases (isPrimePow_nat_iff n).mp hpp with ⟨p, k, hp, hk, hpk⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt; push Not at hlt
      have hk1 : k = 1 := by omega
      subst hk1; rw [pow_one] at hpk; subst hpk; exact hnp hp
    have hp2 : 2 ≤ p := hp.two_le
    have hn_leQ : n ≤ ⌊Q⌋₊ := (Finset.mem_Ioc.mp hn_Ioc).2
    have hp_le : p ≤ ⌊Q⌋₊ := by have : p ≤ p ^ k := Nat.le_self_pow (by omega) p; omega
    have hk_le : k ≤ K := by
      have h2k : ((2 ^ k : ℕ) : ℝ) ≤ Q := by
        have h1 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
        have h2 : (n : ℝ) ≤ Q := (Nat.le_floor_iff (by linarith)).mp hn_leQ
        have h3 : ((2 ^ k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hpk ▸ h1)
        linarith
      have hlog2k : (k : ℝ) * Real.log 2 ≤ Real.log Q := by
        have h0 : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
        simpa [Nat.cast_pow, Real.log_pow] using Real.log_le_log h0 h2k
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      exact (Nat.le_floor_iff (by positivity)).mpr ((le_div_iff₀ hlog2).mpr hlog2k)
    have hP_lt : P < ((p ^ k : ℕ) : ℝ) := by
      rw [hpk]; exact (Nat.floor_lt (by linarith)).mp (Finset.mem_Ioc.mp hn_Ioc).1
    exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp2, hp_le⟩, Finset.mem_Icc.mpr ⟨hk2, hk_le⟩⟩, hP_lt⟩, hpk⟩
  refine ((Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ by positivity).trans
    (Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity)).trans ?_
  rw [show ∑ pk ∈ Pair, Real.log Q / ((pk.1 ^ pk.2 : ℕ) : ℝ) =
      ∑ p ∈ Finset.Icc 2 ⌊Q⌋₊, ∑ k ∈ Finset.Icc 2 K,
        if P < ((p ^ k : ℕ) : ℝ) then Real.log Q / ((p ^ k : ℕ) : ℝ) else 0 by
      rw [Finset.sum_filter, Finset.sum_product],
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 ⌊Q⌋₊) (fun p ↦ p ≤ M)]
  have hcardK : ((Finset.Icc 2 K).card : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 2 K).card ≤ K)
  have hpart1 :
      ∑ p ∈ (Finset.Icc 2 ⌊Q⌋₊).filter (fun p ↦ p ≤ M), ∑ k ∈ Finset.Icc 2 K,
        (if P < ((p ^ k : ℕ) : ℝ) then Real.log Q / ((p ^ k : ℕ) : ℝ) else 0) ≤
      2 * (Real.log Q) ^ 2 / Real.sqrt P := by
    have hcardM : (((Finset.Icc 2 ⌊Q⌋₊).filter (fun p ↦ p ≤ M)).card : ℝ) ≤ Real.sqrt P := by
      have hsub : (Finset.Icc 2 ⌊Q⌋₊).filter (fun p ↦ p ≤ M) ⊆ Finset.Icc 1 M := fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢; omega
      exact (by exact_mod_cast (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega) :
        (((Finset.Icc 2 ⌊Q⌋₊).filter (fun p ↦ p ≤ M)).card : ℝ) ≤ (M : ℝ)).trans hM_le
    calc _ ≤ ∑ _p ∈ (Finset.Icc 2 ⌊Q⌋₊).filter (fun p ↦ p ≤ M), ((K : ℝ) * (Real.log Q / P)) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          calc _ ≤ ∑ _k ∈ Finset.Icc 2 K, (Real.log Q / P) := Finset.sum_le_sum fun k _ ↦ by
                split_ifs with hlt
                · exact div_le_div_of_nonneg_left hlogQ_pos.le (by linarith) hlt.le
                · positivity
            _ = ((Finset.Icc 2 K).card : ℝ) * (Real.log Q / P) := by simp
            _ ≤ (K : ℝ) * (Real.log Q / P) := by gcongr
      _ = (((Finset.Icc 2 ⌊Q⌋₊).filter (fun p ↦ p ≤ M)).card : ℝ) *
            ((K : ℝ) * (Real.log Q / P)) := by simp
      _ ≤ Real.sqrt P * ((2 * Real.log Q) * (Real.log Q / P)) := by gcongr
      _ = 2 * (Real.log Q) ^ 2 / Real.sqrt P := by
          field_simp [hsqrtP_pos.ne', (by linarith : P ≠ 0)]
          rw [Real.sq_sqrt (by linarith)]
  have hpart2 :
      ∑ p ∈ (Finset.Icc 2 ⌊Q⌋₊).filter (fun p ↦ ¬ p ≤ M), ∑ k ∈ Finset.Icc 2 K,
        (if P < ((p ^ k : ℕ) : ℝ) then Real.log Q / ((p ^ k : ℕ) : ℝ) else 0) ≤
      4 * (Real.log Q) ^ 2 / Real.sqrt P := by
    have hsub : (Finset.Icc 2 ⌊Q⌋₊).filter (fun p ↦ ¬ p ≤ M) ⊆ Finset.Ioc M ⌊Q⌋₊ := fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢; omega
    calc _ ≤ ∑ p ∈ (Finset.Icc 2 ⌊Q⌋₊).filter (fun p ↦ ¬ p ≤ M),
            (2 * (Real.log Q) ^ 2) * (1 / (p : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          calc _ ≤ ∑ _k ∈ Finset.Icc 2 K, (Real.log Q / (p : ℝ) ^ 2) :=
                Finset.sum_le_sum fun k hk ↦ by
                  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
                  split_ifs with hlt
                  · have hle : (p : ℝ) ^ 2 ≤ ((p ^ k : ℕ) : ℝ) := by
                      exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < p) hk2
                    exact div_le_div_of_nonneg_left hlogQ_pos.le (by positivity) hle
                  · positivity
            _ = ((Finset.Icc 2 K).card : ℝ) * (Real.log Q / (p : ℝ) ^ 2) := by simp
            _ ≤ (2 * Real.log Q) * (Real.log Q / (p : ℝ) ^ 2) := by
                gcongr; exact hcardK.trans hK_le
            _ = (2 * (Real.log Q) ^ 2) * (1 / (p : ℝ) ^ 2) := by ring
      _ = (2 * (Real.log Q) ^ 2) *
            ∑ p ∈ (Finset.Icc 2 ⌊Q⌋₊).filter (fun p ↦ ¬ p ≤ M), (1 / (p : ℝ) ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (Real.log Q) ^ 2) * ∑ p ∈ Finset.Ioc M ⌊Q⌋₊, (1 / (p : ℝ) ^ 2) := by gcongr
      _ ≤ (2 * (Real.log Q) ^ 2) * (1 / (M : ℝ)) := by gcongr; exact sum_inv_sq_Ioc_le hM2
      _ ≤ (2 * (Real.log Q) ^ 2) * (2 / Real.sqrt P) := by gcongr
      _ = 4 * (Real.log Q) ^ 2 / Real.sqrt P := by ring
  exact (add_le_add hpart1 hpart2).trans_eq (by ring)

/-! ### Section 3: Harmonic Sum and Shifted Truncated Perron Bound -/

/-- Elementary harmonic sum bound `∑_{1 ≤ n ≤ N} 1 / n ≤ 1 + log (max N 1)`. -/
theorem sum_inv_Icc_le_one_add_log (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) ≤ 1 + Real.log (max (N : ℝ) 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rcases k with _ | m
    · simp
    · rw [show Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
      have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
      have hm2 : (1 : ℝ) ≤ (m + 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ m + 2)
      rw [max_eq_left hm1] at ih; rw [max_eq_left hm2]
      have hlog : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
          Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hpos : (0 : ℝ) < (m + 2 : ℕ) := by positivity
        have hpos1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
        rw [← Real.log_div hpos.ne' hpos1.ne']
        refine (le_of_eq ?_).trans (Real.one_sub_inv_le_log_of_pos (div_pos hpos hpos1))
        push_cast; field_simp; ring
      linarith

private lemma abs_sub_div_le_abs_log_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hhi : y ≤ 2 * x) : |x - y| / (2 * x) ≤ |Real.log (x / y)| := by
  rcases le_or_gt y x with hle | hgt
  · have hlog : 1 - y / x ≤ Real.log (x / y) := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hx hy); rwa [inv_div] at h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (Real.log_nonneg ((one_le_div hy).mpr hle))]
    have h2 : (x - y) / (2 * x) ≤ 1 - y / x := by
      rw [show 1 - y / x = (x - y) / x by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hx (by linarith)
    linarith
  · have hlog : 1 - x / y ≤ Real.log (y / x) := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hy hx); rwa [inv_div] at h
    rw [abs_of_neg (by linarith), show Real.log (x / y) = -Real.log (y / x) by
        rw [← Real.log_inv, inv_div],
      abs_neg, abs_of_nonneg (Real.log_nonneg ((one_le_div hx).mpr hgt.le))]
    have h2 : (y - x) / (2 * x) ≤ 1 - x / y := by
      rw [show 1 - x / y = (y - x) / y by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hy hhi
    linarith [show -(x - y) / (2 * x) = (y - x) / (2 * x) by ring]

private lemma sum_inv_half_shift_Icc_le (m : ℕ) :
    ∑ n ∈ Finset.Icc 1 (2 * m + 1), (1 / |((m : ℝ) + 1 / 2) - (n : ℝ)|) ≤
      4 * (1 + Real.log (max (((m + 1 : ℕ) : ℝ)) 1)) := by
  have hsplit : Finset.Icc 1 (2 * m + 1) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m + 1) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m + 1)) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hle1 : ∑ n ∈ Finset.Icc 1 m, (1 / |((m : ℝ) + 1 / 2) - (n : ℝ)|) ≤
      2 * ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ)) := by
    have hbij : ∑ n ∈ Finset.Icc 1 m, (1 / ((m + 1 - n : ℕ) : ℝ)) =
        ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ)) :=
      Finset.sum_nbij (fun n ↦ m + 1 - n)
        (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega)
        (fun a ha b hb h ↦ by
          dsimp only at h
          have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb; omega)
        (fun k hk ↦ ⟨m + 1 - k, by
          have hk' := Finset.mem_Icc.mp hk
          exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by dsimp only; have hk' := Finset.mem_Icc.mp hk; omega⟩)
        (fun _ _ ↦ rfl)
    rw [← hbij, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hnm : n ≤ m := (Finset.mem_Icc.mp hn).2
    have hnm_r : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    have hpos : (0 : ℝ) < ((m + 1 - n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1 - n)
    have hcast : ((m + 1 - n : ℕ) : ℝ) = (m : ℝ) + 1 - (n : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have hge : ((m + 1 - n : ℕ) : ℝ) / 2 ≤ |((m : ℝ) + 1 / 2) - (n : ℝ)| := by
      rw [hcast, abs_of_pos (by linarith)]; linarith
    calc 1 / |((m : ℝ) + 1 / 2) - (n : ℝ)| ≤ 1 / (((m + 1 - n : ℕ) : ℝ) / 2) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hge
      _ = 2 * (1 / ((m + 1 - n : ℕ) : ℝ)) := by ring
  have hle2 : ∑ n ∈ Finset.Icc (m + 1) (2 * m + 1), (1 / |((m : ℝ) + 1 / 2) - (n : ℝ)|) ≤
      2 * ∑ k ∈ Finset.Icc 1 (m + 1), (1 / (k : ℝ)) := by
    have hbij : ∑ n ∈ Finset.Icc (m + 1) (2 * m + 1), (1 / ((n - m : ℕ) : ℝ)) =
        ∑ k ∈ Finset.Icc 1 (m + 1), (1 / (k : ℝ)) :=
      Finset.sum_nbij (fun n ↦ n - m)
        (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega)
        (fun a ha b hb h ↦ by
          dsimp only at h
          have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb; omega)
        (fun k hk ↦ ⟨k + m, by
          have hk' := Finset.mem_Icc.mp hk
          exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by dsimp only; omega⟩)
        (fun _ _ ↦ rfl)
    rw [← hbij, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hmn : m + 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hmn_r : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn
    have hpos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - m)
    have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := by rw [Nat.cast_sub (by omega)]
    have hge : ((n - m : ℕ) : ℝ) / 2 ≤ |((m : ℝ) + 1 / 2) - (n : ℝ)| := by
      rw [hcast, abs_of_neg (by linarith)]; linarith
    calc 1 / |((m : ℝ) + 1 / 2) - (n : ℝ)| ≤ 1 / (((n - m : ℕ) : ℝ) / 2) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hge
      _ = 2 * (1 / ((n - m : ℕ) : ℝ)) := by ring
  have hmono : Real.log (max (m : ℝ) 1) ≤ Real.log (max (((m + 1 : ℕ) : ℝ)) 1) :=
    Real.log_le_log (by positivity) (max_le_max_right 1 (by push_cast; linarith))
  linarith [sum_inv_Icc_le_one_add_log m, sum_inv_Icc_le_one_add_log (m + 1)]

/-- Truncated Perron bound for the shifted von Mangoldt series `f(n) = Λ(n) * n^{-s}` at
`x = m + 1/2` (`2 ≤ m ≤ X`), with abscissa `c = 1 / log X` and height `U ≥ 2`. -/
theorem exists_perron_shifted_vonMangoldt_le :
    ∃ C_per : ℝ, 0 < C_per ∧
      ∀ {X σ τ U : ℝ} {m : ℕ}, 10 ≤ X → 1 ≤ σ → 2 ≤ U → 2 ≤ m → (m : ℝ) ≤ X →
        let s : ℂ := (σ : ℂ) + Complex.I * (τ : ℂ)
        let x : ℝ := (m : ℝ) + 1 / 2
        let c : ℝ := 1 / Real.log X
        ‖((2 * π : ℝ) : ℂ)⁻¹ *
            (∫ t in (-U)..U, (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I + s)) *
              TauCeti.perronIntegrand x c t) -
          ∑ n ∈ Finset.Ico 1 (m + 1), ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-s)‖ ≤
          C_per * ((Real.log X) ^ 2 / U) := by
  obtain ⟨C₁, hC₁, hld⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_norm_logDeriv_LFunction_le_inv_add
  set C_tail : ℝ := Real.exp 2 * (1 + C₁) / (π * Real.log 2)
  set C_near : ℝ := 192 / π
  refine ⟨C_tail + C_near, by positivity, fun {X σ τ U m} hX hσ hU hm hmX ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + Complex.I * (τ : ℂ)
  set x : ℝ := (m : ℝ) + 1 / 2
  have hlogX_ge2 : 2 ≤ Real.log X := by
    have : Real.exp 2 ≤ X := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    exact (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) this)
  have hlogX_pos : 0 < Real.log X := by linarith
  set c : ℝ := 1 / Real.log X
  have hc_pos : 0 < c := by positivity
  have hc_le1 : c ≤ 1 := by dsimp only [c]; rw [div_le_one hlogX_pos]; linarith
  have hx_ge2 : 2 ≤ x := by
    have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp only [x]; linarith
  have hx_pos : 0 < x := by linarith
  let f : ℕ → ℂ := fun n ↦ ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-s)
  have hterm_eq : ∀ (w : ℂ) (n : ℕ),
      LSeries.term f w n = LSeries.term (fun k ↦ (Λ k : ℂ)) (w + s) n := fun w n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term]
    · have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      simp only [LSeries.term, hn0, ↓reduceIte, f]
      rw [Complex.cpow_add _ _ hnc, Complex.cpow_neg]
      have hpow : (n : ℂ) ^ s ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero hnc]; exact Complex.exp_ne_zero _
      field_simp [hpow]
  have hLsum : LSeriesSummable f (c : ℂ) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp [s]; linarith)).congr
      fun n ↦ (hterm_eq (c : ℂ) n).symm
  have hL_eq : ∀ t : ℝ, LSeries f ((c : ℂ) + (t : ℂ) * I) =
      -logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I + s) := fun t ↦ by
    rw [LSeries, show (∑' n, LSeries.term f ((c : ℂ) + (t : ℂ) * I) n) =
        LSeries (fun k ↦ (Λ k : ℂ)) ((c : ℂ) + (t : ℂ) * I + s) by
      rw [LSeries]; congr 1 with n; exact hterm_eq _ n]
    exact (MeasureTheory.PolynomialSiegelWalfisz.neg_logDeriv_riemannZeta_eq_LSeries_vonMangoldt
      (by simp [s]; linarith)).symm
  have hoff : ∀ n : ℕ, f n ≠ 0 → x ≠ (n : ℝ) := fun n _ hEq ↦ by
    have h1 : (m : ℝ) < x := by dsimp only [x]; linarith
    have h2 : x < ((m + 1 : ℕ) : ℝ) := by dsimp only [x]; push_cast; linarith
    rw [hEq] at h1 h2; have := Nat.cast_lt.mp h1; have := Nat.cast_lt.mp h2; omega
  have hceil : ⌈x⌉₊ = m + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero m)]
    exact ⟨by dsimp only [x]; push_cast; linarith, by dsimp only [x]; push_cast; linarith⟩
  have hper := TauCeti.norm_truncatedPerron_LSeries_sub_sum_le
    (f := f) (T := U) hx_pos hc_pos (by linarith) hoff hLsum
  rw [hceil] at hper
  dsimp only
  rw [show (∫ t in (-U)..U, (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I + s)) *
      TauCeti.perronIntegrand x c t) =
      ∫ t in (-U)..U, LSeries f ((c : ℂ) + (t : ℂ) * I) * TauCeti.perronIntegrand x c t from
    intervalIntegral.integral_congr fun t _ ↦ by rw [hL_eq t]]
  refine hper.trans ?_
  have hfn_norm : ∀ n : ℕ, ‖f n‖ ≤ Λ n / (n : ℝ) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [f]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
      dsimp only [f]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos hn_pos]
      simp only [s, neg_add_rev, add_re, neg_re, ofReal_re, mul_re, I_re, zero_mul, I_im,
        ofReal_im, mul_zero, sub_self, neg_zero, zero_add]
      rw [Real.rpow_neg (by positivity), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
        ((Real.rpow_one (n : ℝ)).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hn1 hσ)))
        ArithmeticFunction.vonMangoldt_nonneg
  have hxc_le : x ^ c ≤ Real.exp 2 := by
    calc x ^ c ≤ (X ^ 2) ^ c :=
          Real.rpow_le_rpow hx_pos.le (by dsimp only [x]; nlinarith) hc_pos.le
      _ = Real.exp (Real.log (X ^ 2) * c) := Real.rpow_def_of_pos (by positivity) c
      _ = Real.exp 2 := by
          rw [Real.log_pow, Nat.cast_ofNat]; dsimp only [c]; field_simp [hlogX_pos.ne']
  set g : ℕ → ℝ := fun n ↦ ‖f n‖ * ((x / (n : ℝ)) ^ c / (π * U * |Real.log (x / (n : ℝ))|))
  set S_near : Finset ℕ := (Finset.Icc 1 (2 * m + 1)).filter fun n ↦
    x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x
  have hsum_real : Summable fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ (1 + c) :=
    (MeasureTheory.PolynomialSiegelWalfisz.hasSum_re_vonMangoldt (σ := 1 + c)
      (by linarith)).summable
  have htsum_bd : ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (1 + c) ≤ (1 + C₁) * Real.log X := by
    rw [(MeasureTheory.PolynomialSiegelWalfisz.hasSum_re_vonMangoldt (σ := 1 + c)
      (by linarith)).tsum_eq]
    have h1 := hld 1 (1 : DirichletCharacter ℂ 1) ((1 + c : ℝ) : ℂ) (by simp; linarith)
    rw [DirichletCharacter.LFunction_modOne_eq] at h1
    simp only [ofReal_re, add_sub_cancel_left] at h1
    have h2 : (-logDeriv riemannZeta ((1 + c : ℝ) : ℂ)).re ≤ c⁻¹ + C₁ :=
      (Complex.re_le_norm _).trans (by rw [norm_neg]; exact h1)
    rw [show c⁻¹ = Real.log X by dsimp only [c]; rw [one_div, inv_inv]] at h2
    nlinarith
  have hfar_term : ∀ n : ℕ, n ∉ S_near →
      g n ≤ (Real.exp 2 / (π * U * Real.log 2)) * ((Λ n : ℝ) / (n : ℝ) ^ (1 + c)) := by
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [g, f]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hlog_ge : Real.log 2 ≤ |Real.log (x / (n : ℝ))| := by
        have hnot : ¬ (x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x) := fun hband ↦ hn <|
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, by
            exact_mod_cast (by push_cast; dsimp only [x] at hband; linarith :
              (n : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ))⟩, hband⟩
        rcases lt_or_ge (n : ℝ) (x / 2) with hlt | hge
        · have hrat : 2 ≤ x / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith)
          rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
          exact Real.log_le_log two_pos hrat
        · have hgt : 2 * x < (n : ℝ) := by by_contra hle; push Not at hle; exact hnot ⟨hge, hle⟩
          rw [show Real.log (x / (n : ℝ)) = -Real.log ((n : ℝ) / x) by rw [← Real.log_inv, inv_div],
            abs_neg, abs_of_nonneg (Real.log_nonneg ((one_le_div hx_pos).mpr (by linarith)))]
          exact Real.log_le_log two_pos ((le_div_iff₀ hx_pos).mpr (by linarith))
      dsimp only [g]
      have h1 : ‖f n‖ * ((x / (n : ℝ)) ^ c / (π * U * |Real.log (x / (n : ℝ))|)) ≤
          (Λ n / (n : ℝ)) * ((Real.exp 2 / (n : ℝ) ^ c) / (π * U * Real.log 2)) := by
        rw [Real.div_rpow hx_pos.le hn_pos.le c]
        refine mul_le_mul (hfn_norm n) ?_ (by positivity) (by positivity)
        have : 0 < Real.log 2 := Real.log_pos one_lt_two
        exact div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hxc_le (by positivity))
          (by positivity) (mul_le_mul_of_nonneg_left hlog_ge (by positivity))
      refine h1.trans_eq ?_
      have hpow : (n : ℝ) ^ (1 + c) = (n : ℝ) * (n : ℝ) ^ c := by
        rw [Real.rpow_add hn_pos, Real.rpow_one]
      rw [hpow]; field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hn_pos c).ne']
  have hg_split : ∑' n : ℕ, g n ≤
      (∑ n ∈ S_near, g n) +
        (Real.exp 2 / (π * U * Real.log 2)) * ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (1 + c) := by
    have hg_nn : ∀ n, 0 ≤ g n := fun n ↦ by dsimp only [g]; positivity
    have hfar_le_pt : ∀ n : ℕ, (if n ∈ S_near then (0 : ℝ) else g n) ≤
        (Real.exp 2 / (π * U * Real.log 2)) * ((Λ n : ℝ) / (n : ℝ) ^ (1 + c)) := fun n ↦ by
      split_ifs with hn
      · positivity
      · exact hfar_term n hn
    have hsum_far : Summable (fun n : ℕ ↦ if n ∈ S_near then (0 : ℝ) else g n) :=
      Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> [exact le_rfl; exact hg_nn n])
        hfar_le_pt (hsum_real.mul_left (Real.exp 2 / (π * U * Real.log 2)))
    have hsum_near : Summable (fun n : ℕ ↦ if n ∈ S_near then g n else (0 : ℝ)) :=
      summable_of_ne_finset_zero (s := S_near) fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn
    have hnear_eq : ∑' n : ℕ, (if n ∈ S_near then g n else (0 : ℝ)) = ∑ n ∈ S_near, g n := by
      rw [tsum_eq_sum (s := S_near) fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn]
      exact Finset.sum_congr rfl fun n hn ↦ ite_eq_left_iff.mpr fun h ↦ absurd hn h
    rw [show ∑' n : ℕ, g n = ∑' n : ℕ, ((if n ∈ S_near then g n else 0) +
        (if n ∈ S_near then 0 else g n)) by congr 1 with n; split_ifs <;> ring,
      hsum_near.tsum_add hsum_far, hnear_eq]
    have hfar_le : ∑' n : ℕ, (if n ∈ S_near then (0 : ℝ) else g n) ≤
        (Real.exp 2 / (π * U * Real.log 2)) * ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (1 + c) := by
      rw [← tsum_mul_left]
      exact hsum_far.tsum_le_tsum hfar_le_pt
        (hsum_real.mul_left (Real.exp 2 / (π * U * Real.log 2)))
    linarith
  have htail_bd :
      (Real.exp 2 / (π * U * Real.log 2)) * ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (1 + c) ≤
      C_tail * ((Real.log X) ^ 2 / U) := by
    have hsq : Real.log X ≤ (Real.log X) ^ 2 := by nlinarith
    calc _ ≤ (Real.exp 2 / (π * U * Real.log 2)) * ((1 + C₁) * Real.log X) := by gcongr
      _ ≤ (Real.exp 2 / (π * U * Real.log 2)) * ((1 + C₁) * (Real.log X) ^ 2) := by gcongr
      _ = C_tail * ((Real.log X) ^ 2 / U) := by dsimp only [C_tail]; ring
  have hnear_bd : ∑ n ∈ S_near, g n ≤ C_near * ((Real.log X) ^ 2 / U) := by
    have hterm : ∀ n ∈ S_near, g n ≤ (16 * Real.log X / (π * U)) * (1 / |x - (n : ℝ)|) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn_Icc, hlo, hhi⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn_Icc).1
      have habs_pos : 0 < |x - (n : ℝ)| := abs_pos.mpr fun h0 ↦ by
        have hEq : x = (n : ℝ) := sub_eq_zero.mp h0
        have h1 : (m : ℝ) < x := by dsimp only [x]; linarith
        have h2 : x < ((m + 1 : ℕ) : ℝ) := by dsimp only [x]; push_cast; linarith
        rw [hEq] at h1 h2; have := Nat.cast_lt.mp h1; have := Nat.cast_lt.mp h2; omega
      have hpow_bd : (x / (n : ℝ)) ^ c ≤ 2 :=
        (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hn_pos).mpr (by linarith)) hc_pos.le).trans
          ((Real.rpow_le_rpow_of_exponent_le one_le_two hc_le1).trans_eq (Real.rpow_one 2))
      have hfn_bd : ‖f n‖ ≤ 4 * Real.log X / x := by
        have hΛ_le : Λ n ≤ 2 * Real.log X := by
          calc Λ n ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
            _ ≤ Real.log (X ^ 2) := Real.log_le_log hn_pos (by dsimp only [x] at hhi; nlinarith)
            _ = 2 * Real.log X := by rw [Real.log_pow, Nat.cast_ofNat]
        calc ‖f n‖ ≤ Λ n / (n : ℝ) := hfn_norm n
          _ ≤ (2 * Real.log X) / (x / 2) := div_le_div₀ (by positivity) hΛ_le (by positivity) hlo
          _ = 4 * Real.log X / x := by ring
      dsimp only [g]
      calc ‖f n‖ * ((x / (n : ℝ)) ^ c / (π * U * |Real.log (x / (n : ℝ))|))
          ≤ (4 * Real.log X / x) * (2 / (π * U * (|x - (n : ℝ)| / (2 * x)))) :=
            mul_le_mul hfn_bd (div_le_div₀ (by positivity) hpow_bd (by positivity)
              (mul_le_mul_of_nonneg_left (abs_sub_div_le_abs_log_div hx_pos hn_pos hhi)
                (by positivity))) (by positivity) (by positivity)
        _ = (16 * Real.log X / (π * U)) * (1 / |x - (n : ℝ)|) := by
            field_simp [hx_pos.ne', habs_pos.ne']; norm_num
    have hlog_m1 : 1 + Real.log (max (((m + 1 : ℕ) : ℝ)) 1) ≤ 3 * Real.log X := by
      have h1 : Real.log (max (((m + 1 : ℕ) : ℝ)) 1) ≤ Real.log (X ^ 2) :=
        Real.log_le_log (by positivity) (max_le (by push_cast; nlinarith) (by nlinarith))
      rw [Real.log_pow, Nat.cast_ofNat] at h1; linarith
    have hsum_harm : ∑ n ∈ S_near, (1 / |x - (n : ℝ)|) ≤ 12 * Real.log X :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ by positivity).trans ((sum_inv_half_shift_Icc_le m).trans (by linarith))
    exact (Finset.sum_le_sum hterm).trans (by
      rw [← Finset.mul_sum]
      calc (16 * Real.log X / (π * U)) * ∑ n ∈ S_near, (1 / |x - (n : ℝ)|)
          ≤ (16 * Real.log X / (π * U)) * (12 * Real.log X) := by gcongr
        _ = C_near * ((Real.log X) ^ 2 / U) := by dsimp only [C_near]; ring)
  linarith

/-! ### Section 4: Fejér Triangle Kernel, 1-Well-Spaced Squares, and Dyadic Mertens -/

/-- A 1-well-spaced finset of size `n ≥ 1` bounded below by `a + 1` has maximum `≥ a + n`. -/
theorem exists_max_ge_of_pairwise_one_sep {ι : Type*} :
    ∀ (n : ℕ) (u : Finset ι) (t : ι → ℝ) (a : ℝ), u.card = n → 1 ≤ n →
      (∀ j ∈ u, a + 1 ≤ t j) →
      (u : Set ι).Pairwise (fun x y ↦ 1 ≤ |t x - t y|) →
      ∃ m ∈ u, (∀ j ∈ u, t j ≤ t m) ∧ a + (n : ℝ) ≤ t m := by
  classical
  intro n; induction n with
  | zero => intro _ _ _ _ h1; omega
  | succ k ih =>
    intro u t a hcard _ hlo hpair
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image u t (Finset.card_pos.mp (by omega))
    refine ⟨m, hm, hmax, ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simpa using hlo m hm
    · obtain ⟨m', hm', _, htm'⟩ := ih (u.erase m) t a
        (by rw [Finset.card_erase_of_mem hm, hcard]; omega) hk_pos
        (fun j hj ↦ hlo j (Finset.mem_of_mem_erase hj))
        (hpair.mono (Finset.coe_subset.mpr (Finset.erase_subset m u)))
      have hm'_mem : m' ∈ u := Finset.mem_of_mem_erase hm'
      have hsep : 1 ≤ |t m - t m'| := hpair hm hm'_mem (Finset.ne_of_mem_erase hm').symm
      rw [abs_of_nonneg (by linarith [hmax m' hm'_mem])] at hsep
      push_cast; linarith

private lemma sum_inv_sq_sub_le_of_pairwise {ι : Type*} :
    ∀ (n : ℕ) (u : Finset ι) (t : ι → ℝ) (a : ℝ), u.card = n →
      (∀ j ∈ u, a + 1 ≤ t j) →
      (u : Set ι).Pairwise (fun x y ↦ 1 ≤ |t x - t y|) →
      ∑ j ∈ u, (1 : ℝ) / (t j - a) ^ 2 ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 := by
  classical
  intro n; induction n with
  | zero => intro u _ _ hcard _ _; rw [Finset.card_eq_zero.mp hcard]; simp
  | succ k ih =>
    intro u t a hcard hlo hpair
    obtain ⟨m, hm, _, htm⟩ := exists_max_ge_of_pairwise_one_sep (k + 1) u t a hcard (by omega)
      hlo hpair
    have h1 := ih (u.erase m) t a (by rw [Finset.card_erase_of_mem hm, hcard]; omega)
      (fun j hj ↦ hlo j (Finset.mem_of_mem_erase hj))
      (hpair.mono (Finset.coe_subset.mpr (Finset.erase_subset m u)))
    rw [← Finset.add_sum_erase u (fun j ↦ (1 : ℝ) / (t j - a) ^ 2) hm,
      show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    have hkp : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hle : ((k + 1 : ℕ) : ℝ) ≤ t m - a := by push_cast at htm ⊢; linarith
    have hm_bd : (1 : ℝ) / (t m - a) ^ 2 ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_left₀ hkp.le hle 2)
    linarith

private lemma sum_inv_sq_Icc_le_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  rcases N with _ | _ | m
  · simp
  · simp
  · have hsplit : Finset.Icc 1 (m + 2) = {1, 2} ∪ Finset.Ioc 2 (m + 2) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Ioc]; omega
    have hdisj : Disjoint ({1, 2} : Finset ℕ) (Finset.Ioc 2 (m + 2)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      have := (Finset.mem_Ioc.mp h2).1; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_pair (by norm_num)]
    have htail := sum_inv_sq_Ioc_le (M := 2) (N := m + 2) le_rfl
    norm_num at htail ⊢; linarith

/-- Inverse-square spacing bound for a 1-well-spaced finset: `∑_{j ≠ i} 1 / |t i - t j|^2 ≤ 4`. -/
theorem sum_inv_sq_abs_sub_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (t : ι → ℝ)
    (hpair : (s : Set ι).Pairwise (fun i j ↦ 1 ≤ |t i - t j|)) {i : ι} (hi : i ∈ s) :
    ∑ j ∈ s.erase i, (1 : ℝ) / |t i - t j| ^ 2 ≤ 4 := by
  set Spos : Finset ι := (s.erase i).filter (fun j ↦ t i < t j)
  set Sneg : Finset ι := (s.erase i).filter (fun j ↦ ¬ t i < t j)
  have hsplit : ∑ j ∈ s.erase i, (1 : ℝ) / |t i - t j| ^ 2 =
      (∑ j ∈ Spos, (1 : ℝ) / (t j - t i) ^ 2) + (∑ j ∈ Sneg, (1 : ℝ) / (t i - t j) ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s.erase i) (fun j ↦ t i < t j)]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [sq_abs, show (t i - t j) ^ 2 = (t j - t i) ^ 2 by ring]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [sq_abs]
  rw [hsplit]
  have hpos_bd : ∑ j ∈ Spos, (1 : ℝ) / (t j - t i) ^ 2 ≤ 2 := by
    have hsub : Spos ⊆ s := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    exact (sum_inv_sq_sub_le_of_pairwise Spos.card Spos t (t i) rfl
      (fun j hj ↦ by
        rcases Finset.mem_filter.mp hj with ⟨hje, hlt⟩
        have hsep : 1 ≤ |t i - t j| :=
          hpair hi (Finset.mem_of_mem_erase hje) (Finset.ne_of_mem_erase hje).symm
        rw [abs_of_neg (by linarith)] at hsep; linarith)
      (hpair.mono (Finset.coe_subset.mpr hsub))).trans (sum_inv_sq_Icc_le_two Spos.card)
  have hneg_bd : ∑ j ∈ Sneg, (1 : ℝ) / (t i - t j) ^ 2 ≤ 2 := by
    have hsub : Sneg ⊆ s := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    have h1 := sum_inv_sq_sub_le_of_pairwise Sneg.card Sneg (fun j ↦ -t j) (-t i) rfl
      (fun j hj ↦ by
        rcases Finset.mem_filter.mp hj with ⟨hje, hnot⟩
        have hsep : 1 ≤ |t i - t j| :=
          hpair hi (Finset.mem_of_mem_erase hje) (Finset.ne_of_mem_erase hje).symm
        rw [abs_of_nonneg (by linarith [not_lt.mp hnot])] at hsep; linarith)
      (fun x hx y hy hxy ↦ by
        have h : 1 ≤ |t x - t y| := hpair (hsub hx) (hsub hy) hxy
        change 1 ≤ |-t x - -t y|
        rwa [show (-t x) - (-t y) = -(t x - t y) by ring, abs_neg])
    rw [show ∑ j ∈ Sneg, (1 : ℝ) / (t i - t j) ^ 2 = ∑ j ∈ Sneg, (1 : ℝ) / (-t j - -t i) ^ 2 from
      Finset.sum_congr rfl fun _ _ ↦ by ring_nf]
    exact h1.trans (sum_inv_sq_Icc_le_two Sneg.card)
  linarith

/-- Elementary norm bound on the Fourier transform of the Fejér triangle kernel
`y ↦ (1 - |y - a| / 2)` on `[a - 2, a + 2]`. -/
private lemma norm_fejer_triangle_fourier_le (a τ : ℝ) :
    ‖∫ y in (a - 2)..(a + 2),
      ((1 - |y - a| / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ))‖ ≤
      if τ = 0 then 2 else 2 / τ ^ 2 := by
  have hshift :
      (∫ y in (a - 2)..(a + 2),
        ((1 - |y - a| / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ))) =
      Complex.exp (-Complex.I * (τ : ℂ) * (a : ℂ)) *
        ∫ u in (-2 : ℝ)..2,
          ((1 - |u| / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ)) := by
    have h1 := intervalIntegral.integral_comp_add_right
      (f := fun y : ℝ ↦ ((1 - |y - a| / 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ))) a (a := (-2 : ℝ)) (b := 2)
    rw [show (-2 : ℝ) + a = a - 2 by ring, show (2 : ℝ) + a = a + 2 by ring] at h1
    rw [← h1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [add_sub_cancel_right, ofReal_add, mul_add, Complex.exp_add]; ring
  rw [hshift, norm_mul, Complex.norm_exp,
    show (-Complex.I * (τ : ℂ) * (a : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]
  have hcont_f : Continuous (fun u : ℝ ↦
      ((1 - |u| / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ))) :=
    (Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_abs.div_const 2))).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_f.intervalIntegrable (-2) 0) (hcont_f.intervalIntegrable 0 2)]
  have hof : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 u := fun u ↦ by
    simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id u).ofReal_comp
  split_ifs with hτ
  · subst hτ
    simp only [Complex.ofReal_zero]
    have hL : ∫ u in (-2 : ℝ)..0,
        ((1 - |u| / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (0 : ℂ) * (u : ℂ)) = 1 := by
      have hcongr : ∫ u in (-2 : ℝ)..0,
          ((1 - |u| / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (0 : ℂ) * (u : ℂ)) =
          ∫ u in (-2 : ℝ)..0, (((1 : ℂ) + (u : ℂ) / 2)) :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 0)] at hu
          simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one, abs_of_nonpos hu.2]
          push_cast; ring
      rw [hcongr]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-2 : ℝ)) (b := 0)
        (f := fun u : ℝ ↦ (u : ℂ) + (u : ℂ) ^ 2 / 4)
        (f' := fun u : ℝ ↦ (1 : ℂ) + (u : ℂ) / 2)
        (fun u _ ↦ by
          have hd := (hof u).add (((hof u).pow 2).div_const 4)
          convert hd using 1; ring)
        ((continuous_const.add (Complex.continuous_ofReal.div_const 2)).intervalIntegrable _ _)
      rw [hftc]; norm_num
    have hR : ∫ u in (0 : ℝ)..2,
        ((1 - |u| / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (0 : ℂ) * (u : ℂ)) = 1 := by
      have hcongr : ∫ u in (0 : ℝ)..2,
          ((1 - |u| / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (0 : ℂ) * (u : ℂ)) =
          ∫ u in (0 : ℝ)..2, (((1 : ℂ) - (u : ℂ) / 2)) :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hu
          simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one, abs_of_nonneg hu.1]
          push_cast; ring
      rw [hcongr]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2)
        (f := fun u : ℝ ↦ (u : ℂ) - (u : ℂ) ^ 2 / 4)
        (f' := fun u : ℝ ↦ (1 : ℂ) - (u : ℂ) / 2)
        (fun u _ ↦ by
          have hd := (hof u).sub (((hof u).pow 2).div_const 4)
          convert hd using 1; ring)
        ((continuous_const.sub (Complex.continuous_ofReal.div_const 2)).intervalIntegrable _ _)
      rw [hftc]; norm_num
    rw [hL, hR]; norm_num
  · set α : ℂ := -Complex.I * (τ : ℂ)
    have hα : α ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (ofReal_ne_zero.mpr hτ)
    have hexp_d : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ Complex.exp (α * (x : ℂ)))
        (α * Complex.exp (α * (u : ℂ))) u := fun u ↦ by
      have h1 := ((hof u).const_mul α).cexp
      simpa only [mul_one, mul_comm] using h1
    have hL : ∫ u in (-2 : ℝ)..0,
        ((1 - |u| / 2 : ℝ) : ℂ) * Complex.exp (α * (u : ℂ)) =
        1 / α + (Complex.exp (-2 * α) - 1) / (2 * α ^ 2) := by
      have hcongr : ∫ u in (-2 : ℝ)..0, ((1 - |u| / 2 : ℝ) : ℂ) * Complex.exp (α * (u : ℂ)) =
          ∫ u in (-2 : ℝ)..0, ((1 : ℂ) + (u : ℂ) / 2) * Complex.exp (α * (u : ℂ)) :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 0)] at hu
          rw [abs_of_nonpos hu.2]; push_cast; ring
      rw [hcongr]
      let G : ℝ → ℂ := fun u ↦
        (((1 : ℂ) + (u : ℂ) / 2) / α - 1 / (2 * α ^ 2)) * Complex.exp (α * (u : ℂ))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-2 : ℝ)) (b := 0) (f := G)
        (f' := fun u : ℝ ↦ ((1 : ℂ) + (u : ℂ) / 2) * Complex.exp (α * (u : ℂ)))
        (fun u _ ↦ by
          have hlin : HasDerivAt (fun x : ℝ ↦ ((1 : ℂ) + (x : ℂ) / 2) / α - 1 / (2 * α ^ 2))
              ((1 : ℂ) / (2 * α)) u := by
            have h1 := ((((hasDerivAt_const u (1 : ℂ)).add
              ((hof u).div_const 2)).div_const α).sub_const (1 / (2 * α ^ 2)))
            convert h1 using 1; ring
          convert hlin.mul (hexp_d u) using 1; field_simp [hα]; ring)
        (((continuous_const.add (Complex.continuous_ofReal.div_const 2)).mul
          (Complex.continuous_exp.comp (continuous_const.mul
            Complex.continuous_ofReal))).intervalIntegrable _ _)
      rw [hftc]; dsimp only [G]; push_cast; simp only [mul_zero, Complex.exp_zero]; field_simp [hα]
      ring
    have hR : ∫ u in (0 : ℝ)..2,
        ((1 - |u| / 2 : ℝ) : ℂ) * Complex.exp (α * (u : ℂ)) =
        -1 / α + (Complex.exp (2 * α) - 1) / (2 * α ^ 2) := by
      have hcongr : ∫ u in (0 : ℝ)..2, ((1 - |u| / 2 : ℝ) : ℂ) * Complex.exp (α * (u : ℂ)) =
          ∫ u in (0 : ℝ)..2, ((1 : ℂ) - (u : ℂ) / 2) * Complex.exp (α * (u : ℂ)) :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hu
          rw [abs_of_nonneg hu.1]; push_cast; ring
      rw [hcongr]
      let G : ℝ → ℂ := fun u ↦
        (((1 : ℂ) - (u : ℂ) / 2) / α + 1 / (2 * α ^ 2)) * Complex.exp (α * (u : ℂ))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2) (f := G)
        (f' := fun u : ℝ ↦ ((1 : ℂ) - (u : ℂ) / 2) * Complex.exp (α * (u : ℂ)))
        (fun u _ ↦ by
          have hlin : HasDerivAt (fun x : ℝ ↦ ((1 : ℂ) - (x : ℂ) / 2) / α + 1 / (2 * α ^ 2))
              (-(1 : ℂ) / (2 * α)) u := by
            have h1 := ((((hasDerivAt_const u (1 : ℂ)).sub
              ((hof u).div_const 2)).div_const α).add_const (1 / (2 * α ^ 2)))
            convert h1 using 1; ring
          convert hlin.mul (hexp_d u) using 1; field_simp [hα]; ring)
        (((continuous_const.sub (Complex.continuous_ofReal.div_const 2)).mul
          (Complex.continuous_exp.comp (continuous_const.mul
            Complex.continuous_ofReal))).intervalIntegrable _ _)
      rw [hftc]; dsimp only [G]; push_cast; simp only [mul_zero, Complex.exp_zero]; field_simp [hα]
      ring
    rw [hL, hR, show (1 / α + (Complex.exp (-2 * α) - 1) / (2 * α ^ 2)) +
        (-1 / α + (Complex.exp (2 * α) - 1) / (2 * α ^ 2)) =
        (Complex.exp (2 * α) + Complex.exp (-2 * α) - 2) / (2 * α ^ 2) by field_simp [hα]; ring,
      norm_div]
    have hnum : ‖Complex.exp (2 * α) + Complex.exp (-2 * α) - 2‖ ≤ 4 := by
      have h1 : ‖Complex.exp (2 * α)‖ = 1 := by
        rw [Complex.norm_exp, show (2 * α).re = 0 by simp [α], Real.exp_zero]
      have h2 : ‖Complex.exp (-2 * α)‖ = 1 := by
        rw [Complex.norm_exp, show (-2 * α).re = 0 by simp [α], Real.exp_zero]
      calc ‖Complex.exp (2 * α) + Complex.exp (-2 * α) - 2‖
          ≤ ‖Complex.exp (2 * α) + Complex.exp (-2 * α)‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
        _ ≤ (‖Complex.exp (2 * α)‖ + ‖Complex.exp (-2 * α)‖) + 2 := by
            rw [Complex.norm_ofNat]; gcongr; exact norm_add_le _ _
        _ = 4 := by linarith
    have hden : ‖2 * α ^ 2‖ = 2 * τ ^ 2 := by
      rw [norm_mul, Complex.norm_ofNat, norm_pow, show ‖α‖ = |τ| by
        simp [α], sq_abs]
    rw [hden, show (2 : ℝ) / τ ^ 2 = 4 / (2 * τ ^ 2) by ring]
    exact div_le_div_of_nonneg_right hnum (by positivity)

/-- Fejér majorization for the quadratic form of `∫_a^b exp(-I * (t i - t j) * y) dy` over a
1-well-spaced finset `t` when `0 ≤ b - a ≤ 1`. -/
theorem re_sum_integral_exp_le_twenty_mul {ι : Type*} (s : Finset ι) (c : ι → ℂ) (t : ι → ℝ)
    {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 1)
    (hpair : (s : Set ι).Pairwise (fun i j ↦ 1 ≤ |t i - t j|)) :
    (∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) *
      ∫ y in a..b, Complex.exp (-Complex.I * ((t i - t j : ℝ) : ℂ) * (y : ℂ))).re ≤
      20 * ∑ i ∈ s, ‖c i‖ ^ 2 := by
  classical
  have hcont_exp : ∀ r : ℝ, Continuous (fun y : ℝ ↦ Complex.exp (-Complex.I * (r : ℂ) * (y : ℂ))) :=
    fun r ↦ Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hquad_eq : ∀ (w : ℝ → ℝ) (u v : ℝ), Continuous w →
      ((∫ y in u..v, w y * ‖∑ i ∈ s, c i * Complex.exp (-Complex.I * (t i : ℂ) * (y : ℂ))‖ ^ 2 :
          ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) *
        ∫ y in u..v, (w y : ℂ) * Complex.exp (-Complex.I * ((t i - t j : ℝ) : ℂ) * (y : ℂ)) := by
    intro w u v hw
    rw [← intervalIntegral.integral_ofReal]
    have hpt : ∀ y : ℝ, ((w y * ‖∑ i ∈ s, c i *
        Complex.exp (-Complex.I * (t i : ℂ) * (y : ℂ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) *
          ((w y : ℂ) * Complex.exp (-Complex.I * ((t i - t j : ℝ) : ℂ) * (y : ℂ))) := fun y ↦ by
      rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
        Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, ← Complex.exp_conj,
        show conj (-Complex.I * (t j : ℂ) * (y : ℂ)) = Complex.I * (t j : ℂ) * (y : ℂ) by
          simp [map_mul]]
      have hexp_mul : Complex.exp (-Complex.I * (t i : ℂ) * (y : ℂ)) *
          Complex.exp (Complex.I * (t j : ℂ) * (y : ℂ)) =
          Complex.exp (-Complex.I * ((t i - t j : ℝ) : ℂ) * (y : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (w y : ℂ) * c i * conj (c j) * hexp_mul
    rw [intervalIntegral.integral_congr fun y _ ↦ hpt y, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]
      · exact fun j _ ↦ (continuous_const.mul ((Complex.continuous_ofReal.comp hw).mul
          (hcont_exp (t i - t j)))).intervalIntegrable _ _
    · exact fun i _ ↦ (by fun_prop : Continuous fun y : ℝ ↦ ∑ j ∈ s, c i * conj (c j) *
        ((w y : ℂ) * Complex.exp (-Complex.I * ((t i - t j : ℝ) : ℂ) *
          (y : ℂ)))).intervalIntegrable _ _
  have hre1 : (∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) *
      ∫ y in a..b, Complex.exp (-Complex.I * ((t i - t j : ℝ) : ℂ) * (y : ℂ))).re =
      ∫ y in a..b, ‖∑ i ∈ s, c i * Complex.exp (-Complex.I * (t i : ℂ) * (y : ℂ))‖ ^ 2 := by
    have h := congrArg Complex.re (hquad_eq (fun _ ↦ 1) a b continuous_const)
    simpa only [Complex.ofReal_re, one_mul, Complex.ofReal_one] using h.symm
  rw [hre1]
  set g : ℝ → ℝ := fun y ↦ ‖∑ i ∈ s, c i * Complex.exp (-Complex.I * (t i : ℂ) * (y : ℂ))‖ ^ 2
  have hg_cont : Continuous g := by fun_prop
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ sq_nonneg _
  set W : ℝ → ℝ := fun y ↦ 1 - |y - a| / 2
  have hW_cont : Continuous W := continuous_const.sub ((continuous_abs.comp
    (continuous_id.sub continuous_const)).div_const 2)
  have hW_nn : ∀ y ∈ Set.Icc (a - 2) (a + 2), 0 ≤ W y := fun y hy ↦ by
    dsimp only [W]; have : |y - a| ≤ 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    linarith
  have hWg_cont : Continuous (fun y ↦ W y * g y) := hW_cont.mul hg_cont
  have hstep1 : ∫ y in a..b, g y ≤ 2 * ∫ y in (a - 2)..(a + 2), W y * g y := by
    have h1 : ∫ y in a..b, g y ≤ ∫ y in a..b, 2 * (W y * g y) :=
      intervalIntegral.integral_mono_on hab (hg_cont.intervalIntegrable _ _)
        ((continuous_const.mul hWg_cont).intervalIntegrable _ _) fun y hy ↦ by
          have hW_ge : (1 / 2 : ℝ) ≤ W y := by
            dsimp only [W]; rw [abs_of_nonneg (by linarith [hy.1])]; linarith [hy.2]
          nlinarith [hg_nn y]
    rw [intervalIntegral.integral_const_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    have hsub1 : ∫ y in a..b, W y * g y ≤ ∫ y in a..(a + 2), W y * g y := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hWg_cont.intervalIntegrable (μ := volume) a b)
        (hWg_cont.intervalIntegrable (μ := volume) b (a + 2))
      linarith [hadj, intervalIntegral.integral_nonneg (μ := volume) (by linarith : b ≤ a + 2)
        fun y hy ↦ mul_nonneg (hW_nn y ⟨by linarith [hy.1], hy.2⟩) (hg_nn y)]
    have hsub2 : ∫ y in a..(a + 2), W y * g y ≤ ∫ y in (a - 2)..(a + 2), W y * g y := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hWg_cont.intervalIntegrable (μ := volume) (a - 2) a)
        (hWg_cont.intervalIntegrable (μ := volume) a (a + 2))
      linarith [hadj, intervalIntegral.integral_nonneg (μ := volume) (by linarith : a - 2 ≤ a)
        fun y hy ↦ mul_nonneg (hW_nn y ⟨hy.1, by linarith [hy.2]⟩) (hg_nn y)]
    linarith
  refine hstep1.trans ?_
  have hre2 := congrArg Complex.re (hquad_eq W (a - 2) (a + 2) hW_cont)
  rw [Complex.ofReal_re] at hre2; rw [hre2]
  set M : ι → ι → ℝ := fun i j ↦ if i = j then 2 else 2 / |t i - t j| ^ 2
  have hM_symm : ∀ i j, M i j = M j i := fun i j ↦ by
    dsimp only [M]; split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [abs_sub_comm]
  have hM_nn : ∀ i j, 0 ≤ M i j := fun i j ↦ by dsimp only [M]; split_ifs <;> positivity
  have hbd_sum : (∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) *
      ∫ y in (a - 2)..(a + 2),
        (W y : ℂ) * Complex.exp (-Complex.I * ((t i - t j : ℝ) : ℂ) * (y : ℂ))).re ≤
      ∑ i ∈ s, ∑ j ∈ s, ‖c i‖ * ‖c j‖ * M i j := by
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun j hj ↦ (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hF := norm_fejer_triangle_fourier_le a (t i - t j)
    dsimp only [W, M]
    by_cases hij : i = j
    · subst hij
      simpa only [sub_self, ↓reduceIte] using hF
    · have hne : t i - t j ≠ 0 := fun h0 ↦ by
        have hsep : 1 ≤ |t i - t j| := hpair hi hj hij
        rw [h0, abs_zero] at hsep; norm_num at hsep
      simpa only [hij, hne, ↓reduceIte, sq_abs] using hF
  have hrow : ∀ i ∈ s, ∑ j ∈ s, M i j ≤ 10 := fun i hi ↦ by
    rw [← Finset.add_sum_erase s (fun j ↦ M i j) hi]
    have hdiag : M i i = 2 := by simp [M]
    have hoff : ∑ j ∈ s.erase i, M i j ≤ 8 := by
      have hcongr : ∑ j ∈ s.erase i, M i j = 2 * ∑ j ∈ s.erase i, (1 : ℝ) / |t i - t j| ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp only [M, hne, ↓reduceIte]; ring
      rw [hcongr]; linarith [sum_inv_sq_abs_sub_le s t hpair hi]
    linarith
  have hquad_bd : ∑ i ∈ s, ∑ j ∈ s, ‖c i‖ * ‖c j‖ * M i j ≤ 10 * ∑ i ∈ s, ‖c i‖ ^ 2 := by
    have h1 : ∑ i ∈ s, ∑ j ∈ s, ‖c i‖ * ‖c j‖ * M i j ≤
        ∑ i ∈ s, ∑ j ∈ s, ((‖c i‖ ^ 2 + ‖c j‖ ^ 2) / 2) * M i j :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖c i‖ - ‖c j‖)]) (hM_nn i j)
    have h2 : ∑ i ∈ s, ∑ j ∈ s, ((‖c i‖ ^ 2 + ‖c j‖ ^ 2) / 2) * M i j =
        ∑ i ∈ s, ‖c i‖ ^ 2 * ∑ j ∈ s, M i j := by
      have hsplit : ∀ i ∈ s, ∑ j ∈ s, ((‖c i‖ ^ 2 + ‖c j‖ ^ 2) / 2) * M i j =
          (1 / 2 : ℝ) * (‖c i‖ ^ 2 * ∑ j ∈ s, M i j) +
          (1 / 2 : ℝ) * ∑ j ∈ s, ‖c j‖ ^ 2 * M i j := fun i _ ↦ by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hswap : ∑ i ∈ s, ∑ j ∈ s, ‖c j‖ ^ 2 * M i j = ∑ j ∈ s, ‖c j‖ ^ 2 * ∑ i ∈ s, M j i := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hM_symm i j]
      rw [hswap]; ring
    calc _ ≤ ∑ i ∈ s, ‖c i‖ ^ 2 * ∑ j ∈ s, M i j := h2 ▸ h1
      _ ≤ ∑ i ∈ s, ‖c i‖ ^ 2 * 10 :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)
      _ = 10 * ∑ i ∈ s, ‖c i‖ ^ 2 := by rw [← Finset.sum_mul, mul_comm]
  linarith

/-- Fundamental theorem of calculus for `∫_{log x₁}^{log x₂} exp(-I * τ * y) dy`. -/
theorem integral_exp_neg_I_mul_eq {x₁ x₂ τ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hτ : τ ≠ 0) :
    ∫ y in (Real.log x₁)..(Real.log x₂), Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) =
      ((x₂ : ℂ) ^ (-Complex.I * (τ : ℂ)) - (x₁ : ℂ) ^ (-Complex.I * (τ : ℂ))) /
        (-Complex.I * (τ : ℂ)) := by
  set α : ℂ := -Complex.I * (τ : ℂ)
  have hα : α ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (ofReal_ne_zero.mpr hτ)
  have hof : ∀ y : ℝ, HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 y := fun y ↦ by
    simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id y).ofReal_comp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := Real.log x₁) (b := Real.log x₂)
    (f := fun y : ℝ ↦ Complex.exp (α * (y : ℂ)) / α)
    (f' := fun y : ℝ ↦ Complex.exp (α * (y : ℂ)))
    (fun y _ ↦ by
      have h1 := (((hof y).const_mul α).cexp).div_const α
      convert h1 using 1; field_simp [hα])
    ((Complex.continuous_exp.comp (continuous_const.mul
      Complex.continuous_ofReal)).intervalIntegrable _ _)
  rw [hftc, ← sub_div]
  congr 1
  have hpow : ∀ x : ℝ, 0 < x → Complex.exp (α * ((Real.log x : ℝ) : ℂ)) = (x : ℂ) ^ α := by
    intro x hx
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
      ← Complex.ofReal_log hx.le, mul_comm]
  rw [hpow x₂ hx₂, hpow x₁ hx₁]

/-- Dyadic Mertens bound: for `2 ≤ P ≤ Q ≤ 2 * P`, `∑_{P < p ≤ Q} (log p) / p ≤ 15`. -/
theorem sum_primesInRange_log_div_le {P Q : ℝ} (hP : 2 ≤ P) (hPQ : P ≤ Q) (hQ2P : Q ≤ 2 * P) :
    ∑ p ∈ Pretentious.primesInRange P Q, Real.log (p : ℝ) / (p : ℝ) ≤ 15 := by
  have hsub : Nat.primesLE ⌊P⌋₊ ⊆ Nat.primesLE ⌊Q⌋₊ := fun p hp ↦ by
    rw [Nat.primesLE_eq_filter_Icc_one, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hPQ)⟩, hp.2⟩
  have hsdiff : Pretentious.primesInRange P Q = Nat.primesLE ⌊Q⌋₊ \ Nat.primesLE ⌊P⌋₊ := by
    ext p
    simp only [Pretentious.mem_primesInRange, Finset.mem_sdiff, Nat.primesLE_eq_filter_Icc_one,
      Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hp, hPp, hpQ⟩
      refine ⟨⟨⟨hp.one_lt.le, (Nat.le_floor_iff (by linarith)).mpr hpQ⟩, hp⟩, fun h ↦ ?_⟩
      have := (Nat.le_floor_iff (by linarith)).mp h.1.2; linarith
    · rintro ⟨⟨⟨_, hpQ⟩, hp⟩, hnot⟩
      refine ⟨hp, ?_, (Nat.le_floor_iff (by linarith)).mp hpQ⟩
      by_contra hle; push Not at hle
      exact hnot ⟨⟨hp.one_lt.le, (Nat.le_floor_iff (by linarith)).mpr hle⟩, hp⟩
  rw [hsdiff, Finset.sum_sdiff_eq_sub hsub]
  have hQ := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le (hP.trans hPQ))).2
  have hP' := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hP)).1
  have hlog : Real.log Q - Real.log P ≤ 1 := by
    rw [← Real.log_div (by linarith) (by linarith)]
    calc Real.log (Q / P) ≤ Real.log 2 :=
          Real.log_le_log (div_pos (by linarith) (by linarith))
            ((div_le_iff₀ (by linarith)).mpr (by linarith))
      _ ≤ 1 := by linarith [Real.log_two_lt_d9]
  linarith

private lemma sum_inv_sub_le_harmonic_of_pairwise {ι : Type*} :
    ∀ (n : ℕ) (u : Finset ι) (t : ι → ℝ) (a : ℝ), u.card = n →
      (∀ j ∈ u, a + 1 ≤ t j) →
      (u : Set ι).Pairwise (fun x y ↦ 1 ≤ |t x - t y|) →
      ∑ j ∈ u, 1 / (t j - a) ≤ ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) := by
  classical
  intro n; induction n with
  | zero => intro u _ _ hcard _ _; rw [Finset.card_eq_zero.mp hcard]; simp
  | succ k ih =>
    intro u t a hcard hlo hpair
    obtain ⟨m, hm, _, htm⟩ := exists_max_ge_of_pairwise_one_sep (k + 1) u t a hcard (by omega)
      hlo hpair
    have h1 := ih (u.erase m) t a (by rw [Finset.card_erase_of_mem hm, hcard]; omega)
      (fun j hj ↦ hlo j (Finset.mem_of_mem_erase hj))
      (hpair.mono (Finset.coe_subset.mpr (Finset.erase_subset m u)))
    rw [← Finset.add_sum_erase u (fun j ↦ 1 / (t j - a)) hm,
      show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    have hm_bd : 1 / (t m - a) ≤ 1 / ((k + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast at htm ⊢; linarith)
    linarith

/-- Harmonic spacing bound for a 1-well-spaced finset:
`∑_{j ≠ i} 2 / |t i - t j| ≤ 4 * (1 + log (max |s| 1))`. -/
theorem sum_two_div_abs_sub_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (t : ι → ℝ)
    (hpair : (s : Set ι).Pairwise (fun i j ↦ 1 ≤ |t i - t j|)) {i : ι} (hi : i ∈ s) :
    ∑ j ∈ s.erase i, (2 / |t i - t j|) ≤ 4 * (1 + Real.log (max (s.card : ℝ) 1)) := by
  set Spos : Finset ι := (s.erase i).filter (fun j ↦ t i < t j)
  set Sneg : Finset ι := (s.erase i).filter (fun j ↦ ¬ t i < t j)
  have hsplit : ∑ j ∈ s.erase i, (2 / |t i - t j|) =
      2 * (∑ j ∈ Spos, (1 / (t j - t i))) + 2 * (∑ j ∈ Sneg, (1 / (t i - t j))) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s.erase i) (fun j ↦ t i < t j),
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hlt : t i < t j := (Finset.mem_filter.mp hj).2
      rw [abs_of_neg (by linarith), show -(t i - t j) = t j - t i by ring]; ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [abs_of_nonneg (by linarith [not_lt.mp (Finset.mem_filter.mp hj).2])]; ring
  rw [hsplit]
  have hpos_bd : ∑ j ∈ Spos, (1 / (t j - t i)) ≤ 1 + Real.log (max (s.card : ℝ) 1) := by
    have hsub : Spos ⊆ s := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    have h1 := sum_inv_sub_le_harmonic_of_pairwise Spos.card Spos t (t i) rfl
      (fun j hj ↦ by
        rcases Finset.mem_filter.mp hj with ⟨hje, hlt⟩
        have hsep : 1 ≤ |t i - t j| :=
          hpair hi (Finset.mem_of_mem_erase hje) (Finset.ne_of_mem_erase hje).symm
        rw [abs_of_neg (by linarith)] at hsep; linarith)
      (hpair.mono (Finset.coe_subset.mpr hsub))
    refine (h1.trans (sum_inv_Icc_le_one_add_log Spos.card)).trans ?_
    have : (Spos.card : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    gcongr
  have hneg_bd : ∑ j ∈ Sneg, (1 / (t i - t j)) ≤ 1 + Real.log (max (s.card : ℝ) 1) := by
    have hsub : Sneg ⊆ s := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    have h1 := sum_inv_sub_le_harmonic_of_pairwise Sneg.card Sneg (fun j ↦ -t j) (-t i) rfl
      (fun j hj ↦ by
        rcases Finset.mem_filter.mp hj with ⟨hje, hnot⟩
        have hsep : 1 ≤ |t i - t j| :=
          hpair hi (Finset.mem_of_mem_erase hje) (Finset.ne_of_mem_erase hje).symm
        rw [abs_of_nonneg (by linarith [not_lt.mp hnot])] at hsep; linarith)
      (fun x hx y hy hxy ↦ by
        have h : 1 ≤ |t x - t y| := hpair (hsub hx) (hsub hy) hxy
        change 1 ≤ |-t x - -t y|
        rwa [show (-t x) - (-t y) = -(t x - t y) by ring, abs_neg])
    rw [show ∑ j ∈ Sneg, (1 / (t i - t j)) = ∑ j ∈ Sneg, (1 / (-t j - -t i)) from
      Finset.sum_congr rfl fun _ _ ↦ by ring_nf]
    refine (h1.trans (sum_inv_Icc_le_one_add_log Sneg.card)).trans ?_
    have : (Sneg.card : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    gcongr
  linarith

end PaperLib.Pretentious
