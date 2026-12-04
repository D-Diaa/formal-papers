module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RiemannHeightCert
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroFree
import PaperLib.NumberTheory.LFunctions.DirichletZeroFree

/-!
# Korobov--Vinogradov Zero-Free Region for the Riemann Zeta Function

Establishes the unconditional Korobov--Vinogradov zero-free region for `riemannZeta`
(Montgomery--Vaughan Corollary 11.4): there exists an absolute constant `c > 0` such that
`riemannZeta s ≠ 0` whenever `0 < s.re` and
`1 - c / ((Real.log (max (|s.im| + 2) 16)) ^ (2 / 3 : ℝ) *`
`(Real.log (Real.log (max (|s.im| + 2) 16))) ^ (1 / 3 : ℝ)) ≤ s.re`,
and equivalently every zero `ρ` with `0 < ρ.re` satisfies
`ρ.re ≤ 1 - c * (Real.log (|ρ.im| + 2)) ^ (-(2 / 3 : ℝ)) *`
`(Real.log (Real.log (|ρ.im| + 2))) ^ (-(1 / 3 : ℝ))`.

For large heights `τ = |s.im| + 2 ≥ τ₀`, we combine the Richert vertical-strip bound
`DirichletCharacter.exists_norm_riemannZeta_le_richert_of_hasPrimePowCharSumBound`
(discharged unconditionally at `p = 2` via `DirichletCharacter.hasPrimePowCharSumBound_of_prime`)
with the Blaschke--Borel--Carathéodory--Landau bound
`DirichletCharacter.neg_re_logDeriv_riemannZeta_le_of_ball_bound`, the pole estimate
`DirichletCharacter.exists_neg_re_logDeriv_zeta_real_le`, and the `3-4-1` inequality
`DirichletCharacter.three_four_one_logDeriv_LFunction_nonneg` at `q = 1, χ = 1`.
For bounded heights, we combine `RiemannZeta.exists_vinogradov_zero_free_region` with
`Nat.ExplicitPrimeAbundancy.abs_im_gt_of_zetaZeroSupport` (`|ρ.im| > 27 / 2`) and the bound
`Real.exp (Real.exp 1) < 27 / 2 + 2`, ensuring `Real.log (|ρ.im| + 2) > Real.exp 1 > 1` and
`Real.log (Real.log (|ρ.im| + 2)) > 1` for every nontrivial zero.

## Main declarations

* `RiemannZeta.exists_korobov_zero_free_region`: asymptotic Korobov--Vinogradov zero-free region
  for `τ₀ ≤ |s.im| + 2` with `Real.exp (Real.exp 1) < τ₀`.
* `RiemannZeta.exists_korobov_zero_free_zeros`: unconditional Korobov--Vinogradov upper bound on
  `ρ.re` for every nontrivial zero `ρ` of `riemannZeta` with `0 < ρ.re`, without height
  restriction.
* `RiemannZeta.exists_korobov_zero_free_of_pos_re`: unconditional Korobov--Vinogradov zero-free
  region for all `s : ℂ` with `0 < s.re`.
-/

public section

open Complex Real Filter Finset Metric
open scoped Topology

namespace RiemannZeta

/-! ### Section 1: Exponential threshold and Richert ball bounds -/

private lemma exp_exp_one_lt : Real.exp (Real.exp 1) < 27 / 2 + 2 := by
  have he : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 < 2.7183 ^ 2 := by
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
    rw [h2]
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have hexp_rem : Real.exp (0.7183 : ℝ) < 2.06 := by
    have hbd := Real.exp_bound' (x := (0.7183 : ℝ)) (by norm_num) (by norm_num)
      (n := 3) (by decide)
    have hnum : (∑ m ∈ Finset.range 3, (0.7183 : ℝ) ^ m / m.factorial) +
        (0.7183 : ℝ) ^ 3 * (3 + 1) / ((Nat.factorial 3 : ℝ) * 3) < 2.06 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact lt_of_le_of_lt hbd hnum
  calc Real.exp (Real.exp 1) < Real.exp (2.7183 : ℝ) := Real.exp_lt_exp.mpr he
    _ = Real.exp 2 * Real.exp (0.7183 : ℝ) := by
        rw [← Real.exp_add]; congr 1; norm_num
    _ < 2.7183 ^ 2 * 2.06 :=
        mul_lt_mul hexp2 hexp_rem.le (Real.exp_pos _) (by positivity)
    _ < 27 / 2 + 2 := by norm_num

private lemma abs_im_gt_of_riemannZeta_eq_zero {ρ : ℂ}
    (hζ : riemannZeta ρ = 0) (hre : 0 < ρ.re) : (27 / 2 : ℝ) < |ρ.im| := by
  have hlt1 : ρ.re < 1 := by
    by_contra h
    push Not at h
    exact riemannZeta_ne_zero_of_one_le_re h hζ
  have hρ0 : ρ ≠ 0 := by intro h; rw [h, zero_re] at hre; linarith
  have hρ1 : ρ ≠ 1 := by intro h; rw [h, one_re] at hlt1; linarith
  have hΓ : Complex.Gammaℝ ρ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre
  have hΛ : completedRiemannZeta ρ = 0 := by
    have hdef := riemannZeta_def_of_ne_zero hρ0
    rw [hζ] at hdef
    exact (div_eq_zero_iff.mp hdef.symm).resolve_right hΓ
  have hξ : TauCeti.LFunctions.zetaEntireCompletion ρ = 0 := by
    rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hρ0 hρ1, hΛ, mul_zero]
  have hmem : ρ ∈ Nat.ExplicitPrimeAbundancy.zetaZeroSupport :=
    Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mpr hξ
  exact Nat.ExplicitPrimeAbundancy.abs_im_gt_of_zetaZeroSupport ⟨ρ, hmem⟩

private lemma richert_ball_factor_ge_one {B H R : ℝ} (hB : 0 ≤ B) (hH : 16 ≤ H) (hR : 0 ≤ R) :
    (1 : ℝ) ≤ (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) ∧ (1 : ℝ) ≤ Real.log (4 * H) := by
  refine ⟨Real.one_le_rpow (by linarith) (by positivity), ?_⟩
  have h1 : Real.exp 1 ≤ 4 * H := by linarith [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (4 * H) := Real.log_le_log (Real.exp_pos 1) h1

private lemma le_richert_ball_const {x B H R : ℝ} (hx : 0 ≤ x) (hB : 0 ≤ B) (hH : 16 ≤ H)
    (hR : 0 ≤ R) :
    x ≤ x * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) := by
  obtain ⟨hpow, hlog⟩ := richert_ball_factor_ge_one hB hH hR
  calc x ≤ x * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) := le_mul_of_one_le_right hx hpow
    _ ≤ x * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H) :=
        le_mul_of_one_le_right (mul_nonneg hx (by linarith)) hlog

private lemma richert_ball_bound_zeta
    {B₂ C₂ H₁ B C_R τ R η t t₀ : ℝ}
    (hB₂_pos : 0 < B₂) (hB_ge : B₂ ≤ B) (hCR_ge : C₂ ≤ C_R)
    (hH₁_nn : 0 ≤ H₁) (hCR_small : 2 * (H₁ + 2) + 4 ≤ C_R)
    (hτ16 : 16 ≤ τ) (hτ_eq : τ = |t| + 2)
    (hR_pos : 0 < R) (hR_16 : R ≤ 1 / 16) (hη_pos : 0 < η) (hη_half : η ≤ 1 / 2)
    (ht₀_lo : |t| ≤ |t₀|) (ht₀_hi : |t₀| ≤ 2 * |t|)
    (hrich_ζ : ∀ z : ℂ, (7 / 8 : ℝ) ≤ z.re → z.re ≤ 2 → 1 ≤ |z.im| →
      let Hz : ℝ := |z.im| + 3
      H₁ ≤ Hz →
      ‖riemannZeta z‖ ≤ C₂ * Hz ^ (B₂ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) * Real.log Hz) :
    ∀ z ∈ closedBall (((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) R,
      ‖riemannZeta z‖ ≤ C_R * (4 * τ) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * τ) := by
  intro z hz
  set s₀ : ℂ := ((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I
  have hdist : ‖z - s₀‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hz
  have hre_d : |z.re - (1 + η)| ≤ R := by
    have := Complex.abs_re_le_norm (z - s₀)
    simpa only [s₀, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero] using this.trans hdist
  have him_d : |z.im - t₀| ≤ R := by
    have := Complex.abs_im_le_norm (z - s₀)
    simpa only [s₀, sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
      mul_one, zero_add, add_zero] using this.trans hdist
  have hz_lo : (7 / 8 : ℝ) ≤ z.re := by linarith [(abs_le.mp hre_d).1]
  have hz_hi : z.re ≤ 2 := by linarith [(abs_le.mp hre_d).2]
  have hz_im1 : 1 ≤ |z.im| := by
    have h1 := abs_sub_abs_le_abs_sub t₀ z.im
    rw [abs_sub_comm] at h1
    linarith [(abs_le.mp him_d).2]
  set Hz : ℝ := |z.im| + 3
  have hHz_le : Hz ≤ 4 * τ := by
    have h1 := abs_sub_abs_le_abs_sub z.im t₀
    dsimp only [Hz]
    linarith [(abs_le.mp him_d).2, abs_nonneg t]
  by_cases hHz_big : H₁ ≤ Hz
  · have hbd := hrich_ζ z hz_lo hz_hi hz_im1 hHz_big
    have h1m_le : max 0 (1 - z.re) ≤ R := max_le hR_pos.le (by linarith [(abs_le.mp hre_d).1])
    have hexp_le : B₂ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ) ≤ B * R ^ (3 / 2 : ℝ) :=
      mul_le_mul hB_ge (Real.rpow_le_rpow (le_max_left _ _) h1m_le (by norm_num))
        (by positivity) (by linarith)
    have hpow_le : Hz ^ (B₂ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) ≤
        (4 * τ) ^ (B * R ^ (3 / 2 : ℝ)) :=
      calc Hz ^ (B₂ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ))
          ≤ (4 * τ) ^ (B₂ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) :=
            Real.rpow_le_rpow (by dsimp only [Hz]; linarith [abs_nonneg z.im]) hHz_le
              (by positivity)
        _ ≤ (4 * τ) ^ (B * R ^ (3 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
    have hlog_le : Real.log Hz ≤ Real.log (4 * τ) :=
      Real.log_le_log (by dsimp only [Hz]; linarith [abs_nonneg z.im]) hHz_le
    have hCR_nn : 0 ≤ C_R := by linarith
    calc ‖riemannZeta z‖
        ≤ C₂ * Hz ^ (B₂ * (max 0 (1 - z.re)) ^ (3 / 2 : ℝ)) * Real.log Hz := hbd
      _ ≤ C_R * (4 * τ) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * τ) := by
          have h4τ_nn : 0 ≤ (4 * τ) ^ (B * R ^ (3 / 2 : ℝ)) :=
            Real.rpow_nonneg (by linarith) _
          have hlogHz_nn : 0 ≤ Real.log Hz :=
            Real.log_nonneg (by dsimp only [Hz]; linarith [abs_nonneg z.im])
          gcongr
  · push Not at hHz_big
    have hem := norm_riemannZeta_sub_sum_le (N := 1) le_rfl (by linarith)
      (by intro h0; rw [h0, abs_zero] at hz_im1; linarith)
    simp only [Icc_self, sum_singleton, Nat.cast_one, Complex.one_cpow, Real.one_rpow] at hem
    have hznorm : ‖z‖ ≤ H₁ + 2 := by
      have htri := Complex.norm_le_abs_re_add_abs_im z
      have hre : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith, hz_hi⟩
      have him : |z.im| ≤ H₁ := by linarith
      linarith
    have htri := norm_add_le (riemannZeta z - 1) 1
    rw [sub_add_cancel, norm_one] at htri
    have h1div : (1 : ℝ) / |z.im| ≤ 1 := div_le_one_of_le₀ hz_im1 (by linarith)
    have h2div : ‖z‖ / z.re ≤ 2 * (H₁ + 2) := by
      have : ‖z‖ / z.re ≤ (H₁ + 2) / (7 / 8 : ℝ) :=
        div_le_div₀ (by linarith) hznorm (by norm_num) hz_lo
      linarith
    have hsmall : ‖riemannZeta z‖ ≤ C_R := by linarith
    calc ‖riemannZeta z‖ ≤ C_R := hsmall
      _ ≤ C_R * (4 * τ) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * τ) :=
          le_richert_ball_const (by linarith) (by linarith) hτ16 hR_pos.le

/-! ### Section 2: Parameterized 3-4-1 + Blaschke contradiction -/

private lemma zero_free_zeta_of_params
    {C₀ K₀ C_R B τ R η M : ℝ} {s : ℂ}
    (hCR1 : 1 ≤ C_R) (hτ16 : 16 ≤ τ) (hτ_eq : τ = |s.im| + 2)
    (hR_pos : 0 < R) (hR_16 : R ≤ 1 / 16)
    (hη_pos : 0 < η) (hη_le_R8 : η ≤ R / 8) (hM_ge2 : 2 ≤ M)
    (hM_eq : M = (2 * C_R / η) * (4 * τ) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * τ))
    (hK₀_ge : 3 * C₀ ≤ K₀)
    (hkey : K₀ + 40 * Real.log M / R ≤ 1 / (4 * η))
    (hpole : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C₀)
    (hball : ∀ (t₀ : ℝ), |s.im| ≤ |t₀| → |t₀| ≤ 2 * |s.im| →
      ∀ z ∈ closedBall (((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) R,
        ‖riemannZeta z‖ ≤ C_R * (4 * τ) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * τ))
    (h1mβ_le : 1 - s.re ≤ (1 / 13 : ℝ) * η) :
    riemannZeta s ≠ 0 := by
  intro hζ0
  by_cases hs_ge1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re hs_ge1 hζ0
  push Not at hs_ge1
  have hη_half : η ≤ 1 / 2 := by linarith
  set β : ℝ := s.re
  set t : ℝ := s.im
  set s₁ : ℂ := ((1 + η : ℝ) : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := ((1 + η : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I
  have hs₁_re : s₁.re = 1 + η := by simp [s₁]
  have hs₂_re : s₂.re = 1 + η := by simp [s₂]
  have hs₁_im : 1 ≤ |s₁.im| := by simp [s₁]; linarith
  have hs₂_im : 1 ≤ |s₂.im| := by
    have : s₂.im = 2 * t := by simp [s₂]
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hbd1 := DirichletCharacter.neg_re_logDeriv_riemannZeta_le_of_ball_bound (s₀ := s₁)
    (by linarith) hs₁_im hR_pos (by linarith) hM_ge2 (by
      rw [hM_eq]
      exact DirichletCharacter.richert_ball_ratio_bound hCR1 hτ16 hη_pos hη_half hs₁_re
        (DirichletCharacter.inv_norm_riemannZeta_le (by linarith))
        (hball t le_rfl (by linarith [abs_nonneg t])))
  have hbd2 := DirichletCharacter.neg_re_logDeriv_riemannZeta_le_of_ball_bound (s₀ := s₂)
    (by linarith) hs₂_im hR_pos (by linarith) hM_ge2 (by
      rw [hM_eq]
      exact DirichletCharacter.richert_ball_ratio_bound hCR1 hτ16 hη_pos hη_half hs₂_re
        (DirichletCharacter.inv_norm_riemannZeta_le (by linarith))
        (hball (2 * t)
          (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_nonneg t])
          (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)])))
  have hs₁_sub : s₁ - s = ((1 + η - β : ℝ) : ℂ) := by apply Complex.ext <;> simp [s₁, β, t]
  have hdist_s : ‖s₁ - s‖ = 1 + η - β := by
    rw [hs₁_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith only [hη_pos, hs_ge1])]
  have hs_ne1 : s ≠ 1 := by
    intro h
    have hre1 : s.re = 1 := by rw [h, one_re]
    dsimp only [β] at hs_ge1
    linarith
  have hs_mem : s ∈ zetaZerosInClosedBall s₁ (R / 2) := by
    refine mem_zetaZerosInClosedBall.mpr ⟨?_, (riemannZeta₁_eq_zero_iff hs_ne1).mpr hζ0⟩
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev, hdist_s]
    linarith only [h1mβ_le, hη_le_R8, hη_pos]
  have hterm_s : 15 / (16 * (1 + η - β)) ≤
      (zetaZeroOrder s : ℝ) * ((1 + η - s.re) / ‖s₁ - s‖ ^ 2 - (1 + η - s.re) / R ^ 2) := by
    have hord : (1 : ℝ) ≤ zetaZeroOrder s := by
      exact_mod_cast zetaZeroOrder_pos_of_eq_zero hζ0 hs_ne1
    rw [hdist_s]
    have hx_pos : 0 < 1 + η - β := by linarith only [hη_pos, hs_ge1]
    have hx_le : 1 + η - β ≤ R / 4 := by linarith only [h1mβ_le, hη_le_R8, hη_pos]
    have h1 : 15 / (16 * (1 + η - β)) ≤
        (1 + η - β) / (1 + η - β) ^ 2 - (1 + η - β) / R ^ 2 := by
      have hsq : 16 * (1 + η - β) ^ 2 ≤ R ^ 2 := by nlinarith
      have hdiv : (1 + η - β) / R ^ 2 ≤ 1 / (16 * (1 + η - β)) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hR_pos) (by linarith only [hx_pos])]; linarith
      have hsimp : (1 + η - β) / (1 + η - β) ^ 2 = 1 / (1 + η - β) := by
        rw [sq]; field_simp [hx_pos.ne']
      rw [hsimp]
      have hdiff : 1 / (1 + η - β) - 1 / (16 * (1 + η - β)) = 15 / (16 * (1 + η - β)) := by
        field_simp [hx_pos.ne']; ring
      linarith only [hdiv, hdiff]
    exact h1.trans (le_mul_of_one_le_left
      ((div_nonneg (by norm_num) (by linarith only [hx_pos])).trans h1) hord)
  have hsingle : 15 / (16 * (1 + η - β)) ≤
      ∑ r ∈ zetaZerosInClosedBall s₁ (R / 2),
        (zetaZeroOrder r : ℝ) *
          ((1 + η - r.re) / ‖s₁ - r‖ ^ 2 - (1 + η - r.re) / R ^ 2) :=
    hterm_s.trans (single_le_sum
      (fun r hr ↦ DirichletCharacter.zeta_blaschke_term_nonneg hη_pos hR_pos hr) hs_mem)
  rw [hs₁_re] at hbd1
  rw [hs₂_re] at hbd2
  have h1_bd : -(logDeriv riemannZeta s₁).re ≤
      8 * Real.log M / R - 15 / (16 * (1 + η - β)) := by linarith only [hbd1, hsingle]
  have h2_bd : -(logDeriv riemannZeta s₂).re ≤ 8 * Real.log M / R := by
    have hnn := sum_nonneg fun r hr ↦
      DirichletCharacter.zeta_blaschke_term_nonneg (t₀ := 2 * t) hη_pos hR_pos hr
    linarith only [hbd2, hnn]
  have h0_bd : -(logDeriv riemannZeta ((1 + η : ℝ) : ℂ)).re ≤ 1 / η + C₀ := by
    simpa only [add_sub_cancel_left] using
      hpole (1 + η) (by linarith only [hη_pos]) (by linarith only [hη_half])
  have h341 := DirichletCharacter.three_four_one_logDeriv_LFunction_nonneg
    (1 : DirichletCharacter ℂ 1) (σ := 1 + η) (by linarith only [hη_pos]) t
  simp only [DirichletCharacter.LFunction_modOne_eq, one_pow] at h341
  have hcomb : 15 / (4 * (1 + η - β)) ≤ 13 / (4 * η) := by
    have h4 : 4 * (15 / (16 * (1 + η - β))) = 15 / (4 * (1 + η - β)) := by
      have hx : 1 + η - β ≠ 0 := by linarith only [hη_pos, hs_ge1]
      field_simp [hx]; ring
    have h3 : 3 * (1 / η) + 1 / (4 * η) = 13 / (4 * η) := by
      field_simp [hη_pos.ne']; ring
    have h5 : 40 * Real.log M / R = 4 * (8 * Real.log M / R) + 8 * Real.log M / R := by ring
    linarith only [h0_bd, h1_bd, h2_bd, h341, hkey, hK₀_ge, h4, h3, h5]
  rw [div_le_div_iff₀ (by linarith only [hη_pos, hs_ge1]) (by linarith only [hη_pos])] at hcomb
  linarith only [hcomb, h1mβ_le, hη_pos]

/-! ### Section 3: Unconditional Korobov--Vinogradov zero-free regions -/

/-- **Asymptotic Korobov--Vinogradov zero-free region for `riemannZeta`**: there exist constants
`c > 0` and `τ₀ > Real.exp (Real.exp 1)` such that `riemannZeta s ≠ 0` whenever
`τ₀ ≤ |s.im| + 2` and
`1 - c / ((Real.log (|s.im| + 2)) ^ (2 / 3 : ℝ) *`
`(Real.log (Real.log (|s.im| + 2))) ^ (1 / 3 : ℝ)) ≤ s.re`. -/
theorem exists_korobov_zero_free_region :
    ∃ c : ℝ, 0 < c ∧ ∃ τ₀ : ℝ, Real.exp (Real.exp 1) < τ₀ ∧
      ∀ s : ℂ, τ₀ ≤ |s.im| + 2 →
        1 - c / ((Real.log (|s.im| + 2)) ^ (2 / 3 : ℝ) *
          (Real.log (Real.log (|s.im| + 2))) ^ (1 / 3 : ℝ)) ≤ s.re →
        riemannZeta s ≠ 0 := by
  obtain ⟨B₂, hB₂, C₂, _, H₁, hH₁, hrich_ζ⟩ :=
    DirichletCharacter.exists_norm_riemannZeta_le_richert_of_hasPrimePowCharSumBound
      2 (DirichletCharacter.hasPrimePowCharSumBound_of_prime Nat.prime_two)
  obtain ⟨C₀, _, hpole⟩ := DirichletCharacter.exists_neg_re_logDeriv_zeta_real_le
  set B : ℝ := max 1 B₂
  set C_R : ℝ := max (max 1 C₂) (2 * (H₁ + 2) + 4)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_ge : B₂ ≤ B := le_max_right _ _
  have hCR1 : 1 ≤ C_R := (le_max_left _ _).trans (le_max_left _ _)
  have hCR_ge : C₂ ≤ C_R := (le_max_right _ _).trans (le_max_left _ _)
  have hCR_small : 2 * (H₁ + 2) + 4 ≤ C_R := le_max_right _ _
  have hH₁_nn : 0 ≤ H₁ := by linarith
  set K₀ : ℝ := 3 * C₀ + 1
  set c_r : ℝ := B ^ (-(2 / 3 : ℝ))
  have hcr_pos : 0 < c_r := by positivity
  have hBcr : B * c_r ^ (3 / 2 : ℝ) = 1 := by
    dsimp only [c_r]
    rw [← Real.rpow_mul (by linarith), show -(2 / 3 : ℝ) * (3 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
    exact mul_inv_cancel₀ (by linarith)
  set c_η : ℝ := c_r / 2000
  have hcη_pos : 0 < c_η := by positivity
  set c : ℝ := c_η / 13
  have hc_pos : 0 < c := by positivity
  have hev : ∀ᶠ τ : ℝ in atTop,
      (16 : ℝ) ≤ Real.log τ ∧
      (2 : ℝ) ≤ Real.log (Real.log τ) ∧
      c_r * (Real.log (Real.log τ) / Real.log τ) ^ (2 / 3 : ℝ) ≤ 1 / 16 ∧
      Real.log (2 * C_R / c_η) + Real.log 2 + Real.log 4 ≤ Real.log (Real.log τ) ∧
      K₀ ≤ 20 * ((Real.log τ) ^ (2 / 3 : ℝ) * (Real.log (Real.log τ)) ^ (1 / 3 : ℝ) / c_r) := by
    have hL_top : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
    have hLL_top : Tendsto (fun τ : ℝ ↦ Real.log (Real.log τ)) atTop atTop :=
      Real.tendsto_log_atTop.comp hL_top
    have hratio0 : Tendsto (fun L : ℝ ↦ Real.log L / L) atTop (𝓝 0) := by
      have h1 := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L _
      rw [Real.rpow_one]
    have hR_small : ∀ᶠ τ : ℝ in atTop,
        c_r * (Real.log (Real.log τ) / Real.log τ) ^ (2 / 3 : ℝ) ≤ 1 / 16 := by
      have hpow0 : Tendsto (fun L : ℝ ↦ (Real.log L / L) ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
        have hc_at : ContinuousAt (fun x : ℝ ↦ x ^ (2 / 3 : ℝ)) 0 :=
          Real.continuousAt_rpow_const 0 (2 / 3 : ℝ) (Or.inr (by norm_num))
        simpa [Function.comp_def, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] using
          hc_at.tendsto.comp hratio0
      filter_upwards [(hpow0.comp hL_top).eventually (ge_mem_nhds (by positivity :
        (0 : ℝ) < 1 / (16 * c_r)))] with τ hτ
      have hτ' : (Real.log (Real.log τ) / Real.log τ) ^ (2 / 3 : ℝ) ≤ 1 / (16 * c_r) := hτ
      calc c_r * (Real.log (Real.log τ) / Real.log τ) ^ (2 / 3 : ℝ)
          ≤ c_r * (1 / (16 * c_r)) := mul_le_mul_of_nonneg_left hτ' hcr_pos.le
        _ = 1 / 16 := by field_simp [hcr_pos.ne']
    have hK_ev : ∀ᶠ τ : ℝ in atTop,
        K₀ ≤ 20 * ((Real.log τ) ^ (2 / 3 : ℝ) * (Real.log (Real.log τ)) ^ (1 / 3 : ℝ) / c_r) := by
      have hpow_top : Tendsto (fun L : ℝ ↦ L ^ (2 / 3 : ℝ)) atTop atTop :=
        tendsto_rpow_atTop (by norm_num)
      filter_upwards [(hpow_top.comp hL_top).eventually_ge_atTop (K₀ * c_r / 20),
        hL_top.eventually_ge_atTop (0 : ℝ),
        hLL_top.eventually_ge_atTop (1 : ℝ)] with τ hLpow hL_nn hLL1
      have hLpow' : K₀ * c_r / 20 ≤ (Real.log τ) ^ (2 / 3 : ℝ) := hLpow
      have hLL13 : (1 : ℝ) ≤ (Real.log (Real.log τ)) ^ (1 / 3 : ℝ) :=
        Real.one_le_rpow hLL1 (by norm_num)
      have h1 : K₀ ≤ 20 * ((Real.log τ) ^ (2 / 3 : ℝ) / c_r) := by
        rw [← mul_div_assoc, le_div_iff₀ hcr_pos]; linarith
      have h2 : (Real.log τ) ^ (2 / 3 : ℝ) / c_r ≤
          (Real.log τ) ^ (2 / 3 : ℝ) * (Real.log (Real.log τ)) ^ (1 / 3 : ℝ) / c_r := by
        rw [mul_div_right_comm]
        exact le_mul_of_one_le_right (div_nonneg (Real.rpow_nonneg hL_nn _) hcr_pos.le) hLL13
      linarith
    filter_upwards [hL_top.eventually_ge_atTop (16 : ℝ),
      hLL_top.eventually_ge_atTop (2 : ℝ),
      hR_small,
      hLL_top.eventually_ge_atTop (Real.log (2 * C_R / c_η) + Real.log 2 + Real.log 4),
      hK_ev] with τ h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  rcases eventually_atTop.mp hev with ⟨τ_raw, hτ_raw⟩
  set τ₀ : ℝ := max τ_raw 16
  have hτ₀_exp : Real.exp (Real.exp 1) < τ₀ := by
    have h1 : Real.exp (Real.exp 1) < 16 := lt_trans exp_exp_one_lt (by norm_num)
    exact lt_of_lt_of_le h1 (le_max_right _ _)
  refine ⟨c, hc_pos, τ₀, hτ₀_exp, ?_⟩
  intro s hτ_ge hre_lo
  set τ : ℝ := |s.im| + 2
  rcases hτ_raw τ ((le_max_left _ _).trans hτ_ge) with
    ⟨hL16, hLL2, hR_16, hlog_dom, hK_bd⟩
  have hτ16 : 16 ≤ τ := (le_max_right _ _).trans hτ_ge
  have hτpos : 0 < τ := by linarith
  set L : ℝ := Real.log τ
  set LL : ℝ := Real.log L
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < LL := by linarith
  set R : ℝ := c_r * (LL / L) ^ (2 / 3 : ℝ)
  set η : ℝ := c_η / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ))
  have hR_pos : 0 < R := by positivity
  have hη_pos : 0 < η := by positivity
  have hη_le_R8 : η ≤ R / 8 := by
    have hL23_pos : 0 < L ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hL_pos _
    have hLL_div : (LL / L) ^ (2 / 3 : ℝ) = LL ^ (2 / 3 : ℝ) / L ^ (2 / 3 : ℝ) :=
      Real.div_rpow hLL_pos.le hL_pos.le _
    have hLL_ge1 : (1 : ℝ) ≤ LL ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hLL_pos]; norm_num; linarith
    have h1 : 1 / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) ≤ (LL / L) ^ (2 / 3 : ℝ) := by
      rw [hLL_div, div_le_div_iff₀ (by positivity) hL23_pos]
      have : L ^ (2 / 3 : ℝ) ≤ L ^ (2 / 3 : ℝ) * (LL ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) :=
        le_mul_of_one_le_right hL23_pos.le hLL_ge1
      linarith
    calc η = (c_r / 2000) * (1 / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ))) := by
          dsimp only [η, c_η]; ring
      _ ≤ (c_r / 2000) * (LL / L) ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (c_r / 8) * (LL / L) ^ (2 / 3 : ℝ) := by gcongr; norm_num
      _ = R / 8 := by dsimp only [R]; ring
  have hη_half : η ≤ 1 / 2 := by linarith
  have h1mβ_le : 1 - s.re ≤ (1 / 13 : ℝ) * η := by
    have : c / (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) = (1 / 13 : ℝ) * η := by
      dsimp only [c, η]; ring
    linarith
  set M : ℝ := (2 * C_R / η) * (4 * τ) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * τ)
  have hM_ge2 : 2 ≤ M := by
    have h1 : 2 ≤ 2 * C_R / η := by rw [le_div_iff₀ hη_pos]; nlinarith
    exact h1.trans (le_richert_ball_const (by linarith) (by linarith) hτ16 hR_pos.le)
  have hBR32 : B * R ^ (3 / 2 : ℝ) = LL / L := by
    have h1 : ((LL / L) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = LL / L := by
      rw [← Real.rpow_mul (by positivity), show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num,
        Real.rpow_one]
    calc B * R ^ (3 / 2 : ℝ)
        = B * (c_r ^ (3 / 2 : ℝ) * ((LL / L) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)) := by
          dsimp only [R]; rw [Real.mul_rpow hcr_pos.le (by positivity)]
      _ = (B * c_r ^ (3 / 2 : ℝ)) * (LL / L) := by rw [h1]; ring
      _ = LL / L := by rw [hBcr, one_mul]
  have hlogM_le : Real.log M ≤ 5 * LL := by
    have h4τ_pos : 0 < 4 * τ := by positivity
    have hlog4τ_pos : 0 < Real.log (4 * τ) := Real.log_pos (by linarith)
    have hlog4τ_le : Real.log (4 * τ) ≤ 2 * L := by
      rw [Real.log_mul (by norm_num) hτpos.ne']
      have h4L : Real.log 4 ≤ L := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have hlog_log4τ : Real.log (Real.log (4 * τ)) ≤ Real.log 2 + LL :=
      calc Real.log (Real.log (4 * τ)) ≤ Real.log (2 * L) := Real.log_le_log hlog4τ_pos hlog4τ_le
        _ = Real.log 2 + LL := Real.log_mul (by norm_num) hL_pos.ne'
    have hlog_invη : Real.log (2 * C_R / η) ≤ Real.log (2 * C_R / c_η) + LL := by
      have hrew : 2 * C_R / η = (2 * C_R / c_η) * (L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ)) := by
        dsimp only [η]; field_simp [hcη_pos.ne']
      rw [hrew, Real.log_mul (by positivity) (by positivity)]
      have hLL_le_L : LL ≤ L := by linarith [Real.log_le_sub_one_of_pos hL_pos]
      have hpow_le : L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ) ≤ L :=
        calc L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ) ≤ L ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hLL_pos.le hLL_le_L (by norm_num))
                (by positivity)
          _ = L ^ (1 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
          _ = L := Real.rpow_one L
      linarith [Real.log_le_log (by positivity) hpow_le]
    have hterm2 : (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * τ) ≤ 2 * LL := by
      rw [hBR32]
      calc (LL / L) * Real.log (4 * τ) ≤ (LL / L) * (2 * L) :=
            mul_le_mul_of_nonneg_left hlog4τ_le (by positivity)
        _ = 2 * LL := by field_simp [hL_pos.ne']
    dsimp only [M]
    rw [Real.log_mul (by positivity) hlog4τ_pos.ne',
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos h4τ_pos _).ne',
      Real.log_rpow h4τ_pos]
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  set T_term : ℝ := L ^ (2 / 3 : ℝ) * LL ^ (1 / 3 : ℝ) / c_r
  have hlogM_div : 40 * Real.log M / R ≤ 200 * T_term := by
    have hR_rew : R = c_r * LL ^ (2 / 3 : ℝ) / L ^ (2 / 3 : ℝ) := by
      dsimp only [R]; rw [Real.div_rpow hLL_pos.le hL_pos.le]; ring
    have hLL_div : LL / LL ^ (2 / 3 : ℝ) = LL ^ (1 / 3 : ℝ) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hLL_pos _).ne', ← Real.rpow_add hLL_pos]; norm_num
    calc 40 * Real.log M / R ≤ 40 * (5 * LL) / R :=
          div_le_div_of_nonneg_right (by linarith) hR_pos.le
      _ = 200 * (L ^ (2 / 3 : ℝ) * (LL / LL ^ (2 / 3 : ℝ)) / c_r) := by
          rw [hR_rew]
          have hL23 : L ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
          have hLL23 : LL ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hLL_pos _).ne'
          field_simp [hcr_pos.ne', hL23, hLL23]; ring
      _ = 200 * T_term := by rw [hLL_div]
  have h1_4η : 1 / (4 * η) = 500 * T_term := by
    dsimp only [η, c_η, T_term]
    have hL23 : L ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
    have hLL13 : LL ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hLL_pos _).ne'
    field_simp [hcr_pos.ne', hL23, hLL13]; ring
  have hT_nn : 0 ≤ T_term := by positivity
  have hkey : K₀ + 40 * Real.log M / R ≤ 1 / (4 * η) := by linarith
  exact zero_free_zeta_of_params hCR1 hτ16 rfl hR_pos hR_16 hη_pos hη_le_R8 hM_ge2 rfl
    (by dsimp only [K₀]; linarith) hkey hpole
    (fun t₀ ht₀_lo ht₀_hi ↦
      richert_ball_bound_zeta hB₂ hB_ge hCR_ge hH₁_nn hCR_small hτ16 rfl
        hR_pos hR_16 hη_pos hη_half ht₀_lo ht₀_hi hrich_ζ)
    h1mβ_le

/-- **Korobov--Vinogradov zero bound on all nontrivial zeros**: there exists a constant `c > 0`
such that every zero `ρ` of `riemannZeta` with `0 < ρ.re` satisfies
`ρ.re ≤ 1 - c * (Real.log τ) ^ (-(2 / 3 : ℝ)) * (Real.log (Real.log τ)) ^ (-(1 / 3 : ℝ))`
where `τ = |ρ.im| + 2`. -/
theorem exists_korobov_zero_free_zeros :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re →
      let τ : ℝ := |ρ.im| + 2
      ρ.re ≤ 1 - c * (Real.log τ) ^ (-(2 / 3 : ℝ)) *
        (Real.log (Real.log τ)) ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨c₁, hc₁_pos, τ₀, hτ₀_exp, hregion⟩ := exists_korobov_zero_free_region
  obtain ⟨c_v, α, hc_v_pos, hα_pos, _, hvino⟩ := exists_vinogradov_zero_free_region
  have hτ₀_gt1 : 1 < τ₀ := by
    have h1 : (1 : ℝ) < Real.exp (Real.exp 1) := Real.one_lt_exp_iff.mpr (Real.exp_pos 1)
    linarith
  have hlog_τ₀3_pos : 0 < Real.log (τ₀ + 3) := Real.log_pos (by linarith)
  set δ_box : ℝ := c_v / (Real.log (τ₀ + 3)) ^ α
  have hδ_pos : 0 < δ_box := div_pos hc_v_pos (Real.rpow_pos_of_pos hlog_τ₀3_pos α)
  refine ⟨min c₁ δ_box, lt_min hc₁_pos hδ_pos, fun ρ hζ hre ↦ ?_⟩
  dsimp only
  set τ : ℝ := |ρ.im| + 2
  have him_gt : (27 / 2 : ℝ) < |ρ.im| := abs_im_gt_of_riemannZeta_eq_zero hζ hre
  have hτ_exp : Real.exp (Real.exp 1) < τ := by
    have := exp_exp_one_lt
    dsimp only [τ]
    linarith
  have hL_gt : Real.exp 1 < Real.log τ := by
    calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
      _ < Real.log τ := Real.log_lt_log (Real.exp_pos _) hτ_exp
  have hL_pos : 0 < Real.log τ := lt_trans (Real.exp_pos 1) hL_gt
  have hLL_gt1 : (1 : ℝ) < Real.log (Real.log τ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (Real.log τ) := Real.log_lt_log (Real.exp_pos 1) hL_gt
  have hL_gt1 : (1 : ℝ) < Real.log τ := lt_trans (by linarith [Real.exp_one_gt_two]) hL_gt
  have hrew :
      min c₁ δ_box * (Real.log τ) ^ (-(2 / 3 : ℝ)) * (Real.log (Real.log τ)) ^ (-(1 / 3 : ℝ)) =
        min c₁ δ_box / ((Real.log τ) ^ (2 / 3 : ℝ) * (Real.log (Real.log τ)) ^ (1 / 3 : ℝ)) := by
    rw [Real.rpow_neg hL_pos.le, Real.rpow_neg (by linarith)]
    have h1 : (Real.log τ) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
    have h2 : (Real.log (Real.log τ)) ^ (1 / 3 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (by linarith) _).ne'
    field_simp [h1, h2]
  rw [hrew]
  by_contra hlt
  push Not at hlt
  by_cases hτ_ge : τ₀ ≤ τ
  · have hle_c₁ :
        min c₁ δ_box / ((Real.log τ) ^ (2 / 3 : ℝ) * (Real.log (Real.log τ)) ^ (1 / 3 : ℝ)) ≤
          c₁ / ((Real.log τ) ^ (2 / 3 : ℝ) * (Real.log (Real.log τ)) ^ (1 / 3 : ℝ)) :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
    exact hregion ρ hτ_ge (by linarith) hζ
  · push Not at hτ_ge
    have hdenom_ge1 :
        (1 : ℝ) ≤ (Real.log τ) ^ (2 / 3 : ℝ) * (Real.log (Real.log τ)) ^ (1 / 3 : ℝ) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hL_gt1.le (by norm_num))
        (Real.one_le_rpow hLL_gt1.le (by norm_num))
    have hmin_le_box :
        min c₁ δ_box / ((Real.log τ) ^ (2 / 3 : ℝ) * (Real.log (Real.log τ)) ^ (1 / 3 : ℝ)) ≤
          δ_box := by
      calc min c₁ δ_box / ((Real.log τ) ^ (2 / 3 : ℝ) * (Real.log (Real.log τ)) ^ (1 / 3 : ℝ))
          ≤ min c₁ δ_box / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hdenom_ge1
        _ = min c₁ δ_box := div_one _
        _ ≤ δ_box := min_le_right _ _
    have hlog_im_pos : 0 < Real.log (|ρ.im| + 3) :=
      Real.log_pos (by linarith [abs_nonneg ρ.im])
    have hlog_im_le : Real.log (|ρ.im| + 3) ≤ Real.log (τ₀ + 3) :=
      Real.log_le_log (by linarith [abs_nonneg ρ.im]) (by dsimp only [τ] at hτ_ge; linarith)
    have hbox_le_v : δ_box ≤ c_v / (Real.log (|ρ.im| + 3)) ^ α :=
      div_le_div_of_nonneg_left hc_v_pos.le (Real.rpow_pos_of_pos hlog_im_pos α)
        (Real.rpow_le_rpow hlog_im_pos.le hlog_im_le hα_pos.le)
    exact hvino ρ (by linarith) hζ

/-- **Unconditional Korobov--Vinogradov zero-free region on `0 < s.re`**: there exists a constant
`c > 0` such that for every `s : ℂ` with `0 < s.re`,
`1 - c / ((Real.log (max (|s.im| + 2) 16)) ^ (2 / 3 : ℝ) *`
`(Real.log (Real.log (max (|s.im| + 2) 16))) ^ (1 / 3 : ℝ)) ≤ s.re` implies `riemannZeta s ≠ 0`. -/
theorem exists_korobov_zero_free_of_pos_re :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 0 < s.re →
      1 - c / ((Real.log (max (|s.im| + 2) 16)) ^ (2 / 3 : ℝ) *
        (Real.log (Real.log (max (|s.im| + 2) 16))) ^ (1 / 3 : ℝ)) ≤ s.re →
      riemannZeta s ≠ 0 := by
  obtain ⟨c, hc_pos, hzeros⟩ := exists_korobov_zero_free_zeros
  refine ⟨c / 2, half_pos hc_pos, fun s hs_pos hre hζ ↦ ?_⟩
  set τ : ℝ := |s.im| + 2
  set τ' : ℝ := max τ 16
  have him_gt : (27 / 2 : ℝ) < |s.im| := abs_im_gt_of_riemannZeta_eq_zero hζ hs_pos
  have hτ_exp : Real.exp (Real.exp 1) < τ := by
    have := exp_exp_one_lt
    dsimp only [τ]
    linarith
  have hL_gt : Real.exp 1 < Real.log τ := by
    calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
      _ < Real.log τ := Real.log_lt_log (Real.exp_pos _) hτ_exp
  have hL_pos : 0 < Real.log τ := lt_trans (Real.exp_pos 1) hL_gt
  have hLL_gt1 : (1 : ℝ) < Real.log (Real.log τ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (Real.log τ) := Real.log_lt_log (Real.exp_pos 1) hL_gt
  have hLL_pos : 0 < Real.log (Real.log τ) := by linarith
  have hL_mono : Real.log τ ≤ Real.log τ' :=
    Real.log_le_log (lt_trans (Real.exp_pos _) hτ_exp) (le_max_left _ _)
  have hLL_mono : Real.log (Real.log τ) ≤ Real.log (Real.log τ') :=
    Real.log_le_log hL_pos hL_mono
  set D : ℝ := (Real.log τ) ^ (2 / 3 : ℝ) * (Real.log (Real.log τ)) ^ (1 / 3 : ℝ)
  set D' : ℝ := (Real.log τ') ^ (2 / 3 : ℝ) * (Real.log (Real.log τ')) ^ (1 / 3 : ℝ)
  have hD_pos : 0 < D :=
    mul_pos (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hLL_pos _)
  have hD_le : D ≤ D' :=
    mul_le_mul (Real.rpow_le_rpow hL_pos.le hL_mono (by norm_num))
      (Real.rpow_le_rpow hLL_pos.le hLL_mono (by norm_num))
      (Real.rpow_nonneg hLL_pos.le _) (Real.rpow_nonneg (by linarith) _)
  have hc_lt : (c / 2) / D' < c / D := by
    calc (c / 2) / D' < c / D' :=
          div_lt_div_of_pos_right (by linarith) (lt_of_lt_of_le hD_pos hD_le)
      _ ≤ c / D := div_le_div_of_nonneg_left hc_pos.le hD_pos hD_le
  have hzero_bd := hzeros s hζ hs_pos
  dsimp only at hzero_bd
  have hrew :
      c * (Real.log τ) ^ (-(2 / 3 : ℝ)) * (Real.log (Real.log τ)) ^ (-(1 / 3 : ℝ)) = c / D := by
    dsimp only [D]
    rw [Real.rpow_neg hL_pos.le, Real.rpow_neg hLL_pos.le]
    have h1 : (Real.log τ) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
    have h2 : (Real.log (Real.log τ)) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hLL_pos _).ne'
    field_simp [h1, h2]
  rw [hrew] at hzero_bd
  linarith

end RiemannZeta
