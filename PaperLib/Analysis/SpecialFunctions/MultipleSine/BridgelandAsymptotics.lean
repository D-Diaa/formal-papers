module

public import PaperLib.Analysis.SpecialFunctions.MultipleSine.Bridgeland
public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# All-Orders Asymptotics and Exponential Decay of the Bridgeland $G$-Function

Develops the genus-$g$ asymptotic expansion terms `MultipleSine.bridgelandTerm`, the all-orders
Poincaré asymptotic expansion of $\log G(z \mid \omega_1, \omega_2)$ as $\omega_1 / \omega_2 \to 0$
inside any strict right-half-plane sector, and uniform exponential decay as
$\mathrm{Im}(z) \to +\infty$ under standard Lean axioms.

## Main declarations

- `MultipleSine.bridgelandTerm`, `MultipleSine.bridgelandTerm_def`:
  genus-$g$ term in the asymptotic expansion of $\log G$
- `MultipleSine.bridgelandLogG_asymptotic_expansion`,
  `MultipleSine.bridgelandLogG_asymptotic_expansion_pos`:
  all-orders Poincaré asymptotic expansion of $\log G$ in powers of $\omega_1 / \omega_2$
- `MultipleSine.exists_exp_decay_bridgelandLogG_im`,
  `MultipleSine.tendsto_bridgelandLogG_atTop_im`:
  uniform exponential decay and vanishing of $\log G(x + i y \mid \omega_1, 1)$ as $y \to +\infty$
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped Interval Real

namespace MultipleSine

private lemma re_real_mul_complex (x : ℝ) (z : ℂ) : ((x : ℂ) * z).re = x * z.re := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma re_z_mul_exp_bridgelandTilt_pos {z ω₂ : ℂ} (hω₂ : ω₂ ≠ 0)
    (him : 0 < (z / ω₂).im) :
    0 < (z * Complex.exp ((bridgelandTilt z ω₂ : ℂ) * Complex.I)).re := by
  rw [re_z_mul_exp_bridgelandTilt hω₂ him]; exact half_pos (re_omega_mul_exp_bridgelandTilt hω₂)

private lemma re_z_mul_exp_bridgelandTilt_lt {z ω₂ : ℂ} (hω₂ : ω₂ ≠ 0)
    (him : 0 < (z / ω₂).im) :
    (z * Complex.exp ((bridgelandTilt z ω₂ : ℂ) * Complex.I)).re <
      (ω₂ * Complex.exp ((bridgelandTilt z ω₂ : ℂ) * Complex.I)).re := by
  rw [re_z_mul_exp_bridgelandTilt hω₂ him]
  linarith [re_omega_mul_exp_bridgelandTilt (z := z) hω₂]

/-! ### All-Orders Poincaré Asymptotic Expansion and Large-Im Decay -/

/-- The genus-`g` coefficient in the Poincaré asymptotic expansion of
`MultipleSine.bridgelandLogG z ω₁ ω₂` as `ω₁ / ω₂ → 0`. -/
@[expose] noncomputable def bridgelandTerm (z ω₁ ω₂ : ℂ) (g : ℕ) : ℂ :=
  if g = 0 then
    (2 * (Real.pi : ℂ) * ω₁ / ω₂) ^ (-2 : ℤ) *
      Complex.polylog 3 (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z / ω₂))
  else
    (2 * (Real.pi : ℂ) * ω₁ / ω₂) ^ (2 * (g : ℤ) - 2) *
      ((-1 : ℂ) ^ (g - 1) * algebraMap ℚ ℂ
        (_root_.bernoulli (2 * g) / ((2 * g : ℕ) * (2 * g - 2).factorial : ℚ))) *
      Complex.polylog ((3 - 2 * (g : ℤ) : ℤ) : ℂ)
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z / ω₂))

/-- Definitional unfolding of `MultipleSine.bridgelandTerm`. -/
theorem bridgelandTerm_def (z ω₁ ω₂ : ℂ) (g : ℕ) :
    bridgelandTerm z ω₁ ω₂ g =
      if g = 0 then
        (2 * (Real.pi : ℂ) * ω₁ / ω₂) ^ (-2 : ℤ) *
          Complex.polylog 3 (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z / ω₂))
      else
        (2 * (Real.pi : ℂ) * ω₁ / ω₂) ^ (2 * (g : ℤ) - 2) *
          ((-1 : ℂ) ^ (g - 1) * algebraMap ℚ ℂ
            (_root_.bernoulli (2 * g) / ((2 * g : ℕ) * (2 * g - 2).factorial : ℚ))) *
          Complex.polylog ((3 - 2 * (g : ℤ) : ℤ) : ℂ)
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z / ω₂)) := rfl

private noncomputable def cotCoeff (n : ℕ) : ℂ :=
  Bernoulli.multiBernoulli 2 n (1 : ℂ) ![1, 1] / (n.factorial : ℂ)

private lemma cotCoeff_zero : cotCoeff 0 = 1 := by
  simp [cotCoeff, Bernoulli.multiBernoulli_zero_deg]

private lemma cotCoeff_odd (g : ℕ) : cotCoeff (2 * g + 1) = 0 := by
  rw [cotCoeff, ← PowerSeries.coeff_multiBernoulliSeries,
    PowerSeries.multiBernoulliSeries_one_ones_eq, map_sub, PowerSeries.coeff_one,
    PowerSeries.coeff_mk, ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (fun h ↦ by simp at h), sub_self]

private lemma cotCoeff_even_pos {g : ℕ} (hg : 1 ≤ g) :
    cotCoeff (2 * g) =
      -algebraMap ℚ ℂ (_root_.bernoulli (2 * g) / ((2 * g : ℕ) * (2 * g - 2).factorial : ℚ)) := by
  rw [cotCoeff, ← PowerSeries.coeff_multiBernoulliSeries,
    PowerSeries.multiBernoulliSeries_one_ones_eq, map_sub, PowerSeries.coeff_one,
    PowerSeries.coeff_mk, ite_eq_right_iff.mpr (by omega), zero_sub]
  split_ifs with h
  · rfl
  · exfalso; exact h ⟨by omega, even_two_mul g⟩

private lemma bridgelandTerm_eq_cotCoeff {z ω₁ ω₂ : ℂ} {φ δ : ℝ} (g : ℕ)
    (hω₂ : ω₂ ≠ 0) (him : 0 < (z / ω₂).im)
    (hω₂_re : 0 < (ω₂ * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz0 : 0 < (z * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz1 : (z * Complex.exp ((φ : ℂ) * Complex.I)).re <
      (ω₂ * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hδ0 : 0 < δ) (hδ1 : δ < poleHeight ω₂ φ) :
    bridgelandTerm z ω₁ ω₂ g =
      -(cotCoeff (2 * g) * ω₁ ^ (2 * (g : ℤ) - 2) *
        shiftedLineIntegral (fun s ↦
          Complex.exp (z * s) / (Complex.exp (ω₂ * s) - 1) * s ^ (2 * (g : ℤ) - 3)) φ δ) := by
  rw [shiftedLineIntegral_rankOne_zpow g hω₂ him hω₂_re hz0 hz1 hδ0 hδ1, bridgelandTerm_def]
  have hmul : (2 * (Real.pi : ℂ) * Complex.I / ω₂) = (2 * (Real.pi : ℂ) / ω₂) * Complex.I := by
    ring
  have hmul2 : (2 * (Real.pi : ℂ) * ω₁ / ω₂) = ω₁ * (2 * (Real.pi : ℂ) / ω₂) := by ring
  rcases eq_or_ne g 0 with rfl | hg
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_zero, cotCoeff_zero, one_mul,
      Nat.cast_zero, mul_zero, zero_sub, show (3 - 0 : ℤ) = 3 by decide, Int.cast_ofNat,
      hmul, mul_zpow, hmul2, mul_zpow, show (Complex.I : ℂ) ^ (-2 : ℤ) = -1 by
        rw [show (-2 : ℤ) = -(2 : ℕ) by decide, zpow_neg, zpow_natCast, Complex.I_sq]; norm_num]
    ring
  · have hI : (Complex.I : ℂ) ^ (2 * (g : ℤ) - 2) = (-1 : ℂ) ^ (g - 1) := by
      rw [show (2 * (g : ℤ) - 2 : ℤ) = ((2 * (g - 1) : ℕ) : ℤ) by omega, zpow_natCast, pow_mul,
        Complex.I_sq]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hg), cotCoeff_even_pos (Nat.pos_of_ne_zero hg),
      hmul, mul_zpow, hmul2, mul_zpow, hI]
    ring

private lemma sum_range_two_mul_of_odd_zero {F : ℕ → ℂ} (hodd : ∀ k : ℕ, F (2 * k + 1) = 0) :
    ∀ N : ℕ, ∑ n ∈ Finset.range (2 * N), F n = ∑ g ∈ Finset.range N, F (2 * g) := by
  intro N; induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      hodd N, add_zero, ih, Finset.sum_range_succ]

private lemma bernoulli_two_rem_bound (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ u : ℂ, u ≠ 0 → ‖u‖ ≤ Real.pi →
      ‖u ^ 2 * Complex.exp u / (Complex.exp u - 1) ^ 2 -
        ∑ n ∈ Finset.range (2 * N), cotCoeff n * u ^ n‖ ≤ C * ‖u‖ ^ (2 * N) := by
  set R' : ℝ := 3 / 2 * Real.pi
  have hR'0 : 0 < R' := by dsimp only [R']; positivity
  obtain ⟨C₀, _, hC₀⟩ := Bernoulli.exists_norm_multiBernoulli_div_factorial_le 1 ![(1 : ℂ), 1] hR'0
    (fun i ↦ by fin_cases i <;> simp [R'] <;> linarith [Real.pi_pos])
  refine ⟨3 * C₀ / R' ^ (2 * N), by positivity, fun u hu0 hu_le ↦ ?_⟩
  have hsum := Bernoulli.hasSum_multiBernoulli_mul_pow_div_factorial_of_ne_zero (1 : ℂ)
    (ω := ![(1 : ℂ), 1]) (fun i ↦ by fin_cases i <;> exact one_ne_zero) hu0
    (fun i ↦ by fin_cases i <;> simp <;> linarith [Real.pi_pos])
  rw [one_mul, show (∏ i : Fin 2, (Complex.exp (![(1 : ℂ), 1] i * u) - 1)) =
    (Complex.exp u - 1) ^ 2 by rw [Fin.prod_univ_two]; simp [sq] ] at hsum
  have htail := ((hasSum_nat_add_iff' (2 * N)).mpr hsum).tsum_eq.symm
  have htail_eq : u ^ 2 * Complex.exp u / (Complex.exp u - 1) ^ 2 -
      ∑ n ∈ Finset.range (2 * N), cotCoeff n * u ^ n =
      ∑' m : ℕ, cotCoeff (m + 2 * N) * u ^ (m + 2 * N) := by
    rw [show (∑ n ∈ Finset.range (2 * N), cotCoeff n * u ^ n) = ∑ n ∈ Finset.range (2 * N),
      Bernoulli.multiBernoulli 2 n 1 ![1, 1] * u ^ n / (n.factorial : ℂ) from
      Finset.sum_congr rfl fun n _ ↦ by dsimp only [cotCoeff]; ring, htail]
    exact tsum_congr fun m ↦ by dsimp only [cotCoeff]; ring
  have hterm_le : ∀ m : ℕ, ‖cotCoeff (m + 2 * N) * u ^ (m + 2 * N)‖ ≤
      (C₀ / R' ^ (2 * N)) * ‖u‖ ^ (2 * N) * (2 / 3 : ℝ) ^ m := fun m ↦ by
    rw [norm_mul, norm_pow]
    have hrat : (‖u‖ / R') ^ m ≤ (2 / 3 : ℝ) ^ m := pow_le_pow_left₀ (by positivity)
      (by rw [div_le_iff₀ hR'0]; dsimp only [R']; linarith [Real.pi_pos]) m
    calc ‖cotCoeff (m + 2 * N)‖ * ‖u‖ ^ (m + 2 * N)
        ≤ (C₀ / R' ^ (m + 2 * N)) * ‖u‖ ^ (m + 2 * N) :=
          mul_le_mul_of_nonneg_right (hC₀ 1 (by simp) (m + 2 * N)) (by positivity)
      _ = (C₀ / R' ^ (2 * N)) * ‖u‖ ^ (2 * N) * (‖u‖ / R') ^ m := by
          rw [pow_add, pow_add, div_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrat (by positivity)
  have hgeom : HasSum (fun m : ℕ ↦ (C₀ / R' ^ (2 * N)) * ‖u‖ ^ (2 * N) * (2 / 3 : ℝ) ^ m)
      ((C₀ / R' ^ (2 * N)) * ‖u‖ ^ (2 * N) * (1 - 2 / 3 : ℝ)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsumm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom.summable
  rw [htail_eq]
  calc ‖∑' m : ℕ, cotCoeff (m + 2 * N) * u ^ (m + 2 * N)‖
      ≤ ∑' m : ℕ, ‖cotCoeff (m + 2 * N) * u ^ (m + 2 * N)‖ := norm_tsum_le_tsum_norm hsumm
    _ ≤ ∑' m : ℕ, (C₀ / R' ^ (2 * N)) * ‖u‖ ^ (2 * N) * (2 / 3 : ℝ) ^ m :=
        hsumm.tsum_le_tsum hterm_le hgeom.summable
    _ = 3 * C₀ / R' ^ (2 * N) * ‖u‖ ^ (2 * N) := by rw [hgeom.tsum_eq]; ring

private lemma norm_exp_sub_one_sq_eq (u : ℂ) :
    ‖Complex.exp u - 1‖ ^ 2 =
      (Real.exp u.re - 1) ^ 2 + 4 * Real.exp u.re * Real.sin (u.im / 2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.exp_re, Complex.exp_im, Complex.one_re, Complex.one_im, sub_zero]
  have hcos : Real.cos u.im = 1 - 2 * Real.sin (u.im / 2) ^ 2 := by
    have h := Real.cos_two_mul' (u.im / 2)
    rw [show 2 * (u.im / 2) = u.im by ring, Real.cos_sq' (u.im / 2)] at h; linarith
  calc (Real.exp u.re * Real.cos u.im - 1) * (Real.exp u.re * Real.cos u.im - 1) +
        Real.exp u.re * Real.sin u.im * (Real.exp u.re * Real.sin u.im)
      = Real.exp u.re ^ 2 * (Real.cos u.im ^ 2 + Real.sin u.im ^ 2) -
          2 * Real.exp u.re * Real.cos u.im + 1 := by ring
    _ = (Real.exp u.re - 1) ^ 2 + 4 * Real.exp u.re * Real.sin (u.im / 2) ^ 2 := by
          rw [Real.cos_sq_add_sin_sq, mul_one, hcos]; ring

private lemma norm_exp_mul_div_exp_sub_one_sq_le {φ δ₀ c₀ : ℝ}
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1) (hδ₀_pos : 0 < δ₀) :
    ∃ K > (0 : ℝ), ∀ ω₁ : ℂ, ω₁ ≠ 0 → ‖ω₁‖ ≤ Real.pi * c₀ / (2 * δ₀) →
      c₀ * ‖ω₁‖ ≤ (ω₁ * Complex.exp ((φ : ℂ) * Complex.I)).re → ∀ r : ℝ,
      ‖Complex.exp (ω₁ * (Complex.exp ((φ : ℂ) * Complex.I) *
          ((r : ℂ) + (δ₀ : ℂ) * Complex.I)))‖ /
        ‖Complex.exp (ω₁ * (Complex.exp ((φ : ℂ) * Complex.I) *
          ((r : ℂ) + (δ₀ : ℂ) * Complex.I))) - 1‖ ^ 2 ≤
        K * max 1 (‖ω₁‖ ^ (-2 : ℤ)) := by
  set c₁ : ℝ := Real.exp (-1) * min (c₀ * δ₀ / 2) (Real.exp (1 / 2 : ℝ) * δ₀ / Real.pi)
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  set e1 : ℝ := 1 - Real.exp (-1)
  have he1_pos : 0 < e1 := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  set K : ℝ := max (Real.exp (-1) / e1 ^ 2) (Real.exp 1 / c₁ ^ 2)
  refine ⟨K, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun ω₁ hω₁_ne hω₁_norm hω₁_re r ↦ ?_⟩
  set α : ℂ := ω₁ * Complex.exp ((φ : ℂ) * Complex.I)
  set u : ℂ := α * ((r : ℂ) + (δ₀ : ℂ) * Complex.I)
  rw [show ω₁ * (Complex.exp ((φ : ℂ) * Complex.I) * ((r : ℂ) + (δ₀ : ℂ) * Complex.I)) = u by
    dsimp only [u, α]; ring, Complex.norm_exp]
  have hα_norm : ‖α‖ = ‖ω₁‖ := by
    dsimp only [α]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  by_cases hge1 : 1 ≤ u.re
  · have hlow : e1 * Real.exp u.re ≤ ‖Complex.exp u - 1‖ := by
      have h1 := norm_sub_norm_le (Complex.exp u) 1; rw [Complex.norm_exp, norm_one] at h1
      have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith : -u.re ≤ -1))
        (Real.exp_pos u.re).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2; dsimp only [e1]; linarith
    have hsq : e1 ^ 2 * Real.exp u.re ^ 2 ≤ ‖Complex.exp u - 1‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hlow 2
    calc Real.exp u.re / ‖Complex.exp u - 1‖ ^ 2
        ≤ Real.exp u.re / (e1 ^ 2 * Real.exp u.re ^ 2) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hsq
      _ = Real.exp (-u.re) / e1 ^ 2 := by
          rw [Real.exp_neg, sq]; field_simp [(Real.exp_pos u.re).ne']
      _ ≤ Real.exp (-1) / e1 ^ 2 :=
          div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ ≤ K * max 1 (‖ω₁‖ ^ (-2 : ℤ)) :=
          (le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
  · by_cases hle_m1 : u.re ≤ -1
    · have hlow : e1 ≤ ‖Complex.exp u - 1‖ := by
        have h1 := norm_sub_norm_le (1 : ℂ) (Complex.exp u)
        rw [norm_sub_rev, Complex.norm_exp, norm_one] at h1
        have h2 := Real.exp_le_exp.mpr hle_m1; dsimp only [e1]; linarith
      calc Real.exp u.re / ‖Complex.exp u - 1‖ ^ 2
          ≤ Real.exp (-1) / e1 ^ 2 :=
            div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hle_m1) (by positivity)
              (pow_le_pow_left₀ he1_pos.le hlow 2)
        _ ≤ K * max 1 (‖ω₁‖ ^ (-2 : ℤ)) :=
            (le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
    · push Not at hge1 hle_m1
      have hω₁_pos : 0 < ‖ω₁‖ := norm_pos_iff.mpr hω₁_ne
      have hα_re_pos : 0 < α.re := lt_of_lt_of_le (mul_pos hc₀_pos hω₁_pos) hω₁_re
      have hden_lb : c₁ * ‖ω₁‖ ≤ ‖Complex.exp u - 1‖ := by
        by_cases hre_big : c₀ * ‖ω₁‖ * δ₀ / 2 ≤ |u.re|
        · have hexp_lb : Real.exp (-1) * |u.re| ≤ |Real.exp u.re - 1| := by
            rcases le_total 0 u.re with h0 | h0
            · rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp h0))]
              have h1 := Real.add_one_le_exp u.re
              have h2 : Real.exp (-1) ≤ (1 : ℝ) := Real.exp_le_one_iff.mpr (by norm_num)
              nlinarith
            · rw [abs_of_nonpos h0, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr h0)),
                show -(Real.exp u.re - 1) = Real.exp u.re * (Real.exp (-u.re) - 1) by
                  rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring]
              have h1 : -u.re ≤ Real.exp (-u.re) - 1 := by linarith [Real.add_one_le_exp (-u.re)]
              exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans'
                (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle_m1.le) (by linarith))
          have hnorm_lb := abs_norm_sub_norm_le (Complex.exp u) 1
          rw [Complex.norm_exp, norm_one] at hnorm_lb
          calc c₁ * ‖ω₁‖ ≤ (Real.exp (-1) * (c₀ * δ₀ / 2)) * ‖ω₁‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le) hω₁_pos.le
            _ ≤ Real.exp (-1) * |u.re| := by
                rw [show Real.exp (-1) * (c₀ * δ₀ / 2) * ‖ω₁‖ =
                  Real.exp (-1) * (c₀ * ‖ω₁‖ * δ₀ / 2) by ring]
                exact mul_le_mul_of_nonneg_left hre_big (Real.exp_pos _).le
            _ ≤ ‖Complex.exp u - 1‖ := hexp_lb.trans hnorm_lb
        · push Not at hre_big
          have hu_re_im : u.re = α.re * r - α.im * δ₀ ∧ u.im = α.im * r + α.re * δ₀ := by
            simp [u, Complex.mul_re, Complex.mul_im]; ring
          have him_eq : α.re * u.im - α.im * u.re = ‖ω₁‖ ^ 2 * δ₀ := by
            rw [hu_re_im.1, hu_re_im.2, ← hα_norm, ← Complex.normSq_eq_norm_sq,
              Complex.normSq_apply]; ring
          have him_sol : u.im = ‖ω₁‖ ^ 2 / α.re * δ₀ + (α.im / α.re) * u.re := by
            calc u.im = (α.re * u.im - α.im * u.re + α.im * u.re) / α.re := by
                  field_simp [hα_re_pos.ne']; ring
              _ = _ := by rw [him_eq]; ring
          have hslope : |α.im / α.re| ≤ 1 / c₀ := by
            rw [abs_div, abs_of_pos hα_re_pos, div_le_div_iff₀ hα_re_pos hc₀_pos]
            calc |α.im| * c₀ ≤ ‖α‖ * c₀ :=
                  mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm α) hc₀_pos.le
              _ = c₀ * ‖ω₁‖ := by rw [hα_norm, mul_comm]
              _ ≤ 1 * α.re := by rw [one_mul]; exact hω₁_re
          have hpert : |(α.im / α.re) * u.re| ≤ ‖ω₁‖ * δ₀ / 2 := by
            rw [abs_mul]
            calc |α.im / α.re| * |u.re| ≤ (1 / c₀) * (c₀ * ‖ω₁‖ * δ₀ / 2) :=
                  mul_le_mul hslope hre_big.le (abs_nonneg _) (by positivity)
              _ = ‖ω₁‖ * δ₀ / 2 := by field_simp [hc₀_pos.ne']
          have hlead_lb : ‖ω₁‖ * δ₀ ≤ ‖ω₁‖ ^ 2 / α.re * δ₀ := by
            have h1 : ‖ω₁‖ ≤ ‖ω₁‖ ^ 2 / α.re := by
              rw [le_div_iff₀ hα_re_pos, sq]
              exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm α).trans_eq hα_norm) hω₁_pos.le
            exact mul_le_mul_of_nonneg_right h1 hδ₀_pos.le
          have hωδ_le : ‖ω₁‖ * (2 * δ₀) ≤ Real.pi * c₀ := (le_div_iff₀ (by positivity)).mp hω₁_norm
          have hlead_ub : ‖ω₁‖ ^ 2 / α.re * δ₀ ≤ Real.pi / 2 := by
            have h1 : ‖ω₁‖ ^ 2 / α.re ≤ ‖ω₁‖ / c₀ := by
              rw [div_le_div_iff₀ hα_re_pos hc₀_pos, sq]; nlinarith [hω₁_re]
            have h2 : ‖ω₁‖ / c₀ * δ₀ ≤ Real.pi / 2 := by
              rw [div_mul_eq_mul_div, div_le_iff₀ hc₀_pos]; linarith
            exact (mul_le_mul_of_nonneg_right h1 hδ₀_pos.le).trans h2
          have huim_lb : ‖ω₁‖ * δ₀ / 2 ≤ u.im := by linarith [(neg_le_abs _).trans hpert]
          have huim_ub : u.im ≤ 3 * Real.pi / 4 := by
            have h1 := (le_abs_self ((α.im / α.re) * u.re)).trans hpert
            have h2 : Real.pi * c₀ / 2 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
            linarith
          have hsin_lb : ‖ω₁‖ * δ₀ / (2 * Real.pi) ≤ Real.sin (u.im / 2) := by
            have h1 := Real.mul_le_sin (by linarith [mul_pos hω₁_pos hδ₀_pos] : 0 ≤ u.im / 2)
              (by linarith [Real.pi_pos])
            have h2 : ‖ω₁‖ * δ₀ / (2 * Real.pi) ≤ 2 / Real.pi * (u.im / 2) := by
              rw [show 2 / Real.pi * (u.im / 2) = u.im / Real.pi by field_simp [Real.pi_ne_zero],
                show ‖ω₁‖ * δ₀ / (2 * Real.pi) = (‖ω₁‖ * δ₀ / 2) / Real.pi by ring]
              exact div_le_div_of_nonneg_right huim_lb Real.pi_pos.le
            exact h2.trans h1
          have hnorm_sq : (2 * Real.exp (-1 / 2 : ℝ) * (‖ω₁‖ * δ₀ / (2 * Real.pi))) ^ 2 ≤
              ‖Complex.exp u - 1‖ ^ 2 := by
            rw [norm_exp_sub_one_sq_eq, show (2 * Real.exp (-1 / 2 : ℝ) *
                (‖ω₁‖ * δ₀ / (2 * Real.pi))) ^ 2 =
                4 * Real.exp (-1) * (‖ω₁‖ * δ₀ / (2 * Real.pi)) ^ 2 by
              rw [mul_pow, mul_pow, show (Real.exp (-1 / 2 : ℝ)) ^ 2 = Real.exp (-1) by
                rw [sq, ← Real.exp_add]; norm_num]; ring]
            have h4 := mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle_m1.le)
              (by norm_num : (0 : ℝ) ≤ 4)) (pow_le_pow_left₀ (by positivity) hsin_lb 2)
              (by positivity) (by positivity)
            nlinarith [sq_nonneg (Real.exp u.re - 1)]
          have hsimpl : 2 * Real.exp (-1 / 2 : ℝ) * (‖ω₁‖ * δ₀ / (2 * Real.pi)) =
              (Real.exp (-1) * (Real.exp (1 / 2 : ℝ) * δ₀ / Real.pi)) * ‖ω₁‖ := by
            rw [show (-1 / 2 : ℝ) = -1 + 1 / 2 by norm_num, Real.exp_add]
            field_simp [Real.pi_ne_zero]
          calc c₁ * ‖ω₁‖ ≤ (Real.exp (-1) * (Real.exp (1 / 2 : ℝ) * δ₀ / Real.pi)) * ‖ω₁‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le) hω₁_pos.le
            _ ≤ ‖Complex.exp u - 1‖ := hsimpl ▸ le_of_sq_le_sq hnorm_sq (norm_nonneg _)
      have hsq : c₁ ^ 2 * ‖ω₁‖ ^ 2 ≤ ‖Complex.exp u - 1‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hden_lb 2
      calc Real.exp u.re / ‖Complex.exp u - 1‖ ^ 2
          ≤ Real.exp 1 / (c₁ ^ 2 * ‖ω₁‖ ^ 2) :=
            div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hge1.le) (by positivity) hsq
        _ = (Real.exp 1 / c₁ ^ 2) * ‖ω₁‖ ^ (-2 : ℤ) := by
            rw [show (-2 : ℤ) = -(2 : ℕ) by decide, zpow_neg, zpow_natCast]; ring
        _ ≤ K * max 1 (‖ω₁‖ ^ (-2 : ℤ)) :=
            mul_le_mul (le_max_right _ _) (le_max_right _ _) (by positivity) (by positivity)

private lemma exp_neg_div_le_pow {a : ℝ} (ha : 0 < a) (m : ℕ) {u : ℝ} (hu : 0 < u) :
    Real.exp (-a / u) ≤ (m.factorial : ℝ) / a ^ m * u ^ m := by
  have h1 := Real.pow_div_factorial_le_exp (a / u) (by positivity) m
  rw [show (-a / u : ℝ) = -(a / u) by ring, Real.exp_neg, inv_eq_one_div,
    div_le_iff₀ (Real.exp_pos _)]
  rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (m.factorial : ℝ))] at h1
  have h2 : a ^ m ≤ (m.factorial : ℝ) * Real.exp (a / u) * u ^ m := by
    rw [div_le_iff₀ (pow_pos hu m)] at h1; linarith
  rw [show (m.factorial : ℝ) / a ^ m * u ^ m * Real.exp (a / u) =
    (m.factorial : ℝ) * Real.exp (a / u) * u ^ m / a ^ m by ring, le_div_iff₀ (pow_pos ha m)]
  linarith

private lemma integrable_exp_neg_mul_abs_bridgeland {η : ℝ} (hη : 0 < η) :
    Integrable (fun x : ℝ ↦ Real.exp (-η * |x|)) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact ((integrableOn_exp_mul_Iic hη 0).congr_fun
    (fun x hx ↦ by rw [abs_of_nonpos hx]; ring_nf) measurableSet_Iic).union
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hη) 0).congr_fun
      (fun x hx ↦ by rw [abs_of_pos hx]) measurableSet_Ioi)

private lemma integrable_pow_mul_exp_neg_abs_bridgeland {η : ℝ} (hη : 0 < η) (m : ℕ) :
    Integrable (fun x : ℝ ↦ (|x| + 1) ^ m * Real.exp (-η * |x|)) volume := by
  set K : ℝ := ((m.factorial : ℝ) * (2 / η) ^ m) * Real.exp (η / 2)
  have hcont : Continuous (fun x : ℝ ↦ (|x| + 1) ^ m * Real.exp (-η * |x|)) := by fun_prop
  refine ((integrable_exp_neg_mul_abs_bridgeland (half_pos hη)).const_mul K).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have hpow := Real.pow_div_factorial_le_exp ((η / 2) * (|x| + 1)) (by positivity) m
  have hmul : ((η / 2) * (|x| + 1)) ^ m ≤ (m.factorial : ℝ) * Real.exp ((η / 2) * (|x| + 1)) :=
    ((div_le_iff₀ (by positivity : (0 : ℝ) < (m.factorial : ℝ))).mp hpow).trans_eq (mul_comm _ _)
  rw [mul_pow] at hmul
  have hinv : (2 / η) ^ m * (η / 2) ^ m = 1 := by
    rw [← mul_pow]; field_simp [hη.ne']; simp
  have hbd : (|x| + 1) ^ m ≤ (m.factorial : ℝ) * (2 / η) ^ m * Real.exp ((η / 2) * (|x| + 1)) := by
    calc (|x| + 1) ^ m = (2 / η) ^ m * ((η / 2) ^ m * (|x| + 1) ^ m) := by
          rw [← mul_assoc, hinv, one_mul]
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (2 / η) ^ m)]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (|x| + 1) ^ m * Real.exp (-η * |x|)
      ≤ ((m.factorial : ℝ) * (2 / η) ^ m * Real.exp ((η / 2) * (|x| + 1))) *
          Real.exp (-η * |x|) := mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le
    _ = K * Real.exp (-(η / 2) * |x|) := by
        dsimp only [K]; rw [mul_assoc _ _ (Real.exp (-η * |x|)), mul_assoc _ (Real.exp _),
          ← Real.exp_add, show η / 2 * (|x| + 1) + -η * |x| = η / 2 + -(η / 2) * |x| by ring,
          Real.exp_add]

private lemma norm_line_ge_delta (φ δ₀ r : ℝ) :
    δ₀ ≤ ‖Complex.exp ((φ : ℂ) * Complex.I) * ((r : ℂ) + (δ₀ : ℂ) * Complex.I)‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc δ₀ ≤ |δ₀| := le_abs_self _
    _ = |((r : ℂ) + (δ₀ : ℂ) * Complex.I).im| := by simp
    _ ≤ ‖(r : ℂ) + (δ₀ : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _

private lemma norm_line_le_mul {φ δ₀ : ℝ} (hδ₀ : 0 < δ₀) (r : ℝ) :
    ‖Complex.exp ((φ : ℂ) * Complex.I) * ((r : ℂ) + (δ₀ : ℂ) * Complex.I)‖ ≤
      max 1 δ₀ * (|r| + 1) := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h1 : ‖(r : ℂ) + (δ₀ : ℂ) * Complex.I‖ ≤ |r| + δ₀ := by
    simpa [Complex.norm_real, abs_of_pos hδ₀] using norm_add_le (r : ℂ) ((δ₀ : ℂ) * Complex.I)
  have h2 : |r| ≤ max 1 δ₀ * |r| := le_mul_of_one_le_left (abs_nonneg r) (le_max_left _ _)
  linarith [le_max_right (1 : ℝ) δ₀]

private lemma zpow_sub_three_le_line {φ δ₀ : ℝ} (hδ₀ : 0 < δ₀) (r : ℝ) (n N : ℕ)
    (hn : n ≤ 2 * N) :
    ‖(Complex.exp ((φ : ℂ) * Complex.I) * ((r : ℂ) + (δ₀ : ℂ) * Complex.I)) ^ ((n : ℤ) - 3)‖ ≤
      max ((max 1 δ₀) ^ (2 * N)) (δ₀⁻¹ ^ 3) * (|r| + 1) ^ (2 * N) := by
  set s := Complex.exp ((φ : ℂ) * Complex.I) * ((r : ℂ) + (δ₀ : ℂ) * Complex.I)
  have hs_ge := norm_line_ge_delta φ δ₀ r
  have hs_pos : 0 < ‖s‖ := lt_of_lt_of_le hδ₀ hs_ge
  have hs_le := norm_line_le_mul (φ := φ) hδ₀ r
  have hr1 : 1 ≤ (|r| + 1) ^ (2 * N) := one_le_pow₀ (by linarith [abs_nonneg r])
  have hm1 : 1 ≤ (max 1 δ₀) ^ (2 * N) := one_le_pow₀ (le_max_left _ _)
  rw [norm_zpow]
  rcases le_or_gt 3 n with hge | hlt
  · rw [show ((n : ℤ) - 3) = ((n - 3 : ℕ) : ℤ) by omega, zpow_natCast]
    have h1 := pow_le_pow_left₀ hs_pos.le hs_le (n - 3)
    have h2 : (max 1 δ₀ * (|r| + 1)) ^ (n - 3) ≤ (max 1 δ₀ * (|r| + 1)) ^ (2 * N) :=
      pow_le_pow_right₀ (by nlinarith [le_max_left (1 : ℝ) δ₀, abs_nonneg r]) (by omega)
    rw [mul_pow (max 1 δ₀) (|r| + 1) (2 * N)] at h2
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [show ((n : ℤ) - 3) = -((3 - n : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow]
    have h1 := pow_le_pow_left₀ (inv_nonneg.mpr hs_pos.le) (inv_anti₀ hδ₀ hs_ge) (3 - n)
    have h2 : δ₀⁻¹ ^ (3 - n) ≤ max ((max 1 δ₀) ^ (2 * N)) (δ₀⁻¹ ^ 3) := by
      rcases le_or_gt 1 (δ₀⁻¹) with hinv | hinv
      · exact (pow_le_pow_right₀ hinv (by omega)).trans (le_max_right _ _)
      · exact ((pow_le_one₀ (by positivity) hinv.le).trans hm1).trans (le_max_left _ _)
    exact (h1.trans h2).trans (le_mul_of_one_le_right (by positivity) hr1)

private lemma rankOne_kernel_exp_decay_bridgeland {z ω₂ : ℂ} (hω₂ : ω₂ ≠ 0)
    (him : 0 < (z / ω₂).im) :
    let φ := bridgelandTilt z ω₂
    let δ₀ := poleHeight ω₂ φ / 2
    let η₂ := (ω₂ * Complex.exp ((φ : ℂ) * Complex.I)).re / 2
    ∃ C_r1 > (0 : ℝ), ∀ r : ℝ,
      ‖Complex.exp (z * (Complex.exp ((φ : ℂ) * Complex.I) * ((r : ℂ) + (δ₀ : ℂ) * Complex.I))) /
          (Complex.exp (ω₂ * (Complex.exp ((φ : ℂ) * Complex.I) *
            ((r : ℂ) + (δ₀ : ℂ) * Complex.I))) - 1)‖ ≤
        C_r1 * Real.exp (-η₂ * |r|) := by
  intro φ δ₀ η₂
  have hω₂_re := re_omega_mul_exp_bridgelandTilt (z := z) hω₂
  have hδ₀_pos : 0 < δ₀ := half_pos (poleHeight_pos hω₂_re)
  have hδ₀_lt : δ₀ < poleHeight ω₂ φ := by dsimp only [δ₀]; linarith [poleHeight_pos hω₂_re]
  obtain ⟨c₂, hc₂_pos, hc₂_bd⟩ := exists_pos_lower_bound_exp_sub_one_compact (ω := ω₂)
    (S := {(φ, δ₀)}) isCompact_singleton (singleton_nonempty _)
    (fun p hp ↦ by rcases hp with rfl; exact hω₂_re)
    (fun p hp _ ↦ by
      rcases hp with rfl
      exact exp_mul_line_ne_one hω₂_re (by simpa using hδ₀_pos) (by simpa using hδ₀_lt))
  refine ⟨Real.exp (‖z‖ * |δ₀|) / c₂, div_pos (Real.exp_pos _) hc₂_pos, fun r ↦ ?_⟩
  set s := Complex.exp ((φ : ℂ) * Complex.I) * ((r : ℂ) + (δ₀ : ℂ) * Complex.I)
  have hlow := hc₂_bd (φ, δ₀) rfl r
  have hgap : (z * Complex.exp ((φ : ℂ) * Complex.I)).re = η₂ :=
    re_z_mul_exp_bridgelandTilt hω₂ him
  have hω_eq : (ω₂ * Complex.exp ((φ : ℂ) * Complex.I)).re = 2 * η₂ := by dsimp only [η₂]; ring
  have hnum_le : Real.exp (z * s).re ≤ Real.exp (‖z‖ * |δ₀|) * Real.exp (η₂ * r) := by
    have hre : (z * s).re = -((z * Complex.exp ((φ : ℂ) * Complex.I)).im * δ₀) + η₂ * r := by
      rw [← hgap]; dsimp only [s]; rw [← mul_assoc]; simp [Complex.mul_re]; ring
    rw [hre, Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    have h1 := neg_le_abs ((z * Complex.exp ((φ : ℂ) * Complex.I)).im * δ₀)
    rw [abs_mul] at h1
    have h2 : |(z * Complex.exp ((φ : ℂ) * Complex.I)).im| * |δ₀| ≤ ‖z‖ * |δ₀| :=
      mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm _).trans_eq
        (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])) (abs_nonneg _)
    exact h1.trans h2
  have hexp_ratio : Real.exp (η₂ * r) / max 1 (Real.exp (2 * η₂ * r)) ≤ Real.exp (-η₂ * |r|) := by
    rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
    by_cases hr : 0 ≤ r
    · calc Real.exp (η₂ * r) = Real.exp (-η₂ * r) * Real.exp (2 * η₂ * r) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-η₂ * |r|) * max 1 (Real.exp (2 * η₂ * r)) := by
            rw [abs_of_nonneg hr]
            exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le
    · push Not at hr
      calc Real.exp (η₂ * r) = Real.exp (-η₂ * |r|) * 1 := by
            rw [abs_of_neg hr, mul_one]; congr 1; ring
        _ ≤ Real.exp (-η₂ * |r|) * max 1 (Real.exp (2 * η₂ * r)) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le
  rw [norm_div, Complex.norm_exp]; rw [hω_eq] at hlow
  calc Real.exp (z * s).re / ‖Complex.exp (ω₂ * s) - 1‖
      ≤ (Real.exp (‖z‖ * |δ₀|) * Real.exp (η₂ * r)) / (c₂ * max 1 (Real.exp (2 * η₂ * r))) :=
        div_le_div₀ (by positivity) hnum_le
          (mul_pos hc₂_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) hlow
    _ = (Real.exp (‖z‖ * |δ₀|) / c₂) * (Real.exp (η₂ * r) / max 1 (Real.exp (2 * η₂ * r))) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp_ratio (by positivity)

/-- All-orders Poincaré asymptotic expansion of `MultipleSine.bridgelandLogG z ω₁ ω₂` as
`ω₁ → 0` inside any sector `c₀ * ‖ω₁‖ ≤ (ω₁ * exp (bridgelandTilt z ω₂ * I)).re`:
for every `N : ℕ`, the remainder after `N` terms is `O(‖ω₁‖ ^ (2 * N - 2))`. -/
theorem bridgelandLogG_asymptotic_expansion {z ω₂ : ℂ} (hω₂ : ω₂ ≠ 0) (him : 0 < (z / ω₂).im)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (N : ℕ) :
    ∃ C > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ ω₁ : ℂ, ω₁ ≠ 0 → ‖ω₁‖ ≤ ρ →
      c₀ * ‖ω₁‖ ≤ (ω₁ * Complex.exp ((bridgelandTilt z ω₂ : ℂ) * Complex.I)).re →
      ‖bridgelandLogG z ω₁ ω₂ - ∑ g ∈ Finset.range N, bridgelandTerm z ω₁ ω₂ g‖ ≤
        C * ‖ω₁‖ ^ (2 * (N : ℤ) - 2) := by
  set φ := bridgelandTilt z ω₂
  have hω₂_re := re_omega_mul_exp_bridgelandTilt (z := z) hω₂
  have hz0_re := re_z_mul_exp_bridgelandTilt_pos hω₂ him
  have hz1_re := re_z_mul_exp_bridgelandTilt_lt hω₂ him
  set H₂ := poleHeight ω₂ φ
  have hH₂_pos := poleHeight_pos hω₂_re
  set δ₀ := H₂ / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hH₂_pos
  have hδ₀_lt : δ₀ < H₂ := by dsimp only [δ₀]; linarith
  set c₀' := min c₀ 1
  have hc₀'_pos : 0 < c₀' := lt_min hc₀ zero_lt_one
  set ρ := min 1 (Real.pi * c₀' / (2 * δ₀))
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (by positivity)
  set η₂ := (ω₂ * Complex.exp ((φ : ℂ) * Complex.I)).re / 2
  have hη₂_pos : 0 < η₂ := half_pos hω₂_re
  obtain ⟨C_r1, hCr1_pos, hrank1_bd⟩ := rankOne_kernel_exp_decay_bridgeland hω₂ him
  obtain ⟨C_B, hCB_pos, hCB⟩ := bernoulli_two_rem_bound N
  obtain ⟨K_fac, hKfac_pos, hKfac⟩ :=
    norm_exp_mul_div_exp_sub_one_sq_le (φ := φ) hc₀'_pos (min_le_right _ _) hδ₀_pos
  set S_bd := max (max 1 δ₀ ^ (2 * N)) (δ₀⁻¹ ^ 3)
  have hS_bd_pos : 0 < S_bd := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set C_in := C_r1 * C_B * S_bd
  set C_exp := ((2 * N).factorial : ℝ) / (η₂ * Real.pi / 4) ^ (2 * N)
  set C_sum := ∑ n ∈ Finset.range (2 * N), ‖cotCoeff n‖
  set C_out := (K_fac * δ₀⁻¹ * C_r1 + C_sum * C_r1 * S_bd) * C_exp
  set I_maj := ∫ r : ℝ, (|r| + 1) ^ (2 * N) * Real.exp (-(η₂ / 2) * |r|)
  have hImaj_int := integrable_pow_mul_exp_neg_abs_bridgeland (half_pos hη₂_pos) (2 * N)
  have hImaj_nn : 0 ≤ I_maj :=
    integral_nonneg fun r ↦ mul_nonneg (by positivity) (Real.exp_pos _).le
  set C := max C_in C_out * I_maj + 1
  refine ⟨C, by positivity, ρ, hρ_pos, fun ω₁ hω₁_ne hω₁_norm hω₁_re ↦ ?_⟩
  have hω₁_pos := norm_pos_iff.mpr hω₁_ne
  have hω₁_le1 : ‖ω₁‖ ≤ 1 := hω₁_norm.trans (min_le_left _ _)
  have hω₁_le_pi : ‖ω₁‖ ≤ Real.pi * c₀' / (2 * δ₀) := hω₁_norm.trans (min_le_right _ _)
  have hω₁_re' : c₀' * ‖ω₁‖ ≤ (ω₁ * Complex.exp ((φ : ℂ) * Complex.I)).re :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hω₁_pos.le).trans hω₁_re
  have hH₂_le_H₁ : H₂ ≤ poleHeight ω₁ φ := by
    rw [poleHeight_def]
    have h1 := mul_le_mul_of_nonneg_left hω₁_re' (by positivity : 0 ≤ 2 * Real.pi)
    have h2 : 2 * Real.pi * c₀' / ‖ω₁‖ ≤
        2 * Real.pi * (ω₁ * Complex.exp ((φ : ℂ) * Complex.I)).re / ‖ω₁‖ ^ 2 := by
      rw [div_le_div_iff₀ hω₁_pos (sq_pos_of_pos hω₁_pos), sq]; nlinarith
    have h3 : H₂ ≤ 2 * Real.pi * c₀' / ‖ω₁‖ := by
      rw [le_div_iff₀ hω₁_pos, show H₂ = 2 * δ₀ by dsimp only [δ₀]; ring]
      have h4 := (le_div_iff₀ (by positivity : 0 < 2 * δ₀)).mp hω₁_le_pi
      nlinarith [Real.pi_pos]
    exact h3.trans h2
  have hδ_eq : bridgelandHeight ω₁ ω₂ φ = δ₀ := by
    rw [bridgelandHeight_def, min_eq_right hH₂_le_H₁]
  have hω₁_re_pos : 0 < (ω₁ * Complex.exp ((φ : ℂ) * Complex.I)).re :=
    lt_of_lt_of_le (mul_pos hc₀ hω₁_pos) hω₁_re
  have hterm_eq : ∑ g ∈ Finset.range N, bridgelandTerm z ω₁ ω₂ g =
      -∑ n ∈ Finset.range (2 * N), cotCoeff n * ω₁ ^ ((n : ℤ) - 2) *
        shiftedLineIntegral (fun s ↦ Complex.exp (z * s) / (Complex.exp (ω₂ * s) - 1) *
          s ^ ((n : ℤ) - 3)) φ δ₀ := by
    rw [Finset.sum_congr rfl fun g _ ↦ bridgelandTerm_eq_cotCoeff g hω₂ him hω₂_re hz0_re hz1_re
      hδ₀_pos hδ₀_lt, Finset.sum_neg_distrib]
    congr 1
    refine (sum_range_two_mul_of_odd_zero (F := fun n ↦ cotCoeff n * ω₁ ^ ((n : ℤ) - 2) *
      shiftedLineIntegral (fun s ↦ Complex.exp (z * s) / (Complex.exp (ω₂ * s) - 1) *
        s ^ ((n : ℤ) - 3)) φ δ₀)
      (fun k ↦ by rw [cotCoeff_odd k, zero_mul, zero_mul]) N).symm.trans ?_
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  let s_fn : ℝ → ℂ := fun r ↦ Complex.exp ((φ : ℂ) * Complex.I) * ((r : ℂ) + (δ₀ : ℂ) * Complex.I)
  let f_n : ℕ → ℝ → ℂ := fun n r ↦
    cotCoeff n * ω₁ ^ ((n : ℤ) - 2) *
      (Complex.exp (z * s_fn r) / (Complex.exp (ω₂ * s_fn r) - 1) * s_fn r ^ ((n : ℤ) - 3)) *
      Complex.exp ((φ : ℂ) * Complex.I)
  have hs_ne : ∀ r : ℝ, s_fn r ≠ 0 := fun r ↦ mul_ne_zero (Complex.exp_ne_zero _) fun h0 ↦ by
    have him0 := congrArg Complex.im h0; simp at him0; linarith
  have hω_vec : ∀ j : Fin 3, 0 < (![ω₁, ω₁, ω₂] j * Complex.exp ((φ : ℂ) * Complex.I)).re :=
    fun j ↦ by fin_cases j <;> assumption
  have hδ_vec : ∀ j : Fin 3, δ₀ < poleHeight (![ω₁, ω₁, ω₂] j) φ := fun j ↦ by
    fin_cases j
    · exact lt_of_lt_of_le hδ₀_lt hH₂_le_H₁
    · exact lt_of_lt_of_le hδ₀_lt hH₂_le_H₁
    · exact hδ₀_lt
  have hG_int : Integrable (fun r : ℝ ↦
      multiSineKernel (z + ω₁) ![ω₁, ω₁, ω₂] (s_fn r) * Complex.exp ((φ : ℂ) * Complex.I))
      volume :=
    (integrable_multiSineKernel_line hω_vec
      (by rw [add_mul, Complex.add_re]; exact add_pos hz0_re hω₁_re_pos)
      (by
        rw [Fin.sum_univ_three, add_mul, Complex.add_re]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        linarith)
      hδ₀_pos hδ_vec).mul_const _
  have hf_n_int : ∀ n ∈ Finset.range (2 * N), Integrable (f_n n) volume := fun n hn ↦ by
    have hcont : Continuous (f_n n) := continuous_iff_continuousAt.mpr fun r ↦ by
      have hs_c : Continuous s_fn := by dsimp only [s_fn]; fun_prop
      have hden_ne := exp_mul_line_ne_one hω₂_re (w := (r : ℂ) + (δ₀ : ℂ) * Complex.I)
        (by simpa using hδ₀_pos) (by simpa using hδ₀_lt)
      dsimp only [f_n]
      exact (continuousAt_const.mul (((Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul hs_c.continuousAt)).div
          ((Complex.continuous_exp.continuousAt.comp
            (continuousAt_const.mul hs_c.continuousAt)).sub continuousAt_const) hden_ne).mul
        (hs_c.continuousAt.zpow₀ ((n : ℤ) - 3) (Or.inl (hs_ne r))))).mul continuousAt_const
    refine (hImaj_int.const_mul (‖cotCoeff n‖ * ‖ω₁‖ ^ ((n : ℤ) - 2) * C_r1 * S_bd)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only [f_n]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, norm_mul,
      norm_mul, norm_zpow]
    have hexp_le : Real.exp (-η₂ * |r|) ≤ Real.exp (-(η₂ / 2) * |r|) :=
      Real.exp_le_exp.mpr (by nlinarith [abs_nonneg r])
    have h1 := (hrank1_bd r).trans (mul_le_mul_of_nonneg_left hexp_le hCr1_pos.le)
    have h2 := zpow_sub_three_le_line (φ := φ) hδ₀_pos r n N (Finset.mem_range.mp hn).le
    calc ‖cotCoeff n‖ * ‖ω₁‖ ^ ((n : ℤ) - 2) *
          (‖Complex.exp (z * s_fn r) / (Complex.exp (ω₂ * s_fn r) - 1)‖ *
            ‖s_fn r ^ ((n : ℤ) - 3)‖)
        ≤ ‖cotCoeff n‖ * ‖ω₁‖ ^ ((n : ℤ) - 2) *
          ((C_r1 * Real.exp (-(η₂ / 2) * |r|)) * (S_bd * (|r| + 1) ^ (2 * N))) := by gcongr
      _ = _ := by ring
  have hsum_int : (∑ n ∈ Finset.range (2 * N), cotCoeff n * ω₁ ^ ((n : ℤ) - 2) *
        shiftedLineIntegral (fun s ↦ Complex.exp (z * s) / (Complex.exp (ω₂ * s) - 1) *
          s ^ ((n : ℤ) - 3)) φ δ₀) =
      ∫ r : ℝ, ∑ n ∈ Finset.range (2 * N), f_n n r := by
    rw [integral_finsetSum _ hf_n_int]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← shiftedLineIntegral_smul, shiftedLineIntegral_def]
  have hdiff_eq : bridgelandLogG z ω₁ ω₂ - ∑ g ∈ Finset.range N, bridgelandTerm z ω₁ ω₂ g =
      -∫ r : ℝ, (multiSineKernel (z + ω₁) ![ω₁, ω₁, ω₂] (s_fn r) *
        Complex.exp ((φ : ℂ) * Complex.I) - ∑ n ∈ Finset.range (2 * N), f_n n r) := by
    rw [bridgelandLogG_def, hδ_eq, hterm_eq, sub_neg_eq_add, neg_add_eq_sub, hsum_int,
      shiftedLineIntegral_def, integral_sub hG_int (integrable_finsetSum _ hf_n_int), neg_sub]
  have hpt_bd : ∀ r : ℝ, ‖multiSineKernel (z + ω₁) ![ω₁, ω₁, ω₂] (s_fn r) *
        Complex.exp ((φ : ℂ) * Complex.I) - ∑ n ∈ Finset.range (2 * N), f_n n r‖ ≤
      max C_in C_out * ‖ω₁‖ ^ (2 * (N : ℤ) - 2) *
        ((|r| + 1) ^ (2 * N) * Real.exp (-(η₂ / 2) * |r|)) := fun r ↦ by
    set s := s_fn r
    set u := ω₁ * s
    have hsr_ne := hs_ne r
    have hu_ne : u ≠ 0 := mul_ne_zero hω₁_ne hsr_ne
    have hw2 : ω₁ ^ 2 * ω₁ ^ (-2 : ℤ) = 1 := by
      rw [← zpow_natCast ω₁ 2, ← zpow_add₀ hω₁_ne]; simp
    have hs3 : s ^ 2 * s ^ (-3 : ℤ) = s⁻¹ := by
      rw [← zpow_natCast s 2, ← zpow_add₀ hsr_ne,
        show ((2 : ℕ) : ℤ) + -3 = -1 by decide, zpow_neg_one]
    have hker_eq : multiSineKernel (z + ω₁) ![ω₁, ω₁, ω₂] s =
        (Complex.exp (z * s) / (Complex.exp (ω₂ * s) - 1)) *
          (u ^ 2 * Complex.exp u / (Complex.exp u - 1) ^ 2) * ω₁ ^ (-2 : ℤ) * s ^ (-3 : ℤ) := by
      rw [multiSineKernel_def, Fin.prod_univ_three]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, add_mul, Complex.exp_add]
      have hfac : u ^ 2 * ω₁ ^ (-2 : ℤ) * s ^ (-3 : ℤ) = s⁻¹ := by
        dsimp only [u]; rw [mul_pow]
        calc ω₁ ^ 2 * s ^ 2 * ω₁ ^ (-2 : ℤ) * s ^ (-3 : ℤ)
            = (ω₁ ^ 2 * ω₁ ^ (-2 : ℤ)) * (s ^ 2 * s ^ (-3 : ℤ)) := by ring
          _ = 1 * s⁻¹ := by rw [hw2, hs3]
          _ = s⁻¹ := one_mul _
      rw [show (Complex.exp (z * s) / (Complex.exp (ω₂ * s) - 1)) *
            (u ^ 2 * Complex.exp u / (Complex.exp u - 1) ^ 2) * ω₁ ^ (-2 : ℤ) * s ^ (-3 : ℤ) =
          Complex.exp (z * s) * Complex.exp u * (Complex.exp u - 1)⁻¹ * (Complex.exp u - 1)⁻¹ *
            (Complex.exp (ω₂ * s) - 1)⁻¹ * (u ^ 2 * ω₁ ^ (-2 : ℤ) * s ^ (-3 : ℤ)) by
          simp only [div_eq_mul_inv, sq, mul_inv]; ring, hfac]
      dsimp only [u]; simp only [div_eq_mul_inv, mul_inv]; ring
    have hfn_eq : ∀ n : ℕ, f_n n r =
        (Complex.exp (z * s) / (Complex.exp (ω₂ * s) - 1)) * (cotCoeff n * u ^ n) *
          ω₁ ^ (-2 : ℤ) * s ^ (-3 : ℤ) * Complex.exp ((φ : ℂ) * Complex.I) := fun n ↦ by
      dsimp only [f_n, u]
      have hωn : ω₁ ^ n * ω₁ ^ (-2 : ℤ) = ω₁ ^ ((n : ℤ) - 2) := by
        rw [← zpow_natCast ω₁ n, ← zpow_add₀ hω₁_ne, sub_eq_add_neg]
      have hsn : s ^ n * s ^ (-3 : ℤ) = s ^ ((n : ℤ) - 3) := by
        rw [← zpow_natCast s n, ← zpow_add₀ hsr_ne, sub_eq_add_neg]
      rw [show s_fn r = s from rfl, mul_pow ω₁ s n, ← hωn, ← hsn]; ring
    have hrank1 := hrank1_bd r
    have hexp_half : Real.exp (-η₂ * |r|) ≤ Real.exp (-(η₂ / 2) * |r|) :=
      Real.exp_le_exp.mpr (by nlinarith [abs_nonneg r])
    have hω_zpow : ‖ω₁ ^ (-2 : ℤ)‖ * ‖ω₁‖ ^ (2 * N) = ‖ω₁‖ ^ (2 * (N : ℤ) - 2) := by
      rw [norm_zpow, ← zpow_natCast ‖ω₁‖ (2 * N), ← zpow_add₀ hω₁_pos.ne',
        show (-2 : ℤ) + ((2 * N : ℕ) : ℤ) = 2 * (N : ℤ) - 2 by omega]
    by_cases hu_le : ‖u‖ ≤ Real.pi
    · have hsum_fn : ∑ n ∈ Finset.range (2 * N), f_n n r =
          (Complex.exp (z * s) / (Complex.exp (ω₂ * s) - 1)) *
            (∑ n ∈ Finset.range (2 * N), cotCoeff n * u ^ n) *
            ω₁ ^ (-2 : ℤ) * s ^ (-3 : ℤ) * Complex.exp ((φ : ℂ) * Complex.I) := by
        symm; simp_rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun n _ ↦ (hfn_eq n).symm
      rw [show multiSineKernel (z + ω₁) ![ω₁, ω₁, ω₂] s * Complex.exp ((φ : ℂ) * Complex.I) -
            ∑ n ∈ Finset.range (2 * N), f_n n r =
          (Complex.exp (z * s) / (Complex.exp (ω₂ * s) - 1)) *
            (u ^ 2 * Complex.exp u / (Complex.exp u - 1) ^ 2 -
              ∑ n ∈ Finset.range (2 * N), cotCoeff n * u ^ n) *
            ω₁ ^ (-2 : ℤ) * s ^ (-3 : ℤ) * Complex.exp ((φ : ℂ) * Complex.I) by
          rw [hker_eq, hsum_fn]; ring,
        norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, norm_mul, norm_mul]
      have hrem := (hCB u hu_ne hu_le).trans_eq
        (by rw [show u = ω₁ * s from rfl, norm_mul, mul_pow])
      have hs_comb : ‖s‖ ^ (2 * N) * ‖s ^ (-3 : ℤ)‖ = ‖s ^ (2 * (N : ℤ) - 3)‖ := by
        rw [norm_zpow, norm_zpow, ← zpow_natCast ‖s‖ (2 * N),
          ← zpow_add₀ (norm_pos_iff.mpr hsr_ne).ne',
          show ((2 * N : ℕ) : ℤ) + -3 = 2 * (N : ℤ) - 3 by omega]
      have h1 := hrank1.trans (mul_le_mul_of_nonneg_left hexp_half hCr1_pos.le)
      have hs_le : ‖s ^ (2 * (N : ℤ) - 3)‖ ≤ S_bd * (|r| + 1) ^ (2 * N) := by
        have h2 := zpow_sub_three_le_line (φ := φ) hδ₀_pos r (2 * N) N le_rfl
        push_cast at h2; exact h2
      calc ‖Complex.exp (z * s) / (Complex.exp (ω₂ * s) - 1)‖ *
            ‖u ^ 2 * Complex.exp u / (Complex.exp u - 1) ^ 2 -
              ∑ n ∈ Finset.range (2 * N), cotCoeff n * u ^ n‖ *
            ‖ω₁ ^ (-2 : ℤ)‖ * ‖s ^ (-3 : ℤ)‖
          ≤ (C_r1 * Real.exp (-(η₂ / 2) * |r|)) * (C_B * (‖ω₁‖ ^ (2 * N) * ‖s‖ ^ (2 * N))) *
              ‖ω₁ ^ (-2 : ℤ)‖ * ‖s ^ (-3 : ℤ)‖ := by gcongr
        _ = C_r1 * C_B * (‖ω₁ ^ (-2 : ℤ)‖ * ‖ω₁‖ ^ (2 * N)) *
              (‖s‖ ^ (2 * N) * ‖s ^ (-3 : ℤ)‖) * Real.exp (-(η₂ / 2) * |r|) := by ring
        _ = C_r1 * C_B * ‖ω₁‖ ^ (2 * (N : ℤ) - 2) * ‖s ^ (2 * (N : ℤ) - 3)‖ *
              Real.exp (-(η₂ / 2) * |r|) := by rw [hω_zpow, hs_comb]
        _ ≤ C_in * ‖ω₁‖ ^ (2 * (N : ℤ) - 2) *
              ((|r| + 1) ^ (2 * N) * Real.exp (-(η₂ / 2) * |r|)) := by
            dsimp only [C_in]; calc _ ≤ C_r1 * C_B * ‖ω₁‖ ^ (2 * (N : ℤ) - 2) *
                  (S_bd * (|r| + 1) ^ (2 * N)) * Real.exp (-(η₂ / 2) * |r|) := by gcongr
              _ = _ := by ring
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · push Not at hu_le
      have hr_lb : Real.pi / 2 < ‖ω₁‖ * |r| := by
        have hs_add : ‖s‖ ≤ |r| + δ₀ := by
          dsimp only [s, s_fn]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          simpa [Complex.norm_real, abs_of_pos hδ₀_pos] using
            norm_add_le (r : ℂ) ((δ₀ : ℂ) * Complex.I)
        have h1 : Real.pi < ‖ω₁‖ * (|r| + δ₀) :=
          hu_le.trans_le ((norm_mul ω₁ s).le.trans (mul_le_mul_of_nonneg_left hs_add hω₁_pos.le))
        have h2 : ‖ω₁‖ * (2 * δ₀) ≤ Real.pi * c₀' := (le_div_iff₀ (by positivity)).mp hω₁_le_pi
        nlinarith [Real.pi_pos, min_le_right c₀ 1]
      have hexp_full : Real.exp (-η₂ * |r|) ≤
          C_exp * ‖ω₁‖ ^ (2 * N) * Real.exp (-(η₂ / 2) * |r|) := by
        have hexp_tail : Real.exp (-(η₂ / 2) * |r|) ≤ C_exp * ‖ω₁‖ ^ (2 * N) :=
          (Real.exp_le_exp.mpr (by rw [le_div_iff₀ hω₁_pos]; nlinarith)).trans
            (exp_neg_div_le_pow (a := η₂ * Real.pi / 4) (by positivity) (2 * N) hω₁_pos)
        rw [show -η₂ * |r| = -(η₂ / 2) * |r| + -(η₂ / 2) * |r| by ring, Real.exp_add]
        exact mul_le_mul_of_nonneg_right hexp_tail (Real.exp_pos _).le
      have hω_max : max 1 (‖ω₁‖ ^ (-2 : ℤ)) = ‖ω₁‖ ^ (-2 : ℤ) := by
        refine max_eq_right ?_
        rw [show (-2 : ℤ) = -(2 : ℕ) by decide, zpow_neg, zpow_natCast, ← inv_pow]
        exact one_le_pow₀ ((one_le_inv₀ hω₁_pos).mpr hω₁_le1)
      have hterm0 : ‖multiSineKernel (z + ω₁) ![ω₁, ω₁, ω₂] s *
            Complex.exp ((φ : ℂ) * Complex.I)‖ ≤
          (K_fac * δ₀⁻¹ * C_r1 * C_exp) * ‖ω₁‖ ^ (2 * (N : ℤ) - 2) *
            ((|r| + 1) ^ (2 * N) * Real.exp (-(η₂ / 2) * |r|)) := by
        have hpiece : multiSineKernel (z + ω₁) ![ω₁, ω₁, ω₂] s =
            (Complex.exp (z * s) / (Complex.exp (ω₂ * s) - 1)) *
              (Complex.exp u / (Complex.exp u - 1) ^ 2) * s⁻¹ := by
          rw [hker_eq, mul_pow ω₁ s 2]
          linear_combination (Complex.exp (z * s) / (Complex.exp (ω₂ * s) - 1) *
            (Complex.exp u / (Complex.exp u - 1) ^ 2) * s ^ 2 * s ^ (-3 : ℤ)) * hw2 +
            (Complex.exp (z * s) / (Complex.exp (ω₂ * s) - 1) *
              (Complex.exp u / (Complex.exp u - 1) ^ 2)) * hs3
        rw [hpiece]
        simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, norm_pow, norm_inv]
        have hK := hKfac ω₁ hω₁_ne hω₁_le_pi hω₁_re' r; rw [hω_max] at hK
        have hr1 : (1 : ℝ) ≤ (|r| + 1) ^ (2 * N) := one_le_pow₀ (by linarith [abs_nonneg r])
        have h1 := hrank1.trans (mul_le_mul_of_nonneg_left hexp_full hCr1_pos.le)
        have h2 := inv_anti₀ hδ₀_pos (norm_line_ge_delta φ δ₀ r)
        rw [norm_div] at h1
        calc ‖Complex.exp (z * s)‖ / ‖Complex.exp (ω₂ * s) - 1‖ *
              (‖Complex.exp u‖ / ‖Complex.exp u - 1‖ ^ 2) * ‖s‖⁻¹
            ≤ (C_r1 * (C_exp * ‖ω₁‖ ^ (2 * N) * Real.exp (-(η₂ / 2) * |r|))) *
                (K_fac * ‖ω₁‖ ^ (-2 : ℤ)) * δ₀⁻¹ := by gcongr
          _ = (K_fac * δ₀⁻¹ * C_r1 * C_exp) * (‖ω₁ ^ (-2 : ℤ)‖ * ‖ω₁‖ ^ (2 * N)) *
                (1 * Real.exp (-(η₂ / 2) * |r|)) := by rw [norm_zpow]; ring
          _ ≤ _ := by rw [hω_zpow]; gcongr
      have hterm_sum : ‖∑ n ∈ Finset.range (2 * N), f_n n r‖ ≤
          (C_sum * C_r1 * S_bd * C_exp) * ‖ω₁‖ ^ (2 * (N : ℤ) - 2) *
            ((|r| + 1) ^ (2 * N) * Real.exp (-(η₂ / 2) * |r|)) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ n ∈ Finset.range (2 * N), ‖f_n n r‖
            ≤ ∑ n ∈ Finset.range (2 * N),
                ‖cotCoeff n‖ * (C_r1 * S_bd * C_exp * ‖ω₁‖ ^ (2 * (N : ℤ) - 2) *
                  ((|r| + 1) ^ (2 * N) * Real.exp (-(η₂ / 2) * |r|))) := by
              refine Finset.sum_le_sum fun n hn ↦ ?_
              dsimp only [f_n]
              rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, norm_mul, norm_mul,
                norm_zpow]
              have hω_le : ‖ω₁‖ ^ ((n : ℤ) - 2) ≤ ‖ω₁‖ ^ (-2 : ℤ) :=
                zpow_le_zpow_right_of_le_one₀ hω₁_pos hω₁_le1 (by omega)
              have h1 := hrank1.trans (mul_le_mul_of_nonneg_left hexp_full hCr1_pos.le)
              have h2 := zpow_sub_three_le_line (φ := φ) hδ₀_pos r n N (Finset.mem_range.mp hn).le
              calc ‖cotCoeff n‖ * ‖ω₁‖ ^ ((n : ℤ) - 2) *
                    (‖Complex.exp (z * s) / (Complex.exp (ω₂ * s) - 1)‖ * ‖s ^ ((n : ℤ) - 3)‖)
                  ≤ ‖cotCoeff n‖ * ‖ω₁‖ ^ (-2 : ℤ) *
                      ((C_r1 * (C_exp * ‖ω₁‖ ^ (2 * N) * Real.exp (-(η₂ / 2) * |r|))) *
                        (S_bd * (|r| + 1) ^ (2 * N))) := by gcongr
                _ = ‖cotCoeff n‖ * (C_r1 * S_bd * C_exp * (‖ω₁ ^ (-2 : ℤ)‖ * ‖ω₁‖ ^ (2 * N)) *
                      ((|r| + 1) ^ (2 * N) * Real.exp (-(η₂ / 2) * |r|))) := by
                    rw [norm_zpow]; ring
                _ = _ := by rw [hω_zpow]
          _ = _ := by rw [← Finset.sum_mul]; dsimp only [C_sum]; ring
      calc ‖multiSineKernel (z + ω₁) ![ω₁, ω₁, ω₂] s * Complex.exp ((φ : ℂ) * Complex.I) -
              ∑ n ∈ Finset.range (2 * N), f_n n r‖
          ≤ ‖multiSineKernel (z + ω₁) ![ω₁, ω₁, ω₂] s * Complex.exp ((φ : ℂ) * Complex.I)‖ +
              ‖∑ n ∈ Finset.range (2 * N), f_n n r‖ := norm_sub_le _ _
        _ ≤ C_out * ‖ω₁‖ ^ (2 * (N : ℤ) - 2) *
              ((|r| + 1) ^ (2 * N) * Real.exp (-(η₂ / 2) * |r|)) := by
            dsimp only [C_out]; linarith
        _ ≤ _ := by gcongr; exact le_max_right _ _
  rw [hdiff_eq, norm_neg]
  have hnorm_int := (norm_integral_le_integral_norm _).trans (integral_mono
    ((hG_int.sub (integrable_finsetSum _ hf_n_int)).norm)
    (hImaj_int.const_mul (max C_in C_out * ‖ω₁‖ ^ (2 * (N : ℤ) - 2))) hpt_bd)
  rw [integral_const_mul] at hnorm_int
  exact hnorm_int.trans (by dsimp only [C]; nlinarith [zpow_nonneg hω₁_pos.le (2 * (N : ℤ) - 2)])

/-- Specialized all-orders Poincaré asymptotic expansion of
`MultipleSine.bridgelandLogG z ω₁ 1` for real positive `ω₁ → 0⁺` and `0 < z.im`. -/
theorem bridgelandLogG_asymptotic_expansion_pos {z : ℂ} (hz : 0 < z.im) (N : ℕ) :
    ∃ C > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ ω₁ : ℝ, 0 < ω₁ → ω₁ ≤ ρ →
      ‖bridgelandLogG z (ω₁ : ℂ) 1 - ∑ g ∈ Finset.range N, bridgelandTerm z (ω₁ : ℂ) 1 g‖ ≤
        C * ω₁ ^ (2 * (N : ℤ) - 2) := by
  set c₀ := Real.cos (canonicalTilt z 1)
  obtain ⟨C, hC, ρ, hρ, hbd⟩ := bridgelandLogG_asymptotic_expansion (z := z) (ω₂ := 1) one_ne_zero
    (by simpa using hz) (cos_canonicalTilt_pos z 1) N
  refine ⟨C, hC, ρ, hρ, fun ω₁ hω₁_pos hω₁_le ↦ ?_⟩
  have hnorm : ‖(ω₁ : ℂ)‖ = ω₁ := Complex.norm_of_nonneg hω₁_pos.le
  have hre : c₀ * ‖(ω₁ : ℂ)‖ ≤
      ((ω₁ : ℂ) * Complex.exp ((bridgelandTilt z 1 : ℂ) * Complex.I)).re := by
    rw [hnorm, bridgelandTilt_one, re_real_mul_complex,
      show (Complex.exp ((canonicalTilt z 1 : ℂ) * Complex.I)).re = c₀ by simp [c₀], mul_comm]
  simpa [hnorm, abs_of_pos hω₁_pos] using hbd (ω₁ : ℂ) (Complex.ofReal_ne_zero.mpr hω₁_pos.ne')
    (by rwa [hnorm]) hre

/-- Uniform exponential decay of `MultipleSine.bridgelandLogG (x + y * I) ω₁ 1` as
`y → +∞` for fixed `x : ℝ` and positive real `ω₁ : ℝ`. -/
theorem exists_exp_decay_bridgelandLogG_im (x : ℝ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) :
    ∃ C > (0 : ℝ), ∃ η > (0 : ℝ), ∀ y : ℝ, 1 ≤ y →
      ‖bridgelandLogG ((x : ℂ) + (y : ℂ) * Complex.I) (ω₁ : ℂ) 1‖ ≤ C * Real.exp (-η * y) := by
  set φ₀ := Real.arctan |x - 1 / 2|
  have hφ₀_nn : 0 ≤ φ₀ := Real.arctan_nonneg.mpr (abs_nonneg _)
  have hφ₀_lt : φ₀ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hcos₀_pos : 0 < Real.cos φ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ₀_lt⟩
  set h_fac := Real.pi * min ω₁⁻¹ 1
  have hh_pos : 0 < h_fac := mul_pos Real.pi_pos (lt_min (inv_pos.mpr hω₁) zero_lt_one)
  set S : Set (ℝ × ℝ) := (fun ψ : ℝ ↦ (ψ, h_fac * Real.cos ψ)) '' Icc (-φ₀) φ₀
  have hcos_ge : ∀ ψ ∈ Icc (-φ₀) φ₀, Real.cos φ₀ ≤ Real.cos ψ := fun ψ hψ ↦ by
    rcases le_total 0 ψ with h0 | h0
    · exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [hψ.2, hφ₀_lt]) hψ.2
    · rw [← Real.cos_neg ψ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.mpr h0)
        (by linarith [hψ.1, hφ₀_lt]) (by linarith [hψ.1])
  have hS_re1 : ∀ p ∈ S, 0 < ((ω₁ : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I)).re := by
    rintro p ⟨ψ, hψ, rfl⟩; dsimp only
    rw [re_real_mul_complex, show (Complex.exp ((ψ : ℂ) * Complex.I)).re = Real.cos ψ by simp]
    exact mul_pos hω₁ (lt_of_lt_of_le hcos₀_pos (hcos_ge ψ hψ))
  have hS_re2 : ∀ p ∈ S, 0 < ((1 : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I)).re := by
    rintro p ⟨ψ, hψ, rfl⟩; dsimp only
    rw [one_mul, show (Complex.exp ((ψ : ℂ) * Complex.I)).re = Real.cos ψ by simp]
    exact lt_of_lt_of_le hcos₀_pos (hcos_ge ψ hψ)
  have hS_y0 : ∀ p ∈ S, 0 < p.2 := by
    rintro p ⟨ψ, hψ, rfl⟩; dsimp only
    exact mul_pos hh_pos (lt_of_lt_of_le hcos₀_pos (hcos_ge ψ hψ))
  have hS_y1_1 : ∀ p ∈ S, p.2 < poleHeight (ω₁ : ℂ) p.1 := by
    rintro p ⟨ψ, hψ, rfl⟩; dsimp only
    have hcos_pos := lt_of_lt_of_le hcos₀_pos (hcos_ge ψ hψ)
    rw [poleHeight_def, re_real_mul_complex,
      show (Complex.exp ((ψ : ℂ) * Complex.I)).re = Real.cos ψ by simp,
      Complex.norm_of_nonneg hω₁.le, sq]
    have h1 : h_fac * Real.cos ψ ≤ Real.pi * ω₁⁻¹ * Real.cos ψ := by
      dsimp only [h_fac]; gcongr; exact min_le_left _ _
    have h2 : 2 * Real.pi * (ω₁ * Real.cos ψ) / (ω₁ * ω₁) = 2 * (Real.pi * ω₁⁻¹ * Real.cos ψ) := by
      field_simp [hω₁.ne']
    rw [h2]; linarith [show 0 < Real.pi * ω₁⁻¹ * Real.cos ψ by positivity]
  have hS_y1_2 : ∀ p ∈ S, p.2 < poleHeight (1 : ℂ) p.1 := by
    rintro p ⟨ψ, hψ, rfl⟩; dsimp only
    have hcos_pos := lt_of_lt_of_le hcos₀_pos (hcos_ge ψ hψ)
    rw [poleHeight_def, one_mul, show (Complex.exp ((ψ : ℂ) * Complex.I)).re = Real.cos ψ by simp,
      norm_one, one_pow, div_one]
    have h1 : h_fac * Real.cos ψ ≤ Real.pi * Real.cos ψ := by
      calc h_fac * Real.cos ψ ≤ (Real.pi * 1) * Real.cos ψ := by
            dsimp only [h_fac]; gcongr; exact min_le_right _ _
        _ = Real.pi * Real.cos ψ := by ring
    linarith [show 0 < Real.pi * Real.cos ψ by positivity]
  obtain ⟨c₁, hc₁_pos, hc₁_bd⟩ := exists_pos_lower_bound_exp_sub_one_compact
    (isCompact_Icc.image (by fun_prop)) ⟨(0, h_fac * Real.cos 0), 0, ⟨by linarith, hφ₀_nn⟩, rfl⟩
    hS_re1 fun p hp _ ↦ exp_mul_line_ne_one (hS_re1 p hp) (by simpa using hS_y0 p hp)
      (by simpa using hS_y1_1 p hp)
  obtain ⟨c₂, hc₂_pos, hc₂_bd⟩ := exists_pos_lower_bound_exp_sub_one_compact
    (isCompact_Icc.image (by fun_prop)) ⟨(0, h_fac * Real.cos 0), 0, ⟨by linarith, hφ₀_nn⟩, rfl⟩
    hS_re2 fun p hp _ ↦ exp_mul_line_ne_one (hS_re2 p hp) (by simpa using hS_y0 p hp)
      (by simpa using hS_y1_2 p hp)
  set η_y := h_fac * Real.cos φ₀ ^ 2
  set η_r := (ω₁ + 1 / 2) * Real.cos φ₀
  set δ_min := h_fac * Real.cos φ₀
  set C₀ := Real.exp ((|x| + ω₁) * h_fac) / (c₁ ^ 2 * c₂ * δ_min)
  set I_r := ∫ r : ℝ, Real.exp (-η_r * |r|)
  have hIr_int := integrable_exp_neg_mul_abs_bridgeland (show 0 < η_r by positivity)
  have hIr_nn : 0 ≤ I_r := integral_nonneg fun r ↦ (Real.exp_pos _).le
  refine ⟨C₀ * I_r + 1, by positivity, η_y, by positivity, fun y hy1 ↦ ?_⟩
  have hy_pos : 0 < y := by linarith
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  set φ := bridgelandTilt z 1
  set δ := bridgelandHeight (ω₁ : ℂ) 1 φ
  have hz_im : 0 < (z / 1).im := by simp [z, hy_pos]
  have hφ_mem : φ ∈ Icc (-φ₀) φ₀ := by
    rw [show φ = Real.arctan ((x - 1 / 2) / y) by
      rw [show φ = bridgelandTilt z 1 from rfl, bridgelandTilt_one, canonicalTilt_def]; simp [z] ]
    have habs : |(x - 1 / 2) / y| ≤ |x - 1 / 2| := by
      rw [abs_div, abs_of_pos hy_pos]; exact div_le_self (abs_nonneg _) hy1
    rw [abs_le] at habs
    exact ⟨(Real.arctan_neg |x - 1 / 2|).symm ▸ Real.arctan_mono habs.1, Real.arctan_mono habs.2⟩
  have hcos_φ := hcos_ge φ hφ_mem
  have hδ_eq : δ = h_fac * Real.cos φ := by
    have hcos_φ_pos : 0 < Real.cos φ := lt_of_lt_of_le hcos₀_pos hcos_φ
    rw [show δ = bridgelandHeight (ω₁ : ℂ) 1 φ from rfl, bridgelandHeight_def, poleHeight_def,
      poleHeight_def, re_real_mul_complex, one_mul,
      show (Complex.exp ((φ : ℂ) * Complex.I)).re = Real.cos φ by simp,
      Complex.norm_of_nonneg hω₁.le, norm_one, one_pow, div_one, sq,
      show 2 * Real.pi * (ω₁ * Real.cos φ) / (ω₁ * ω₁) = (2 * Real.pi * Real.cos φ) * ω₁⁻¹ by
        field_simp [hω₁.ne'],
      show min ((2 * Real.pi * Real.cos φ) * ω₁⁻¹) (2 * Real.pi * Real.cos φ) =
        min ((2 * Real.pi * Real.cos φ) * ω₁⁻¹) ((2 * Real.pi * Real.cos φ) * 1) by simp,
      ← mul_min_of_nonneg _ _ (by positivity)]
    dsimp only [h_fac]; ring
  have hp_mem : (φ, δ) ∈ S := ⟨φ, hφ_mem, by simp [hδ_eq]⟩
  have hpt : ∀ r : ℝ,
      ‖multiSineKernel (z + (ω₁ : ℂ)) ![(ω₁ : ℂ), (ω₁ : ℂ), 1]
          (Complex.exp ((φ : ℂ) * Complex.I) * ((r : ℂ) + (δ : ℂ) * Complex.I)) *
          Complex.exp ((φ : ℂ) * Complex.I)‖ ≤
        (C₀ * Real.exp (-η_y * y)) * Real.exp (-η_r * |r|) := fun r ↦ by
    set s := Complex.exp ((φ : ℂ) * Complex.I) * ((r : ℂ) + (δ : ℂ) * Complex.I)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, multiSineKernel_def, Fin.prod_univ_three,
      norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_exp]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have hs_ge : δ_min ≤ ‖s‖ :=
      (mul_le_mul_of_nonneg_left hcos_φ hh_pos.le).trans (hδ_eq ▸ norm_line_ge_delta φ δ r)
    have hlow1 := hc₁_bd (φ, δ) hp_mem r
    have hlow2 := hc₂_bd (φ, δ) hp_mem r
    have hre_1 : ((ω₁ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)).re = ω₁ * Real.cos φ := by
      rw [re_real_mul_complex]; simp
    have hre_2 : ((1 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)).re = Real.cos φ := by
      rw [one_mul]; simp
    rw [hre_1] at hlow1; rw [hre_2] at hlow2
    have hnum_le : Real.exp ((z + (ω₁ : ℂ)) * s).re ≤
        Real.exp ((|x| + ω₁) * h_fac) * Real.exp (-η_y * y) *
          Real.exp ((ω₁ + 1 / 2) * Real.cos φ * r) := by
      have hz_re : (z * Complex.exp ((φ : ℂ) * Complex.I)).re = Real.cos φ / 2 := by
        simpa [φ, one_mul] using re_z_mul_exp_bridgelandTilt (z := z) (ω₂ := 1) one_ne_zero hz_im
      have hexp_split : ((z + (ω₁ : ℂ)) * s).re =
          (-((x + ω₁) * Real.sin φ * δ) + -(y * Real.cos φ * δ)) +
            (ω₁ + 1 / 2) * Real.cos φ * r := by
        have hre_tot : ((z + (ω₁ : ℂ)) * Complex.exp ((φ : ℂ) * Complex.I)).re =
            (ω₁ + 1 / 2) * Real.cos φ := by rw [add_mul, Complex.add_re, hz_re, hre_1]; ring
        have him_tot : ((z + (ω₁ : ℂ)) * Complex.exp ((φ : ℂ) * Complex.I)).im =
            (x + ω₁) * Real.sin φ + y * Real.cos φ := by
          dsimp only [z]; simp [Complex.mul_im, Complex.exp_re, Complex.exp_im]
        have hs_re : ((z + (ω₁ : ℂ)) * s).re =
            ((z + (ω₁ : ℂ)) * Complex.exp ((φ : ℂ) * Complex.I)).re * r -
            ((z + (ω₁ : ℂ)) * Complex.exp ((φ : ℂ) * Complex.I)).im * δ := by
          dsimp only [s]; rw [← mul_assoc]; simp [Complex.mul_re]
        rw [hs_re, hre_tot, him_tot]; ring
      have hconst_bd : -((x + ω₁) * Real.sin φ * δ) ≤ (|x| + ω₁) * h_fac := by
        have h2 : |x + ω₁| ≤ |x| + ω₁ := (abs_add_le x ω₁).trans_eq (by rw [abs_of_pos hω₁])
        have h4 : |δ| ≤ h_fac := by
          rw [hδ_eq, abs_of_pos (mul_pos hh_pos (lt_of_lt_of_le hcos₀_pos hcos_φ))]
          exact mul_le_of_le_one_right hh_pos.le (Real.cos_le_one φ)
        calc -((x + ω₁) * Real.sin φ * δ) ≤ |(x + ω₁) * Real.sin φ * δ| := neg_le_abs _
          _ = |x + ω₁| * |Real.sin φ| * |δ| := by rw [abs_mul, abs_mul]
          _ ≤ (|x| + ω₁) * 1 * h_fac := by gcongr; exact Real.abs_sin_le_one φ
          _ = _ := by ring
      have hy_bd : -(y * Real.cos φ * δ) ≤ -η_y * y := by
        rw [hδ_eq]
        have hsq := pow_le_pow_left₀ hcos₀_pos.le hcos_φ 2
        dsimp only [η_y]; nlinarith [mul_le_mul_of_nonneg_left hsq hh_pos.le]
      rw [hexp_split, Real.exp_add, Real.exp_add]; gcongr
    have hden_ge : c₁ ^ 2 * c₂ * δ_min *
          (max 1 (Real.exp ((ω₁ * Real.cos φ) * r)) ^ 2 * max 1 (Real.exp (Real.cos φ * r))) ≤
        ‖Complex.exp ((ω₁ : ℂ) * s) - 1‖ * ‖Complex.exp ((ω₁ : ℂ) * s) - 1‖ *
          ‖Complex.exp (1 * s) - 1‖ * ‖s‖ := by
      have hsq1 : c₁ ^ 2 * max 1 (Real.exp ((ω₁ * Real.cos φ) * r)) ^ 2 ≤
          ‖Complex.exp ((ω₁ : ℂ) * s) - 1‖ * ‖Complex.exp ((ω₁ : ℂ) * s) - 1‖ := by
        rw [← sq, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hlow1 2
      calc c₁ ^ 2 * c₂ * δ_min *
            (max 1 (Real.exp ((ω₁ * Real.cos φ) * r)) ^ 2 * max 1 (Real.exp (Real.cos φ * r)))
          = ((c₁ ^ 2 * max 1 (Real.exp ((ω₁ * Real.cos φ) * r)) ^ 2) *
              (c₂ * max 1 (Real.exp (Real.cos φ * r)))) * δ_min := by ring
        _ ≤ _ := by gcongr
    have hratio : Real.exp ((ω₁ + 1 / 2) * Real.cos φ * r) /
          (max 1 (Real.exp ((ω₁ * Real.cos φ) * r)) ^ 2 * max 1 (Real.exp (Real.cos φ * r))) ≤
        Real.exp (-η_r * |r|) := by
      have hm1_pos : 0 < max 1 (Real.exp ((ω₁ * Real.cos φ) * r)) :=
        lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hm2_pos : 0 < max 1 (Real.exp (Real.cos φ * r)) :=
        lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hm1_pos) hm2_pos)]
      by_cases hr0 : 0 ≤ r
      · have h1 : Real.exp (2 * ω₁ * Real.cos φ * r) ≤
            max 1 (Real.exp ((ω₁ * Real.cos φ) * r)) ^ 2 := by
          rw [show 2 * ω₁ * Real.cos φ * r = ((ω₁ * Real.cos φ) * r) + ((ω₁ * Real.cos φ) * r) by
            ring, Real.exp_add, ← sq]
          exact pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) 2
        have h3 : Real.exp ((2 * ω₁ + 1) * Real.cos φ * r) ≤
            max 1 (Real.exp ((ω₁ * Real.cos φ) * r)) ^ 2 * max 1 (Real.exp (Real.cos φ * r)) := by
          rw [show (2 * ω₁ + 1) * Real.cos φ * r = 2 * ω₁ * Real.cos φ * r + Real.cos φ * r by
            ring, Real.exp_add]
          exact mul_le_mul h1 (le_max_right _ _) (Real.exp_pos _).le (by positivity)
        have h4 : -((ω₁ + 1 / 2) * Real.cos φ * r) ≤ -η_r * |r| := by
          rw [abs_of_nonneg hr0]; dsimp only [η_r]
          nlinarith [mul_le_mul_of_nonneg_left hcos_φ (by linarith : 0 ≤ ω₁ + 1 / 2)]
        calc Real.exp ((ω₁ + 1 / 2) * Real.cos φ * r)
            = Real.exp (-((ω₁ + 1 / 2) * Real.cos φ * r)) *
                Real.exp ((2 * ω₁ + 1) * Real.cos φ * r) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ _ := by gcongr
      · push Not at hr0
        have h1 : (1 : ℝ) ≤ max 1 (Real.exp ((ω₁ * Real.cos φ) * r)) ^ 2 *
            max 1 (Real.exp (Real.cos φ * r)) :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_left _ _)) (le_max_left _ _)
        have h2 : (ω₁ + 1 / 2) * Real.cos φ * r ≤ -η_r * |r| := by
          rw [abs_of_neg hr0]; dsimp only [η_r]
          have hsub := mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (by linarith : 0 ≤ ω₁ + 1 / 2) (sub_nonneg.mpr hcos_φ)) hr0.le
          linarith
        calc Real.exp ((ω₁ + 1 / 2) * Real.cos φ * r) ≤ Real.exp (-η_r * |r|) * 1 := by
              rw [mul_one]; exact Real.exp_le_exp.mpr h2
          _ ≤ _ := by gcongr
    calc Real.exp ((z + (ω₁ : ℂ)) * s).re /
          (‖Complex.exp ((ω₁ : ℂ) * s) - 1‖ * ‖Complex.exp ((ω₁ : ℂ) * s) - 1‖ *
            ‖Complex.exp (1 * s) - 1‖ * ‖s‖)
        ≤ (Real.exp ((|x| + ω₁) * h_fac) * Real.exp (-η_y * y) *
              Real.exp ((ω₁ + 1 / 2) * Real.cos φ * r)) /
            (c₁ ^ 2 * c₂ * δ_min * (max 1 (Real.exp ((ω₁ * Real.cos φ) * r)) ^ 2 *
              max 1 (Real.exp (Real.cos φ * r)))) := by gcongr
      _ = (C₀ * Real.exp (-η_y * y)) * (Real.exp ((ω₁ + 1 / 2) * Real.cos φ * r) /
            (max 1 (Real.exp ((ω₁ * Real.cos φ) * r)) ^ 2 *
              max 1 (Real.exp (Real.cos φ * r)))) := by dsimp only [C₀]; ring
      _ ≤ _ := by gcongr
  have hint := (integrable_multiSineKernel_line (z := z + (ω₁ : ℂ)) (ω := ![(ω₁ : ℂ), (ω₁ : ℂ), 1])
    (φ := φ) (δ := δ)
    (fun j ↦ by
      fin_cases j
      · exact hS_re1 (φ, δ) hp_mem
      · exact hS_re1 (φ, δ) hp_mem
      · exact hS_re2 (φ, δ) hp_mem)
    (by rw [add_mul, Complex.add_re]
        exact add_pos (re_z_mul_exp_bridgelandTilt_pos one_ne_zero hz_im) (hS_re1 (φ, δ) hp_mem))
    (by rw [Fin.sum_univ_three, add_mul, Complex.add_re]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        linarith [re_z_mul_exp_bridgelandTilt_lt one_ne_zero hz_im, hS_re1 (φ, δ) hp_mem])
    (hS_y0 (φ, δ) hp_mem)
    (fun j ↦ by
      fin_cases j
      · exact hS_y1_1 (φ, δ) hp_mem
      · exact hS_y1_1 (φ, δ) hp_mem
      · exact hS_y1_2 (φ, δ) hp_mem)).mul_const
    (Complex.exp ((φ : ℂ) * Complex.I))
  rw [bridgelandLogG_def, norm_neg, shiftedLineIntegral_def]
  have hnorm_le := (norm_integral_le_integral_norm _).trans
    (integral_mono hint.norm (hIr_int.const_mul (C₀ * Real.exp (-η_y * y))) hpt)
  rw [integral_const_mul] at hnorm_le
  exact hnorm_le.trans (by nlinarith [Real.exp_pos (-η_y * y)])

/-- For fixed `x : ℝ` and `ω₁ : ℝ` (`0 < ω₁`), `MultipleSine.bridgelandLogG (x + y * I) ω₁ 1`
converges exponentially to `0` as `y → +∞`. -/
theorem tendsto_bridgelandLogG_atTop_im (x : ℝ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) :
    Tendsto (fun y : ℝ ↦ bridgelandLogG ((x : ℂ) + (y : ℂ) * Complex.I) (ω₁ : ℂ) 1)
      atTop (𝓝 0) := by
  obtain ⟨C, _, η, hη, hbd⟩ := exists_exp_decay_bridgelandLogG_im x hω₁
  refine squeeze_zero_norm' (a := fun y : ℝ ↦ C * Real.exp (-η * y))
    (Filter.Eventually.mono (eventually_ge_atTop (1 : ℝ)) hbd) ?_
  have hexp0 := Real.tendsto_exp_atBot.comp
    (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hη) tendsto_id)
  simpa using hexp0.const_mul C


end MultipleSine
