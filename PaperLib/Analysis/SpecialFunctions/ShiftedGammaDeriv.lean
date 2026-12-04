module

public import PaperLib.Analysis.SpecialFunctions.ShiftedGammaRatio

import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Smoothness and Higher-Derivative Bounds for Shifted Gamma Ratios

This module develops quantitative higher-derivative estimates for the real polygamma functions,
shifted digamma differences, and shifted Gamma ratios `Real.shiftedGammaRatio a b x`, extending
`PaperLib.Analysis.SpecialFunctions.ShiftedGammaRatio` and
`PaperLib.Analysis.SpecialFunctions.Polygamma`.

## Main declarations

* `Real.abs_polygamma_le_of_pos`: quantitative Laplace-integral bound
  `|polygamma m y| ≤ (m - 1)! * y ^ (-m) + m! * y ^ (-(m + 1))` for `1 ≤ m` and `0 < y`.
* `Real.exists_abs_iteratedDeriv_digamma_sub_le`: uniform polynomial decay
  `|iteratedDeriv m (fun t ↦ digamma (a + t) - digamma (b + t)) x| ≤ C * (x + 1) ^ (-(m + 1))`
  on `[0, ∞)` for `0 < a`, `0 < b`, and all `m : ℕ`.
* `Real.contDiffOn_shiftedGammaRatio`: infinite differentiability `C^∞` of
  `Real.shiftedGammaRatio a b` on the maximal joint positivity domain `Set.Ioi (-min a b)`.
* `Real.exists_shiftedGammaRatio_le_mul_rpow_all`,
  `Real.exists_mul_rpow_le_shiftedGammaRatio_all`: unconditional two-sided Wendel power bounds on
  `[0, ∞)` for all `0 < a` and `0 < b` (covering `b < a`, `a = b`, and `a < b`).
* `Real.exists_abs_iteratedDeriv_shiftedGammaRatio_le`,
  `Real.exists_abs_iteratedDeriv_shiftedGammaRatio_sq_le`: inductive symbol-type decay bounds
  `O((x + 1) ^ (a - b - ν))` and `O((x + 1) ^ (2 * (a - b) - ν))` for all `ν`-th derivatives of
  `shiftedGammaRatio a b` and its square on `[0, ∞)`.
* `Real.exists_abs_iteratedDeriv_shiftedGammaRatio_le_Ici`,
  `Real.exists_abs_iteratedDeriv_shiftedGammaRatio_sq_le_Ici`: shifted-origin symbol bounds on
  `[x₀, ∞)` whenever `0 < a + x₀` and `0 < b + x₀`.
* `Real.iteratedDeriv_shiftedGammaRatio_one_two`, `Real.shiftedGammaRatio_one_two_neg_one`,
  `Real.not_continuousAt_shiftedGammaRatio_one_two_neg_one`: explicit iterated-derivative formula
  for `shiftedGammaRatio 1 2 x = (x + 1)⁻¹` on `(-1, ∞)` and pole sharpness at `x = -1`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Nat Topology

namespace Real

/-! ### Quantitative polygamma and digamma-difference derivative bounds -/

private theorem one_div_one_sub_exp_neg_le {t : ℝ} (ht : 0 < t) :
    1 / (1 - exp (-t)) ≤ 1 / t + 1 := by
  have hden : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hexp : (t + 1) * exp (-t) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right (add_one_le_exp t) (exp_nonneg (-t))
    rwa [← exp_add, add_neg_cancel, exp_zero] at hmul
  have hrew : 1 / t + 1 = (1 + t) / t := by field_simp [ht.ne']
  rw [hrew, div_le_div_iff₀ hden ht]
  nlinarith

/-- **Quantitative Laplace bound on real polygamma values**: for `1 ≤ m` and `0 < y`,
`|polygamma m y| ≤ (m - 1)! * y ^ (-m) + m! * y ^ (-(m + 1))`. -/
theorem abs_polygamma_le_of_pos {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    |polygamma m y| ≤ ((m - 1)! : ℝ) * y ^ (-(m : ℝ)) + (m ! : ℝ) * y ^ (-((m + 1 : ℕ) : ℝ)) := by
  have hpos : 0 < (-1 : ℝ) ^ (m + 1) * polygamma m y := neg_one_pow_mul_polygamma_pos hm hy
  have habs : |polygamma m y| = (-1 : ℝ) ^ (m + 1) * polygamma m y := by
    rw [← abs_of_pos hpos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [habs, neg_one_pow_mul_polygamma_eq_integral hm hy]
  let f : ℝ → ℝ := fun t ↦ t ^ m * exp (-y * t) / (1 - exp (-t))
  let g₁ : ℝ → ℝ := fun t ↦ t ^ ((m : ℝ) - 1) * exp (-(y * t))
  let g₂ : ℝ → ℝ := fun t ↦ t ^ (((m + 1 : ℕ) : ℝ) - 1) * exp (-(y * t))
  have hf_int : IntegrableOn f (Ioi 0) := integrableOn_pow_mul_exp_div_one_sub_exp_Ioi hm hy
  have hg₁_int : IntegrableOn g₁ (Ioi 0) :=
    TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ)) (by positivity) hy
  have hg₂_int : IntegrableOn g₂ (Ioi 0) :=
    TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := ((m + 1 : ℕ) : ℝ)) (by positivity) hy
  have hle : ∀ t ∈ Ioi (0 : ℝ), f t ≤ g₁ t + g₂ t := by
    intro t ht
    have ht_pos : 0 < t := ht
    have hker : f t ≤ t ^ m * exp (-y * t) * (1 / t + 1) := by
      dsimp only [f]
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (one_div_one_sub_exp_neg_le ht_pos) (by positivity)
    have ht1 : t ^ m * exp (-y * t) * (1 / t) = g₁ t := by
      dsimp only [g₁]
      have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm, Nat.cast_one]
      have hpow : t ^ m = t ^ (m - 1) * t := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
      rw [hpow, ← hm_sub, rpow_natCast, neg_mul]
      field_simp [ht_pos.ne']
    have ht2 : t ^ m * exp (-y * t) * 1 = g₂ t := by
      dsimp only [g₂]
      rw [show (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) by push_cast; ring, rpow_natCast, neg_mul,
        mul_one]
    linarith [show t ^ m * exp (-y * t) * (1 / t + 1) = g₁ t + g₂ t by
      rw [mul_add, ht1, ht2]]
  have hint_le : ∫ t in Ioi (0 : ℝ), f t ≤ ∫ t in Ioi (0 : ℝ), (g₁ t + g₂ t) :=
    setIntegral_mono_on hf_int (hg₁_int.add hg₂_int) measurableSet_Ioi hle
  have hg₁_val : ∫ t in Ioi (0 : ℝ), g₁ t = ((m - 1)! : ℝ) * y ^ (-(m : ℝ)) := by
    dsimp only [g₁]
    rw [integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ)) (by positivity) hy,
      show (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hm, Nat.cast_one]; ring,
      Gamma_nat_eq_factorial, one_div, inv_rpow hy.le, ← rpow_neg hy.le, mul_comm,
      Nat.cast_sub hm, Nat.cast_one]
  have hg₂_val : ∫ t in Ioi (0 : ℝ), g₂ t = (m ! : ℝ) * y ^ (-((m + 1 : ℕ) : ℝ)) := by
    dsimp only [g₂]
    rw [integral_rpow_mul_exp_neg_mul_Ioi (a := ((m + 1 : ℕ) : ℝ)) (by positivity) hy,
      Nat.cast_add, Nat.cast_one, Gamma_nat_eq_factorial, one_div, inv_rpow hy.le,
      ← rpow_neg hy.le, mul_comm]
  calc
    ∫ t in Ioi (0 : ℝ), f t ≤ ∫ t in Ioi (0 : ℝ), (g₁ t + g₂ t) := hint_le
    _ = (∫ t in Ioi (0 : ℝ), g₁ t) + ∫ t in Ioi (0 : ℝ), g₂ t := integral_add hg₁_int hg₂_int
    _ = ((m - 1)! : ℝ) * y ^ (-(m : ℝ)) + (m ! : ℝ) * y ^ (-((m + 1 : ℕ) : ℝ)) := by
      rw [hg₁_val, hg₂_val]

private theorem contDiffAt_digamma_add {c x : ℝ} (hc : 0 < c + x) :
    ContDiffAt ℝ ∞ (fun t : ℝ ↦ digamma (c + t)) x := by
  have hdig : ContDiffAt ℝ ∞ digamma (c + x) := by
    simpa only [funext polygamma_zero] using
      contDiffAt_polygamma 0 fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact hdig.comp x (contDiffAt_const.add contDiffAt_id)

private theorem iteratedDeriv_digamma_sub {a b x : ℝ} (ha : 0 < a + x) (hb : 0 < b + x) (m : ℕ) :
    iteratedDeriv m (fun t ↦ digamma (a + t) - digamma (b + t)) x =
      polygamma m (a + x) - polygamma m (b + x) := by
  rw [iteratedDeriv_fun_sub ((contDiffAt_digamma_add ha).of_le (by simp))
      ((contDiffAt_digamma_add hb).of_le (by simp)),
    iteratedDeriv_comp_const_add m digamma a, iteratedDeriv_comp_const_add m digamma b]
  simp only [polygamma_def]

private theorem abs_polygamma_sub_eq_mul_of_lt {u v : ℝ} (hu : 0 < u) (huv : u < v) (m : ℕ) :
    ∃ ξ ∈ Ioo u v, |polygamma m v - polygamma m u| = |polygamma (m + 1) ξ| * (v - u) := by
  have hcont : ContinuousOn (polygamma m) (Icc u v) :=
    (contDiffOn_polygamma_Ioi m).continuousOn.mono fun y hy ↦ hu.trans_le hy.1
  have hderiv : ∀ y ∈ Ioo u v, HasDerivAt (polygamma m) (polygamma (m + 1) y) y := by
    intro y hy
    have hy0 : 0 < y := hu.trans hy.1
    have hd := (differentiableAt_polygamma m fun k ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) k]).hasDerivAt
    rwa [← polygamma_succ] at hd
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (polygamma m) (polygamma (m + 1)) huv
    hcont hderiv
  have hdiff : polygamma m v - polygamma m u = polygamma (m + 1) ξ * (v - u) := by
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr huv.ne')]
  refine ⟨ξ, hξ, ?_⟩
  rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr huv)]

/-- **Uniform polynomial decay of shifted digamma differences**: for `0 < a`, `0 < b`, and every
`m : ℕ`, there exists `C > 0` such that
`|iteratedDeriv m (fun t ↦ digamma (a + t) - digamma (b + t)) x| ≤ C * (x + 1) ^ (-(m + 1))` for
all `x ≥ 0`. -/
theorem exists_abs_iteratedDeriv_digamma_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    ∃ C > 0, ∀ x : ℝ, 0 ≤ x →
      |iteratedDeriv m (fun t ↦ digamma (a + t) - digamma (b + t)) x| ≤
        C * (x + 1) ^ (-((m + 1 : ℕ) : ℝ)) := by
  set α : ℝ := min (min a b) 1
  have hα : 0 < α := lt_min (lt_min ha hb) zero_lt_one
  set M : ℝ := (m ! : ℝ) * α ^ (-((m + 1 : ℕ) : ℝ)) +
    ((m + 1)! : ℝ) * α ^ (-((m + 2 : ℕ) : ℝ))
  have hM : 0 < M := by positivity
  refine ⟨(|a - b| + 1) * M, by positivity, fun x hx ↦ ?_⟩
  have hx1 : (1 : ℝ) ≤ x + 1 := by linarith
  have hx0 : 0 < x + 1 := by positivity
  rw [iteratedDeriv_digamma_sub (by linarith) (by linarith) m]
  rcases eq_or_ne a b with rfl | hab
  · simp only [sub_self, abs_zero]
    positivity
  · have hlt : min a b + x < max a b + x := by
      rcases lt_or_gt_of_ne hab with h | h
      · simp [min_eq_left h.le, max_eq_right h.le, h]
      · simp [min_eq_right h.le, max_eq_left h.le, h]
    have hmin_pos : 0 < min a b + x := by linarith [lt_min ha hb]
    obtain ⟨ξ, hξ, hslope⟩ := abs_polygamma_sub_eq_mul_of_lt hmin_pos hlt m
    have hξ_pos : 0 < ξ := hmin_pos.trans hξ.1
    have hξ_eq : |polygamma m (a + x) - polygamma m (b + x)| =
        |polygamma (m + 1) ξ| * |a - b| := by
      rcases lt_or_gt_of_ne hab with h | h
      · have h1 : min a b + x = a + x := by simp [min_eq_left h.le]
        have h2 : max a b + x = b + x := by simp [max_eq_right h.le]
        rw [h1, h2] at hslope
        rw [abs_sub_comm (polygamma m (a + x)), hslope, abs_sub_comm a b,
          abs_of_pos (sub_pos.mpr h)]
        ring_nf
      · have h1 : min a b + x = b + x := by simp [min_eq_right h.le]
        have h2 : max a b + x = a + x := by simp [max_eq_left h.le]
        rw [h1, h2] at hslope
        rw [hslope, abs_of_pos (sub_pos.mpr h)]
        ring_nf
    have hαx : α * (x + 1) ≤ ξ := by
      have hα1 : α ≤ 1 := min_le_right _ _
      have hα2 : α ≤ min a b := min_le_left _ _
      nlinarith [hξ.1]
    have hbound1 : ξ ^ (-((m + 1 : ℕ) : ℝ)) ≤
        α ^ (-((m + 1 : ℕ) : ℝ)) * (x + 1) ^ (-((m + 1 : ℕ) : ℝ)) := by
      rw [← mul_rpow hα.le hx0.le]
      exact rpow_le_rpow_of_nonpos (by positivity) hαx (neg_nonpos.mpr (Nat.cast_nonneg _))
    have hbound2 : ξ ^ (-((m + 2 : ℕ) : ℝ)) ≤
        α ^ (-((m + 2 : ℕ) : ℝ)) * (x + 1) ^ (-((m + 1 : ℕ) : ℝ)) := by
      have hpow1 : ξ ^ (-((m + 2 : ℕ) : ℝ)) ≤
          α ^ (-((m + 2 : ℕ) : ℝ)) * (x + 1) ^ (-((m + 2 : ℕ) : ℝ)) := by
        rw [← mul_rpow hα.le hx0.le]
        exact rpow_le_rpow_of_nonpos (by positivity) hαx (neg_nonpos.mpr (Nat.cast_nonneg _))
      have hpow2 : (x + 1) ^ (-((m + 2 : ℕ) : ℝ)) ≤ (x + 1) ^ (-((m + 1 : ℕ) : ℝ)) :=
        rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
      exact hpow1.trans (mul_le_mul_of_nonneg_left hpow2 (by positivity))
    have hpg := abs_polygamma_le_of_pos (by omega : 1 ≤ m + 1) hξ_pos
    rw [Nat.add_sub_cancel] at hpg
    have hpg_le : |polygamma (m + 1) ξ| ≤ M * (x + 1) ^ (-((m + 1 : ℕ) : ℝ)) := by
      calc
        |polygamma (m + 1) ξ|
            ≤ (m ! : ℝ) * ξ ^ (-((m + 1 : ℕ) : ℝ)) +
                ((m + 1)! : ℝ) * ξ ^ (-((m + 2 : ℕ) : ℝ)) := hpg
        _ ≤ (m ! : ℝ) * (α ^ (-((m + 1 : ℕ) : ℝ)) * (x + 1) ^ (-((m + 1 : ℕ) : ℝ))) +
              ((m + 1)! : ℝ) * (α ^ (-((m + 2 : ℕ) : ℝ)) * (x + 1) ^ (-((m + 1 : ℕ) : ℝ))) := by
            gcongr
        _ = M * (x + 1) ^ (-((m + 1 : ℕ) : ℝ)) := by dsimp [M]; ring
    rw [hξ_eq]
    calc
      |polygamma (m + 1) ξ| * |a - b|
          ≤ M * (x + 1) ^ (-((m + 1 : ℕ) : ℝ)) * |a - b| := by gcongr
      _ ≤ (|a - b| + 1) * M * (x + 1) ^ (-((m + 1 : ℕ) : ℝ)) := by
          have hnn : 0 ≤ M * (x + 1) ^ (-((m + 1 : ℕ) : ℝ)) := by positivity
          nlinarith [le_add_of_nonneg_right zero_le_one (a := |a - b|)]

/-! ### Smoothness on the maximal joint positivity half-line -/

private theorem add_pos_of_mem_Ioi_neg_min {a b x : ℝ} (hx : x ∈ Ioi (-min a b)) :
    0 < a + x ∧ 0 < b + x := by
  have hx' : -min a b < x := hx
  constructor <;> linarith [min_le_left a b, min_le_right a b]

/-- **Smoothness of `Real.shiftedGammaRatio`**: for all `a, b : ℝ`, `shiftedGammaRatio a b` is
`C^∞` on the open half-line `Set.Ioi (-min a b)`. -/
theorem contDiffOn_shiftedGammaRatio (a b : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (shiftedGammaRatio a b) (Ioi (-min a b)) := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    intro x hx
    obtain ⟨hax, hbx⟩ := add_pos_of_mem_Ioi_neg_min hx
    exact (hasDerivAt_shiftedGammaRatio hax hbx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx ↦ ?_, by simp, ?_⟩
    · obtain ⟨hax, hbx⟩ := add_pos_of_mem_Ioi_neg_min hx
      exact (hasDerivAt_shiftedGammaRatio hax hbx).differentiableAt.differentiableWithinAt
    · have heq : EqOn (deriv (shiftedGammaRatio a b))
          (fun x ↦ shiftedGammaRatio a b x * (digamma (a + x) - digamma (b + x)))
          (Ioi (-min a b)) := by
        intro x hx
        obtain ⟨hax, hbx⟩ := add_pos_of_mem_Ioi_neg_min hx
        exact (hasDerivAt_shiftedGammaRatio hax hbx).deriv
      have hdiga : ContDiffOn ℝ n (fun x ↦ digamma (a + x)) (Ioi (-min a b)) := by
        have hcomp : ContDiffOn ℝ ∞ digamma (Ioi 0) := by
          simpa only [funext polygamma_zero] using contDiffOn_polygamma_Ioi 0
        exact (hcomp.of_le (by simp)).comp (contDiffOn_const.add contDiffOn_id)
          fun x hx ↦ (add_pos_of_mem_Ioi_neg_min hx).1
      have hdigb : ContDiffOn ℝ n (fun x ↦ digamma (b + x)) (Ioi (-min a b)) := by
        have hcomp : ContDiffOn ℝ ∞ digamma (Ioi 0) := by
          simpa only [funext polygamma_zero] using contDiffOn_polygamma_Ioi 0
        exact (hcomp.of_le (by simp)).comp (contDiffOn_const.add contDiffOn_id)
          fun x hx ↦ (add_pos_of_mem_Ioi_neg_min hx).2
      exact (ih.mul (hdiga.sub hdigb)).congr fun x hx ↦ heq hx

/-! ### Unconditional two-sided Wendel bounds for all positive parameters -/

/-- **Unconditional upper Wendel bound**: for all `0 < a` and `0 < b`, there exists `C > 0` such
that `shiftedGammaRatio a b x ≤ C * (x + 1) ^ (a - b)` for all `x ≥ 0`. -/
theorem exists_shiftedGammaRatio_le_mul_rpow_all {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C > 0, ∀ x : ℝ, 0 ≤ x → shiftedGammaRatio a b x ≤ C * (x + 1) ^ (a - b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨c, hc, hlow⟩ := exists_mul_rpow_le_shiftedGammaRatio ha hab
    refine ⟨c⁻¹, inv_pos.mpr hc, fun x hx ↦ ?_⟩
    have hx1 : 0 < x + 1 := by linarith
    have hc_pos : 0 < c * (x + 1) ^ (b - a) := by positivity
    have hinv := inv_anti₀ hc_pos (hlow x hx)
    rw [← shiftedGammaRatio_swap b a x] at hinv
    calc
      shiftedGammaRatio a b x ≤ (c * (x + 1) ^ (b - a))⁻¹ := hinv
      _ = c⁻¹ * ((x + 1) ^ (b - a))⁻¹ := by rw [mul_inv]
      _ = c⁻¹ * (x + 1) ^ (a - b) := by
          rw [← rpow_neg hx1.le, neg_sub]
  · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    rw [sub_self, rpow_zero, mul_one, shiftedGammaRatio_self (by linarith)]
  · exact exists_shiftedGammaRatio_le_mul_rpow hb hba

/-- **Unconditional lower Wendel bound**: for all `0 < a` and `0 < b`, there exists `c > 0` such
that `c * (x + 1) ^ (a - b) ≤ shiftedGammaRatio a b x` for all `x ≥ 0`. -/
theorem exists_mul_rpow_le_shiftedGammaRatio_all {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c > 0, ∀ x : ℝ, 0 ≤ x → c * (x + 1) ^ (a - b) ≤ shiftedGammaRatio a b x := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨C, hC, hup⟩ := exists_shiftedGammaRatio_le_mul_rpow ha hab
    refine ⟨C⁻¹, inv_pos.mpr hC, fun x hx ↦ ?_⟩
    have hx1 : 0 < x + 1 := by linarith
    have hpos : 0 < shiftedGammaRatio b a x := shiftedGammaRatio_pos (by linarith) (by linarith)
    have hinv := inv_anti₀ hpos (hup x hx)
    rw [← shiftedGammaRatio_swap b a x] at hinv
    calc
      C⁻¹ * (x + 1) ^ (a - b) = (C * (x + 1) ^ (b - a))⁻¹ := by
        rw [mul_inv, ← rpow_neg hx1.le, neg_sub]
      _ ≤ shiftedGammaRatio a b x := hinv
  · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    rw [sub_self, rpow_zero, mul_one, shiftedGammaRatio_self (by linarith)]
  · exact exists_mul_rpow_le_shiftedGammaRatio hb hba

/-! ### Higher-derivative symbol bounds on `[0, ∞)` and `[x₀, ∞)` -/

private theorem exists_abs_iteratedDeriv_digamma_sub_le_range {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (n : ℕ) :
    ∃ D > 0, ∀ m ≤ n, ∀ x : ℝ, 0 ≤ x →
      |iteratedDeriv m (fun t ↦ digamma (a + t) - digamma (b + t)) x| ≤
        D * (x + 1) ^ (-((m + 1 : ℕ) : ℝ)) := by
  induction n with
  | zero =>
    obtain ⟨D, hD, hbound⟩ := exists_abs_iteratedDeriv_digamma_sub_le ha hb 0
    refine ⟨D, hD, fun m hm x hx ↦ ?_⟩
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    exact hbound x hx
  | succ n ih =>
    obtain ⟨D₁, hD₁, hbound₁⟩ := ih
    obtain ⟨D₂, hD₂, hbound₂⟩ := exists_abs_iteratedDeriv_digamma_sub_le ha hb (n + 1)
    refine ⟨max D₁ D₂, lt_max_of_lt_left hD₁, fun m hm x hx ↦ ?_⟩
    have hx0 : 0 ≤ (x + 1) ^ (-((m + 1 : ℕ) : ℝ)) := by positivity
    rcases Nat.le_succ_iff.mp hm with hle | rfl
    · exact (hbound₁ m hle x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0)
    · exact (hbound₂ x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx0)

private theorem exists_abs_iteratedDeriv_shiftedGammaRatio_le_range {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ∃ C > 0, ∀ m ≤ n, ∀ x : ℝ, 0 ≤ x →
      |iteratedDeriv m (shiftedGammaRatio a b) x| ≤ C * (x + 1) ^ (a - b - (m : ℝ)) := by
  induction n with
  | zero =>
    obtain ⟨C, hC, hup⟩ := exists_shiftedGammaRatio_le_mul_rpow_all ha hb
    refine ⟨C, hC, fun m hm x hx ↦ ?_⟩
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    have hpos : 0 < shiftedGammaRatio a b x := shiftedGammaRatio_pos (by linarith) (by linarith)
    simpa [abs_of_pos hpos] using hup x hx
  | succ n ih =>
    obtain ⟨C₁, hC₁, hbound₁⟩ := ih
    obtain ⟨D, hD, hdig⟩ := exists_abs_iteratedDeriv_digamma_sub_le_range ha hb n
    let C₂ : ℝ := (2 : ℝ) ^ n * C₁ * D
    refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun m hm x hx ↦ ?_⟩
    rcases Nat.le_succ_iff.mp hm with hle | rfl
    · exact (hbound₁ m hle x hx).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hx_mem : x ∈ Ioi (-min a b) := by
        rw [mem_Ioi]
        linarith [lt_min ha hb]
      have hev : deriv (shiftedGammaRatio a b) =ᶠ[𝓝 x]
          fun t ↦ shiftedGammaRatio a b t * (digamma (a + t) - digamma (b + t)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx_mem] with t ht
        obtain ⟨hat, hbt⟩ := add_pos_of_mem_Ioi_neg_min ht
        exact (hasDerivAt_shiftedGammaRatio hat hbt).deriv
      have hR_cd : ContDiffAt ℝ n (shiftedGammaRatio a b) x :=
        ((contDiffOn_shiftedGammaRatio a b).contDiffAt (isOpen_Ioi.mem_nhds hx_mem)).of_le
          (by simp)
      have hD_cd : ContDiffAt ℝ n (fun t ↦ digamma (a + t) - digamma (b + t)) x :=
        ((contDiffAt_digamma_add (by linarith)).sub (contDiffAt_digamma_add (by linarith))).of_le
          (by simp)
      have hexp : iteratedDeriv (n + 1) (shiftedGammaRatio a b) x =
          ∑ i ∈ Finset.range (n + 1),
            (n.choose i : ℝ) * iteratedDeriv i (shiftedGammaRatio a b) x *
              iteratedDeriv (n - i) (fun t ↦ digamma (a + t) - digamma (b + t)) x := by
        rw [iteratedDeriv_succ', hev.iteratedDeriv_eq n]
        simpa [mul_assoc] using iteratedDeriv_fun_mul hR_cd hD_cd
      have hx1 : 0 < x + 1 := by linarith
      have hterm : ∀ i ∈ Finset.range (n + 1),
          |(n.choose i : ℝ) * iteratedDeriv i (shiftedGammaRatio a b) x *
              iteratedDeriv (n - i) (fun t ↦ digamma (a + t) - digamma (b + t)) x| ≤
            (n.choose i : ℝ) * C₁ * D * (x + 1) ^ (a - b - ((n + 1 : ℕ) : ℝ)) := by
        intro i hi
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 := hbound₁ i hin x hx
        have h2 := hdig (n - i) (Nat.sub_le n i) x hx
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hpow_eq : (x + 1) ^ (a - b - (i : ℝ)) * (x + 1) ^ (-((n - i + 1 : ℕ) : ℝ)) =
            (x + 1) ^ (a - b - ((n + 1 : ℕ) : ℝ)) := by
          rw [← rpow_add hx1]
          congr 1
          rw [Nat.cast_add, Nat.cast_sub hin, Nat.cast_add, Nat.cast_one]
          ring
        calc
          (n.choose i : ℝ) * |iteratedDeriv i (shiftedGammaRatio a b) x| *
              |iteratedDeriv (n - i) (fun t ↦ digamma (a + t) - digamma (b + t)) x|
              ≤ (n.choose i : ℝ) * (C₁ * (x + 1) ^ (a - b - (i : ℝ))) *
                  (D * (x + 1) ^ (-((n - i + 1 : ℕ) : ℝ))) := by gcongr
          _ = (n.choose i : ℝ) * C₁ * D *
                ((x + 1) ^ (a - b - (i : ℝ)) * (x + 1) ^ (-((n - i + 1 : ℕ) : ℝ))) := by ring
          _ = (n.choose i : ℝ) * C₁ * D * (x + 1) ^ (a - b - ((n + 1 : ℕ) : ℝ)) := by
              rw [hpow_eq]
      have hsum_choose :
          (∑ i ∈ Finset.range (n + 1),
            (n.choose i : ℝ) * C₁ * D * (x + 1) ^ (a - b - ((n + 1 : ℕ) : ℝ))) =
            C₂ * (x + 1) ^ (a - b - ((n + 1 : ℕ) : ℝ)) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
        have hbin : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = (2 : ℝ) ^ n := by
          exact_mod_cast Nat.sum_range_choose n
        rw [hbin]
      calc
        |iteratedDeriv (n + 1) (shiftedGammaRatio a b) x|
            ≤ ∑ i ∈ Finset.range (n + 1),
                |(n.choose i : ℝ) * iteratedDeriv i (shiftedGammaRatio a b) x *
                  iteratedDeriv (n - i) (fun t ↦ digamma (a + t) - digamma (b + t)) x| := by
              rw [hexp]
              exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (n + 1),
              (n.choose i : ℝ) * C₁ * D * (x + 1) ^ (a - b - ((n + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = C₂ * (x + 1) ^ (a - b - ((n + 1 : ℕ) : ℝ)) := hsum_choose
        _ ≤ max C₁ C₂ * (x + 1) ^ (a - b - ((n + 1 : ℕ) : ℝ)) := by
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Higher-derivative symbol bound for `Real.shiftedGammaRatio` on `[0, ∞)`**: for all
`0 < a`, `0 < b`, and `ν : ℕ`, there exists `C > 0` such that
`|iteratedDeriv ν (shiftedGammaRatio a b) x| ≤ C * (x + 1) ^ (a - b - ν)` for all `x ≥ 0`. -/
theorem exists_abs_iteratedDeriv_shiftedGammaRatio_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ν : ℕ) :
    ∃ C > 0, ∀ x : ℝ, 0 ≤ x →
      |iteratedDeriv ν (shiftedGammaRatio a b) x| ≤ C * (x + 1) ^ (a - b - (ν : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_iteratedDeriv_shiftedGammaRatio_le_range ha hb ν
  exact ⟨C, hC, fun x hx ↦ hbound ν le_rfl x hx⟩

/-- **Higher-derivative symbol bound for `(Real.shiftedGammaRatio a b) ^ 2` on `[0, ∞)`**: for all
`0 < a`, `0 < b`, and `ν : ℕ`, there exists `C > 0` such that
`|iteratedDeriv ν (fun t ↦ shiftedGammaRatio a b t ^ 2) x| ≤ C * (x + 1) ^ (2 * (a - b) - ν)`
for all `x ≥ 0`. -/
theorem exists_abs_iteratedDeriv_shiftedGammaRatio_sq_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ν : ℕ) :
    ∃ C > 0, ∀ x : ℝ, 0 ≤ x →
      |iteratedDeriv ν (fun t ↦ shiftedGammaRatio a b t ^ 2) x| ≤
        C * (x + 1) ^ (2 * (a - b) - (ν : ℝ)) := by
  obtain ⟨M, hM, hbound⟩ := exists_abs_iteratedDeriv_shiftedGammaRatio_le_range ha hb ν
  refine ⟨(2 : ℝ) ^ ν * M ^ 2, by positivity, fun x hx ↦ ?_⟩
  have hx_mem : x ∈ Ioi (-min a b) := by
    rw [mem_Ioi]
    linarith [lt_min ha hb]
  have hR_cd : ContDiffAt ℝ ν (shiftedGammaRatio a b) x :=
    ((contDiffOn_shiftedGammaRatio a b).contDiffAt (isOpen_Ioi.mem_nhds hx_mem)).of_le (by simp)
  have hsq : iteratedDeriv ν (fun t ↦ shiftedGammaRatio a b t ^ 2) x =
      ∑ i ∈ Finset.range (ν + 1),
        (ν.choose i : ℝ) * iteratedDeriv i (shiftedGammaRatio a b) x *
          iteratedDeriv (ν - i) (shiftedGammaRatio a b) x := by
    have hpow : (fun t ↦ shiftedGammaRatio a b t ^ 2) =
        fun t ↦ shiftedGammaRatio a b t * shiftedGammaRatio a b t := by
      ext t; ring
    rw [hpow]
    simpa [mul_assoc] using iteratedDeriv_fun_mul hR_cd hR_cd
  have hx1 : 0 < x + 1 := by linarith
  have hterm : ∀ i ∈ Finset.range (ν + 1),
      |(ν.choose i : ℝ) * iteratedDeriv i (shiftedGammaRatio a b) x *
          iteratedDeriv (ν - i) (shiftedGammaRatio a b) x| ≤
        (ν.choose i : ℝ) * M ^ 2 * (x + 1) ^ (2 * (a - b) - (ν : ℝ)) := by
    intro i hi
    have hiν : i ≤ ν := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := hbound i hiν x hx
    have h2 := hbound (ν - i) (Nat.sub_le ν i) x hx
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hpow_eq : (x + 1) ^ (a - b - (i : ℝ)) * (x + 1) ^ (a - b - ((ν - i : ℕ) : ℝ)) =
        (x + 1) ^ (2 * (a - b) - (ν : ℝ)) := by
      rw [← rpow_add hx1]
      congr 1
      rw [Nat.cast_sub hiν]
      ring
    calc
      (ν.choose i : ℝ) * |iteratedDeriv i (shiftedGammaRatio a b) x| *
          |iteratedDeriv (ν - i) (shiftedGammaRatio a b) x|
          ≤ (ν.choose i : ℝ) * (M * (x + 1) ^ (a - b - (i : ℝ))) *
              (M * (x + 1) ^ (a - b - ((ν - i : ℕ) : ℝ))) := by gcongr
      _ = (ν.choose i : ℝ) * M ^ 2 *
            ((x + 1) ^ (a - b - (i : ℝ)) * (x + 1) ^ (a - b - ((ν - i : ℕ) : ℝ))) := by ring
      _ = (ν.choose i : ℝ) * M ^ 2 * (x + 1) ^ (2 * (a - b) - (ν : ℝ)) := by rw [hpow_eq]
  have hsum_choose :
      (∑ i ∈ Finset.range (ν + 1),
        (ν.choose i : ℝ) * M ^ 2 * (x + 1) ^ (2 * (a - b) - (ν : ℝ))) =
        (2 : ℝ) ^ ν * M ^ 2 * (x + 1) ^ (2 * (a - b) - (ν : ℝ)) := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hbin : (∑ i ∈ Finset.range (ν + 1), (ν.choose i : ℝ)) = (2 : ℝ) ^ ν := by
      exact_mod_cast Nat.sum_range_choose ν
    rw [hbin]
  calc
    |iteratedDeriv ν (fun t ↦ shiftedGammaRatio a b t ^ 2) x|
        ≤ ∑ i ∈ Finset.range (ν + 1),
            |(ν.choose i : ℝ) * iteratedDeriv i (shiftedGammaRatio a b) x *
              iteratedDeriv (ν - i) (shiftedGammaRatio a b) x| := by
          rw [hsq]
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (ν + 1),
          (ν.choose i : ℝ) * M ^ 2 * (x + 1) ^ (2 * (a - b) - (ν : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ ν * M ^ 2 * (x + 1) ^ (2 * (a - b) - (ν : ℝ)) := hsum_choose

private theorem shiftedGammaRatio_add_right (a b x₀ y : ℝ) :
    shiftedGammaRatio a b (y + x₀) = shiftedGammaRatio (a + x₀) (b + x₀) y := by
  rw [shiftedGammaRatio_def, shiftedGammaRatio_def]
  ring_nf

/-- **Shifted-origin higher-derivative symbol bound for `Real.shiftedGammaRatio` on `[x₀, ∞)`**:
for `0 < a + x₀`, `0 < b + x₀`, and `ν : ℕ`, there exists `C > 0` such that
`|iteratedDeriv ν (shiftedGammaRatio a b) x| ≤ C * (x - x₀ + 1) ^ (a - b - ν)` for all
`x ≥ x₀`. -/
theorem exists_abs_iteratedDeriv_shiftedGammaRatio_le_Ici {a b x₀ : ℝ}
    (ha : 0 < a + x₀) (hb : 0 < b + x₀) (ν : ℕ) :
    ∃ C > 0, ∀ x : ℝ, x₀ ≤ x →
      |iteratedDeriv ν (shiftedGammaRatio a b) x| ≤ C * (x - x₀ + 1) ^ (a - b - (ν : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_iteratedDeriv_shiftedGammaRatio_le ha hb ν
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hy : 0 ≤ x - x₀ := sub_nonneg.mpr hx
  have hcomp : iteratedDeriv ν (shiftedGammaRatio (a + x₀) (b + x₀)) (x - x₀) =
      iteratedDeriv ν (shiftedGammaRatio a b) x := by
    have hfun : shiftedGammaRatio (a + x₀) (b + x₀) = fun y ↦ shiftedGammaRatio a b (y + x₀) :=
      funext fun y ↦ (shiftedGammaRatio_add_right a b x₀ y).symm
    rw [hfun, iteratedDeriv_comp_add_const ν (shiftedGammaRatio a b) x₀]
    dsimp only
    rw [sub_add_cancel]
  rw [← hcomp]
  simpa only [show a + x₀ - (b + x₀) - (ν : ℝ) = a - b - (ν : ℝ) by ring] using
    hbound (x - x₀) hy

/-- **Shifted-origin higher-derivative symbol bound for `(Real.shiftedGammaRatio a b) ^ 2` on
`[x₀, ∞)`**: for `0 < a + x₀`, `0 < b + x₀`, and `ν : ℕ`, there exists `C > 0` such that
`|iteratedDeriv ν (fun t ↦ shiftedGammaRatio a b t ^ 2) x| ≤ C * (x - x₀ + 1) ^ (2 * (a - b) - ν)`
for all `x ≥ x₀`. -/
theorem exists_abs_iteratedDeriv_shiftedGammaRatio_sq_le_Ici {a b x₀ : ℝ}
    (ha : 0 < a + x₀) (hb : 0 < b + x₀) (ν : ℕ) :
    ∃ C > 0, ∀ x : ℝ, x₀ ≤ x →
      |iteratedDeriv ν (fun t ↦ shiftedGammaRatio a b t ^ 2) x| ≤
        C * (x - x₀ + 1) ^ (2 * (a - b) - (ν : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_iteratedDeriv_shiftedGammaRatio_sq_le ha hb ν
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hy : 0 ≤ x - x₀ := sub_nonneg.mpr hx
  have hcomp : iteratedDeriv ν (fun z ↦ shiftedGammaRatio (a + x₀) (b + x₀) z ^ 2) (x - x₀) =
      iteratedDeriv ν (fun t ↦ shiftedGammaRatio a b t ^ 2) x := by
    have hfun : (fun z ↦ shiftedGammaRatio (a + x₀) (b + x₀) z ^ 2) =
        fun z ↦ shiftedGammaRatio a b (z + x₀) ^ 2 :=
      funext fun z ↦ by rw [shiftedGammaRatio_add_right]
    rw [hfun, iteratedDeriv_comp_add_const ν (fun t ↦ shiftedGammaRatio a b t ^ 2) x₀]
    dsimp only
    rw [sub_add_cancel]
  rw [← hcomp]
  simpa only [show 2 * (a + x₀ - (b + x₀)) - (ν : ℝ) = 2 * (a - b) - (ν : ℝ) by ring] using
    hbound (x - x₀) hy

/-! ### Concrete derivative witness and pole sharpness -/

private theorem iteratedDeriv_inv_of_pos (ν : ℕ) {y : ℝ} (hy : 0 < y) :
    iteratedDeriv ν Inv.inv y = (-1 : ℝ) ^ ν * (ν ! : ℝ) * y ^ (-((ν + 1 : ℕ) : ℝ)) := by
  induction ν generalizing y with
  | zero =>
    simp [rpow_neg_one]
  | succ ν ih =>
    have hev : iteratedDeriv ν Inv.inv =ᶠ[𝓝 y]
        fun z : ℝ ↦ (-1 : ℝ) ^ ν * (ν ! : ℝ) * z ^ (-((ν + 1 : ℕ) : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
      exact ih hz
    have hd_pow : HasDerivAt (fun z : ℝ ↦ z ^ (-((ν + 1 : ℕ) : ℝ)))
        ((-((ν + 1 : ℕ) : ℝ)) * y ^ (-((ν + 1 : ℕ) : ℝ) - 1)) y :=
      hasDerivAt_rpow_const (Or.inl hy.ne')
    have hd : HasDerivAt (iteratedDeriv ν Inv.inv)
        ((-1 : ℝ) ^ ν * (ν ! : ℝ) * ((-((ν + 1 : ℕ) : ℝ)) * y ^ (-((ν + 1 : ℕ) : ℝ) - 1))) y :=
      (hd_pow.const_mul ((-1 : ℝ) ^ ν * (ν ! : ℝ))).congr_of_eventuallyEq hev
    rw [iteratedDeriv_succ, hd.deriv]
    have hexp : -((ν + 1 : ℕ) : ℝ) - 1 = -((ν + 1 + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp, pow_succ, Nat.factorial_succ]
    push_cast
    ring

/-- **Explicit higher-derivative witness at `(a, b) = (1, 2)`**: for every `ν : ℕ` and
`0 < 1 + x`, `iteratedDeriv ν (shiftedGammaRatio 1 2) x = (-1)^ν * ν! * (x + 1)^(-(ν + 1))`. -/
theorem iteratedDeriv_shiftedGammaRatio_one_two (ν : ℕ) {x : ℝ} (hx : 0 < 1 + x) :
    iteratedDeriv ν (shiftedGammaRatio 1 2) x =
      (-1 : ℝ) ^ ν * (ν ! : ℝ) * (x + 1) ^ (-((ν + 1 : ℕ) : ℝ)) := by
  have hev : shiftedGammaRatio 1 2 =ᶠ[𝓝 x] fun t : ℝ ↦ (t + 1)⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds (by simpa [mem_Ioi] using (by linarith : (-1 : ℝ) < x))]
      with t (ht : (-1 : ℝ) < t)
    exact shiftedGammaRatio_one_two (by linarith)
  rw [hev.iteratedDeriv_eq ν, iteratedDeriv_comp_add_const ν Inv.inv 1]
  exact iteratedDeriv_inv_of_pos ν (by linarith)

/-- **Pole-boundary totalized value at `(a, b) = (1, 2)`**: `shiftedGammaRatio 1 2 (-1) = 0`. -/
theorem shiftedGammaRatio_one_two_neg_one : shiftedGammaRatio 1 2 (-1) = 0 := by
  rw [shiftedGammaRatio_def, show (1 : ℝ) + -1 = 0 by norm_num, Gamma_zero, zero_div]

/-- **Sharpness of the regularity domain `Set.Ioi (-min a b)`**: `shiftedGammaRatio 1 2` is not
continuous at the boundary point `x = -1`. -/
theorem not_continuousAt_shiftedGammaRatio_one_two_neg_one :
    ¬ ContinuousAt (shiftedGammaRatio 1 2) (-1) := by
  intro hc
  have hseq : Tendsto (fun n : ℕ ↦ (-1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (-1)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add hinv
  have hlim := hc.tendsto.comp hseq
  rw [shiftedGammaRatio_one_two_neg_one] at hlim
  have hval : (fun n : ℕ ↦ shiftedGammaRatio 1 2 ((-1 : ℝ) + ((n : ℝ) + 1)⁻¹)) =
      fun n : ℕ ↦ (n : ℝ) + 1 := by
    ext n
    have hpos : 0 < 1 + ((-1 : ℝ) + ((n : ℝ) + 1)⁻¹) := by
      have hinv : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
    rw [shiftedGammaRatio_one_two hpos]
    simp [add_comm]
  dsimp only [Function.comp_def] at hlim
  rw [hval] at hlim
  have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact not_tendsto_nhds_of_tendsto_atTop htop 0 hlim

end Real
