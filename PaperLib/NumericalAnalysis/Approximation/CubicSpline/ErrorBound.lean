module

public import PaperLib.NumericalAnalysis.Approximation.CubicSpline.Basic

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

/-!
# Hall--Meyer (1976) $5 / 384$ Uniform $C^4$ Error Bound for Clamped Cubic Splines

Single-panel cubic Hermite Cauchy/Rolle remainder and `(1 / 384) * M₄ * h ^ 4` bound, left and
right Taylor integral residual bounds for nodal slopes, `O(h^3)` nodal slope error control via the
strictly diagonally dominant tridiagonal system, the Hall--Meyer `(5 / 384) * M₄ * h ^ 4` uniform
$C^4$ error bound, and concrete 1-panel and 2-panel sharpness/non-vacuity witnesses.

## Main declarations

* `NumericalAnalysis.exists_sub_hermiteCubicPanel_eq`,
  `NumericalAnalysis.abs_sub_hermiteCubicPanel_le`,
  `NumericalAnalysis.abs_hermite_right_residual_le`,
  `NumericalAnalysis.abs_hermite_left_residual_le`,
  `NumericalAnalysis.abs_deriv_sub_splineSlopes_le`,
  `NumericalAnalysis.abs_sub_clampedCubicSpline_le`,
  `NumericalAnalysis.abs_sub_clampedCubicSplineFn_le`,
  `NumericalAnalysis.abs_sub_clampedCubicSplineFn_le_of_contDiff`
* `NumericalAnalysis.clampedCubicSplineFn_onePanel_quartic_witness`,
  `NumericalAnalysis.clampedCubicSplineFn_twoPanel_cubic_witness`,
  `NumericalAnalysis.clampedCubicSplineFn_twoPanel_quartic_witness`,
  `NumericalAnalysis.clampedCubicSplineFn_twoPanel_asymmetric_witness`
-/

public section

open Filter MeasureTheory Set Topology
open scoped Polynomial

namespace NumericalAnalysis

/-! ### 1. Hall--Meyer (1976) Uniform $C^4$ Error Bound -/

section HallMeyer

private lemma hasDerivAt_iteratedDeriv_of_contDiffOn {f : ℝ → ℝ} {U : Set ℝ} {n : ℕ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ n f U) {k : ℕ} (hk : k < n) {z : ℝ} (hz : z ∈ U) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f z) z := by
  have h1 := hf.hasDerivAt_iteratedDerivWithin (mod_cast hk) (hU.mem_nhds hz)
  have hev : iteratedDerivWithin k f U =ᶠ[𝓝 z] iteratedDeriv k f :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hz) fun _ hy ↦ iteratedDerivWithin_of_isOpen hU hy
  have heq1 : iteratedDerivWithin (k + 1) f U z = iteratedDeriv (k + 1) f z :=
    iteratedDerivWithin_of_isOpen hU hz
  rw [heq1] at h1
  exact h1.congr_of_eventuallyEq hev.symm

private lemma continuousOn_iteratedDeriv_of_contDiffOn {f : ℝ → ℝ} {U S : Set ℝ} {n : ℕ}
    (hU : IsOpen U) (hSU : S ⊆ U) (hf : ContDiffOn ℝ n f U) {k : ℕ} (hk : k ≤ n) :
    ContinuousOn (iteratedDeriv k f) S :=
  ((hf.continuousOn_iteratedDerivWithin (mod_cast hk) hU.uniqueDiffOn).congr
    fun _ hz ↦ (iteratedDerivWithin_of_isOpen hU hz).symm).mono hSU

/-- Exact Cauchy/Rolle remainder for single-panel cubic Hermite interpolation: for `t ∈ (a, b)`,
`f t - H t = f⁽⁴⁾(ξ) / 24 * (t - a)² * (b - t)²` for some `ξ ∈ (a, b)`. -/
theorem exists_sub_hermiteCubicPanel_eq {f : ℝ → ℝ} {U : Set ℝ} {a b t : ℝ}
    (hab : a < b) (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    (ht : t ∈ Ioo a b) :
    ∃ ξ ∈ Ioo a b,
      f t - hermiteCubicPanel a b (f a) (f b) (deriv f a) (deriv f b) t =
        iteratedDeriv 4 f ξ / 24 * (t - a) ^ 2 * (b - t) ^ 2 := by
  let wPoly : ℝ[X] := (Polynomial.X - Polynomial.C a) ^ 2 * (Polynomial.C b - Polynomial.X) ^ 2
  have hw_eval (z : ℝ) : wPoly.eval z = (z - a) ^ 2 * (b - z) ^ 2 := by simp [wPoly]
  have hw_deriv_a : wPoly.derivative.eval a = 0 := by
    simp [wPoly, Polynomial.derivative_mul, Polynomial.derivative_pow]
  have hw_deriv_b : wPoly.derivative.eval b = 0 := by
    simp [wPoly, Polynomial.derivative_mul, Polynomial.derivative_pow]
  have hw_pos : 0 < wPoly.eval t := by
    rw [hw_eval]
    exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ht.1.ne'))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr ht.2.ne'))
  let H := hermiteCubicPanelPoly a b (f a) (f b) (deriv f a) (deriv f b)
  let C : ℝ := (f t - H.eval t) / wPoly.eval t
  let g : ℝ → ℝ := fun z ↦ f z - H.eval z - C * wPoly.eval z
  have hg : ContDiffOn ℝ 4 g U :=
    (hf.sub (H.contDiff_aeval (𝕜 := ℝ) 4).contDiffOn).sub
      (contDiffOn_const.mul (wPoly.contDiff_aeval (𝕜 := ℝ) 4).contDiffOn)
  have hrolle : ∀ (k : ℕ), k < 4 → ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → u < v →
      iteratedDeriv k g u = 0 → iteratedDeriv k g v = 0 →
      ∃ c ∈ Ioo u v, iteratedDeriv (k + 1) g c = 0 := fun k hk u v hu hv huv hgu hgv ↦ by
    have hIuv : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
    exact exists_hasDerivAt_eq_zero huv
      (continuousOn_iteratedDeriv_of_contDiffOn hU (hIuv.trans hsub) hg hk.le) (hgu.trans hgv.symm)
      fun z hz ↦
        hasDerivAt_iteratedDeriv_of_contDiffOn hU hg hk (hsub (hIuv (Ioo_subset_Icc_self hz)))
  have hg_sub (k : ℕ) (hk : k ≤ 4) {z : ℝ} (hz : z ∈ U) : iteratedDeriv k g z =
      iteratedDeriv k f z - (Polynomial.derivative^[k] H).eval z -
        C * (Polynomial.derivative^[k] wPoly).eval z := by
    have hf_at : ContDiffAt ℝ k f z :=
      (hf.contDiffAt (hU.mem_nhds hz)).of_le (mod_cast hk)
    have hH_at : ContDiffAt ℝ k (fun u ↦ H.eval u) z := (H.contDiff_aeval (𝕜 := ℝ) k).contDiffAt
    have hw_at : ContDiffAt ℝ k (fun u ↦ wPoly.eval u) z :=
      (wPoly.contDiff_aeval (𝕜 := ℝ) k).contDiffAt
    have hfH : ContDiffAt ℝ k (fun u ↦ f u - H.eval u) z := hf_at.sub hH_at
    have hCw : ContDiffAt ℝ k (fun u ↦ C * wPoly.eval u) z := contDiffAt_const.mul hw_at
    have h1 := iteratedDeriv_fun_sub hfH hCw
    have h2 := iteratedDeriv_fun_sub hf_at hH_at
    dsimp only [g]
    rw [h1, h2, iteratedDeriv_const_mul_field, Polynomial.iteratedDeriv, Polynomial.iteratedDeriv]
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have ht_mem : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hg0 : iteratedDeriv 0 g a = 0 := by simp [g, H, hw_eval]
  have hgt : iteratedDeriv 0 g t = 0 := by simp [g, C, div_mul_cancel₀ _ hw_pos.ne']
  have hgb : iteratedDeriv 0 g b = 0 := by
    simp [g, H, hw_eval, eval_hermiteCubicPanelPoly_right hab.ne]
  have hg'0 : iteratedDeriv 1 g a = 0 := by
    rw [hg_sub 1 (by omega) (hsub ha_mem)]
    simp [H, eval_derivative_hermiteCubicPanelPoly_left hab.ne, hw_deriv_a]
  have hg'b : iteratedDeriv 1 g b = 0 := by
    rw [hg_sub 1 (by omega) (hsub hb_mem)]
    simp [H, eval_derivative_hermiteCubicPanelPoly_right hab.ne, hw_deriv_b]
  obtain ⟨c₁, hc₁, hgc₁⟩ := hrolle 0 (by omega) ha_mem ht_mem ht.1 hg0 hgt
  obtain ⟨c₂, hc₂, hgc₂⟩ := hrolle 0 (by omega) ht_mem hb_mem ht.2 hgt hgb
  have hc₁_mem : c₁ ∈ Icc a b := ⟨hc₁.1.le, (hc₁.2.trans ht.2).le⟩
  have hc₂_mem : c₂ ∈ Icc a b := ⟨(ht.1.trans hc₂.1).le, hc₂.2.le⟩
  obtain ⟨d₁, hd₁, hgd₁⟩ := hrolle 1 (by omega) ha_mem hc₁_mem hc₁.1 hg'0 hgc₁
  obtain ⟨d₂, hd₂, hgd₂⟩ := hrolle 1 (by omega) hc₁_mem hc₂_mem (hc₁.2.trans hc₂.1) hgc₁ hgc₂
  obtain ⟨d₃, hd₃, hgd₃⟩ := hrolle 1 (by omega) hc₂_mem hb_mem hc₂.2 hgc₂ hg'b
  have hd₁_mem : d₁ ∈ Icc a b := ⟨hd₁.1.le, hd₁.2.le.trans hc₁_mem.2⟩
  have hd₂_mem : d₂ ∈ Icc a b := ⟨hc₁_mem.1.trans hd₂.1.le, hd₂.2.le.trans hc₂_mem.2⟩
  have hd₃_mem : d₃ ∈ Icc a b := ⟨hc₂_mem.1.trans hd₃.1.le, hd₃.2.le⟩
  obtain ⟨e₁, he₁, hge₁⟩ := hrolle 2 (by omega) hd₁_mem hd₂_mem (hd₁.2.trans hd₂.1) hgd₁ hgd₂
  obtain ⟨e₂, he₂, hge₂⟩ := hrolle 2 (by omega) hd₂_mem hd₃_mem (hd₂.2.trans hd₃.1) hgd₂ hgd₃
  have he₁_mem : e₁ ∈ Icc a b := ⟨hd₁_mem.1.trans he₁.1.le, he₁.2.le.trans hd₂_mem.2⟩
  have he₂_mem : e₂ ∈ Icc a b := ⟨hd₂_mem.1.trans he₂.1.le, he₂.2.le.trans hd₃_mem.2⟩
  obtain ⟨ξ, hξ, hgξ⟩ := hrolle 3 (by omega) he₁_mem he₂_mem (he₁.2.trans he₂.1) hge₁ hge₂
  have hξ_ab : ξ ∈ Ioo a b :=
    ⟨hd₁.1.trans (he₁.1.trans hξ.1), hξ.2.trans (he₂.2.trans hd₃.2)⟩
  have hH4 : Polynomial.derivative^[4] H = 0 := by
    refine Polynomial.iterate_derivative_eq_zero ?_
    exact (natDegree_hermiteCubicPanelPoly_le ..).trans_lt (by norm_num)
  have hw4 : Polynomial.derivative^[4] wPoly = Polynomial.C 24 := by
    dsimp only [wPoly]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.derivative_add,
      Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.derivative_ofNat,
      Polynomial.C_ofNat, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  rw [hg_sub 4 le_rfl (hsub (Ioo_subset_Icc_self hξ_ab)), hH4, hw4, Polynomial.eval_zero,
    Polynomial.eval_C, sub_zero] at hgξ
  have hC : C = iteratedDeriv 4 f ξ / 24 := by linarith
  refine ⟨ξ, hξ_ab, ?_⟩
  have hval : f t - H.eval t = C * wPoly.eval t := by simp [C, div_mul_cancel₀ _ hw_pos.ne']
  rw [hermiteCubicPanel_def, hval, hC, hw_eval]; ring

/-- Sharp single-panel cubic Hermite error bound `(1 / 384) * M₄ * (b - a) ^ 4`. -/
theorem abs_sub_hermiteCubicPanel_le {f : ℝ → ℝ} {U : Set ℝ} {a b M₄ : ℝ}
    (hab : a < b) (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    (hM₄ : ∀ z ∈ Icc a b, |iteratedDeriv 4 f z| ≤ M₄) {t : ℝ} (ht : t ∈ Icc a b) :
    |f t - hermiteCubicPanel a b (f a) (f b) (deriv f a) (deriv f b) t| ≤
      (1 / 384 : ℝ) * M₄ * (b - a) ^ 4 := by
  have hM₄_nn : 0 ≤ M₄ := (abs_nonneg _).trans (hM₄ a (left_mem_Icc.mpr hab.le))
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · rw [hermiteCubicPanel_left, sub_self, abs_zero]; positivity
  rcases eq_or_lt_of_le ht.2 with rfl | htb
  · rw [hermiteCubicPanel_right hab.ne, sub_self, abs_zero]; positivity
  obtain ⟨ξ, hξ, heq⟩ := exists_sub_hermiteCubicPanel_eq hab hU hsub hf ⟨hat, htb⟩
  have hw : (t - a) ^ 2 * (b - t) ^ 2 ≤ (b - a) ^ 4 / 16 := by
    have hprod : (t - a) * (b - t) ≤ (b - a) ^ 2 / 4 := by nlinarith [sq_nonneg (2 * t - a - b)]
    have hnn : 0 ≤ (t - a) * (b - t) := mul_nonneg (sub_nonneg.mpr hat.le) (sub_nonneg.mpr htb.le)
    calc (t - a) ^ 2 * (b - t) ^ 2 = ((t - a) * (b - t)) ^ 2 := by ring
      _ ≤ ((b - a) ^ 2 / 4) ^ 2 := pow_le_pow_left₀ hnn hprod 2
      _ = (b - a) ^ 4 / 16 := by ring
  rw [heq, abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24),
    abs_of_nonneg (sq_nonneg (t - a)), abs_of_nonneg (sq_nonneg (b - t)),
    mul_assoc (|iteratedDeriv 4 f ξ| / 24)]
  calc |iteratedDeriv 4 f ξ| / 24 * ((t - a) ^ 2 * (b - t) ^ 2)
      ≤ M₄ / 24 * ((b - a) ^ 4 / 16) :=
        mul_le_mul (div_le_div_of_nonneg_right (hM₄ ξ (Ioo_subset_Icc_self hξ)) (by norm_num))
          hw (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (div_nonneg hM₄_nn (by norm_num))
    _ = (1 / 384 : ℝ) * M₄ * (b - a) ^ 4 := by ring

/-- Right-panel Taylor integral residual bound on `[a, b]`:
`|3 * (f b - f a) / (b - a) - 2 * f'(a) - f'(b) - (b - a) / 2 * f''(a)| ≤ M₄ / 24 * (b - a)^3`. -/
theorem abs_hermite_right_residual_le {f : ℝ → ℝ} {U : Set ℝ} {a b M₄ : ℝ}
    (hab : a < b) (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    (hM₄ : ∀ z ∈ Icc a b, |iteratedDeriv 4 f z| ≤ M₄) :
    |3 * (f b - f a) / (b - a) - 2 * deriv f a - deriv f b -
        (b - a) / 2 * iteratedDeriv 2 f a| ≤ M₄ / 24 * (b - a) ^ 3 := by
  have hh : 0 < b - a := sub_pos.mpr hab
  have huniq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hu : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hid_eq : ∀ {k : ℕ}, k ≤ 4 → ∀ z ∈ Icc a b,
      iteratedDerivWithin k f (Icc a b) z = iteratedDeriv k f z := fun hk z hz ↦
    iteratedDerivWithin_eq_iteratedDeriv huniq
      ((hf.contDiffAt (hU.mem_nhds (hsub hz))).of_le (mod_cast hk)) hz
  have hf_tay := taylor_integral_remainder (f := f) (x₀ := a) (x := b) (n := 3)
    (by simpa [hu] using hf.mono (hu ▸ hsub))
  rw [hu, taylor_within_apply] at hf_tay
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial,
    Nat.succ_eq_add_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one, smul_eq_mul, pow_zero, pow_one,
    mul_one, inv_one, one_mul] at hf_tay
  rw [hid_eq (by omega) a (left_mem_Icc.mpr hab.le),
    hid_eq (by omega) a (left_mem_Icc.mpr hab.le),
    hid_eq (by omega) a (left_mem_Icc.mpr hab.le),
    hid_eq (by omega) a (left_mem_Icc.mpr hab.le),
    iteratedDeriv_zero, iteratedDeriv_one] at hf_tay
  have hf1 : ContDiffOn ℝ 3 (deriv f) U := hf.deriv_of_isOpen hU (by norm_num)
  have hf'_eq : ∀ k ≤ 3, ∀ z ∈ Icc a b,
      iteratedDerivWithin k (deriv f) (Icc a b) z = iteratedDeriv (k + 1) f z := fun k hk z hz ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv huniq
      ((hf1.contDiffAt (hU.mem_nhds (hsub hz))).of_le (mod_cast hk)) hz, ← iteratedDeriv_succ']
  have hf'_tay := taylor_integral_remainder (f := deriv f) (x₀ := a) (x := b) (n := 2)
    (by simpa [hu] using hf1.mono (hu ▸ hsub))
  rw [hu, taylor_within_apply] at hf'_tay
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial,
    Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, smul_eq_mul, pow_zero, pow_one,
    mul_one, inv_one, one_mul] at hf'_tay
  rw [hf'_eq 0 (by omega) a (left_mem_Icc.mpr hab.le),
    hf'_eq 1 (by omega) a (left_mem_Icc.mpr hab.le),
    hf'_eq 2 (by omega) a (left_mem_Icc.mpr hab.le), iteratedDeriv_one] at hf'_tay
  norm_num at hf_tay hf'_tay
  have hf4_cont : ContinuousOn (iteratedDeriv 4 f) (Icc a b) :=
    continuousOn_iteratedDeriv_of_contDiffOn hU hsub hf le_rfl
  have hint1 : IntervalIntegrable (fun t ↦ ((b - t) ^ 3 / 6) * iteratedDeriv 4 f t) volume a b :=
    (((continuous_const.sub continuous_id).pow 3 |>.div_const 6).continuousOn.mul
      hf4_cont).intervalIntegrable_of_Icc hab.le
  have hint2 : IntervalIntegrable (fun t ↦ ((b - t) ^ 2 / 2) * iteratedDeriv 4 f t) volume a b :=
    (((continuous_const.sub continuous_id).pow 2 |>.div_const 2).continuousOn.mul
      hf4_cont).intervalIntegrable_of_Icc hab.le
  have hcongr1 : ∫ t in a..b, ((b - t) ^ 3 / 6) * iteratedDerivWithin 4 f (Icc a b) t =
      ∫ t in a..b, ((b - t) ^ 3 / 6) * iteratedDeriv 4 f t :=
    intervalIntegral.integral_congr fun t ht ↦ by rw [hid_eq le_rfl t (hu ▸ ht)]
  have hcongr2 : ∫ t in a..b, ((b - t) ^ 2 / 2) * iteratedDerivWithin 3 (deriv f) (Icc a b) t =
      ∫ t in a..b, ((b - t) ^ 2 / 2) * iteratedDeriv 4 f t :=
    intervalIntegral.integral_congr fun t ht ↦ by rw [hf'_eq 3 le_rfl t (hu ▸ ht)]
  have hres_eq : 3 * (f b - f a) / (b - a) - 2 * deriv f a - deriv f b -
      (b - a) / 2 * iteratedDeriv 2 f a =
      ∫ t in a..b, (-((t - a) * (b - t) ^ 2 / (2 * (b - a)))) * iteratedDeriv 4 f t := by
    have halg : 3 * (f b - f a) / (b - a) - 2 * deriv f a - deriv f b -
        (b - a) / 2 * iteratedDeriv 2 f a =
        (3 / (b - a)) * (f b - (f a + (b - a) * deriv f a +
          1 / 2 * (b - a) ^ 2 * iteratedDeriv 2 f a +
          1 / 6 * (b - a) ^ 3 * iteratedDeriv 3 f a)) -
        (deriv f b - (deriv f a + (b - a) * iteratedDeriv 2 f a +
          1 / 2 * (b - a) ^ 2 * iteratedDeriv 3 f a)) := by
      field_simp [hh.ne']; ring
    rw [halg, hf_tay, hf'_tay, hcongr1, hcongr2, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hint1.const_mul _) hint2]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    field_simp [hh.ne']; ring
  have hker_int : ∫ t in a..b, (t - a) * (b - t) ^ 2 / (2 * (b - a)) = (b - a) ^ 3 / 24 := by
    have hF : ∀ t ∈ uIcc a b, HasDerivAt
        (fun s ↦ ((b - s) ^ 4 / 4 - (b - a) * (b - s) ^ 3 / 3) / (2 * (b - a)))
        ((t - a) * (b - t) ^ 2 / (2 * (b - a))) t := fun t _ ↦ by
      have h4 : HasDerivAt (fun s : ℝ ↦ (b - s) ^ 4 / 4) (-(b - t) ^ 3) t := by
        have hd := (((hasDerivAt_const t b).sub (hasDerivAt_id t)).pow 4).div_const 4
        exact hd.congr_deriv (by simp; ring)
      have h3 : HasDerivAt (fun s : ℝ ↦ (b - a) * (b - s) ^ 3 / 3)
          (-(b - a) * (b - t) ^ 2) t := by
        have hd :=
          ((((hasDerivAt_const t b).sub (hasDerivAt_id t)).pow 3).const_mul (b - a)).div_const 3
        exact hd.congr_deriv (by simp; ring)
      exact ((h4.sub h3).div_const (2 * (b - a))).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (((((continuous_id.sub continuous_const).mul
        ((continuous_const.sub continuous_id).pow 2))).div_const _).intervalIntegrable a b)]
    field_simp [hh.ne']; ring
  rw [hres_eq]
  calc |∫ t in a..b, (-((t - a) * (b - t) ^ 2 / (2 * (b - a)))) * iteratedDeriv 4 f t|
      ≤ ∫ t in a..b, |(-((t - a) * (b - t) ^ 2 / (2 * (b - a)))) * iteratedDeriv 4 f t| :=
        intervalIntegral.abs_integral_le_integral_abs hab.le
    _ ≤ ∫ t in a..b, M₄ * ((t - a) * (b - t) ^ 2 / (2 * (b - a))) := by
        refine intervalIntegral.integral_mono_on hab.le ?_ ?_ fun t ht ↦ ?_
        · exact ((((continuous_id.sub continuous_const).mul
            ((continuous_const.sub continuous_id).pow 2)).div_const _).neg.continuousOn.mul
            hf4_cont).abs.intervalIntegrable_of_Icc hab.le
        · exact (continuousOn_const.mul (((continuous_id.sub continuous_const).mul
            ((continuous_const.sub continuous_id).pow 2)).div_const _).continuousOn
            ).intervalIntegrable_of_Icc hab.le
        · have hker_nn : 0 ≤ (t - a) * (b - t) ^ 2 / (2 * (b - a)) :=
            div_nonneg (mul_nonneg (sub_nonneg.mpr ht.1) (sq_nonneg _)) (by positivity)
          rw [abs_mul, abs_neg, abs_of_nonneg hker_nn, mul_comm M₄]
          exact mul_le_mul_of_nonneg_left (hM₄ t ht) hker_nn
    _ = M₄ * ∫ t in a..b, (t - a) * (b - t) ^ 2 / (2 * (b - a)) :=
        intervalIntegral.integral_const_mul _ _
    _ = M₄ / 24 * (b - a) ^ 3 := by rw [hker_int]; ring

/-- Left-panel Taylor integral residual bound on `[a, b]`:
`|3 * (f b - f a) / (b - a) - f'(a) - 2 * f'(b) + (b - a) / 2 * f''(b)| ≤ M₄ / 24 * (b - a)^3`. -/
theorem abs_hermite_left_residual_le {f : ℝ → ℝ} {U : Set ℝ} {a b M₄ : ℝ}
    (hab : a < b) (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    (hM₄ : ∀ z ∈ Icc a b, |iteratedDeriv 4 f z| ≤ M₄) :
    |3 * (f b - f a) / (b - a) - deriv f a - 2 * deriv f b +
        (b - a) / 2 * iteratedDeriv 2 f b| ≤ M₄ / 24 * (b - a) ^ 3 := by
  let g : ℝ → ℝ := fun u ↦ f (-u)
  let U' : Set ℝ := Neg.neg ⁻¹' U
  have hU' : IsOpen U' := continuous_neg.isOpen_preimage U hU
  have hsub' : Icc (-b) (-a) ⊆ U' := fun u hu ↦ hsub ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hg : ContDiffOn ℝ 4 g U' := hf.comp contDiff_neg.contDiffOn fun _ hu ↦ hu
  have hM₄' : ∀ z ∈ Icc (-b) (-a), |iteratedDeriv 4 g z| ≤ M₄ := fun z hz ↦ by
    have h4 : iteratedDeriv 4 g z = iteratedDeriv 4 f (-z) := by
      simp [g, iteratedDeriv_comp_neg]; norm_num
    rw [h4]
    exact hM₄ (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hbound := abs_hermite_right_residual_le (neg_lt_neg hab) hU' hsub' hg hM₄'
  have hd_eq : ∀ z ∈ Icc a b, deriv g (-z) = -deriv f z := fun z hz ↦ by
    have hfd : DifferentiableAt ℝ f z :=
      (hf.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt (by norm_num)
    exact ((hfd.hasDerivAt.comp_of_eq (-z) (hasDerivAt_neg (-z)) (neg_neg z).symm).congr_deriv
      (by ring)).deriv
  have hd2_eq : iteratedDeriv 2 g (-b) = iteratedDeriv 2 f b := by
    simp [g, iteratedDeriv_comp_neg]
  rw [hd_eq b (right_mem_Icc.mpr hab.le), hd_eq a (left_mem_Icc.mpr hab.le), hd2_eq] at hbound
  have heq : 3 * (g (-a) - g (-b)) / (-a - -b) - 2 * (-deriv f b) - (-deriv f a) -
      (-a - -b) / 2 * iteratedDeriv 2 f b =
      -(3 * (f b - f a) / (b - a) - deriv f a - 2 * deriv f b +
        (b - a) / 2 * iteratedDeriv 2 f b) := by
    dsimp only [g]; rw [neg_neg, neg_neg, show -a - -b = b - a by ring]; ring
  rw [heq, abs_neg, show -a - -b = b - a by ring] at hbound
  exact hbound

/-- Uniform `O(h^3)` nodal slope error bound for clamped cubic spline interpolation:
`|f'(x k) - s'(x k)| ≤ M₄ / 24 * h ^ 3` at every node `k : Fin (N + 1)`. -/
theorem abs_deriv_sub_splineSlopes_le {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) {f : ℝ → ℝ} {U : Set ℝ} {M₄ h : ℝ}
    (hU : IsOpen U) (hsub : Icc (x 0) (x (Fin.last N)) ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    (hM₄ : ∀ z ∈ Icc (x 0) (x (Fin.last N)), |iteratedDeriv 4 f z| ≤ M₄)
    (hh : ∀ i : Fin N, x i.succ - x i.castSucc ≤ h) (k : Fin (N + 1)) :
    |deriv f (x k) - extendSlopes (deriv f (x 0)) (deriv f (x (Fin.last N)))
        (splineSlopes x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last N)))) k| ≤
      M₄ / 24 * h ^ 3 := by
  have hM₄_nn : 0 ≤ M₄ := (abs_nonneg _).trans (hM₄ (x 0) (left_mem_Icc.mpr
    (hx.monotone (Fin.zero_le _))))
  have hh_pos : 0 < h := (sub_pos.mpr (hx (⟨0, hN⟩ : Fin N).castSucc_lt_succ)).trans_le
    (hh ⟨0, hN⟩)
  let mInt_f : Fin (N - 1) → ℝ := fun j ↦ deriv f (x ⟨j.1 + 1, by omega⟩)
  let mInt_s := splineSlopes x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last N)))
  let e := mInt_f - mInt_s
  have hres : ∀ j : Fin (N - 1), |(splineSlopeOperator x e) j| ≤ M₄ / 24 * h ^ 3 := fun j ↦ by
    let xL := x ⟨j.1, by omega⟩
    let xM := x ⟨j.1 + 1, by omega⟩
    let xR := x ⟨j.1 + 2, by omega⟩
    have hxLM : xL < xM := hx (Fin.lt_def.mpr (by simp))
    have hxMR : xM < xR := hx (Fin.lt_def.mpr (by simp))
    have hI_L : Icc xL xM ⊆ Icc (x 0) (x (Fin.last N)) :=
      Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
    have hI_R : Icc xM xR ⊆ Icc (x 0) (x (Fin.last N)) :=
      Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
    have hL := abs_hermite_left_residual_le hxLM hU (hI_L.trans hsub) hf
      (fun z hz ↦ hM₄ z (hI_L hz))
    have hR := abs_hermite_right_residual_le hxMR hU (hI_R.trans hsub) hf
      (fun z hz ↦ hM₄ z (hI_R hz))
    have hm_f : ∀ a : Fin (N + 1), deriv f (x a) =
        extendSlopes 0 0 mInt_f a +
          extendSlopes (deriv f (x 0)) (deriv f (x (Fin.last N))) (0 : Fin (N - 1) → ℝ) a := by
      intro a
      by_cases ha0 : a.1 = 0
      · obtain rfl : a = 0 := Fin.ext ha0; simp
      · by_cases haN : a.1 = N
        · obtain rfl : a = Fin.last N := Fin.ext haN; simp [extendSlopes_last hN]
        · simp only [extendSlopes_def, ha0, ↓reduceDIte, haN, Pi.zero_apply, add_zero]
          exact congrArg (fun idx ↦ deriv f (x idx)) (Fin.ext (by simp; omega))
    have hop_e : (splineSlopeOperator x e) j =
        (splineSlopeOperator x mInt_f) j -
          splineSlopeRHS x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last N))) j := by
      rw [show e = mInt_f - mInt_s from rfl, map_sub, Pi.sub_apply,
        splineSlopeOperator_splineSlopes hx]
    have hmu := splineSlopeMu_pos hx j
    have hlam := splineSlopeLambda_pos hx j
    have hsum := splineSlopeMu_add_splineSlopeLambda hx j
    have hcancel : splineSlopeMu x j * (xM - xL) - splineSlopeLambda x j * (xR - xM) = 0 := by
      have hT : xR - xL ≠ 0 := (sub_pos.mpr (hxLM.trans hxMR)).ne'
      simp only [splineSlopeMu_def, splineSlopeLambda_def, xL, xM, xR]
      field_simp [hT]; ring
    have hid : (splineSlopeOperator x e) j =
        -splineSlopeMu x j * (3 * (f xM - f xL) / (xM - xL) - deriv f xL - 2 * deriv f xM +
            (xM - xL) / 2 * iteratedDeriv 2 f xM) -
          splineSlopeLambda x j * (3 * (f xR - f xM) / (xR - xM) - 2 * deriv f xM - deriv f xR -
            (xR - xM) / 2 * iteratedDeriv 2 f xM) := by
      rw [hop_e, splineSlopeOperator_apply, splineSlopeRHS_apply]
      have h0 := hm_f ⟨j.1, by omega⟩
      have h2 := hm_f ⟨j.1 + 2, by omega⟩
      dsimp only [xL, xM, xR, mInt_f, Function.comp_apply] at h0 h2 ⊢
      linear_combination
        -(splineSlopeMu x j * h0) - (splineSlopeLambda x j * h2) -
          (2 * deriv f xM) * hsum + (iteratedDeriv 2 f xM / 2) * hcancel
    have hhL : xM - xL ≤ h := hh ⟨j.1, by omega⟩
    have hhR : xR - xM ≤ h := hh ⟨j.1 + 1, by omega⟩
    rw [hid]
    calc |-splineSlopeMu x j * (3 * (f xM - f xL) / (xM - xL) - deriv f xL - 2 * deriv f xM +
              (xM - xL) / 2 * iteratedDeriv 2 f xM) -
            splineSlopeLambda x j * (3 * (f xR - f xM) / (xR - xM) - 2 * deriv f xM - deriv f xR -
              (xR - xM) / 2 * iteratedDeriv 2 f xM)|
        ≤ splineSlopeMu x j * |3 * (f xM - f xL) / (xM - xL) - deriv f xL - 2 * deriv f xM +
              (xM - xL) / 2 * iteratedDeriv 2 f xM| +
            splineSlopeLambda x j * |3 * (f xR - f xM) / (xR - xM) - 2 * deriv f xM - deriv f xR -
              (xR - xM) / 2 * iteratedDeriv 2 f xM| :=
          (abs_sub _ _).trans_eq (by
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos hmu, abs_of_pos hlam])
      _ ≤ splineSlopeMu x j * (M₄ / 24 * (xM - xL) ^ 3) +
            splineSlopeLambda x j * (M₄ / 24 * (xR - xM) ^ 3) :=
          add_le_add (mul_le_mul_of_nonneg_left hL hmu.le) (mul_le_mul_of_nonneg_left hR hlam.le)
      _ ≤ splineSlopeMu x j * (M₄ / 24 * h ^ 3) + splineSlopeLambda x j * (M₄ / 24 * h ^ 3) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (sub_nonneg.mpr hxLM.le) hhL 3)
              (div_nonneg hM₄_nn (by norm_num))) hmu.le)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (sub_nonneg.mpr hxMR.le) hhR 3)
              (div_nonneg hM₄_nn (by norm_num))) hlam.le)
      _ = M₄ / 24 * h ^ 3 := by rw [← add_mul, hsum, one_mul]
  by_cases hk0 : k.1 = 0
  · obtain rfl : k = 0 := Fin.ext hk0
    rw [extendSlopes_zero, sub_self, abs_zero]; positivity
  · by_cases hkN : k.1 = N
    · obtain rfl : k = Fin.last N := Fin.ext hkN
      rw [extendSlopes_last hN, sub_self, abs_zero]; positivity
    · let j : Fin (N - 1) := ⟨k.1 - 1, by omega⟩
      have hk_eq : k = ⟨j.1 + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [hk_eq, extendSlopes_interior]
      exact abs_le_of_forall_abs_splineSlopeOperator_le hx e hres j

/-- **Hall--Meyer (1976) $5 / 384$ uniform $C^4$ error bound**: any `s` satisfying
`IsClampedCubicSplineOn x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last N))) s` approximates `f`
uniformly on `[x 0, x (Fin.last N)]` with error at most `(5 / 384) * M₄ * h ^ 4`. -/
theorem abs_sub_clampedCubicSpline_le {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) {f s : ℝ → ℝ} {U : Set ℝ} {M₄ h : ℝ}
    (hU : IsOpen U) (hsub : Icc (x 0) (x (Fin.last N)) ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    (hM₄ : ∀ z ∈ Icc (x 0) (x (Fin.last N)), |iteratedDeriv 4 f z| ≤ M₄)
    (hh : ∀ i : Fin N, x i.succ - x i.castSucc ≤ h)
    (hs : IsClampedCubicSplineOn x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last N))) s)
    {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last N))) :
    |f t - s t| ≤ (5 / 384 : ℝ) * M₄ * h ^ 4 := by
  have hM₄_nn : 0 ≤ M₄ := (abs_nonneg _).trans (hM₄ (x 0) (left_mem_Icc.mpr
    (hx.monotone (Fin.zero_le _))))
  obtain ⟨i, hi⟩ := exists_panel_mem_Icc hN x ht
  have hxi : x i.castSucc < x i.succ := hx i.castSucc_lt_succ
  have hhi : x i.succ - x i.castSucc ≤ h := hh i
  have hhi_pos : 0 < x i.succ - x i.castSucc := sub_pos.mpr hxi
  have hI_i : Icc (x i.castSucc) (x i.succ) ⊆ Icc (x 0) (x (Fin.last N)) :=
    Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
  let m_s := extendSlopes (deriv f (x 0)) (deriv f (x (Fin.last N)))
    (splineSlopes x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last N))))
  have hs_eq : s t = hermiteCubicPanel (x i.castSucc) (x i.succ) (f (x i.castSucc))
      (f (x i.succ)) (m_s i.castSucc) (m_s i.succ) t := by
    rw [eqOn_of_isClampedCubicSplineOn hN hx hs ht, clampedCubicSpline_def]
    exact piecewiseCubicHermite_eq_panel hN hx (f ∘ x) m_s i hi
  let H_t := hermiteCubicPanel (x i.castSucc) (x i.succ) (f (x i.castSucc))
    (f (x i.succ)) (deriv f (x i.castSucc)) (deriv f (x i.succ)) t
  have h1 : |f t - H_t| ≤ (1 / 384 : ℝ) * M₄ * (x i.succ - x i.castSucc) ^ 4 :=
    abs_sub_hermiteCubicPanel_le hxi hU (hI_i.trans hsub) hf (fun z hz ↦ hM₄ z (hI_i hz)) hi
  have hm0 := abs_deriv_sub_splineSlopes_le hN hx hU hsub hf hM₄ hh i.castSucc
  have hm1 := abs_deriv_sub_splineSlopes_le hN hx hU hsub hf hM₄ hh i.succ
  have h2 : |H_t - s t| ≤ (x i.succ - x i.castSucc) / 4 * (M₄ / 24 * h ^ 3) := by
    rw [hs_eq]
    refine (abs_sub_hermiteCubicPanel_of_slopes_le hxi (f (x i.castSucc)) (f (x i.succ))
      (deriv f (x i.castSucc)) (deriv f (x i.succ)) (m_s i.castSucc) (m_s i.succ) hi).trans ?_
    exact mul_le_mul_of_nonneg_left (max_le hm0 hm1) (by linarith)
  have hA : (1 / 384 : ℝ) * M₄ * (x i.succ - x i.castSucc) ^ 4 ≤ (1 / 384 : ℝ) * M₄ * h ^ 4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hhi_pos.le hhi 4) (by positivity)
  have hB : (x i.succ - x i.castSucc) / 4 * (M₄ / 24 * h ^ 3) ≤ h / 4 * (M₄ / 24 * h ^ 3) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hhi (by norm_num))
      (mul_nonneg (div_nonneg hM₄_nn (by norm_num)) (pow_nonneg (hhi_pos.le.trans hhi) 3))
  calc |f t - s t| = |(f t - H_t) + (H_t - s t)| := by ring_nf
    _ ≤ |f t - H_t| + |H_t - s t| := abs_add_le _ _
    _ ≤ (1 / 384 : ℝ) * M₄ * (x i.succ - x i.castSucc) ^ 4 +
          (x i.succ - x i.castSucc) / 4 * (M₄ / 24 * h ^ 3) := add_le_add h1 h2
    _ ≤ (1 / 384 : ℝ) * M₄ * h ^ 4 + h / 4 * (M₄ / 24 * h ^ 3) := add_le_add hA hB
    _ = (5 / 384 : ℝ) * M₄ * h ^ 4 := by ring

/-- Hall--Meyer $5 / 384$ uniform $C^4$ error bound specialized to `clampedCubicSplineFn x f`. -/
theorem abs_sub_clampedCubicSplineFn_le {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) {f : ℝ → ℝ} {U : Set ℝ} {M₄ h : ℝ}
    (hU : IsOpen U) (hsub : Icc (x 0) (x (Fin.last N)) ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    (hM₄ : ∀ z ∈ Icc (x 0) (x (Fin.last N)), |iteratedDeriv 4 f z| ≤ M₄)
    (hh : ∀ i : Fin N, x i.succ - x i.castSucc ≤ h)
    {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last N))) :
    |f t - clampedCubicSplineFn x f t| ≤ (5 / 384 : ℝ) * M₄ * h ^ 4 :=
  abs_sub_clampedCubicSpline_le hN hx hU hsub hf hM₄ hh
    (isClampedCubicSplineOn_clampedCubicSpline hN hx _ _ _) ht

/-- Hall--Meyer $5 / 384$ uniform $C^4$ error bound for globally `C^4` functions. -/
theorem abs_sub_clampedCubicSplineFn_le_of_contDiff {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) {f : ℝ → ℝ} {M₄ h : ℝ} (hf : ContDiff ℝ 4 f)
    (hM₄ : ∀ z ∈ Icc (x 0) (x (Fin.last N)), |iteratedDeriv 4 f z| ≤ M₄)
    (hh : ∀ i : Fin N, x i.succ - x i.castSucc ≤ h)
    {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last N))) :
    |f t - clampedCubicSplineFn x f t| ≤ (5 / 384 : ℝ) * M₄ * h ^ 4 :=
  abs_sub_clampedCubicSplineFn_le hN hx isOpen_univ (subset_univ _) hf.contDiffOn hM₄ hh ht

end HallMeyer

/-! ### 2. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- 1-panel (`N = 1`) sharpness witness on `[0, 1]` for `f(t) = t^4`: `M₄ = 24`, the clamped cubic
spline interpolant vanishes at `1 / 2`, and `|f(1 / 2) - s(1 / 2)| = 1 / 16`, attaining the local
Hermite constant `(1 / 384) * 24 * 1 ^ 4 = 1 / 16` and satisfying `(5 / 384) * 24 * 1 ^ 4 = 5 / 16`.
-/
theorem clampedCubicSplineFn_onePanel_quartic_witness :
    let x : Fin 2 → ℝ := fun k ↦ (k : ℝ)
    let f : ℝ → ℝ := fun t ↦ t ^ 4
    StrictMono x ∧
      (∀ z ∈ Icc (x 0) (x (Fin.last 1)), |iteratedDeriv 4 f z| ≤ 24) ∧
      clampedCubicSplineFn x f (1 / 2) = 0 ∧
      |f (1 / 2) - clampedCubicSplineFn x f (1 / 2)| = 1 / 16 ∧
      (1 / 16 : ℝ) = (1 / 384 : ℝ) * 24 * 1 ^ 4 ∧
      |f (1 / 2) - clampedCubicSplineFn x f (1 / 2)| ≤ (5 / 384 : ℝ) * 24 * 1 ^ 4 := by
  intro x f
  have hx : StrictMono x := fun a b hab ↦ Nat.cast_lt.mpr (Fin.lt_def.mp hab)
  have hM : ∀ z ∈ Icc (x 0) (x (Fin.last 1)), |iteratedDeriv 4 f z| ≤ 24 := fun z _ ↦ by
    rw [show f = (· ^ 4) from rfl, iteratedDeriv_pow]; norm_num
  have hd0 : deriv f (x 0) = 0 := by simp [f, x]
  have hd1 : deriv f (x (Fin.last 1)) = 4 := by simp [f, x]
  have hs : clampedCubicSplineFn x f (1 / 2) = 0 := by
    rw [clampedCubicSplineFn_def, clampedCubicSpline_def,
      piecewiseCubicHermite_eq_panel (le_refl 1) hx _ _ (0 : Fin 1) (by simp [x]; norm_num)]
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, extendSlopes_zero,
      show (1 : Fin 2) = Fin.last 1 from rfl, extendSlopes_last (le_refl 1), hd0, hd1,
      hermiteCubicPanel_def, hermiteCubicPanelPoly_def, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Function.comp_apply, f, x]
    norm_num
  refine ⟨hx, hM, hs, ?_, by norm_num, ?_⟩ <;> [norm_num [f, hs]; norm_num [f, hs]]

/-- 2-panel (`N = 2`) cubic exactness witness on `[0, 1, 2]` for `p(t) = t^3`. -/
theorem clampedCubicSplineFn_twoPanel_cubic_witness :
    let x : Fin 3 → ℝ := fun k ↦ (k : ℝ)
    StrictMono x ∧
      EqOn (clampedCubicSplineFn x (fun t ↦ t ^ 3)) (fun t ↦ t ^ 3) (Icc 0 2) := by
  intro x
  have hx : StrictMono x := fun a b hab ↦ Nat.cast_lt.mpr (Fin.lt_def.mp hab)
  have hdeg : (Polynomial.X ^ 3 : ℝ[X]).natDegree ≤ 3 := by simp
  refine ⟨hx, fun t ht ↦ ?_⟩
  have h := clampedCubicSplineFn_eqOn_of_natDegree_le_three (by omega : 1 ≤ 2) hx hdeg
    (by simpa [x] using ht)
  simpa using h

/-- 2-panel (`N = 2`) quartic error witness on `[0, 1, 2]` for `f(t) = t^4`: `s` is a genuine
`IsClampedCubicSplineOn` interpolant with strictly positive error `1 / 16 > 0` at `1 / 2` bounded by
`(5 / 384) * 24 * 1 ^ 4 = 5 / 16`. -/
theorem clampedCubicSplineFn_twoPanel_quartic_witness :
    let x : Fin 3 → ℝ := fun k ↦ (k : ℝ)
    let f : ℝ → ℝ := fun t ↦ t ^ 4
    StrictMono x ∧
      IsClampedCubicSplineOn x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last 2)))
        (clampedCubicSplineFn x f) ∧
      0 < |f (1 / 2) - clampedCubicSplineFn x f (1 / 2)| ∧
      |f (1 / 2) - clampedCubicSplineFn x f (1 / 2)| ≤ (5 / 384 : ℝ) * 24 * 1 ^ 4 := by
  intro x f
  have hx : StrictMono x := fun a b hab ↦ Nat.cast_lt.mpr (Fin.lt_def.mp hab)
  have hd0 : deriv f (x 0) = 0 := by simp [f, x]
  have hd2 : deriv f (x (Fin.last 2)) = 32 := by
    have h := (hasDerivAt_pow 4 (x (Fin.last 2))).deriv
    simp [f, x] at h ⊢; linarith
  have hsol : splineSlopes x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last 2))) = fun _ ↦ 4 := by
    refine (eq_splineSlopes_of_splineSlopeOperator_eq hx ?_).symm
    ext j; fin_cases j
    rw [splineSlopeOperator_apply, splineSlopeRHS_apply, hd0, hd2]
    simp [splineSlopeMu_def, splineSlopeLambda_def, extendSlopes_def, f, x]
    norm_num
  have hs : clampedCubicSplineFn x f (1 / 2) = 0 := by
    rw [clampedCubicSplineFn_def, clampedCubicSpline_def,
      piecewiseCubicHermite_eq_panel (by omega : 1 ≤ 2) hx _ _ (0 : Fin 2)
        (by simp [x]; norm_num)]
    have h0 : extendSlopes (deriv f (x 0)) (deriv f (x (Fin.last 2)))
        (splineSlopes x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last 2)))) (0 : Fin 2).castSucc =
        0 := by simp [hd0]
    have h1 : extendSlopes (deriv f (x 0)) (deriv f (x (Fin.last 2)))
        (splineSlopes x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last 2)))) (0 : Fin 2).succ =
        4 := by
      have hsuc : (0 : Fin 2).succ = ⟨(0 : Fin 1).1 + 1, by omega⟩ := Fin.ext rfl
      rw [hsuc, extendSlopes_interior, hsol]
    rw [h0, h1]
    simp [hermiteCubicPanel_def, hermiteCubicPanelPoly_def, f, x]
    norm_num
  refine ⟨hx, isClampedCubicSplineOn_clampedCubicSpline (by omega : 1 ≤ 2) hx _ _ _, ?_, ?_⟩ <;>
    norm_num [f, hs]

/-- Asymmetric 2-panel witness on `[0, 1, 3]` for `f(t) = t^4` demonstrating nontrivial interior
slope discrepancy `|f'(1) - s'(1)| = 1 > 0` within the `M₄ / 24 * h^3 = 8` bound. -/
theorem clampedCubicSplineFn_twoPanel_asymmetric_witness :
    let x : Fin 3 → ℝ := fun k ↦ if k.1 = 0 then 0 else if k.1 = 1 then 1 else 3
    let f : ℝ → ℝ := fun t ↦ t ^ 4
    StrictMono x ∧
      splineSlopes x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last 2))) 0 = 3 ∧
      |deriv f (x 1) -
        splineSlopes x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last 2))) 0| = 1 ∧
      (1 : ℝ) ≤ 24 / 24 * 2 ^ 3 := by
  intro x f
  have hx : StrictMono x := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [Fin.lt_def, x]
  have hd0 : deriv f (x 0) = 0 := by simp [f, x]
  have hd1 : deriv f (x 1) = 4 := by simp [f, x]
  have hd2 : deriv f (x (Fin.last 2)) = 108 := by
    have h := (hasDerivAt_pow 4 (x (Fin.last 2))).deriv
    simp [f, x] at h ⊢; linarith
  have hsol : splineSlopes x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last 2))) = fun _ ↦ 3 := by
    refine (eq_splineSlopes_of_splineSlopeOperator_eq hx ?_).symm
    ext j; fin_cases j
    rw [splineSlopeOperator_apply, splineSlopeRHS_apply, hd0, hd2]
    simp [splineSlopeMu_def, splineSlopeLambda_def, extendSlopes_def, f, x]
    norm_num
  refine ⟨hx, by rw [hsol], ?_, by norm_num⟩
  rw [hd1, hsol]
  norm_num

end Witnesses

end NumericalAnalysis

