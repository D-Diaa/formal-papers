module

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Nonlinear Scalar ODE Comparison Theorems

Forward and backward, nonstrict and strict comparison theorems for one-sided and two-sided
Lipschitz scalar differential inequalities `φ₁'(t) ≤ F(t, φ₁(t))` and `F(t, φ₂(t)) ≤ φ₂'(t)` on
compact intervals `[a, b]`:

1. Forward nonstrict comparison under one-sided upper Lipschitz bounds
   (`ODE.ode_comparison_le_of_le`).
2. Forward strict comparison from strict initial separation (`ODE.ode_comparison_lt_of_lt`) or
   strict interior differential inequality (`ODE.ode_comparison_lt_of_le_of_strict`).
3. Backward nonstrict and strict comparison from right-endpoint separation
   (`ODE.ode_comparison_ge_of_backward`, `ODE.ode_comparison_gt_of_backward`).
4. Positive witness and sharpness counterexample without the Lipschitz hypothesis
   (`ODE.exists_ode_comparison_witness`, `ODE.exists_ode_comparison_nonLipschitz_counterexample`).

## Main declarations

- `ODE.ode_comparison_le_of_le`
- `ODE.ode_comparison_lt_of_lt`
- `ODE.ode_comparison_lt_of_le_of_strict`
- `ODE.ode_comparison_ge_of_backward`
- `ODE.ode_comparison_gt_of_backward`
- `ODE.exists_ode_comparison_witness`
- `ODE.exists_ode_comparison_nonLipschitz_counterexample`
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace ODE

/-- **Forward nonstrict scalar ODE comparison on `[a, b]`.**
Under a one-sided upper Lipschitz bound on `F(t, ·)`, if `φ₁' ≤ F(·, φ₁)` and `F(·, φ₂) ≤ φ₂'`
on `(a, b)` with `φ₁ a ≤ φ₂ a`, then `φ₁ t ≤ φ₂ t` for all `t ∈ [a, b]`. -/
theorem ode_comparison_le_of_le {a b K : ℝ} {F : ℝ → ℝ → ℝ} {φ₁ φ₂ φ₁' φ₂' : ℝ → ℝ}
    (hK : 0 ≤ K) (hφ₁ : ContinuousOn φ₁ (Icc a b)) (hφ₂ : ContinuousOn φ₂ (Icc a b))
    (hφ₁' : ∀ t ∈ Ioo a b, HasDerivAt φ₁ (φ₁' t) t) (hφ₂' : ∀ t ∈ Ioo a b, HasDerivAt φ₂ (φ₂' t) t)
    (hF_lip : ∀ t ∈ Ioo a b, ∀ y₁ y₂, y₂ ≤ y₁ → F t y₁ - F t y₂ ≤ K * (y₁ - y₂))
    (h₁_le : ∀ t ∈ Ioo a b, φ₁' t ≤ F t (φ₁ t)) (h₂_ge : ∀ t ∈ Ioo a b, F t (φ₂ t) ≤ φ₂' t)
    (hinit : φ₁ a ≤ φ₂ a) :
    ∀ t ∈ Icc a b, φ₁ t ≤ φ₂ t := by
  intro t ht
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with hab | hab
  · rwa [show t = a by linarith [ht.1, ht.2]]
  let d : ℝ → ℝ := fun s ↦ φ₁ s - φ₂ s; let f : ℝ → ℝ := fun s ↦ max (d s) 0
  have hd_c : ContinuousOn d (Icc a b) := hφ₁.sub hφ₂
  have hf_c : ContinuousOn f (Icc a b) :=
    continuous_max.comp_continuousOn (hd_c.prodMk continuousOn_const)
  have hf_a : f a = 0 := max_eq_right (sub_nonpos.mpr hinit)
  have hgr_sub : ∀ a' ∈ Ioo a b, ∀ s ∈ Icc a' b, f s ≤ f a' * exp (K * (s - a')) := by
    intro a' ha' s hs
    have hslope : ∀ x ∈ Ico a' b, ∀ r : ℝ, K * f x < r →
        ∃ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (f z - f x) < r := fun x hx r hr ↦ by
      have hx_i : x ∈ Ioo a b := ⟨ha'.1.trans_le hx.1, hx.2⟩
      have hr_pos : 0 < r := (mul_nonneg hK (le_max_right _ _)).trans_lt hr
      rcases lt_or_ge (d x) 0 with hdx | hdx
      · refine (((hd_c.continuousAt (Icc_mem_nhds hx_i.1 hx_i.2)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi x)) |>.eventually (gt_mem_nhds hdx)).mono fun z hz ↦
            ?_).frequently
        simpa only [f, max_eq_right hz.le, max_eq_right hdx.le, sub_zero, mul_zero] using hr_pos
      · have hfx : f x = d x := max_eq_left hdx
        have hd'_le : φ₁' x - φ₂' x ≤ K * f x := (sub_le_sub (h₁_le x hx_i) (h₂_ge x hx_i)).trans
          (by rw [hfx]; exact hF_lip x hx_i _ _ (sub_nonneg.mp hdx))
        refine ((((hφ₁' x hx_i).sub (hφ₂' x hx_i)).hasDerivWithinAt.liminf_right_slope_le
          (hd'_le.trans_lt hr)).and_eventually self_mem_nhdsWithin).mono fun z ⟨hz, hxz⟩ ↦ ?_
        rcases le_or_gt 0 (d z) with hdz | hdz
        · simpa only [slope_def_module, smul_eq_mul, f, max_eq_left hdz, hfx, d, Pi.sub_apply]
            using hz
        · have hfz : f z = 0 := max_eq_right hdz.le
          exact (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (sub_pos.mpr hxz)).le
            (by linarith [le_max_right (d x) 0])).trans_lt hr_pos
    simpa only [gronwallBound_ε0] using le_gronwallBound_of_liminf_deriv_right_le (f := f)
      (f' := fun x ↦ K * f x) (δ := f a') (K := K) (ε := 0)
      (hf_c.mono (Icc_subset_Icc_left ha'.1.le)) hslope le_rfl (fun _ _ ↦ (add_zero _).ge) s hs
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · exact hinit
  · have htend : Tendsto (fun a' ↦ f a' * exp (K * (t - a'))) (𝓝[>] a)
        (𝓝 (f a * exp (K * (t - a)))) :=
      ((hf_c a ⟨le_rfl, hab.le⟩).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hab))).mul
        (((continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_id))).continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
    have hft := ge_of_tendsto htend (by
      filter_upwards [Ioo_mem_nhdsGT hgt] with a' ha'
      exact hgr_sub a' ⟨ha'.1, ha'.2.trans_le ht.2⟩ t ⟨ha'.2.le, ht.2⟩)
    rw [hf_a, zero_mul] at hft; exact sub_nonpos.mp ((le_max_left (d t) 0).trans hft)

/-- **Forward strict scalar ODE comparison from strict initial separation on `[a, b]`.** -/
theorem ode_comparison_lt_of_lt {a b K : ℝ} {F : ℝ → ℝ → ℝ} {φ₁ φ₂ φ₁' φ₂' : ℝ → ℝ}
    (hK : 0 ≤ K) (hφ₁ : ContinuousOn φ₁ (Icc a b)) (hφ₂ : ContinuousOn φ₂ (Icc a b))
    (hφ₁' : ∀ t ∈ Ioo a b, HasDerivAt φ₁ (φ₁' t) t) (hφ₂' : ∀ t ∈ Ioo a b, HasDerivAt φ₂ (φ₂' t) t)
    (hF_lip : ∀ t ∈ Ioo a b, ∀ y₁ y₂, |F t y₁ - F t y₂| ≤ K * |y₁ - y₂|)
    (h₁_le : ∀ t ∈ Ioo a b, φ₁' t ≤ F t (φ₁ t)) (h₂_ge : ∀ t ∈ Ioo a b, F t (φ₂ t) ≤ φ₂' t)
    (hinit : φ₁ a < φ₂ a) :
    ∀ t ∈ Icc a b, φ₁ t < φ₂ t := by
  have hle := ode_comparison_le_of_le hK hφ₁ hφ₂ hφ₁' hφ₂'
    (fun t ht y₁ y₂ hy ↦ (le_abs_self _).trans <| by
      simpa only [abs_of_nonneg (sub_nonneg.mpr hy)] using hF_lip t ht y₁ y₂)
    h₁_le h₂_ge hinit.le
  intro t ht
  have hsub : Ioo a t ⊆ Ioo a b := fun s hs ↦ ⟨hs.1, hs.2.trans_le ht.2⟩
  have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1
    (f := fun s ↦ φ₂ s - φ₁ s) (f' := fun s ↦ φ₂' s - φ₁' s) (q := fun _ ↦ K)
    ((hφ₂.sub hφ₁).mono (Icc_subset_Icc_right ht.2)) continuousOn_const intervalIntegrable_const
    (fun s hs ↦ (hφ₂' s (hsub hs)).sub (hφ₁' s (hsub hs)))
    (fun s hs ↦ by
      have hsI := hsub hs; have hlip := hF_lip s hsI (φ₂ s) (φ₁ s)
      rw [abs_of_nonneg (sub_nonneg.mpr (hle s (Ioo_subset_Icc_self hsI)))] at hlip
      linarith [(abs_le.mp hlip).1, h₁_le s hsI, h₂_ge s hsI])
  linarith [mul_pos (sub_pos.mpr hinit) (exp_pos (-(∫ _ in a..t, K)))]

/-- **Forward strict scalar ODE comparison from strict interior inequality on `(a, b)`.** -/
theorem ode_comparison_lt_of_le_of_strict {a b K : ℝ} {F : ℝ → ℝ → ℝ} {φ₁ φ₂ φ₁' φ₂' : ℝ → ℝ}
    (hK : 0 ≤ K) (hφ₁ : ContinuousOn φ₁ (Icc a b)) (hφ₂ : ContinuousOn φ₂ (Icc a b))
    (hφ₁' : ∀ t ∈ Ioo a b, HasDerivAt φ₁ (φ₁' t) t) (hφ₂' : ∀ t ∈ Ioo a b, HasDerivAt φ₂ (φ₂' t) t)
    (hF_lip : ∀ t ∈ Ioo a b, ∀ y₁ y₂, |F t y₁ - F t y₂| ≤ K * |y₁ - y₂|)
    (h₁_lt : ∀ t ∈ Ioo a b, φ₁' t < F t (φ₁ t)) (h₂_ge : ∀ t ∈ Ioo a b, F t (φ₂ t) ≤ φ₂' t)
    (hinit : φ₁ a ≤ φ₂ a) :
    ∀ t ∈ Ioc a b, φ₁ t < φ₂ t := by
  have hle := ode_comparison_le_of_le hK hφ₁ hφ₂ hφ₁' hφ₂'
    (fun t ht y₁ y₂ hy ↦ (le_abs_self _).trans <| by
      simpa only [abs_of_nonneg (sub_nonneg.mpr hy)] using hF_lip t ht y₁ y₂)
    (fun t ht ↦ (h₁_lt t ht).le) h₂_ge hinit
  let g : ℝ → ℝ := fun s ↦ (φ₂ s - φ₁ s) * exp (K * (s - a))
  have hg_s : StrictMonoOn g (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b)
      ((hφ₂.sub hφ₁).mul (by fun_prop : Continuous fun s ↦ exp (K * (s - a))).continuousOn)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hlin : HasDerivAt (fun s : ℝ ↦ K * (s - a)) K t := by
      simpa only [id_def, mul_one] using ((hasDerivAt_id t).sub_const a).const_mul K
    have hgd : HasDerivAt g (((φ₂' t - φ₁' t) + K * (φ₂ t - φ₁ t)) * exp (K * (t - a))) t :=
      (((hφ₂' t ht).sub (hφ₁' t ht)).mul hlin.exp).congr_deriv (by simp only [Pi.sub_apply]; ring)
    rw [hgd.deriv]
    have hlip := hF_lip t ht (φ₂ t) (φ₁ t)
    rw [abs_of_nonneg (sub_nonneg.mpr (hle t (Ioo_subset_Icc_self ht)))] at hlip
    exact mul_pos (by linarith [(abs_le.mp hlip).1, h₁_lt t ht, h₂_ge t ht]) (exp_pos _)
  intro t ht
  have hpos := lt_of_le_of_lt (show 0 ≤ g a by simp [g]; linarith)
    (hg_s ⟨le_rfl, ht.1.le.trans ht.2⟩ ⟨ht.1.le, ht.2⟩ ht.1)
  linarith [pos_of_mul_pos_left hpos (exp_pos _).le]

private lemma rev_maps_deriv (a b : ℝ) :
    MapsTo (fun s ↦ a + b - s) (Icc a b) (Icc a b) ∧
    MapsTo (fun s ↦ a + b - s) (Ioo a b) (Ioo a b) ∧
    ∀ s, HasDerivAt (fun r ↦ a + b - r) (-1) s :=
  ⟨fun _ h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
   fun _ h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
   fun s ↦ ((hasDerivAt_const s (a + b)).sub (hasDerivAt_id s)).congr_deriv (by ring)⟩

/-- **Backward nonstrict scalar ODE comparison on `[a, b]`.** -/
theorem ode_comparison_ge_of_backward {a b K : ℝ} {F : ℝ → ℝ → ℝ} {φ₁ φ₂ φ₁' φ₂' : ℝ → ℝ}
    (hK : 0 ≤ K) (hφ₁ : ContinuousOn φ₁ (Icc a b)) (hφ₂ : ContinuousOn φ₂ (Icc a b))
    (hφ₁' : ∀ t ∈ Ioo a b, HasDerivAt φ₁ (φ₁' t) t) (hφ₂' : ∀ t ∈ Ioo a b, HasDerivAt φ₂ (φ₂' t) t)
    (hF_lip : ∀ t ∈ Ioo a b, ∀ y₁ y₂, |F t y₁ - F t y₂| ≤ K * |y₁ - y₂|)
    (h₁_le : ∀ t ∈ Ioo a b, φ₁' t ≤ F t (φ₁ t)) (h₂_ge : ∀ t ∈ Ioo a b, F t (φ₂ t) ≤ φ₂' t)
    (hinit : φ₂ b ≤ φ₁ b) :
    ∀ t ∈ Icc a b, φ₂ t ≤ φ₁ t := by
  obtain ⟨hIcc, hIoo, hrev_d⟩ := rev_maps_deriv a b
  have hfwd := ode_comparison_le_of_le (F := fun s y ↦ -F (a + b - s) y) hK
    (hφ₂.comp (by fun_prop) hIcc) (hφ₁.comp (by fun_prop) hIcc)
    (fun s hs ↦ ((hφ₂' _ (hIoo hs)).comp s (hrev_d s)).congr_deriv (by ring))
    (fun s hs ↦ ((hφ₁' _ (hIoo hs)).comp s (hrev_d s)).congr_deriv (by ring))
    (fun s hs y₁ y₂ hy ↦ by
      have h := hF_lip _ (hIoo hs) y₁ y₂
      rw [abs_of_nonneg (sub_nonneg.mpr hy)] at h; linarith [(abs_le.mp h).1])
    (fun s hs ↦ neg_le_neg (h₂_ge _ (hIoo hs))) (fun s hs ↦ neg_le_neg (h₁_le _ (hIoo hs)))
    (by simpa using hinit)
  intro t ht; simpa using hfwd (a + b - t) (hIcc ht)

/-- **Backward strict scalar ODE comparison on `[a, b]` from strict right-endpoint separation.** -/
theorem ode_comparison_gt_of_backward {a b K : ℝ} {F : ℝ → ℝ → ℝ} {φ₁ φ₂ φ₁' φ₂' : ℝ → ℝ}
    (hK : 0 ≤ K) (hφ₁ : ContinuousOn φ₁ (Icc a b)) (hφ₂ : ContinuousOn φ₂ (Icc a b))
    (hφ₁' : ∀ t ∈ Ioo a b, HasDerivAt φ₁ (φ₁' t) t) (hφ₂' : ∀ t ∈ Ioo a b, HasDerivAt φ₂ (φ₂' t) t)
    (hF_lip : ∀ t ∈ Ioo a b, ∀ y₁ y₂, |F t y₁ - F t y₂| ≤ K * |y₁ - y₂|)
    (h₁_le : ∀ t ∈ Ioo a b, φ₁' t ≤ F t (φ₁ t)) (h₂_ge : ∀ t ∈ Ioo a b, F t (φ₂ t) ≤ φ₂' t)
    (hinit : φ₂ b < φ₁ b) :
    ∀ t ∈ Icc a b, φ₂ t < φ₁ t := by
  obtain ⟨hIcc, hIoo, hrev_d⟩ := rev_maps_deriv a b
  have hfwd := ode_comparison_lt_of_lt (F := fun s y ↦ -F (a + b - s) y) hK
    (hφ₂.comp (by fun_prop) hIcc) (hφ₁.comp (by fun_prop) hIcc)
    (fun s hs ↦ ((hφ₂' _ (hIoo hs)).comp s (hrev_d s)).congr_deriv (by ring))
    (fun s hs ↦ ((hφ₁' _ (hIoo hs)).comp s (hrev_d s)).congr_deriv (by ring))
    (fun s hs y₁ y₂ ↦ by simpa only [neg_sub_neg, abs_sub_comm] using hF_lip _ (hIoo hs) y₁ y₂)
    (fun s hs ↦ neg_le_neg (h₂_ge _ (hIoo hs))) (fun s hs ↦ neg_le_neg (h₁_le _ (hIoo hs)))
    (by simpa using hinit)
  intro t ht; simpa using hfwd (a + b - t) (hIcc ht)

/-- Positive witness for `ODE.ode_comparison_lt_of_le_of_strict` on `[0, 1]` with `F(t, y) = y`. -/
theorem exists_ode_comparison_witness :
    ∃ (φ₁ φ₂ : ℝ → ℝ), φ₁ 0 = φ₂ 0 ∧ ∀ t ∈ Ioc (0 : ℝ) 1, φ₁ t < φ₂ t := by
  refine ⟨fun _ ↦ 1, Real.exp, by simp,
    ode_comparison_lt_of_le_of_strict (a := 0) (b := 1) (K := 1) (F := fun _ y ↦ y)
      (φ₁' := fun _ ↦ 0) (φ₂' := Real.exp) zero_le_one continuousOn_const
      continuous_exp.continuousOn (fun t _ ↦ hasDerivAt_const t 1)
      (fun t _ ↦ hasDerivAt_exp t) (fun _ _ _ _ ↦ by rw [one_mul])
      (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ le_rfl) (by simp)⟩

/-- Sharpness counterexample: dropping the upper Lipschitz bound in `ODE.ode_comparison_le_of_le`
allows Peano branching `φ₁(t) = t^2` above `φ₂(t) = 0` for `F(t, y) = 2 √(max y 0)` on `[0, 1]`. -/
theorem exists_ode_comparison_nonLipschitz_counterexample :
    let F : ℝ → ℝ → ℝ := fun _ y ↦ 2 * Real.sqrt (max y 0)
    ∃ (φ₁ φ₂ : ℝ → ℝ), ContinuousOn φ₁ (Icc 0 1) ∧ ContinuousOn φ₂ (Icc 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ₁ (F t (φ₁ t)) t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ₂ (F t (φ₂ t)) t) ∧
      φ₁ 0 ≤ φ₂ 0 ∧ φ₂ 1 < φ₁ 1 := by
  refine ⟨fun t ↦ t ^ 2, fun _ ↦ 0, (continuous_pow 2).continuousOn, continuousOn_const,
    fun t ht ↦ ?_, fun t _ ↦ by simpa using hasDerivAt_const t (0 : ℝ), by norm_num, by norm_num⟩
  have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
    (((hasDerivAt_id t).mul (hasDerivAt_id t)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [sq])).congr_deriv (by simp only [id_eq]; ring)
  exact hd.congr_deriv (by dsimp only; rw [max_eq_left (sq_nonneg t), Real.sqrt_sq ht.1.le])

end ODE

end
