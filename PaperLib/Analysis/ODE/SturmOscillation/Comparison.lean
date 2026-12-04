module

public import PaperLib.Analysis.ODE.SturmOscillation.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Sturm Comparison Bounds and Sturm Initial Comparison Theorem

Constant-potential oscillation gap comparisons (Sturm theorem `(I)`) and Sturm's initial-value
comparison principle (Sturm theorem `(II)`) for second-order Sturm–Liouville systems
`u' = u₁`, `u₁' = -q * u` (`p ≡ 1`):

1. **Constant-potential gap bounds (`(I)`)**: `ODE.pi_div_sqrt_lt_sub_of_lt_const`,
   `ODE.sub_lt_pi_div_sqrt_of_const_lt`, and `ODE.sturm_const_gap_bounds`, yielding
   `π / √M < t₂ - t₁ < π / √m` for consecutive zeros `t₁ < t₂` whenever `0 < m < q < M` on
   `[t₁, t₂]`.
2. **Sturm initial comparison (`(II)`)**: `ODE.sturm_initial_comparison_le` and
   `ODE.sturm_initial_comparison_lt` via the Wronskian `v w₁ - v₁ w` and the quotient `v / w`.
-/

public section

noncomputable section

open Set Filter
open scoped Topology

namespace ODE

/-! ### Constant-Potential Zero-Gap Comparison (Sturm Theorem (I)) -/

section ConstantComparison

private lemma isSturmLiouvilleSolOn_sin_omega {ω a : ℝ} (S : Set ℝ) :
    IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ ω ^ 2)
      (fun t ↦ Real.sin (ω * (t - a))) (fun t ↦ ω * Real.cos (ω * (t - a))) S := by
  rw [isSturmLiouvilleSolOn_iff]; intro t _
  have hlin : HasDerivAt (fun s ↦ ω * (s - a)) ω t := by
    simpa using ((hasDerivAt_id t).sub_const a).const_mul ω
  refine ⟨zero_lt_one, ?_, ?_⟩
  · rw [div_one]
    exact (hlin.sin.congr_deriv (by ring)).hasDerivWithinAt
  · exact ((hlin.cos.const_mul ω).congr_deriv (by ring)).hasDerivWithinAt

/-- **Sturm constant-potential lower bound (`(I)`).** If `u` solves `u'' + q u = 0` on
`[t₁, t₂]` with `0 < M`, `q t < M` on `[t₁, t₂]`, `u t₁ = u t₂ = 0`, and `u` is nontrivial on
`[t₁, t₂]`, then `π / √M < t₂ - t₁`. -/
theorem pi_div_sqrt_lt_sub_of_lt_const {q u u₁ : ℝ → ℝ} {t₁ t₂ M : ℝ}
    (ht₁₂ : t₁ < t₂) (hM : 0 < M) (hq_cont : ContinuousOn q (Icc t₁ t₂))
    (hq_lt : ∀ t ∈ Icc t₁ t₂, q t < M)
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Icc t₁ t₂))
    (h1 : u t₁ = 0) (h2 : u t₂ = 0) (hne : ∃ t ∈ Icc t₁ t₂, u t ≠ 0) :
    Real.pi / Real.sqrt M < t₂ - t₁ := by
  by_contra hle; push Not at hle
  set ω : ℝ := Real.sqrt M
  have hω_pos : 0 < ω := Real.sqrt_pos.2 hM
  have hω_sq : ω ^ 2 = M := Real.sq_sqrt hM.le
  obtain ⟨t₀, ht₀, hut₀⟩ := hne
  obtain ⟨t, ht, hsin0⟩ := exists_mem_Ioo_eq_zero_of_lt_q ht₁₂ continuousOn_const hq_cont
    continuousOn_const continuousOn_const (fun _ _ ↦ le_rfl)
    (fun s hs ↦ by rw [hω_sq]; exact (hq_lt s hs).le) hu
    (isSturmLiouvilleSolOn_sin_omega (Icc t₁ t₂)) h1 h2
    ⟨t₀, ht₀, by rw [hω_sq]; exact hq_lt t₀ ht₀, hut₀⟩
  have hpos : 0 < ω * (t - t₁) := mul_pos hω_pos (sub_pos.2 ht.1)
  have hlt : ω * (t - t₁) < Real.pi := by
    have hlt_sub : t - t₁ < t₂ - t₁ := sub_lt_sub_right ht.2 t₁
    calc ω * (t - t₁) < ω * (t₂ - t₁) := mul_lt_mul_of_pos_left hlt_sub hω_pos
      _ ≤ ω * (Real.pi / ω) := mul_le_mul_of_nonneg_left hle hω_pos.le
      _ = Real.pi := mul_div_cancel₀ _ hω_pos.ne'
  exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne' hsin0

/-- **Sturm constant-potential upper bound (`(I)`).** If `u` solves `u'' + q u = 0` on
`[t₁, t₂]` with `0 < m < q t` on `[t₁, t₂]` and `u` has no zero in `(t₁, t₂)`, then
`t₂ - t₁ < π / √m`. -/
theorem sub_lt_pi_div_sqrt_of_const_lt {q u u₁ : ℝ → ℝ} {t₁ t₂ m : ℝ}
    (hm : 0 < m) (hq_cont : ContinuousOn q (Icc t₁ t₂))
    (hq_gt : ∀ t ∈ Icc t₁ t₂, m < q t)
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Icc t₁ t₂))
    (hno : ∀ t ∈ Ioo t₁ t₂, u t ≠ 0) :
    t₂ - t₁ < Real.pi / Real.sqrt m := by
  by_contra hle; push Not at hle
  set ω : ℝ := Real.sqrt m
  have hω_pos : 0 < ω := Real.sqrt_pos.2 hm
  have hω_sq : ω ^ 2 = m := Real.sq_sqrt hm.le
  set b : ℝ := t₁ + Real.pi / ω
  have htb₁ : t₁ < b := lt_add_of_pos_right t₁ (div_pos Real.pi_pos hω_pos)
  have htb₂ : b ≤ t₂ := by dsimp only [b]; linarith
  have hsub : Icc t₁ b ⊆ Icc t₁ t₂ := Icc_subset_Icc_right htb₂
  have hw1 : Real.sin (ω * (t₁ - t₁)) = 0 := by simp
  have hw2 : Real.sin (ω * (b - t₁)) = 0 := by
    dsimp only [b]; rw [add_sub_cancel_left, mul_div_cancel₀ _ hω_pos.ne', Real.sin_pi]
  have hmid : (t₁ + b) / 2 ∈ Icc t₁ b := ⟨by linarith, by linarith⟩
  have hmid_lt : ω * ((t₁ + b) / 2 - t₁) = Real.pi / 2 := by
    dsimp only [b]; field_simp [hω_pos.ne']; ring
  have hmid_ne : Real.sin (ω * ((t₁ + b) / 2 - t₁)) ≠ 0 := by
    rw [hmid_lt, Real.sin_pi_div_two]; norm_num
  obtain ⟨t, ht, hut⟩ := exists_mem_Ioo_eq_zero_of_lt_q htb₁ continuousOn_const
    continuousOn_const continuousOn_const (hq_cont.mono hsub) (fun _ _ ↦ le_rfl)
    (fun s hs ↦ by rw [hω_sq]; exact (hq_gt s (hsub hs)).le)
    (isSturmLiouvilleSolOn_sin_omega (Icc t₁ b)) (hu.mono hsub) hw1 hw2
    ⟨(t₁ + b) / 2, hmid, by rw [hω_sq]; exact hq_gt _ (hsub hmid), hmid_ne⟩
  exact hno t ⟨ht.1, ht.2.trans_le htb₂⟩ hut

/-- **Sturm constant-potential gap comparison (`(I)`).** If `u` solves `u'' + q u = 0` on
`[t₁, t₂]` with `0 < m < q t < M` on `[t₁, t₂]`, `t₁ < t₂`, `u t₁ = u t₂ = 0`, and `u` has no
zero in `(t₁, t₂)`, then `π / √M < t₂ - t₁ < π / √m`. -/
theorem sturm_const_gap_bounds {q u u₁ : ℝ → ℝ} {t₁ t₂ m M : ℝ}
    (ht₁₂ : t₁ < t₂) (hm : 0 < m) (hq_cont : ContinuousOn q (Icc t₁ t₂))
    (hq_gt : ∀ t ∈ Icc t₁ t₂, m < q t) (hq_lt : ∀ t ∈ Icc t₁ t₂, q t < M)
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Icc t₁ t₂))
    (h1 : u t₁ = 0) (h2 : u t₂ = 0) (hno : ∀ t ∈ Ioo t₁ t₂, u t ≠ 0) :
    Real.pi / Real.sqrt M < t₂ - t₁ ∧ t₂ - t₁ < Real.pi / Real.sqrt m := by
  have hmid : (t₁ + t₂) / 2 ∈ Ioo t₁ t₂ := ⟨by linarith, by linarith⟩
  have hM : 0 < M := hm.trans ((hq_gt _ (Ioo_subset_Icc_self hmid)).trans
    (hq_lt _ (Ioo_subset_Icc_self hmid)))
  exact ⟨pi_div_sqrt_lt_sub_of_lt_const ht₁₂ hM hq_cont hq_lt hu h1 h2
      ⟨(t₁ + t₂) / 2, Ioo_subset_Icc_self hmid, hno _ hmid⟩,
    sub_lt_pi_div_sqrt_of_const_lt hm hq_cont hq_gt hu hno⟩

end ConstantComparison

/-! ### Sturm Initial Comparison Theorem (Sturm Theorem (II)) -/

section SturmInitialComparison

private theorem wronskian_deriv_icc {q₁ q₂ v v₁ w w₁ : ℝ → ℝ} {a b : ℝ}
    (hv : IsSturmLiouvilleSolOn (fun _ ↦ 1) q₁ v v₁ (Icc a b))
    (hw : IsSturmLiouvilleSolOn (fun _ ↦ 1) q₂ w w₁ (Icc a b)) :
    ∀ t ∈ Icc a b, HasDerivWithinAt (fun s ↦ v s * w₁ s - v₁ s * w s)
      ((q₁ t - q₂ t) * v t * w t) (Icc a b) t := fun t ht ↦ by
  have hv' := hv.hasDerivWithinAt_left ht; have hw' := hw.hasDerivWithinAt_left ht
  rw [div_one] at hv' hw'
  exact ((hv'.mul (hw.hasDerivWithinAt_right ht)).sub
    ((hv.hasDerivWithinAt_right ht).mul hw')).congr_deriv (by ring)

private theorem quotient_hasDerivWithinAt {q₁ q₂ v v₁ w w₁ : ℝ → ℝ} {a b : ℝ}
    (hv : IsSturmLiouvilleSolOn (fun _ ↦ 1) q₁ v v₁ (Icc a b))
    (hw : IsSturmLiouvilleSolOn (fun _ ↦ 1) q₂ w w₁ (Icc a b))
    (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) :
    ∀ t ∈ Ioo a b, HasDerivWithinAt (fun s ↦ v s / w s)
      (-(v t * w₁ t - v₁ t * w t) / w t ^ 2) (Ioo a b) t := fun t ht ↦ by
  have hv' := (hv.hasDerivWithinAt_left (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self
  have hw' := (hw.hasDerivWithinAt_left (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self
  rw [div_one] at hv' hw'
  exact (hv'.div hw' (hw_pos t ht).ne').congr_deriv (by ring)

private theorem sturm_initial_comparison_aux {q₁ q₂ v v₁ w w₁ : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hq₁ : ContinuousOn q₁ (Icc a b)) (hq₂ : ContinuousOn q₂ (Icc a b))
    (hv : IsSturmLiouvilleSolOn (fun _ ↦ 1) q₁ v v₁ (Icc a b))
    (hw : IsSturmLiouvilleSolOn (fun _ ↦ 1) q₂ w w₁ (Icc a b))
    (hva : v a = 0) (hwa : w a = 0) (hw₁a : 0 < w₁ a) (hinit : w₁ a ≤ v₁ a)
    (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (hq : ∀ t ∈ Icc a b, q₁ t ≤ q₂ t) :
    (∀ t ∈ Ioo a b, 0 < v t) ∧ ∀ t ∈ Ioo a b, v t * w₁ t - v₁ t * w t ≤ 0 := by
  have hv₁a_pos : 0 < v₁ a := hw₁a.trans_le hinit
  have hv_ne_ioo : ∀ t ∈ Ioo a b, v t ≠ 0 := fun c hc hvc ↦ by
    have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hc.2.le
    have hne : ∃ t ∈ Icc a c, v t ≠ 0 := by
      by_contra hall; push Not at hall
      have hneBot : (𝓝[Ioo a c] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1
        (by rw [closure_Ioo hc.1.ne]; exact left_mem_Icc.2 hc.1.le)
      exact hv₁a_pos.ne' (eq_zero_and_quasiDeriv_eq_zero_of_nhdsWithin (hv.mono hsub)
        (left_mem_Icc.2 hc.1.le) Subset.rfl
        (hneBot.mono (nhdsWithin_mono a fun _ ht ↦ ⟨Ioo_subset_Icc_self ht, ht.1.ne'⟩))
        hall).2
    rcases sturm_picone_comparison hc.1 continuousOn_const (hq₁.mono hsub) continuousOn_const
      (hq₂.mono hsub) (fun _ _ ↦ le_rfl) (fun t ht ↦ hq t (hsub ht))
      (hv.mono hsub) (hw.mono hsub) hva hvc hne with ⟨t, ht, hwt⟩ | ⟨_, hwc, _⟩
    · exact (hw_pos t ⟨ht.1, ht.2.trans hc.2⟩).ne' hwt
    · exact (hw_pos c hc).ne' hwc
  have hv_pos_ioo : ∀ t ∈ Ioo a b, 0 < v t := by
    have hsl := (hasDerivWithinAt_iff_tendsto_slope.1 (by
      simpa only [div_one] using hv.hasDerivWithinAt_left (left_mem_Icc.2 hab.le))).mono_left
      (nhdsWithin_mono a fun _ (ht : _ ∈ Ioo a b) ↦ ⟨Ioo_subset_Icc_self ht, ht.1.ne'⟩)
    have hneBot : (𝓝[Ioo a b] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1
      (by rw [closure_Ioo hab.ne]; exact left_mem_Icc.2 hab.le)
    obtain ⟨s₀, hs₀_pos, hs₀_ioo⟩ :=
      ((hsl.eventually (Ioi_mem_nhds hv₁a_pos)).and self_mem_nhdsWithin).exists
    have hvs₀_pos : 0 < v s₀ := by
      have h1 := mul_pos (sub_pos.2 hs₀_ioo.1) hs₀_pos
      simpa only [slope_def_field, hva, sub_zero, mul_div_cancel₀ _ (sub_pos.2 hs₀_ioo.1).ne']
        using h1
    intro t ht
    rcases lt_or_gt_of_ne (hv_ne_ioo t ht) with hneg | hpos
    · exfalso
      have hcont := hv.continuousOn_left.mono
        (fun r (hr : r ∈ Icc (min s₀ t) (max s₀ t)) ↦ Ioo_subset_Icc_self
          ⟨(lt_min hs₀_ioo.1 ht.1).trans_le hr.1, hr.2.trans_lt (max_lt hs₀_ioo.2 ht.2)⟩)
      rcases le_total s₀ t with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hcont
        obtain ⟨z, hz, hvz⟩ := intermediate_value_Icc' hle hcont ⟨hneg.le, hvs₀_pos.le⟩
        exact hv_ne_ioo z ⟨hs₀_ioo.1.trans_le hz.1, hz.2.trans_lt ht.2⟩ hvz
      · rw [min_eq_right hle, max_eq_left hle] at hcont
        obtain ⟨z, hz, hvz⟩ := intermediate_value_Icc hle hcont ⟨hneg.le, hvs₀_pos.le⟩
        exact hv_ne_ioo z ⟨ht.1.trans_le hz.1, hz.2.trans_lt hs₀_ioo.2⟩ hvz
    · exact hpos
  let W : ℝ → ℝ := fun t ↦ v t * w₁ t - v₁ t * w t
  have hW_deriv := wronskian_deriv_icc hv hw
  have hW_anti : AntitoneOn W (Icc a b) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun t ht ↦ (hW_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hW_deriv t (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (hq t (Ioo_subset_Icc_self ht))) (hv_pos_ioo t ht).le) (hw_pos t ht).le)
  exact ⟨hv_pos_ioo, fun t ht ↦
    (hW_anti (left_mem_Icc.2 hab.le) (Ioo_subset_Icc_self ht) ht.1.le).trans_eq
      (by dsimp [W]; rw [hva, hwa, zero_mul, mul_zero, sub_zero])⟩

/-- **Sturm initial comparison theorem (nonstrict).** -/
theorem sturm_initial_comparison_le {q₁ q₂ v v₁ w w₁ : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hq₁ : ContinuousOn q₁ (Icc a b)) (hq₂ : ContinuousOn q₂ (Icc a b))
    (hv : IsSturmLiouvilleSolOn (fun _ ↦ 1) q₁ v v₁ (Icc a b))
    (hw : IsSturmLiouvilleSolOn (fun _ ↦ 1) q₂ w w₁ (Icc a b))
    (hva : v a = 0) (hwa : w a = 0) (hw₁a : 0 < w₁ a) (hinit : w₁ a ≤ v₁ a)
    (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (hq : ∀ t ∈ Icc a b, q₁ t ≤ q₂ t) :
    (∀ t ∈ Ioo a b, w t ≤ v t) ∧ (∀ t ∈ Ioo a b, 0 < v t) ∧ 0 ≤ v b := by
  obtain ⟨hv_pos, hW_le⟩ :=
    sturm_initial_comparison_aux hab hq₁ hq₂ hv hw hva hwa hw₁a hinit hw_pos hq
  have hf_deriv := quotient_hasDerivWithinAt hv hw hw_pos
  have hf_mono : MonotoneOn (fun s ↦ v s / w s) (Ioo a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo a b)
      (fun t ht ↦ (hf_deriv t ht).continuousWithinAt)
      (fun t ht ↦ by rw [interior_Ioo] at ht ⊢; exact hf_deriv t ht)
      (fun t ht ↦ by rw [interior_Ioo] at ht
                     exact div_nonneg (neg_nonneg.2 (hW_le t ht)) (sq_nonneg _))
  have hf_lim : Tendsto (fun s ↦ v s / w s) (𝓝[Ioo a b] a) (𝓝 (v₁ a / w₁ a)) := by
    have hv_sl := (hasDerivWithinAt_iff_tendsto_slope' (fun h : a ∈ Ioo a b ↦ lt_irrefl a h.1)).1
      ((hv.hasDerivWithinAt_left (left_mem_Icc.2 hab.le)).mono Ioo_subset_Icc_self)
    have hw_sl := (hasDerivWithinAt_iff_tendsto_slope' (fun h : a ∈ Ioo a b ↦ lt_irrefl a h.1)).1
      ((hw.hasDerivWithinAt_left (left_mem_Icc.2 hab.le)).mono Ioo_subset_Icc_self)
    rw [div_one] at hv_sl hw_sl
    refine (hv_sl.div hw_sl hw₁a.ne').congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
    have hsa : s - a ≠ 0 := (sub_pos.2 hs.1).ne'
    change slope v a s / slope w a s = v s / w s
    simp only [slope_def_field, hva, hwa, sub_zero]; field_simp [hsa]
  have hle_vw : ∀ t ∈ Ioo a b, w t ≤ v t := fun t ht ↦ by
    have ha_neBot : (𝓝[Ioo a t] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1
      (by rw [closure_Ioo ht.1.ne]; exact left_mem_Icc.2 ht.1.le)
    exact (one_le_div (hw_pos t ht)).1 <| ((one_le_div hw₁a).2 hinit).trans <|
      le_of_tendsto (hf_lim.mono_left (nhdsWithin_mono a (Ioo_subset_Ioo_right ht.2.le)))
        (eventually_nhdsWithin_of_forall fun _ hs ↦
          hf_mono (Ioo_subset_Ioo_right ht.2.le hs) ht hs.2.le)
  have hvb_nn : 0 ≤ v b := by
    have hb_neBot : (𝓝[Ioo a b] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1
      (by rw [closure_Ioo hab.ne]; exact right_mem_Icc.2 hab.le)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds
      ((hv.continuousOn_left b (right_mem_Icc.2 hab.le)).mono_left
        (nhdsWithin_mono b Ioo_subset_Icc_self))
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hv_pos s hs).le)
  exact ⟨hle_vw, hv_pos, hvb_nn⟩

/-- **Sturm initial comparison theorem (strict potential inequality).** -/
theorem sturm_initial_comparison_lt {q₁ q₂ v v₁ w w₁ : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hq₁ : ContinuousOn q₁ (Icc a b)) (hq₂ : ContinuousOn q₂ (Icc a b))
    (hv : IsSturmLiouvilleSolOn (fun _ ↦ 1) q₁ v v₁ (Icc a b))
    (hw : IsSturmLiouvilleSolOn (fun _ ↦ 1) q₂ w w₁ (Icc a b))
    (hva : v a = 0) (hwa : w a = 0) (hw₁a : 0 < w₁ a) (hinit : w₁ a ≤ v₁ a)
    (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (hq : ∀ t ∈ Ioo a b, q₁ t < q₂ t) :
    (∀ t ∈ Ioo a b, w t < v t) ∧ (∀ t ∈ Ioo a b, 0 < v t) ∧ 0 < v b := by
  have hq_le : ∀ t ∈ Icc a b, q₁ t ≤ q₂ t := fun t ht ↦ by
    have ha_lim : (𝓝[Ioo a b] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1
      ((closure_Ioo hab.ne).ge ht)
    exact le_of_tendsto_of_tendsto ((hq₁ t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self))
      ((hq₂ t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self))
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hq s hs).le)
  obtain ⟨hle_vw, hv_pos, hvb_nn⟩ :=
    sturm_initial_comparison_le hab hq₁ hq₂ hv hw hva hwa hw₁a hinit hw_pos hq_le
  let W : ℝ → ℝ := fun t ↦ v t * w₁ t - v₁ t * w t
  have hW_deriv := wronskian_deriv_icc hv hw
  have hW_anti : StrictAntiOn W (Icc a b) := strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a b)
    (fun t ht ↦ (hW_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hW_deriv t (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.2 (hq t ht)) (hv_pos t ht))
        (hw_pos t ht))
  have hWa : W a = 0 := by dsimp [W]; rw [hva, hwa, zero_mul, mul_zero, sub_zero]
  have hW_neg : ∀ t ∈ Ioo a b, W t < 0 := fun t ht ↦
    (hW_anti (left_mem_Icc.2 hab.le) (Ioo_subset_Icc_self ht) ht.1).trans_eq hWa
  have hf_deriv := quotient_hasDerivWithinAt hv hw hw_pos
  have hf_mono : StrictMonoOn (fun s ↦ v s / w s) (Ioo a b) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo a b)
      (fun t ht ↦ (hf_deriv t ht).continuousWithinAt)
      (fun t ht ↦ by rw [interior_Ioo] at ht ⊢; exact hf_deriv t ht)
      (fun t ht ↦ by rw [interior_Ioo] at ht
                     exact div_pos (neg_pos.2 (hW_neg t ht)) (sq_pos_of_pos (hw_pos t ht)))
  have hlt_vw : ∀ t ∈ Ioo a b, w t < v t := fun t ht ↦ by
    let s : ℝ := (a + t) / 2
    have hs_eq : s = (a + t) / 2 := rfl
    have hs_ioo : s ∈ Ioo a b := ⟨by linarith [ht.1, hs_eq], by linarith [ht.1, ht.2, hs_eq]⟩
    exact (one_lt_div (hw_pos t ht)).1 (((one_le_div (hw_pos s hs_ioo)).2
      (hle_vw s hs_ioo)).trans_lt (hf_mono hs_ioo ht (by linarith [ht.1, hs_eq])))
  have hvb_pos : 0 < v b := lt_of_le_of_ne hvb_nn fun hvb0 ↦ by
    have hWb : W b < 0 :=
      (hW_anti (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab).trans_eq hWa
    have hb_neBot : (𝓝[Ioo a b] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1
      (by rw [closure_Ioo hab.ne]; exact right_mem_Icc.2 hab.le)
    have hwb_le : w b ≤ v b := le_of_tendsto_of_tendsto
      ((hw.continuousOn_left b (right_mem_Icc.2 hab.le)).mono_left
        (nhdsWithin_mono b Ioo_subset_Icc_self))
      ((hv.continuousOn_left b (right_mem_Icc.2 hab.le)).mono_left
        (nhdsWithin_mono b Ioo_subset_Icc_self))
      (eventually_nhdsWithin_of_forall fun s hs ↦ hle_vw s hs)
    have hwb_nn : 0 ≤ w b := le_of_tendsto_of_tendsto tendsto_const_nhds
      ((hw.continuousOn_left b (right_mem_Icc.2 hab.le)).mono_left
        (nhdsWithin_mono b Ioo_subset_Icc_self))
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hw_pos s hs).le)
    have hwb0 : w b = 0 := le_antisymm (hwb_le.trans_eq hvb0.symm) hwb_nn
    dsimp [W] at hWb; rw [← hvb0, hwb0, zero_mul, mul_zero, sub_self] at hWb
    exact lt_irrefl 0 hWb
  exact ⟨hlt_vw, hv_pos, hvb_pos⟩

end SturmInitialComparison

end ODE

end
