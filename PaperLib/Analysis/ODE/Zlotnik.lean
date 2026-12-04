/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.LebesgueGronwall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Zlotnik Comparison, Dissipative Lyapunov Decay, and Logarithmic Grönwall Bounds

Reusable (under standard Lean axioms) comparison and propagation estimates on `[a, T]`:
1. **Zlotnik's inequality**: `ODE.zlotnik_le_of_integral_eq`, `ODE.zlotnik_le_of_nonpos`,
   `ODE.exists_zlotnik_threshold`, `ODE.zlotnik_le_of_tendsto_atBot`,
   `ODE.zlotnik_le_of_eq_add_integral`, `ODE.zlotnik_le_of_integral_deriv_eq`,
   `ODE.zlotnik_le_of_hasDerivAt`, `ODE.zlotnik_two_regime`.
2. **Dissipative Lyapunov decay**: `ODE.exp_mul_add_setIntegral_le_of_dissipative`,
   `ODE.exp_mul_le_and_setIntegral_le_of_dissipative`,
   `ODE.exp_mul_add_integral_le_of_hasDerivAt_le`,
   `ODE.exp_mul_le_and_setIntegral_le_of_hasDerivAt_le`.
3. **Logarithmic Grönwall and BKM bounds**: `ODE.one_add_rpow_mul_log_le`,
   `ODE.log_exp_one_add_le_of_integral_le`, `ODE.log_exp_one_add_le_of_hasDerivAt`,
   `ODE.log_exp_one_add_le_of_hasDerivWithinAt`.
4. **Witnesses**: `ODE.polytropicDamping` API, `ODE.zlotnik_polytropic_damping`,
   `ODE.zlotnik_sharp_attainment`, `ODE.zlotnik_counterexample_without_damping`,
   `ODE.log_gronwall_sharp_witness`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### 1. Zlotnik's Inequality -/

section Zlotnik

/-- **Zlotnik's inequality (integral difference form).** -/
theorem zlotnik_le_of_integral_eq {a T : ℝ} {g y b : ℝ → ℝ} {N₀ N₁ ζBar : ℝ}
    (hN₀ : 0 ≤ N₀) (hg : Continuous g) (hy : ContinuousOn y (Icc a T))
    (heq : ∀ t₁ t₂, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
      y t₂ - y t₁ = (∫ s in t₁..t₂, g (y s)) + (b t₂ - b t₁))
    (hb : ∀ t₁ t₂, a ≤ t₁ → t₁ < t₂ → t₂ ≤ T → b t₂ - b t₁ ≤ N₀ + N₁ * (t₂ - t₁))
    (hdamp : ∀ ζ, ζBar ≤ ζ → g ζ ≤ -N₁) :
    ∀ t ∈ Icc a T, y t ≤ max (y a) ζBar + N₀ := by
  intro t ht; by_contra hgt; push Not at hgt
  set M : ℝ := max (y a) ζBar; let S : Set ℝ := {s ∈ Icc a t | y s ≤ M}
  have hyt : ContinuousOn y (Icc a t) := hy.mono (Icc_subset_Icc_right ht.2)
  let t₁ : ℝ := sSup S
  have ht₁_mem : t₁ ∈ S :=
    (hyt.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem
      ⟨a, ⟨le_rfl, ht.1⟩, le_max_left _ _⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
  have ht₁_lt : t₁ < t :=
    lt_of_le_of_ne ht₁_mem.1.2 fun h ↦ by linarith [h ▸ ht₁_mem.2, hN₀]
  have hgt_M : ∀ s ∈ Ioc t₁ t, M < y s := fun s hs ↦ by_contra fun hle ↦
    not_le_of_gt hs.1 (le_csSup ⟨t, fun _ hr ↦ hr.1.2⟩
      ⟨⟨ht₁_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hle⟩)
  have hM_le_t₁ : M ≤ y t₁ := by
    have hne : (𝓝[Ioc t₁ t] t₁).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT ht₁_lt]; infer_instance
    exact ge_of_tendsto ((hyt t₁ ht₁_mem.1).mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht₁_mem.1.1)))
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hgt_M s hs).le)
  have hζ_le : ∀ s ∈ uIcc t₁ t, ζBar ≤ y s := fun s hs ↦ by
    rw [uIcc_of_le ht₁_lt.le] at hs
    rcases hs.1.eq_or_lt with rfl | hlt
    · exact (le_max_right _ _).trans hM_le_t₁
    · exact (le_max_right _ _).trans (hgt_M s ⟨hlt, hs.2⟩).le
  have hmono := intervalIntegral.integral_mono_on ht₁_lt.le
    ((hg.comp_continuousOn
      (hy.mono (Icc_subset_Icc ht₁_mem.1.1 ht.2))).intervalIntegrable_of_Icc ht₁_lt.le)
    (intervalIntegrable_const (μ := volume) (c := -N₁))
    fun s hs ↦ hdamp (y s) (hζ_le s (uIcc_of_le ht₁_lt.le ▸ hs))
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
  change (∫ u in t₁..t, g (y u)) ≤ (t - t₁) * -N₁ at hmono
  linarith [ht₁_mem.2, heq t₁ t ht₁_mem.1.1 ht₁_lt.le ht.2, hb t₁ t ht₁_mem.1.1 ht₁_lt ht.2]

/-- **Zero-drift specialization of Zlotnik's inequality** (`N₁ = 0`). -/
theorem zlotnik_le_of_nonpos {a T : ℝ} {g y b : ℝ → ℝ} {N₀ ζBar : ℝ}
    (hN₀ : 0 ≤ N₀) (hg : Continuous g) (hy : ContinuousOn y (Icc a T))
    (heq : ∀ t₁ t₂, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
      y t₂ - y t₁ = (∫ s in t₁..t₂, g (y s)) + (b t₂ - b t₁))
    (hb : ∀ t₁ t₂, a ≤ t₁ → t₁ < t₂ → t₂ ≤ T → b t₂ - b t₁ ≤ N₀)
    (hdamp : ∀ ζ, ζBar ≤ ζ → g ζ ≤ 0) :
    ∀ t ∈ Icc a T, y t ≤ max (y a) ζBar + N₀ :=
  zlotnik_le_of_integral_eq (N₁ := 0) hN₀ hg hy heq
    (fun t₁ t₂ h₁ h₁₂ h₂ ↦ by simpa [zero_mul] using hb t₁ t₂ h₁ h₁₂ h₂)
    (fun ζ hζ ↦ by simpa only [neg_zero] using hdamp ζ hζ)

/-- **Zlotnik damping threshold extraction** from `g(+∞) = -∞`. -/
theorem exists_zlotnik_threshold {g : ℝ → ℝ} (hg : Tendsto g atTop atBot) (N₁ : ℝ) :
    ∃ ζBar : ℝ, ∀ ζ, ζBar ≤ ζ → g ζ ≤ -N₁ :=
  eventually_atTop.mp (hg.eventually (eventually_le_atBot (-N₁)))

/-- **Zlotnik's inequality under `g(+∞) = -∞`.** -/
theorem zlotnik_le_of_tendsto_atBot {a T : ℝ} {g y b : ℝ → ℝ} {N₀ N₁ : ℝ}
    (hN₀ : 0 ≤ N₀) (hg : Continuous g) (hg_lim : Tendsto g atTop atBot)
    (hy : ContinuousOn y (Icc a T))
    (heq : ∀ t₁ t₂, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
      y t₂ - y t₁ = (∫ s in t₁..t₂, g (y s)) + (b t₂ - b t₁))
    (hb : ∀ t₁ t₂, a ≤ t₁ → t₁ < t₂ → t₂ ≤ T → b t₂ - b t₁ ≤ N₀ + N₁ * (t₂ - t₁)) :
    ∃ ζBar : ℝ, (∀ ζ, ζBar ≤ ζ → g ζ ≤ -N₁) ∧
      ∀ t ∈ Icc a T, y t ≤ max (y a) ζBar + N₀ :=
  let ⟨ζBar, hζ⟩ := exists_zlotnik_threshold hg_lim N₁
  ⟨ζBar, hζ, zlotnik_le_of_integral_eq hN₀ hg hy heq hb hζ⟩

/-- **Anchored integral formulation of Zlotnik's inequality.** -/
theorem zlotnik_le_of_eq_add_integral {a T : ℝ} {g y b : ℝ → ℝ} {N₀ N₁ ζBar : ℝ}
    (hN₀ : 0 ≤ N₀) (hg : Continuous g) (hy : ContinuousOn y (Icc a T))
    (hy_eq : ∀ t ∈ Icc a T, y t = y a + (∫ s in a..t, g (y s)) + (b t - b a))
    (hb : ∀ t₁ t₂, a ≤ t₁ → t₁ < t₂ → t₂ ≤ T → b t₂ - b t₁ ≤ N₀ + N₁ * (t₂ - t₁))
    (hdamp : ∀ ζ, ζBar ≤ ζ → g ζ ≤ -N₁) :
    ∀ t ∈ Icc a T, y t ≤ max (y a) ζBar + N₀ := by
  refine zlotnik_le_of_integral_eq hN₀ hg hy (fun t₁ t₂ ht₁ ht₁₂ ht₂ ↦ ?_) hb hdamp
  have hgy : ContinuousOn (fun s ↦ g (y s)) (Icc a T) := hg.comp_continuousOn hy
  rw [hy_eq t₁ ⟨ht₁, ht₁₂.trans ht₂⟩, hy_eq t₂ ⟨ht₁.trans ht₁₂, ht₂⟩,
    ← intervalIntegral.integral_interval_sub_left
      ((hgy.mono (Icc_subset_Icc_right ht₂)).intervalIntegrable_of_Icc (ht₁.trans ht₁₂))
      ((hgy.mono (Icc_subset_Icc_right (ht₁₂.trans ht₂))).intervalIntegrable_of_Icc ht₁)]
  ring

/-- **Sobolev `W^{1,1}` integral-derivative form of Zlotnik's inequality.** -/
theorem zlotnik_le_of_integral_deriv_eq {a T : ℝ} {g y b b' : ℝ → ℝ} {N₀ N₁ ζBar : ℝ}
    (hN₀ : 0 ≤ N₀) (hg : Continuous g) (hy : ContinuousOn y (Icc a T))
    (hb'_int : IntegrableOn b' (Icc a T))
    (hy_eq : ∀ t ∈ Icc a T, y t = y a + ∫ s in a..t, (g (y s) + b' s))
    (hb_eq : ∀ t ∈ Icc a T, b t = b a + ∫ s in a..t, b' s)
    (hb : ∀ t₁ t₂, a ≤ t₁ → t₁ < t₂ → t₂ ≤ T → b t₂ - b t₁ ≤ N₀ + N₁ * (t₂ - t₁))
    (hdamp : ∀ ζ, ζBar ≤ ζ → g ζ ≤ -N₁) :
    ∀ t ∈ Icc a T, y t ≤ max (y a) ζBar + N₀ := by
  refine zlotnik_le_of_eq_add_integral hN₀ hg hy (fun t ht ↦ ?_) hb hdamp
  have hgy : IntervalIntegrable (fun s ↦ g (y s)) volume a t :=
    ((hg.comp_continuousOn hy).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hb't : IntervalIntegrable b' volume a t :=
    (hb'_int.mono_set (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
  rw [hy_eq t ht, intervalIntegral.integral_add hgy hb't, hb_eq t ht]; ring

/-- **Differential (`HasDerivAt`) form of Zlotnik's inequality.** -/
theorem zlotnik_le_of_hasDerivAt {a T : ℝ} {g y b b' : ℝ → ℝ} {N₀ N₁ ζBar : ℝ}
    (hN₀ : 0 ≤ N₀) (hg : Continuous g) (hy : ContinuousOn y (Icc a T))
    (hb_cont : ContinuousOn b (Icc a T))
    (hy' : ∀ t ∈ Ioo a T, HasDerivAt y (g (y t) + b' t) t)
    (hb' : ∀ t ∈ Ioo a T, HasDerivAt b (b' t) t)
    (hb : ∀ t₁ t₂, a ≤ t₁ → t₁ < t₂ → t₂ ≤ T → b t₂ - b t₁ ≤ N₀ + N₁ * (t₂ - t₁))
    (hdamp : ∀ ζ, ζBar ≤ ζ → g ζ ≤ -N₁) :
    ∀ t ∈ Icc a T, y t ≤ max (y a) ζBar + N₀ := by
  refine zlotnik_le_of_integral_eq hN₀ hg hy (fun t₁ t₂ ht₁ ht₁₂ ht₂ ↦ ?_) hb hdamp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁₂
    ((hy.sub hb_cont).mono (Icc_subset_Icc ht₁ ht₂))
    (fun s hs ↦ ((hy' s ⟨ht₁.trans_lt hs.1, hs.2.trans_le ht₂⟩).sub
      (hb' s ⟨ht₁.trans_lt hs.1, hs.2.trans_le ht₂⟩)).congr_deriv
      (by simp [Function.comp_apply]))
    (((hg.comp_continuousOn hy).mono
      (Icc_subset_Icc ht₁ ht₂)).intervalIntegrable_of_Icc ht₁₂)
  simp only [Pi.sub_apply, Function.comp_apply] at hftc; linarith

/-- **Two-regime piecewise Zlotnik inequality.** -/
theorem zlotnik_two_regime {a t₀ T : ℝ} (hat₀ : a ≤ t₀) (ht₀T : t₀ ≤ T) {g y b : ℝ → ℝ}
    {N₀₁ N₀₂ N₁ ζBar : ℝ} (hN₀₁ : 0 ≤ N₀₁) (hN₀₂ : 0 ≤ N₀₂)
    (hg : Continuous g) (hy : ContinuousOn y (Icc a T))
    (heq : ∀ t₁ t₂, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
      y t₂ - y t₁ = (∫ s in t₁..t₂, g (y s)) + (b t₂ - b t₁))
    (hb₁ : ∀ t₁ t₂, a ≤ t₁ → t₁ < t₂ → t₂ ≤ t₀ → b t₂ - b t₁ ≤ N₀₁ + N₁ * (t₂ - t₁))
    (hb₂ : ∀ t₁ t₂, t₀ ≤ t₁ → t₁ < t₂ → t₂ ≤ T → b t₂ - b t₁ ≤ N₀₂ + N₁ * (t₂ - t₁))
    (hdamp : ∀ ζ, ζBar ≤ ζ → g ζ ≤ -N₁) :
    (∀ t ∈ Icc a t₀, y t ≤ max (y a) ζBar + N₀₁) ∧
      (∀ t ∈ Icc a T, y t ≤ max (y a) ζBar + N₀₁ + N₀₂) := by
  have hreg₁ := zlotnik_le_of_integral_eq hN₀₁ hg (hy.mono (Icc_subset_Icc_right ht₀T))
    (fun _ _ h₁ h₁₂ h₂ ↦ heq _ _ h₁ h₁₂ (h₂.trans ht₀T)) hb₁ hdamp
  have hreg₂ := zlotnik_le_of_integral_eq hN₀₂ hg (hy.mono (Icc_subset_Icc_left hat₀))
    (fun _ _ h₁ h₁₂ h₂ ↦ heq _ _ (hat₀.trans h₁) h₁₂ h₂) hb₂ hdamp
  refine ⟨hreg₁, fun t ht ↦ ?_⟩
  rcases le_or_gt t t₀ with htt₀ | ht₀t
  · linarith [hreg₁ t ⟨ht.1, htt₀⟩]
  · have hmax : max (y t₀) ζBar ≤ max (y a) ζBar + N₀₁ :=
      max_le (hreg₁ t₀ ⟨hat₀, le_rfl⟩) (by linarith [le_max_right (y a) ζBar])
    linarith [hreg₂ t ⟨ht₀t.le, ht.2⟩]

end Zlotnik

/-! ### 2. Dissipative Exponentially Weighted Lyapunov Decay -/

section DissipativeLyapunov

private lemma continuous_mul_exp (c η : ℝ) : Continuous (fun s ↦ c * Real.exp (η * s)) :=
  continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))

private lemma continuousOn_setIntegral_Ioc {f : ℝ → ℝ} {a T : ℝ} (haT : a ≤ T)
    (hf : IntegrableOn f (Icc a T) volume) :
    ContinuousOn (fun r ↦ ∫ s in Ioc a r, f s) (Icc a T) := by
  have hpr := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (by rwa [uIcc_of_le haT] : IntegrableOn f (uIcc a T))
  rw [uIcc_of_le haT] at hpr
  exact hpr.congr fun s hs ↦ by simp [intervalIntegral.integral_of_le hs.1]

private lemma integrableOn_exp_mul {f : ℝ → ℝ} {a t η : ℝ}
    (hf : IntegrableOn f (Ioc a t) volume) :
    IntegrableOn (fun s ↦ Real.exp (η * s) * f s) (Ioc a t) volume :=
  (hf.continuousOn_mul_of_subset (continuous_mul_exp 1 η).continuousOn
    isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self).congr_fun
    (fun _ _ ↦ by simp) measurableSet_Ioc

private lemma integral_mul_exp (u t η : ℝ) :
    (∫ s in u..t, η * Real.exp (η * s)) = Real.exp (η * t) - Real.exp (η * u) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ ((hasDerivAt_id s).const_mul η).exp.congr_deriv (by simp [mul_comm η]))
    ((continuous_mul_exp η η).intervalIntegrable u t)

private lemma fubini_exp_mul_integral_ibp {f : ℝ → ℝ} {a t η : ℝ}
    (hf : IntegrableOn f (Ioc a t) volume) :
    η * ∫ s in Ioc a t, Real.exp (η * s) * ∫ u in Ioc a s, f u =
      Real.exp (η * t) * (∫ u in Ioc a t, f u) - ∫ u in Ioc a t, Real.exp (η * u) * f u := by
  let g : ℝ → ℝ := fun s ↦ η * Real.exp (η * s)
  let F : ℝ → ℝ → ℝ :=
    fun u s ↦ ({p : ℝ × ℝ | p.1 ≤ p.2}).indicator (fun p ↦ f p.1 * g p.2) (u, s)
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc a t)).prod (volume.restrict (Ioc a t))) :=
    (hf.mul_prod ((continuous_mul_exp η η).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)).indicator (isClosed_le continuous_fst continuous_snd).measurableSet
  have hcol : (∫ s in Ioc a t, ∫ u in Ioc a t, F u s) =
      η * ∫ s in Ioc a t, Real.exp (η * s) * ∫ u in Ioc a s, f u := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [show (fun u ↦ F u s) = (Iic s).indicator (fun u ↦ f u * g s) from by
          ext u; by_cases h : u ≤ s <;> simp [F, h],
      setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hs.2,
      integral_mul_const]
    dsimp [g]; ring
  have hrow : (∫ u in Ioc a t, ∫ s in Ioc a t, F u s) =
      Real.exp (η * t) * (∫ u in Ioc a t, f u) - ∫ u in Ioc a t, Real.exp (η * u) * f u := by
    rw [← integral_const_mul,
      ← integral_sub (hf.const_mul (Real.exp (η * t))) (integrableOn_exp_mul hf)]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [show (fun s ↦ F u s) = (Ici u).indicator (fun s ↦ f u * g s) from by
          ext s; by_cases h : u ≤ s <;> simp [F, h],
      setIntegral_indicator measurableSet_Ici, show Ioc a t ∩ Ici u = Icc u t from
        Subset.antisymm (fun _ h ↦ ⟨h.2, h.1.2⟩) (fun _ h ↦ ⟨⟨hu.1.trans_le h.1, h.2⟩, h.1⟩),
      integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hu.2, integral_mul_exp]
    ring
  linarith [integral_integral_swap hF_int]

private lemma exp_mul_le_and_setIntegral_le_of_sum_le {a T η : ℝ} (haT : a ≤ T)
    {L D : ℝ → ℝ} (hD₀ : ∀ s ∈ Icc a T, 0 ≤ D s) (hLT : 0 ≤ L T)
    (hsum : ∀ t ∈ Icc a T, Real.exp (η * t) * L t +
      ∫ s in Ioc a t, Real.exp (η * s) * D s ≤ Real.exp (η * a) * L a) :
    (∀ t ∈ Icc a T, Real.exp (η * t) * L t ≤ Real.exp (η * a) * L a) ∧
      ∫ s in Ioc a T, Real.exp (η * s) * D s ≤ Real.exp (η * a) * L a :=
  ⟨fun t ht ↦ by
    have hnn : 0 ≤ ∫ s in Ioc a t, Real.exp (η * s) * D s := setIntegral_nonneg
      measurableSet_Ioc fun s hs ↦
        mul_nonneg (Real.exp_pos _).le (hD₀ s ⟨hs.1.le, hs.2.trans ht.2⟩)
    linarith [hsum t ht],
   by linarith [hsum T ⟨haT, le_rfl⟩, mul_nonneg (Real.exp_pos (η * T)).le hLT]⟩

/-- **Integral dissipative exponentially weighted Lyapunov inequality.** -/
theorem exp_mul_add_setIntegral_le_of_dissipative {a T η : ℝ} (hη : 0 ≤ η)
    {L D : ℝ → ℝ} (hL : ContinuousOn L (Icc a T)) (hD_int : IntegrableOn D (Icc a T))
    (hdiss : ∀ t₁ t₂, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
      L t₂ - L t₁ + ∫ s in Ioc t₁ t₂, (η * L s + D s) ≤ 0) :
    ∀ t ∈ Icc a T, Real.exp (η * t) * L t + ∫ s in Ioc a t, Real.exp (η * s) * D s ≤
      Real.exp (η * a) * L a := by
  intro t ht; rcases ht.1.eq_or_lt with rfl | hat; · simp
  let f : ℝ → ℝ := fun s ↦ η * L s + D s; let K : ℝ → ℝ := fun s ↦ ∫ u in Ioc a s, f u
  let g : ℝ → ℝ := fun s ↦ η * Real.exp (η * s)
  have hsub : Icc a t ⊆ Icc a T := Icc_subset_Icc_right ht.2
  have hsub_oc : Ioc a t ⊆ Icc a T := Ioc_subset_Icc_self.trans hsub
  have hf_int : IntegrableOn f (Icc a T) volume := (hL.integrableOn_Icc.const_mul η).add hD_int
  have hK_cont := continuousOn_setIntegral_Ioc (ht.1.trans ht.2) hf_int
  have h_int : ∀ {h : ℝ → ℝ}, ContinuousOn h (Icc a T) →
      IntegrableOn (fun s ↦ g s * h s) (Ioc a t) volume := fun hh ↦
    (((continuous_mul_exp η η).continuousOn.mul hh).mono hsub).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hφ_anti : ∀ s ∈ Icc a t, L t + K t ≤ L s + K s := fun s hs ↦ by
    have hU := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hf_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (hs.2.trans ht.2))))
      (hf_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2)))
    rw [Ioc_union_Ioc_eq_Ioc hs.1 hs.2] at hU; linarith [hdiss s t hs.1 hs.2 ht.2]
  have hmono := setIntegral_mono_on (h_int continuousOn_const) (h_int (hL.add hK_cont))
    measurableSet_Ioc fun s hs ↦ mul_le_mul_of_nonneg_left (hφ_anti s (Ioc_subset_Icc_self hs))
      (mul_nonneg hη (Real.exp_pos _).le)
  have hmono' : (∫ s in Ioc a t, g s * (L t + K t)) ≤ ∫ s in Ioc a t, g s * (L s + K s) := hmono
  have hftc : (∫ s in Ioc a t, g s * (L t + K t)) =
      Real.exp (η * t) * L t + Real.exp (η * t) * K t -
        Real.exp (η * a) * (L t + K t) := by
    rw [integral_mul_const, ← intervalIntegral.integral_of_le hat.le, integral_mul_exp]; ring
  have hsplit_φ : (∫ s in Ioc a t, g s * (L s + K s)) =
      (∫ s in Ioc a t, g s * L s) + η * ∫ s in Ioc a t, Real.exp (η * s) * K s := by
    rw [← integral_const_mul, ← integral_add (h_int hL) ((h_int hK_cont).congr_fun
      (fun _ _ ↦ by dsimp [g]; ring) measurableSet_Ioc)]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by dsimp [g]; ring
  have hD_split : (∫ u in Ioc a t, Real.exp (η * u) * f u) =
      (∫ u in Ioc a t, g u * L u) + ∫ u in Ioc a t, Real.exp (η * u) * D u := by
    rw [← integral_add (h_int hL) (integrableOn_exp_mul (η := η) (hD_int.mono_set hsub_oc))]
    exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by dsimp [f, g]; ring
  have hLa : Real.exp (η * a) * (L t + K t) ≤ Real.exp (η * a) * L a :=
    mul_le_mul_of_nonneg_left (by simpa [K] using hφ_anti a ⟨le_rfl, hat.le⟩) (Real.exp_pos _).le
  have hibp := fubini_exp_mul_integral_ibp (η := η) (hf_int.mono_set hsub_oc)
  change η * ∫ s in Ioc a t, Real.exp (η * s) * K s =
    Real.exp (η * t) * K t - ∫ u in Ioc a t, Real.exp (η * u) * f u at hibp
  linarith

/-- **Global dissipative Lyapunov decay and integrated dissipation bound.** -/
theorem exp_mul_le_and_setIntegral_le_of_dissipative {a T η : ℝ} (haT : a ≤ T) (hη : 0 ≤ η)
    {L D : ℝ → ℝ} (hL : ContinuousOn L (Icc a T)) (hD_int : IntegrableOn D (Icc a T))
    (hD₀ : ∀ s ∈ Icc a T, 0 ≤ D s) (hLT : 0 ≤ L T)
    (hdiss : ∀ t₁ t₂, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
      L t₂ - L t₁ + ∫ s in Ioc t₁ t₂, (η * L s + D s) ≤ 0) :
    (∀ t ∈ Icc a T, Real.exp (η * t) * L t ≤ Real.exp (η * a) * L a) ∧
      ∫ s in Ioc a T, Real.exp (η * s) * D s ≤ Real.exp (η * a) * L a :=
  exp_mul_le_and_setIntegral_le_of_sum_le haT hD₀ hLT
    (exp_mul_add_setIntegral_le_of_dissipative hη hL hD_int hdiss)

/-- **Differential dissipative exponentially weighted Lyapunov inequality.** -/
theorem exp_mul_add_integral_le_of_hasDerivAt_le {a T η : ℝ} {L L' D : ℝ → ℝ}
    (hL : ContinuousOn L (Icc a T)) (hD_int : IntegrableOn D (Icc a T))
    (hL' : ∀ s ∈ Ioo a T, HasDerivAt L (L' s) s) (hL'_int : IntervalIntegrable L' volume a T)
    (hineq : ∀ s ∈ Ioo a T, L' s + η * L s + D s ≤ 0) :
    ∀ t ∈ Icc a T, Real.exp (η * t) * L t + ∫ s in Ioc a t, Real.exp (η * s) * D s ≤
      Real.exp (η * a) * L a := by
  intro t ht; rcases ht.1.eq_or_lt with rfl | hat; · simp
  let g' : ℝ → ℝ := fun s ↦ Real.exp (η * s) * (L' s + η * L s)
  have hsub : Icc a t ⊆ Icc a T := Icc_subset_Icc_right ht.2
  have hexp_c : Continuous (fun s ↦ Real.exp (η * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hL'_sub : IntervalIntegrable L' volume a t :=
    hL'_int.mono_set (by rw [uIcc_of_le hat.le, uIcc_of_le (ht.1.trans ht.2)]; exact hsub)
  have hg'_int : IntervalIntegrable g' volume a t :=
    ((hL'_sub.continuousOn_mul hexp_c.continuousOn).add (((hexp_c.continuousOn.mul
        ((continuousOn_const (c := η)).mul hL)).mono hsub).intervalIntegrable_of_Icc
        hat.le)).congr_ae (ae_of_all _ fun s ↦ by simp only [g', Pi.mul_apply]; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat.le
    ((hexp_c.continuousOn.mul hL).mono hsub)
    (fun s hs ↦ ((((hasDerivAt_id s).const_mul η).exp).mul
      (hL' s ⟨hs.1, hs.2.trans_le ht.2⟩)).congr_deriv (by simp [g', mul_comm η]; ring)) hg'_int
  have hmono : (∫ s in a..t, g' s) ≤ ∫ s in a..t, -(Real.exp (η * s) * D s) := by
    refine intervalIntegral.integral_mono_ae_restrict hat.le hg'_int
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hat.le).mpr (integrableOn_exp_mul
        (hD_int.mono_set (Ioc_subset_Icc_self.trans hsub))).neg) ?_
    rw [Filter.EventuallyLE, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
      ae_restrict_iff' measurableSet_Ioo]
    filter_upwards with s hs
    simpa [g', mul_neg] using mul_le_mul_of_nonneg_left
      (by linarith [hineq s ⟨hs.1, hs.2.trans_le ht.2⟩] : L' s + η * L s ≤ -D s)
      (Real.exp_pos (η * s)).le
  simp only [Pi.mul_apply] at hftc
  rw [hftc, intervalIntegral.integral_neg, intervalIntegral.integral_of_le hat.le] at hmono
  linarith

/-- **Global differential dissipative Lyapunov decay and integrated dissipation bound.** -/
theorem exp_mul_le_and_setIntegral_le_of_hasDerivAt_le {a T η : ℝ} (haT : a ≤ T)
    {L L' D : ℝ → ℝ} (hL : ContinuousOn L (Icc a T)) (hD_int : IntegrableOn D (Icc a T))
    (hD₀ : ∀ s ∈ Icc a T, 0 ≤ D s) (hLT : 0 ≤ L T)
    (hL' : ∀ s ∈ Ioo a T, HasDerivAt L (L' s) s) (hL'_int : IntervalIntegrable L' volume a T)
    (hineq : ∀ s ∈ Ioo a T, L' s + η * L s + D s ≤ 0) :
    (∀ t ∈ Icc a T, Real.exp (η * t) * L t ≤ Real.exp (η * a) * L a) ∧
      ∫ s in Ioc a T, Real.exp (η * s) * D s ≤ Real.exp (η * a) * L a :=
  exp_mul_le_and_setIntegral_le_of_sum_le haT hD₀ hLT
    (exp_mul_add_integral_le_of_hasDerivAt_le hL hD_int hL' hL'_int hineq)

end DissipativeLyapunov

/-! ### 3. Logarithmic Grönwall and BKM Algebraic Inequalities -/

section LogGronwall

private lemma one_le_log_exp_add {x : ℝ} (hx : 0 ≤ x) : 1 ≤ Real.log (Real.exp 1 + x) :=
  (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hx))

/-- **Elementary BKM fractional-power logarithmic inequality.** -/
theorem one_add_rpow_mul_log_le {α x y : ℝ}
    (hα : α ∈ Ioo 0 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1 + x ^ α) * Real.log (Real.exp 1 + y + x) ≤
      2 * (1 + (1 - α)⁻¹) * (1 + x) * Real.log (Real.exp 1 + y) := by
  set β : ℝ := 1 - α; have hβ0 : 0 < β := sub_pos.mpr hα.2
  have hey_ge : Real.exp 1 ≤ Real.exp 1 + y := le_add_of_nonneg_right hy
  have hey_pos : 0 < Real.exp 1 + y := (Real.exp_pos 1).trans_le hey_ge
  have hsubadd : (1 + x) ^ β ≤ 1 + x ^ β := by
    simpa only [Real.one_rpow] using Real.rpow_add_le_add_rpow (a := 1) (b := x)
      zero_le_one hx hβ0.le (sub_le_self 1 hα.1.le)
  have hlog1x : Real.log (1 + x) ≤ β⁻¹ * x ^ β := (le_inv_mul_iff₀ hβ0).mpr (by
    linarith [(Real.log_rpow (by linarith : 0 < 1 + x) β).symm,
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < 1 + x) β)])
  have h_pow : x ^ α * Real.log (1 + x) ≤ β⁻¹ * x := by
    rcases hx.eq_or_lt with rfl | hxp; · simp [Real.zero_rpow hα.1.ne']
    exact (mul_le_mul_of_nonneg_left hlog1x (Real.rpow_nonneg hx α)).trans_eq
      (by rw [mul_left_comm, ← Real.rpow_add hxp, add_sub_cancel, Real.rpow_one])
  have hmul_log : (1 + x ^ α) * Real.log (1 + x) ≤
      (1 + β⁻¹) * (1 + x) * Real.log (Real.exp 1 + y) := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
    calc (1 + x ^ α) * Real.log (1 + x) = Real.log (1 + x) + x ^ α * Real.log (1 + x) := by ring
      _ ≤ (1 + β⁻¹) * (1 + x) := by nlinarith [show 0 ≤ β⁻¹ by positivity]
      _ ≤ (1 + β⁻¹) * (1 + x) * Real.log (Real.exp 1 + y) :=
          le_mul_of_one_le_right (by positivity) (one_le_log_exp_add hy)
  have hxα_le : 1 + x ^ α ≤ 2 * (1 + x) := by
    rcases le_or_gt x 1 with hx1 | hx1
    · linarith [Real.rpow_le_one hx hx1 hα.1.le]
    · linarith [show x ^ α ≤ x by simpa using Real.rpow_le_rpow_of_exponent_le hx1.le hα.2.le]
  have hlog_split :
      Real.log (Real.exp 1 + y + x) ≤ Real.log (Real.exp 1 + y) + Real.log (1 + x) := by
    have : 1 ≤ Real.exp 1 + y := (Real.one_le_exp zero_le_one).trans hey_ge
    exact (Real.log_le_log (by linarith) (by nlinarith)).trans_eq
      (Real.log_mul hey_pos.ne' (by linarith))
  have h1_lt_inv : 1 < β⁻¹ := (one_lt_inv₀ hβ0).mpr (by linarith [hα.1])
  have hmain : (1 + x ^ α) * Real.log (Real.exp 1 + y + x) ≤
      (3 + β⁻¹) * (1 + x) * Real.log (Real.exp 1 + y) := by
    linarith [mul_le_mul_of_nonneg_left hlog_split (by positivity : 0 ≤ 1 + x ^ α),
      mul_le_mul_of_nonneg_right hxα_le
        (by linarith [one_le_log_exp_add hy] : 0 ≤ Real.log (Real.exp 1 + y))]
  exact hmain.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    (by linarith [one_le_log_exp_add hy]))

private lemma rpow_sub_exp_of_log_le {ua yt E : ℝ} (hua : 0 < ua) (hyt : 0 < Real.exp 1 + yt)
    (hlog : Real.log (Real.exp 1 + yt) ≤ Real.log ua * E) : yt ≤ ua ^ E - Real.exp 1 := by
  have hexp : Real.exp (Real.log (Real.exp 1 + yt)) ≤ Real.exp (Real.log (ua ^ E)) := by
    rw [Real.log_rpow hua, mul_comm E]; exact Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hyt, Real.exp_log (Real.rpow_pos_of_pos hua E)] at hexp; linarith

private lemma log_exp_one_add_props {a T : ℝ} {y : ℝ → ℝ}
    (hy : ContinuousOn y (Icc a T)) (hy₀ : ∀ s ∈ Icc a T, 0 ≤ y s) :
    (∀ s ∈ Icc a T, 0 < Real.exp 1 + y s) ∧
      (∀ s ∈ Icc a T, 1 ≤ Real.log (Real.exp 1 + y s)) ∧
      ContinuousOn (fun s ↦ Real.log (Real.exp 1 + y s)) (Icc a T) :=
  ⟨fun s hs ↦ (Real.exp_pos 1).trans_le (le_add_of_nonneg_right (hy₀ s hs)),
    fun s hs ↦ one_le_log_exp_add (hy₀ s hs),
    (continuousOn_const.add hy).log fun s hs ↦
      ((Real.exp_pos 1).trans_le (le_add_of_nonneg_right (hy₀ s hs))).ne'⟩

private lemma sum_Ioc_eq_Ioc {f : ℝ → ℝ} {τ : ℕ → ℝ} (hτ : Monotone τ) :
    ∀ {n : ℕ}, IntegrableOn f (Ioc (τ 0) (τ n)) volume →
      ∑ k ∈ Finset.range n, ∫ s in Ioc (τ k) (τ (k + 1)), f s =
        ∫ s in Ioc (τ 0) (τ n), f s
  | 0, _ => by simp
  | k + 1, hf => by
    have hk0 : τ 0 ≤ τ k := hτ (Nat.zero_le k)
    have hk1 : Ioc (τ 0) (τ k) ⊆ Ioc (τ 0) (τ (k + 1)) :=
      Ioc_subset_Ioc_right (hτ (Nat.le_succ k))
    rw [Finset.sum_range_succ, sum_Ioc_eq_Ioc hτ (hf.mono_set hk1),
      ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hf.mono_set hk1) (hf.mono_set (Ioc_subset_Ioc_left hk0)),
      Ioc_union_Ioc_eq_Ioc hk0 (hτ (Nat.le_succ k))]

private lemma log_exp_one_add_sub_le_setIntegral {a T t : ℝ} {y w : ℝ → ℝ}
    (hy : ContinuousOn y (Icc a T)) (hy₀ : ∀ s ∈ Icc a T, 0 ≤ y s)
    (hw_int : IntegrableOn w (Icc a T)) (hw₀ : ∀ s ∈ Icc a T, 0 ≤ w s)
    (hineq : ∀ t₁ t₂, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → y t₂ - y t₁ ≤
      ∫ s in Ioc t₁ t₂, w s * (Real.exp 1 + y s) * Real.log (Real.exp 1 + y s))
    (ht : t ∈ Icc a T) : Real.log (Real.exp 1 + y t) ≤
      Real.log (Real.exp 1 + y a) + ∫ s in Ioo a t, w s * Real.log (Real.exp 1 + y s) := by
  let u : ℝ → ℝ := fun s ↦ Real.exp 1 + y s; let φ : ℝ → ℝ := fun s ↦ Real.log (u s)
  rcases ht.1.eq_or_lt with rfl | hat; · simp
  obtain ⟨hu_pos, hφ_ge, hφ_cont⟩ := log_exp_one_add_props hy hy₀
  have hu_ge : ∀ s ∈ Icc a T, Real.exp 1 ≤ u s := fun s hs ↦ le_add_of_nonneg_right (hy₀ s hs)
  have hu_cont : ContinuousOn u (Icc a T) := continuousOn_const.add hy
  have hsub : Icc a t ⊆ Icc a T := Icc_subset_Icc_right ht.2
  have hwφ_int : IntegrableOn (fun s ↦ w s * φ s) (Icc a t) volume :=
    (hw_int.mono_set hsub).mul_continuousOn_of_subset (hφ_cont.mono hsub)
      measurableSet_Icc isCompact_Icc Subset.rfl
  have hwuφ_int : IntegrableOn (fun s ↦ w s * u s * φ s) (Icc a t) volume :=
    ((hw_int.mono_set hsub).mul_continuousOn_of_subset ((hu_cont.mul hφ_cont).mono hsub)
      measurableSet_Icc isCompact_Icc Subset.rfl).congr_fun
      (fun _ _ ↦ by simp only [Pi.mul_apply]; ring) measurableSet_Icc
  have hlin : ∀ ε > 0, φ t - φ a ≤ (1 + ε) * ∫ s in Ioc a t, w s * φ s := fun ε hε ↦ by
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (hu_cont.mono hsub))
      (ε * Real.exp 1) (mul_pos hε (Real.exp_pos 1))
    obtain ⟨n, hn⟩ := exists_nat_gt ((t - a) / δ)
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦
      not_lt_of_ge (div_nonneg (sub_nonneg.mpr hat.le) hδ.le) (by simpa [h0] using hn)
    let h : ℝ := (t - a) / n; let τ : ℕ → ℝ := fun k ↦ a + k * h
    have hτ_step : h < δ := (div_lt_iff₀ (by positivity : (0 : ℝ) < n)).mpr
      (((div_lt_iff₀ hδ).mp hn).trans_eq (mul_comm _ _))
    have hτn : τ n = t := by dsimp [τ, h]; field_simp [(by positivity : (n : ℝ) ≠ 0)]; ring
    have hτ_mono : Monotone τ := fun i j hij ↦ by
      have hh : 0 ≤ h := div_nonneg (sub_nonneg.mpr hat.le) (Nat.cast_nonneg n)
      dsimp [τ]; gcongr
    have hτ_mem : ∀ k ≤ n, τ k ∈ Icc a t := fun k hk ↦
      ⟨by simpa [τ] using hτ_mono (Nat.zero_le k), hτn ▸ hτ_mono hk⟩
    have hsub_step : ∀ k < n, φ (τ (k + 1)) - φ (τ k) ≤
        (1 + ε) * ∫ s in Ioc (τ k) (τ (k + 1)), w s * φ s := fun k hk ↦ by
      have hk_at := hτ_mem k hk.le; have hk1_at := hτ_mem (k + 1) hk
      have hkT := hsub hk_at; have hk1T := hsub hk1_at; have huk_pos : 0 < u (τ k) := hu_pos _ hkT
      have hlog_step : φ (τ (k + 1)) - φ (τ k) ≤ (y (τ (k + 1)) - y (τ k)) / u (τ k) := by
        rw [← Real.log_div (hu_pos _ hk1T).ne' huk_pos.ne']
        refine (Real.log_le_sub_one_of_pos (div_pos (hu_pos _ hk1T) huk_pos)).trans_eq ?_
        rw [div_sub_one huk_pos.ne']; simp only [u]; ring
      have hsub_k : Ioc (τ k) (τ (k + 1)) ⊆ Icc a t :=
        Ioc_subset_Icc_self.trans (Icc_subset_Icc hk_at.1 hk1_at.2)
      have hint_mono : (∫ s in Ioc (τ k) (τ (k + 1)), w s * u s * φ s) ≤
          ((1 + ε) * u (τ k)) * ∫ s in Ioc (τ k) (τ (k + 1)), w s * φ s := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hwuφ_int.mono_set hsub_k)
          ((hwφ_int.mono_set hsub_k).const_mul _) measurableSet_Ioc fun s hs ↦ ?_
        have hsT := hsub ⟨hk_at.1.trans hs.1.le, hs.2.trans hk1_at.2⟩
        have huc_s := hδ_uc s ⟨hk_at.1.trans hs.1.le, hs.2.trans hk1_at.2⟩ (τ k) hk_at (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
          linarith [hs.2, show τ (k + 1) - τ k = h by dsimp [τ]; push_cast; ring])
        have hus : u s ≤ (1 + ε) * u (τ k) := by
          linarith [(le_abs_self (u s - u (τ k))).trans
            ((Real.dist_eq _ _ ▸ huc_s).le.trans
              (mul_le_mul_of_nonneg_left (hu_ge (τ k) hkT) hε.le))]
        exact (by ring : w s * u s * φ s = u s * (w s * φ s)).le.trans
          (mul_le_mul_of_nonneg_right hus (mul_nonneg (hw₀ s hsT) (by linarith [hφ_ge s hsT])))
      refine hlog_step.trans ((div_le_div_of_nonneg_right
        ((hineq _ _ hkT.1 (hτ_mono (Nat.le_succ k)) hk1T.2).trans hint_mono)
        huk_pos.le).trans_eq (by field_simp [huk_pos.ne']))
    have hsum := Finset.sum_le_sum fun k (hk : k ∈ Finset.range n) ↦
      hsub_step k (Finset.mem_range.mp hk)
    rw [Finset.sum_range_sub (fun k ↦ φ (τ k)) n, hτn, show τ 0 = a by simp [τ],
      ← Finset.mul_sum, sum_Ioc_eq_Ioc hτ_mono
        (by simpa [τ, hτn] using hwφ_int.mono_set Ioc_subset_Icc_self),
      show τ 0 = a by simp [τ], hτn] at hsum
    exact hsum
  suffices φ t - φ a ≤ ∫ s in Ioc a t, w s * φ s by rw [← integral_Ioc_eq_integral_Ioo]; linarith
  by_contra hnot; push Not at hnot; set I : ℝ := ∫ s in Ioc a t, w s * φ s
  have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_Ioc fun s hs ↦
    mul_nonneg (hw₀ s (hsub (Ioc_subset_Icc_self hs)))
      (by linarith [hφ_ge s (hsub (Ioc_subset_Icc_self hs))])
  rcases hI_nn.eq_or_lt with hI0 | hIpos
  · linarith [hlin 1 zero_lt_one]
  · have := hlin ((φ t - φ a - I) / (2 * I)) (by positivity)
    linarith [show ((φ t - φ a - I) / (2 * I)) * I = (φ t - φ a - I) / 2 by field_simp [hIpos.ne']]

/-- **Logarithmic Grönwall inequality (integral form).** -/
theorem log_exp_one_add_le_of_integral_le {a T : ℝ} {y w : ℝ → ℝ}
    (hy : ContinuousOn y (Icc a T)) (hy₀ : ∀ s ∈ Icc a T, 0 ≤ y s)
    (hw_int : IntegrableOn w (Icc a T)) (hw₀ : ∀ s ∈ Icc a T, 0 ≤ w s)
    (hineq : ∀ t₁ t₂, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → y t₂ - y t₁ ≤
      ∫ s in Ioc t₁ t₂, w s * (Real.exp 1 + y s) * Real.log (Real.exp 1 + y s)) :
    ∀ t ∈ Icc a T,
      Real.log (Real.exp 1 + y t) ≤
          Real.log (Real.exp 1 + y a) * Real.exp (∫ s in Ioc a t, w s) ∧
        y t ≤ (Real.exp 1 + y a) ^ Real.exp (∫ s in Ioc a t, w s) - Real.exp 1 := by
  let φ : ℝ → ℝ := fun s ↦ Real.log (Real.exp 1 + y s)
  obtain ⟨hu_pos, hφ_ge, hφ_cont⟩ := log_exp_one_add_props hy hy₀
  have hae : ∀ᵐ t ∂volume.restrict (Ioo a T), φ t ≤ φ a * Real.exp (∫ s in Ioc a t, w s) := by
    rcases le_or_gt T a with hTa | haT; · simp [Ioo_eq_empty_of_le hTa]
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hφ_cont
    have hgr := ae_le_mul_exp_of_ae_le_add_setIntegral (by linarith [hφ_ge a ⟨le_rfl, haT.le⟩])
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
        show (0 : ℝ) ≤ φ s by linarith [hφ_ge s (Ioo_subset_Icc_self hs)])
      ⟨M, ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
        hM (mem_image_of_mem φ (Ioo_subset_Icc_self hs))⟩ (hw_int.mono_set Ioo_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
        log_exp_one_add_sub_le_setIntegral hy hy₀ hw_int hw₀ hineq (Ioo_subset_Icc_self hs))
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hgr] with t ht htle
    rwa [show ∫ s in Ioo a t, max (w s) 0 = ∫ s in Ioc a t, w s from by
      rw [← integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        max_eq_left (hw₀ s ⟨hs.1.le, hs.2.trans ht.2.le⟩)] at htle
  intro t ht; have haT : a ≤ T := ht.1.trans ht.2
  let W : ℝ → ℝ := fun r ↦ φ a * Real.exp (∫ s in Ioc a r, w s)
  have hlog : φ t ≤ W t := by
    rcases haT.eq_or_lt with hEq | haT_lt
    · rw [show t = a by linarith [ht.1, ht.2, hEq]]; simp [W]
    have hpos_ae : (fun s ↦ max (φ s - W s) 0) =ᵐ[volume.restrict (Icc a T)] 0 := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [hae] with s hs; exact max_eq_right (sub_nonpos.mpr hs)
    have hW_cont : ContinuousOn W (Icc a T) := continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_setIntegral_Ioc haT hw_int))
    have heq := Measure.eqOn_Icc_of_ae_eq volume haT_lt.ne hpos_ae
      ((hφ_cont.sub hW_cont).sup continuousOn_const) continuousOn_const
    linarith [le_max_left (φ t - W t) 0, show max (φ t - W t) 0 = 0 from heq ht]
  exact ⟨hlog, rpow_sub_exp_of_log_le (hu_pos a ⟨le_rfl, haT⟩) (hu_pos t ht) hlog⟩

/-- **Logarithmic Grönwall inequality (differential `HasDerivAt` form).** -/
theorem log_exp_one_add_le_of_hasDerivAt {a T : ℝ} {y y' w : ℝ → ℝ}
    (hy : ContinuousOn y (Icc a T)) (hy₀ : ∀ s ∈ Icc a T, 0 ≤ y s)
    (hw : ContinuousOn w (Ioo a T)) (hw_int : IntervalIntegrable w volume a T)
    (hy' : ∀ s ∈ Ioo a T, HasDerivAt y (y' s) s)
    (hineq : ∀ s ∈ Ioo a T, y' s ≤ w s * (Real.exp 1 + y s) * Real.log (Real.exp 1 + y s)) :
    ∀ t ∈ Icc a T,
      Real.log (Real.exp 1 + y t) ≤
          Real.log (Real.exp 1 + y a) * Real.exp (∫ s in a..t, w s) ∧
        y t ≤ (Real.exp 1 + y a) ^ Real.exp (∫ s in a..t, w s) - Real.exp 1 := by
  intro t ht; have haT : a ≤ T := ht.1.trans ht.2
  obtain ⟨hu_pos, _, hφ_cont⟩ := log_exp_one_add_props hy hy₀
  have hsub : Icc a t ⊆ Icc a T := Icc_subset_Icc_right ht.2
  have hsub_oo : Ioo a t ⊆ Ioo a T := fun _ hs ↦ ⟨hs.1, hs.2.trans_le ht.2⟩
  have hlog := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht.1 (hφ_cont.mono hsub)
    (hw.mono hsub_oo) (hw_int.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le haT]; exact hsub))
    (fun s hs ↦ ((hy' s (hsub_oo hs)).const_add (Real.exp 1)).log
      (hu_pos s (Ioo_subset_Icc_self (hsub_oo hs))).ne')
    (fun s hs ↦ (div_le_iff₀ (hu_pos s (Ioo_subset_Icc_self (hsub_oo hs)))).mpr
      (by linarith [hineq s (hsub_oo hs)]))
  exact ⟨hlog, rpow_sub_exp_of_log_le (hu_pos a ⟨le_rfl, haT⟩) (hu_pos t ht) hlog⟩

/-- **Logarithmic Grönwall (`HasDerivWithinAt` form for `y' ≤ C (w y + w log (e + y))`).** -/
theorem log_exp_one_add_le_of_hasDerivWithinAt {a T C : ℝ} (hC : 0 ≤ C) {y y' w : ℝ → ℝ}
    (hy₀ : ∀ s ∈ Icc a T, 0 ≤ y s)
    (hw : ContinuousOn w (Ioo a T)) (hw_int : IntervalIntegrable w volume a T)
    (hw₀ : ∀ s ∈ Ioo a T, 0 ≤ w s)
    (hy' : ∀ s ∈ Icc a T, HasDerivWithinAt y (y' s) (Icc a T) s)
    (hineq : ∀ s ∈ Ioo a T, y' s ≤ C * (w s * y s + w s * Real.log (Real.exp 1 + y s))) :
    ∀ t ∈ Icc a T,
      Real.log (Real.exp 1 + y t) ≤
          Real.log (Real.exp 1 + y a) * Real.exp (2 * C * ∫ s in a..t, w s) ∧
        y t ≤ (Real.exp 1 + y a) ^ Real.exp (2 * C * ∫ s in a..t, w s) - Real.exp 1 := by
  have hbound := log_exp_one_add_le_of_hasDerivAt (a := a) (T := T) (w := fun s ↦ 2 * C * w s)
    (fun s hs ↦ (hy' s hs).continuousWithinAt) hy₀ (continuousOn_const.mul hw)
    (hw_int.const_mul (2 * C))
    (fun s hs ↦ (hy' s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    (fun s hs ↦ by
      have hs_cc := Ioo_subset_Icc_self hs
      have hey_ge1 : 1 ≤ Real.exp 1 + y s :=
        (Real.one_le_exp zero_le_one).trans (le_add_of_nonneg_right (hy₀ s hs_cc))
      have h1 : y s ≤ (Real.exp 1 + y s) * Real.log (Real.exp 1 + y s) :=
        (le_add_of_nonneg_left (Real.exp_pos 1).le).trans (le_mul_of_one_le_right
          (by linarith [hy₀ s hs_cc, Real.exp_pos 1]) (one_le_log_exp_add (hy₀ s hs_cc)))
      have h2 : Real.log (Real.exp 1 + y s) ≤ (Real.exp 1 + y s) * Real.log (Real.exp 1 + y s) :=
        le_mul_of_one_le_left (by linarith [one_le_log_exp_add (hy₀ s hs_cc)]) hey_ge1
      have hcw : 0 ≤ C * w s := mul_nonneg hC (hw₀ s hs)
      exact (hineq s hs).trans (by nlinarith))
  intro t ht; simpa only [intervalIntegral.integral_const_mul] using hbound t ht

end LogGronwall

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Continuous polytropic damping equal to `-ξ * (ξ ^ γ - ρBar ^ γ) / ν` on `[0, ∞)`. -/
def polytropicDamping (γ ρBar ν ξ : ℝ) : ℝ := -ξ * ((max ξ 0) ^ γ - ρBar ^ γ) / ν

/-- Explicit defining formula for `ODE.polytropicDamping`. -/
theorem polytropicDamping_def (γ ρBar ν ξ : ℝ) :
    polytropicDamping γ ρBar ν ξ = -ξ * ((max ξ 0) ^ γ - ρBar ^ γ) / ν := rfl

/-- Evaluation of `ODE.polytropicDamping` at zero. -/
theorem polytropicDamping_zero (γ ρBar ν : ℝ) :
    polytropicDamping γ ρBar ν 0 = 0 := by simp [polytropicDamping]

/-- Evaluation of `ODE.polytropicDamping` on `0 ≤ ξ`. -/
@[simp, grind =] theorem polytropicDamping_of_nonneg {γ ρBar ν ξ : ℝ} (hξ : 0 ≤ ξ) :
    polytropicDamping γ ρBar ν ξ = -ξ * (ξ ^ γ - ρBar ^ γ) / ν := by
  simp [polytropicDamping, max_eq_left hξ]

/-- **Polytropic Zlotnik damping witness.** -/
theorem zlotnik_polytropic_damping {γ ρBar ρStar ν : ℝ} (hγ : 1 < γ) (hρ : 0 < ρBar)
    (hρStar : ρBar ≤ ρStar) (hν : 0 < ν) :
    Continuous (polytropicDamping γ ρBar ν) ∧
      Tendsto (polytropicDamping γ ρBar ν) atTop atBot ∧
      (∀ ξ, ρStar ≤ ξ → polytropicDamping γ ρBar ν ξ ≤ 0) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  refine ⟨(continuous_neg.mul (((continuous_id.max continuous_const).rpow continuous_const
    fun _ ↦ Or.inr hγ_pos).sub continuous_const)).div_const ν, ?_, fun ξ hξ ↦ ?_⟩
  · have hpow : Tendsto (fun ξ : ℝ ↦ (max ξ 0) ^ γ + -(ρBar ^ γ)) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-(ρBar ^ γ)) ((tendsto_rpow_atTop hγ_pos).comp
        (tendsto_atTop_mono (fun ξ ↦ le_max_left ξ 0) tendsto_id))
    exact ((tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_atTop₀ hpow)).atBot_div_const
      hν).congr fun ξ ↦ by simp [polytropicDamping_def, neg_mul, sub_eq_add_neg]
  · have hξ0 : 0 ≤ ξ := hρ.le.trans (hρStar.trans hξ)
    rw [polytropicDamping_of_nonneg hξ0]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hξ0)
      (sub_nonneg.mpr (Real.rpow_le_rpow hρ.le (hρStar.trans hξ) hγ_pos.le))) hν.le

/-- **Sharp attainment witness for Zlotnik's inequality.** -/
theorem zlotnik_sharp_attainment {N₀ : ℝ} (hN₀ : 0 < N₀) :
    let y : ℝ → ℝ := fun t ↦ N₀ * t
    (∀ t ∈ Icc (0 : ℝ) 1, y t ≤ max (y 0) 0 + N₀) ∧ y 1 = max (y 0) 0 + N₀ :=
  ⟨zlotnik_le_of_integral_eq (a := 0) (T := 1) (g := fun _ ↦ 0) (y := fun t ↦ N₀ * t)
    (b := fun t ↦ N₀ * t) (N₀ := N₀) (N₁ := 0) (ζBar := 0) hN₀.le continuous_const
    (continuous_const.mul continuous_id).continuousOn (fun _ _ _ _ _ ↦ by simp)
    (fun _ _ _ _ _ ↦ by nlinarith) (fun _ _ ↦ by norm_num), by simp⟩

/-- **Sharpness counterexample without damping.** -/
theorem zlotnik_counterexample_without_damping :
    let g : ℝ → ℝ := fun _ ↦ 0; let y : ℝ → ℝ := fun t ↦ t; let b : ℝ → ℝ := fun t ↦ t
    Continuous g ∧ ContinuousOn y (Icc (0 : ℝ) 1) ∧
      (∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 1 →
        y t₂ - y t₁ = (∫ s in t₁..t₂, g (y s)) + (b t₂ - b t₁)) ∧
      (∀ t₁ t₂, 0 ≤ t₁ → t₁ < t₂ → t₂ ≤ 1 → b t₂ - b t₁ ≤ 0 + 1 * (t₂ - t₁)) ∧
      max (y 0) 0 + 0 < y 1 :=
  ⟨continuous_const, continuous_id.continuousOn, fun _ _ _ _ _ ↦ by simp,
    fun _ _ _ _ _ ↦ by linarith, by norm_num⟩

/-- **Sharp attainment witness for logarithmic Grönwall.** -/
theorem log_gronwall_sharp_witness :
    let y : ℝ → ℝ := fun t ↦ Real.exp (Real.exp t) - Real.exp 1
    (∀ t ∈ Icc (0 : ℝ) 1,
      Real.log (Real.exp 1 + y t) ≤
          Real.log (Real.exp 1 + y 0) * Real.exp (∫ _ in (0 : ℝ)..t, 1) ∧
        y t ≤ (Real.exp 1 + y 0) ^ Real.exp (∫ _ in (0 : ℝ)..t, 1) - Real.exp 1) ∧
      y 1 = (Real.exp 1 + y 0) ^ Real.exp (∫ _ in (0 : ℝ)..1, (1 : ℝ)) - Real.exp 1 := by
  let y : ℝ → ℝ := fun t ↦ Real.exp (Real.exp t) - Real.exp 1
  let y' : ℝ → ℝ := fun t ↦ Real.exp t * Real.exp (Real.exp t)
  refine ⟨log_exp_one_add_le_of_hasDerivAt (y' := y') ((Real.continuous_exp.comp
    Real.continuous_exp).sub continuous_const).continuousOn
    (fun s hs ↦ by linarith [Real.exp_le_exp.mpr (Real.one_le_exp hs.1)]) continuousOn_const
    intervalIntegrable_const
    (fun s _ ↦ ((Real.hasDerivAt_exp s).exp.sub_const (Real.exp 1)).congr_deriv
      (by simp [y', mul_comm]))
    (fun s _ ↦ by
      rw [show Real.log (Real.exp 1 + y s) = Real.exp s by simp [y, Real.log_exp]]
      simp [y', mul_comm]),
    by simp [Real.exp_one_rpow]⟩

end Witnesses

end ODE

end
