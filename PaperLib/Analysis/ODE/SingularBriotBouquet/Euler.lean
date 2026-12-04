/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SingularBriotBouquet.System

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Second-Order Euler Briot–Bouquet Corollary and Positive Witnesses

Reduction of the sharp `C^{1,α}` second-order Euler Briot–Bouquet equation
`x (x w')' + b x w' + c w + f₀(w) = 0` to a two-dimensional `C^{1,α}` Briot–Bouquet system,
together with derivative asymptotics, strict local monotonicity/antitonicity, and positive
`[Nontrivial]` witnesses for all components of the theory.

## Main declarations

- `ODE.existsUnique_secondOrderEulerBriotBouquet_of_rpow_deriv`: sharp `C^{1,α}` second-order
  Euler Briot–Bouquet existence, uniqueness, asymptotics, and strict monotonicity corollary.
- `ODE.exists_singularIntegralEq_scalar_witness`: concrete scalar Giga–Giga integral witness.
- `ODE.exists_matrixExp_jordan_le_pow_and_rigidity_witness`: nilpotent Jordan block witness for
  polynomial matrix-exponential growth and backward decay rigidity.
- `ODE.existsUnique_secondOrderEulerBriotBouquet_witness`: concrete nonlinear second-order Euler
  Briot–Bouquet witness `x (x w')' + (1/5) x w' - (6/5) w + w^2 = 0`.
-/

@[expose] public section

noncomputable section

open Filter Metric NormedSpace Set Topology
open scoped NNReal Topology

namespace ODE

section SecondOrderEuler

private lemma eqOn_Icc_of_eqOn_Ico_euler {E : Type*} [TopologicalSpace E] [T2Space E]
    {a b : ℝ} (hab : a < b) {f g : ℝ → E} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hfg : EqOn f g (Ico a b)) : EqOn f g (Icc a b) := by
  intro x hx
  rcases eq_or_lt_of_le hx.2 with hx_eq | hx_lt
  · subst x
    have hmem : Ico a b ∈ 𝓝[<] b := Ico_mem_nhdsLT hab
    have hle : 𝓝[<] b ≤ 𝓝[Icc a b] b :=
      nhdsWithin_le_iff.mpr (Filter.mem_of_superset hmem fun _ hs ↦ ⟨hs.1, hs.2.le⟩)
    exact tendsto_nhds_unique (((hf b ⟨hab.le, le_rfl⟩).tendsto.mono_left hle).congr'
      (Filter.eventually_of_mem hmem fun _ hs ↦ hfg hs))
      ((hg b ⟨hab.le, le_rfl⟩).tendsto.mono_left hle)
  · exact hfg ⟨hx.1, hx_lt⟩

private def eulerCompanionMatrix (b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -c else -b)

private lemma eulerCompanionMatrix_mulVec {b c μ₀ w₀ : ℝ} (hroot : μ₀ ^ 2 + b * μ₀ + c = 0) :
    (eulerCompanionMatrix b c).mulVec (fun i : Fin 2 ↦ if i = 0 then w₀ else μ₀ * w₀) =
      μ₀ • (fun i : Fin 2 ↦ if i = 0 then w₀ else μ₀ * w₀) := by
  ext i; fin_cases i <;> simp [eulerCompanionMatrix, Matrix.mulVec, dotProduct]
  linear_combination -w₀ * hroot

private lemma eulerCompanionMatrix_spec {b c μ₀ : ℝ} (hroot : μ₀ ^ 2 + b * μ₀ + c = 0)
    (hdom : -b - μ₀ ≤ μ₀) :
    ∀ μ : ℂ, ((eulerCompanionMatrix b c).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ →
      μ.re ≤ μ₀ := by
  intro μ hμ
  have hμ' : μ * (μ + (b : ℂ)) + (c : ℂ) = 0 := by
    rw [Polynomial.IsRoot, Matrix.eval_charpoly, Matrix.det_fin_two] at hμ
    simpa [eulerCompanionMatrix] using hμ
  have hc : (μ₀ : ℂ) ^ 2 + (b : ℂ) * (μ₀ : ℂ) + (c : ℂ) = 0 := by exact_mod_cast hroot
  have hfac : (μ - (μ₀ : ℂ)) * (μ + ((b : ℂ) + (μ₀ : ℂ))) = 0 := by linear_combination hμ' - hc
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have := sub_eq_zero.mp h1; simp [this]
  · have h2' : μ = -((b : ℂ) + (μ₀ : ℂ)) := eq_neg_of_add_eq_zero_left h2
    rw [h2']; simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]; linarith

private lemma eulerRHS_rpow_fderiv {f₀ : ℝ → ℝ}
    (hf₀ : ∃ r₀ > 0, ContDiffOn ℝ 1 f₀ (ball 0 r₀) ∧ f₀ 0 = 0 ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∃ α : ℝ, 0 < α ∧ ∀ w ∈ ball 0 r₀, |deriv f₀ w| ≤ C * |w| ^ α) :
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y i ↦ if i = 0 then 0 else -f₀ (y 0)
    ∃ r₀ > 0, ContDiffOn ℝ 1 f (ball 0 r₀) ∧ f 0 = 0 ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∃ α : ℝ, 0 < α ∧ ∀ y ∈ ball 0 r₀, ‖fderiv ℝ f y‖ ≤ C * ‖y‖ ^ α := by
  intro f
  obtain ⟨r₀, hr₀, hf₀_cd, hf₀0, C, hC, α, hα, hf₀_bd⟩ := hf₀
  refine ⟨r₀, hr₀, ?_, by ext i; fin_cases i <;> simp [f, hf₀0], C, hC, α, hα, fun y hy ↦ ?_⟩
  · rw [contDiffOn_pi]; intro i; fin_cases i
    · simpa [f] using contDiffOn_const
    · have hp := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).contDiff
        (n := (1 : WithTop ℕ∞))
      exact hf₀_cd.neg.comp hp.contDiffOn fun y hy ↦ by
        simpa [mem_ball_zero_iff] using (norm_le_pi_norm y 0).trans_lt (mem_ball_zero_iff.mp hy)
  · let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi fun i ↦
      if i = 0 then 0 else
        -(deriv f₀ (y 0)) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0
    have hy0 : y 0 ∈ ball (0 : ℝ) r₀ := by
      simpa [mem_ball_zero_iff] using (norm_le_pi_norm y 0).trans_lt (mem_ball_zero_iff.mp hy)
    have hL : HasFDerivAt f L y := by
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      · simpa [f, L] using hasFDerivAt_const (0 : ℝ) y
      · have hd₀ : HasDerivAt f₀ (deriv f₀ (y 0)) (y 0) :=
          ((hf₀_cd.differentiableOn one_ne_zero (y 0) hy0).differentiableAt
            (isOpen_ball.mem_nhds hy0)).hasDerivAt
        simpa [f, L, Function.comp_def] using hd₀.neg.comp_hasFDerivAt y
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).hasFDerivAt
    rw [hL.fderiv]
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦
      (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg h))).mpr fun i ↦ ?_).trans
      ((hf₀_bd (y 0) hy0).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (norm_le_pi_norm y 0) hα.le) hC))
    fin_cases i
    · change ‖L h 0‖ ≤ |deriv f₀ (y 0)| * ‖h‖
      rw [show L h 0 = 0 by simp [L], norm_zero]; positivity
    · simpa [L, abs_mul] using mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm h 0) (abs_nonneg (deriv f₀ (y 0)))

/-- **Sharp $C^{1,\alpha}$ second-order Euler Briot–Bouquet corollary.**
Given `μ₀ > 0` solving `μ₀^2 + b μ₀ + c = 0` with second root `-b - μ₀ ≤ μ₀` and `C^{1,α}`
nonlinearity `f₀` near `0` with `f₀ 0 = 0` and `|deriv f₀ w| ≤ C |w| ^ α`, there exist `T > 0`
and a unique function `w` continuous on `[0, T]` with `w 0 = 0` and `C²` on `(0, T)` solving
`x * deriv (fun s ↦ s * deriv w s) x + b * x * deriv w x + c * w x + f₀ (w x) = 0` on `(0, T)`
with `w x / x ^ μ₀ → w₀` and `deriv w x / x ^ (μ₀ - 1) → μ₀ * w₀` as `x → 0⁺`, strictly
increasing near `0` if `w₀ > 0` and strictly decreasing near `0` if `w₀ < 0`. -/
theorem existsUnique_secondOrderEulerBriotBouquet_of_rpow_deriv
    {b c μ₀ w₀ : ℝ} (hμ₀ : 0 < μ₀) (hroot : μ₀ ^ 2 + b * μ₀ + c = 0) (hdom : -b - μ₀ ≤ μ₀)
    {f₀ : ℝ → ℝ}
    (hf₀ : ∃ r₀ > 0, ContDiffOn ℝ 1 f₀ (ball 0 r₀) ∧ f₀ 0 = 0 ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∃ α : ℝ, 0 < α ∧ ∀ w ∈ ball 0 r₀, |deriv f₀ w| ≤ C * |w| ^ α) :
    ∃ T > 0, ∃ w : ℝ → ℝ,
      ContinuousOn w (Icc 0 T) ∧ w 0 = 0 ∧ ContDiffOn ℝ 2 w (Ioo 0 T) ∧
      (∀ x ∈ Ioo 0 T,
        x * deriv (fun s ↦ s * deriv w s) x + b * x * deriv w x + c * w x + f₀ (w x) = 0) ∧
      Tendsto (fun x : ℝ ↦ w x / x ^ μ₀) (𝓝[>] 0) (𝓝 w₀) ∧
      Tendsto (fun x : ℝ ↦ deriv w x / x ^ (μ₀ - 1)) (𝓝[>] 0) (𝓝 (μ₀ * w₀)) ∧
      (0 < w₀ → ∃ τ ∈ Ioc 0 T, StrictMonoOn w (Icc 0 τ)) ∧
      (w₀ < 0 → ∃ τ ∈ Ioc 0 T, StrictAntiOn w (Icc 0 τ)) ∧
      ∀ T' : ℝ, ∀ w' : ℝ → ℝ,
        ContinuousOn w' (Icc 0 T') → w' 0 = 0 → ContDiffOn ℝ 2 w' (Ioo 0 T') →
        (∀ x ∈ Ioo 0 T',
          x * deriv (fun s ↦ s * deriv w' s) x + b * x * deriv w' x +
            c * w' x + f₀ (w' x) = 0) →
        Tendsto (fun x : ℝ ↦ w' x / x ^ μ₀) (𝓝[>] 0) (𝓝 w₀) →
        Tendsto (fun x : ℝ ↦ deriv w' x / x ^ (μ₀ - 1)) (𝓝[>] 0) (𝓝 (μ₀ * w₀)) →
        EqOn w' w (Icc 0 (min T T')) := by
  let A := eulerCompanionMatrix b c
  let y₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then w₀ else μ₀ * w₀
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y i ↦ if i = 0 then 0 else -f₀ (y 0)
  obtain ⟨T₀, hT₀, y, hy_cd, hy_ode, hy_lim, hy_uniq⟩ :=
    existsUnique_briotBouquetSystem_of_rpow_fderiv A hμ₀
      (eulerCompanionMatrix_mulVec hroot) (eulerCompanionMatrix_spec hroot hdom)
      (eulerRHS_rpow_fderiv hf₀)
  let T : ℝ := T₀ / 2; have hT : 0 < T := half_pos hT₀; have hT_lt : T < T₀ := half_lt_self hT₀
  let w : ℝ → ℝ := fun x ↦ if x = 0 then 0 else y x 0
  have hw_eq_y : ∀ x ∈ Ioo 0 T₀, w x = y x 0 := fun x hx ↦ by simp [w, hx.1.ne']
  have hy_coord_d : ∀ x ∈ Ioo 0 T₀, ∀ i : Fin 2,
      HasDerivAt (fun s ↦ y s i) (deriv y x i) x := fun x hx ↦
    hasDerivAt_pi.mp ((hy_cd.differentiableOn one_ne_zero x hx).differentiableAt
      (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have hdw_eq : ∀ x ∈ Ioo 0 T₀, deriv w x = x⁻¹ * y x 1 := by
    intro x hx
    have hev : (fun s ↦ y s 0) =ᶠ[𝓝 x] w :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun s hs ↦ (hw_eq_y s hs).symm
    rw [← hev.deriv_eq, (hy_coord_d x hx 0).deriv]
    have h0' : x * deriv y x 0 = y x 1 := by
      simpa [A, f, eulerCompanionMatrix, Matrix.mulVec, dotProduct] using congrFun (hy_ode x hx) 0
    field_simp [hx.1.ne']; linarith
  have hw_cd1 : ContDiffOn ℝ 1 w (Ioo 0 T₀) :=
    ((contDiffOn_pi.mp hy_cd) 0).congr fun x hx ↦ hw_eq_y x hx
  have hw_cd2 : ContDiffOn ℝ 2 w (Ioo 0 T) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨(hw_cd1.mono (Ioo_subset_Ioo_right hT_lt.le)).differentiableOn one_ne_zero,
      fun h ↦ absurd h (by simp), ?_⟩
    exact ((contDiffOn_id.inv fun (x : ℝ) (hx : x ∈ Ioo 0 T) ↦ hx.1.ne').mul
      (((contDiffOn_pi.mp hy_cd) 1).mono (Ioo_subset_Ioo_right hT_lt.le))).congr
      fun x hx ↦ hdw_eq x ⟨hx.1, hx.2.trans hT_lt⟩
  have hw_ode : ∀ x ∈ Ioo 0 T,
      x * deriv (fun s ↦ s * deriv w s) x + b * x * deriv w x + c * w x + f₀ (w x) = 0 := by
    intro x hx; have hx₀ : x ∈ Ioo 0 T₀ := ⟨hx.1, hx.2.trans hT_lt⟩
    have hev : (fun s ↦ y s 1) =ᶠ[𝓝 x] (fun s ↦ s * deriv w s) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx₀) fun s hs ↦ by
        change y s 1 = s * deriv w s; rw [hdw_eq s hs, mul_inv_cancel_left₀ hs.1.ne']
    rw [← hev.deriv_eq, (hy_coord_d x hx₀ 1).deriv, hdw_eq x hx₀, hw_eq_y x hx₀]
    have h1' : x * deriv y x 1 = -c * y x 0 + -b * y x 1 + -f₀ (y x 0) := by
      simpa [A, f, eulerCompanionMatrix, Matrix.mulVec, dotProduct] using
        congrFun (hy_ode x hx₀) 1
    have hmul : x * (x⁻¹ * y x 1) = y x 1 := mul_inv_cancel_left₀ hx.1.ne' _
    linear_combination h1' + b * hmul
  have hw_lim : Tendsto (fun x : ℝ ↦ w x / x ^ μ₀) (𝓝[>] 0) (𝓝 w₀) := by
    have h0 : Tendsto (fun x : ℝ ↦ (x ^ (-μ₀) • y x) 0) (𝓝[>] 0) (𝓝 (y₀ 0)) :=
      (continuous_apply (0 : Fin 2)).continuousAt.tendsto.comp hy_lim
    refine h0.congr' (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds hT₀))) fun x hx ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, Real.rpow_neg hx.1.le, hw_eq_y x hx, div_eq_inv_mul]
  have hdw_lim : Tendsto (fun x : ℝ ↦ deriv w x / x ^ (μ₀ - 1)) (𝓝[>] 0) (𝓝 (μ₀ * w₀)) := by
    have h1 : Tendsto (fun x : ℝ ↦ (x ^ (-μ₀) • y x) 1) (𝓝[>] 0) (𝓝 (y₀ 1)) :=
      (continuous_apply (1 : Fin 2)).continuousAt.tendsto.comp hy_lim
    refine h1.congr' (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds hT₀))) fun x hx ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, hdw_eq x hx]
    rw [div_eq_mul_inv, ← Real.rpow_neg hx.1.le, neg_sub, show 1 - μ₀ = -μ₀ + 1 by ring,
      Real.rpow_add hx.1, Real.rpow_one]
    field_simp [hx.1.ne']
  have hw_cont : ContinuousOn w (Icc 0 T) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · have h0 : Tendsto w (𝓝[>] 0) (𝓝 0) := by
        have hmul := ((continuous_id.rpow_const fun _ ↦
          Or.inr hμ₀.le).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hw_lim
        rw [id_eq, Real.zero_rpow hμ₀.ne', zero_mul] at hmul
        exact hmul.congr' (Filter.eventually_of_mem self_mem_nhdsWithin
          fun (s : ℝ) (hs : s ∈ Ioi 0) ↦ by
            dsimp only [id_eq]; exact mul_div_cancel₀ (w s) (Real.rpow_pos_of_pos hs _).ne')
      rw [Metric.continuousWithinAt_iff]; intro ε hε
      obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp h0 ε hε
      refine ⟨η, hη_pos, fun y hy hyd ↦ ?_⟩
      rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
      · simpa [w] using hε
      · simpa [w] using hη hy_pos hyd
    · exact (hw_cd1.continuousOn.continuousAt (isOpen_Ioo.mem_nhds
        ⟨hx_pos, hx.2.trans_lt hT_lt⟩)).continuousWithinAt
  have hmono : ∀ {c : ℝ}, (c = 1 ∨ c = -1) → 0 < c * w₀ → ∃ τ ∈ Ioc 0 T,
      ∀ x ∈ Ioo 0 τ, 0 < c * deriv w x := by
    intro c _ hc_pos
    obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hdw_lim.const_mul c) (Ioi_mem_nhds (by nlinarith : (0 : ℝ) < c * (μ₀ * w₀))))
    let τ : ℝ := min T (η / 2)
    refine ⟨τ, ⟨lt_min hT (half_pos hη_pos), min_le_left _ _⟩, fun x hx ↦ ?_⟩
    have hval : c * (deriv w x / x ^ (μ₀ - 1)) ∈ Ioi (0 : ℝ) := hη ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact lt_of_lt_of_le hx.2 ((min_le_right _ _).trans_lt (half_lt_self hη_pos) |>.le), hx.1⟩
    rw [mem_Ioi, mul_div_assoc'] at hval
    exact pos_of_mul_pos_left hval (inv_nonneg.mpr (Real.rpow_pos_of_pos hx.1 (μ₀ - 1)).le)
  refine ⟨T, hT, w, hw_cont, by simp [w], hw_cd2, hw_ode, hw_lim, hdw_lim,
    fun hw₀ ↦ ?_, fun hw₀ ↦ ?_, ?_⟩
  · obtain ⟨τ, hτ, hpos⟩ := hmono (Or.inl rfl) (by linarith)
    refine ⟨τ, hτ, strictMonoOn_of_deriv_pos (convex_Icc 0 τ)
      (hw_cont.mono (Icc_subset_Icc_right hτ.2)) fun x hx ↦ ?_⟩
    rw [interior_Icc] at hx; simpa using hpos x hx
  · obtain ⟨τ, hτ, hneg⟩ := hmono (Or.inr rfl) (by linarith)
    refine ⟨τ, hτ, strictAntiOn_of_deriv_neg (convex_Icc 0 τ)
      (hw_cont.mono (Icc_subset_Icc_right hτ.2)) fun x hx ↦ ?_⟩
    rw [interior_Icc] at hx; linarith [hneg x hx]
  · intro T' w' hw'_cont hw'0 hw'_cd2 hw'_ode hw'_lim hdw'_lim
    rcases le_or_gt (min T T') 0 with hmin | hmin_pos
    · intro x hx; have hx0 : x = 0 := le_antisymm (hx.2.trans hmin) hx.1; subst hx0
      exact hw'0.trans (by simp [w])
    · have hT' : 0 < T' := lt_of_lt_of_le hmin_pos (min_le_right _ _)
      let y' : ℝ → (Fin 2 → ℝ) := fun x i ↦ if i = 0 then w' x else x * deriv w' x
      have hy'_cd : ContDiffOn ℝ 1 y' (Ioo 0 T') := by
        rw [contDiffOn_pi]; intro i; fin_cases i
        · exact (hw'_cd2.of_le (by norm_num)).congr fun x _ ↦ rfl
        · exact contDiffOn_id.mul ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hw'_cd2).2.2
      have hy'_ode : ∀ x ∈ Ioo 0 T', x • deriv y' x = A.mulVec (y' x) + f (y' x) := by
        intro x hx
        have hd := hasDerivAt_pi.mp ((hy'_cd.differentiableOn one_ne_zero x hx).differentiableAt
          (isOpen_Ioo.mem_nhds hx)).hasDerivAt
        ext i; fin_cases i
        · have hev : w' =ᶠ[𝓝 x] (fun s ↦ y' s 0) := Eventually.of_forall fun _ ↦ rfl
          simp [A, f, eulerCompanionMatrix, y', Matrix.mulVec, dotProduct, ← (hd 0).deriv,
            hev.deriv_eq]
        · simp [A, f, eulerCompanionMatrix, y', Matrix.mulVec, dotProduct, ← (hd 1).deriv]
          linarith [hw'_ode x hx]
      have hy'_lim : Tendsto (fun x : ℝ ↦ x ^ (-μ₀) • y' x) (𝓝[>] 0) (𝓝 y₀) := by
        rw [tendsto_pi_nhds]; intro i; fin_cases i
        · refine hw'_lim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ ?_)
          simp [y', Real.rpow_neg hx.le, div_eq_inv_mul]
        · refine hdw'_lim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin
            fun (x : ℝ) (hx : x ∈ Ioi 0) ↦ ?_)
          have h1 : (⟨1, by omega⟩ : Fin 2) ≠ 0 := by decide
          simp only [y', Pi.smul_apply, h1, ↓reduceIte, smul_eq_mul]
          rw [div_eq_mul_inv, ← Real.rpow_neg hx.le, neg_sub, show 1 - μ₀ = -μ₀ + 1 by ring,
            Real.rpow_add hx, Real.rpow_one]; ring
      have huniq := hy_uniq T' y' hy'_cd hy'_ode hy'_lim
      have hEq_Ico : EqOn w' w (Ico 0 (min T T')) := fun x hx ↦ by
        rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
        · simpa [w] using hw'0
        · have hx_m : x ∈ Ioo 0 (min T₀ T') :=
            ⟨hx_pos, lt_of_lt_of_le hx.2 (min_le_min hT_lt.le le_rfl)⟩
          have h1 := congrFun (huniq hx_m) 0
          simpa [y', hw_eq_y x ⟨hx_pos, hx_m.2.trans_le (min_le_left _ _)⟩] using h1
      exact eqOn_Icc_of_eqOn_Ico_euler hmin_pos
        (hw'_cont.mono (Icc_subset_Icc_right (min_le_right _ _)))
        (hw_cont.mono (Icc_subset_Icc_right (min_le_left _ _))) hEq_Ico

end SecondOrderEuler

/-! ### 5. Positive Non-Vacuity Witnesses -/

section Witnesses

/-- Scalar integral equation witness: `F(s, w) = 1 + s + (w - 1)^2` satisfies the Giga–Giga
hypotheses at `w₀ = 1`, `δ = 1`, yielding a unique local `C¹` solution on `(0, T)`. -/
theorem exists_singularIntegralEq_scalar_witness :
    ∃ T ∈ Ioc (0 : ℝ) 1, ∃ w : ℝ → ℝ,
      ContinuousOn w (Icc 0 T) ∧ ContDiffOn ℝ 1 w (Ioo 0 T) ∧ w 0 = 1 ∧
      (∀ x ∈ Ico 0 T, w x ∈ ball (1 : ℝ) 1) ∧
      (∀ x ∈ Ioo 0 T, w x = x⁻¹ • ∫ s in (0 : ℝ)..x, (1 + s + (w s - 1) ^ 2)) ∧
      (∀ x ∈ Ioo 0 T, HasDerivAt w (x⁻¹ • ((1 + x + (w x - 1) ^ 2) - w x)) x) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ 1 + p.1 + (p.2 - 1) ^ 2
  have hF_cd : ContDiffOn ℝ 1 F (Ico 0 1 ×ˢ ball 1 1) :=
    ((contDiff_const.add contDiff_fst).add ((contDiff_snd.sub contDiff_const).pow 2)).contDiffOn
  have hFd : fderiv ℝ (fun w ↦ F (0, w)) 1 = 0 := by
    have hd : HasDerivAt (fun w : ℝ ↦ 1 + (0 : ℝ) + (w - 1) ^ 2) 0 1 := by
      simpa using (((hasDerivAt_id' (1 : ℝ)).sub_const 1).pow 2).const_add (1 + (0 : ℝ))
    simpa [F] using hd.hasFDerivAt.fderiv
  obtain ⟨T, hT, w, h1, h2, h3, h4, h5, h6, -⟩ :=
    existsUnique_singularIntegralEq_of_contDiffOn (E := ℝ) (δ := 1) one_pos hF_cd (by simp [F]) hFd
  exact ⟨T, hT, w, h1, h2, h3, h4, h5, h6⟩

/-- Nilpotent `2 × 2` Jordan block witness for polynomial matrix-exponential growth and backward
decay rigidity. -/
theorem exists_matrixExp_jordan_le_pow_and_rigidity_witness :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (C : ℝ), 0 < C ∧
      (∀ μ : ℂ, (B.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.re ≤ 0) ∧
      (∀ t : ℝ, 0 ≤ t →
        ‖NormedSpace.exp (t • LinearMap.toContinuousLinearMap B.mulVecLin)‖ ≤ C * (1 + t) ^ 2) ∧
      ∀ v : Fin 2 → ℝ,
        Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • LinearMap.toContinuousLinearMap B.mulVecLin) v)
          atBot (𝓝 0) → v = 0 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hB : ∀ μ : ℂ, (B.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.re ≤ 0 := by
    intro μ hμ
    have hμ0 : μ * μ = 0 := by
      rw [Polynomial.IsRoot, Matrix.eval_charpoly, Matrix.det_fin_two] at hμ
      simpa [B] using hμ
    rw [mul_self_eq_zero.mp hμ0, Complex.zero_re]
  obtain ⟨C, hC, hbd⟩ := exists_norm_exp_smul_le_pow B hB
  exact ⟨B, C, hC, hB, hbd, fun v hv ↦ eq_zero_of_tendsto_exp_smul_atBot B hB hv⟩

/-- Positive witness for `ODE.existsUnique_secondOrderEulerBriotBouquet_of_rpow_deriv`:
`x (x w')' + (1/5) x w' - (6/5) w + w^2 = 0` with `μ₀ = 1`, `μ₋ = -6/5`, and `w₀ = 1`. -/
theorem existsUnique_secondOrderEulerBriotBouquet_witness :
    ∃ T > 0, ∃ w : ℝ → ℝ,
      ContinuousOn w (Icc 0 T) ∧ w 0 = 0 ∧ ContDiffOn ℝ 2 w (Ioo 0 T) ∧
      (∀ x ∈ Ioo 0 T,
        x * deriv (fun s ↦ s * deriv w s) x + (1 / 5) * x * deriv w x +
          (-6 / 5) * w x + (w x) ^ 2 = 0) ∧
      Tendsto (fun x : ℝ ↦ w x / x ^ (1 : ℝ)) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun x : ℝ ↦ deriv w x / x ^ ((1 : ℝ) - 1)) (𝓝[>] 0) (𝓝 1) ∧
      ∃ τ ∈ Ioc 0 T, StrictMonoOn w (Icc 0 τ) := by
  have hf₀ : ∃ r₀ > 0, ContDiffOn ℝ 1 (fun w : ℝ ↦ w ^ 2) (ball 0 r₀) ∧ (0 : ℝ) ^ 2 = 0 ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∃ α : ℝ, 0 < α ∧
        ∀ w ∈ ball (0 : ℝ) r₀, |deriv (fun z : ℝ ↦ z ^ 2) w| ≤ C * |w| ^ α :=
    ⟨1, one_pos, (contDiff_id.pow 2).contDiffOn, by norm_num, 2, by norm_num, 1, one_pos,
      fun w _ ↦ by
        rw [(hasDerivAt_pow 2 w).deriv]; simp [abs_mul]⟩
  obtain ⟨T, hT, w, h1, h2, h3, h4, h5, h6, hmono, -, -⟩ :=
    existsUnique_secondOrderEulerBriotBouquet_of_rpow_deriv (b := 1 / 5) (c := -6 / 5)
      (μ₀ := 1) (w₀ := 1) one_pos (by norm_num) (by norm_num) hf₀
  exact ⟨T, hT, w, h1, h2, h3, h4, h5, by simpa only [one_mul] using h6, hmono one_pos⟩

end Witnesses

end ODE

end
