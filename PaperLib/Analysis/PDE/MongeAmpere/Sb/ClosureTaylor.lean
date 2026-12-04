/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.HolderSpaces
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.MongeAmpereC1
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.Morse.Linearization

/-!
# Closure-Boundary Mean-Value and Taylor Estimates on Convex Domains

This module establishes 1D Lagrange Taylor expansions up to order 4, closure-boundary mean-value
and second-order Taylor theorems on bounded open convex domains using continuous derivative
extensions, and continuous closure extensions with 3rd- and 4th-order Taylor remainder bounds for
bounded `C⁴(Ω)` functions.
-/

public section

namespace TauCeti.PDE

open PaperLib.PDE (extendToClosure extendToClosure_apply_of_mem norm_extendToClosure_le
  uniformContinuous_extendToClosure)
open Filter InnerProductSpace Metric Set Topology
open scoped Gradient Matrix RealInnerProductSpace

/-! ## Section 1: Closure-Boundary MVT and Taylor Expansions on Convex Domains -/

section ClosureTaylor

/-- 1D second-order Lagrange Taylor theorem on `[0, 1]` via Rolle's theorem. -/
theorem exists_taylor2_on_Icc {f f' f'' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf'_cont : ContinuousOn f' (Icc 0 1))
    (hf : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f' (f'' t) t) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, f 1 = f 0 + f' 0 + (1 / 2) * f'' θ := by
  let C : ℝ := f 1 - f 0 - f' 0
  let F : ℝ → ℝ := fun t ↦ f 1 - f t - (1 - t) * f' t - C * (1 - t) ^ 2
  have hF_cont : ContinuousOn F (Icc 0 1) :=
    (((continuousOn_const.sub hf_cont).sub
      ((continuousOn_const.sub continuousOn_id).mul hf'_cont)).sub
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2)))
  have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt F ((1 - t) * (2 * C - f'' t)) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) * f' s)
        ((-1) * f' t + (1 - t) * f'' t) t := h1.mul (hf' t ht)
    have h3 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (2 * (1 - t) ^ (2 - 1) * (-1)) t :=
      h1.pow 2
    have h4 := (((hasDerivAt_const t (f 1)).fun_sub (hf t ht)).fun_sub h2).fun_sub
      (h3.const_mul C)
    refine h4.congr_deriv ?_
    ring
  have hF0 : F 0 = 0 := by simp [F, C]
  have hF1 : F 1 = 0 := by simp [F]
  obtain ⟨θ, hθ, hzero⟩ :=
    exists_hasDerivAt_eq_zero zero_lt_one hF_cont (hF0.trans hF1.symm) hF_deriv
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  have hC : 2 * C - f'' θ = 0 := (mul_eq_zero.1 hzero).resolve_left h1θ.ne'
  exact ⟨θ, hθ, by dsimp only [C] at hC; linarith⟩

/-- 1D third-order Lagrange Taylor theorem on `[0, 1]` via Rolle's theorem. -/
theorem exists_taylor3_on_Icc {f f' f'' f''' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf'_cont : ContinuousOn f' (Icc 0 1))
    (hf''_cont : ContinuousOn f'' (Icc 0 1))
    (hf : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (hf'' : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f'' (f''' t) t) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, f 1 = f 0 + f' 0 + (1 / 2) * f'' 0 + (1 / 6) * f''' θ := by
  let C : ℝ := f 1 - f 0 - f' 0 - (1 / 2) * f'' 0
  let F : ℝ → ℝ := fun t ↦
    f 1 - f t - (1 - t) * f' t - (1 / 2) * (1 - t) ^ 2 * f'' t - C * (1 - t) ^ 3
  have hF_cont : ContinuousOn F (Icc 0 1) :=
    ((((continuousOn_const.sub hf_cont).sub
      ((continuousOn_const.sub continuousOn_id).mul hf'_cont)).sub
      ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2)).mul
        hf''_cont)).sub
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 3)))
  have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt F ((1 - t) ^ 2 * (3 * C - (1 / 2) * f''' t)) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) * f' s)
        ((-1) * f' t + (1 - t) * f'' t) t := h1.mul (hf' t ht)
    have h3 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (1 - s) ^ 2 * f'' s)
        (((1 / 2 : ℝ) * (2 * (1 - t) ^ (2 - 1) * (-1))) * f'' t +
          (1 / 2 : ℝ) * (1 - t) ^ 2 * f''' t) t :=
      ((h1.pow 2).const_mul (1 / 2 : ℝ)).mul (hf'' t ht)
    have h4 : HasDerivAt (fun s : ℝ ↦ C * (1 - s) ^ 3)
        (C * (3 * (1 - t) ^ (3 - 1) * (-1))) t := (h1.pow 3).const_mul C
    have h5 := ((((hasDerivAt_const t (f 1)).fun_sub (hf t ht)).fun_sub h2).fun_sub h3).fun_sub h4
    refine h5.congr_deriv ?_
    ring
  have hF0 : F 0 = 0 := by simp [F, C]
  have hF1 : F 1 = 0 := by simp [F]
  obtain ⟨θ, hθ, hzero⟩ :=
    exists_hasDerivAt_eq_zero zero_lt_one hF_cont (hF0.trans hF1.symm) hF_deriv
  have h1θ : 0 < (1 - θ) ^ 2 := sq_pos_of_pos (sub_pos.2 hθ.2)
  have hC : 3 * C - (1 / 2) * f''' θ = 0 := (mul_eq_zero.1 hzero).resolve_left h1θ.ne'
  exact ⟨θ, hθ, by dsimp only [C] at hC; linarith⟩

/-- 1D fourth-order Lagrange Taylor theorem on `[0, 1]` via Rolle's theorem. -/
theorem exists_taylor4_on_Icc {f f' f'' f''' f'''' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf'_cont : ContinuousOn f' (Icc 0 1))
    (hf''_cont : ContinuousOn f'' (Icc 0 1)) (hf'''_cont : ContinuousOn f''' (Icc 0 1))
    (hf : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (hf'' : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f'' (f''' t) t)
    (hf''' : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f''' (f'''' t) t) :
    ∃ θ ∈ Ioo (0 : ℝ) 1,
      f 1 = f 0 + f' 0 + (1 / 2) * f'' 0 + (1 / 6) * f''' 0 + (1 / 24) * f'''' θ := by
  let C : ℝ := f 1 - f 0 - f' 0 - (1 / 2) * f'' 0 - (1 / 6) * f''' 0
  let F : ℝ → ℝ := fun t ↦
    f 1 - f t - (1 - t) * f' t - (1 / 2) * (1 - t) ^ 2 * f'' t -
      (1 / 6) * (1 - t) ^ 3 * f''' t - C * (1 - t) ^ 4
  have hF_cont : ContinuousOn F (Icc 0 1) :=
    (((((continuousOn_const.sub hf_cont).sub
      ((continuousOn_const.sub continuousOn_id).mul hf'_cont)).sub
      ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2)).mul
        hf''_cont)).sub
      ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 3)).mul
        hf'''_cont)).sub
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 4)))
  have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt F ((1 - t) ^ 3 * (4 * C - (1 / 6) * f'''' t)) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) * f' s)
        ((-1) * f' t + (1 - t) * f'' t) t := h1.mul (hf' t ht)
    have h3 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (1 - s) ^ 2 * f'' s)
        (((1 / 2 : ℝ) * (2 * (1 - t) ^ (2 - 1) * (-1))) * f'' t +
          (1 / 2 : ℝ) * (1 - t) ^ 2 * f''' t) t :=
      ((h1.pow 2).const_mul (1 / 2 : ℝ)).mul (hf'' t ht)
    have h4 : HasDerivAt (fun s : ℝ ↦ (1 / 6 : ℝ) * (1 - s) ^ 3 * f''' s)
        (((1 / 6 : ℝ) * (3 * (1 - t) ^ (3 - 1) * (-1))) * f''' t +
          (1 / 6 : ℝ) * (1 - t) ^ 3 * f'''' t) t :=
      ((h1.pow 3).const_mul (1 / 6 : ℝ)).mul (hf''' t ht)
    have h5 : HasDerivAt (fun s : ℝ ↦ C * (1 - s) ^ 4)
        (C * (4 * (1 - t) ^ (4 - 1) * (-1))) t := (h1.pow 4).const_mul C
    have h6 := (((((hasDerivAt_const t (f 1)).fun_sub (hf t ht)).fun_sub h2).fun_sub
      h3).fun_sub h4).fun_sub h5
    refine h6.congr_deriv ?_
    ring
  have hF0 : F 0 = 0 := by simp [F, C]
  have hF1 : F 1 = 0 := by simp [F]
  obtain ⟨θ, hθ, hzero⟩ :=
    exists_hasDerivAt_eq_zero zero_lt_one hF_cont (hF0.trans hF1.symm) hF_deriv
  have h1θ : 0 < (1 - θ) ^ 3 := pow_pos (sub_pos.2 hθ.2) 3
  have hC : 4 * C - (1 / 6) * f'''' θ = 0 := (mul_eq_zero.1 hzero).resolve_left h1θ.ne'
  exact ⟨θ, hθ, by dsimp only [C] at hC; linarith⟩

/-- Directional derivative of `iteratedFDeriv ℝ m f` evaluated on the constant tuple `fun _ ↦ v`
along the line `t ↦ x + t • v`. -/
theorem hasDerivAt_iteratedFDeriv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : IsOpen s) {f : E → ℝ} {m : ℕ} (hf : ContDiffOn ℝ (m + 1 : ℕ) f s)
    {x v : E} {t : ℝ} (hxt : x + t • v ∈ s) :
    HasDerivAt (fun r : ℝ ↦ iteratedFDeriv ℝ m f (x + r • v) (fun _ ↦ v))
      (iteratedFDeriv ℝ (m + 1) f (x + t • v) (fun _ ↦ v)) t := by
  have hcd_m : ContDiffAt ℝ 1 (iteratedFDeriv ℝ m f) (x + t • v) := by
    have hcd := hf.contDiffAt (hs.mem_nhds hxt)
    have hcd' : ContDiffAt ℝ ((1 : ℕ) + m : ℕ) f (x + t • v) := by
      simpa [add_comm] using hcd
    exact hcd'.iteratedFDeriv_right (m := 1) le_rfl
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) ℝ (fun _ ↦ v)
  have hγ : HasDerivAt (fun r : ℝ ↦ x + r • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hcomp := (ev.hasFDerivAt.comp (x + t • v)
    (hcd_m.differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt t hγ
  refine hcomp.congr_deriv ?_
  have hcons : Fin.cons v (fun _ : Fin m ↦ v) = fun _ : Fin (m + 1) ↦ v := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  rw [← hcons, iteratedFDeriv_succ_apply_left]
  simp [ev]

/-- In an open convex set `Ω`, every open-closed convex combination `(1 - t) • x + t • y` with
`x ∈ closure Ω`, `y ∈ Ω`, and `t ∈ (0, 1]` lies in `Ω`. -/
theorem combo_mem_open_of_mem_closure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {x y : E} (hx : x ∈ closure Ω) (hy : y ∈ Ω) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • y ∈ Ω := by
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt
  · simpa using hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ_open y hy
  have h1t : 0 < 1 - t := sub_pos.2 ht_lt
  have hδ : 0 < (t / (1 - t)) * r := by positivity
  obtain ⟨z, hz_Ω, hz_ball⟩ := Metric.mem_closure_iff.1 hx ((t / (1 - t)) * r) hδ
  let y' : E := y + ((1 - t) / t) • (x - z)
  have hy'_mem : y' ∈ Ω := by
    apply hball
    rw [mem_ball, dist_eq_norm, show y' - y = ((1 - t) / t) • (x - z) by simp [y'],
      norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h1t ht0)]
    have hxz : ‖x - z‖ < (t / (1 - t)) * r := by simpa [dist_eq_norm] using hz_ball
    calc ((1 - t) / t) * ‖x - z‖
        < ((1 - t) / t) * ((t / (1 - t)) * r) :=
          mul_lt_mul_of_pos_left hxz (div_pos h1t ht0)
      _ = r := by field_simp [ht0.ne', h1t.ne']
  have heq : (1 - t) • x + t • y = (1 - t) • z + t • y' := by
    simp only [y', smul_add, smul_smul, mul_div_cancel₀ _ ht0.ne', smul_sub]
    abel
  rw [heq]
  exact hΩ_conv hz_Ω hy'_mem h1t.le ht0.le (by ring)

/-- First-order Mean Value Theorem on `closure Ω` for open convex `Ω`, using a continuous extension
`D1` of `fderiv ℝ f` to `closure Ω`. -/
theorem closure_mvt_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {f : E → ℝ} {D1 : E → (E →L[ℝ] ℝ)}
    (hf_cont : ContinuousOn f (closure Ω)) (hf_cd : ContDiffOn ℝ 1 f Ω)
    (hD1_cont : ContinuousOn D1 (closure Ω)) (hD1_eq : ∀ x ∈ Ω, D1 x = fderiv ℝ f x)
    {x y : E} (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) :
    ∃ θ ∈ Icc (0 : ℝ) 1, f y - f x = D1 ((1 - θ) • x + θ • y) (y - x) := by
  obtain ⟨x_seq, hx_Ω, hx_lim⟩ := mem_closure_iff_seq_limit.1 hx
  obtain ⟨y_seq, hy_Ω, hy_lim⟩ := mem_closure_iff_seq_limit.1 hy
  have hstep : ∀ k : ℕ, ∃ θ ∈ Ioo (0 : ℝ) 1,
      f (y_seq k) - f (x_seq k) =
        D1 ((1 - θ) • x_seq k + θ • y_seq k) (y_seq k - x_seq k) := fun k ↦ by
    let γ : ℝ → E := fun t ↦ x_seq k + t • (y_seq k - x_seq k)
    have hγ_eq : ∀ t : ℝ, γ t = (1 - t) • x_seq k + t • y_seq k := fun t ↦ by
      simp only [γ, sub_smul, smul_sub, one_smul]; abel
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω := fun t ht ↦ by
      rw [hγ_eq]
      exact hΩ_conv (hx_Ω k) (hy_Ω k) (sub_nonneg.2 ht.2) ht.1 (by ring)
    have hγ_d : ∀ t : ℝ, HasDerivAt γ (y_seq k - x_seq k) t := fun t ↦ by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y_seq k - x_seq k)).const_add _
    have hg_d : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ f (γ s)) (fderiv ℝ f (γ t) (y_seq k - x_seq k)) t := fun t ht ↦
      ((hf_cd.contDiffAt (hΩ_open.mem_nhds (hγ_mem t ht))).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hγ_d t)
    obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ f (γ s))
      (fun t ↦ fderiv ℝ f (γ t) (y_seq k - x_seq k)) zero_lt_one
      (fun t ht ↦ (hg_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hg_d t (Ioo_subset_Icc_self ht))
    refine ⟨θ, hθ, ?_⟩
    have hmemθ : γ θ ∈ Ω := hγ_mem θ (Ioo_subset_Icc_self hθ)
    rw [← hγ_eq θ, hD1_eq (γ θ) hmemθ, hslope]
    simp [γ]
  choose θ_seq hθ_mem hθ_eq using hstep
  obtain ⟨θ, hθ, φ, hφ, hθ_lim⟩ :=
    isCompact_Icc.tendsto_subseq fun k ↦ Ioo_subset_Icc_self (hθ_mem k)
  refine ⟨θ, hθ, ?_⟩
  have hxl : Tendsto (x_seq ∘ φ) atTop (𝓝 x) := hx_lim.comp hφ.tendsto_atTop
  have hyl : Tendsto (y_seq ∘ φ) atTop (𝓝 y) := hy_lim.comp hφ.tendsto_atTop
  have hpt_lim : Tendsto (fun k ↦ (1 - θ_seq (φ k)) • x_seq (φ k) + θ_seq (φ k) • y_seq (φ k))
      atTop (𝓝 ((1 - θ) • x + θ • y)) :=
    ((tendsto_const_nhds.sub hθ_lim).smul hxl).add (hθ_lim.smul hyl)
  have hpt_cl : (1 - θ) • x + θ • y ∈ closure Ω :=
    hΩ_conv.closure hx hy (sub_nonneg.2 hθ.2) hθ.1 (by ring)
  have hpt_mem : ∀ k, (1 - θ_seq (φ k)) • x_seq (φ k) + θ_seq (φ k) • y_seq (φ k) ∈ closure Ω :=
    fun k ↦ subset_closure (hΩ_conv (hx_Ω (φ k)) (hy_Ω (φ k))
      (sub_nonneg.2 (hθ_mem (φ k)).2.le) (hθ_mem (φ k)).1.le (by ring))
  have hlhs : Tendsto (fun k ↦ f (y_seq (φ k)) - f (x_seq (φ k))) atTop (𝓝 (f y - f x)) :=
    ((hf_cont y hy).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hyl, Eventually.of_forall fun k ↦ subset_closure (hy_Ω (φ k))⟩)).sub
    ((hf_cont x hx).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hxl, Eventually.of_forall fun k ↦ subset_closure (hx_Ω (φ k))⟩))
  have hD1_lim : Tendsto
      (fun k ↦ D1 ((1 - θ_seq (φ k)) • x_seq (φ k) + θ_seq (φ k) • y_seq (φ k)))
      atTop (𝓝 (D1 ((1 - θ) • x + θ • y))) :=
    (hD1_cont _ hpt_cl).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hpt_lim, Eventually.of_forall hpt_mem⟩)
  have hrhs : Tendsto (fun k ↦
      D1 ((1 - θ_seq (φ k)) • x_seq (φ k) + θ_seq (φ k) • y_seq (φ k))
        (y_seq (φ k) - x_seq (φ k))) atTop (𝓝 (D1 ((1 - θ) • x + θ • y) (y - x))) :=
    (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hD1_lim.prodMk_nhds (hyl.sub hxl))
  exact tendsto_nhds_unique hlhs (hrhs.congr fun k ↦ (hθ_eq (φ k)).symm)

/-- Second-order Lagrange Taylor theorem on `closure Ω` for open convex `Ω`, using continuous
extensions `D1, D2` of `fderiv ℝ f` and `fderiv ℝ (fderiv ℝ f)` to `closure Ω`. -/
theorem closure_taylor_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {f : E → ℝ} {D1 : E → (E →L[ℝ] ℝ)} {D2 : E → (E →L[ℝ] E →L[ℝ] ℝ)}
    (hf_cont : ContinuousOn f (closure Ω)) (hf_cd : ContDiffOn ℝ 2 f Ω)
    (hD1_cont : ContinuousOn D1 (closure Ω)) (hD1_eq : ∀ x ∈ Ω, D1 x = fderiv ℝ f x)
    (hD2_cont : ContinuousOn D2 (closure Ω))
    (hD2_eq : ∀ x ∈ Ω, D2 x = fderiv ℝ (fderiv ℝ f) x)
    {x y : E} (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) :
    ∃ θ ∈ Icc (0 : ℝ) 1,
      f y = f x + D1 x (y - x) + (1 / 2) * D2 ((1 - θ) • x + θ • y) (y - x) (y - x) := by
  obtain ⟨x_seq, hx_Ω, hx_lim⟩ := mem_closure_iff_seq_limit.1 hx
  obtain ⟨y_seq, hy_Ω, hy_lim⟩ := mem_closure_iff_seq_limit.1 hy
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ f) Ω := hf_cd.fderiv_of_isOpen (m := 1) hΩ_open le_rfl
  have hstep : ∀ k : ℕ, ∃ θ ∈ Ioo (0 : ℝ) 1,
      f (y_seq k) = f (x_seq k) + D1 (x_seq k) (y_seq k - x_seq k) +
        (1 / 2) * D2 ((1 - θ) • x_seq k + θ • y_seq k)
          (y_seq k - x_seq k) (y_seq k - x_seq k) := fun k ↦ by
    let v : E := y_seq k - x_seq k
    let γ : ℝ → E := fun t ↦ x_seq k + t • v
    have hγ_eq : ∀ t : ℝ, γ t = (1 - t) • x_seq k + t • y_seq k := fun t ↦ by
      simp only [γ, v, sub_smul, smul_sub, one_smul]; abel
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω := fun t ht ↦ by
      rw [hγ_eq]
      exact hΩ_conv (hx_Ω k) (hy_Ω k) (sub_nonneg.2 ht.2) ht.1 (by ring)
    have hγ_d : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add (x_seq k)
    have hg1 : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ f (γ s)) (fderiv ℝ f (γ t) v) t := fun t ht ↦
      ((hf_cd.contDiffAt (hΩ_open.mem_nhds (hγ_mem t ht))).differentiableAt
        two_ne_zero).hasFDerivAt.comp_hasDerivAt t (hγ_d t)
    have hg2 : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ fderiv ℝ f (γ s) v) (fderiv ℝ (fderiv ℝ f) (γ t) v v) t :=
      fun t ht ↦ by
        let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
        have hD2 := ((hf1.contDiffAt (hΩ_open.mem_nhds (hγ_mem t ht))).differentiableAt
          one_ne_zero).hasFDerivAt
        simpa [ev, Function.comp_def] using (ev.hasFDerivAt.comp (γ t) hD2).comp_hasDerivAt t
          (hγ_d t)
    obtain ⟨θ, hθ, htay⟩ := exists_taylor2_on_Icc
      (fun t ht ↦ (hg1 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg2 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hg1 t (Ioo_subset_Icc_self ht))
      (fun t ht ↦ hg2 t (Ioo_subset_Icc_self ht))
    refine ⟨θ, hθ, ?_⟩
    have hmemθ : γ θ ∈ Ω := hγ_mem θ (Ioo_subset_Icc_self hθ)
    rw [← hγ_eq θ, hD1_eq (x_seq k) (hx_Ω k), hD2_eq (γ θ) hmemθ]
    simpa [γ, v] using htay
  choose θ_seq hθ_mem hθ_eq using hstep
  obtain ⟨θ, hθ, φ, hφ, hθ_lim⟩ :=
    isCompact_Icc.tendsto_subseq fun k ↦ Ioo_subset_Icc_self (hθ_mem k)
  refine ⟨θ, hθ, ?_⟩
  have hxl : Tendsto (x_seq ∘ φ) atTop (𝓝 x) := hx_lim.comp hφ.tendsto_atTop
  have hyl : Tendsto (y_seq ∘ φ) atTop (𝓝 y) := hy_lim.comp hφ.tendsto_atTop
  have hpt_lim : Tendsto (fun k ↦ (1 - θ_seq (φ k)) • x_seq (φ k) + θ_seq (φ k) • y_seq (φ k))
      atTop (𝓝 ((1 - θ) • x + θ • y)) :=
    ((tendsto_const_nhds.sub hθ_lim).smul hxl).add (hθ_lim.smul hyl)
  have hpt_cl : (1 - θ) • x + θ • y ∈ closure Ω :=
    hΩ_conv.closure hx hy (sub_nonneg.2 hθ.2) hθ.1 (by ring)
  have hpt_mem : ∀ k, (1 - θ_seq (φ k)) • x_seq (φ k) + θ_seq (φ k) • y_seq (φ k) ∈ closure Ω :=
    fun k ↦ subset_closure (hΩ_conv (hx_Ω (φ k)) (hy_Ω (φ k))
      (sub_nonneg.2 (hθ_mem (φ k)).2.le) (hθ_mem (φ k)).1.le (by ring))
  have hfy : Tendsto (fun k ↦ f (y_seq (φ k))) atTop (𝓝 (f y)) :=
    (hf_cont y hy).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hyl, Eventually.of_forall fun k ↦ subset_closure (hy_Ω (φ k))⟩)
  have hfx : Tendsto (fun k ↦ f (x_seq (φ k))) atTop (𝓝 (f x)) :=
    (hf_cont x hx).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hxl, Eventually.of_forall fun k ↦ subset_closure (hx_Ω (φ k))⟩)
  have hD1x : Tendsto (fun k ↦ D1 (x_seq (φ k))) atTop (𝓝 (D1 x)) :=
    (hD1_cont x hx).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hxl, Eventually.of_forall fun k ↦ subset_closure (hx_Ω (φ k))⟩)
  have hD1_term : Tendsto (fun k ↦ D1 (x_seq (φ k)) (y_seq (φ k) - x_seq (φ k)))
      atTop (𝓝 (D1 x (y - x))) :=
    (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hD1x.prodMk_nhds (hyl.sub hxl))
  have hD2_pt : Tendsto
      (fun k ↦ D2 ((1 - θ_seq (φ k)) • x_seq (φ k) + θ_seq (φ k) • y_seq (φ k)))
      atTop (𝓝 (D2 ((1 - θ) • x + θ • y))) :=
    (hD2_cont _ hpt_cl).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hpt_lim, Eventually.of_forall hpt_mem⟩)
  have hD2_v1 : Tendsto (fun k ↦
      D2 ((1 - θ_seq (φ k)) • x_seq (φ k) + θ_seq (φ k) • y_seq (φ k))
        (y_seq (φ k) - x_seq (φ k))) atTop (𝓝 (D2 ((1 - θ) • x + θ • y) (y - x))) :=
    (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hD2_pt.prodMk_nhds (hyl.sub hxl))
  have hD2_term : Tendsto (fun k ↦
      D2 ((1 - θ_seq (φ k)) • x_seq (φ k) + θ_seq (φ k) • y_seq (φ k))
        (y_seq (φ k) - x_seq (φ k)) (y_seq (φ k) - x_seq (φ k)))
      atTop (𝓝 (D2 ((1 - θ) • x + θ • y) (y - x) (y - x))) :=
    (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hD2_v1.prodMk_nhds (hyl.sub hxl))
  have hrhs : Tendsto (fun k ↦ f (x_seq (φ k)) + D1 (x_seq (φ k)) (y_seq (φ k) - x_seq (φ k)) +
      (1 / 2) * D2 ((1 - θ_seq (φ k)) • x_seq (φ k) + θ_seq (φ k) • y_seq (φ k))
        (y_seq (φ k) - x_seq (φ k)) (y_seq (φ k) - x_seq (φ k)))
      atTop (𝓝 (f x + D1 x (y - x) + (1 / 2) * D2 ((1 - θ) • x + θ • y) (y - x) (y - x))) :=
    (hfx.add hD1_term).add (tendsto_const_nhds.mul hD2_term)
  exact tendsto_nhds_unique hfy (hrhs.congr fun k ↦ (hθ_eq (φ k)).symm)

/-- Continuous extensions of `iteratedFDeriv ℝ m φ` (`m = 1, 2, 3`) to `closure Ω` for a `C⁴(Ω)`
function with bounded derivatives on an open convex set `Ω`, together with 3rd- and 4th-order
Taylor remainder bounds on `closure Ω`. -/
theorem exists_closure_taylor_four_of_contDiffOn {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {φ : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 4 φ Ω)
    (hφ_bdd : ∀ m ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ M) :
    ∃ (D1 : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
      (D2 : EuclideanSpace ℝ (Fin n) →
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
      (D3 : EuclideanSpace ℝ (Fin n) →
        ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin n)) ℝ),
      ContinuousOn D1 (closure Ω) ∧ (∀ x ∈ Ω, D1 x = fderiv ℝ φ x) ∧
      (∀ x ∈ closure Ω, ‖D1 x‖ ≤ M) ∧
      ContinuousOn D2 (closure Ω) ∧ (∀ x ∈ Ω, D2 x = fderiv ℝ (fderiv ℝ φ) x) ∧
      (∀ x ∈ closure Ω, ‖D2 x‖ ≤ M) ∧
      ContinuousOn D3 (closure Ω) ∧ (∀ x ∈ Ω, D3 x = iteratedFDeriv ℝ 3 φ x) ∧
      (∀ x ∈ closure Ω, ‖D3 x‖ ≤ M) ∧
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        |φ y - φ x - D1 x (y - x) - (1 / 2) * D2 x (y - x) (y - x)| ≤
          (M / 6) * ‖y - x‖ ^ 3) ∧
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        |φ y - φ x - D1 x (y - x) - (1 / 2) * D2 x (y - x) (y - x) -
            (1 / 6) * D3 x (fun _ ↦ y - x)| ≤
          (M / 24) * ‖y - x‖ ^ 4) := by
  have hlip_m : ∀ m < 4, LipschitzOnWith M.toNNReal (iteratedFDeriv ℝ m φ) Ω := fun m hm ↦ by
    have hcd_m : ContDiffOn ℝ 1 (iteratedFDeriv ℝ m φ) Ω := fun y hy ↦ by
      have hcd : ContDiffAt ℝ ((1 : ℕ) + m : ℕ) φ y :=
        (hφ_cd.contDiffAt (hΩ_open.mem_nhds hy)).of_le (by exact_mod_cast (show 1 + m ≤ 4 by omega))
      exact (hcd.iteratedFDeriv_right (m := 1) le_rfl).contDiffWithinAt
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy ↦ (hcd_m.contDiffAt (hΩ_open.mem_nhds hy)).differentiableAt one_ne_zero)
      (fun y hy ↦ ?_) hΩ_conv
    rw [← NNReal.coe_le_coe, coe_nnNorm, norm_fderiv_iteratedFDeriv]
    exact (hφ_bdd (m + 1) (by omega) y hy).trans (Real.le_coe_toNNReal M)
  have huc : ∀ m < 4, UniformContinuousOn (iteratedFDeriv ℝ m φ) Ω :=
    fun m hm ↦ (hlip_m m hm).uniformContinuousOn
  let E3_raw := extendToClosure Ω (iteratedFDeriv ℝ 3 φ)
  have hE3_cont : Continuous E3_raw :=
    (uniformContinuous_extendToClosure (huc 3 (by norm_num))).continuous
  let e1 : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin n)) ℝ ≃ₗᵢ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  -- Use direct pointwise projection onto closure via `extendToClosure` on `fderiv` and `fderiv²`.
  have hlip_f1 : LipschitzOnWith M.toNNReal (fderiv ℝ φ) Ω := by
    intro x hx y hy
    have h := hlip_m 1 (by norm_num) hx hy
    have h1 : ‖fderiv ℝ φ x - fderiv ℝ φ y‖ =
        ‖iteratedFDeriv ℝ 1 φ x - iteratedFDeriv ℝ 1 φ y‖ := by
      rw [← e1.norm_map]
      congr 1
      ext v
      simp [e1, iteratedFDeriv_one_apply]
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm] at h ⊢
    rwa [h1]
  have hlip_f2 : LipschitzOnWith M.toNNReal (fderiv ℝ (fderiv ℝ φ)) Ω := by
    intro x hx y hy
    have h := hlip_m 2 (by norm_num) hx hy
    have h2 : ‖fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y‖ =
        ‖iteratedFDeriv ℝ 2 φ x - iteratedFDeriv ℝ 2 φ y‖ := by
      have hle1 : ‖fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y‖ ≤
          ‖iteratedFDeriv ℝ 2 φ x - iteratedFDeriv ℝ 2 φ y‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
        have heq : (fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y) v w =
            (iteratedFDeriv ℝ 2 φ x - iteratedFDeriv ℝ 2 φ y) ![v, w] := by
          simp [iteratedFDeriv_two_apply]
        rw [heq]
        calc ‖(iteratedFDeriv ℝ 2 φ x - iteratedFDeriv ℝ 2 φ y) ![v, w]‖
            ≤ ‖iteratedFDeriv ℝ 2 φ x - iteratedFDeriv ℝ 2 φ y‖ * ∏ i : Fin 2, ‖![v, w] i‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ = ‖iteratedFDeriv ℝ 2 φ x - iteratedFDeriv ℝ 2 φ y‖ * ‖v‖ * ‖w‖ := by
              simp [Fin.prod_univ_two, mul_assoc]
      have hle2 : ‖iteratedFDeriv ℝ 2 φ x - iteratedFDeriv ℝ 2 φ y‖ ≤
          ‖fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y‖ := by
        refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ ?_
        have heq : (iteratedFDeriv ℝ 2 φ x - iteratedFDeriv ℝ 2 φ y) m =
            (fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y) (m 0) (m 1) := by
          simp [iteratedFDeriv_two_apply]
        rw [heq, Fin.prod_univ_two]
        calc ‖(fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y) (m 0) (m 1)‖
            ≤ ‖(fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y) (m 0)‖ * ‖m 1‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y‖ * ‖m 0‖) * ‖m 1‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = ‖fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y‖ * (‖m 0‖ * ‖m 1‖) := by ring
      exact le_antisymm hle1 hle2
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm] at h ⊢
    rwa [h2]
  classical
  let D1_cl := extendToClosure Ω (fderiv ℝ φ)
  let D2_cl := extendToClosure Ω (fderiv ℝ (fderiv ℝ φ))
  let D1 : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun x ↦ if hx : x ∈ closure Ω then D1_cl ⟨x, hx⟩ else 0
  let D2 : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun x ↦ if hx : x ∈ closure Ω then D2_cl ⟨x, hx⟩ else 0
  let D3 : EuclideanSpace ℝ (Fin n) →
      ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin n)) ℝ :=
    fun x ↦ if hx : x ∈ closure Ω then E3_raw ⟨x, hx⟩ else 0
  have hD1_c : ContinuousOn D1 (closure Ω) := by
    have hc := (uniformContinuous_extendToClosure hlip_f1.uniformContinuousOn).continuous
    rw [continuousOn_iff_continuous_domRestrict]
    exact hc.congr fun ⟨x, hx⟩ ↦ by simp [D1, D1_cl, hx]
  have hD2_c : ContinuousOn D2 (closure Ω) := by
    have hc := (uniformContinuous_extendToClosure hlip_f2.uniformContinuousOn).continuous
    rw [continuousOn_iff_continuous_domRestrict]
    exact hc.congr fun ⟨x, hx⟩ ↦ by simp [D2, D2_cl, hx]
  have hD3_c : ContinuousOn D3 (closure Ω) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hE3_cont.congr fun ⟨x, hx⟩ ↦ by simp [D3, E3_raw, hx]
  have hD1_eq : ∀ x ∈ Ω, D1 x = fderiv ℝ φ x := fun x hx ↦ by
    simp only [D1, subset_closure hx, ↓reduceDIte]
    exact extendToClosure_apply_of_mem hlip_f1.uniformContinuousOn hx
  have hD2_eq : ∀ x ∈ Ω, D2 x = fderiv ℝ (fderiv ℝ φ) x := fun x hx ↦ by
    simp only [D2, subset_closure hx, ↓reduceDIte]
    exact extendToClosure_apply_of_mem hlip_f2.uniformContinuousOn hx
  have hD3_eq : ∀ x ∈ Ω, D3 x = iteratedFDeriv ℝ 3 φ x := fun x hx ↦ by
    simp only [D3, subset_closure hx, ↓reduceDIte]
    exact extendToClosure_apply_of_mem (huc 3 (by norm_num)) hx
  have hD1_bdd : ∀ x ∈ closure Ω, ‖D1 x‖ ≤ M := fun x hx ↦ by
    simp only [D1, hx, ↓reduceDIte]
    refine norm_extendToClosure_le hlip_f1.uniformContinuousOn
      (fun y hy ↦ ?_) ⟨x, hx⟩
    have hnorm : ‖fderiv ℝ φ y‖ = ‖iteratedFDeriv ℝ 1 φ y‖ := by
      rw [← e1.norm_map]; congr 1; ext v; simp [e1, iteratedFDeriv_one_apply]
    rw [hnorm]; exact hφ_bdd 1 (by norm_num) y hy
  have hD2_bdd : ∀ x ∈ closure Ω, ‖D2 x‖ ≤ M := fun x hx ↦ by
    simp only [D2, hx, ↓reduceDIte]
    refine norm_extendToClosure_le hlip_f2.uniformContinuousOn
      (fun y hy ↦ ?_) ⟨x, hx⟩
    have hle : ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ ‖iteratedFDeriv ℝ 2 φ y‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      have heq : fderiv ℝ (fderiv ℝ φ) y v w = iteratedFDeriv ℝ 2 φ y ![v, w] := by
        simp [iteratedFDeriv_two_apply]
      rw [heq]
      calc ‖iteratedFDeriv ℝ 2 φ y ![v, w]‖
          ≤ ‖iteratedFDeriv ℝ 2 φ y‖ * ∏ i : Fin 2, ‖![v, w] i‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 2 φ y‖ * ‖v‖ * ‖w‖ := by simp [Fin.prod_univ_two, mul_assoc]
    exact hle.trans (hφ_bdd 2 (by norm_num) y hy)
  have hD3_bdd : ∀ x ∈ closure Ω, ‖D3 x‖ ≤ M := fun x hx ↦ by
    simp only [D3, hx, ↓reduceDIte]
    exact norm_extendToClosure_le (huc 3 (by norm_num))
      (fun y hy ↦ hφ_bdd 3 (by norm_num) y hy) ⟨x, hx⟩
  -- Taylor 3 and Taylor 4 bounds on `Ω` first, then pass to `closure Ω`.
  have htay_Ω : ∀ x ∈ Ω, ∀ y ∈ Ω,
      |φ y - φ x - fderiv ℝ φ x (y - x) - (1 / 2) * fderiv ℝ (fderiv ℝ φ) x (y - x) (y - x)| ≤
        (M / 6) * ‖y - x‖ ^ 3 ∧
      |φ y - φ x - fderiv ℝ φ x (y - x) - (1 / 2) * fderiv ℝ (fderiv ℝ φ) x (y - x) (y - x) -
          (1 / 6) * iteratedFDeriv ℝ 3 φ x (fun _ ↦ y - x)| ≤
        (M / 24) * ‖y - x‖ ^ 4 := fun x hx y hy ↦ by
    let v : EuclideanSpace ℝ (Fin n) := y - x
    let g0 : ℝ → ℝ := fun t ↦ iteratedFDeriv ℝ 0 φ (x + t • v) (fun _ ↦ v)
    let g1 : ℝ → ℝ := fun t ↦ iteratedFDeriv ℝ 1 φ (x + t • v) (fun _ ↦ v)
    let g2 : ℝ → ℝ := fun t ↦ iteratedFDeriv ℝ 2 φ (x + t • v) (fun _ ↦ v)
    let g3 : ℝ → ℝ := fun t ↦ iteratedFDeriv ℝ 3 φ (x + t • v) (fun _ ↦ v)
    let g4 : ℝ → ℝ := fun t ↦ iteratedFDeriv ℝ 4 φ (x + t • v) (fun _ ↦ v)
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ Ω := fun t ht ↦ by
      have heq : x + t • v = (1 - t) • x + t • y := by
        simp only [v, sub_smul, smul_sub, one_smul]; abel
      rw [heq]; exact hΩ_conv hx hy (sub_nonneg.2 ht.2) ht.1 (by ring)
    have hd0 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g0 (g1 t) t := fun t ht ↦
      hasDerivAt_iteratedFDeriv_line hΩ_open (hφ_cd.of_le (by norm_num)) (hseg t ht)
    have hd1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g1 (g2 t) t := fun t ht ↦
      hasDerivAt_iteratedFDeriv_line hΩ_open (hφ_cd.of_le (by norm_num)) (hseg t ht)
    have hd2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g2 (g3 t) t := fun t ht ↦
      hasDerivAt_iteratedFDeriv_line hΩ_open (hφ_cd.of_le (by norm_num)) (hseg t ht)
    have hd3 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g3 (g4 t) t := fun t ht ↦
      hasDerivAt_iteratedFDeriv_line hΩ_open hφ_cd (hseg t ht)
    have hg0_0 : g0 0 = φ x := by simp [g0]
    have hg0_1 : g0 1 = φ y := by simp [g0, v]
    have hg1_0 : g1 0 = fderiv ℝ φ x v := by simp [g1, iteratedFDeriv_one_apply]
    have hg2_0 : g2 0 = fderiv ℝ (fderiv ℝ φ) x v v := by simp [g2, iteratedFDeriv_two_apply]
    have hg3_0 : g3 0 = iteratedFDeriv ℝ 3 φ x (fun _ ↦ v) := by simp [g3]
    constructor
    · obtain ⟨θ, hθ, h3⟩ := exists_taylor3_on_Icc
        (fun t ht ↦ (hd0 t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd1 t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd2 t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ hd0 t (Ioo_subset_Icc_self ht))
        (fun t ht ↦ hd1 t (Ioo_subset_Icc_self ht))
        (fun t ht ↦ hd2 t (Ioo_subset_Icc_self ht))
      rw [hg0_1, hg0_0, hg1_0, hg2_0] at h3
      have hsub : φ y - φ x - fderiv ℝ φ x v - (1 / 2) * fderiv ℝ (fderiv ℝ φ) x v v =
          (1 / 6) * g3 θ := by linarith
      rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
      have hbd : |g3 θ| ≤ M * ‖v‖ ^ 3 := by
        calc |g3 θ| = ‖iteratedFDeriv ℝ 3 φ (x + θ • v) (fun _ ↦ v)‖ := rfl
          _ ≤ ‖iteratedFDeriv ℝ 3 φ (x + θ • v)‖ * ∏ _i : Fin 3, ‖v‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ = ‖iteratedFDeriv ℝ 3 φ (x + θ • v)‖ * ‖v‖ ^ 3 := by simp
          _ ≤ M * ‖v‖ ^ 3 :=
              mul_le_mul_of_nonneg_right
                (hφ_bdd 3 (by norm_num) _ (hseg θ (Ioo_subset_Icc_self hθ))) (by positivity)
      linarith
    · obtain ⟨θ, hθ, h4⟩ := exists_taylor4_on_Icc
        (fun t ht ↦ (hd0 t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd1 t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd2 t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd3 t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ hd0 t (Ioo_subset_Icc_self ht))
        (fun t ht ↦ hd1 t (Ioo_subset_Icc_self ht))
        (fun t ht ↦ hd2 t (Ioo_subset_Icc_self ht))
        (fun t ht ↦ hd3 t (Ioo_subset_Icc_self ht))
      rw [hg0_1, hg0_0, hg1_0, hg2_0, hg3_0] at h4
      have hsub : φ y - φ x - fderiv ℝ φ x v - (1 / 2) * fderiv ℝ (fderiv ℝ φ) x v v -
          (1 / 6) * iteratedFDeriv ℝ 3 φ x (fun _ ↦ v) = (1 / 24) * g4 θ := by linarith
      rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 24)]
      have hbd : |g4 θ| ≤ M * ‖v‖ ^ 4 := by
        calc |g4 θ| = ‖iteratedFDeriv ℝ 4 φ (x + θ • v) (fun _ ↦ v)‖ := rfl
          _ ≤ ‖iteratedFDeriv ℝ 4 φ (x + θ • v)‖ * ∏ _i : Fin 4, ‖v‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ = ‖iteratedFDeriv ℝ 4 φ (x + θ • v)‖ * ‖v‖ ^ 4 := by simp
          _ ≤ M * ‖v‖ ^ 4 :=
              mul_le_mul_of_nonneg_right
                (hφ_bdd 4 le_rfl _ (hseg θ (Ioo_subset_Icc_self hθ))) (by positivity)
      linarith
  have htay_cl : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |φ y - φ x - D1 x (y - x) - (1 / 2) * D2 x (y - x) (y - x)| ≤ (M / 6) * ‖y - x‖ ^ 3 ∧
      |φ y - φ x - D1 x (y - x) - (1 / 2) * D2 x (y - x) (y - x) -
          (1 / 6) * D3 x (fun _ ↦ y - x)| ≤ (M / 24) * ‖y - x‖ ^ 4 := fun x hx y hy ↦ by
    obtain ⟨x_seq, hx_Ω, hx_lim⟩ := mem_closure_iff_seq_limit.1 hx
    obtain ⟨y_seq, hy_Ω, hy_lim⟩ := mem_closure_iff_seq_limit.1 hy
    have hfy : Tendsto (fun k ↦ φ (y_seq k)) atTop (𝓝 (φ y)) :=
      (hφ_cont y hy).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hy_lim, Eventually.of_forall fun k ↦ subset_closure (hy_Ω k)⟩)
    have hfx : Tendsto (fun k ↦ φ (x_seq k)) atTop (𝓝 (φ x)) :=
      (hφ_cont x hx).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hx_lim, Eventually.of_forall fun k ↦ subset_closure (hx_Ω k)⟩)
    have hD1x : Tendsto (fun k ↦ D1 (x_seq k)) atTop (𝓝 (D1 x)) :=
      (hD1_c x hx).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hx_lim, Eventually.of_forall fun k ↦ subset_closure (hx_Ω k)⟩)
    have hD2x : Tendsto (fun k ↦ D2 (x_seq k)) atTop (𝓝 (D2 x)) :=
      (hD2_c x hx).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hx_lim, Eventually.of_forall fun k ↦ subset_closure (hx_Ω k)⟩)
    have hD3x : Tendsto (fun k ↦ D3 (x_seq k)) atTop (𝓝 (D3 x)) :=
      (hD3_c x hx).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hx_lim, Eventually.of_forall fun k ↦ subset_closure (hx_Ω k)⟩)
    have hv_lim : Tendsto (fun k ↦ y_seq k - x_seq k) atTop (𝓝 (y - x)) := hy_lim.sub hx_lim
    have h1_lim : Tendsto (fun k ↦ D1 (x_seq k) (y_seq k - x_seq k)) atTop (𝓝 (D1 x (y - x))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hD1x.prodMk_nhds hv_lim)
    have h2_lim : Tendsto (fun k ↦ D2 (x_seq k) (y_seq k - x_seq k) (y_seq k - x_seq k))
        atTop (𝓝 (D2 x (y - x) (y - x))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp
        (((isBoundedBilinearMap_apply.continuous.tendsto _).comp
          (hD2x.prodMk_nhds hv_lim)).prodMk_nhds hv_lim)
    have h3_lim : Tendsto (fun k ↦ D3 (x_seq k) (fun _ ↦ y_seq k - x_seq k))
        atTop (𝓝 (D3 x (fun _ ↦ y - x))) := by
      have hterm1 : Tendsto (fun k ↦ (D3 (x_seq k) - D3 x) (fun _ ↦ y_seq k - x_seq k))
          atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun k ↦ ?_) (by
          simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 hD3x).mul (hv_lim.norm.pow 3)))
        calc ‖(D3 (x_seq k) - D3 x) (fun _ ↦ y_seq k - x_seq k)‖
            ≤ ‖D3 (x_seq k) - D3 x‖ * ∏ _i : Fin 3, ‖y_seq k - x_seq k‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ = ‖D3 (x_seq k) - D3 x‖ * ‖y_seq k - x_seq k‖ ^ 3 := by simp
      have hterm2 : Tendsto (fun k ↦ D3 x (fun _ ↦ y_seq k - x_seq k))
          atTop (𝓝 (D3 x (fun _ ↦ y - x))) :=
        ((D3 x).cont.tendsto _).comp (tendsto_pi_nhds.2 fun _ ↦ hv_lim)
      simpa using (hterm1.add hterm2)
    constructor
    · refine le_of_tendsto_of_tendsto
        ((((hfy.sub hfx).sub h1_lim).sub (tendsto_const_nhds.mul h2_lim)).abs)
        (tendsto_const_nhds.mul (hv_lim.norm.pow 3)) (Eventually.of_forall fun k ↦ ?_)
      dsimp only
      rw [hD1_eq (x_seq k) (hx_Ω k), hD2_eq (x_seq k) (hx_Ω k)]
      exact (htay_Ω (x_seq k) (hx_Ω k) (y_seq k) (hy_Ω k)).1
    · refine le_of_tendsto_of_tendsto
        (((((hfy.sub hfx).sub h1_lim).sub (tendsto_const_nhds.mul h2_lim)).sub
          (tendsto_const_nhds.mul h3_lim)).abs)
        (tendsto_const_nhds.mul (hv_lim.norm.pow 4)) (Eventually.of_forall fun k ↦ ?_)
      dsimp only
      rw [hD1_eq (x_seq k) (hx_Ω k), hD2_eq (x_seq k) (hx_Ω k), hD3_eq (x_seq k) (hx_Ω k)]
      exact (htay_Ω (x_seq k) (hx_Ω k) (y_seq k) (hy_Ω k)).2
  exact ⟨D1, D2, D3, hD1_c, hD1_eq, hD1_bdd, hD2_c, hD2_eq, hD2_bdd, hD3_c, hD3_eq, hD3_bdd,
    fun x hx y hy ↦ (htay_cl x hx y hy).1, fun x hx y hy ↦ (htay_cl x hx y hy).2⟩

end ClosureTaylor

end TauCeti.PDE

end
