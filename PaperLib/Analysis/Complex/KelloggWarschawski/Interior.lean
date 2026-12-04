/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.KelloggWarschawski.InteriorBase

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Higher-Order Interior Kellogg–Warschawski Theorem ($C^{k,\alpha}$)

This module establishes the full higher-order interior Kellogg–Warschawski theorem
(`Complex.kelloggWarschawski_interior`): for any $C^{k,\alpha}$-smooth Jordan domain
$D \subset \mathbb{C}$ ($k \ge 1$, $0 < \alpha < 1$) and any Carathéodory-extended Riemann
mapping $f : \overline{\mathbb{D}} \to \overline{D}$:
1. $f$ belongs to the circle Hölder space `Fourier.IsCircleCkHolder k α f`,
2. for every $0 \le j \le k$, `iteratedDeriv j f` extends continuously to `Metric.closedBall 0 1`,
3. `deriv f` admits a continuous extension $F_1$ to `Metric.closedBall 0 1` satisfying uniform
   two-sided bounds $0 < c \le \|F_1(z)\| \le C$ for all $z \in \overline{\mathbb{D}}$.

The proof bootstraps from the $k = 1$ base case (`Complex.kelloggWarschawski_interior_derivExt`)
by induction on $1 \le m \le k$, using the real $C^m$ inverse function theorem along the regular
boundary curve $\gamma$, algebraic closure of `Fourier.IsCircleCkHolder`, and higher Privalov
regularity of `Complex.interiorHerglotz` (`Complex.interiorHerglotzBdry_higher_holder` and
`Complex.exists_continuousOn_iteratedDeriv_interiorHerglotz`).

## Main declarations

* `Complex.kelloggWarschawski_interior_circle`: $f \in C^{k,\alpha}(\mathbb{T})$.
* `Complex.kelloggWarschawski_interior`: full higher-order interior Kellogg–Warschawski theorem.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set Topology
open scoped Real

namespace Complex

/-! ### Section 1: Circle $C^{m,\alpha}$ bootstrap helpers -/

private lemma exp_I_mul_mem_sphere_kwi (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_I_mul_kwi (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_exp_I_mul_kwi :
    Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma hasDerivAt_exp_I_mul_kwi (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I
  simpa [mul_comm] using h1.cexp

private lemma exists_exp_I_eq_kwi {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    ∃ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) = ζ := by
  rw [mem_sphere_zero_iff_norm] at hζ
  refine ⟨Complex.arg ζ, ?_⟩
  rw [mul_comm]
  have h := Complex.norm_mul_exp_arg_mul_I ζ
  rwa [hζ, Complex.ofReal_one, one_mul] at h

private lemma exp_I_mul_arg_eq_kwi {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    Complex.exp (Complex.I * (Complex.arg ζ : ℂ)) = ζ := by
  rw [mem_sphere_zero_iff_norm] at hζ
  rw [mul_comm]
  have h := Complex.norm_mul_exp_arg_mul_I ζ
  rwa [hζ, Complex.ofReal_one, one_mul] at h

private lemma isCircleCkHolder_mono_order {j κ : ℕ} {α : ℝ} (hα1 : α ≤ 1) (hj : j ≤ κ)
    {g : ℂ → ℂ} (hg : Fourier.IsCircleCkHolder κ α g) :
    Fourier.IsCircleCkHolder j α g := by
  set K : ℝ := max 1 ((Real.pi / 2) * (2 : ℝ) ^ (1 - α))
  have hK0 : 0 ≤ K := le_trans zero_le_one (le_max_left _ _)
  exact ⟨hg.1.of_le (Nat.cast_le.mpr hj), K * Fourier.circleCkHolderNorm κ α g,
    mul_nonneg hK0 (Fourier.circleCkHolderNorm_nonneg κ α g),
    fun _ hζ _ hη ↦ hg.norm_sub_iterate_le hα1 hj hζ hη⟩

private lemma isCircleCkHolder_congr_exp_I {m : ℕ} {α : ℝ} {f g : ℂ → ℂ}
    (hf : Fourier.IsCircleCkHolder m α f)
    (heq : ∀ θ : ℝ, g (Complex.exp (Complex.I * (θ : ℂ))) =
      f (Complex.exp (Complex.I * (θ : ℂ)))) :
    Fourier.IsCircleCkHolder m α g := by
  have hfun : (fun θ : ℝ ↦ g (Complex.exp (Complex.I * (θ : ℂ)))) =
      fun θ : ℝ ↦ f (Complex.exp (Complex.I * (θ : ℂ))) := funext heq
  refine ⟨by rw [hfun]; exact hf.1, ?_⟩
  obtain ⟨C, hC0, hC⟩ := hf.2
  refine ⟨C, hC0, fun ζ hζ η hη ↦ ?_⟩
  obtain ⟨θ, rfl⟩ := exists_exp_I_eq_kwi hζ
  obtain ⟨φ, rfl⟩ := exists_exp_I_eq_kwi hη
  rw [Fourier.circleAngularDeriv_iterate_exp_I, Fourier.circleAngularDeriv_iterate_exp_I, hfun,
    ← Fourier.circleAngularDeriv_iterate_exp_I, ← Fourier.circleAngularDeriv_iterate_exp_I]
  exact hC _ (exp_I_mul_mem_sphere_kwi θ) _ (exp_I_mul_mem_sphere_kwi φ)

/-- Upgrading angular derivative regularity: if `θ ↦ g (exp (I * θ))` is `C¹` and
`Fourier.circleAngularDeriv g` belongs to `C^{m,α}(𝕋)`, then `g` belongs to `C^{m+1,α}(𝕋)`. -/
private lemma isCircleCkHolder_succ_of_angularDeriv {m : ℕ} {α : ℝ} {g : ℂ → ℂ}
    (hg1 : ContDiff ℝ 1 (fun θ : ℝ ↦ g (Complex.exp (Complex.I * (θ : ℂ)))))
    (hd : Fourier.IsCircleCkHolder m α (Fourier.circleAngularDeriv g)) :
    Fourier.IsCircleCkHolder (m + 1) α g := by
  have hfun : deriv (fun θ : ℝ ↦ g (Complex.exp (Complex.I * (θ : ℂ)))) =
      fun θ : ℝ ↦ Fourier.circleAngularDeriv g (Complex.exp (Complex.I * (θ : ℂ))) :=
    funext fun θ ↦ (Fourier.circleAngularDeriv_exp_I g θ).symm
  have hcd : ContDiff ℝ ((m : WithTop ℕ∞) + 1)
      (fun θ : ℝ ↦ g (Complex.exp (Complex.I * (θ : ℂ)))) :=
    contDiff_succ_iff_deriv.mpr ⟨hg1.differentiable one_ne_zero, by simp, by rw [hfun]; exact hd.1⟩
  refine ⟨by simpa using hcd, ?_⟩
  obtain ⟨C, hC0, hC⟩ := hd.2
  exact ⟨C, hC0, fun ζ hζ η hη ↦ by
    simpa only [Function.iterate_succ_apply] using hC ζ hζ η hη⟩

/-- Constant functions belong to `C^{m,α}(𝕋)` for every `m : ℕ` and `α : ℝ`. -/
private lemma isCircleCkHolder_const (m : ℕ) (α : ℝ) (c : ℂ) :
    Fourier.IsCircleCkHolder m α (fun _ ↦ c) := by
  refine ⟨contDiff_const, 0, le_rfl, fun ζ hζ η hη ↦ ?_⟩
  obtain ⟨θ, rfl⟩ := exists_exp_I_eq_kwi hζ
  obtain ⟨φ, rfl⟩ := exists_exp_I_eq_kwi hη
  cases m with
  | zero => simp
  | succ m =>
    simp [Fourier.circleAngularDeriv_iterate_exp_I, iteratedDeriv_const]

/-- The identity map `z ↦ z` belongs to `C^{m,α}(𝕋)` (`α ≤ 1`). -/
private lemma isCircleCkHolder_id (m : ℕ) {α : ℝ} (hα1 : α ≤ 1) :
    Fourier.IsCircleCkHolder m α (fun z : ℂ ↦ z) := by
  have hcd : ContDiff ℝ m (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) :=
    (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)).of_le le_top
  refine ⟨hcd, (2 : ℝ) ^ (1 - α), by positivity, fun ζ hζ η hη ↦ ?_⟩
  obtain ⟨θ, rfl⟩ := exists_exp_I_eq_kwi hζ
  obtain ⟨φ, rfl⟩ := exists_exp_I_eq_kwi hη
  have hit : ∀ (j : ℕ) (t : ℝ),
      (Fourier.circleAngularDeriv^[j] (fun z : ℂ ↦ z)) (Complex.exp (Complex.I * (t : ℂ))) =
        Complex.I ^ j * Complex.exp (Complex.I * (t : ℂ)) := by
    intro j
    induction j with
    | zero => intro t; simp
    | succ j ih =>
      intro t
      rw [Function.iterate_succ_apply', Fourier.circleAngularDeriv_exp_I]
      have hfun : (fun s : ℝ ↦
          (Fourier.circleAngularDeriv^[j] (fun z : ℂ ↦ z)) (Complex.exp (Complex.I * (s : ℂ)))) =
          fun s : ℝ ↦ Complex.I ^ j * Complex.exp (Complex.I * (s : ℂ)) := funext ih
      rw [hfun, ((hasDerivAt_exp_I_mul_kwi t).const_mul (Complex.I ^ j)).deriv]
      ring
  rw [hit m θ, hit m φ, ← mul_sub, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  set e1 := Complex.exp (Complex.I * (θ : ℂ))
  set e2 := Complex.exp (Complex.I * (φ : ℂ))
  rcases eq_or_ne e1 e2 with h | hne
  · rw [h, sub_self, norm_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl α)
  · have hpos : 0 < ‖e1 - e2‖ := norm_sub_pos_iff.mpr hne
    have hle2 : ‖e1 - e2‖ ≤ 2 :=
      (norm_sub_le e1 e2).trans (by rw [norm_exp_I_mul_kwi, norm_exp_I_mul_kwi]; norm_num)
    calc ‖e1 - e2‖ = ‖e1 - e2‖ ^ (1 - α) * ‖e1 - e2‖ ^ α := by
          rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
      _ ≤ (2 : ℝ) ^ (1 - α) * ‖e1 - e2‖ ^ α :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hpos.le hle2 (sub_nonneg.mpr hα1))
            (Real.rpow_nonneg hpos.le _)

/-- Pointwise inversion preserves `C^{m,α}(𝕋)` (`0 < α ≤ 1`) for functions nonvanishing on `𝕋`. -/
private lemma isCircleCkHolder_inv {m : ℕ} {α : ℝ} (hα1 : α ≤ 1) {g : ℂ → ℂ}
    (hg : Fourier.IsCircleCkHolder m α g) (hne : ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ ≠ 0) :
    Fourier.IsCircleCkHolder m α (fun ζ ↦ (g ζ)⁻¹) := by
  induction m with
  | zero =>
    have hgc : Continuous (fun θ : ℝ ↦ g (Complex.exp (Complex.I * (θ : ℂ)))) :=
      contDiff_zero.mp hg.1
    have hmin_ex : ∃ c > 0, ∀ ζ ∈ sphere (0 : ℂ) 1, c ≤ ‖g ζ‖ := by
      obtain ⟨θ₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn
        (nonempty_Icc.mpr (by linarith [Real.pi_pos] : (-Real.pi : ℝ) ≤ Real.pi))
        hgc.norm.continuousOn
      refine ⟨‖g (Complex.exp (Complex.I * (θ₀ : ℂ)))‖,
        norm_pos_iff.mpr (hne _ (exp_I_mul_mem_sphere_kwi θ₀)), fun ζ hζ ↦ ?_⟩
      rw [← exp_I_mul_arg_eq_kwi hζ]
      exact hmin ⟨(Complex.neg_pi_lt_arg ζ).le, Complex.arg_le_pi ζ⟩
    obtain ⟨c, hc_pos, hc_le⟩ := hmin_ex
    obtain ⟨Cg, hCg0, hCg⟩ := hg.2
    refine ⟨contDiff_zero.mpr (hgc.inv₀ fun θ ↦ hne _ (exp_I_mul_mem_sphere_kwi θ)),
      Cg / c ^ 2, by positivity, fun ζ hζ η hη ↦ ?_⟩
    simp only [Function.iterate_zero, id_eq]
    have hζ0 : g ζ ≠ 0 := hne ζ hζ
    have hη0 : g η ≠ 0 := hne η hη
    rw [show (g ζ)⁻¹ - (g η)⁻¹ = (g η - g ζ) / (g ζ * g η) by field_simp [hζ0, hη0],
      norm_div, norm_mul, norm_sub_rev]
    have hnum : ‖g ζ - g η‖ ≤ Cg * ‖ζ - η‖ ^ α := by simpa using hCg ζ hζ η hη
    calc ‖g ζ - g η‖ / (‖g ζ‖ * ‖g η‖)
        ≤ (Cg * ‖ζ - η‖ ^ α) / (c * c) :=
          div_le_div₀ (mul_nonneg hCg0 (Real.rpow_nonneg (norm_nonneg _) _)) hnum
            (mul_pos hc_pos hc_pos)
            (mul_le_mul (hc_le ζ hζ) (hc_le η hη) hc_pos.le (hc_pos.le.trans (hc_le ζ hζ)))
      _ = (Cg / c ^ 2) * ‖ζ - η‖ ^ α := by ring
  | succ m ih =>
    have hg_m : Fourier.IsCircleCkHolder m α g :=
      isCircleCkHolder_mono_order hα1 (Nat.le_succ m) hg
    have hinv_m : Fourier.IsCircleCkHolder m α (fun ζ ↦ (g ζ)⁻¹) := ih hg_m
    have hg1 : ContDiff ℝ 1 (fun θ : ℝ ↦ (g (Complex.exp (Complex.I * (θ : ℂ))))⁻¹) :=
      (hg.1.of_le (Nat.cast_le.mpr (Nat.succ_le_succ (Nat.zero_le m)))).inv
        fun θ ↦ hne _ (exp_I_mul_mem_sphere_kwi θ)
    refine isCircleCkHolder_succ_of_angularDeriv hg1 ?_
    have hd_prod : Fourier.IsCircleCkHolder m α
        (fun ζ ↦ (-1 : ℂ) * (Fourier.circleAngularDeriv g ζ * ((g ζ)⁻¹ * (g ζ)⁻¹))) :=
      Fourier.IsCircleCkHolder.smul (-1)
        (Fourier.IsCircleCkHolder.mul hα1 hg.deriv_angular
          (Fourier.IsCircleCkHolder.mul hα1 hinv_m hinv_m))
    refine isCircleCkHolder_congr_exp_I hd_prod fun θ ↦ ?_
    rw [Fourier.circleAngularDeriv_exp_I, Fourier.circleAngularDeriv_exp_I]
    have hd_g : DifferentiableAt ℝ (fun t : ℝ ↦ g (Complex.exp (Complex.I * (t : ℂ)))) θ :=
      (hg.1.of_le (Nat.cast_le.mpr (Nat.succ_le_succ (Nat.zero_le m)))).differentiable
        one_ne_zero θ
    have hd_inv : HasDerivAt (fun t : ℝ ↦ (g (Complex.exp (Complex.I * (t : ℂ))))⁻¹)
        (-deriv (fun t : ℝ ↦ g (Complex.exp (Complex.I * (t : ℂ)))) θ /
          g (Complex.exp (Complex.I * (θ : ℂ))) ^ 2) θ :=
      hd_g.hasDerivAt.inv (hne _ (exp_I_mul_mem_sphere_kwi θ))
    rw [hd_inv.deriv]; ring

/-- Composition with `Complex.exp` preserves `C^{m,α}(𝕋)` (`α ≤ 1`). -/
private lemma isCircleCkHolder_cexp {m : ℕ} {α : ℝ} (hα1 : α ≤ 1) {g : ℂ → ℂ}
    (hg : Fourier.IsCircleCkHolder m α g) :
    Fourier.IsCircleCkHolder m α (fun ζ ↦ Complex.exp (g ζ)) := by
  induction m with
  | zero =>
    have hgc : Continuous (fun θ : ℝ ↦ g (Complex.exp (Complex.I * (θ : ℂ)))) :=
      contDiff_zero.mp hg.1
    obtain ⟨θ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by linarith [Real.pi_pos] : (-Real.pi : ℝ) ≤ Real.pi))
      hgc.norm.continuousOn
    let M : ℝ := ‖g (Complex.exp (Complex.I * (θ₀ : ℂ)))‖ + 1
    have hg_le : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖g ζ‖ ≤ M := fun ζ hζ ↦ by
      rw [← exp_I_mul_arg_eq_kwi hζ]
      exact (hmax ⟨(Complex.neg_pi_lt_arg ζ).le, Complex.arg_le_pi ζ⟩).trans
        (by dsimp [M]; linarith)
    obtain ⟨Cg, hCg0, hCg⟩ := hg.2
    refine ⟨contDiff_zero.mpr (Complex.continuous_exp.comp hgc),
      Real.exp M * Cg, by positivity, fun ζ hζ η hη ↦ ?_⟩
    simp only [Function.iterate_zero, id_eq]
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := Complex.exp)
      (s := closedBall (0 : ℂ) M) (C := Real.exp M)
      (fun w _ ↦ Complex.differentiable_exp w)
      (fun w hw ↦ by
        rw [Complex.deriv_exp, Complex.norm_exp]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((Complex.abs_re_le_norm w).trans
          (mem_closedBall_zero_iff.mp hw))))
      (convex_closedBall 0 M)
      (mem_closedBall_zero_iff.mpr (hg_le η hη))
      (mem_closedBall_zero_iff.mpr (hg_le ζ hζ))
    have hdiff : ‖g ζ - g η‖ ≤ Cg * ‖ζ - η‖ ^ α := by simpa using hCg ζ hζ η hη
    calc ‖Complex.exp (g ζ) - Complex.exp (g η)‖
        ≤ Real.exp M * ‖g ζ - g η‖ := hmv
      _ ≤ Real.exp M * (Cg * ‖ζ - η‖ ^ α) := mul_le_mul_of_nonneg_left hdiff (Real.exp_nonneg _)
      _ = Real.exp M * Cg * ‖ζ - η‖ ^ α := by ring
  | succ m ih =>
    have hg_m : Fourier.IsCircleCkHolder m α g :=
      isCircleCkHolder_mono_order hα1 (Nat.le_succ m) hg
    have hexp_m : Fourier.IsCircleCkHolder m α (fun ζ ↦ Complex.exp (g ζ)) := ih hg_m
    have hexp1 : ContDiff ℝ 1 (fun θ : ℝ ↦ Complex.exp (g (Complex.exp (Complex.I * (θ : ℂ))))) :=
      Complex.contDiff_exp.comp (hg.1.of_le (Nat.cast_le.mpr (Nat.succ_le_succ (Nat.zero_le m))))
    refine isCircleCkHolder_succ_of_angularDeriv hexp1 ?_
    have hd_prod : Fourier.IsCircleCkHolder m α
        (fun ζ ↦ Complex.exp (g ζ) * Fourier.circleAngularDeriv g ζ) :=
      Fourier.IsCircleCkHolder.mul hα1 hexp_m hg.deriv_angular
    refine isCircleCkHolder_congr_exp_I hd_prod fun θ ↦ ?_
    rw [Fourier.circleAngularDeriv_exp_I, Fourier.circleAngularDeriv_exp_I]
    have hd_g : DifferentiableAt ℝ (fun t : ℝ ↦ g (Complex.exp (Complex.I * (t : ℂ)))) θ :=
      (hg.1.of_le (Nat.cast_le.mpr (Nat.succ_le_succ (Nat.zero_le m)))).differentiable
        one_ne_zero θ
    exact hd_g.hasDerivAt.cexp.deriv

/-- Norm-square and positive square-root on `C^{m,α}(𝕋)`: if `g ∈ C^{m,α}(𝕋)` is nonvanishing on
`𝕋`, then `ζ ↦ (‖g ζ‖ : ℂ)` belongs to `C^{m,α}(𝕋)`. -/
private lemma isCircleCkHolder_norm_of_ne_zero {m : ℕ} {α : ℝ} (hα1 : α ≤ 1)
    {g : ℂ → ℂ} (hg : Fourier.IsCircleCkHolder m α g) (hne : ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ ≠ 0) :
    Fourier.IsCircleCkHolder m α (fun ζ ↦ (‖g ζ‖ : ℂ)) := by
  induction m with
  | zero =>
    obtain ⟨Cg, hCg0, hCg⟩ := hg.2
    have hgc : Continuous (fun θ : ℝ ↦ g (Complex.exp (Complex.I * (θ : ℂ)))) :=
      contDiff_zero.mp hg.1
    refine ⟨contDiff_zero.mpr (Complex.continuous_ofReal.comp hgc.norm),
      Cg, hCg0, fun ζ hζ η hη ↦ ?_⟩
    simp only [Function.iterate_zero, id_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact (abs_norm_sub_norm_le _ _).trans (by simpa using hCg ζ hζ η hη)
  | succ m ih =>
    have hg_m : Fourier.IsCircleCkHolder m α g :=
      isCircleCkHolder_mono_order hα1 (Nat.le_succ m) hg
    have hn_m : Fourier.IsCircleCkHolder m α (fun ζ ↦ (‖g ζ‖ : ℂ)) := ih hg_m
    have hinv_n : Fourier.IsCircleCkHolder m α (fun ζ ↦ ((‖g ζ‖ : ℂ))⁻¹) :=
      isCircleCkHolder_inv hα1 hn_m fun ζ hζ ↦
        Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (hne ζ hζ)).ne'
    have hsq_eq : ∀ θ : ℝ, ‖g (Complex.exp (Complex.I * (θ : ℂ)))‖ =
        Real.sqrt ((g (Complex.exp (Complex.I * (θ : ℂ))) *
          starRingEnd ℂ (g (Complex.exp (Complex.I * (θ : ℂ))))).re) := fun θ ↦ by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
        Real.sqrt_sq (norm_nonneg _)]
    have hg1 : ContDiff ℝ 1 (fun θ : ℝ ↦ g (Complex.exp (Complex.I * (θ : ℂ)))) :=
      hg.1.of_le (Nat.cast_le.mpr (Nat.succ_le_succ (Nat.zero_le m)))
    have hn1 : ContDiff ℝ 1 (fun θ : ℝ ↦ (‖g (Complex.exp (Complex.I * (θ : ℂ)))‖ : ℂ)) := by
      have hre_cd : ContDiff ℝ 1 (fun θ : ℝ ↦
          (g (Complex.exp (Complex.I * (θ : ℂ))) *
            starRingEnd ℂ (g (Complex.exp (Complex.I * (θ : ℂ))))).re) :=
        Complex.reCLM.contDiff.comp (hg1.mul (Complex.conjCLE.contDiff.comp hg1))
      have hpos : ∀ θ : ℝ,
          (g (Complex.exp (Complex.I * (θ : ℂ))) *
            starRingEnd ℂ (g (Complex.exp (Complex.I * (θ : ℂ))))).re ≠ 0 := fun θ ↦ by
        rw [Complex.mul_conj, Complex.ofReal_re]
        exact (Complex.normSq_pos.mpr (hne _ (exp_I_mul_mem_sphere_kwi θ))).ne'
      have hsqrt_cd := Complex.ofRealCLM.contDiff.comp (hre_cd.sqrt hpos)
      have hfun_eq : (fun θ : ℝ ↦ (‖g (Complex.exp (Complex.I * (θ : ℂ)))‖ : ℂ)) =
          (Complex.ofRealCLM ∘ fun θ : ℝ ↦ Real.sqrt
            ((g (Complex.exp (Complex.I * (θ : ℂ))) *
              starRingEnd ℂ (g (Complex.exp (Complex.I * (θ : ℂ))))).re)) :=
        funext fun θ ↦ by simp [hsq_eq θ]
      rwa [hfun_eq]
    refine isCircleCkHolder_succ_of_angularDeriv hn1 ?_
    have hnum_holder : Fourier.IsCircleCkHolder m α
        (Fourier.circleAngularDeriv (fun ζ ↦ g ζ * starRingEnd ℂ (g ζ))) :=
      (Fourier.IsCircleCkHolder.mul hα1 hg hg.conj).deriv_angular
    have hprod_holder : Fourier.IsCircleCkHolder m α
        (fun ζ ↦ (2 : ℂ)⁻¹ *
          (Fourier.circleAngularDeriv (fun w ↦ g w * starRingEnd ℂ (g w)) ζ *
            ((‖g ζ‖ : ℂ))⁻¹)) :=
      Fourier.IsCircleCkHolder.smul (2 : ℂ)⁻¹
        (Fourier.IsCircleCkHolder.mul hα1 hnum_holder hinv_n)
    refine isCircleCkHolder_congr_exp_I hprod_holder fun θ ↦ ?_
    rw [Fourier.circleAngularDeriv_exp_I, Fourier.circleAngularDeriv_exp_I]
    let u : ℝ → ℂ := fun t ↦ (‖g (Complex.exp (Complex.I * (t : ℂ)))‖ : ℂ)
    have hu_d : DifferentiableAt ℝ u θ := hn1.differentiable one_ne_zero θ
    have hsq_fun : (fun t : ℝ ↦ g (Complex.exp (Complex.I * (t : ℂ))) *
        starRingEnd ℂ (g (Complex.exp (Complex.I * (t : ℂ))))) = fun t ↦ u t * u t := by
      ext t
      simp only [u, Complex.mul_conj]
      rw [Complex.normSq_eq_norm_sq]
      push_cast; ring
    have hmul_d : HasDerivAt (fun t : ℝ ↦ u t * u t) (deriv u θ * u θ + u θ * deriv u θ) θ :=
      hu_d.hasDerivAt.mul hu_d.hasDerivAt
    rw [hsq_fun, hmul_d.deriv]
    have hne_u : u θ ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (hne _ (exp_I_mul_mem_sphere_kwi θ))).ne'
    dsimp [u] at hne_u ⊢
    field_simp [hne_u]; ring

/-- If `U ∈ C^{m,α}(𝕋)` (`m ≥ 1`, `α ≤ 1`) takes unit-modulus values on `𝕋` and `v : ℂ → ℝ` is
continuous on `𝕋` with `exp (I * v ζ) = U ζ`, then `ζ ↦ (v ζ : ℂ)` is in `C^{m,α}(𝕋)`. -/
private lemma isCircleCkHolder_real_arg_of_unit {m : ℕ} {α : ℝ} (hm : 1 ≤ m) (hα1 : α ≤ 1)
    {U : ℂ → ℂ} {v : ℂ → ℝ}
    (hU : Fourier.IsCircleCkHolder m α U)
    (hU_norm : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖U ζ‖ = 1)
    (hv_cont : ContinuousOn v (sphere (0 : ℂ) 1))
    (hv_exp : ∀ ζ ∈ sphere (0 : ℂ) 1, Complex.exp (Complex.I * (v ζ : ℂ)) = U ζ) :
    Fourier.IsCircleCkHolder m α (fun ζ ↦ (v ζ : ℂ)) := by
  -- Show `HasDerivAt (fun t ↦ (v (exp (I * t)) : ℂ)) (-I * deriv (U ∘ exp(I·)) θ / U(e^{iθ})) θ`!
  have hU_ne : ∀ ζ ∈ sphere (0 : ℂ) 1, U ζ ≠ 0 := fun ζ hζ ↦
    norm_pos_iff.mp (by rw [hU_norm ζ hζ]; exact one_pos)
  have hU1 : ContDiff ℝ 1 (fun θ : ℝ ↦ U (Complex.exp (Complex.I * (θ : ℂ)))) :=
    hU.1.of_le (Nat.cast_le.mpr hm)
  have hv_hasDeriv : ∀ θ : ℝ,
      HasDerivAt (fun t : ℝ ↦ (v (Complex.exp (Complex.I * (t : ℂ))) : ℂ))
        ((-Complex.I) * Fourier.circleAngularDeriv U (Complex.exp (Complex.I * (θ : ℂ))) *
          (U (Complex.exp (Complex.I * (θ : ℂ))))⁻¹) θ := by
    intro θ₀
    set ζ₀ := Complex.exp (Complex.I * (θ₀ : ℂ))
    have hζ₀ : ζ₀ ∈ sphere (0 : ℂ) 1 := exp_I_mul_mem_sphere_kwi θ₀
    have hU₀_ne : U ζ₀ ≠ 0 := hU_ne ζ₀ hζ₀
    -- Near `θ₀`, `‖U(e^{it}) / U(e^{iθ₀}) - 1‖ < 1/2` and `|v(e^{it}) - v(e^{iθ₀})| < 1`!
    have hU_cont : Continuous (fun t : ℝ ↦ U (Complex.exp (Complex.I * (t : ℂ)))) := hU1.continuous
    have hv_t_cont : Continuous (fun t : ℝ ↦ v (Complex.exp (Complex.I * (t : ℂ)))) :=
      hv_cont.comp_continuous continuous_exp_I_mul_kwi exp_I_mul_mem_sphere_kwi
    have hev_U : ∀ᶠ t : ℝ in nhds θ₀,
        ‖U (Complex.exp (Complex.I * (t : ℂ))) / U ζ₀ - 1‖ < 1 / 2 := by
      have ht : Tendsto (fun t : ℝ ↦ ‖U (Complex.exp (Complex.I * (t : ℂ))) / U ζ₀ - 1‖)
          (nhds θ₀) (nhds 0) := by
        have h1 : Tendsto (fun t : ℝ ↦ U (Complex.exp (Complex.I * (t : ℂ))) / U ζ₀ - 1)
            (nhds θ₀) (nhds (U ζ₀ / U ζ₀ - 1)) :=
          ((hU_cont.tendsto θ₀).div_const (U ζ₀)).sub tendsto_const_nhds
        rw [div_self hU₀_ne, sub_self] at h1
        simpa using h1.norm
      exact (tendsto_order.mp ht).2 (1 / 2) (by norm_num)
    have hev_v : ∀ᶠ t : ℝ in nhds θ₀,
        |v (Complex.exp (Complex.I * (t : ℂ))) - v ζ₀| < 1 := by
      have ht : Tendsto (fun t : ℝ ↦ |v (Complex.exp (Complex.I * (t : ℂ))) - v ζ₀|)
          (nhds θ₀) (nhds 0) := by
        have h1 : Tendsto (fun t : ℝ ↦ v (Complex.exp (Complex.I * (t : ℂ))) - v ζ₀)
            (nhds θ₀) (nhds (v ζ₀ - v ζ₀)) :=
          (hv_t_cont.tendsto θ₀).sub tendsto_const_nhds
        rw [sub_self] at h1
        simpa using h1.abs
      exact (tendsto_order.mp ht).2 1 one_pos
    have hev_eq : (fun t : ℝ ↦ (v (Complex.exp (Complex.I * (t : ℂ))) : ℂ)) =ᶠ[nhds θ₀]
        fun t : ℝ ↦ (v ζ₀ : ℂ) +
          (-Complex.I) * Complex.log (U (Complex.exp (Complex.I * (t : ℂ))) / U ζ₀) := by
      filter_upwards [hev_U, hev_v] with t htU htv
      set ζ := Complex.exp (Complex.I * (t : ℂ))
      have hζ : ζ ∈ sphere (0 : ℂ) 1 := exp_I_mul_mem_sphere_kwi t
      have hdiv_norm : ‖U ζ / U ζ₀‖ = 1 := by
        rw [norm_div, hU_norm ζ hζ, hU_norm ζ₀ hζ₀, div_one]
      have hdiv_ne : U ζ / U ζ₀ ≠ 0 := norm_pos_iff.mp (by rw [hdiv_norm]; exact one_pos)
      have hre0 : (Complex.log (U ζ / U ζ₀)).re = 0 := by
        rw [Complex.log_re, hdiv_norm, Real.log_one]
      have hlog_im : (-Complex.I) * Complex.log (U ζ / U ζ₀) =
          ((Complex.log (U ζ / U ζ₀)).im : ℂ) := by
        apply Complex.ext <;> simp [hre0]
      have hlog_exp : Complex.I * ((Complex.log (U ζ / U ζ₀)).im : ℂ) =
          Complex.log (U ζ / U ζ₀) := by
        apply Complex.ext <;> simp [hre0]
      have hexp1 : Complex.exp (Complex.I *
          ((v ζ - v ζ₀ - (Complex.log (U ζ / U ζ₀)).im : ℝ) : ℂ)) = 1 := by
        rw [show Complex.I * ((v ζ - v ζ₀ - (Complex.log (U ζ / U ζ₀)).im : ℝ) : ℂ) =
          (Complex.I * (v ζ : ℂ) - Complex.I * (v ζ₀ : ℂ)) -
            Complex.I * ((Complex.log (U ζ / U ζ₀)).im : ℂ) by push_cast; ring,
          Complex.exp_sub, Complex.exp_sub, hv_exp ζ hζ, hv_exp ζ₀ hζ₀, hlog_exp,
          Complex.exp_log hdiv_ne, div_self hdiv_ne]
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
      have hk_eq : v ζ - v ζ₀ - (Complex.log (U ζ / U ζ₀)).im = k * (2 * Real.pi) :=
        Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero (by rw [hk]; push_cast; ring))
      have hlog_le1 : |(Complex.log (U ζ / U ζ₀)).im| ≤ 1 := by
        have := (Complex.abs_im_le_norm _).trans (norm_log_le_two_mul_norm_sub_one htU.le).2
        linarith
      have hk0 : k = 0 := by
        by_contra hnz
        have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hnz
        have h2 := abs_sub (v ζ - v ζ₀) (Complex.log (U ζ / U ζ₀)).im
        rw [hk_eq, abs_mul, abs_of_pos Real.two_pi_pos] at h2
        nlinarith [Real.pi_gt_three]
      rw [hk0, Int.cast_zero, zero_mul] at hk_eq
      rw [hlog_im, ← Complex.ofReal_add]
      congr 1; linarith
    -- Differentiate `(v ζ₀ : ℂ) + (-I) * log (U(e^{it}) / U ζ₀)` at `θ₀`!
    have hd_U : HasDerivAt (fun t : ℝ ↦ U (Complex.exp (Complex.I * (t : ℂ))))
        (Fourier.circleAngularDeriv U ζ₀) θ₀ := by
      rw [Fourier.circleAngularDeriv_exp_I]
      exact (hU1.differentiable one_ne_zero θ₀).hasDerivAt
    have hd_div : HasDerivAt (fun t : ℝ ↦ U (Complex.exp (Complex.I * (t : ℂ))) / U ζ₀)
        (Fourier.circleAngularDeriv U ζ₀ / U ζ₀) θ₀ := hd_U.div_const (U ζ₀)
    have hslit : U ζ₀ / U ζ₀ ∈ Complex.slitPlane := by
      rw [div_self hU₀_ne]; exact Complex.mem_slitPlane_iff.mpr (Or.inl one_pos)
    have hd_log :
        HasDerivAt (fun t : ℝ ↦ Complex.log (U (Complex.exp (Complex.I * (t : ℂ))) / U ζ₀))
        ((U ζ₀ / U ζ₀)⁻¹ * (Fourier.circleAngularDeriv U ζ₀ / U ζ₀)) θ₀ := by
      have hc := (Complex.hasDerivAt_log hslit).scomp θ₀ hd_div
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using hc
    have hd_rhs := (hd_log.const_mul (-Complex.I)).const_add (v ζ₀ : ℂ)
    rw [div_self hU₀_ne, inv_one, one_mul, div_eq_mul_inv, ← mul_assoc] at hd_rhs
    exact hd_rhs.congr_of_eventuallyEq hev_eq
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hv1 : ContDiff ℝ 1 (fun θ : ℝ ↦ (v (Complex.exp (Complex.I * (θ : ℂ))) : ℂ)) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun θ ↦ (hv_hasDeriv θ).differentiableAt, ?_⟩
    rw [funext fun θ ↦ (hv_hasDeriv θ).deriv]
    have hd_cont : Continuous (fun θ : ℝ ↦
        Fourier.circleAngularDeriv U (Complex.exp (Complex.I * (θ : ℂ)))) :=
      hU.deriv_angular.continuous_iterate (Nat.zero_le m')
    exact (continuous_const.mul hd_cont).mul
      ((hU1.continuous).inv₀ fun θ ↦ hU_ne _ (exp_I_mul_mem_sphere_kwi θ))
  refine isCircleCkHolder_succ_of_angularDeriv hv1 ?_
  have hU_m' : Fourier.IsCircleCkHolder m' α U :=
    isCircleCkHolder_mono_order hα1 (Nat.le_succ m') hU
  have hprod : Fourier.IsCircleCkHolder m' α
      (fun ζ ↦ (-Complex.I) * (Fourier.circleAngularDeriv U ζ * (U ζ)⁻¹)) :=
    Fourier.IsCircleCkHolder.smul (-Complex.I)
      (Fourier.IsCircleCkHolder.mul hα1 hU.deriv_angular (isCircleCkHolder_inv hα1 hU_m' hU_ne))
  refine isCircleCkHolder_congr_exp_I hprod fun θ ↦ ?_
  rw [Fourier.circleAngularDeriv_exp_I, (hv_hasDeriv θ).deriv, mul_assoc]

/-! ### Section 2: Boundary correspondence $C^m$ regularity and composition -/

/-- By the real $C^m$ inverse function theorem along the regular curve `γ`, if `γ` is `C^m` with
`deriv γ ≠ 0`, `θ ↦ f (exp (I * θ))` is `C^m`, `s : ℝ → ℝ` is continuous, and
`γ (s θ) = f (exp (I * θ))`, then `s` is `C^m` on `ℝ`! -/
private lemma contDiff_boundary_lift {m : ℕ} (hm : 1 ≤ m) {γ : ℝ → ℂ} {f : ℂ → ℂ} {s : ℝ → ℝ}
    (hγ : ContDiff ℝ m γ) (hreg : ∀ t : ℝ, deriv γ t ≠ 0)
    (hf : ContDiff ℝ m (fun θ : ℝ ↦ f (Complex.exp (Complex.I * (θ : ℂ)))))
    (hs_cont : Continuous s)
    (hs_γ : ∀ θ : ℝ, f (Complex.exp (Complex.I * (θ : ℂ))) = γ (s θ)) :
    ContDiff ℝ m s := by
  rw [contDiff_iff_contDiffAt]
  intro θ₀
  set t₀ := s θ₀
  let φ : ℝ → ℝ := fun t ↦ ((deriv γ t₀)⁻¹ * (γ t - γ t₀)).re
  have hφ_cd : ContDiff ℝ m φ :=
    Complex.reCLM.contDiff.comp (contDiff_const.mul (hγ.sub contDiff_const))
  have hγ_d : HasDerivAt γ (deriv γ t₀) t₀ :=
    ((hγ.of_le (Nat.cast_le.mpr hm)).differentiable one_ne_zero t₀).hasDerivAt
  have hφ_d : HasDerivAt φ 1 t₀ := by
    have h1 : HasDerivAt (fun t ↦ (deriv γ t₀)⁻¹ * (γ t - γ t₀))
        ((deriv γ t₀)⁻¹ * deriv γ t₀) t₀ :=
      (hγ_d.sub_const (γ t₀)).const_mul (deriv γ t₀)⁻¹
    rw [inv_mul_cancel₀ (hreg t₀)] at h1
    have h2 : HasDerivAt (fun t ↦ ((deriv γ t₀)⁻¹ * (γ t - γ t₀)).re) (1 : ℂ).re t₀ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ h1
    simpa only [Complex.one_re] using h2
  have hφ_fderiv :
      HasFDerivAt φ ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) t₀ := by
    have h1 : HasFDerivAt φ (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) t₀ := hφ_d.hasFDerivAt
    have heq : ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) =
        ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) := by
      ext; simp
    rwa [heq] at h1
  have hm_ne : ((m : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hφ_at : ContDiffAt ℝ m φ t₀ := hφ_cd.contDiffAt
  let ψ : ℝ → ℝ := hφ_at.localInverse hφ_fderiv hm_ne
  have hψ_cd : ContDiffAt ℝ m ψ (φ t₀) := hφ_at.to_localInverse hφ_fderiv hm_ne
  have hleft_ev : ∀ᶠ t : ℝ in nhds t₀, ψ (φ t) = t :=
    (hφ_at.hasStrictFDerivAt hφ_fderiv hm_ne).eventually_left_inverse
  have hs_ev : ∀ᶠ θ : ℝ in nhds θ₀,
      ψ (((deriv γ t₀)⁻¹ * (f (Complex.exp (Complex.I * (θ : ℂ))) - γ t₀)).re) = s θ := by
    filter_upwards [(hs_cont.continuousAt (x := θ₀)).eventually hleft_ev] with θ hθ
    simpa [φ, hs_γ θ] using hθ
  have hinner_cd : ContDiff ℝ m
      (fun θ : ℝ ↦ ((deriv γ t₀)⁻¹ * (f (Complex.exp (Complex.I * (θ : ℂ))) - γ t₀)).re) :=
    Complex.reCLM.contDiff.comp (contDiff_const.mul (hf.sub contDiff_const))
  have harg0 :
      ((deriv γ t₀)⁻¹ * (f (Complex.exp (Complex.I * (θ₀ : ℂ))) - γ t₀)).re = φ t₀ := by
    simp [φ, hs_γ θ₀, t₀]
  have hcomp_at : ContDiffAt ℝ m
      (fun θ : ℝ ↦ ψ (((deriv γ t₀)⁻¹ * (f (Complex.exp (Complex.I * (θ : ℂ))) - γ t₀)).re))
      θ₀ :=
    (harg0 ▸ hψ_cd).comp θ₀ hinner_cd.contDiffAt
  exact hcomp_at.congr_of_eventuallyEq (hs_ev.mono fun _ h ↦ h.symm)

/-- Precomposing a `2π`-periodic `C^{m,α}` curve `g : ℝ → ℂ` with a `C^{m,α}` boundary lift
`s : ℝ → ℝ` (`s(θ + 2π) = s θ + ε * 2π`) produces a `C^{m,α}(𝕋)` circle function. -/
private lemma isCircleCkHolder_comp_lift {m : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {g : ℝ → ℂ} {s : ℝ → ℝ} {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1)
    (hs_per : ∀ θ : ℝ, s (θ + 2 * Real.pi) = s θ + ε * (2 * Real.pi))
    (hs_lip : ∃ Cs > 0, ∀ θ₁ θ₂ : ℝ, |s θ₁ - s θ₂| ≤ Cs * |θ₁ - θ₂|)
    (hg_per : Function.Periodic g (2 * Real.pi))
    (hg_cd : ContDiff ℝ m g)
    (hg_hol : ∃ Hg ≥ 0, ∀ t₁ t₂ : ℝ,
      ‖iteratedDeriv m g t₁ - iteratedDeriv m g t₂‖ ≤ Hg * |t₁ - t₂| ^ α)
    (hs_cd : ContDiff ℝ m s)
    (hs'_hol : m = 0 ∨
      Fourier.IsCircleCkHolder (m - 1) α
        (fun ζ ↦ ((_root_.deriv s (Complex.arg ζ) : ℝ) : ℂ))) :
    Fourier.IsCircleCkHolder m α (fun ζ ↦ g (s (Complex.arg ζ))) := by
  have hs_shift_int : ∀ (θ : ℝ) (k : ℤ),
      s (θ + k * (2 * Real.pi)) = s θ + (k : ℝ) * ε * (2 * Real.pi) := by
    intro θ k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      push_cast at ih ⊢
      rw [show θ + ((n : ℝ) + 1) * (2 * Real.pi) = (θ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi
        by ring, hs_per, ih]; ring
    | pred n ih =>
      push_cast at ih ⊢
      have h1 := hs_per (θ + (-(n : ℝ) - 1) * (2 * Real.pi))
      rw [show θ + (-(n : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi =
        θ + (-(n : ℝ)) * (2 * Real.pi) by ring] at h1
      rw [ih] at h1; linarith
  have hgs_eq : ∀ (g' : ℝ → ℂ), Function.Periodic g' (2 * Real.pi) → ∀ θ : ℝ,
      g' (s (Complex.arg (Complex.exp (Complex.I * (θ : ℂ))))) = g' (s θ) := by
    intro g' hg'_per θ
    set ζ := Complex.exp (Complex.I * (θ : ℂ))
    have harg : Complex.exp (Complex.I * (Complex.arg ζ : ℂ)) = ζ :=
      exp_I_mul_arg_eq_kwi (exp_I_mul_mem_sphere_kwi θ)
    have hsub : Complex.exp (Complex.I * ((Complex.arg ζ - θ : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * ((Complex.arg ζ - θ : ℝ) : ℂ) =
        Complex.I * (Complex.arg ζ : ℂ) - Complex.I * (θ : ℂ) by push_cast; ring,
        Complex.exp_sub, harg, div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hsub
    have hdiff : Complex.arg ζ = θ + k * (2 * Real.pi) := by
      have hk' : Complex.I * ((Complex.arg ζ - θ : ℝ) : ℂ) =
          Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by rw [hk]; push_cast; ring
      have := Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hk')
      linarith
    rw [hdiff, hs_shift_int]
    rcases hε with rfl | rfl
    · simpa [mul_comm] using hg'_per.int_mul k (s θ)
    · simpa [mul_comm, mul_neg, neg_mul] using hg'_per.int_mul (-k) (s θ)
  induction m generalizing g with
  | zero =>
    obtain ⟨Cs, hCs_pos, hCs⟩ := hs_lip
    obtain ⟨Hg, hHg0, hHg⟩ := hg_hol
    have hcd0 : ContDiff ℝ 0 (fun θ : ℝ ↦ g (s θ)) :=
      contDiff_zero.mpr ((contDiff_zero.mp hg_cd).comp (contDiff_zero.mp hs_cd))
    have hcd0' : ContDiff ℝ 0
        (fun θ : ℝ ↦ g (s (Complex.arg (Complex.exp (Complex.I * (θ : ℂ)))))) := by
      rwa [funext (hgs_eq g hg_per)]
    refine ⟨hcd0', Hg * Cs ^ α * (Real.pi / 2) ^ α, by positivity, fun ζ hζ η hη ↦ ?_⟩
    obtain ⟨θ₁, rfl⟩ := exists_exp_I_eq_kwi hζ
    obtain ⟨θ₂, rfl⟩ := exists_exp_I_eq_kwi hη
    let k : ℤ := ⌊(θ₁ - θ₂) / (2 * Real.pi) + 1 / 2⌋
    set θ₂' := θ₂ + k * (2 * Real.pi)
    have hθ_pi : |θ₁ - θ₂'| ≤ Real.pi := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h2 : ((k : ℝ) - 1 / 2) * (2 * Real.pi) ≤ θ₁ - θ₂ := by
          have := mul_le_mul_of_nonneg_right
            (show (k : ℝ) - 1 / 2 ≤ (θ₁ - θ₂) / (2 * Real.pi) by
              linarith [Int.floor_le ((θ₁ - θ₂) / (2 * Real.pi) + 1 / 2)])
            Real.two_pi_pos.le
          rwa [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at this
        dsimp [θ₂']; linarith
      · have h2 : θ₁ - θ₂ ≤ ((k : ℝ) + 1 / 2) * (2 * Real.pi) := by
          have := mul_le_mul_of_nonneg_right
            (show (θ₁ - θ₂) / (2 * Real.pi) ≤ (k : ℝ) + 1 / 2 by
              linarith [Int.lt_floor_add_one ((θ₁ - θ₂) / (2 * Real.pi) + 1 / 2)])
            Real.two_pi_pos.le
          rwa [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at this
        dsimp [θ₂']; linarith
    have hexp2 : Complex.exp (Complex.I * (θ₂ : ℂ)) = Complex.exp (Complex.I * (θ₂' : ℂ)) := by
      dsimp [θ₂']
      rw [Complex.ofReal_add, mul_add, Complex.exp_add,
        show Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I k, mul_one]
    simp only [Function.iterate_zero, id_eq]
    rw [hexp2, hgs_eq g hg_per θ₁, hgs_eq g hg_per θ₂']
    have hθ_dist : |θ₁ - θ₂'| ≤ (Real.pi / 2) *
        ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂' : ℂ))‖ := by
      have hfac : Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂' : ℂ)) =
          Complex.exp (Complex.I * (θ₂' : ℂ)) *
            (Complex.exp (Complex.I * ((θ₁ - θ₂' : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
      have h1 : (2 / Real.pi) * |θ₁ - θ₂'| ≤
          ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂' : ℂ))‖ := by
        rw [hfac, norm_mul, norm_exp_I_mul_kwi, one_mul]
        exact two_div_pi_mul_abs_le_norm_exp_sub_one hθ_pi
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ Real.pi / 2 by positivity)
      rwa [← mul_assoc, show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp [Real.pi_pos.ne'],
        one_mul] at h2
    calc ‖g (s θ₁) - g (s θ₂')‖
        = ‖iteratedDeriv 0 g (s θ₁) - iteratedDeriv 0 g (s θ₂')‖ := by simp
      _ ≤ Hg * |s θ₁ - s θ₂'| ^ α := hHg (s θ₁) (s θ₂')
      _ ≤ Hg * (Cs * |θ₁ - θ₂'|) ^ α := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) (hCs θ₁ θ₂') hα0.le) hHg0
      _ ≤ Hg * (Cs * ((Real.pi / 2) *
            ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂' : ℂ))‖)) ^ α :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity)
              (mul_le_mul_of_nonneg_left hθ_dist hCs_pos.le) hα0.le) hHg0
      _ = Hg * Cs ^ α * (Real.pi / 2) ^ α *
          ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂' : ℂ))‖ ^ α := by
          rw [Real.mul_rpow hCs_pos.le (by positivity),
            Real.mul_rpow (by positivity) (norm_nonneg _)]; ring
  | succ m ih =>
    have hs'_m : Fourier.IsCircleCkHolder m α
        (fun ζ ↦ ((_root_.deriv s (Complex.arg ζ) : ℝ) : ℂ)) :=
      hs'_hol.resolve_left (Nat.succ_ne_zero m)
    have hg'_per : Function.Periodic (deriv g) (2 * Real.pi) := fun x ↦ by
      have hfun : (fun u ↦ g (u + 2 * Real.pi)) = g := funext hg_per
      simpa [hfun] using (deriv_comp_add_const g (2 * Real.pi) x).symm
    have hg'_cd : ContDiff ℝ m (deriv g) := by
      have h1 : ContDiff ℝ ((m : WithTop ℕ∞) + 1) g := by simpa using hg_cd
      exact (contDiff_succ_iff_deriv.mp h1).2.2
    have hg'_hol : ∃ Hg ≥ 0, ∀ t₁ t₂ : ℝ,
        ‖iteratedDeriv m (deriv g) t₁ - iteratedDeriv m (deriv g) t₂‖ ≤ Hg * |t₁ - t₂| ^ α := by
      obtain ⟨Hg, hHg0, hHg⟩ := hg_hol
      exact ⟨Hg, hHg0, fun t₁ t₂ ↦ by simpa only [← iteratedDeriv_succ'] using hHg t₁ t₂⟩
    have hs_cd_m : ContDiff ℝ m s := hs_cd.of_le (Nat.cast_le.mpr (Nat.le_succ m))
    have hs'_hol_prev : m = 0 ∨
        Fourier.IsCircleCkHolder (m - 1) α
          (fun ζ ↦ ((_root_.deriv s (Complex.arg ζ) : ℝ) : ℂ)) := by
      rcases eq_or_ne m 0 with rfl | hm0
      · exact Or.inl rfl
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        exact Or.inr (isCircleCkHolder_mono_order hα1 (Nat.le_succ k) hs'_m)
    have hg'_comp : Fourier.IsCircleCkHolder m α (fun ζ ↦ deriv g (s (Complex.arg ζ))) :=
      ih hg'_per hg'_cd hg'_hol hs_cd_m hs'_hol_prev
    have hcd1 :
        ContDiff ℝ 1 (fun θ : ℝ ↦ g (s (Complex.arg (Complex.exp (Complex.I * (θ : ℂ)))))) := by
      rw [funext (hgs_eq g hg_per)]
      exact (hg_cd.of_le (Nat.cast_le.mpr (Nat.succ_le_succ (Nat.zero_le m)))).comp
        (hs_cd.of_le (Nat.cast_le.mpr (Nat.succ_le_succ (Nat.zero_le m))))
    refine isCircleCkHolder_succ_of_angularDeriv hcd1 ?_
    have hprod : Fourier.IsCircleCkHolder m α
        (fun ζ ↦ deriv g (s (Complex.arg ζ)) * ((_root_.deriv s (Complex.arg ζ) : ℝ) : ℂ)) :=
      Fourier.IsCircleCkHolder.mul hα1 hg'_comp hs'_m
    have hs'_per : Function.Periodic (_root_.deriv s) (2 * Real.pi) := fun θ ↦ by
      have hfun : (fun u ↦ s (u + 2 * Real.pi)) = fun u ↦ s u + ε * (2 * Real.pi) := funext hs_per
      have h1 := (deriv_comp_add_const s (2 * Real.pi) θ).symm
      rwa [hfun, deriv_add_const] at h1
    have hs'_arg_eq : ∀ θ : ℝ,
        _root_.deriv s (Complex.arg (Complex.exp (Complex.I * (θ : ℂ)))) =
          _root_.deriv s θ := by
      intro θ
      set ζ := Complex.exp (Complex.I * (θ : ℂ))
      have harg : Complex.exp (Complex.I * (Complex.arg ζ : ℂ)) = ζ :=
        exp_I_mul_arg_eq_kwi (exp_I_mul_mem_sphere_kwi θ)
      have hsub : Complex.exp (Complex.I * ((Complex.arg ζ - θ : ℝ) : ℂ)) = 1 := by
        rw [show Complex.I * ((Complex.arg ζ - θ : ℝ) : ℂ) =
          Complex.I * (Complex.arg ζ : ℂ) - Complex.I * (θ : ℂ) by push_cast; ring,
          Complex.exp_sub, harg, div_self (Complex.exp_ne_zero _)]
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hsub
      have hdiff : Complex.arg ζ = θ + k * (2 * Real.pi) := by
        have hk' : Complex.I * ((Complex.arg ζ - θ : ℝ) : ℂ) =
            Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by rw [hk]; push_cast; ring
        have := Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hk')
        linarith
      rw [hdiff]; simpa [mul_comm] using hs'_per.int_mul k θ
    refine isCircleCkHolder_congr_exp_I hprod fun θ ↦ ?_
    rw [Fourier.circleAngularDeriv_exp_I, funext (hgs_eq g hg_per),
      hgs_eq (deriv g) hg'_per θ, hs'_arg_eq θ]
    have hg_d : HasDerivAt g (deriv g (s θ)) (s θ) :=
      ((hg_cd.of_le (Nat.cast_le.mpr (Nat.succ_le_succ (Nat.zero_le m)))).differentiable
        one_ne_zero (s θ)).hasDerivAt
    have hs_d : HasDerivAt s (_root_.deriv s θ) θ :=
      ((hs_cd.of_le (Nat.cast_le.mpr (Nat.succ_le_succ (Nat.zero_le m)))).differentiable
        one_ne_zero θ).hasDerivAt
    have hc := hg_d.scomp θ hs_d
    have hc' : HasDerivAt (fun t ↦ g (s t)) (((_root_.deriv s θ : ℝ) : ℂ) * deriv g (s θ)) θ := by
      simpa [Function.comp_def, Complex.real_smul] using hc
    rw [hc'.deriv, mul_comm]

/-! ### Section 3: Continuous extension of higher derivatives of `exp ∘ L` -/

/-- If `L` is holomorphic on `ball 0 1` and `iteratedDeriv j L` extends continuously to
`closedBall 0 1` for every `0 ≤ j ≤ m`, then `iteratedDeriv j (fun z ↦ exp (L z))` extends
continuously to `closedBall 0 1` for every `0 ≤ j ≤ m`. -/
private lemma exists_continuousOn_iteratedDeriv_cexp {m : ℕ} {L : ℂ → ℂ}
    (hLd : DifferentiableOn ℂ L (ball (0 : ℂ) 1))
    (hL_ext : ∀ j ≤ m, ∃ Gj : ℂ → ℂ, ContinuousOn Gj (closedBall (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, Gj z = iteratedDeriv j L z) :
    ∀ j ≤ m, ∃ Hj : ℂ → ℂ, ContinuousOn Hj (closedBall (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, Hj z = iteratedDeriv j (fun w ↦ Complex.exp (L w)) z := by
  have hL_ana : AnalyticOnNhd ℂ L (ball (0 : ℂ) 1) := hLd.analyticOnNhd isOpen_ball
  have hexp_ana : AnalyticOnNhd ℂ (fun w ↦ Complex.exp (L w)) (ball (0 : ℂ) 1) :=
    (Complex.differentiable_exp.comp_differentiableOn hLd).analyticOnNhd isOpen_ball
  intro j hj
  induction j using Nat.strongRecOn with
  | ind j ih =>
    cases j with
    | zero =>
      obtain ⟨G0, hG0c, hG0eq⟩ := hL_ext 0 (Nat.zero_le m)
      refine ⟨fun z ↦ Complex.exp (G0 z), Complex.continuous_exp.comp_continuousOn hG0c,
        fun z hz ↦ ?_⟩
      simp [hG0eq z hz]
    | succ r =>
      have hr_lt : ∀ i ≤ r, i < r + 1 := fun i hi ↦ Nat.lt_succ_of_le hi
      have hH_prev : ∀ i ≤ r, ∃ Hi : ℂ → ℂ, ContinuousOn Hi (closedBall (0 : ℂ) 1) ∧
          ∀ z ∈ ball (0 : ℂ) 1, Hi z = iteratedDeriv i (fun w ↦ Complex.exp (L w)) z :=
        fun i hi ↦ ih i (hr_lt i hi) (by omega)
      have hG_next : ∀ i ≤ r, ∃ Ki : ℂ → ℂ, ContinuousOn Ki (closedBall (0 : ℂ) 1) ∧
          ∀ z ∈ ball (0 : ℂ) 1, Ki z = iteratedDeriv i (deriv L) z := fun i hi ↦ by
        obtain ⟨G, hGc, hGeq⟩ := hL_ext (i + 1) (by omega)
        exact ⟨G, hGc, fun z hz ↦ by rw [hGeq z hz, iteratedDeriv_succ']⟩
      choose H hHc hHeq using fun (i : Fin (r + 1)) ↦ hH_prev i.1 (Nat.lt_succ_iff.mp i.2)
      choose K hKc hKeq using fun (i : Fin (r + 1)) ↦ hG_next (r - i.1) (Nat.sub_le r i.1)
      let Hr1 : ℂ → ℂ := fun z ↦
        ∑ i : Fin (r + 1), (r.choose i.1 : ℂ) * H i z * K i z
      have hHr1_c : ContinuousOn Hr1 (closedBall (0 : ℂ) 1) := by
        dsimp [Hr1]
        have hsum : ∀ (S : Finset (Fin (r + 1))),
            ContinuousOn (fun z ↦ ∑ i ∈ S, (r.choose i.1 : ℂ) * H i z * K i z)
              (closedBall (0 : ℂ) 1) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simpa using continuousOn_const
          | insert a s ha ihs =>
            simp_rw [Finset.sum_insert ha]
            exact ((continuousOn_const.mul (hHc a)).mul (hKc a)).add ihs
        exact hsum Finset.univ
      refine ⟨Hr1, hHr1_c, fun z hz ↦ ?_⟩
      rw [iteratedDeriv_succ']
      have hev_deriv : deriv (fun w ↦ Complex.exp (L w)) =ᶠ[nhds z]
          (fun w ↦ Complex.exp (L w)) * deriv L := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        exact ((hL_ana w hw).differentiableAt.hasDerivAt.cexp).deriv
      have hit_congr : iteratedDeriv r (deriv (fun w ↦ Complex.exp (L w))) z =
          iteratedDeriv r ((fun w ↦ Complex.exp (L w)) * deriv L) z :=
        Filter.EventuallyEq.iteratedDeriv_eq r hev_deriv
      rw [hit_congr]
      have hcd1 : ContDiffAt ℂ r (fun w ↦ Complex.exp (L w)) z :=
        (hexp_ana z hz).contDiffAt.of_le le_top
      have hcd2 : ContDiffAt ℂ r (deriv L) z :=
        ((hL_ana.deriv_of_isOpen isOpen_ball) z hz).contDiffAt.of_le le_top
      rw [iteratedDeriv_mul hcd1 hcd2]
      dsimp [Hr1]
      rw [← Fin.sum_univ_eq_sum_range
        (fun j ↦ (r.choose j : ℂ) * iteratedDeriv j (fun w ↦ Complex.exp (L w)) z *
          iteratedDeriv (r - j) (deriv L) z) (r + 1)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hHeq i z hz, hKeq i z hz]

/-! ### Section 4: Full Higher-Order Interior Kellogg–Warschawski Theorem -/

/-- Periodic `C^{k,α}` helper: if `γ` is `2π`-periodic `C^k` with `α`-Hölder `k`-th derivative,
then for every `j ≤ k`, `iteratedDeriv j γ` is globally `α`-Hölder on `ℝ`. -/
private lemma global_holder_iteratedDeriv_of_periodic {k : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {γ : ℝ → ℂ} (hper : Function.Periodic γ (2 * Real.pi)) (hcd : ContDiff ℝ k γ)
    (hH : ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ,
      ‖iteratedDeriv k γ s - iteratedDeriv k γ t‖ ≤ C * |s - t| ^ α)
    (j : ℕ) (hj : j ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ,
      ‖iteratedDeriv j γ s - iteratedDeriv j γ t‖ ≤ C * |s - t| ^ α := by
  rcases hj.eq_or_lt with rfl | hlt
  · exact hH
  · -- `iteratedDeriv j γ` is `2π`-periodic and `C¹`, hence bounded and globally Lipschitz.
    have hper_it : ∀ n : ℕ, Function.Periodic (iteratedDeriv n γ) (2 * Real.pi) := by
      intro n
      induction n with
      | zero => simpa using hper
      | succ n ihn =>
        intro x
        rw [iteratedDeriv_succ]
        have hfun : (fun u ↦ iteratedDeriv n γ (u + 2 * Real.pi)) = iteratedDeriv n γ := funext ihn
        simpa [hfun] using (deriv_comp_add_const (iteratedDeriv n γ) (2 * Real.pi) x).symm
    have hcd_j1 : ContDiff ℝ ((j + 1 : ℕ) : WithTop ℕ∞) γ := hcd.of_le (Nat.cast_le.mpr hlt)
    have h1 : ContDiff ℝ 1 (iteratedDeriv j γ) := by
      rw [contDiff_nat_iff_iteratedDeriv] at hcd_j1
      exact contDiff_one_iff_deriv.mpr ⟨hcd_j1.2 j (by omega), by
        rw [← iteratedDeriv_succ]; exact hcd_j1.1 (j + 1) le_rfl⟩
    have hper_d : Function.Periodic (deriv (iteratedDeriv j γ)) (2 * Real.pi) := by
      simpa [iteratedDeriv_succ] using hper_it (j + 1)
    have hbnd_ex : ∀ (g : ℝ → ℂ), Function.Periodic g (2 * Real.pi) → Continuous g →
        ∃ M ≥ 0, ∀ t : ℝ, ‖g t‖ ≤ M := by
      intro g hgp hgc
      obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
        (nonempty_Icc.mpr Real.two_pi_pos.le) hgc.norm.continuousOn
      refine ⟨‖g t₀‖, norm_nonneg _, fun t ↦ ?_⟩
      let q : ℤ := ⌊t / (2 * Real.pi)⌋
      have hpt : g t = g (t - q * (2 * Real.pi)) := by
        simpa [sub_eq_add_neg, mul_comm] using (hgp.int_mul (-q) t).symm
      rw [hpt]
      refine hmax ⟨?_, ?_⟩
      · have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (t / (2 * Real.pi)))
        linarith
      · have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))
        linarith
    obtain ⟨L, hL0, hL⟩ := hbnd_ex _ hper_d (contDiff_one_iff_deriv.mp h1).2
    obtain ⟨M, hM0, hM⟩ := hbnd_ex _ (hper_it j) h1.continuous
    refine ⟨max L (2 * M), by positivity, fun s t ↦ ?_⟩
    have hlip : ‖iteratedDeriv j γ s - iteratedDeriv j γ t‖ ≤ L * |s - t| := by
      simpa [Real.dist_eq, dist_eq_norm] using Convex.norm_image_sub_le_of_norm_deriv_le
        (fun x _ ↦ (contDiff_one_iff_deriv.mp h1).1 x) (fun x _ ↦ hL x)
        convex_univ (mem_univ t) (mem_univ s)
    by_cases hle1 : |s - t| ≤ 1
    · rcases eq_or_ne |s - t| 0 with h0 | h0
      · rw [abs_eq_zero, sub_eq_zero] at h0; subst h0
        rw [sub_self, norm_zero]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _)
      · have hpos : 0 < |s - t| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
        have hrp : |s - t| ≤ |s - t| ^ α := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hle1 hα1
        calc ‖iteratedDeriv j γ s - iteratedDeriv j γ t‖ ≤ L * |s - t| := hlip
          _ ≤ max L (2 * M) * |s - t| ^ α :=
              mul_le_mul (le_max_left _ _) hrp hpos.le (by positivity)
    · push Not at hle1
      have hrp : (1 : ℝ) ≤ |s - t| ^ α := Real.one_le_rpow hle1.le hα0
      calc ‖iteratedDeriv j γ s - iteratedDeriv j γ t‖
          ≤ ‖iteratedDeriv j γ s‖ + ‖iteratedDeriv j γ t‖ := norm_sub_le _ _
        _ ≤ 2 * M := by linarith [hM s, hM t]
        _ = (2 * M) * 1 := (mul_one _).symm
        _ ≤ max L (2 * M) * |s - t| ^ α :=
            mul_le_mul (le_max_right _ _) hrp zero_le_one (by positivity)

/-- **Interior Kellogg–Warschawski Theorem (higher order $k \ge 1$).**
Let $D \subset \mathbb{C}$ be a $C^{k,\alpha}$-smooth Jordan domain ($k \ge 1$, $0 < \alpha < 1$),
and let $f : \overline{\mathbb{D}} \to \overline{D}$ be a continuous map on `Metric.closedBall 0 1`
that is holomorphic on `Metric.ball 0 1`, maps `Metric.ball 0 1` bijectively onto $D$, and is
injective on `Metric.closedBall 0 1` (e.g., any Riemann mapping extended via Carathéodory's
theorem). Then:
1. $f$ belongs to the circle Hölder space `Fourier.IsCircleCkHolder k α f`,
2. for every $0 \le j \le k$, `iteratedDeriv j f` extends continuously to `Metric.closedBall 0 1`,
3. `deriv f` admits a continuous extension $F_1$ to `Metric.closedBall 0 1` with uniform two-sided
   bounds $0 < c \le \|F_1(z)\| \le C$ for all $z \in \overline{\mathbb{D}}$. -/
theorem kelloggWarschawski_interior {k : ℕ} {α : ℝ} {D : Set ℂ} {f : ℂ → ℂ}
    (hk : 1 ≤ k) (hα0 : 0 < α) (hα1 : α < 1) (hD : IsCkHolderJordanDomain k α D)
    (hfc : ContinuousOn f (closedBall (0 : ℂ) 1)) (hfd : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfbij : BijOn f (ball (0 : ℂ) 1) D) (hf_inj : InjOn f (closedBall (0 : ℂ) 1)) :
    Fourier.IsCircleCkHolder k α f ∧
      (∀ j ≤ k, ∃ Fj : ℂ → ℂ, ContinuousOn Fj (closedBall (0 : ℂ) 1) ∧
        ∀ z ∈ ball (0 : ℂ) 1, Fj z = iteratedDeriv j f z) ∧
      (∃ F1 : ℂ → ℂ, ContinuousOn F1 (closedBall (0 : ℂ) 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, F1 z = deriv f z) ∧
        ∃ c > 0, ∃ C > 0, ∀ z ∈ closedBall (0 : ℂ) 1, c ≤ ‖F1 z‖ ∧ ‖F1 z‖ ≤ C) := by
  have hD1 : IsCkHolderJordanDomain 1 α D := hD.mono_order hk hα0.le hα1.le
  obtain ⟨F1, hF1c, hF1eq, hF1bnds, _, hf_c1⟩ :=
    kelloggWarschawski_interior_derivExt hα0 hα1 hD1 hfc hfd hfbij hf_inj
  -- Extract fixed `C^{k,α}` boundary parametrization `γ`, boundary lift `s`, and Herglotz `L, v`!
  obtain ⟨hJ, γ, hper, hcd, hreg, hHγ_k, hinj, hrange⟩ := hD
  have hcd1 : ContDiff ℝ 1 γ := hcd.of_le (Nat.cast_le.mpr hk)
  have hHγ1 : ∃ Hγ ≥ 0, ∀ t₁ t₂ : ℝ, ‖deriv γ t₁ - deriv γ t₂‖ ≤ Hγ * |t₁ - t₂| ^ α := by
    obtain ⟨C, hC0, hC⟩ := global_holder_iteratedDeriv_of_periodic hα0.le hα1.le hper hcd hHγ_k 1 hk
    exact ⟨C, hC0, fun t₁ t₂ ↦ by simpa [iteratedDeriv_one] using hC t₁ t₂⟩
  obtain ⟨s, ε, hε, hs_γ, hs_per, hs_bilip, hs_mono⟩ :=
    exists_bilipschitz_boundary_lift hα0 hα1.le hD1 hfc hfd hfbij hf_inj hper hcd1 hreg hinj hrange
  obtain ⟨L, v, hLd, hLexp, hv_U_exp, ⟨Hv, hHv0, hHv⟩, hLH⟩ :=
    chord_quotient_herglotz_ident hα0 hα1 hD1 hfc hfd hfbij hf_inj
      hper hcd1 hreg hHγ1 hε hs_γ hs_per hs_bilip hs_mono
  obtain ⟨cs, hcs_pos, Cs, hCs_pos, hs_bl⟩ := hs_bilip
  have hs_lip : ∃ Cs > 0, ∀ θ₁ θ₂ : ℝ, |s θ₁ - s θ₂| ≤ Cs * |θ₁ - θ₂| :=
    ⟨Cs, hCs_pos, fun θ₁ θ₂ ↦ (hs_bl θ₁ θ₂).2⟩
  have hs_cont : Continuous s := by
    rw [Metric.continuous_iff]
    intro θ δ hδ
    refine ⟨δ / (Cs + 1), by positivity, fun φ hd ↦ ?_⟩
    rw [Real.dist_eq] at hd ⊢
    have h1 : |s φ - s θ| ≤ (Cs + 1) * |φ - θ| :=
      (hs_bl φ θ).2.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    have h2 : (Cs + 1) * |φ - θ| < (Cs + 1) * (δ / (Cs + 1)) :=
      mul_lt_mul_of_pos_left hd (by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at h2; linarith
  have hv_cont : ContinuousOn v (sphere (0 : ℂ) 1) := by
    rw [Metric.continuousOn_iff]
    intro ζ hζ δ hδ
    refine ⟨(δ / (Hv + 1)) ^ (1 / α), Real.rpow_pos_of_pos (by positivity) _, fun η hη hd ↦ ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hd
    have h1 : ‖η - ζ‖ ^ α < δ / (Hv + 1) := by
      calc ‖η - ζ‖ ^ α < ((δ / (Hv + 1)) ^ (1 / α)) ^ α :=
            Real.rpow_lt_rpow (norm_nonneg _) hd hα0
        _ = δ / (Hv + 1) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
    have h2 : |v η - v ζ| ≤ (Hv + 1) * ‖η - ζ‖ ^ α :=
      (hHv η hη ζ hζ).trans (mul_le_mul_of_nonneg_right (by linarith)
        (Real.rpow_nonneg (norm_nonneg _) _))
    have h3 : (Hv + 1) * ‖η - ζ‖ ^ α < (Hv + 1) * (δ / (Hv + 1)) :=
      mul_lt_mul_of_pos_left h1 (by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at h3; linarith
  -- Unit boundary direction `U`!
  let U : ℂ → ℂ := fun ζ ↦
    let θ := Complex.arg ζ
    ((ε : ℂ) * deriv γ (s θ) / (Complex.I * ζ)) / (‖deriv γ (s θ)‖ : ℂ)
  have hper' : Function.Periodic (deriv γ) (2 * Real.pi) := fun x ↦ by
    have hfun : (fun u ↦ γ (u + 2 * Real.pi)) = γ := funext hper
    simpa [hfun] using (deriv_comp_add_const γ (2 * Real.pi) x).symm
  have hs_shift_int : ∀ (θ : ℝ) (m : ℤ),
      s (θ + m * (2 * Real.pi)) = s θ + (m : ℝ) * ε * (2 * Real.pi) := by
    intro θ m
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
      push_cast at ih ⊢
      rw [show θ + ((n : ℝ) + 1) * (2 * Real.pi) = (θ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi
        by ring, hs_per, ih]; ring
    | pred n ih =>
      push_cast at ih ⊢
      have h1 := hs_per (θ + (-(n : ℝ) - 1) * (2 * Real.pi))
      rw [show θ + (-(n : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi =
        θ + (-(n : ℝ)) * (2 * Real.pi) by ring] at h1
      rw [ih] at h1; linarith
  have hU_exp : ∀ θ : ℝ, U (Complex.exp (Complex.I * (θ : ℂ))) =
      ((ε : ℂ) * deriv γ (s θ) / (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) /
        (‖deriv γ (s θ)‖ : ℂ) := by
    intro θ
    set ζ := Complex.exp (Complex.I * (θ : ℂ))
    have harg := exp_I_mul_arg_eq_kwi (exp_I_mul_mem_sphere_kwi θ)
    have hsub : Complex.exp (Complex.I * ((Complex.arg ζ - θ : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * ((Complex.arg ζ - θ : ℝ) : ℂ) =
        Complex.I * (Complex.arg ζ : ℂ) - Complex.I * (θ : ℂ) by push_cast; ring,
        Complex.exp_sub, harg, div_self (Complex.exp_ne_zero _)]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hsub
    have hdiff : Complex.arg ζ = θ + m * (2 * Real.pi) := by
      have hm' : Complex.I * ((Complex.arg ζ - θ : ℝ) : ℂ) =
          Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by rw [hm]; push_cast; ring
      have := Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hm')
      linarith
    have hγ'_per : deriv γ (s (θ + m * (2 * Real.pi))) = deriv γ (s θ) := by
      rw [hs_shift_int]
      rcases hε with rfl | rfl
      · simpa [mul_comm] using hper'.int_mul m (s θ)
      · simpa [mul_comm, mul_neg, neg_mul] using hper'.int_mul (-m) (s θ)
    dsimp [U]; rw [hdiff, hγ'_per]
  have hv_exp_sphere : ∀ ζ ∈ sphere (0 : ℂ) 1, Complex.exp (Complex.I * (v ζ : ℂ)) = U ζ := by
    intro ζ hζ
    obtain ⟨θ, rfl⟩ := exists_exp_I_eq_kwi hζ
    rw [hv_U_exp θ, hU_exp θ]
  have hU_norm : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖U ζ‖ = 1 := fun ζ hζ ↦ by
    rw [← hv_exp_sphere ζ hζ, norm_exp_I_mul_kwi]
  -- Inductive statement on `1 ≤ m ≤ k`!
  have hind : ∀ m : ℕ, 1 ≤ m → m ≤ k →
      Fourier.IsCircleCkHolder m α f ∧
      (∀ j ≤ m, ∃ Fj : ℂ → ℂ, ContinuousOn Fj (closedBall (0 : ℂ) 1) ∧
        ∀ z ∈ ball (0 : ℂ) 1, Fj z = iteratedDeriv j f z) := by
    intro m hm1 hmk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    induction n with
    | zero =>
      refine ⟨hf_c1, fun j hj ↦ ?_⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · exact ⟨f, hfc, fun z _ ↦ by simp⟩
      · exact ⟨F1, hF1c, fun z hz ↦ by rw [iteratedDeriv_one, hF1eq z hz]⟩
    | succ n ih =>
      -- We are proving `m = n + 2 ≤ k`, given `ih` for `m' = n + 1 < k`!
      set m' := n + 1
      have hm'_ge1 : 1 ≤ m' := Nat.succ_le_succ (Nat.zero_le n)
      have hm'_lt_k : m' < k := hmk
      obtain ⟨hf_m', hFj_m'⟩ := ih hm'_ge1 hm'_lt_k.le
      -- Step A: `s` is `C^{m'}` on `ℝ` by `contDiff_boundary_lift`!
      have hs_cd_m' : ContDiff ℝ m' s :=
        contDiff_boundary_lift hm'_ge1 (hcd.of_le (Nat.cast_le.mpr hm'_lt_k.le))
          hreg hf_m'.1 hs_cont hs_γ
      -- Step B: Prove by sub-induction on `0 ≤ r < m'` that `ζ ↦ (deriv s (arg ζ) : ℂ)` lies in
      -- `C^{r, α}(𝕋)`. Differentiating `γ (s θ) = f (exp (I * θ))` gives
      -- `(deriv s θ : ℂ) * deriv γ (s θ) = D_τ f (e^{iθ})`,
      -- so `(deriv s (arg ζ) : ℂ) = D_τ f ζ * (deriv γ (s (arg ζ)))⁻¹` on `sphere 0 1`.
      have hs'_formula : ∀ θ : ℝ,
          ((_root_.deriv s θ : ℝ) : ℂ) =
            Fourier.circleAngularDeriv f (Complex.exp (Complex.I * (θ : ℂ))) *
              (deriv γ (s θ))⁻¹ := by
        intro θ
        have hγ_d : HasDerivAt γ (deriv γ (s θ)) (s θ) :=
          (hcd1.differentiable one_ne_zero (s θ)).hasDerivAt
        have hs_d : HasDerivAt s (_root_.deriv s θ) θ :=
          ((hs_cd_m'.of_le (Nat.cast_le.mpr hm'_ge1)).differentiable one_ne_zero θ).hasDerivAt
        have hc := hγ_d.scomp θ hs_d
        have hc' : HasDerivAt (fun t ↦ γ (s t))
            (((_root_.deriv s θ : ℝ) : ℂ) * deriv γ (s θ)) θ := by
          simpa [Function.comp_def, Complex.real_smul] using hc
        have hf_d : HasDerivAt (fun t : ℝ ↦ f (Complex.exp (Complex.I * (t : ℂ))))
            (Fourier.circleAngularDeriv f (Complex.exp (Complex.I * (θ : ℂ)))) θ := by
          rw [Fourier.circleAngularDeriv_exp_I]
          exact ((hf_m'.1.of_le (Nat.cast_le.mpr hm'_ge1)).differentiable one_ne_zero θ).hasDerivAt
        have heq_d : ((_root_.deriv s θ : ℝ) : ℂ) * deriv γ (s θ) =
            Fourier.circleAngularDeriv f (Complex.exp (Complex.I * (θ : ℂ))) :=
          hc'.unique (hf_d.congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun t ↦ (hs_γ t).symm))
        rw [← heq_d, mul_inv_cancel_right₀ (hreg (s θ))]
      have hs'_per : Function.Periodic (_root_.deriv s) (2 * Real.pi) := fun θ ↦ by
        have hfun : (fun u ↦ s (u + 2 * Real.pi)) = fun u ↦ s u + ε * (2 * Real.pi) :=
          funext hs_per
        have h1 := (deriv_comp_add_const s (2 * Real.pi) θ).symm
        rwa [hfun, deriv_add_const] at h1
      have hs'_arg_eq : ∀ θ : ℝ,
          _root_.deriv s (Complex.arg (Complex.exp (Complex.I * (θ : ℂ)))) =
            _root_.deriv s θ := by
        intro θ
        set ζ := Complex.exp (Complex.I * (θ : ℂ))
        have harg := exp_I_mul_arg_eq_kwi (exp_I_mul_mem_sphere_kwi θ)
        have hsub : Complex.exp (Complex.I * ((Complex.arg ζ - θ : ℝ) : ℂ)) = 1 := by
          rw [show Complex.I * ((Complex.arg ζ - θ : ℝ) : ℂ) =
            Complex.I * (Complex.arg ζ : ℂ) - Complex.I * (θ : ℂ) by push_cast; ring,
            Complex.exp_sub, harg, div_self (Complex.exp_ne_zero _)]
        obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp hsub
        have hdiff : Complex.arg ζ = θ + q * (2 * Real.pi) := by
          have hq' : Complex.I * ((Complex.arg ζ - θ : ℝ) : ℂ) =
              Complex.I * (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by rw [hq]; push_cast; ring
          have := Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hq')
          linarith
        rw [hdiff]; simpa [mul_comm] using hs'_per.int_mul q θ
      have hγ'_arg_eq : ∀ θ : ℝ,
          deriv γ (s (Complex.arg (Complex.exp (Complex.I * (θ : ℂ))))) = deriv γ (s θ) := by
        intro θ
        set ζ := Complex.exp (Complex.I * (θ : ℂ))
        have harg := exp_I_mul_arg_eq_kwi (exp_I_mul_mem_sphere_kwi θ)
        have hsub : Complex.exp (Complex.I * ((Complex.arg ζ - θ : ℝ) : ℂ)) = 1 := by
          rw [show Complex.I * ((Complex.arg ζ - θ : ℝ) : ℂ) =
            Complex.I * (Complex.arg ζ : ℂ) - Complex.I * (θ : ℂ) by push_cast; ring,
            Complex.exp_sub, harg, div_self (Complex.exp_ne_zero _)]
        obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp hsub
        have hdiff : Complex.arg ζ = θ + q * (2 * Real.pi) := by
          have hq' : Complex.I * ((Complex.arg ζ - θ : ℝ) : ℂ) =
              Complex.I * (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by rw [hq]; push_cast; ring
          have := Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hq')
          linarith
        rw [hdiff, hs_shift_int]
        rcases hε with rfl | rfl
        · simpa [mul_comm] using hper'.int_mul q (s θ)
        · simpa [mul_comm, mul_neg, neg_mul] using hper'.int_mul (-q) (s θ)
      have hs'_boot : ∀ r ≤ n,
          Fourier.IsCircleCkHolder r α
            (fun ζ ↦ ((_root_.deriv s (Complex.arg ζ) : ℝ) : ℂ)) := by
        intro r hr
        induction r with
        | zero =>
          have hγ'_hol0 : ∃ Hg ≥ 0, ∀ t₁ t₂ : ℝ,
              ‖iteratedDeriv 0 (deriv γ) t₁ - iteratedDeriv 0 (deriv γ) t₂‖ ≤
                Hg * |t₁ - t₂| ^ α := by
            obtain ⟨C, hC0, hC⟩ := hHγ1
            exact ⟨C, hC0, fun t₁ t₂ ↦ by simpa using hC t₁ t₂⟩
          have hγ'_c0 : Fourier.IsCircleCkHolder 0 α (fun ζ ↦ deriv γ (s (Complex.arg ζ))) :=
            isCircleCkHolder_comp_lift hα0 hα1.le hε hs_per hs_lip hper'
              (contDiff_zero.mpr (contDiff_one_iff_deriv.mp hcd1).2) hγ'_hol0
              (contDiff_zero.mpr hs_cont) (Or.inl rfl)
          have hdf_c0 : Fourier.IsCircleCkHolder 0 α (Fourier.circleAngularDeriv f) :=
            isCircleCkHolder_mono_order hα1.le (Nat.zero_le n) hf_m'.deriv_angular
          have hprod0 := Fourier.IsCircleCkHolder.mul hα1.le hdf_c0
            (isCircleCkHolder_inv hα1.le hγ'_c0 fun ζ _ ↦ hreg (s (Complex.arg ζ)))
          refine isCircleCkHolder_congr_exp_I hprod0 fun θ ↦ ?_
          rw [hs'_arg_eq θ, hγ'_arg_eq θ, hs'_formula θ]
        | succ r ihr =>
          have hs'_r : Fourier.IsCircleCkHolder r α
              (fun ζ ↦ ((_root_.deriv s (Complex.arg ζ) : ℝ) : ℂ)) :=
            ihr (Nat.le_of_succ_le hr)
          have hγ'_cd_r1 : ContDiff ℝ (r + 1 : ℕ) (deriv γ) := by
            have h1 : ContDiff ℝ (((r + 1 : ℕ) : WithTop ℕ∞) + 1) γ :=
              hcd.of_le (by
                have hle : ((r + 1 + 1 : ℕ) : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) :=
                  Nat.cast_le.mpr (by omega)
                exact_mod_cast hle)
            exact (contDiff_succ_iff_deriv.mp h1).2.2
          have hγ'_hol_r1 : ∃ Hg ≥ 0, ∀ t₁ t₂ : ℝ,
              ‖iteratedDeriv (r + 1) (deriv γ) t₁ - iteratedDeriv (r + 1) (deriv γ) t₂‖ ≤
                Hg * |t₁ - t₂| ^ α := by
            obtain ⟨C, hC0, hC⟩ := global_holder_iteratedDeriv_of_periodic hα0.le hα1.le hper hcd
              hHγ_k (r + 2) (by omega)
            exact ⟨C, hC0, fun t₁ t₂ ↦ by simpa only [← iteratedDeriv_succ'] using hC t₁ t₂⟩
          have hγ'_cr1 : Fourier.IsCircleCkHolder (r + 1) α
              (fun ζ ↦ deriv γ (s (Complex.arg ζ))) :=
            isCircleCkHolder_comp_lift hα0 hα1.le hε hs_per hs_lip hper' hγ'_cd_r1 hγ'_hol_r1
              (hs_cd_m'.of_le (Nat.cast_le.mpr (by omega))) (Or.inr hs'_r)
          have hdf_cr1 : Fourier.IsCircleCkHolder (r + 1) α (Fourier.circleAngularDeriv f) :=
            isCircleCkHolder_mono_order hα1.le hr hf_m'.deriv_angular
          have hprod_r1 := Fourier.IsCircleCkHolder.mul hα1.le hdf_cr1
            (isCircleCkHolder_inv hα1.le hγ'_cr1 fun ζ _ ↦ hreg (s (Complex.arg ζ)))
          refine isCircleCkHolder_congr_exp_I hprod_r1 fun θ ↦ ?_
          rw [hs'_arg_eq θ, hγ'_arg_eq θ, hs'_formula θ]
      -- Step C: Now `deriv γ ∘ s ∘ arg ∈ C^{m', α}(𝕋)` since `m' + 1 = n + 2 ≤ k`!
      have hs'_n : Fourier.IsCircleCkHolder n α
          (fun ζ ↦ ((_root_.deriv s (Complex.arg ζ) : ℝ) : ℂ)) :=
        hs'_boot n le_rfl
      have hγ'_cd_m' : ContDiff ℝ m' (deriv γ) := by
        have h1 : ContDiff ℝ ((m' : WithTop ℕ∞) + 1) γ :=
          hcd.of_le (by
            have hle : ((m' + 1 : ℕ) : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := Nat.cast_le.mpr hmk
            simpa [Nat.cast_add] using hle)
        exact (contDiff_succ_iff_deriv.mp h1).2.2
      have hγ'_hol_m' : ∃ Hg ≥ 0, ∀ t₁ t₂ : ℝ,
          ‖iteratedDeriv m' (deriv γ) t₁ - iteratedDeriv m' (deriv γ) t₂‖ ≤
            Hg * |t₁ - t₂| ^ α := by
        obtain ⟨C, hC0, hC⟩ := global_holder_iteratedDeriv_of_periodic hα0.le hα1.le hper hcd
          hHγ_k (m' + 1) hmk
        exact ⟨C, hC0, fun t₁ t₂ ↦ by simpa only [← iteratedDeriv_succ'] using hC t₁ t₂⟩
      have hγ'_cm' : Fourier.IsCircleCkHolder m' α (fun ζ ↦ deriv γ (s (Complex.arg ζ))) :=
        isCircleCkHolder_comp_lift hα0 hα1.le hε hs_per hs_lip hper' hγ'_cd_m' hγ'_hol_m'
          hs_cd_m' (Or.inr hs'_n)
      -- Step D: `U ∈ C^{m', α}(𝕋)`!
      have hU_cm' : Fourier.IsCircleCkHolder m' α U := by
        have h1 := Fourier.IsCircleCkHolder.smul (ε : ℂ) hγ'_cm'
        have h2 := isCircleCkHolder_inv hα1.le
          (Fourier.IsCircleCkHolder.smul Complex.I (isCircleCkHolder_id m' hα1.le))
          (fun ζ hζ ↦ mul_ne_zero Complex.I_ne_zero
            (norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hζ]; exact one_pos)))
        have h3 := isCircleCkHolder_inv hα1.le
          (isCircleCkHolder_norm_of_ne_zero hα1.le hγ'_cm'
            fun ζ _ ↦ hreg (s (Complex.arg ζ)))
          (fun ζ _ ↦ Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (hreg _)).ne')
        have hprod := Fourier.IsCircleCkHolder.mul hα1.le h1
          (Fourier.IsCircleCkHolder.mul hα1.le h2 h3)
        have hU_eq_prod : ∀ ζ : ℂ, U ζ =
            ((ε : ℂ) * deriv γ (s (Complex.arg ζ))) *
              ((Complex.I * ζ)⁻¹ * ((‖deriv γ (s (Complex.arg ζ))‖ : ℂ))⁻¹) := fun ζ ↦ by
          dsimp [U]; ring
        simpa only [← hU_eq_prod] using hprod
      -- Step E: `vc := fun ζ ↦ (v ζ : ℂ) ∈ C^{m', α}(𝕋)`!
      let vc : ℂ → ℂ := fun ζ ↦ (v ζ : ℂ)
      have hvc_cm' : Fourier.IsCircleCkHolder m' α vc :=
        isCircleCkHolder_real_arg_of_unit hm'_ge1 hα1.le hU_cm' hU_norm hv_cont hv_exp_sphere
      -- Step F: Apply `interiorHerglotzBdry_higher_holder m'` and
      -- `exists_continuousOn_iteratedDeriv_interiorHerglotz` to `vc`!
      have htd_eq_cad : Complex.tangentialDeriv = Fourier.circleAngularDeriv := rfl
      obtain ⟨CH, hCH_pos, hpr⟩ := interiorHerglotzBdry_higher_holder m' hα0 hα1
      obtain ⟨Cvc, hCvc0, hCvc⟩ := hvc_cm'.2
      have hvc_M : ∀ j ≤ m', ∀ ζ ∈ sphere (0 : ℂ) 1,
          ‖(tangentialDeriv^[j] vc) ζ‖ ≤ Fourier.circleCkHolderNorm m' α vc := fun j hj ζ hζ ↦ by
        rw [htd_eq_cad]
        exact (Fourier.norm_le_circleSupNorm_of_continuous
          (hvc_cm'.continuous_iterate hj) hζ).trans
          (Fourier.circleSupNorm_iterate_le_circleCkHolderNorm hj α vc)
      have hpr_app := hpr vc (fun _ ↦ Fourier.circleCkHolderNorm m' α vc) Cvc hvc_cm'.1 hvc_M
        (by rw [htd_eq_cad]; exact hCvc)
      have hHB_cm' : Fourier.IsCircleCkHolder m' α (interiorHerglotzBdry vc) := by
        refine ⟨hpr_app.1, CH * ((∑ _j ∈ Finset.range (m' + 1),
          Fourier.circleCkHolderNorm m' α vc) + Cvc), ?_, fun ζ hζ η hη ↦ ?_⟩
        · exact mul_nonneg hCH_pos.le (add_nonneg
            (Finset.sum_nonneg fun _ _ ↦ Fourier.circleCkHolderNorm_nonneg m' α vc) hCvc0)
        · rw [← htd_eq_cad]; exact hpr_app.2.2 ζ hζ η hη
      let L_ext : ℂ → ℂ := fun z ↦ Complex.I * interiorHerglotzExt vc z + ((L 0).re : ℂ)
      have hLext_sphere : ∀ ζ ∈ sphere (0 : ℂ) 1,
          L_ext ζ = Complex.I * interiorHerglotzBdry vc ζ + ((L 0).re : ℂ) := fun ζ hζ ↦ by
        dsimp [L_ext]
        rw [interiorHerglotzExt_of_one_le_norm vc (mem_sphere_zero_iff_norm.mp hζ).ge]
      have hLext_cm' : Fourier.IsCircleCkHolder m' α L_ext := by
        have h1 := (Fourier.IsCircleCkHolder.smul Complex.I hHB_cm').add
          (isCircleCkHolder_const m' α ((L 0).re : ℂ))
        exact isCircleCkHolder_congr_exp_I h1 fun θ ↦ hLext_sphere _ (exp_I_mul_mem_sphere_kwi θ)
      have hexpL_cm' : Fourier.IsCircleCkHolder m' α (fun z ↦ Complex.exp (L_ext z)) :=
        isCircleCkHolder_cexp hα1.le hLext_cm'
      have hLext_c : ContinuousOn L_ext (closedBall (0 : ℂ) 1) := by
        have hvc_hol0 : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
            ‖vc ζ - vc η‖ ≤ Hv * ‖ζ - η‖ ^ α := fun ζ hζ η hη ↦ by
          dsimp [vc]; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact hHv ζ hζ η hη
        exact (continuousOn_const.mul
          (continuousOn_interiorHerglotzExt hα0 hα1 hvc_hol0)).add continuousOn_const
      have hF1_eq_expL : EqOn F1 (fun z ↦ Complex.exp (L_ext z)) (closedBall (0 : ℂ) 1) := by
        have heq_ball : EqOn F1 (fun z ↦ Complex.exp (L_ext z)) (ball (0 : ℂ) 1) := fun z hz ↦ by
          rw [hF1eq z hz, ← hLexp z hz]
          dsimp [L_ext]
          rw [interiorHerglotzExt_of_norm_lt_one vc (mem_ball_zero_iff.mp hz), ← hLH z hz]
        exact heq_ball.of_subset_closure hF1c
          (Complex.continuous_exp.comp_continuousOn hLext_c)
          ball_subset_closedBall (closure_ball 0 one_ne_zero).ge
      have hf_succ : Fourier.IsCircleCkHolder (m' + 1) α f := by
        refine isCircleCkHolder_succ_of_angularDeriv hf_c1.1 ?_
        have hprod_f := Fourier.IsCircleCkHolder.mul hα1.le
          (Fourier.IsCircleCkHolder.smul Complex.I (isCircleCkHolder_id m' hα1.le))
          hexpL_cm'
        refine isCircleCkHolder_congr_exp_I hprod_f fun θ ↦ ?_
        rw [Fourier.circleAngularDeriv_exp_I,
          (hasDerivAt_comp_exp_of_continuousOn_deriv hfc hfd hF1c hF1eq θ).deriv,
          hF1_eq_expL (sphere_subset_closedBall (exp_I_mul_mem_sphere_kwi θ))]
      -- Step G: Continuous extensions of `iteratedDeriv j f` (`0 ≤ j ≤ m' + 1`) to `closedBall`.
      have hL_ext_all : ∀ r ≤ m', ∃ Gr : ℂ → ℂ, ContinuousOn Gr (closedBall (0 : ℂ) 1) ∧
          ∀ z ∈ ball (0 : ℂ) 1, Gr z = iteratedDeriv r L z := by
        intro r hr
        obtain ⟨Hr, hHrc, hHreq⟩ := exists_continuousOn_iteratedDeriv_interiorHerglotz
          hα0 hα1 hvc_cm'.1 (by rw [htd_eq_cad]; exact hCvc) hr
        rcases eq_or_ne r 0 with rfl | hr0
        · refine ⟨fun z ↦ Complex.I * Hr z + ((L 0).re : ℂ),
            (continuousOn_const.mul hHrc).add continuousOn_const, fun z hz ↦ ?_⟩
          dsimp only
          rw [hHreq z (mem_ball_zero_iff.mp hz), iteratedDeriv_zero, iteratedDeriv_zero,
            hLH z hz]
        · refine ⟨fun z ↦ Complex.I * Hr z, continuousOn_const.mul hHrc, fun z hz ↦ ?_⟩
          dsimp only
          obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
          have hev_L : L =ᶠ[nhds z] fun w ↦ Complex.I * interiorHerglotz vc w + ((L 0).re : ℂ) := by
            filter_upwards [isOpen_ball.mem_nhds hz] with w hw
            exact hLH w hw
          rw [Filter.EventuallyEq.iteratedDeriv_eq (q + 1) hev_L, iteratedDeriv_succ',
            hHreq z (mem_ball_zero_iff.mp hz)]
          have hana_H : AnalyticOnNhd ℂ (interiorHerglotz vc) (ball (0 : ℂ) 1) :=
            analyticOnNhd_interiorHerglotz (f := vc)
              ((hvc_cm'.1.continuous.intervalIntegrable 0 (2 * Real.pi)).congr fun _ _ ↦ by
                simp [circleMap, mul_comm])
          have hev_d : deriv (fun w ↦ Complex.I * interiorHerglotz vc w + ((L 0).re : ℂ)) =ᶠ[nhds z]
              fun w ↦ Complex.I * deriv (interiorHerglotz vc) w := by
            filter_upwards [isOpen_ball.mem_nhds hz] with w hw
            have hd := (hana_H w hw).differentiableAt.hasDerivAt
            exact ((hd.const_mul Complex.I).add_const ((L 0).re : ℂ)).deriv
          rw [Filter.EventuallyEq.iteratedDeriv_eq q hev_d,
            iteratedDeriv_const_mul Complex.I
              (((hana_H.deriv_of_isOpen isOpen_ball) z hz).contDiffAt.of_le le_top),
            ← iteratedDeriv_succ']
      have hexpL_ext_all := exists_continuousOn_iteratedDeriv_cexp hLd hL_ext_all
      refine ⟨hf_succ, fun j hj ↦ ?_⟩
      cases j with
      | zero => exact ⟨f, hfc, fun z _ ↦ by simp⟩
      | succ r =>
        obtain ⟨Hr, hHrc, hHreq⟩ := hexpL_ext_all r (Nat.le_of_succ_le_succ hj)
        refine ⟨Hr, hHrc, fun z hz ↦ ?_⟩
        rw [iteratedDeriv_succ', hHreq z hz]
        have hev_df : (fun w ↦ Complex.exp (L w)) =ᶠ[nhds z] deriv f := by
          filter_upwards [isOpen_ball.mem_nhds hz] with w hw
          exact hLexp w hw
        exact Filter.EventuallyEq.iteratedDeriv_eq r hev_df
  obtain ⟨hf_ck, hFj_ck⟩ := hind k hk le_rfl
  exact ⟨hf_ck, hFj_ck, F1, hF1c, hF1eq, hF1bnds⟩

/-- Circle $C^{k,\alpha}(\mathbb{T})$ regularity projection of
`Complex.kelloggWarschawski_interior`. -/
theorem kelloggWarschawski_interior_circle {k : ℕ} {α : ℝ} {D : Set ℂ} {f : ℂ → ℂ}
    (hk : 1 ≤ k) (hα0 : 0 < α) (hα1 : α < 1) (hD : IsCkHolderJordanDomain k α D)
    (hfc : ContinuousOn f (closedBall (0 : ℂ) 1)) (hfd : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfbij : BijOn f (ball (0 : ℂ) 1) D) (hf_inj : InjOn f (closedBall (0 : ℂ) 1)) :
    Fourier.IsCircleCkHolder k α f :=
  (kelloggWarschawski_interior hk hα0 hα1 hD hfc hfd hfbij hf_inj).1

end Complex
