/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianImplicit
public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianPrior
public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.HolderCompact
import PaperLib.Analysis.EllipticPDE.Schauder
import TauCeti.Analysis.Holder.Algebra

/-!
# Whole-Space $C^3$ Nonlinear $k$-Hessian Solver

This module completes the global nonlinear $k$-Hessian solver on $\mathbb{R}^N$:

1. **Continuity method (`exists_global_c2alpha_kHessian_solution`)**: combines the uniform
   $C^{2,\alpha_0}$ a priori estimate (`exists_uniform_c2alpha_apriori_kHessian`), openness via
   Banach contraction (`exists_open_ball_solution_kHessian`), and Arzelà–Ascoli closedness
   (`exists_subseq_tendsto_c2_on_compact`) on the connected interval $[0, 1]$ to solve
   $$F_k(D^2 u + (\varepsilon - c u + q) I) = f$$
   globally in $C^{2,\alpha_0}(\mathbb{R}^{n+1})$.
2. **$C^3$ difference-quotient bootstrap (`contDiff_three_of_c2alpha_kHessian_solution`)**:
   coordinate difference quotients $w_h(x) = (u(x + h e_l) - u(x)) / h$ satisfy a uniformly
   elliptic coercive linear equation with $h$-independent $C^{0,\alpha_0}$ bounds on coefficients
   and right-hand side; the global Schauder estimate
   `exists_norm_c2HolderSpace_le_c2HolderEllipticOperatorL` yields a uniform $C^{2,\alpha_0}$
   bound on $w_h$, so $\partial_l u \in C^2(\mathbb{R}^{n+1})$ for every $l$, whence
   `ContDiff ℝ 3 u` by `contDiff_succ_of_contDiff_partial`.
3. **General-dimension $C^3$ solver (`exists_global_c3_kHessian_solution`)**: packages both steps
   for arbitrary $1 \le k \le N$ and globally $C^2$-bounded data $(c, q, f)$.

## Main declarations

* `TauCeti.PDE.exists_global_c2alpha_kHessian_solution`: global $C^{2,\alpha_0}$ solver via the
  continuity method.
* `TauCeti.PDE.contDiff_three_of_c2alpha_kHessian_solution`: $C^3$ regularity bootstrap for global
  $C^{2,\alpha_0}$ solutions.
* `TauCeti.PDE.exists_global_c3_kHessian_solution`: main global $C^3$ whole-space $k$-Hessian
  existence theorem for $1 \le k \le N$.
-/

public section

open scoped NNReal Matrix Matrix.Norms.Operator
open Set Filter Topology ContinuousLinearMap

namespace TauCeti.PDE

/-! ### 1. Elementary `HolderSpace` and Difference-Quotient Helpers -/

section SolverHelpers

/-- Build a `HolderSpace α E ℝ` element from global `C⁰` and Lipschitz bounds (`α ≤ 1`). -/
theorem holderSpace_of_bounded_lipschitz {N : ℕ} {α : ℝ≥0} (hα : α ≤ 1)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hg0 : ∀ x, |g x| ≤ M) (hg1 : ∀ x y, |g x - g y| ≤ L * dist x y) :
    ∃ gH : HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ,
      (∀ x, gH x = g x) ∧ ‖gH‖ ≤ M + max (2 * M) L := by
  let Mnn : ℝ≥0 := ⟨M, hM⟩
  let Lnn : ℝ≥0 := ⟨L, hL⟩
  have hlip : LipschitzWith Lnn g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq]; exact hg1 x y
  have hhol := holderWith_of_norm_le_of_lipschitzWith hα (M := Mnn)
    (fun x ↦ by rw [Real.norm_eq_abs]; exact hg0 x) hlip
  have h0 : ∀ x, ‖g x‖ ≤ Mnn := fun x ↦ by rw [Real.norm_eq_abs]; exact hg0 x
  refine ⟨holderSpaceOfBounds hlip.continuous h0 hhol,
    fun x ↦ holderSpaceOfBounds_apply _ _ _ x, ?_⟩
  have hle := norm_holderSpaceOfBounds_le hlip.continuous h0 hhol
  have hcoe : ((Mnn : ℝ) + ((max (2 * Mnn) Lnn : ℝ≥0) : ℝ)) = M + max (2 * M) L := by
    simp only [NNReal.coe_max, NNReal.coe_mul, NNReal.coe_ofNat]; rfl
  exact hcoe ▸ hle

/-- Translate a `HolderSpace α E ℝ` element by a vector `v`, with `v`-independent norm bound. -/
theorem exists_holderSpace_translate {N : ℕ} {α : ℝ≥0}
    (p : HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    ∃ pv : HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ,
      (∀ x, pv x = p (x + v)) ∧ ‖pv‖ ≤ 2 * ‖p‖ := by
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ p (x + v)
  have hcont : Continuous g := p.continuous.comp (continuous_id.add continuous_const)
  have h0 : ∀ x, ‖g x‖ ≤ ‖p‖₊ := fun x ↦ by
    simpa [g] using HolderSpace.norm_apply_le p (x + v)
  have hhol : HolderWith ‖p‖₊ α g := by
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
    have hd := (HolderSpace.holderWith_nnnorm p).dist_le (x + v) (y + v)
    simpa [g, dist_add_right] using hd
  refine ⟨holderSpaceOfBounds hcont h0 hhol, fun x ↦ holderSpaceOfBounds_apply _ _ _ x, ?_⟩
  have hnorm := norm_holderSpaceOfBounds_le hcont h0 hhol
  simpa [two_mul] using hnorm

/-- Uniform `HolderSpace α` bound for coordinate difference quotients of a globally `C²`-bounded
function `g`, completely independent of the step size `h > 0`. -/
theorem exists_holderSpace_diffQuot_le {N : ℕ} {α : ℝ≥0} (hα : α ≤ 1)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : ContDiff ℝ 2 g)
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hg1 : ∀ x, ‖fderiv ℝ g x‖ ≤ B₁) (hg2 : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ B₂)
    (l : Fin N) {h : ℝ} (hh : 0 < h) :
    ∃ qH : HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ,
      (∀ x, qH x = (g (x + h • EuclideanSpace.single l 1) - g x) / h) ∧
      ‖qH‖ ≤ B₁ + max (2 * B₁) B₂ := by
  let E := EuclideanSpace ℝ (Fin N)
  let e : E := EuclideanSpace.single l 1
  have he : ‖e‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 l
  have hg_cd1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hfd_cd1 : ContDiff ℝ 1 (fderiv ℝ g) := ((contDiff_succ_iff_fderiv (n := 1)).mp hg).2.2
  have hfd_cont : Continuous (fderiv ℝ g) := hg_cd1.continuous_fderiv one_ne_zero
  have hint_eq : ∀ x : E, (g (x + h • e) - g x) / h =
      ∫ s in (0 : ℝ)..1, fderiv ℝ g (x + (s * h) • e) e := fun x ↦ by
    have hseg := eq_integral_fderiv_segment (K := univ) convex_univ
      (fun z _ ↦ (hg_cd1.differentiable one_ne_zero z).hasFDerivAt)
      hfd_cont.continuousOn (mem_univ x) (mem_univ (x + h • e))
    have hsub : x + h • e - x = h • e := add_sub_cancel_left x (h • e)
    rw [hsub] at hseg
    have hsmul : ∫ s in (0 : ℝ)..1, fderiv ℝ g (x + s • (h • e)) (h • e) =
        h * ∫ s in (0 : ℝ)..1, fderiv ℝ g (x + (s * h) • e) e := by
      have hcongr : ∀ s : ℝ, fderiv ℝ g (x + s • (h • e)) (h • e) =
          h * fderiv ℝ g (x + (s * h) • e) e := fun s ↦ by
        rw [map_smul, smul_eq_mul, smul_smul]
      simp_rw [hcongr]
      rw [intervalIntegral.integral_const_mul]
    rw [hseg, hsmul, mul_div_cancel_left₀ _ hh.ne']
  have h0 : ∀ x : E, |(g (x + h • e) - g x) / h| ≤ B₁ := fun x ↦ by
    rw [hint_eq x, ← Real.norm_eq_abs]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := B₁) (f := fun s ↦ fderiv ℝ g (x + (s * h) • e) e) fun s _ ↦ by
        calc ‖fderiv ℝ g (x + (s * h) • e) e‖
            ≤ ‖fderiv ℝ g (x + (s * h) • e)‖ * ‖e‖ := (fderiv ℝ g _).le_opNorm e
          _ ≤ B₁ * 1 := mul_le_mul (hg1 _) he.le (norm_nonneg _) hB₁
          _ = B₁ := mul_one B₁
    simpa [abs_of_nonneg (show (0 : ℝ) ≤ 1 - 0 by norm_num)] using hle
  have hfd_lip : ∀ x y : E, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ B₂ * dist x y := fun x y ↦ by
    have hbd := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fderiv ℝ g) (s := univ)
      (fun z _ ↦ (hfd_cd1.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt)
      (fun z _ ↦ hg2 z) convex_univ (mem_univ y) (mem_univ x)
    simpa only [dist_eq_norm] using hbd
  have h1 : ∀ x y : E,
      |(g (x + h • e) - g x) / h - (g (y + h • e) - g y) / h| ≤ B₂ * dist x y := fun x y ↦ by
    rw [hint_eq x, hint_eq y]
    have hci : ∀ z : E, Continuous (fun s : ℝ ↦ fderiv ℝ g (z + (s * h) • e) e) := fun z ↦
      ((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp
        (hfd_cont.comp (continuous_const.add ((continuous_id.mul continuous_const).smul
          continuous_const))))
    rw [← intervalIntegral.integral_sub ((hci x).intervalIntegrable 0 1)
      ((hci y).intervalIntegrable 0 1), ← Real.norm_eq_abs]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := B₂ * dist x y)
      (f := fun s ↦ fderiv ℝ g (x + (s * h) • e) e - fderiv ℝ g (y + (s * h) • e) e) fun s _ ↦ by
        have hsub : fderiv ℝ g (x + (s * h) • e) e - fderiv ℝ g (y + (s * h) • e) e =
            (fderiv ℝ g (x + (s * h) • e) - fderiv ℝ g (y + (s * h) • e)) e := rfl
        rw [hsub]
        calc ‖(fderiv ℝ g (x + (s * h) • e) - fderiv ℝ g (y + (s * h) • e)) e‖
            ≤ ‖fderiv ℝ g (x + (s * h) • e) - fderiv ℝ g (y + (s * h) • e)‖ * ‖e‖ :=
              ContinuousLinearMap.le_opNorm _ e
          _ ≤ (B₂ * dist (x + (s * h) • e) (y + (s * h) • e)) * 1 :=
              mul_le_mul (hfd_lip _ _) he.le (norm_nonneg _) (mul_nonneg hB₂ dist_nonneg)
          _ = B₂ * dist x y := by rw [dist_add_right, mul_one]
    simpa [abs_of_nonneg (show (0 : ℝ) ≤ 1 - 0 by norm_num)] using hle
  exact holderSpace_of_bounded_lipschitz hα hB₁ hB₂ h0 h1

/-- Derivative and Hessian formulas for a coordinate difference quotient of a `C²` function. -/
private theorem diffQuot_contDiff_fderiv_hessian {N : ℕ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 2 u)
    (v : EuclideanSpace ℝ (Fin N)) {h : ℝ} (_hh : h ≠ 0) :
    let w : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (u (x + v) - u x) / h
    ContDiff ℝ 2 w ∧
    (∀ x, fderiv ℝ w x = h⁻¹ • (fderiv ℝ u (x + v) - fderiv ℝ u x)) ∧
    (∀ x i j, euclidHessian w x i j =
      (euclidHessian u (x + v) i j - euclidHessian u x i j) / h) := by
  intro w
  have hw_eq : w = fun x ↦ h⁻¹ * (u (x + v) - u x) := by ext x; simp [w, div_eq_inv_mul]
  have hshift : ContDiff ℝ 2 (fun x ↦ u (x + v)) := hu.comp (contDiff_id.add contDiff_const)
  have hw_cd : ContDiff ℝ 2 w := by
    rw [hw_eq]; exact contDiff_const.mul (hshift.sub hu)
  have hfd_shift : ∀ x, fderiv ℝ (fun y ↦ u (y + v)) x = fderiv ℝ u (x + v) := fun x ↦ by
    have h1 := (hu.differentiable (by norm_num) (x + v)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const v)
    simpa [Function.comp_def, ContinuousLinearMap.comp_id] using h1.fderiv
  have hfd_w : ∀ x, fderiv ℝ w x = h⁻¹ • (fderiv ℝ u (x + v) - fderiv ℝ u x) := fun x ↦ by
    have h1 : HasFDerivAt (fun y ↦ u (y + v)) (fderiv ℝ u (x + v)) x := by
      rw [← hfd_shift x]; exact (hshift.differentiable (by norm_num) x).hasFDerivAt
    have h2 : HasFDerivAt u (fderiv ℝ u x) x := (hu.differentiable (by norm_num) x).hasFDerivAt
    have h3 : HasFDerivAt w (h⁻¹ • (fderiv ℝ u (x + v) - fderiv ℝ u x)) x := by
      rw [hw_eq]; exact (h1.fun_sub h2).const_mul h⁻¹
    exact h3.fderiv
  have hhess_w : ∀ x i j, euclidHessian w x i j =
      (euclidHessian u (x + v) i j - euclidHessian u x i j) / h := fun x i j ↦ by
    have hfd_u_cd : ContDiff ℝ 1 (fderiv ℝ u) := ((contDiff_succ_iff_fderiv (n := 1)).mp hu).2.2
    have hfd_u_diff : ∀ z, DifferentiableAt ℝ (fderiv ℝ u) z := fun z ↦
      hfd_u_cd.differentiable one_ne_zero z
    have hpart : (fun y ↦ fderiv ℝ w y (EuclideanSpace.single j 1)) =
        fun y ↦ h⁻¹ * (fderiv ℝ u (y + v) (EuclideanSpace.single j 1) -
          fderiv ℝ u y (EuclideanSpace.single j 1)) := by
      ext y; rw [hfd_w y]; simp [smul_eq_mul]
    rw [euclidHessian_apply, hpart]
    have hpart_cd : ContDiff ℝ 1 (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp hfd_u_cd
    have hda1 : HasFDerivAt (fun y ↦ fderiv ℝ u (y + v) (EuclideanSpace.single j 1))
        (fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) (x + v)) x := by
      have hc := (hpart_cd.differentiable one_ne_zero (x + v)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).add_const v)
      simpa [Function.comp_def, ContinuousLinearMap.comp_id] using hc
    have hda2 : HasFDerivAt (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1))
        (fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x) x :=
      (hpart_cd.differentiable one_ne_zero x).hasFDerivAt
    have hda := (hda1.fun_sub hda2).const_mul h⁻¹
    rw [hda.fderiv]
    simp only [smul_apply, sub_apply, smul_eq_mul, euclidHessian_apply, div_eq_inv_mul]
  exact ⟨hw_cd, hfd_w, hhess_w⟩

/-- Qualitative membership of a coordinate difference quotient of `u ∈ C2HolderSpace α` in
`C2HolderSpace α`, for any fixed `h > 0`. -/
theorem exists_c2HolderSpace_diffQuot {N : ℕ} {α : ℝ≥0}
    (u : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) {h : ℝ} (hh : 0 < h) :
    ∃ w : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ,
      ∀ x, w x = (u (x + v) - u x) / h := by
  let wFun : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (u (x + v) - u x) / h
  obtain ⟨hw_cd, hfd_w, hhess_w⟩ := diffQuot_contDiff_fderiv_hessian u.contDiff_two v hh.ne'
  have hbd := hessianMatrix_bounds_of_c2HolderSpace u
  set B : ℝ := 2 * ‖u‖ / h
  have hB_nn : 0 ≤ B := by positivity
  have h0 : ∀ x, |wFun x| ≤ B := fun x ↦ by
    dsimp only [wFun, B]
    rw [abs_div, abs_of_pos hh]
    exact div_le_div_of_nonneg_right
      ((abs_sub _ _).trans (by linarith [hbd.1 (x + v), hbd.1 x])) hh.le
  have h1 : ∀ x i, |fderiv ℝ wFun x (EuclideanSpace.single i 1)| ≤ B := fun x i ↦ by
    rw [hfd_w x]; simp only [smul_apply, sub_apply, smul_eq_mul]
    rw [← div_eq_inv_mul, abs_div, abs_of_pos hh]
    exact div_le_div_of_nonneg_right
      ((abs_sub _ _).trans (by linarith [hbd.2.1 (x + v) i, hbd.2.1 x i])) hh.le
  have h2 : ∀ x i j, |euclidHessian wFun x i j| ≤ B := fun x i j ↦ by
    rw [hhess_w x i j, abs_div, abs_of_pos hh]
    exact div_le_div_of_nonneg_right
      ((abs_sub _ _).trans (by linarith [hbd.2.2.1 (x + v) i j, hbd.2.2.1 x i j])) hh.le
  have hH : ∀ x y i j,
      |euclidHessian wFun x i j - euclidHessian wFun y i j| ≤ B * dist x y ^ (α : ℝ) :=
      fun x y i j ↦ by
    rw [hhess_w x i j, hhess_w y i j]
    have hsplit : (euclidHessian (u : EuclideanSpace ℝ (Fin N) → ℝ) (x + v) i j -
          euclidHessian (u : EuclideanSpace ℝ (Fin N) → ℝ) x i j) / h -
        (euclidHessian (u : EuclideanSpace ℝ (Fin N) → ℝ) (y + v) i j -
          euclidHessian (u : EuclideanSpace ℝ (Fin N) → ℝ) y i j) / h =
        ((euclidHessian (u : EuclideanSpace ℝ (Fin N) → ℝ) (x + v) i j -
            euclidHessian (u : EuclideanSpace ℝ (Fin N) → ℝ) (y + v) i j) -
          (euclidHessian (u : EuclideanSpace ℝ (Fin N) → ℝ) x i j -
            euclidHessian (u : EuclideanSpace ℝ (Fin N) → ℝ) y i j)) / h := by ring
    rw [hsplit, abs_div, abs_of_pos hh]
    have hbd1 := hbd.2.2.2 (x + v) (y + v) i j
    rw [dist_add_right] at hbd1
    have hbd2 := hbd.2.2.2 x y i j
    calc |(euclidHessian (u : EuclideanSpace ℝ (Fin N) → ℝ) (x + v) i j -
              euclidHessian (u : EuclideanSpace ℝ (Fin N) → ℝ) (y + v) i j) -
            (euclidHessian (u : EuclideanSpace ℝ (Fin N) → ℝ) x i j -
              euclidHessian (u : EuclideanSpace ℝ (Fin N) → ℝ) y i j)| / h
        ≤ (‖u‖ * dist x y ^ (α : ℝ) + ‖u‖ * dist x y ^ (α : ℝ)) / h :=
          div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hbd1 hbd2)) hh.le
      _ = B * dist x y ^ (α : ℝ) := by dsimp only [B]; ring
  obtain ⟨wH, hwH_eq, -⟩ :=
    exists_c2HolderSpace_of_entry_bounds (α := α) hw_cd hB_nn hB_nn hB_nn hB_nn h0 h1 h2 hH
  exact ⟨wH, hwH_eq⟩

end SolverHelpers

/-! ### 2. Global $C^{2,\alpha_0}$ Existence via the Continuity Method -/

section ContinuityMethod

/-- **Global $C^{2,\alpha_0}$ nonlinear $k$-Hessian solver** on $\mathbb{R}^{n+1}$ via the method
of continuity on $t \in [0, 1]$. -/
theorem exists_global_c2alpha_kHessian_solution {n k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {ε γ₀ Mc Mq Mf Lc Lq Lf C2c C2q C2f : ℝ}
    (hε : 0 < ε) (hγ₀ : 0 < γ₀)
    (hMc : 0 ≤ Mc) (hMq : 0 ≤ Mq) (hMf : 0 ≤ Mf)
    (hLc : 0 ≤ Lc) (hLq : 0 ≤ Lq) (hLf : 0 ≤ Lf)
    (hC2c : 0 ≤ C2c) (hC2q : 0 ≤ C2q) (hC2f : 0 ≤ C2f)
    (c q f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hc_lo : ∀ x, γ₀ ≤ c x)
    (hf_lo : ∀ x, (Nat.choose (n + 1) k : ℝ) ^ ((k : ℝ)⁻¹) * ε ≤ f x)
    (hc0 : ∀ x, |c x| ≤ Mc) (hc1 : ∀ x y, |c x - c y| ≤ Lc * dist x y)
    (hc2 : ∀ x γ h, ‖γ‖ = 1 → 0 < h →
      |(c (x + h • γ) - 2 * c x + c (x - h • γ)) / h ^ 2| ≤ C2c)
    (hq0 : ∀ x, |q x| ≤ Mq) (hq1 : ∀ x y, |q x - q y| ≤ Lq * dist x y)
    (hq2 : ∀ x γ h, ‖γ‖ = 1 → 0 < h →
      |(q (x + h • γ) - 2 * q x + q (x - h • γ)) / h ^ 2| ≤ C2q)
    (hf0 : ∀ x, |f x| ≤ Mf) (hf1 : ∀ x y, |f x - f y| ≤ Lf * dist x y)
    (hf2 : ∀ x γ h, ‖γ‖ = 1 → 0 < h →
      |(f (x + h • γ) - 2 * f x + f (x - h • γ)) / h ^ 2| ≤ C2f) :
    ∃ (α₀ : ℝ≥0) (M_A : ℝ), 0 < α₀ ∧ α₀ < 1 ∧ 0 ≤ M_A ∧
      ∃ u : C2HolderSpace α₀ (EuclideanSpace ℝ (Fin (n + 1))) ℝ,
        (∀ x, euclidHessian (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x +
          (ε - c x * u x + q x) • 1 ∈ kHessianCompactSet k ε M_A) ∧
        (∀ x, kHessianRpow k (euclidHessian (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x +
          (ε - c x * u x + q x) • 1) = f x) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  set ck : ℝ := (Nat.choose (n + 1) k : ℝ) ^ ((k : ℝ)⁻¹)
  obtain ⟨M₀, M₁, M₂, M_A, lam₀, Lam₀, C_H, α₀, hM₀, hM₁, hM₂, hMA, -, -, hCH, hα₀, hα₀1,
    hapriori⟩ :=
    exists_uniform_c2alpha_apriori_kHessian (N := n + 1) hk1 hkN hε hγ₀ hMc hMq hMf hLc hLq hLf
      hC2c hC2q hC2f
  obtain ⟨cH, hcH_eq, -⟩ := holderSpace_of_bounded_lipschitz hα₀1.le hMc hLc hc0 hc1
  obtain ⟨qH, hqH_eq, -⟩ := holderSpace_of_bounded_lipschitz hα₀1.le hMq hLq hq0 hq1
  obtain ⟨fH, hfH_eq, -⟩ := holderSpace_of_bounded_lipschitz hα₀1.le hMf hLf hf0 hf1
  have hapr : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : C2HolderSpace α₀ E ℝ,
      (∀ x, IsKAdmissibleMatrix k
        (euclidHessian (u : E → ℝ) x + (ε - c x * u x + t * q x) • 1)) →
      (∀ x, kHessianRpow k (euclidHessian (u : E → ℝ) x + (ε - c x * u x + t * q x) • 1) =
        (1 - t) * (ck * ε) + t * f x) →
      (∀ x, |u x| ≤ M₀) ∧
      (∀ x (i : Fin (n + 1)), |fderiv ℝ (u : E → ℝ) x (EuclideanSpace.single i 1)| ≤ M₁) ∧
      (∀ x (i j : Fin (n + 1)), |euclidHessian (u : E → ℝ) x i j| ≤ M₂) ∧
      (∀ x, euclidHessian (u : E → ℝ) x + (ε - c x * u x + t * q x) • 1 ∈
        kHessianCompactSet k ε M_A) ∧
      (∀ x y (i j : Fin (n + 1)),
        |euclidHessian (u : E → ℝ) x i j - euclidHessian (u : E → ℝ) y i j| ≤
          C_H * dist x y ^ (α₀ : ℝ)) := fun t ht u hadm heq ↦ by
    have hbdd : Bornology.IsBounded (range (u : E → ℝ)) := by
      refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := ‖u‖)).subset ?_
      rintro _ ⟨x, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact (hessianMatrix_bounds_of_c2HolderSpace u).1 x
    exact hapriori c q f hc_lo hf_lo hc0 hc1 hc2 hq0 hq1 hq2 hf0 hf1 hf2 t ht u
      u.contDiff_two hbdd hadm heq
  let S : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) 1 ∧
    ∃ u : C2HolderSpace α₀ E ℝ,
      (∀ x, IsKAdmissibleMatrix k
        (euclidHessian (u : E → ℝ) x + (ε - c x * u x + t * q x) • 1)) ∧
      (∀ x, kHessianRpow k (euclidHessian (u : E → ℝ) x + (ε - c x * u x + t * q x) • 1) =
        (1 - t) * (ck * ε) + t * f x)}
  -- Step 1: `0 ∈ S` with trivial solution `u = 0`.
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, 0, fun x ↦ ?_, fun x ↦ ?_⟩
    · have h0h : euclidHessian ((0 : C2HolderSpace α₀ E ℝ) : E → ℝ) x = 0 := by
        ext i j
        have hbd := (hessianMatrix_bounds_of_c2HolderSpace (0 : C2HolderSpace α₀ E ℝ)).2.2.1 x i j
        rw [norm_zero] at hbd
        exact abs_nonpos_iff.mp hbd
      rw [h0h, C2HolderSpace.zero_apply, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
      exact (isStrictKAdmissibleMatrix_smul_one hkN hε).isKAdmissibleMatrix
    · have h0h : euclidHessian ((0 : C2HolderSpace α₀ E ℝ) : E → ℝ) x = 0 := by
        ext i j
        have hbd := (hessianMatrix_bounds_of_c2HolderSpace (0 : C2HolderSpace α₀ E ℝ)).2.2.1 x i j
        rw [norm_zero] at hbd
        exact abs_nonpos_iff.mp hbd
      rw [h0h, C2HolderSpace.zero_apply, mul_zero, zero_mul, sub_zero, add_zero, zero_add,
        sub_zero, one_mul, zero_mul, add_zero]
      exact kHessianRpow_smul_one hk1 hkN hε.le
  -- Step 2: `Subtype.val ⁻¹' S` is open in `Icc (0 : ℝ) 1`.
  let T : Set (Set.Icc (0 : ℝ) 1) := Subtype.val ⁻¹' S
  have hT_open : IsOpen T := by
    rw [Metric.isOpen_iff]
    rintro ⟨t₀, ht₀_Icc⟩ ht₀_mem
    obtain ⟨-, u₀, hu₀_adm, hu₀_eq⟩ := ht₀_mem
    have hu₀_K := (hapr t₀ ht₀_Icc u₀ hu₀_adm hu₀_eq).2.2.2.1
    obtain ⟨δ_t, hδ_t_pos, hball⟩ := exists_open_ball_solution_kHessian hk1 hkN hε hγ₀ hα₀ hα₀1
      cH qH fH (fun x ↦ by rw [hcH_eq]; exact hc_lo x) u₀
      (fun x ↦ by simpa only [hcH_eq, hqH_eq] using hu₀_K x)
      (fun x ↦ by simpa only [hcH_eq, hqH_eq, hfH_eq] using hu₀_eq x)
    refine ⟨δ_t, hδ_t_pos, fun ⟨t, ht_Icc⟩ ht_ball ↦ ?_⟩
    have hlt : |t - t₀| < δ_t := by simpa [Subtype.dist_eq, Real.dist_eq] using ht_ball
    obtain ⟨u, hu_adm, hu_eq⟩ := hball t hlt
    exact ⟨ht_Icc, u, fun x ↦ by simpa only [hcH_eq, hqH_eq] using hu_adm x,
      fun x ↦ by simpa only [hcH_eq, hqH_eq, hfH_eq] using hu_eq x⟩
  -- Step 3: `S` is closed in `ℝ`, hence `T` is closed in `Icc (0 : ℝ) 1`.
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro ts t hts_mem hts_tend
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 :=
      isClosed_Icc.mem_of_tendsto hts_tend (Eventually.of_forall fun m ↦ (hts_mem m).1)
    choose us hus_adm hus_eq using fun m ↦ (hts_mem m).2
    have hbounds := fun m ↦ hapr (ts m) (hts_mem m).1 (us m) (hus_adm m) (hus_eq m)
    obtain ⟨φ, hφ_mono, uLim, huLim_cd, huLim0, huLim1, huLim2, huLimH, hunif⟩ :=
      exists_subseq_tendsto_c2_on_compact hα₀ hM₀ hM₁ hM₂ hCH.le
        (fun m ↦ (us m : E → ℝ)) (fun m ↦ (us m).contDiff_two)
        (fun m ↦ (hbounds m).1) (fun m ↦ (hbounds m).2.1)
        (fun m ↦ (hbounds m).2.2.1) (fun m ↦ (hbounds m).2.2.2.2)
    obtain ⟨uH, huH_eq, -⟩ :=
      exists_c2HolderSpace_of_entry_bounds (α := α₀) huLim_cd hM₀ hM₁ hM₂ hCH.le
        huLim0 huLim1 huLim2 huLimH
    have huH_fn : (uH : E → ℝ) = uLim := funext huH_eq
    have hts_φ : Tendsto (fun m ↦ ts (φ m)) atTop (𝓝 t) :=
      hts_tend.comp hφ_mono.tendsto_atTop
    have hmat_tend : ∀ x : E,
        Tendsto (fun m ↦ euclidHessian (us (φ m) : E → ℝ) x +
          (ε - c x * us (φ m) x + ts (φ m) * q x) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
          atTop
          (𝓝 (euclidHessian (uH : E → ℝ) x +
            (ε - c x * uH x + t * q x) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))) := by
      intro x
      rw [huH_fn]
      change Tendsto (fun m i j ↦ (euclidHessian (us (φ m) : E → ℝ) x +
          (ε - c x * us (φ m) x + ts (φ m) * q x) •
            (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) i j)
        atTop
        (𝓝 fun i j ↦ (euclidHessian uLim x +
          (ε - c x * uLim x + t * q x) •
            (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) i j)
      rw [tendsto_pi_nhds]
      intro i
      rw [tendsto_pi_nhds]
      intro j
      have hx_mem : x ∈ Metric.closedBall (0 : E) ‖x‖ := by simp
      have htu := (hunif ‖x‖).1.tendsto_at hx_mem
      have hth := (hunif ‖x‖).2.2.2 i j |>.tendsto_at hx_mem
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs
      · simpa only [mul_one] using hth.add
          (((tendsto_const_nhds.sub (tendsto_const_nhds.mul htu)).add
            (hts_φ.mul tendsto_const_nhds)))
      · simpa only [mul_zero, add_zero] using hth
    have hmem_K : ∀ x : E,
        euclidHessian (uH : E → ℝ) x + (ε - c x * uH x + t * q x) • 1 ∈
          kHessianCompactSet k ε M_A := fun x ↦
      (isCompact_kHessianCompactSet ε M_A).isClosed.mem_of_tendsto (hmat_tend x)
        (Eventually.of_forall fun m ↦ (hbounds (φ m)).2.2.2.1 x)
    refine ⟨ht_Icc, uH, fun x ↦ (mem_kHessianCompactSet.mp (hmem_K x)).1, fun x ↦ ?_⟩
    have hstrict := isStrictKAdmissibleMatrix_of_mem_kHessianCompactSet hk1 hkN hε (hmem_K x)
    have hSk_pos : 0 < elemSymmMatrix k
        (euclidHessian (uH : E → ℝ) x + (ε - c x * uH x + t * q x) • 1) :=
      ((isStrictKAdmKW_iff k _).mp hstrict).2 k hk1 le_rfl
    have hF_cont : ContinuousAt (kHessianRpow (N := n + 1) k)
        (euclidHessian (uH : E → ℝ) x + (ε - c x * uH x + t * q x) • 1) := by
      have h1 : kHessianRpow (N := n + 1) k = fun M ↦ (elemSymmMatrix k M) ^ ((k : ℝ)⁻¹) :=
        funext fun M ↦ kHessianRpow_def k M
      rw [h1]
      exact (contDiff_elemSymmMatrix (r := 0) k).continuous.continuousAt.rpow_const
        (Or.inl hSk_pos.ne')
    have hlhs : Tendsto (fun m ↦ kHessianRpow k (euclidHessian (us (φ m) : E → ℝ) x +
          (ε - c x * us (φ m) x + ts (φ m) * q x) • 1)) atTop
        (𝓝 (kHessianRpow k (euclidHessian (uH : E → ℝ) x +
          (ε - c x * uH x + t * q x) • 1))) :=
      hF_cont.tendsto.comp (hmat_tend x)
    have hrhs : Tendsto (fun m ↦ (1 - ts (φ m)) * (ck * ε) + ts (φ m) * f x) atTop
        (𝓝 ((1 - t) * (ck * ε) + t * f x)) :=
      ((tendsto_const_nhds.sub hts_φ).mul tendsto_const_nhds).add (hts_φ.mul tendsto_const_nhds)
    have hseq_eq : (fun m ↦ kHessianRpow k (euclidHessian (us (φ m) : E → ℝ) x +
          (ε - c x * us (φ m) x + ts (φ m) * q x) • 1)) =
        fun m ↦ (1 - ts (φ m)) * (ck * ε) + ts (φ m) * f x :=
      funext fun m ↦ hus_eq (φ m) x
    rw [hseq_eq] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  have hT_closed : IsClosed T := hS_closed.preimage continuous_subtype_val
  -- Step 4: Connectedness of `Icc (0 : ℝ) 1` implies `1 ∈ S`.
  have hT_univ : T = univ := by
    have hconn : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
      Subtype.connectedSpace (isConnected_Icc zero_le_one)
    exact @IsClopen.eq_univ _ _ hconn.toPreconnectedSpace _
      ⟨hT_closed, hT_open⟩ ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, h0S⟩
  have h1S : (1 : ℝ) ∈ S := by
    have hmem : (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : Set.Icc (0 : ℝ) 1) ∈ T := by
      rw [hT_univ]; exact mem_univ _
    exact hmem
  obtain ⟨-, u, hu_adm, hu_eq⟩ := h1S
  have hu_K := (hapr 1 ⟨zero_le_one, le_rfl⟩ u hu_adm hu_eq).2.2.2.1
  refine ⟨α₀, M_A, hα₀, hα₀1, hMA, u, fun x ↦ ?_, fun x ↦ ?_⟩
  · simpa only [one_mul] using hu_K x
  · simpa only [one_mul, sub_self, zero_mul, zero_add] using hu_eq x

end ContinuityMethod

/-! ### 3. $C^3$ Regularity Bootstrap via Difference Quotients & Global Schauder -/

section C3Bootstrap

/-- **$C^3$ regularity bootstrap**: any global $C^{2,\alpha_0}$ solution of
$F_k(D^2 u + (\varepsilon - c u + q) I) = f$ with matrix field in `kHessianCompactSet k ε M_A`
and globally $C^2$-bounded $(c, q, f)$ with $c \ge \gamma_0 > 0$ satisfies `ContDiff ℝ 3 u`. -/
theorem contDiff_three_of_c2alpha_kHessian_solution {n k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {ε γ₀ M_A B₀ B₁ B₂ : ℝ} (hε : 0 < ε) (hγ₀ : 0 < γ₀)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    {α₀ : ℝ≥0} (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    (c q f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hc_cd : ContDiff ℝ 2 c) (hq_cd : ContDiff ℝ 2 q) (hf_cd : ContDiff ℝ 2 f)
    (hc_lo : ∀ x, γ₀ ≤ c x)
    (hc0 : ∀ x, |c x| ≤ B₀) (hc1 : ∀ x, ‖fderiv ℝ c x‖ ≤ B₁)
    (hc2 : ∀ x, ‖fderiv ℝ (fderiv ℝ c) x‖ ≤ B₂)
    (hq0 : ∀ x, |q x| ≤ B₀) (hq1 : ∀ x, ‖fderiv ℝ q x‖ ≤ B₁)
    (hq2 : ∀ x, ‖fderiv ℝ (fderiv ℝ q) x‖ ≤ B₂)
    (hf1 : ∀ x, ‖fderiv ℝ f x‖ ≤ B₁) (hf2 : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B₂)
    (u : C2HolderSpace α₀ (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (hu_K : ∀ x, euclidHessian (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x +
      (ε - c x * u x + q x) • 1 ∈ kHessianCompactSet k ε M_A)
    (hu_eq : ∀ x, kHessianRpow k (euclidHessian (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x +
      (ε - c x * u x + q x) • 1) = f x) :
    ContDiff ℝ 3 (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let V := Fin (n + 1) → Fin (n + 1) → ℝ
  -- Build `HolderSpace α₀` representatives of `c, q, u` and the compact convex set `K` in Pi-space.
  have hlip_of_fd : ∀ {g : E → ℝ}, ContDiff ℝ 2 g → (∀ x, ‖fderiv ℝ g x‖ ≤ B₁) →
      ∀ x y, |g x - g y| ≤ B₁ * dist x y := fun hg hfd x y ↦ by
    have hbd := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (s := univ)
      (fun z _ ↦ (hg.differentiable (by norm_num) z).hasFDerivAt.hasFDerivWithinAt)
      (fun z _ ↦ hfd z) convex_univ (mem_univ y) (mem_univ x)
    simpa only [Real.norm_eq_abs, dist_eq_norm] using hbd
  obtain ⟨cH, hcH_eq, -⟩ :=
    holderSpace_of_bounded_lipschitz hα₀1.le hB₀ hB₁ hc0 (hlip_of_fd hc_cd hc1)
  obtain ⟨qH, hqH_eq, -⟩ :=
    holderSpace_of_bounded_lipschitz hα₀1.le hB₀ hB₁ hq0 (hlip_of_fd hq_cd hq1)
  let uH : HolderSpace α₀ E ℝ := c2ToHolderSpace hα₀1.le u
  have huH_eq : ∀ x, uH x = u x := fun x ↦ c2ToHolderSpace_apply hα₀1.le u x
  let A : E → V := kHessianMatPi cH qH ε 1 u
  let K : Set V := (matrixOfCLM (n + 1)) ⁻¹' kHessianCompactSet k ε M_A
  have hK_comp : IsCompact K := isCompact_preimage_kHessianCompactSet ε M_A
  have hK_conv : Convex ℝ K := convex_preimage_kHessianCompactSet hk1 hkN ε M_A
  have hK_strict : ∀ M ∈ K, IsStrictKAdmKW k (Matrix.of M) := fun M hM ↦ by
    have hM' : Matrix.of M ∈ kHessianCompactSet k ε M_A := by
      simpa only [K, Set.mem_preimage, matrixOfCLM_apply] using hM
    exact isStrictKAdmissibleMatrix_of_mem_kHessianCompactSet hk1 hkN hε hM'
  have hK_pos : ∀ M ∈ K, 0 < elemSymmMatrix k (Matrix.of M) := fun M hM ↦
    ((isStrictKAdmKW_iff k _).mp (hK_strict M hM)).2 k hk1 le_rfl
  have hA_K : ∀ x, A x ∈ K := fun x ↦ by
    have hmem : Matrix.of (A x) ∈ kHessianCompactSet k ε M_A := by
      rw [matrixOf_kHessianMatPi]
      simpa only [hcH_eq, hqH_eq, one_mul] using hu_K x
    simpa only [K, Set.mem_preimage, matrixOfCLM_apply] using hmem
  -- Global derivative, Lipschitz, and uniform ellipticity constants of `kHessianRpowGrad` on `K`.
  obtain ⟨D2F, L₂, -, hD2F_has, -, hL₂, -⟩ :=
    exists_deriv_bounds_kHessianRpowPi_on_compact hK_comp hK_conv hK_pos
  have hDF_cont : ContinuousOn (kHessianRpowGradPi (N := n + 1) k) K := fun M hM ↦
    (hD2F_has M hM).continuousAt.continuousWithinAt
  have hDF_lip : ∀ M₁ ∈ K, ∀ M₂ ∈ K,
      ‖kHessianRpowGradPi k M₁ - kHessianRpowGradPi k M₂‖ ≤ (L₂ : ℝ) * ‖M₁ - M₂‖ :=
    fun M₁ hM₁ M₂ hM₂ ↦
      Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun M hM ↦ (hD2F_has M hM).hasFDerivWithinAt) hL₂ hK_conv hM₂ hM₁
  obtain ⟨C_DF, hC_DF⟩ := hK_comp.exists_bound_of_continuousOn hDF_cont
  let M_DF : ℝ≥0 := ⟨max C_DF 0, le_max_right _ _⟩
  have hDF_bd : ∀ M ∈ K, ‖kHessianRpowGradPi k M‖ ≤ M_DF := fun M hM ↦
    (hC_DF M hM).trans (le_max_left _ _)
  obtain ⟨lam₀, Lam₀, hlam₀, hlam₀Lam₀, hK_ell⟩ :=
    exists_uniform_ellipticity_kHessianRpowGrad_on_compact (N := n + 1) hk1 hkN
      (isCompact_kHessianCompactSet ε M_A)
      (fun M hM ↦ isStrictKAdmissibleMatrix_of_mem_kHessianCompactSet hk1 hkN hε hM)
  let H_A : ℝ≥0 := ⟨(1 + 3 * ‖cH‖) * ‖u‖ + |(1 : ℝ)| * ‖qH‖, by positivity⟩
  have hA_hol : HolderWith H_A α₀ A := holderWith_kHessianMatPi hα₀1.le cH qH ε 1 u
  -- Global `h`-independent Schauder constant.
  set M_a : ℝ := (M_DF : ℝ) + (L₂ : ℝ) * (H_A : ℝ)
  have hM_a_nn : 0 ≤ M_a := by positivity
  set M_coeff : ℝ := max M_a (((n + 1 : ℕ) : ℝ) * M_a * (2 * ‖cH‖))
  have hM_coeff_nn : 0 ≤ M_coeff := le_trans hM_a_nn (le_max_left _ _)
  obtain ⟨C_coer, hC_coer_pos, hSchauder⟩ :=
    exists_norm_c2HolderSpace_le_c2HolderEllipticOperatorL (n := n) hα₀ hα₀1 lam₀ Lam₀
      hM_coeff_nn hγ₀
  set M_dq : ℝ := B₁ + max (2 * B₁) B₂
  have hM_dq_nn : 0 ≤ M_dq := by positivity
  set M_rhs : ℝ := M_dq + ((n + 1 : ℕ) : ℝ) * M_a * (M_dq * ‖uH‖ + M_dq)
  have hM_rhs_nn : 0 ≤ M_rhs := by positivity
  set M_unif : ℝ := C_coer * M_rhs
  have hM_unif_nn : 0 ≤ M_unif := mul_nonneg hC_coer_pos.le hM_rhs_nn
  -- Main step: show every coordinate partial `∂_l u` is `ContDiff ℝ 2`.
  have hpart_cd2 : ∀ l : Fin (n + 1),
      ContDiff ℝ 2 (fun x : E ↦ fderiv ℝ (u : E → ℝ) x (EuclideanSpace.single l 1)) := by
    intro l
    let e : E := EuclideanSpace.single l 1
    -- For every `h > 0`, construct `w_h ∈ C2HolderSpace α₀` with `‖w_h‖ ≤ M_unif`.
    have hstep_bound : ∀ h : ℝ, 0 < h →
        ∃ w : C2HolderSpace α₀ E ℝ,
          (∀ x, w x = (u (x + h • e) - u x) / h) ∧ ‖w‖ ≤ M_unif := fun h hh ↦ by
      obtain ⟨w, hw_eq⟩ := exists_c2HolderSpace_diffQuot u (h • e) hh
      obtain ⟨cShift, hcShift_eq, hcShift_norm⟩ := exists_holderSpace_translate cH (h • e)
      obtain ⟨dfH, hdfH_eq, hdfH_norm⟩ :=
        exists_holderSpace_diffQuot_le (α := α₀) hα₀1.le hf_cd hB₁ hB₂ hf1 hf2 l hh
      obtain ⟨dcH, hdcH_eq, hdcH_norm⟩ :=
        exists_holderSpace_diffQuot_le (α := α₀) hα₀1.le hc_cd hB₁ hB₂ hc1 hc2 l hh
      obtain ⟨dqH, hdqH_eq, hdqH_norm⟩ :=
        exists_holderSpace_diffQuot_le (α := α₀) hα₀1.le hq_cd hB₁ hB₂ hq1 hq2 l hh
      -- Averaged elliptic coefficients along segment `A(x) → A(x + h • e)`.
      let Mseg : E → ℝ → V := fun x s ↦ A x + s • (A (x + h • e) - A x)
      have hMseg_K : ∀ x (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → Mseg x s ∈ K := fun x s hs ↦ by
        have hcomb : Mseg x s = (1 - s) • A x + s • A (x + h • e) := by
          dsimp only [Mseg]; rw [sub_smul, one_smul, smul_sub]; abel
        rw [hcomb]
        exact hK_conv (hA_K x) (hA_K (x + h • e)) (sub_nonneg.mpr hs.2) hs.1 (by ring)
      have hMseg_cont_s : ∀ x : E, Continuous (Mseg x) := fun x ↦
        continuous_const.add (continuous_id.smul continuous_const)
      have hMseg_hol_x : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x y : E,
          ‖Mseg x s - Mseg y s‖ ≤ (H_A : ℝ) * dist x y ^ (α₀ : ℝ) := fun s hs x y ↦ by
        have hcomb : Mseg x s - Mseg y s =
            (1 - s) • (A x - A y) + s • (A (x + h • e) - A (y + h • e)) := by
          funext i j
          change (A x i j + s * (A (x + h • e) i j - A x i j)) -
              (A y i j + s * (A (y + h • e) i j - A y i j)) =
            (1 - s) * (A x i j - A y i j) + s * (A (x + h • e) i j - A (y + h • e) i j)
          ring
        rw [hcomb]
        have h1 : ‖(1 - s) • (A x - A y)‖ ≤ (1 - s) * ((H_A : ℝ) * dist x y ^ (α₀ : ℝ)) := by
          rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
          exact mul_le_mul_of_nonneg_left
            (by simpa [dist_eq_norm] using hA_hol.dist_le x y) (sub_nonneg.mpr hs.2)
        have h2 : ‖s • (A (x + h • e) - A (y + h • e))‖ ≤
            s * ((H_A : ℝ) * dist x y ^ (α₀ : ℝ)) := by
          rw [norm_smul, Real.norm_of_nonneg hs.1]
          exact mul_le_mul_of_nonneg_left
            (by simpa [dist_eq_norm, dist_add_right] using hA_hol.dist_le (x + h • e) (y + h • e))
            hs.1
        calc ‖(1 - s) • (A x - A y) + s • (A (x + h • e) - A (y + h • e))‖
            ≤ ‖(1 - s) • (A x - A y)‖ + ‖s • (A (x + h • e) - A (y + h • e))‖ := norm_add_le _ _
          _ ≤ (1 - s) * ((H_A : ℝ) * dist x y ^ (α₀ : ℝ)) +
              s * ((H_A : ℝ) * dist x y ^ (α₀ : ℝ)) := add_le_add h1 h2
          _ = (H_A : ℝ) * dist x y ^ (α₀ : ℝ) := by ring
      have hG_int : ∀ x : E, ∀ i j : Fin (n + 1),
          ContinuousOn (fun s : ℝ ↦ kHessianRpowGrad k (Matrix.of (Mseg x s)) i j)
            (Set.Icc 0 1) := fun x i j ↦ by
        have hDF_s : ContinuousOn (fun s ↦ kHessianRpowGradPi k (Mseg x s)) (Set.Icc 0 1) :=
          hDF_cont.comp (hMseg_cont_s x).continuousOn fun s hs ↦ hMseg_K x s hs
        rw [Metric.continuousOn_iff]
        intro s hs η hη
        obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousOn_iff.mp hDF_s s hs η hη
        refine ⟨δ, hδ, fun s' hs' hdist ↦ ?_⟩
        rw [Real.dist_eq]
        calc |kHessianRpowGrad k (Matrix.of (Mseg x s')) i j -
                kHessianRpowGrad k (Matrix.of (Mseg x s)) i j|
            ≤ ‖kHessianRpowGradPi k (Mseg x s') - kHessianRpowGradPi k (Mseg x s)‖ :=
              abs_kHessianRpowGrad_sub_le_opNorm _ _ i j
          _ = dist (kHessianRpowGradPi k (Mseg x s')) (kHessianRpowGradPi k (Mseg x s)) :=
              (dist_eq_norm _ _).symm
          _ < η := hδ_ball s' hs' hdist
      let aFun : Fin (n + 1) → Fin (n + 1) → E → ℝ := fun i j x ↦
        ∫ s in (0 : ℝ)..1, kHessianRpowGrad k (Matrix.of (Mseg x s)) i j
      have ha_bd : ∀ i j x, |aFun i j x| ≤ (M_DF : ℝ) := fun i j x ↦ by
        dsimp only [aFun]
        rw [← Real.norm_eq_abs]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (C := (M_DF : ℝ))
          (f := fun s ↦ kHessianRpowGrad k (Matrix.of (Mseg x s)) i j) fun s hs ↦ by
            have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by
              simpa [Set.uIoc_of_le (zero_le_one' ℝ)] using Set.Ioc_subset_Icc_self hs
            rw [Real.norm_eq_abs]
            exact (abs_kHessianRpowGrad_le_opNorm _ i j).trans (hDF_bd _ (hMseg_K x s hs'))
        simpa [abs_of_nonneg (show (0 : ℝ) ≤ 1 - 0 by norm_num)] using hle
      have ha_hol : ∀ i j, HolderWith (L₂ * H_A) α₀ (aFun i j) := fun i j ↦ by
        refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
        rw [Real.dist_eq]
        dsimp only [aFun]
        rw [← intervalIntegral.integral_sub
          ((hG_int x i j).intervalIntegrable_of_Icc zero_le_one)
          ((hG_int y i j).intervalIntegrable_of_Icc zero_le_one), ← Real.norm_eq_abs]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (C := ((L₂ * H_A : ℝ≥0) : ℝ) * dist x y ^ (α₀ : ℝ))
          (f := fun s ↦ kHessianRpowGrad k (Matrix.of (Mseg x s)) i j -
            kHessianRpowGrad k (Matrix.of (Mseg y s)) i j) fun s hs ↦ by
            have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by
              simpa [Set.uIoc_of_le (zero_le_one' ℝ)] using Set.Ioc_subset_Icc_self hs
            rw [Real.norm_eq_abs]
            calc |kHessianRpowGrad k (Matrix.of (Mseg x s)) i j -
                    kHessianRpowGrad k (Matrix.of (Mseg y s)) i j|
                ≤ ‖kHessianRpowGradPi k (Mseg x s) - kHessianRpowGradPi k (Mseg y s)‖ :=
                  abs_kHessianRpowGrad_sub_le_opNorm _ _ i j
              _ ≤ (L₂ : ℝ) * ‖Mseg x s - Mseg y s‖ :=
                  hDF_lip _ (hMseg_K x s hs') _ (hMseg_K y s hs')
              _ ≤ (L₂ : ℝ) * ((H_A : ℝ) * dist x y ^ (α₀ : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hMseg_hol_x s hs' x y) L₂.coe_nonneg
              _ = ((L₂ * H_A : ℝ≥0) : ℝ) * dist x y ^ (α₀ : ℝ) := by push_cast; ring
        simpa [abs_of_nonneg (show (0 : ℝ) ≤ 1 - 0 by norm_num)] using hle
      let aH : Fin (n + 1) → Fin (n + 1) → HolderSpace α₀ E ℝ := fun i j ↦
        holderSpaceOfBounds ((ha_hol i j).continuous hα₀)
          (fun x ↦ by rw [Real.norm_eq_abs]; exact ha_bd i j x) (ha_hol i j)
      have haH_apply : ∀ i j x, aH i j x = aFun i j x := fun i j x ↦
        holderSpaceOfBounds_apply _ _ _ x
      have haH_norm : ∀ i j, ‖aH i j‖ ≤ M_a := fun i j ↦ by
        simpa [M_a, NNReal.coe_mul] using norm_holderSpaceOfBounds_le ((ha_hol i j).continuous hα₀)
          (fun x ↦ by rw [Real.norm_eq_abs]; exact ha_bd i j x) (ha_hol i j)
      let trH : HolderSpace α₀ E ℝ := ∑ i : Fin (n + 1), aH i i
      have htrH_norm : ‖trH‖ ≤ ((n + 1 : ℕ) : ℝ) * M_a := by
        calc ‖trH‖ ≤ ∑ i : Fin (n + 1), ‖aH i i‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin (n + 1), M_a := Finset.sum_le_sum fun i _ ↦ haH_norm i i
          _ = ((n + 1 : ℕ) : ℝ) * M_a := by simp
      have htrH_ge1 : ∀ x, 1 ≤ trH x := fun x ↦ by
        have hsum : trH x =
            ∫ s in (0 : ℝ)..1, (kHessianRpowGrad k (Matrix.of (Mseg x s))).trace := by
          simp only [trH, HolderSpace.sum_apply, haH_apply, aFun, Matrix.trace, Matrix.diag_apply]
          rw [← intervalIntegral.integral_finsetSum fun i _ ↦
            (hG_int x i i).intervalIntegrable_of_Icc zero_le_one]
        rw [hsum]
        calc (1 : ℝ) = ∫ _s in (0 : ℝ)..1, (1 : ℝ) := by simp
          _ ≤ ∫ s in (0 : ℝ)..1, (kHessianRpowGrad k (Matrix.of (Mseg x s))).trace := by
              refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
                ((continuousOn_finsetSum _ fun i _ ↦ hG_int x i i).intervalIntegrable_of_Icc
                  zero_le_one)
                fun s hs ↦ one_le_trace_kHessianRpowGrad hk1 hkN (hK_strict _ (hMseg_K x s hs))
      let cCoeff : HolderSpace α₀ E ℝ := -(trH * cShift)
      have hcCoeff_norm : ‖cCoeff‖ ≤ M_coeff := by
        calc ‖cCoeff‖ = ‖trH * cShift‖ := norm_neg _
          _ ≤ ‖trH‖ * ‖cShift‖ := norm_mul_le trH cShift
          _ ≤ (((n + 1 : ℕ) : ℝ) * M_a) * (2 * ‖cH‖) :=
              mul_le_mul htrH_norm hcShift_norm (norm_nonneg _) (by positivity)
          _ ≤ M_coeff := le_max_right _ _
      have hcCoeff_neg : ∀ x, cCoeff x ≤ -γ₀ := fun x ↦ by
        simp only [cCoeff, HolderSpace.neg_apply, HolderSpace.mul_apply, hcShift_eq, hcH_eq]
        have h1 := htrH_ge1 x
        have h2 := hc_lo (x + h • e)
        nlinarith
      -- Uniform ellipticity of `aH`.
      have hEll :
          UniformlyEllipticOn univ (fun x : E ↦ Matrix.of fun i j ↦ aH i j x) lam₀ Lam₀ := by
        refine uniformlyEllipticOn_of_isHermitian_norm_bounds hlam₀ hlam₀Lam₀
          (fun x _ ↦ ?_) (fun x _ ξ ↦ ?_) (fun x _ ξ ↦ ?_)
        · ext i j
          simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply, haH_apply, aFun]
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by
            rwa [Set.uIcc_of_le (zero_le_one' ℝ)] at hs
          have hherm := kHessianRpowGrad_isHermitian k
            ((isStrictKAdmKW_iff k _).mp (hK_strict _ (hMseg_K x s hs'))).1
          have heq := congr_fun (congr_fun hherm i) j
          simpa only [Matrix.conjTranspose_apply, star_trivial] using heq
        · have hquad : ξ.ofLp ⬝ᵥ (Matrix.of fun i j ↦ aH i j x) *ᵥ ξ.ofLp =
              ∫ s in (0 : ℝ)..1,
                ξ.ofLp ⬝ᵥ kHessianRpowGrad k (Matrix.of (Mseg x s)) *ᵥ ξ.ofLp := by
            have h1 : ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
                ξ.ofLp ⬝ᵥ M *ᵥ ξ.ofLp = ∑ i, ∑ j, ξ.ofLp i * M i j * ξ.ofLp j := fun M ↦ by
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
            rw [h1]
            simp_rw [h1]
            rw [intervalIntegral.integral_finsetSum]
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [intervalIntegral.integral_finsetSum]
              · refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp only [Matrix.of_apply, haH_apply, aFun]
                rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
              · intro j _
                exact (((hG_int x i j).intervalIntegrable_of_Icc zero_le_one).const_mul _).mul_const
                  _
            · intro i _
              exact (continuousOn_finsetSum _ fun j _ ↦
                (continuousOn_const.mul (hG_int x i j)).mul continuousOn_const
                ).intervalIntegrable_of_Icc zero_le_one
          rw [hquad]
          have hξsq : ξ.ofLp ⬝ᵥ ξ.ofLp = ‖ξ‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          have hconst : lam₀ * ‖ξ‖ ^ 2 = ∫ _s in (0 : ℝ)..1, lam₀ * ‖ξ‖ ^ 2 := by simp
          rw [hconst]
          refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
            (by
              have h1 : (fun s ↦ ξ.ofLp ⬝ᵥ kHessianRpowGrad k (Matrix.of (Mseg x s)) *ᵥ ξ.ofLp) =
                  fun s ↦ ∑ i, ∑ j, ξ.ofLp i * kHessianRpowGrad k (Matrix.of (Mseg x s)) i j *
                    ξ.ofLp j := funext fun s ↦ by
                simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
              rw [h1]
              exact (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
                (continuousOn_const.mul (hG_int x i j)).mul continuousOn_const
                ).intervalIntegrable_of_Icc zero_le_one)
            fun s hs ↦ by
              have hM := hMseg_K x s hs
              have hM' : Matrix.of (Mseg x s) ∈ kHessianCompactSet k ε M_A := by
                simpa only [K, Set.mem_preimage, matrixOfCLM_apply] using hM
              rw [← hξsq]
              exact (hK_ell _ hM' ξ.ofLp).1
        · have hquad : ξ.ofLp ⬝ᵥ (Matrix.of fun i j ↦ aH i j x) *ᵥ ξ.ofLp =
              ∫ s in (0 : ℝ)..1,
                ξ.ofLp ⬝ᵥ kHessianRpowGrad k (Matrix.of (Mseg x s)) *ᵥ ξ.ofLp := by
            have h1 : ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
                ξ.ofLp ⬝ᵥ M *ᵥ ξ.ofLp = ∑ i, ∑ j, ξ.ofLp i * M i j * ξ.ofLp j := fun M ↦ by
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
            rw [h1]
            simp_rw [h1]
            rw [intervalIntegral.integral_finsetSum]
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [intervalIntegral.integral_finsetSum]
              · refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp only [Matrix.of_apply, haH_apply, aFun]
                rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
              · intro j _
                exact (((hG_int x i j).intervalIntegrable_of_Icc zero_le_one).const_mul _).mul_const
                  _
            · intro i _
              exact (continuousOn_finsetSum _ fun j _ ↦
                (continuousOn_const.mul (hG_int x i j)).mul continuousOn_const
                ).intervalIntegrable_of_Icc zero_le_one
          rw [hquad]
          have hξsq : ξ.ofLp ⬝ᵥ ξ.ofLp = ‖ξ‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          have hconst : Lam₀ * ‖ξ‖ ^ 2 = ∫ _s in (0 : ℝ)..1, Lam₀ * ‖ξ‖ ^ 2 := by simp
          rw [hconst]
          refine intervalIntegral.integral_mono_on zero_le_one
            (by
              have h1 : (fun s ↦ ξ.ofLp ⬝ᵥ kHessianRpowGrad k (Matrix.of (Mseg x s)) *ᵥ ξ.ofLp) =
                  fun s ↦ ∑ i, ∑ j, ξ.ofLp i * kHessianRpowGrad k (Matrix.of (Mseg x s)) i j *
                    ξ.ofLp j := funext fun s ↦ by
                simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
              rw [h1]
              exact (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
                (continuousOn_const.mul (hG_int x i j)).mul continuousOn_const
                ).intervalIntegrable_of_Icc zero_le_one)
            intervalIntegrable_const
            fun s hs ↦ by
              have hM := hMseg_K x s hs
              have hM' : Matrix.of (Mseg x s) ∈ kHessianCompactSet k ε M_A := by
                simpa only [K, Set.mem_preimage, matrixOfCLM_apply] using hM
              rw [← hξsq]
              exact (hK_ell _ hM' ξ.ofLp).2
      -- Identify `c2HolderEllipticOperatorL hα₀1.le aH 0 cCoeff w = dfH + trH * (dcH * uH - dqH)`.
      let rhsH : HolderSpace α₀ E ℝ := dfH + trH * (dcH * uH - dqH)
      have hL_eq : c2HolderEllipticOperatorL hα₀1.le aH 0 cCoeff w = rhsH := by
        ext x
        rw [c2HolderEllipticOperatorL_apply]
        have hF_seg := eq_integral_fderiv_segment hK_conv
          (fun M hM ↦ hasFDerivAt_kHessianRpowPi hk1 (hK_pos M hM))
          hDF_cont (hA_K x) (hA_K (x + h • e))
        have hFA : ∀ z, kHessianRpowPi k (A z) = f z := fun z ↦ by
          rw [kHessianRpowPi_apply, matrixOf_kHessianMatPi]
          simpa only [hcH_eq, hqH_eq, one_mul] using hu_eq z
        rw [hFA (x + h • e), hFA x] at hF_seg
        have hΔA_symm : ∀ i j, (A (x + h • e) - A x) j i = (A (x + h • e) - A x) i j := fun i j ↦ by
          have hherm : (Matrix.of (A (x + h • e) - A x)).IsHermitian := by
            have hof : Matrix.of (A (x + h • e) - A x) =
                Matrix.of (A (x + h • e)) - Matrix.of (A x) := rfl
            rw [hof]
            exact (isHermitian_kHessianMatPi cH qH ε 1 u (x + h • e)).sub
              (isHermitian_kHessianMatPi cH qH ε 1 u x)
          have heq := congr_fun (congr_fun hherm i) j
          simpa only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply] using heq
        have hF_sum : f (x + h • e) - f x =
            ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), aFun i j x * (A (x + h • e) - A x) i j := by
          rw [hF_seg]
          have htr : ∀ s : ℝ,
              kHessianRpowGradPi k (Mseg x s) (A (x + h • e) - A x) =
                ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
                  kHessianRpowGrad k (Matrix.of (Mseg x s)) i j * (A (x + h • e) - A x) i j :=
              fun s ↦ by
            rw [kHessianRpowGradPi_apply, Matrix.trace]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [hΔA_symm i j]
          simp_rw [show ∀ s, A x + s • (A (x + h • e) - A x) = Mseg x s from fun _ ↦ rfl, htr]
          rw [intervalIntegral.integral_finsetSum]
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [intervalIntegral.integral_finsetSum]
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [intervalIntegral.integral_mul_const]
            · intro j _
              exact ((hG_int x i j).intervalIntegrable_of_Icc zero_le_one).mul_const _
          · intro i _
            exact (continuousOn_finsetSum _ fun j _ ↦
              (hG_int x i j).mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
        have hdiv : (f (x + h • e) - f x) / h =
            ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              aFun i j x * ((A (x + h • e) - A x) i j / h) := by
          rw [hF_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        have hw_fn : (w : E → ℝ) = fun z ↦ (u (z + h • e) - u z) / h := funext hw_eq
        have hhess_w := (diffQuot_contDiff_fderiv_hessian u.contDiff_two (h • e) hh.ne').2.2 x
        have hΔA_div : ∀ i j, (A (x + h • e) - A x) i j / h =
            euclidHessian (w : E → ℝ) x i j +
              if i = j then
                -c (x + h • e) * w x - dcH x * u x + dqH x
              else 0 := fun i j ↦ by
          change (A (x + h • e) i j - A x i j) / h = _
          simp only [A, kHessianMatPi_apply, hcH_eq, hqH_eq, one_mul, hw_fn, hhess_w i j,
            hdcH_eq, hdqH_eq, hw_eq]
          have hne : h ≠ 0 := hh.ne'
          split_ifs <;> field_simp <;> ring
        have hsum_split : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              aFun i j x * ((A (x + h • e) - A x) i j / h) =
            (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              aFun i j x * euclidHessian (w : E → ℝ) x i j) +
            trH x * (-c (x + h • e) * w x - dcH x * u x + dqH x) := by
          simp_rw [hΔA_div, mul_add, Finset.sum_add_distrib]
          congr 1
          have hdiag : ∀ i : Fin (n + 1),
              ∑ j : Fin (n + 1), aFun i j x *
                (if i = j then -c (x + h • e) * w x - dcH x * u x + dqH x else 0) =
              aFun i i x * (-c (x + h • e) * w x - dcH x * u x + dqH x) := fun i ↦ by
            simp
          simp_rw [hdiag, ← Finset.sum_mul]
          dsimp only [trH]
          rw [HolderSpace.sum_apply]
          simp_rw [haH_apply]
          ring
        have hfd2 : ∀ i j,
            fderiv ℝ (fderiv ℝ (w : E → ℝ)) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) = euclidHessian (w : E → ℝ) x i j := fun i j ↦
          fderiv_fderiv_single_eq_hessianMatrix
            (((contDiff_succ_iff_fderiv (n := 1)).mp w.contDiff_two).2.2.differentiable
              one_ne_zero x) i j
        have hsum0 : ∑ i : Fin (n + 1), (0 : Fin (n + 1) → HolderSpace α₀ E ℝ) i x *
            fderiv ℝ (w : E → ℝ) x (EuclideanSpace.single i 1) = 0 := by simp
        simp_rw [hfd2, haH_apply]
        rw [hsum0, add_zero]
        simp only [cCoeff, rhsH, HolderSpace.neg_apply, HolderSpace.mul_apply,
          HolderSpace.add_apply, HolderSpace.sub_apply, hcShift_eq, hcH_eq, hdfH_eq, huH_eq]
        rw [hsum_split] at hdiv
        linarith
      have hrhs_norm : ‖rhsH‖ ≤ M_rhs := by
        calc ‖rhsH‖ ≤ ‖dfH‖ + ‖trH * (dcH * uH - dqH)‖ := norm_add_le _ _
          _ ≤ ‖dfH‖ + ‖trH‖ * ‖dcH * uH - dqH‖ :=
              add_le_add le_rfl (norm_mul_le _ _)
          _ ≤ ‖dfH‖ + ‖trH‖ * (‖dcH‖ * ‖uH‖ + ‖dqH‖) := by
              refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
              exact (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
          _ ≤ M_dq + (((n + 1 : ℕ) : ℝ) * M_a) * (M_dq * ‖uH‖ + M_dq) := by
              refine add_le_add hdfH_norm (mul_le_mul htrH_norm
                (add_le_add (mul_le_mul_of_nonneg_right hdcH_norm (norm_nonneg _)) hdqH_norm)
                (by positivity) (by positivity))
          _ = M_rhs := rfl
      have hw_norm : ‖w‖ ≤ M_unif := by
        have hS := hSchauder aH 0 cCoeff hEll
          (fun i j ↦ (haH_norm i j).trans (le_max_left _ _))
          (fun _ ↦ by simpa using hM_coeff_nn) hcCoeff_norm hcCoeff_neg w
        rw [hL_eq] at hS
        exact hS.trans (mul_le_mul_of_nonneg_left hrhs_norm hC_coer_pos.le)
      exact ⟨w, hw_eq, hw_norm⟩
    -- Take `h_m = 1 / (m + 1) → 0` and extract a `C²` limit on compacts.
    let hs : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
    have hhs_pos : ∀ m, 0 < hs m := fun m ↦ inv_pos.mpr (by positivity)
    choose ws hws_eq hws_norm using fun m ↦ hstep_bound (hs m) (hhs_pos m)
    obtain ⟨φ, hφ_mono, vLim, hvLim_cd, -, -, -, -, hvLim_unif⟩ :=
      exists_subseq_tendsto_c2_on_compact hα₀ hM_unif_nn hM_unif_nn hM_unif_nn hM_unif_nn
        (fun m ↦ (ws m : E → ℝ)) (fun m ↦ (ws m).contDiff_two)
        (fun m x ↦ ((hessianMatrix_bounds_of_c2HolderSpace (ws m)).1 x).trans (hws_norm m))
        (fun m x i ↦ ((hessianMatrix_bounds_of_c2HolderSpace (ws m)).2.1 x i).trans (hws_norm m))
        (fun m x i j ↦
          ((hessianMatrix_bounds_of_c2HolderSpace (ws m)).2.2.1 x i j).trans (hws_norm m))
        (fun m x y i j ↦ ((hessianMatrix_bounds_of_c2HolderSpace (ws m)).2.2.2 x y i j).trans
          (mul_le_mul_of_nonneg_right (hws_norm m) (Real.rpow_nonneg dist_nonneg _)))
    -- Identify `vLim = ∂_l u` pointwise by uniqueness of limits.
    have hvLim_eq : vLim = fun x : E ↦ fderiv ℝ (u : E → ℝ) x e := by
      ext x
      have hx_mem : x ∈ Metric.closedBall (0 : E) ‖x‖ := by simp
      have ht1 : Tendsto (fun m ↦ ws (φ m) x) atTop (𝓝 (vLim x)) :=
        (hvLim_unif ‖x‖).1.tendsto_at hx_mem
      have hhs_tend : Tendsto (fun m ↦ hs (φ m)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact h0.comp hφ_mono.tendsto_atTop
      have hderiv : HasDerivAt (fun t : ℝ ↦ u (x + t • e)) (fderiv ℝ (u : E → ℝ) x e) 0 := by
        have hdu := (u.contDiff_two.differentiable (by norm_num) (x + (0 : ℝ) • e)).hasFDerivAt
        have hc := hdu.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).smul_const e |>.const_add x)
        simpa only [Function.comp_def, id_eq, zero_smul, add_zero, one_smul] using hc
      have hslope : Tendsto (fun t : ℝ ↦ (u (x + t • e) - u x) / t) (𝓝[≠] 0)
          (𝓝 (fderiv ℝ (u : E → ℝ) x e)) := by
        have hst := hderiv.tendsto_slope_zero
        simpa only [zero_smul, add_zero, zero_add, smul_eq_mul, inv_mul_eq_div] using hst
      have hnhds_ne : Tendsto (fun m ↦ hs (φ m)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hhs_tend
          (Eventually.of_forall fun m ↦ (hhs_pos (φ m)).ne')
      have ht2 : Tendsto (fun m ↦ ws (φ m) x) atTop (𝓝 (fderiv ℝ (u : E → ℝ) x e)) := by
        have hcongr : (fun m ↦ ws (φ m) x) =
            fun m ↦ (u (x + hs (φ m) • e) - u x) / hs (φ m) := funext fun m ↦ hws_eq (φ m) x
        rw [hcongr]
        exact hslope.comp hnhds_ne
      exact tendsto_nhds_unique ht1 ht2
    rwa [← hvLim_eq]
  exact contDiff_succ_of_contDiff_partial (k := 2) (u.contDiff_two.of_le (by norm_num)) hpart_cd2

/-- **General-dimension whole-space $C^3$ nonlinear $k$-Hessian solver**: for any $1 \le k \le N$,
$\varepsilon > 0$, $\gamma_0 > 0$, and globally $C^2$-bounded data $(c, q, f)$ with
$c \ge \gamma_0$ and $f \ge \binom{N}{k}^{1/k} \varepsilon$, there exists a global bounded
$C^3(\mathbb{R}^N)$ solution $u$ such that
$D^2 u(x) + (\varepsilon - c(x) u(x) + q(x)) I \in \Gamma_k$ and
$F_k(D^2 u(x) + (\varepsilon - c(x) u(x) + q(x)) I) = f(x)$ for all $x \in \mathbb{R}^N$. -/
theorem exists_global_c3_kHessian_solution {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {ε γ₀ B₀ B₁ B₂ : ℝ} (hε : 0 < ε) (hγ₀ : 0 < γ₀)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (c q f : EuclideanSpace ℝ (Fin N) → ℝ)
    (hc_cd : ContDiff ℝ 2 c) (hq_cd : ContDiff ℝ 2 q) (hf_cd : ContDiff ℝ 2 f)
    (hc_lo : ∀ x, γ₀ ≤ c x)
    (hf_lo : ∀ x, (Nat.choose N k : ℝ) ^ ((k : ℝ)⁻¹) * ε ≤ f x)
    (hc0 : ∀ x, |c x| ≤ B₀) (hc1 : ∀ x, ‖fderiv ℝ c x‖ ≤ B₁)
    (hc2 : ∀ x, ‖fderiv ℝ (fderiv ℝ c) x‖ ≤ B₂)
    (hq0 : ∀ x, |q x| ≤ B₀) (hq1 : ∀ x, ‖fderiv ℝ q x‖ ≤ B₁)
    (hq2 : ∀ x, ‖fderiv ℝ (fderiv ℝ q) x‖ ≤ B₂)
    (hf0 : ∀ x, |f x| ≤ B₀) (hf1 : ∀ x, ‖fderiv ℝ f x‖ ≤ B₁)
    (hf2 : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B₂) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ 3 u ∧
      (∃ M : ℝ, ∀ x, |u x| ≤ M) ∧
      (∀ x, IsStrictKAdmKW k
        (euclidHessian u x + (ε - c x * u x + q x) • 1)) ∧
      (∀ x, kHessianRpow k
        (euclidHessian u x + (ε - c x * u x + q x) • 1) = f x) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hdiff2 : ∀ {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}, ContDiff ℝ 2 g →
      (∀ x, ‖fderiv ℝ g x‖ ≤ B₁) → (∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ B₂) →
      (∀ x y, |g x - g y| ≤ (((n + 1 : ℕ) : ℝ) * B₁) * dist x y) ∧
      (∀ x γ h, ‖γ‖ = 1 → 0 < h →
        |(g (x + h • γ) - 2 * g x + g (x - h • γ)) / h ^ 2| ≤
          ((n + 1 : ℕ) : ℝ) ^ 2 * B₂) := fun {g} hg hg1 hg2 ↦ by
    have he : ∀ i : Fin (n + 1), ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1
    refine lipschitz_and_second_diff_of_contDiff_two hg hB₁ hB₂ (fun x i ↦ ?_) (fun x i j ↦ ?_)
    · rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ g x (EuclideanSpace.single i 1)‖
          ≤ ‖fderiv ℝ g x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := (fderiv ℝ g x).le_opNorm _
        _ ≤ B₁ * 1 := mul_le_mul (hg1 x) (he i).le (norm_nonneg _) hB₁
        _ = B₁ := mul_one B₁
    · rw [← fderiv_fderiv_single_eq_hessianMatrix
        (((contDiff_succ_iff_fderiv (n := 1)).mp hg).2.2.differentiable one_ne_zero x),
        ← Real.norm_eq_abs]
      calc ‖fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖
          ≤ ‖fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)‖ *
              ‖EuclideanSpace.single j (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ g) x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖) *
              ‖EuclideanSpace.single j (1 : ℝ)‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (B₂ * 1) * 1 := by
            rw [he i, he j]; exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hg2 x) zero_le_one) zero_le_one
        _ = B₂ := by ring
  obtain ⟨hc1', hc2'⟩ := hdiff2 hc_cd hc1 hc2
  obtain ⟨hq1', hq2'⟩ := hdiff2 hq_cd hq1 hq2
  obtain ⟨hf1', hf2'⟩ := hdiff2 hf_cd hf1 hf2
  obtain ⟨α₀, M_A, hα₀, hα₀1, -, u, hu_K, hu_eq⟩ :=
    exists_global_c2alpha_kHessian_solution hk1 hkN hε hγ₀
      hB₀ hB₀ hB₀ (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity)
      c q f hc_lo hf_lo hc0 hc1' hc2' hq0 hq1' hq2' hf0 hf1' hf2'
  have hu_cd3 : ContDiff ℝ 3 (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :=
    contDiff_three_of_c2alpha_kHessian_solution hk1 hkN hε hγ₀ hB₀ hB₁ hB₂ hα₀ hα₀1
      c q f hc_cd hq_cd hf_cd hc_lo hc0 hc1 hc2 hq0 hq1 hq2 hf1 hf2 u hu_K hu_eq
  exact ⟨u, hu_cd3, ⟨‖u‖, (hessianMatrix_bounds_of_c2HolderSpace u).1⟩,
    fun x ↦ isStrictKAdmissibleMatrix_of_mem_kHessianCompactSet hk1 hkN hε (hu_K x), hu_eq⟩

end C3Bootstrap

end TauCeti.PDE
