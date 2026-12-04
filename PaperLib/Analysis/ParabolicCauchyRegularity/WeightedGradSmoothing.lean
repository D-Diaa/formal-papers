/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicCauchyRegularity.WeightedMomentPersistence

import PaperLib.Analysis.ParabolicCauchyRegularity.InteriorSmoothing.Smoothing
import PaperLib.Analysis.ParabolicCauchyRegularity.SlabCoeffRegularity
import PaperLib.Analysis.ParabolicCauchyRegularity.TemporalCutoff
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Group.Integral

/-!
# Positive-Time Weighted Gradient Smoothing

This module establishes positive-time $L^1_\gamma \to W^{1,1}_\gamma$ gradient smoothing for
regular coupled parabolic–ODE solutions via translation-invariant exponential Grönwall bounds,
localized Schauder-plus-averaging ultracontractivity, and a peeling partition of unity.

## Main declarations

- `TauCeti.PDE.japaneseBracket_rpow_le_mul_exp`: polynomial-by-exponential domination for the
  Japanese bracket.
- `TauCeti.PDE.IsRegularParabolicODESolutionOn.exists_classical_exp_gronwall_of_nonneg`:
  translation-invariant exponential weight Grönwall estimate for nonnegative classical solutions.
- `TauCeti.PDE.IsRegularParabolicODESolutionOn.exists_classical_weighted_grad_smoothing`:
  positive-time weighted $L^1_\gamma$ gradient smoothing for `ClassicalExpDecaySolution`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open PaperLib.Analysis.ParabolicCauchyRegularity
open TauCeti.ParabolicC2HolderSpace
  (exists_norm_restrictL_le_euclideanParabolicOperatorL_add_rpow_mul_norm_valueL)
open scoped ENNReal NNReal ContDiff

namespace TauCeti.PDE

variable {d m : ℕ}

/-! ### Section 1: Exponential Grönwall, ball averaging, and localized ultracontractivity -/

/-- Polynomial-by-exponential domination for the Japanese bracket: for any $\gamma \in \mathbb{R}$
and $c' > 0$, there exists $C_{\mathrm{exp}} \ge 0$ such that
$\langle x \rangle^\gamma \le C_{\mathrm{exp}} e^{c' \langle x \rangle}$ for all
$x \in \mathbb{R}^d$. -/
lemma japaneseBracket_rpow_le_mul_exp {γ c' : ℝ} (hc' : 0 < c') :
    ∃ C_exp ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
      japaneseBracket x ^ γ ≤ C_exp * Real.exp (c' * japaneseBracket x) := by
  set k : ℕ := Nat.ceil γ
  have hγk : γ ≤ (k : ℝ) := Nat.le_ceil γ
  refine ⟨(k.factorial : ℝ) / c' ^ k, by positivity, fun x ↦ ?_⟩
  have h1 : japaneseBracket x ^ γ ≤ japaneseBracket x ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket x) hγk
  have h2 : (c' * japaneseBracket x) ^ k / (k.factorial : ℝ) ≤
      Real.exp (c' * japaneseBracket x) :=
    Real.pow_div_factorial_le_exp (c' * japaneseBracket x)
      (mul_nonneg hc'.le (japaneseBracket_nonneg x)) k
  have hck_pos : 0 < c' ^ k := pow_pos hc' k
  have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  calc japaneseBracket x ^ γ ≤ japaneseBracket x ^ k := h1
    _ = ((k.factorial : ℝ) / c' ^ k) * ((c' * japaneseBracket x) ^ k / (k.factorial : ℝ)) := by
        rw [mul_pow]; field_simp
    _ ≤ ((k.factorial : ℝ) / c' ^ k) * Real.exp (c' * japaneseBracket x) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma deriv_bounds_exp_japaneseBracket_sub {c₁ : ℝ} (hc₁ : 0 < c₁)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 2 (fun x ↦ Real.exp (c₁ * japaneseBracket (x - x₀))) ∧
    (∀ x, ‖gradient (fun z ↦ Real.exp (c₁ * japaneseBracket (z - x₀))) x‖ ≤
      c₁ * Real.exp (c₁ * japaneseBracket (x - x₀))) ∧
    (∀ x, ‖fderiv ℝ (fderiv ℝ (fun z ↦ Real.exp (c₁ * japaneseBracket (z - x₀)))) x‖ ≤
      (c₁ ^ 2 + 2 * c₁) * Real.exp (c₁ * japaneseBracket (x - x₀))) := by
  set η : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (c₁ * japaneseBracket (x - x₀))
  have hη_cd : ContDiff ℝ ∞ η :=
    Real.contDiff_exp.comp (contDiff_const.mul
      (contDiff_japaneseBracket.comp (contDiff_id.sub contDiff_const)))
  have hfderiv_eq : fderiv ℝ η = fun x ↦
      (c₁ * η x) • fderiv ℝ japaneseBracket (x - x₀) := by
    ext x h
    have htr : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - x₀)
        (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const x₀
    have h1 := (((contDiff_japaneseBracket.differentiable (by simp)
      (x - x₀)).hasFDerivAt.comp x htr).const_mul c₁).exp
    have hfd : fderiv ℝ η x = (c₁ * η x) • fderiv ℝ japaneseBracket (x - x₀) := by
      have h' := h1.fderiv
      ext v
      simp only [Function.comp_def, smul_apply, smul_eq_mul] at h' ⊢
      have := congr_arg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L v) h'
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul] at this
      dsimp only [η]
      linarith
    rw [hfd]
  have hgrad_bd : ∀ x, ‖gradient η x‖ ≤ c₁ * η x := fun x ↦ by
    have hgn : ‖gradient η x‖ = ‖fderiv ℝ η x‖ := by
      rw [gradient, LinearIsometryEquiv.norm_map]
    rw [hgn, hfderiv_eq, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos hc₁ (Real.exp_pos _))]
    calc c₁ * η x * ‖fderiv ℝ japaneseBracket (x - x₀)‖
        ≤ c₁ * η x * 1 := mul_le_mul_of_nonneg_left (norm_fderiv_japaneseBracket_le _)
          (mul_pos hc₁ (Real.exp_pos _)).le
      _ = c₁ * η x := mul_one _
  have hhess_bd : ∀ x, ‖fderiv ℝ (fderiv ℝ η) x‖ ≤ (c₁ ^ 2 + 2 * c₁) * η x := fun x ↦ by
    rw [hfderiv_eq]
    have htr : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - x₀)
        (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const x₀
    have hφ : HasFDerivAt (fun z ↦ c₁ * η z)
        ((c₁ ^ 2 * η x) • fderiv ℝ japaneseBracket (x - x₀)) x := by
      have hη_at : HasFDerivAt η ((c₁ * η x) • fderiv ℝ japaneseBracket (x - x₀)) x := by
        rw [← congr_fun hfderiv_eq x]
        exact (hη_cd.differentiable (by simp) x).hasFDerivAt
      convert hη_at.const_mul c₁ using 1
      ext v; simp [smul_eq_mul]; ring
    have hψ : HasFDerivAt (fun z ↦ fderiv ℝ japaneseBracket (z - x₀))
        (fderiv ℝ (fderiv ℝ japaneseBracket) (x - x₀)) x := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
        ((contDiff_japaneseBracket.fderiv_right (m := 1) (by simp)).differentiable
          one_ne_zero (x - x₀)).hasFDerivAt.comp x htr
    have hprod := hφ.smul hψ
    have hfprod : fderiv ℝ (fun x ↦ (c₁ * η x) • fderiv ℝ japaneseBracket (x - x₀)) x =
        (c₁ * η x) • fderiv ℝ (fderiv ℝ japaneseBracket) (x - x₀) +
        ((c₁ ^ 2 * η x) • fderiv ℝ japaneseBracket (x - x₀)).smulRight
          (fderiv ℝ japaneseBracket (x - x₀)) := hprod.fderiv
    rw [hfprod]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k ↦ ?_
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    have h1 : |c₁ * η x * fderiv ℝ (fderiv ℝ japaneseBracket) (x - x₀) h k| ≤
        2 * c₁ * η x * ‖h‖ * ‖k‖ := by
      rw [abs_mul, abs_of_pos (mul_pos hc₁ (Real.exp_pos _)), ← Real.norm_eq_abs]
      have hff : ‖fderiv ℝ (fderiv ℝ japaneseBracket) (x - x₀) h k‖ ≤ 2 * ‖h‖ * ‖k‖ :=
        calc ‖fderiv ℝ (fderiv ℝ japaneseBracket) (x - x₀) h k‖
            ≤ ‖fderiv ℝ (fderiv ℝ japaneseBracket) (x - x₀) h‖ * ‖k‖ :=
              ContinuousLinearMap.le_opNorm _ k
          _ ≤ (‖fderiv ℝ (fderiv ℝ japaneseBracket) (x - x₀)‖ * ‖h‖) * ‖k‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ h) (norm_nonneg k)
          _ ≤ (2 * ‖h‖) * ‖k‖ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (norm_fderiv_fderiv_japaneseBracket_le _) (norm_nonneg h))
              (norm_nonneg k)
      calc c₁ * η x * ‖fderiv ℝ (fderiv ℝ japaneseBracket) (x - x₀) h k‖
          ≤ c₁ * η x * (2 * ‖h‖ * ‖k‖) :=
            mul_le_mul_of_nonneg_left hff (mul_pos hc₁ (Real.exp_pos _)).le
        _ = 2 * c₁ * η x * ‖h‖ * ‖k‖ := by ring
    have h2 : |(c₁ ^ 2 * η x) * fderiv ℝ japaneseBracket (x - x₀) h *
        fderiv ℝ japaneseBracket (x - x₀) k| ≤ c₁ ^ 2 * η x * ‖h‖ * ‖k‖ := by
      rw [abs_mul, abs_mul, abs_of_pos (mul_pos (pow_pos hc₁ 2) (Real.exp_pos _)),
        ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      have hh : ‖fderiv ℝ japaneseBracket (x - x₀) h‖ ≤ ‖h‖ := by
        calc ‖fderiv ℝ japaneseBracket (x - x₀) h‖
            ≤ ‖fderiv ℝ japaneseBracket (x - x₀)‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ h
          _ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right
              (norm_fderiv_japaneseBracket_le (x - x₀)) (norm_nonneg h)
          _ = ‖h‖ := one_mul _
      have hk : ‖fderiv ℝ japaneseBracket (x - x₀) k‖ ≤ ‖k‖ := by
        calc ‖fderiv ℝ japaneseBracket (x - x₀) k‖
            ≤ ‖fderiv ℝ japaneseBracket (x - x₀)‖ * ‖k‖ := ContinuousLinearMap.le_opNorm _ k
          _ ≤ 1 * ‖k‖ := mul_le_mul_of_nonneg_right
              (norm_fderiv_japaneseBracket_le (x - x₀)) (norm_nonneg k)
          _ = ‖k‖ := one_mul _
      gcongr
    rw [Real.norm_eq_abs]
    calc |c₁ * η x * fderiv ℝ (fderiv ℝ japaneseBracket) (x - x₀) h k +
            c₁ ^ 2 * η x * fderiv ℝ japaneseBracket (x - x₀) h *
              fderiv ℝ japaneseBracket (x - x₀) k|
        ≤ |c₁ * η x * fderiv ℝ (fderiv ℝ japaneseBracket) (x - x₀) h k| +
            |c₁ ^ 2 * η x * fderiv ℝ japaneseBracket (x - x₀) h *
              fderiv ℝ japaneseBracket (x - x₀) k| := abs_add_le _ _
      _ ≤ 2 * c₁ * η x * ‖h‖ * ‖k‖ + c₁ ^ 2 * η x * ‖h‖ * ‖k‖ := add_le_add h1 h2
      _ = (c₁ ^ 2 + 2 * c₁) * η x * ‖h‖ * ‖k‖ := by ring
  exact ⟨hη_cd.of_le (by simp), hgrad_bd, hhess_bd⟩

/-- **Translation-invariant exponential weight Grönwall estimate** for nonnegative classical
solutions: for any $c_1 > 0$, there exists $M_{\mathrm{exp}} \ge 0$ (independent of $x_0$ and $g$)
such that any nonnegative `ClassicalExpDecaySolution` with decay rate $c > c_1$ centered at $x_0$
satisfies $\int e^{c_1 \langle v - x_0 \rangle} w(t, v)\,dv \le
e^{M_{\mathrm{exp}} t} \int e^{c_1 \langle v - x_0 \rangle} g(v)\,dv$. -/
theorem IsRegularParabolicODESolutionOn.exists_classical_exp_gronwall_of_nonneg
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T T₁ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    (hT₁_pos : 0 < T₁) (hT₁_lt : T₁ < T) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∃ M_exp ≥ 0, ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ},
      (∀ x, 0 ≤ g x) →
      ∀ {a : Fin d → Fin d →
        TauCeti.HolderSpace (1 / 2 : ℝ≥0)
          (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
      {b : Fin d →
        TauCeti.HolderSpace (1 / 2 : ℝ≥0)
          (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
      {x₀ : EuclideanSpace ℝ (Fin d)} {c : ℝ}, c₁ < c →
      ∀ (S : ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
          (fun t v ↦ A (y t) v) g hT₁_pos a b x₀ c),
      ∀ t ∈ Set.Icc 0 T₁,
        ∫ v, Real.exp (c₁ * japaneseBracket (v - x₀)) * S.w t v ≤
          Real.exp (M_exp * t) * ∫ v, Real.exp (c₁ * japaneseBracket (v - x₀)) * g v := by
  have hy_cont : ContinuousOn y (Set.Icc 0 T₁) :=
    hsol.continuousOn_ode.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt hT₁_lt⟩
  have hy_mem : ∀ s ∈ Set.Icc 0 T₁, y s ∈ U :=
    fun s hs ↦ hsol.2.2.2.1 s ⟨hs.1, hs.2.trans_lt hT₁_lt⟩
  obtain ⟨Lam, C_A, hLam_pos, hCA_nn, hA_op, hA_val, hA_der, hA_c1⟩ :=
    PaperLib.Analysis.ParabolicCauchyRegularity.exists_slab_A_bounds hsys.2.2.1 hy_cont hy_mem
  have hA_symm : ∀ r ∈ Set.Icc 0 T₁, ∀ v, (A (y r) v).IsSymm :=
    fun r hr v ↦ hsys.2.2.1.1 (y r) (hy_mem r hr) v
  have hA_cont_t : ∀ v i j, ContinuousOn (fun r ↦ A (y r) v i j) (Set.Icc 0 T₁) :=
    fun v i j ↦ (hsys.2.2.1.2.1 i j).continuousOn.comp (hy_cont.prodMk continuousOn_const)
      fun r hr ↦ ⟨hy_mem r hr, Set.mem_univ v⟩
  set M_exp : ℝ := (d : ℝ) ^ 2 * Lam * (c₁ ^ 2 + 2 * c₁) + (d : ℝ) ^ 2 * C_A * c₁
  have hM_nn : 0 ≤ M_exp := by positivity
  refine ⟨M_exp, hM_nn, fun {g} hg_nn {a b x₀ c} hc S t ht ↦ ?_⟩
  obtain ⟨hη_cd, hη_grad, hη_hess⟩ := deriv_bounds_exp_japaneseBracket_sub hc₁ x₀
  have hdiv : ∀ r ∈ Set.Icc 0 T₁, ∀ x,
      |pointwiseDiv (fun w ↦ (A (y r) w).toEuclideanLin
        (gradient (fun z ↦ Real.exp (c₁ * japaneseBracket (z - x₀))) w)) x| ≤
      M_exp * Real.exp (c₁ * japaneseBracket (x - x₀)) := fun r hr x ↦ by
    have hbd := abs_pointwiseDiv_toEuclideanLin_gradient_le hLam_pos.le hCA_nn (hA_c1 r hr)
      hη_cd (hA_val r hr · · x) (hA_der r hr · · x) (hη_grad x) (hη_hess x)
    calc _ ≤ (d : ℝ) ^ 2 * Lam * ((c₁ ^ 2 + 2 * c₁) * Real.exp (c₁ * japaneseBracket (x - x₀))) +
              (d : ℝ) ^ 2 * C_A * (c₁ * Real.exp (c₁ * japaneseBracket (x - x₀))) := hbd
      _ = M_exp * Real.exp (c₁ * japaneseBracket (x - x₀)) := by dsimp only [M_exp]; ring
  have h := S.integral_mul_le_exp_mul_init_of_nonneg hg_nn hLam_pos.le hA_symm hA_op hA_c1
    hA_cont_t (η := fun x ↦ Real.exp (c₁ * japaneseBracket (x - x₀))) (c' := c₁)
    (C_η := max 1 c₁) (M_η := M_exp) hc (by positivity) hM_nn hη_cd
    (fun x ↦ (Real.exp_pos _).le)
    (fun x ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left 1 c₁))
    (fun x ↦ (hη_grad x).trans (mul_le_mul_of_nonneg_right (le_max_right 1 c₁) (Real.exp_pos _).le))
    hdiv t ht
  rwa [mul_comm] at h

/-- **Ball-averaging $L^1$–$W^{1,\infty}$ interpolation** on $\mathbb{R}^d$: if $f$ is
differentiable, integrable, and has bounded gradient $\|\nabla f\| \le M_1$, then for every
$\varepsilon > 0$ and $x \in \mathbb{R}^d$,
$|f(x)| \le |B_1|^{-1} \varepsilon^{-d} \int |f| + M_1 \varepsilon$. -/
private lemma abs_le_inv_volume_ball_mul_integral_add_mul_fderiv
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ ε : ℝ}
    (hf : Differentiable ℝ f) (hf_int : Integrable f volume)
    (hM₁ : 0 ≤ M₁) (hf_der : ∀ y, ‖fderiv ℝ f y‖ ≤ M₁) (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin d)) :
    |f x| ≤ ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal)⁻¹ *
        ε ^ (-(d : ℝ)) * (∫ y, |f y|) + M₁ * ε := by
  have hvol_pos_enn : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hvol_lt_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤ :=
    measure_ball_lt_top
  set V₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hV₁_pos : 0 < V₁ := ENNReal.toReal_pos hvol_pos_enn.ne' hvol_lt_top.ne
  have hball_eq : (volume (Metric.ball x ε)).toReal = ε ^ d * V₁ := by
    rw [Measure.addHaar_ball_of_pos volume x hε, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hε.le d)]
  have hball_pos : 0 < (volume (Metric.ball x ε)).toReal := by
    rw [hball_eq]; positivity
  have hball_fin : volume (Metric.ball x ε) ≠ ⊤ := measure_ball_lt_top.ne
  have hpt : ∀ y ∈ Metric.ball x ε, |f x| ≤ |f y| + M₁ * ε := fun y hy ↦ by
    have hdiff : ‖f x - f y‖ ≤ M₁ * ‖x - y‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hf z)
        (fun z _ ↦ hf_der z) (Set.mem_univ y) (Set.mem_univ x)
    have hdist : ‖x - y‖ ≤ ε := by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy; exact hy.le
    rw [Real.norm_eq_abs] at hdiff
    have hle : |f x - f y| ≤ M₁ * ε := hdiff.trans (mul_le_mul_of_nonneg_left hdist hM₁)
    linarith [abs_sub_abs_le_abs_sub (f x) (f y)]
  have hint_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ |f x|) (Metric.ball x ε) volume :=
    integrableOn_const hball_fin
  have hint_rhs : IntegrableOn (fun y ↦ |f y| + M₁ * ε) (Metric.ball x ε) volume :=
    (hf_int.norm.integrableOn.congr_fun (fun y _ ↦ Real.norm_eq_abs _)
      Metric.isOpen_ball.measurableSet).add (integrableOn_const hball_fin)
  have hint_mono : (∫ _ in Metric.ball x ε, |f x|) ≤ ∫ y in Metric.ball x ε, (|f y| + M₁ * ε) :=
    setIntegral_mono_on hint_c hint_rhs Metric.isOpen_ball.measurableSet hpt
  have hlhs : (∫ _ in Metric.ball x ε, |f x|) = (volume (Metric.ball x ε)).toReal * |f x| := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def]
  have hrhs : (∫ y in Metric.ball x ε, (|f y| + M₁ * ε)) ≤
      (∫ y, |f y|) + (volume (Metric.ball x ε)).toReal * (M₁ * ε) := by
    rw [integral_add
      (hf_int.norm.integrableOn.congr_fun (fun y _ ↦ Real.norm_eq_abs _)
        Metric.isOpen_ball.measurableSet)
      (integrableOn_const hball_fin), setIntegral_const, smul_eq_mul, Measure.real_def]
    refine add_le_add ?_ le_rfl
    exact setIntegral_le_integral (hf_int.norm.congr (Eventually.of_forall fun y ↦
      Real.norm_eq_abs _)) (Eventually.of_forall fun _ ↦ abs_nonneg _)
  rw [hlhs] at hint_mono
  have hineq := hint_mono.trans hrhs
  have hdiv := (div_le_div_iff_of_pos_right hball_pos).mpr hineq
  rw [mul_div_cancel_left₀ _ hball_pos.ne', add_div, mul_div_cancel_left₀ _ hball_pos.ne'] at hdiv
  refine hdiv.trans_eq ?_
  rw [hball_eq, Real.rpow_neg hε.le, Real.rpow_natCast]
  field_simp

private lemma norm_holderSpace_compSlabSpaceL_le {α : ℝ≥0} {t₀ t₁ : ℝ}
    (f : TauCeti.HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ) :
    ‖TauCeti.HolderSpace.compSlabSpaceL (a := t₀) (b := t₁) f‖ ≤ ‖f‖ := by
  let L := TauCeti.HolderSpace.compLipschitzL (α := α) (Y := ℝ) _
    (TauCeti.ParabolicSpaceTime.lipschitzWith_slabSpace (E := EuclideanSpace ℝ (Fin d))
      (a := t₀) (b := t₁))
  have heq : TauCeti.HolderSpace.compSlabSpaceL (a := t₀) (b := t₁) f = L f := by
    ext p
    simp [L, TauCeti.HolderSpace.compSlabSpaceL_apply, TauCeti.HolderSpace.compLipschitzL_apply]
  calc ‖TauCeti.HolderSpace.compSlabSpaceL (a := t₀) (b := t₁) f‖
      = ‖L f‖ := by rw [heq]
    _ ≤ ‖L‖ * ‖f‖ := L.le_opNorm f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right
        (TauCeti.HolderSpace.norm_compLipschitzL_le_one _) (norm_nonneg f)
    _ = ‖f‖ := one_mul _

private lemma norm_restrictL_apply_le' {α : ℝ≥0} {a b a' b' : ℝ} {hab : a < b}
    (ha : a ≤ a') (hb : b' ≤ b) (hab' : a' < b')
    (f : TauCeti.ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ hab) :
    ‖TauCeti.ParabolicC2HolderSpace.restrictL ha hb hab' f‖ ≤ ‖f‖ := by
  have h := ContinuousLinearMap.le_of_opNorm_le
    (TauCeti.ParabolicC2HolderSpace.restrictL ha hb hab')
    (TauCeti.ParabolicC2HolderSpace.norm_restrictL_le ha hb hab') f
  linarith

private lemma norm_restrictL_eq_of_eq {α : ℝ≥0} {a b c c' d' : ℝ} {hab : a < b}
    (hac : a ≤ c) (hac' : a ≤ c') (hdb : d' ≤ b) (hdb' : d' ≤ b)
    (hcd : c < d') (hc'd : c' < d') (hcc' : c = c')
    (v : TauCeti.ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ hab) :
    ‖TauCeti.ParabolicC2HolderSpace.restrictL hac hdb hcd v‖ =
    ‖TauCeti.ParabolicC2HolderSpace.restrictL hac' hdb' hc'd v‖ := by
  have hle : ∀ {x₁ x₂ : ℝ} (hx₁ : a ≤ x₁) (hx₂ : a ≤ x₂) (hd₁ : d' ≤ b) (hd₂ : d' ≤ b)
      (hx₁b : x₁ < d') (hx₂b : x₂ < d'), x₁ = x₂ →
      ‖TauCeti.ParabolicC2HolderSpace.restrictL hx₁ hd₁ hx₁b v‖ ≤
        ‖TauCeti.ParabolicC2HolderSpace.restrictL hx₂ hd₂ hx₂b v‖ := by
    intro x₁ x₂ hx₁ hx₂ hd₁ hd₂ hx₁b hx₂b hxeq
    have hcomp : TauCeti.ParabolicC2HolderSpace.restrictL hx₁ hd₁ hx₁b v =
        TauCeti.ParabolicC2HolderSpace.restrictL hxeq.symm.le le_rfl hx₁b
          (TauCeti.ParabolicC2HolderSpace.restrictL hx₂ hd₂ hx₂b v) := by
      ext p; simp
    rw [hcomp]
    exact norm_restrictL_apply_le' hxeq.symm.le le_rfl hx₁b _
  exact le_antisymm (hle hac hac' hdb hdb' hcd hc'd hcc')
    (hle hac' hac hdb' hdb hc'd hcd hcc'.symm)

private lemma norm_restrictL_restrictL_eq {α : ℝ≥0} {a b s c q : ℝ} {hab : a < b}
    (has : a ≤ s) (hs_le : s ≤ c) (haq : a ≤ q) (hsb : s < b) (hcb : c < b) (hqb : q < b)
    (hcq : c = q)
    (v : TauCeti.ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ hab) :
    ‖TauCeti.ParabolicC2HolderSpace.restrictL hs_le le_rfl hcb
      (TauCeti.ParabolicC2HolderSpace.restrictL has le_rfl hsb v)‖ =
    ‖TauCeti.ParabolicC2HolderSpace.restrictL haq le_rfl hqb v‖ := by
  rw [TauCeti.ParabolicC2HolderSpace.restrictL_restrictL]
  exact norm_restrictL_eq_of_eq (has.trans hs_le) haq (le_rfl.trans le_rfl) le_rfl hcb hqb hcq v

private lemma weighted_coeffs_norm_le {T₁ : ℝ} {K₀ : ℝ} (hK₀_pos : 0 < K₀)
    {a : Fin d → Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b : Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    (ha_le : ∀ i j, ‖a i j‖ ≤ K₀) (hb_le : ∀ i, ‖b i‖ ≤ K₀)
    {dℓ : Fin d → TauCeti.HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ}
    {d2ℓ : Fin d → Fin d → TauCeti.HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ}
    (hdℓ : ∀ i, ‖dℓ i‖ ≤ 5) (hd2ℓ : ∀ i j, ‖d2ℓ i j‖ ≤ 12) :
    let K : ℝ := (1 + 10 * (d : ℝ) + 37 * (d : ℝ) ^ 2) * K₀
    (∀ i j, ‖a i j‖ ≤ K) ∧
    (∀ i, ‖TauCeti.ParabolicC2HolderSpace.euclideanWeightedFirstOrderCoeff a b dℓ i‖ ≤ K) ∧
    ‖TauCeti.ParabolicC2HolderSpace.euclideanWeightedZerothOrderCoeff a b 0 dℓ d2ℓ‖ ≤ K := by
  intro K
  have haK : ∀ i j, ‖a i j‖ ≤ K := fun i j ↦ (ha_le i j).trans
    (by dsimp only [K]; nlinarith [hK₀_pos])
  have hbwK : ∀ i, ‖TauCeti.ParabolicC2HolderSpace.euclideanWeightedFirstOrderCoeff a b dℓ i‖ ≤
      K := fun i ↦ by
    have hbw_eq : TauCeti.ParabolicC2HolderSpace.euclideanWeightedFirstOrderCoeff a b dℓ i =
        b i + ∑ j : Fin d, (a i j + a j i) * TauCeti.HolderSpace.compSlabSpaceL (dℓ j) := by
      ext p
      simp [TauCeti.ParabolicC2HolderSpace.euclideanWeightedFirstOrderCoeff_apply]
    rw [hbw_eq]
    have hsum : ‖∑ j : Fin d, (a i j + a j i) * TauCeti.HolderSpace.compSlabSpaceL (dℓ j)‖ ≤
        10 * (d : ℝ) * K₀ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j : Fin d, ‖(a i j + a j i) * TauCeti.HolderSpace.compSlabSpaceL (dℓ j)‖
          ≤ ∑ _j : Fin d, (2 * K₀) * 5 := Finset.sum_le_sum fun j _ ↦ by
            refine (norm_mul_le _ _).trans ?_
            have h1 : ‖a i j + a j i‖ ≤ 2 * K₀ :=
              (norm_add_le _ _).trans (by linarith [ha_le i j, ha_le j i])
            have h2 : ‖TauCeti.HolderSpace.compSlabSpaceL (a := 0) (b := T₁) (dℓ j)‖ ≤ 5 :=
              (norm_holderSpace_compSlabSpaceL_le _).trans (hdℓ j)
            exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = 10 * (d : ℝ) * K₀ := by simp; ring
    calc ‖b i + ∑ j : Fin d, (a i j + a j i) * TauCeti.HolderSpace.compSlabSpaceL (dℓ j)‖
        ≤ ‖b i‖ + ‖∑ j : Fin d, (a i j + a j i) * TauCeti.HolderSpace.compSlabSpaceL (dℓ j)‖ :=
          norm_add_le _ _
      _ ≤ K₀ + 10 * (d : ℝ) * K₀ := add_le_add (hb_le i) hsum
      _ ≤ K := by dsimp only [K]; nlinarith [hK₀_pos, sq_nonneg (d : ℝ)]
  have hcwK : ‖TauCeti.ParabolicC2HolderSpace.euclideanWeightedZerothOrderCoeff a b 0 dℓ d2ℓ‖ ≤
      K := by
    have hcw_eq : TauCeti.ParabolicC2HolderSpace.euclideanWeightedZerothOrderCoeff a b 0 dℓ d2ℓ =
        (∑ i : Fin d, ∑ j : Fin d,
          a i j * TauCeti.HolderSpace.compSlabSpaceL (d2ℓ i j + dℓ i * dℓ j)) +
        ∑ i : Fin d, b i * TauCeti.HolderSpace.compSlabSpaceL (dℓ i) := by
      ext p
      simp [TauCeti.ParabolicC2HolderSpace.euclideanWeightedZerothOrderCoeff_apply]
    rw [hcw_eq]
    have hsum1 : ‖∑ i : Fin d, ∑ j : Fin d,
        a i j * TauCeti.HolderSpace.compSlabSpaceL (d2ℓ i j + dℓ i * dℓ j)‖ ≤
        37 * (d : ℝ) ^ 2 * K₀ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin d, ‖∑ j : Fin d,
              a i j * TauCeti.HolderSpace.compSlabSpaceL (d2ℓ i j + dℓ i * dℓ j)‖
          ≤ ∑ _i : Fin d, (d : ℝ) * (K₀ * 37) := Finset.sum_le_sum fun i _ ↦
            (norm_sum_le _ _).trans (by
              calc ∑ j : Fin d, ‖a i j * TauCeti.HolderSpace.compSlabSpaceL
                      (d2ℓ i j + dℓ i * dℓ j)‖
                  ≤ ∑ _j : Fin d, K₀ * 37 := Finset.sum_le_sum fun j _ ↦ by
                    refine (norm_mul_le _ _).trans ?_
                    have h2 : ‖TauCeti.HolderSpace.compSlabSpaceL (a := 0) (b := T₁)
                        (d2ℓ i j + dℓ i * dℓ j)‖ ≤ 37 := by
                      refine (norm_holderSpace_compSlabSpaceL_le _).trans ?_
                      refine (norm_add_le _ _).trans ?_
                      have hmul : ‖dℓ i * dℓ j‖ ≤ 25 := by
                        refine (norm_mul_le _ _).trans ?_
                        nlinarith [hdℓ i, hdℓ j, norm_nonneg (dℓ i), norm_nonneg (dℓ j)]
                      linarith [hd2ℓ i j]
                    exact mul_le_mul (ha_le i j) h2 (norm_nonneg _) hK₀_pos.le
                _ = (d : ℝ) * (K₀ * 37) := by simp)
        _ = 37 * (d : ℝ) ^ 2 * K₀ := by simp; ring
    have hsum2 : ‖∑ i : Fin d, b i * TauCeti.HolderSpace.compSlabSpaceL (dℓ i)‖ ≤
        5 * (d : ℝ) * K₀ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin d, ‖b i * TauCeti.HolderSpace.compSlabSpaceL (dℓ i)‖
          ≤ ∑ _i : Fin d, K₀ * 5 := Finset.sum_le_sum fun i _ ↦ by
            refine (norm_mul_le _ _).trans ?_
            have h2 : ‖TauCeti.HolderSpace.compSlabSpaceL (a := 0) (b := T₁) (dℓ i)‖ ≤ 5 :=
              (norm_holderSpace_compSlabSpaceL_le _).trans (hdℓ i)
            exact mul_le_mul (hb_le i) h2 (norm_nonneg _) hK₀_pos.le
        _ = 5 * (d : ℝ) * K₀ := by simp; ring
    calc ‖_ + _‖ ≤ 37 * (d : ℝ) ^ 2 * K₀ + 5 * (d : ℝ) * K₀ :=
          (norm_add_le _ _).trans (add_le_add hsum1 hsum2)
      _ ≤ K := by dsimp only [K]; nlinarith [hK₀_pos, Nat.cast_nonneg (α := ℝ) d]
  exact ⟨haK, hbwK, hcwK⟩

private lemma norm_spatialFDerivL_le {α : ℝ≥0} {a b : ℝ} {hab : a < b}
    (u : TauCeti.ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ hab) :
    ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL u‖ ≤ ‖u‖ := by
  rw [TauCeti.ParabolicC2HolderSpace.norm_eq u]
  linarith [norm_nonneg (TauCeti.ParabolicC2HolderSpace.valueL u),
    norm_nonneg (TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL u),
    norm_nonneg (TauCeti.ParabolicC2HolderSpace.timeDerivL u)]

private lemma norm_valueL_le_of_slice_integral_le {α : ℝ≥0} {s T₁ M_int ε : ℝ}
    {hsT : s < T₁} (hMint_nn : 0 ≤ M_int) (hε : 0 < ε)
    (u : TauCeti.ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ hsT)
    (hu_L1 : ∀ qt : Set.Icc s T₁,
      Integrable (fun y ↦ u (TauCeti.ParabolicSpaceTime.slabMk y qt)) volume ∧
      (∫ y, |u (TauCeti.ParabolicSpaceTime.slabMk y qt)|) ≤ M_int) :
    ‖TauCeti.ParabolicC2HolderSpace.valueL u‖ ≤
      ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal)⁻¹ *
        ε ^ (-(d : ℝ)) * M_int + ‖u‖ * ε := by
  set V₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hV₁_pos : 0 < V₁ :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_
  obtain ⟨x, qt, rfl⟩ : ∃ x qt, TauCeti.ParabolicSpaceTime.slabMk x qt = p :=
    ⟨_, _, TauCeti.ParabolicSpaceTime.slabMk_space_slabTime p⟩
  have hf_diff : Differentiable ℝ (fun y ↦ u (TauCeti.ParabolicSpaceTime.slabMk y qt)) :=
    fun y ↦ (u.hasSpatialFDerivAt qt y).differentiableAt
  have hf_der : ∀ y, ‖fderiv ℝ (fun z ↦ u (TauCeti.ParabolicSpaceTime.slabMk z qt)) y‖ ≤
      ‖u‖ := fun y ↦ by
    rw [u.fderiv_eq qt y]
    exact ((TauCeti.ParabolicC2HolderSpace.spatialFDerivL u).norm_coe_le_norm _).trans
      (norm_spatialFDerivL_le u)
  obtain ⟨hint_s, hL1_s⟩ := hu_L1 qt
  have havg := abs_le_inv_volume_ball_mul_integral_add_mul_fderiv hf_diff hint_s
    (norm_nonneg u) hf_der hε x
  change |u (TauCeti.ParabolicSpaceTime.slabMk x qt)| ≤ _
  exact havg.trans (add_le_add (mul_le_mul_of_nonneg_left hL1_s (by positivity)) le_rfl)

private lemma schauder_ball_avg_step_algebra {C_sch V₁ M_int Φ_s τ : ℝ} {d : ℕ}
    (hCsch_pos : 0 < C_sch) (hτ_pos : 0 < τ) :
    C_sch * (τ ^ (-5 : ℝ) *
      (V₁⁻¹ * ((2 * C_sch)⁻¹ * τ ^ (5 : ℕ)) ^ (-(d : ℝ)) * M_int +
        Φ_s * ((2 * C_sch)⁻¹ * τ ^ (5 : ℕ)))) =
      (1 / 2) * Φ_s + 0 +
        (C_sch * V₁⁻¹ * (2 * C_sch) ^ d * M_int) * τ ^ (-(5 * ((d : ℝ) + 1))) := by
  have hε_pow : ((2 * C_sch)⁻¹ * τ ^ (5 : ℕ)) ^ (-(d : ℝ)) =
      (2 * C_sch) ^ d * τ ^ (-(5 * (d : ℝ))) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
      Real.rpow_natCast, ← Real.rpow_natCast τ 5, ← Real.rpow_mul hτ_pos.le]
    congr 2; push_cast; ring
  have hpow_cancel : τ ^ (-5 : ℝ) * τ ^ (5 : ℕ) = 1 := by
    rw [← Real.rpow_natCast τ 5, ← Real.rpow_add hτ_pos]; norm_num
  have hpow_add : τ ^ (-5 : ℝ) * τ ^ (-(5 * (d : ℝ))) = τ ^ (-(5 * ((d : ℝ) + 1))) := by
    rw [← Real.rpow_add hτ_pos]; congr 1; ring
  rw [hε_pow, mul_add, mul_add]
  have h1 : C_sch * (τ ^ (-5 : ℝ) * (Φ_s * ((2 * C_sch)⁻¹ * τ ^ (5 : ℕ)))) = (1 / 2) * Φ_s := by
    calc _ = (C_sch * (2 * C_sch)⁻¹) * (τ ^ (-5 : ℝ) * τ ^ (5 : ℕ)) * Φ_s := by ring
      _ = (1 / 2) * 1 * Φ_s := by rw [hpow_cancel]; congr 1; field_simp
      _ = (1 / 2) * Φ_s := by ring
  have h2 : C_sch * (τ ^ (-5 : ℝ) * (V₁⁻¹ * ((2 * C_sch) ^ d * τ ^ (-(5 * (d : ℝ)))) * M_int)) =
      (C_sch * V₁⁻¹ * (2 * C_sch) ^ d * M_int) * τ ^ (-(5 * ((d : ℝ) + 1))) := by
    calc _ = (C_sch * V₁⁻¹ * (2 * C_sch) ^ d * M_int) * (τ ^ (-5 : ℝ) * τ ^ (-(5 * (d : ℝ)))) := by
          ring
      _ = _ := by rw [hpow_add]
  rw [h1, h2]; ring

private lemma localized_slab_norm_le {T₁ t₁ lam Lam K C_sch M_int : ℝ}
    (hT₁_pos : 0 < T₁) (ht₁_pos : 0 < t₁) (ht₁_lt : t₁ < T₁)
    (hCsch_pos : 0 < C_sch) (hMint_nn : 0 ≤ M_int)
    {a : Fin d → Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b_w : Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {c_w : TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    (ha_parab : TauCeti.ParabolicC2HolderSpace.IsUniformlyParabolic a lam Lam)
    (haK : ∀ i j, ‖a i j‖ ≤ K) (hbwK : ∀ i, ‖b_w i‖ ≤ K) (hcwK : ‖c_w‖ ≤ K)
    (hsch : ∀ {t₀ τ t₁' : ℝ} (hτ₀ : 0 < τ), τ ≤ 1 →
      ∀ (hτt₁ : t₀ + τ < t₁') {ht : t₀ < t₁'}
        (a' : Fin d → Fin d → TauCeti.HolderSpace (1 / 2 : ℝ≥0)
          (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁') ℝ)
        (b' : Fin d → TauCeti.HolderSpace (1 / 2 : ℝ≥0)
          (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁') ℝ)
        (c' : TauCeti.HolderSpace (1 / 2 : ℝ≥0)
          (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁') ℝ),
        TauCeti.ParabolicC2HolderSpace.IsUniformlyParabolic a' lam Lam →
        (∀ i j, ‖a' i j‖ ≤ K) → (∀ i, ‖b' i‖ ≤ K) → ‖c'‖ ≤ K →
        ∀ u : TauCeti.ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ ht,
          ‖TauCeti.ParabolicC2HolderSpace.restrictL
              (le_add_of_nonneg_right hτ₀.le) le_rfl hτt₁ u‖ ≤
            C_sch * (‖TauCeti.ParabolicC2HolderSpace.euclideanParabolicOperatorL
              (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) a' b' c' u‖ +
              τ ^ (-((2 + ((1 / 2 : ℝ≥0) : ℝ)) / (1 - ((1 / 2 : ℝ≥0) : ℝ)))) *
                ‖TauCeti.ParabolicC2HolderSpace.valueL u‖))
    (v : TauCeti.ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin d)) ℝ hT₁_pos)
    (hv_pde : ∀ p, TauCeti.ParabolicC2HolderSpace.euclideanParabolicOperatorL
      (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) a b_w c_w v p = 0)
    (hv_L1 : ∀ q (hq : q ∈ Set.Icc 0 T₁),
      Integrable (fun x ↦ v (TauCeti.ParabolicSpaceTime.slabMk x ⟨q, hq⟩)) volume ∧
      (∫ x, |v (TauCeti.ParabolicSpaceTime.slabMk x ⟨q, hq⟩)|) ≤ M_int) :
    let V₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
    let τ₀ : ℝ := t₁ - max 0 (t₁ - 1 / 2)
    let γ_it : ℝ := 5 * ((d : ℝ) + 1)
    let θ_it : ℝ := (1 + ((1 : ℝ) / 2) ^ γ_it⁻¹) / 2
    let C_it : ℝ := max (1 - (1 : ℝ) / 2)⁻¹
      ((1 - θ_it) ^ (-γ_it) * (1 - (1 : ℝ) / 2 * θ_it ^ (-γ_it))⁻¹)
    ‖TauCeti.ParabolicC2HolderSpace.restrictL ht₁_pos.le le_rfl ht₁_lt v‖ ≤
      C_it * (C_sch * V₁⁻¹ * (2 * C_sch) ^ d * M_int * τ₀ ^ (-γ_it)) := by
  intro V₁ τ₀ γ_it θ_it C_it
  have hV₁_pos : 0 < V₁ :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  set t₀ : ℝ := max 0 (t₁ - 1 / 2)
  have ht₀_nn : 0 ≤ t₀ := le_max_left _ _
  have hτ₀_pos : 0 < τ₀ := by
    have hlt : t₀ < t₁ := max_lt ht₁_pos (by linarith)
    dsimp only [τ₀, t₀] at hlt ⊢; linarith
  have hτ₀_le : τ₀ ≤ 1 / 2 := by
    have := le_max_right (0 : ℝ) (t₁ - 1 / 2); dsimp only [τ₀, t₀]; linarith
  have ht₀_add : t₀ + τ₀ = t₁ := by dsimp only [τ₀, t₀]; ring
  have hγ_it_pos : 0 < γ_it := by dsimp only [γ_it]; positivity
  let Φ : ℝ → ℝ := fun s ↦
    ‖TauCeti.ParabolicC2HolderSpace.restrictL (le_max_left 0 (min s t₁)) le_rfl
      (max_lt hT₁_pos ((min_le_right s t₁).trans_lt ht₁_lt)) v‖
  have hΦ_eq : ∀ s (hs0 : 0 ≤ s) (hst₁ : s ≤ t₁) (hsT : s < T₁),
      Φ s = ‖TauCeti.ParabolicC2HolderSpace.restrictL hs0 le_rfl hsT v‖ := by
    intro s hs0 hst₁ hsT
    exact norm_restrictL_eq_of_eq (le_max_left 0 (min s t₁)) hs0 le_rfl le_rfl
      (max_lt hT₁_pos ((min_le_right s t₁).trans_lt ht₁_lt)) hsT
      (by rw [min_eq_left hst₁, max_eq_right hs0]) v
  have hΦ_bdd : BddAbove (Φ '' Set.Icc t₀ (t₀ + τ₀)) := by
    refine ⟨‖v‖, ?_⟩
    rintro _ ⟨s, _, rfl⟩
    exact norm_restrictL_apply_le' _ _ _ v
  have hΦ_step : ∀ s q, t₀ ≤ s → s < q → q ≤ t₀ + τ₀ →
      Φ q ≤ (1 / 2) * Φ s + 0 +
        (C_sch * V₁⁻¹ * (2 * C_sch) ^ d * M_int) * (q - s) ^ (-γ_it) := by
    intro s q hs_ge hsq hq_le
    rw [ht₀_add] at hq_le
    have hs0 : 0 ≤ s := ht₀_nn.trans hs_ge
    have hq0 : 0 ≤ q := hs0.trans hsq.le
    have hst₁ : s ≤ t₁ := hsq.le.trans hq_le
    have hsT : s < T₁ := hst₁.trans_lt ht₁_lt
    have hqT : q < T₁ := hq_le.trans_lt ht₁_lt
    have hτ_pos : 0 < q - s := sub_pos.mpr hsq
    have hτ_le1 : q - s ≤ 1 := by linarith [hτ₀_le, ht₀_add]
    have hsτ_lt : s + (q - s) < T₁ := by linarith
    obtain ⟨u_s, hu_s⟩ :
        ∃ u, u = TauCeti.ParabolicC2HolderSpace.restrictL hs0 le_rfl hsT v := ⟨_, rfl⟩
    let inc := LipschitzWith.inclusion
      (TauCeti.ParabolicSpaceTime.slab_subset_slab (E := EuclideanSpace ℝ (Fin d))
        hs0 (le_rfl : T₁ ≤ T₁))
    let a_s := fun i j ↦ TauCeti.HolderSpace.compLipschitzL _ inc (a i j)
    let b_s := fun i ↦ TauCeti.HolderSpace.compLipschitzL _ inc (b_w i)
    let c_s := TauCeti.HolderSpace.compLipschitzL _ inc c_w
    have hinc_le : ∀ {f : TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ},
        ‖f‖ ≤ K → ‖TauCeti.HolderSpace.compLipschitzL _ inc f‖ ≤ K := fun hf ↦
      ((TauCeti.HolderSpace.compLipschitzL _ inc).le_of_opNorm_le
        (TauCeti.HolderSpace.norm_compLipschitzL_le_one inc) _).trans ((one_mul _).trans_le hf)
    have hop_zero : TauCeti.ParabolicC2HolderSpace.euclideanParabolicOperatorL
        (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) a_s b_s c_s u_s = 0 := by
      ext p
      have hp := hv_pde (Set.inclusion
        (TauCeti.ParabolicSpaceTime.slab_subset_slab hs0 le_rfl) p)
      rw [TauCeti.ParabolicC2HolderSpace.euclideanParabolicOperatorL_apply] at hp ⊢
      rw [TauCeti.HolderSpace.zero_apply, hu_s]
      simpa only [a_s, b_s, c_s, inc, TauCeti.HolderSpace.compLipschitzL_apply,
        TauCeti.ParabolicC2HolderSpace.restrictL_apply,
        TauCeti.ParabolicC2HolderSpace.spatialFDerivL_restrictL,
        TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL_restrictL,
        TauCeti.ParabolicC2HolderSpace.timeDerivL_restrictL] using hp
    have hsch_q := hsch hτ_pos hτ_le1 hsτ_lt a_s b_s c_s
      (ha_parab.compLipschitz_slab hs0 le_rfl) (fun i j ↦ hinc_le (haK i j))
      (fun i ↦ hinc_le (hbwK i)) (hinc_le hcwK) u_s
    rw [hop_zero, norm_zero, zero_add] at hsch_q
    have hexp5 : -((2 + ((1 / 2 : ℝ≥0) : ℝ)) / (1 - ((1 / 2 : ℝ≥0) : ℝ))) = -5 := by norm_num
    rw [hexp5] at hsch_q
    have hrest_eq : ‖TauCeti.ParabolicC2HolderSpace.restrictL
        (le_add_of_nonneg_right hτ_pos.le) le_rfl hsτ_lt u_s‖ = Φ q := by
      rw [hu_s, hΦ_eq q hq0 hq_le hqT]
      exact norm_restrictL_restrictL_eq hs0 (le_add_of_nonneg_right hτ_pos.le) hq0 hsT hsτ_lt hqT
        (add_sub_cancel s q) v
    have hu_L1 : ∀ qt : Set.Icc s T₁,
        Integrable (fun y ↦ u_s (TauCeti.ParabolicSpaceTime.slabMk y qt)) volume ∧
        (∫ y, |u_s (TauCeti.ParabolicSpaceTime.slabMk y qt)|) ≤ M_int := fun qt ↦ by
      have hqt_0T : (qt : ℝ) ∈ Set.Icc 0 T₁ := ⟨hs0.trans qt.2.1, qt.2.2⟩
      have hslice : (fun y ↦ u_s (TauCeti.ParabolicSpaceTime.slabMk y qt)) =
          fun y ↦ v (TauCeti.ParabolicSpaceTime.slabMk y ⟨(qt : ℝ), hqt_0T⟩) :=
        funext fun y ↦ by
          rw [hu_s, TauCeti.ParabolicC2HolderSpace.restrictL_apply,
            TauCeti.ParabolicSpaceTime.inclusion_slabMk]
      obtain ⟨hint_s0, hL1_s0⟩ := hv_L1 (qt : ℝ) hqt_0T
      refine ⟨by simpa only [hslice] using hint_s0, ?_⟩
      simpa only [show ∀ y, u_s (TauCeti.ParabolicSpaceTime.slabMk y qt) =
        v (TauCeti.ParabolicSpaceTime.slabMk y ⟨(qt : ℝ), hqt_0T⟩) from
        congr_fun hslice] using hL1_s0
    have hΦs_eq : Φ s = ‖u_s‖ := by rw [hu_s]; exact hΦ_eq s hs0 hst₁ hsT
    have hval_bd := norm_valueL_le_of_slice_integral_le hMint_nn
      (by positivity : 0 < (2 * C_sch)⁻¹ * (q - s) ^ (5 : ℕ)) u_s hu_L1
    rw [← hΦs_eq] at hval_bd
    rw [hrest_eq] at hsch_q
    refine hsch_q.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hval_bd (by positivity)) hCsch_pos.le).trans_eq ?_)
    exact schauder_ball_avg_step_algebra hCsch_pos hτ_pos
  have hiter := TauCeti.apply_add_le_max_inv_mul_add_mul_rpow_neg hτ₀_pos
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1) hγ_it_pos
    le_rfl (by positivity) hΦ_bdd hΦ_step
  rw [ht₀_add, zero_add, hΦ_eq t₁ ht₁_pos.le le_rfl ht₁_lt] at hiter
  exact hiter.trans_eq (by dsimp only [C_it, θ_it])

private lemma localized_weighted_v_slice_integral_le {T₁ M_exp : ℝ}
    (hT₁_pos : 0 < T₁) (hM_exp_nn : 0 ≤ M_exp)
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin d)} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cd : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g)
    (hg_nn : ∀ x, 0 ≤ g x) (hgsupp : tsupport g ⊆ Metric.ball x₀ 1)
    {a : Fin d → Fin d → TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b : Fin d → TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    (S₁ : ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (fun t v ↦ A (y t) v) g hT₁_pos a b x₀ 1)
    (S₂ : ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (fun t v ↦ A (y t) v) g hT₁_pos a b x₀ 2)
    (hS1_eq_S2 : ∀ q ∈ Set.Icc 0 T₁, ∀ x, S₁.w q x = S₂.w q x)
    (hgr : ∀ q ∈ Set.Icc 0 T₁,
      ∫ v, Real.exp (1 * japaneseBracket (v - x₀)) * S₂.w q v ≤
        Real.exp (M_exp * q) * ∫ v, Real.exp (1 * japaneseBracket (v - x₀)) * g v)
    (q : ℝ) (hq : q ∈ Set.Icc 0 T₁) :
    Integrable (fun x ↦ S₁.v (TauCeti.ParabolicSpaceTime.slabMk x ⟨q, hq⟩)) volume ∧
    (∫ x, |S₁.v (TauCeti.ParabolicSpaceTime.slabMk x ⟨q, hq⟩)|) ≤
      Real.exp (M_exp * T₁ + 2) * ∫ v, g v := by
  have hg_int : Integrable g volume := hg_cd.continuous.integrable_of_hasCompactSupport hg_cs
  have hv_eq : ∀ x, S₁.v (TauCeti.ParabolicSpaceTime.slabMk x ⟨q, hq⟩) =
      Real.exp (1 * japaneseBracket (x - x₀)) * S₂.w q x := fun x ↦ by
    have h1 := S₁.w_def q x
    rw [Set.projIcc_of_mem hT₁_pos.le hq, hS1_eq_S2 q hq x] at h1
    calc S₁.v (TauCeti.ParabolicSpaceTime.slabMk x ⟨q, hq⟩)
        = Real.exp (1 * japaneseBracket (x - x₀)) *
            (Real.exp (-1 * japaneseBracket (x - x₀)) *
              S₁.v (TauCeti.ParabolicSpaceTime.slabMk x ⟨q, hq⟩)) := by
          rw [← mul_assoc, ← Real.exp_add, show 1 * japaneseBracket (x - x₀) +
            -1 * japaneseBracket (x - x₀) = 0 by ring, Real.exp_zero, one_mul]
      _ = Real.exp (1 * japaneseBracket (x - x₀)) * S₂.w q x := by rw [← h1]
  have hS2_nn : ∀ x, 0 ≤ S₂.w q x := (S₂.nonneg_of_init_nonneg hg_nn).2 q
  have hint_v : Integrable (fun x ↦ S₁.v (TauCeti.ParabolicSpaceTime.slabMk x ⟨q, hq⟩))
      volume := by
    refine Integrable.mono'
      ((integrable_japaneseBracket_rpow_mul_exp_neg 0 1 one_pos x₀).const_mul S₂.decayBound)
      ((TauCeti.ParabolicC2HolderSpace.valueL S₁.v).continuous.comp
        (TauCeti.ParabolicSpaceTime.continuous_slabMk.comp
          (continuous_id.prodMk continuous_const))).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [hv_eq x, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hbd := S₂.abs_w_le q hq x
    calc Real.exp (1 * japaneseBracket (x - x₀)) * |S₂.w q x|
        ≤ Real.exp (1 * japaneseBracket (x - x₀)) *
            (S₂.decayBound * Real.exp (-2 * japaneseBracket (x - x₀))) :=
          mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
      _ = S₂.decayBound * (japaneseBracket x ^ (0 : ℝ) *
            Real.exp (-1 * japaneseBracket (x - x₀))) := by
          rw [Real.rpow_zero, one_mul, one_mul, mul_left_comm, ← Real.exp_add,
            show japaneseBracket (x - x₀) + -2 * japaneseBracket (x - x₀) =
              -1 * japaneseBracket (x - x₀) by ring]
  refine ⟨hint_v, ?_⟩
  have habs_eq : (fun x ↦ |S₁.v (TauCeti.ParabolicSpaceTime.slabMk x ⟨q, hq⟩)|) =
      fun x ↦ Real.exp (1 * japaneseBracket (x - x₀)) * S₂.w q x := funext fun x ↦ by
    rw [hv_eq x, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hS2_nn x))]
  rw [habs_eq]
  have hexp_t : Real.exp (M_exp * q) ≤ Real.exp (M_exp * T₁) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hq.2 hM_exp_nn)
  have hinit_le : (∫ v, Real.exp (1 * japaneseBracket (v - x₀)) * g v) ≤
      Real.exp 2 * ∫ v, g v := by
    have hi1 : Integrable (fun v ↦ Real.exp (1 * japaneseBracket (v - x₀)) * g v) volume :=
      ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_japaneseBracket.comp (continuous_id.sub continuous_const)))).mul
          hg_cd.continuous).integrable_of_hasCompactSupport hg_cs.mul_left
    rw [← integral_const_mul]
    refine integral_mono hi1 (hg_int.const_mul _) fun v ↦ ?_
    by_cases hv : v ∈ tsupport g
    · have hv_ball : ‖v - x₀‖ < 1 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hgsupp hv
      have hjb2 : japaneseBracket (v - x₀) ≤ 2 := by
        rw [japaneseBracket_apply]
        have hsq : 1 + ‖v - x₀‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (v - x₀)]
        calc Real.sqrt (1 + ‖v - x₀‖ ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hsq
          _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith)) (hg_nn v)
    · simp [image_eq_zero_of_notMem_tsupport hv]
  calc ∫ v, Real.exp (1 * japaneseBracket (v - x₀)) * S₂.w q v
      ≤ Real.exp (M_exp * q) * ∫ v, Real.exp (1 * japaneseBracket (v - x₀)) * g v := hgr q hq
    _ ≤ Real.exp (M_exp * T₁) * (Real.exp 2 * ∫ v, g v) :=
        mul_le_mul hexp_t hinit_le
          (integral_nonneg fun v ↦ mul_nonneg (Real.exp_pos _).le (hg_nn v))
          (Real.exp_pos _).le
    _ = Real.exp (M_exp * T₁ + 2) * ∫ v, g v := by rw [← mul_assoc, ← Real.exp_add]

private lemma norm_gradient_classicalExpDecay_le_restrictL {T₁ t₁ : ℝ}
    {hT₁_pos : 0 < T₁} (ht₁_pos : 0 < t₁) (ht₁_lt : t₁ < T₁)
    {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {a : Fin d → Fin d → TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b : Fin d → TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    (S₁ : ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) A g hT₁_pos a b x₀ 1)
    {r : ℝ} (hr : r ∈ Set.Icc t₁ T₁) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (S₁.w r) x‖ ≤
      2 * ‖TauCeti.ParabolicC2HolderSpace.restrictL ht₁_pos.le le_rfl ht₁_lt S₁.v‖ *
        Real.exp (-japaneseBracket (x - x₀)) := by
  set u_t1 := TauCeti.ParabolicC2HolderSpace.restrictL ht₁_pos.le le_rfl ht₁_lt S₁.v
  have hr_0T : r ∈ Set.Icc 0 T₁ := ⟨ht₁_pos.le.trans hr.1, hr.2⟩
  have hw_eq : S₁.w r = fun y ↦ Real.exp (-1 * japaneseBracket (y - x₀)) *
      S₁.v (TauCeti.ParabolicSpaceTime.slabMk y ⟨r, hr_0T⟩) := funext fun y ↦ by
    rw [S₁.w_def r y, Set.projIcc_of_mem hT₁_pos.le hr_0T]
  have hfd_w := TauCeti.ParabolicC2HolderSpace.hasFDerivAt_exp_smul
    (ℓ := fun y ↦ -1 * japaneseBracket (y - x₀))
    ((contDiff_const.mul (contDiff_japaneseBracket.comp
      (contDiff_id.sub contDiff_const))).differentiable (by simp) x) S₁.v ⟨r, hr_0T⟩
  have hfd_eq : fderiv ℝ (S₁.w r) x = Real.exp (-1 * japaneseBracket (x - x₀)) •
      (TauCeti.ParabolicC2HolderSpace.spatialFDerivL S₁.v
        (TauCeti.ParabolicSpaceTime.slabMk x ⟨r, hr_0T⟩) +
        (fderiv ℝ (fun y ↦ -1 * japaneseBracket (y - x₀)) x).smulRight
          (S₁.v (TauCeti.ParabolicSpaceTime.slabMk x ⟨r, hr_0T⟩))) := by
    have := hfd_w.fderiv
    simpa only [hw_eq, smul_eq_mul] using this
  have hgn : ‖gradient (S₁.w r) x‖ = ‖fderiv ℝ (S₁.w r) x‖ := by
    rw [gradient, LinearIsometryEquiv.norm_map]
  rw [hgn, hfd_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hv_le : |S₁.v (TauCeti.ParabolicSpaceTime.slabMk x ⟨r, hr_0T⟩)| ≤ ‖u_t1‖ := by
    have h1 : |u_t1 (TauCeti.ParabolicSpaceTime.slabMk x ⟨r, hr⟩)| ≤
        ‖TauCeti.ParabolicC2HolderSpace.valueL u_t1‖ :=
      (TauCeti.ParabolicC2HolderSpace.valueL u_t1).norm_coe_le_norm _
    have h2 := TauCeti.ParabolicC2HolderSpace.norm_valueL_le u_t1
    have h3 : u_t1 (TauCeti.ParabolicSpaceTime.slabMk x ⟨r, hr⟩) =
        S₁.v (TauCeti.ParabolicSpaceTime.slabMk x ⟨r, hr_0T⟩) := by
      rw [TauCeti.ParabolicC2HolderSpace.restrictL_apply,
        TauCeti.ParabolicSpaceTime.inclusion_slabMk]
    rw [← h3]
    exact h1.trans h2
  have hdv_le : ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL S₁.v
      (TauCeti.ParabolicSpaceTime.slabMk x ⟨r, hr_0T⟩)‖ ≤ ‖u_t1‖ := by
    have h1 : ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL u_t1
        (TauCeti.ParabolicSpaceTime.slabMk x ⟨r, hr⟩)‖ ≤
        ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL u_t1‖ :=
      (TauCeti.ParabolicC2HolderSpace.spatialFDerivL u_t1).norm_coe_le_norm _
    have h3 : TauCeti.ParabolicC2HolderSpace.spatialFDerivL u_t1
        (TauCeti.ParabolicSpaceTime.slabMk x ⟨r, hr⟩) =
        TauCeti.ParabolicC2HolderSpace.spatialFDerivL S₁.v
          (TauCeti.ParabolicSpaceTime.slabMk x ⟨r, hr_0T⟩) := by
      rw [TauCeti.ParabolicC2HolderSpace.spatialFDerivL_restrictL,
        TauCeti.ParabolicSpaceTime.inclusion_slabMk]
    rw [← h3]
    exact h1.trans (norm_spatialFDerivL_le u_t1)
  have hdl_le : ‖fderiv ℝ (fun y ↦ -1 * japaneseBracket (y - x₀)) x‖ ≤ 1 := by
    have htr : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - x₀)
        (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const x₀
    have hc1 := ((contDiff_japaneseBracket.differentiable (by simp)
      (x - x₀)).hasFDerivAt.comp x htr).const_mul (-1)
    have hfd1 : fderiv ℝ (fun y ↦ -1 * japaneseBracket (y - x₀)) x =
        (-1 : ℝ) • fderiv ℝ japaneseBracket (x - x₀) := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hc1.fderiv
    rw [hfd1, norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul]
    exact norm_fderiv_japaneseBracket_le (x - x₀)
  have hsr_le : ‖(fderiv ℝ (fun y ↦ -1 * japaneseBracket (y - x₀)) x).smulRight
      (S₁.v (TauCeti.ParabolicSpaceTime.slabMk x ⟨r, hr_0T⟩))‖ ≤ ‖u_t1‖ := by
    rw [ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs]
    calc ‖fderiv ℝ (fun y ↦ -1 * japaneseBracket (y - x₀)) x‖ *
          |S₁.v (TauCeti.ParabolicSpaceTime.slabMk x ⟨r, hr_0T⟩)|
        ≤ 1 * ‖u_t1‖ := mul_le_mul hdl_le hv_le (abs_nonneg _) zero_le_one
      _ = ‖u_t1‖ := one_mul _
  calc Real.exp (-1 * japaneseBracket (x - x₀)) * ‖_ + _‖
      ≤ Real.exp (-japaneseBracket (x - x₀)) * (‖u_t1‖ + ‖u_t1‖) := by
        rw [neg_one_mul]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hdv_le hsr_le))
          (Real.exp_pos _).le
    _ = 2 * ‖u_t1‖ * Real.exp (-japaneseBracket (x - x₀)) := by ring

private lemma integral_japaneseBracket_mul_grad_le_of_exp_bound
    {x₀ : EuclideanSpace ℝ (Fin d)} {g w : EuclideanSpace ℝ (Fin d) → ℝ}
    {γ M_u C_v : ℝ} (hγ : 0 ≤ γ) (hCv_nn : 0 ≤ C_v)
    (hg_cd : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g)
    (hg_nn : ∀ x, 0 ≤ g x) (hgsupp : tsupport g ⊆ Metric.ball x₀ 1)
    (hw_cd : ContDiff ℝ 2 w)
    (hgrad_pt : ∀ x, ‖gradient w x‖ ≤ 2 * M_u * Real.exp (-japaneseBracket (x - x₀)))
    (hMu_bd : M_u ≤ C_v * ∫ y, g y) :
    ∫ x, japaneseBracket x ^ γ * ‖gradient w x‖ ≤
      (2 * (2 * Real.sqrt 2) ^ γ *
        (∫ y : EuclideanSpace ℝ (Fin d),
          japaneseBracket y ^ γ * Real.exp (-japaneseBracket y)) * C_v) *
        ∫ y, japaneseBracket y ^ γ * g y := by
  set I_exp : ℝ := ∫ y : EuclideanSpace ℝ (Fin d),
    japaneseBracket y ^ γ * Real.exp (-japaneseBracket y)
  have hI_exp_nn : 0 ≤ I_exp := integral_nonneg fun y ↦
    mul_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg y) γ) (Real.exp_pos _).le
  have hg_int : Integrable g volume := hg_cd.continuous.integrable_of_hasCompactSupport hg_cs
  have hS_grad_int : Integrable (fun x ↦ japaneseBracket x ^ γ * ‖gradient w x‖) volume := by
    have hcont : Continuous (fun x ↦ japaneseBracket x ^ γ * ‖gradient w x‖) :=
      (continuous_japaneseBracket_rpow γ).mul
        (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
          (hw_cd.continuous_fderiv (by simp))).norm)
    have hdom := (integrable_japaneseBracket_rpow_mul_exp_neg γ 1 one_pos x₀).const_mul (2 * M_u)
    refine Integrable.mono' hdom hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (Real.rpow_nonneg (japaneseBracket_nonneg x) γ) (norm_nonneg _))]
    calc japaneseBracket x ^ γ * ‖gradient w x‖
        ≤ japaneseBracket x ^ γ * (2 * M_u * Real.exp (-japaneseBracket (x - x₀))) :=
          mul_le_mul_of_nonneg_left (hgrad_pt x) (Real.rpow_nonneg (japaneseBracket_nonneg x) γ)
      _ = 2 * M_u * (japaneseBracket x ^ γ * Real.exp (-1 * japaneseBracket (x - x₀))) := by
          rw [neg_one_mul]; ring
  have hshift_int : (∫ x, japaneseBracket (x - x₀) ^ γ * Real.exp (-japaneseBracket (x - x₀))) =
      I_exp := integral_sub_right_eq_self
    (fun y ↦ japaneseBracket y ^ γ * Real.exp (-japaneseBracket y)) x₀
  have hx0_le : japaneseBracket x₀ ^ γ * ∫ y, g y ≤ 2 ^ γ * ∫ y, japaneseBracket y ^ γ * g y := by
    rw [← integral_const_mul, ← integral_const_mul]
    have hi2 : Integrable (fun y ↦ japaneseBracket y ^ γ * g y) volume :=
      ((continuous_japaneseBracket_rpow γ).mul hg_cd.continuous).integrable_of_hasCompactSupport
        hg_cs.mul_left
    refine integral_mono (hg_int.const_mul _) (hi2.const_mul _) fun y ↦ ?_
    by_cases hy : y ∈ tsupport g
    · have hy_ball : ‖x₀ - y‖ < 1 := by
        simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hgsupp hy
      have hjb_diff : japaneseBracket (x₀ - y) ≤ Real.sqrt 2 := by
        rw [japaneseBracket_apply]
        exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (x₀ - y)])
      have hjb_x0 : japaneseBracket x₀ ≤ 2 * japaneseBracket y := by
        calc japaneseBracket x₀ ≤ Real.sqrt 2 * japaneseBracket y * japaneseBracket (x₀ - y) :=
              japaneseBracket_le_mul_sub x₀ y
          _ ≤ Real.sqrt 2 * japaneseBracket y * Real.sqrt 2 :=
              mul_le_mul_of_nonneg_left hjb_diff
                (mul_nonneg (Real.sqrt_nonneg _) (japaneseBracket_nonneg _))
          _ = (Real.sqrt 2 * Real.sqrt 2) * japaneseBracket y := by ring
          _ = 2 * japaneseBracket y := by rw [Real.mul_self_sqrt (by norm_num)]
      have hpow : japaneseBracket x₀ ^ γ ≤ 2 ^ γ * japaneseBracket y ^ γ := by
        calc japaneseBracket x₀ ^ γ ≤ (2 * japaneseBracket y) ^ γ :=
              Real.rpow_le_rpow (japaneseBracket_nonneg _) hjb_x0 hγ
          _ = 2 ^ γ * japaneseBracket y ^ γ :=
              Real.mul_rpow (by norm_num) (japaneseBracket_nonneg _)
      calc japaneseBracket x₀ ^ γ * g y ≤ (2 ^ γ * japaneseBracket y ^ γ) * g y :=
            mul_le_mul_of_nonneg_right hpow (hg_nn y)
        _ = 2 ^ γ * (japaneseBracket y ^ γ * g y) := mul_assoc _ _ _
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have hdom_int : Integrable (fun x ↦ japaneseBracket (x - x₀) ^ γ *
      Real.exp (-japaneseBracket (x - x₀))) volume := by
    have h0 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        japaneseBracket y ^ γ * Real.exp (-japaneseBracket y)) volume := by
      simpa only [sub_zero, neg_one_mul] using
        integrable_japaneseBracket_rpow_mul_exp_neg γ 1 one_pos (0 : EuclideanSpace ℝ (Fin d))
    exact h0.comp_sub_right x₀
  have hpref_nn : 0 ≤ (Real.sqrt 2 * japaneseBracket x₀) ^ γ :=
    Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (japaneseBracket_nonneg _)) γ
  calc ∫ x, japaneseBracket x ^ γ * ‖gradient w x‖
      ≤ ∫ x, (Real.sqrt 2 * japaneseBracket x₀) ^ γ * (2 * M_u) *
            (japaneseBracket (x - x₀) ^ γ * Real.exp (-japaneseBracket (x - x₀))) :=
        integral_mono hS_grad_int (hdom_int.const_mul _) fun x ↦ by
          calc japaneseBracket x ^ γ * ‖gradient w x‖
              ≤ ((Real.sqrt 2 * japaneseBracket x₀) ^ γ * japaneseBracket (x - x₀) ^ γ) *
                  (2 * M_u * Real.exp (-japaneseBracket (x - x₀))) :=
                mul_le_mul (japaneseBracket_rpow_le_mul_sub hγ x x₀) (hgrad_pt x)
                  (norm_nonneg _)
                  (mul_nonneg hpref_nn (Real.rpow_nonneg (japaneseBracket_nonneg _) γ))
            _ = _ := by ring
    _ = (Real.sqrt 2 * japaneseBracket x₀) ^ γ * (2 * M_u) * I_exp := by
        rw [integral_const_mul, hshift_int]
    _ ≤ (Real.sqrt 2 * japaneseBracket x₀) ^ γ * (2 * (C_v * ∫ y, g y)) * I_exp := by
        gcongr
    _ = 2 * (Real.sqrt 2) ^ γ * I_exp * C_v * (japaneseBracket x₀ ^ γ * ∫ y, g y) := by
        rw [Real.mul_rpow (Real.sqrt_nonneg _) (japaneseBracket_nonneg _)]; ring
    _ ≤ 2 * (Real.sqrt 2) ^ γ * I_exp * C_v * (2 ^ γ * ∫ y, japaneseBracket y ^ γ * g y) :=
        mul_le_mul_of_nonneg_left hx0_le (by positivity)
    _ = (2 * (2 * Real.sqrt 2) ^ γ * I_exp * C_v) * ∫ y, japaneseBracket y ^ γ * g y := by
        rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _)]; ring

private lemma exists_localized_weighted_grad_bound
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T T₁ t₁ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    (hT₁_pos : 0 < T₁) (hT₁_lt : T₁ < T)
    (ht₁_pos : 0 < t₁) (ht₁_lt : t₁ < T₁)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ C_loc ≥ 0, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ ∞ g → HasCompactSupport g → (∀ x, 0 ≤ g x) →
      tsupport g ⊆ Metric.ball x₀ 1 →
      ∀ {a : Fin d → Fin d →
        TauCeti.HolderSpace (1 / 2 : ℝ≥0)
          (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
      {b : Fin d →
        TauCeti.HolderSpace (1 / 2 : ℝ≥0)
          (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
      {x₁ : EuclideanSpace ℝ (Fin d)} {c : ℝ}, 0 < c →
      ∀ (S : ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
          (fun t v ↦ A (y t) v) g hT₁_pos a b x₁ c),
      ∀ r ∈ Set.Icc t₁ T₁,
        ∫ x, japaneseBracket x ^ γ * ‖gradient (S.w r) x‖ ≤
          C_loc * ∫ x, japaneseBracket x ^ γ * g x := by
  obtain ⟨lam, Lam, C_A, M_y, a, b, hlam_pos, _, _, _, ha_parab, ha_apply, hb_apply, _⟩ :=
    hsol.exists_parabolic_holder_coeffs_on_slab hsys hinit hT₁_pos hT₁_lt
  obtain ⟨M_exp, hM_exp_nn, hexp_gron⟩ :=
    hsol.exists_classical_exp_gronwall_of_nonneg hsys hT₁_pos hT₁_lt one_pos
  set K₀ : ℝ := (∑ i : Fin d, ∑ j : Fin d, ‖a i j‖) + (∑ i : Fin d, ‖b i‖) + 1
  have hK₀_pos : 0 < K₀ := by
    have h1 : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖a i j‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have h2 : 0 ≤ ∑ i : Fin d, ‖b i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [K₀]; linarith
  have ha_le : ∀ i j, ‖a i j‖ ≤ K₀ := fun i j ↦ by
    have h1 : ‖a i j‖ ≤ ∑ j' : Fin d, ‖a i j'‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin d, ‖a i j'‖ ≤ ∑ i' : Fin d, ∑ j' : Fin d, ‖a i' j'‖ :=
      Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    have h3 : 0 ≤ ∑ i' : Fin d, ‖b i'‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [K₀]; linarith
  have hb_le : ∀ i, ‖b i‖ ≤ K₀ := fun i ↦ by
    have h1 : ‖b i‖ ≤ ∑ i' : Fin d, ‖b i'‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ i' : Fin d, ∑ j' : Fin d, ‖a i' j'‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [K₀]; linarith
  set K : ℝ := (1 + 10 * (d : ℝ) + 37 * (d : ℝ) ^ 2) * K₀
  have hK_nn : 0 ≤ K := by positivity
  obtain ⟨C_sch, hCsch_pos, hsch⟩ :=
    exists_norm_restrictL_le_euclideanParabolicOperatorL_add_rpow_mul_norm_valueL
      (ι := Fin d) (α := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num)
      (Lam := Lam) hlam_pos hK_nn
  set V₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hV₁_pos : 0 < V₁ :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  set τ₀ : ℝ := t₁ - max 0 (t₁ - 1 / 2)
  have hτ₀_pos : 0 < τ₀ := by
    have hlt : max 0 (t₁ - 1 / 2) < t₁ := max_lt ht₁_pos (by linarith)
    dsimp only [τ₀]; linarith
  set γ_it : ℝ := 5 * ((d : ℝ) + 1)
  set θ_it : ℝ := (1 + ((1 : ℝ) / 2) ^ γ_it⁻¹) / 2
  set C_it : ℝ := max (1 - (1 : ℝ) / 2)⁻¹
    ((1 - θ_it) ^ (-γ_it) * (1 - (1 : ℝ) / 2 * θ_it ^ (-γ_it))⁻¹)
  set I_exp : ℝ := ∫ y : EuclideanSpace ℝ (Fin d),
    japaneseBracket y ^ γ * Real.exp (-japaneseBracket y)
  set C_v : ℝ := C_it * (C_sch * V₁⁻¹ * (2 * C_sch) ^ d * Real.exp (M_exp * T₁ + 2) *
    τ₀ ^ (-γ_it))
  set C_loc : ℝ := max 0 (2 * (2 * Real.sqrt 2) ^ γ * I_exp * C_v)
  refine ⟨C_loc, le_max_left _ _, fun x₀ g hg_cd hg_cs hg_nn hgsupp {a' b' x₁ c'} _ S r hr ↦ ?_⟩
  obtain ⟨Lam_d, L_t, hLam_d, hLt, hA_nn_d, hA_bdd_d, hA_cont_d, hA_c1_d, hA_lip_d⟩ :=
    hsol.exists_timeDep_diffusion_bounds hsys hinit hT₁_pos hT₁_lt
  obtain ⟨S₁⟩ := exists_classicalExpDecaySolution_of_coeffs (α := (1 / 2 : ℝ≥0))
    (by norm_num) (by norm_num) (A := fun t v ↦ A (y t) v) hT₁_pos hlam_pos a b
    ha_parab ha_apply hb_apply hA_c1_d hg_cd hg_cs x₀ one_pos
  obtain ⟨S₂⟩ := exists_classicalExpDecaySolution_of_coeffs (α := (1 / 2 : ℝ≥0))
    (by norm_num) (by norm_num) (A := fun t v ↦ A (y t) v) hT₁_pos hlam_pos a b
    ha_parab ha_apply hb_apply hA_c1_d hg_cd hg_cs x₀ two_pos
  have hS1_eq_S2 : ∀ q ∈ Set.Icc 0 T₁, ∀ x, S₁.w q x = S₂.w q x :=
    S₁.eq_of_eq_init hLam_d hLt hA_nn_d hA_bdd_d hA_cont_d hA_c1_d hA_lip_d S₂ (fun _ ↦ rfl)
  have hS_eq_S1 : ∀ q ∈ Set.Icc 0 T₁, ∀ x, S.w q x = S₁.w q x :=
    S.eq_of_eq_init hLam_d hLt hA_nn_d hA_bdd_d hA_cont_d hA_c1_d hA_lip_d S₁ (fun _ ↦ rfl)
  obtain ⟨dℓ', d2ℓ', hdℓ'_eq, hd2ℓ'_eq, hdℓ'_norm, hd2ℓ'_norm⟩ :=
    exists_holderSpace_derivs_neg_mul_japaneseBracket_sub (d := d) 1 x₀
  have hdℓ_eq : ∀ i,
      japaneseBracketWeightFirstDeriv (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) x₀ 1 i = dℓ' i :=
    fun i ↦ TauCeti.HolderSpace.ext fun z ↦ by
      rw [japaneseBracketWeightFirstDeriv_apply, hdℓ'_eq]
  have hd2ℓ_eq : ∀ i j,
      japaneseBracketWeightSecondDeriv (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) x₀ 1 i j = d2ℓ' i j :=
    fun i j ↦ TauCeti.HolderSpace.ext fun z ↦ by
      rw [japaneseBracketWeightSecondDeriv_apply, hd2ℓ'_eq]
  have hdℓ_norm : ∀ i,
      ‖japaneseBracketWeightFirstDeriv (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) x₀ 1 i‖ ≤ 5 :=
    fun i ↦ by simpa [hdℓ_eq i] using hdℓ'_norm i
  have hd2ℓ_norm : ∀ i j,
      ‖japaneseBracketWeightSecondDeriv (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) x₀ 1 i j‖ ≤ 12 :=
    fun i j ↦ by simpa [hd2ℓ_eq i j] using hd2ℓ'_norm i j
  obtain ⟨haK, hbwK, hcwK⟩ := weighted_coeffs_norm_le hK₀_pos ha_le hb_le hdℓ_norm hd2ℓ_norm
  set M_int : ℝ := Real.exp (M_exp * T₁ + 2) * ∫ y, g y
  have hMint_nn : 0 ≤ M_int := mul_nonneg (Real.exp_pos _).le (integral_nonneg hg_nn)
  have hv_L1 : ∀ q (hq : q ∈ Set.Icc 0 T₁),
      Integrable (fun x ↦ S₁.v (TauCeti.ParabolicSpaceTime.slabMk x ⟨q, hq⟩)) volume ∧
      (∫ x, |S₁.v (TauCeti.ParabolicSpaceTime.slabMk x ⟨q, hq⟩)|) ≤ M_int :=
    localized_weighted_v_slice_integral_le hT₁_pos hM_exp_nn hg_cd hg_cs hg_nn hgsupp S₁ S₂
      hS1_eq_S2 (hexp_gron hg_nn (by norm_num : (1 : ℝ) < 2) S₂)
  obtain ⟨u_t1, hu_t1⟩ :
      ∃ u, u = TauCeti.ParabolicC2HolderSpace.restrictL ht₁_pos.le le_rfl ht₁_lt S₁.v := ⟨_, rfl⟩
  have hu_t1_bd : ‖u_t1‖ ≤ C_v * ∫ y, g y := by
    rw [hu_t1]
    have hbd := localized_slab_norm_le hT₁_pos ht₁_pos ht₁_lt hCsch_pos hMint_nn
      ha_parab haK hbwK hcwK hsch S₁.v S₁.hv_pde hv_L1
    exact hbd.trans_eq (by dsimp only [C_v, C_it, θ_it, γ_it, τ₀, V₁, M_int]; ring)
  have hr_0T : r ∈ Set.Icc 0 T₁ := ⟨ht₁_pos.le.trans hr.1, hr.2⟩
  have hgrad_pt : ∀ x, ‖gradient (S.w r) x‖ ≤
      2 * ‖u_t1‖ * Real.exp (-japaneseBracket (x - x₀)) := fun x ↦ by
    rw [hu_t1, show S.w r = S₁.w r from funext (hS_eq_S1 r hr_0T)]
    convert norm_gradient_classicalExpDecay_le_restrictL ht₁_pos ht₁_lt S₁ hr x
  have hCv_nn : 0 ≤ C_v := by
    have hCit_nn : 0 ≤ C_it := le_trans (by norm_num) (le_max_left _ _)
    dsimp only [C_v]; positivity
  refine (integral_japaneseBracket_mul_grad_le_of_exp_bound hγ hCv_nn hg_cd hg_cs hg_nn hgsupp
    (S.contDiff_two r hr_0T) hgrad_pt hu_t1_bd).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_right _ _)
    (integral_nonneg fun y ↦ mul_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg y) γ) (hg_nn y))

/-! ### Section 2: Peeling partition of unity and global $L^1_\gamma$ gradient smoothing -/

private lemma peeling_sum_eq_one_sub_prod {N : ℕ} (φ : Fin N → ℝ) :
    ∑ k : Fin N, (∏ j ∈ Finset.univ.filter (· < k), (1 - φ j)) * φ k =
      1 - ∏ j : Fin N, (1 - φ j) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hsub : ∀ k : Fin n,
        Finset.univ.filter (· < k.castSucc) =
          (Finset.univ.filter (· < k)).map Fin.castSuccEmb := fun k ↦ by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply]
      constructor
      · intro hx
        refine ⟨⟨x.1, lt_trans hx k.2⟩, hx, by ext; rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact hj
    have hsum_cast : ∑ k : Fin n,
        (∏ j ∈ Finset.univ.filter (· < k.castSucc), (1 - φ j)) * φ k.castSucc =
        1 - ∏ j : Fin n, (1 - φ j.castSucc) := by
      have heq : ∀ k : Fin n,
          (∏ j ∈ Finset.univ.filter (· < k.castSucc), (1 - φ j)) * φ k.castSucc =
          (∏ j ∈ Finset.univ.filter (· < k), (1 - φ j.castSucc)) * φ k.castSucc := fun k ↦ by
        rw [hsub k, Finset.prod_map]; rfl
      simp_rw [heq]
      exact ih (fun j ↦ φ j.castSucc)
    have hlast : Finset.univ.filter (· < Fin.last n) =
        Finset.univ.map Fin.castSuccEmb := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply]
      constructor
      · intro hx; exact ⟨⟨x.1, hx⟩, by ext; rfl⟩
      · rintro ⟨j, rfl⟩; exact j.2
    rw [hsum_cast, hlast, Finset.prod_map]
    simp only [Fin.castSuccEmb_apply]
    ring

private lemma exists_peeling_decomp_nonneg {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hg_nn : ∀ x, 0 ≤ g x) :
    ∃ (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d))
      (g_k : Fin N → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ k, ContDiff ℝ ∞ (g_k k) ∧ HasCompactSupport (g_k k) ∧
        (∀ z, 0 ≤ g_k k z) ∧ tsupport (g_k k) ⊆ Metric.ball (x k) 1) ∧
      (∀ z, g z = ∑ k : Fin N, g_k k z) := by
  have hcov : tsupport g ⊆ ⋃ c ∈ tsupport g, Metric.ball c (1 / 2) := fun z hz ↦
    Set.mem_biUnion hz (Metric.mem_ball_self (by norm_num))
  obtain ⟨t, _ht_sub, ht_fin, ht_cov⟩ := hgc.isCompact.elim_finite_subcover_image
    (fun c _ ↦ Metric.isOpen_ball) hcov
  let s : Finset (EuclideanSpace ℝ (Fin d)) := ht_fin.toFinset
  let e : Fin s.card ≃ s := s.equivFin.symm
  let x : Fin s.card → EuclideanSpace ℝ (Fin d) := fun k ↦ (e k).1
  let bump : Fin s.card → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    fun _ ↦ ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  let φ : Fin s.card → EuclideanSpace ℝ (Fin d) → ℝ := fun k z ↦ (bump k) (z - x k)
  have hφ_cd : ∀ k, ContDiff ℝ ∞ (φ k) := fun k ↦
    (bump k).contDiff.comp (contDiff_id.sub contDiff_const)
  have hφ_01 : ∀ k z, 0 ≤ φ k z ∧ φ k z ≤ 1 := fun k z ↦
    ⟨(bump k).nonneg, (bump k).le_one⟩
  have hφ_one : ∀ k z, z ∈ Metric.ball (x k) (1 / 2) → φ k z = 1 := fun k z hz ↦ by
    apply (bump k).one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    exact hz.le
  have hφ_supp : ∀ k, tsupport (φ k) ⊆ Metric.ball (x k) 1 := fun k ↦ by
    have hzero : ∀ z, z ∉ Metric.closedBall (x k) (3 / 4) → φ k z = 0 := fun z hz ↦ by
      change (bump k) (z - x k) = 0
      apply image_eq_zero_of_notMem_tsupport
      rw [(bump k).tsupport_eq]
      intro hmem
      apply hz
      simpa [Metric.mem_closedBall, dist_eq_norm, bump] using hmem
    have hsub_cl : tsupport (φ k) ⊆ Metric.closedBall (x k) (3 / 4) :=
      closure_minimal (fun z hz ↦ by
        by_contra hnot; exact hz (hzero z hnot)) Metric.isClosed_closedBall
    exact hsub_cl.trans (Metric.closedBall_subset_ball (by norm_num))
  let g_k : Fin s.card → EuclideanSpace ℝ (Fin d) → ℝ := fun k z ↦
    (∏ j ∈ Finset.univ.filter (· < k), (1 - φ j z)) * φ k z * g z
  refine ⟨s.card, x, g_k, fun k ↦ ⟨?_, ?_, ?_, ?_⟩, fun z ↦ ?_⟩
  · exact ((contDiff_prod fun j _ ↦ contDiff_const.sub (hφ_cd j)).mul (hφ_cd k)).mul hg
  · have hsub : tsupport (g_k k) ⊆ tsupport g := by
      refine closure_minimal (fun z hz ↦ subset_closure ?_) isClosed_closure
      intro hgz; apply hz; simp [g_k, hgz]
    exact hgc.of_isClosed_subset isClosed_closure hsub
  · intro z
    exact mul_nonneg (mul_nonneg
      (Finset.prod_nonneg fun j _ ↦ by linarith [(hφ_01 j z).2]) (hφ_01 k z).1) (hg_nn z)
  · have hsub : tsupport (g_k k) ⊆ tsupport (φ k) := by
      refine closure_minimal (fun z hz ↦ subset_closure ?_) isClosed_closure
      intro hφz; apply hz; simp [g_k, hφz]
    exact hsub.trans (hφ_supp k)
  · have hsum : ∑ k : Fin s.card, g_k k z = (1 - ∏ j : Fin s.card, (1 - φ j z)) * g z := by
      dsimp only [g_k]
      rw [← Finset.sum_mul, peeling_sum_eq_one_sub_prod]
    rw [hsum]
    by_cases hz : z ∈ tsupport g
    · obtain ⟨c, hc_mem, hzc⟩ := Set.mem_iUnion₂.mp (ht_cov hz)
      have hc_s : c ∈ s := ht_fin.mem_toFinset.mpr hc_mem
      set k₀ : Fin s.card := e.symm ⟨c, hc_s⟩
      have hx_k0 : x k₀ = c := by simp [x, k₀]
      have hφ_k0 : φ k₀ z = 1 := hφ_one k₀ z (by rwa [hx_k0])
      have hprod0 : ∏ j : Fin s.card, (1 - φ j z) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k₀) (by rw [hφ_k0, sub_self])
      rw [hprod0, sub_zero, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hz]

private lemma integrable_japaneseBracket_rpow_mul_norm_gradient
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {T₁ : ℝ} {hT₁_pos : 0 < T₁}
    {ah : Fin d → Fin d → TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {bh : Fin d → TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {xh : EuclideanSpace ℝ (Fin d)} {ch γ : ℝ} (hch : 0 < ch)
    (Sh : ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (fun t v ↦ A (y t) v) h hT₁_pos ah bh xh ch)
    {r : ℝ} (hr_0T : r ∈ Set.Icc 0 T₁) :
    Integrable (fun x ↦ japaneseBracket x ^ γ * ‖gradient (Sh.w r) x‖) volume := by
  have hcont : Continuous (fun x ↦ japaneseBracket x ^ γ * ‖gradient (Sh.w r) x‖) :=
    (continuous_japaneseBracket_rpow γ).mul
      (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        ((Sh.contDiff_two r hr_0T).continuous_fderiv (by simp))).norm)
  refine Integrable.mono'
    ((integrable_japaneseBracket_rpow_mul_exp_neg γ ch hch xh).const_mul Sh.decayBound)
    hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
    (Real.rpow_nonneg (japaneseBracket_nonneg x) γ) (norm_nonneg _))]
  calc japaneseBracket x ^ γ * ‖gradient (Sh.w r) x‖
      ≤ japaneseBracket x ^ γ * (Sh.decayBound * Real.exp (-ch * japaneseBracket (x - xh))) :=
        mul_le_mul_of_nonneg_left (Sh.norm_gradient_le r hr_0T x)
          (Real.rpow_nonneg (japaneseBracket_nonneg x) γ)
    _ = Sh.decayBound *
          (japaneseBracket x ^ γ * Real.exp (-ch * japaneseBracket (x - xh))) := by ring

private lemma weighted_grad_smoothing_of_nonneg
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T T₁ t₁ γ C_loc : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    {hT₁_pos : 0 < T₁} (hT₁_lt : T₁ < T) (ht₁_pos : 0 < t₁)
    (hloc : ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ ∞ g → HasCompactSupport g → (∀ x, 0 ≤ g x) →
      tsupport g ⊆ Metric.ball x₀ 1 →
      ∀ {a : Fin d → Fin d → TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
      {b : Fin d → TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
      {x₁ : EuclideanSpace ℝ (Fin d)} {c : ℝ}, 0 < c →
      ∀ (S : ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
          (fun t v ↦ A (y t) v) g hT₁_pos a b x₁ c),
      ∀ r ∈ Set.Icc t₁ T₁,
        ∫ x, japaneseBracket x ^ γ * ‖gradient (S.w r) x‖ ≤
          C_loc * ∫ x, japaneseBracket x ^ γ * g x)
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_cd : ContDiff ℝ ∞ h) (hh_cs : HasCompactSupport h) (hh_nn : ∀ x, 0 ≤ h x)
    {ah : Fin d → Fin d → TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {bh : Fin d → TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {xh : EuclideanSpace ℝ (Fin d)} {ch : ℝ} (hch : 0 < ch)
    (Sh : ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (fun t v ↦ A (y t) v) h hT₁_pos ah bh xh ch)
    {r : ℝ} (hr : r ∈ Set.Icc t₁ T₁) :
    ∫ x, japaneseBracket x ^ γ * ‖gradient (Sh.w r) x‖ ≤
      C_loc * ∫ x, japaneseBracket x ^ γ * h x := by
  have hr_0T : r ∈ Set.Icc 0 T₁ := ⟨ht₁_pos.le.trans hr.1, hr.2⟩
  obtain ⟨N, xk, hk, hreg, hsum⟩ := exists_peeling_decomp_nonneg hh_cd hh_cs hh_nn
  choose ak bk hSk using fun k : Fin N ↦
    hsol.exists_classicalExpDecaySolution hsys hinit hT₁_pos hT₁_lt
      (hreg k).1 (hreg k).2.1 (xk k) one_pos
  let Sk := fun k ↦ Classical.choice (hSk k)
  obtain ⟨Lam_d, L_t, hLam_d, hLt, hA_nn_d, hA_bdd_d, hA_cont_d, hA_c1_d, hA_lip_d⟩ :=
    hsol.exists_timeDep_diffusion_bounds hsys hinit hT₁_pos hT₁_lt
  have hlin := Sh.eq_linear_sum hLam_d hLt hA_nn_d hA_bdd_d hA_cont_d hA_c1_d hA_lip_d
    Finset.univ (fun _ ↦ (1 : ℝ)) hk ak bk xk (fun _ ↦ 1) Sk
    (fun z ↦ by simpa using hsum z) r hr_0T
  have hgrad_sum : ∀ z, gradient (Sh.w r) z = ∑ k : Fin N, gradient ((Sk k).w r) z := by
    intro z
    have hfun : Sh.w r = fun y ↦ ∑ k : Fin N, (Sk k).w r y := funext fun y ↦ by
      simpa using hlin y
    rw [hfun]
    have hfd : fderiv ℝ (fun y ↦ ∑ k : Fin N, (Sk k).w r y) z =
        ∑ k : Fin N, fderiv ℝ ((Sk k).w r) z := by
      have h1 : HasFDerivAt (fun y ↦ ∑ k : Fin N, (Sk k).w r y)
          (∑ k : Fin N, fderiv ℝ ((Sk k).w r) z) z :=
        HasFDerivAt.fun_sum fun k _ ↦ (((Sk k).contDiff_two r hr_0T).differentiable
          (by norm_num) z).hasFDerivAt
      exact h1.fderiv
    simp only [gradient, hfd, map_sum]
  have hint_k : ∀ k : Fin N,
      Integrable (fun z ↦ japaneseBracket z ^ γ * ‖gradient ((Sk k).w r) z‖) volume :=
    fun k ↦ integrable_japaneseBracket_rpow_mul_norm_gradient one_pos (Sk k) hr_0T
  have hint_Sh : Integrable (fun z ↦ japaneseBracket z ^ γ * ‖gradient (Sh.w r) z‖) volume :=
    integrable_japaneseBracket_rpow_mul_norm_gradient hch Sh hr_0T
  have hint_hk : ∀ k : Fin N, Integrable (fun z ↦ japaneseBracket z ^ γ * hk k z) volume :=
    fun k ↦ ((continuous_japaneseBracket_rpow γ).mul
      (hreg k).1.continuous).integrable_of_hasCompactSupport
      (hreg k).2.1.mul_left
  calc ∫ z, japaneseBracket z ^ γ * ‖gradient (Sh.w r) z‖
      ≤ ∫ z, ∑ k : Fin N, japaneseBracket z ^ γ * ‖gradient ((Sk k).w r) z‖ :=
        integral_mono hint_Sh (integrable_finsetSum Finset.univ fun k _ ↦ hint_k k) fun z ↦ by
          rw [hgrad_sum z, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _)
            (Real.rpow_nonneg (japaneseBracket_nonneg z) γ)
    _ = ∑ k : Fin N, ∫ z, japaneseBracket z ^ γ * ‖gradient ((Sk k).w r) z‖ :=
        integral_finsetSum Finset.univ fun k _ ↦ hint_k k
    _ ≤ ∑ k : Fin N, C_loc * ∫ z, japaneseBracket z ^ γ * hk k z :=
        Finset.sum_le_sum fun k _ ↦
          hloc (xk k) (hk k) (hreg k).1 (hreg k).2.1 (hreg k).2.2.1 (hreg k).2.2.2 one_pos
            (Sk k) r hr
    _ = C_loc * ∫ z, ∑ k : Fin N, japaneseBracket z ^ γ * hk k z := by
        rw [← Finset.mul_sum, integral_finsetSum Finset.univ fun k _ ↦ hint_hk k]
    _ = C_loc * ∫ z, japaneseBracket z ^ γ * h z := by
        congr 1; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [← Finset.mul_sum, ← hsum z]

/-- **Positive-time global $L^1_\gamma$ gradient smoothing for `ClassicalExpDecaySolution`**:
for any $0 < t_1 < T_1 < T$ and $\gamma \ge 0$, there exists $C_{\mathrm{grad}} \ge 0$ such that
for every $g \in C_c^\infty(\mathbb{R}^d)$, every `ClassicalExpDecaySolution` $S$ with initial data
$g$, and every $r \in [t_1, T_1]$,
$\int \langle x \rangle^\gamma \|\nabla S.w(r, x)\|\,dx \le
C_{\mathrm{grad}} \int \langle x \rangle^\gamma |g(x)|\,dx$. -/
theorem IsRegularParabolicODESolutionOn.exists_classical_weighted_grad_smoothing
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T T₁ t₁ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    (hT₁_pos : 0 < T₁) (hT₁_lt : T₁ < T)
    (ht₁_pos : 0 < t₁) (ht₁_lt : t₁ < T₁)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ C_grad ≥ 0, ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ {a : Fin d → Fin d →
        TauCeti.HolderSpace (1 / 2 : ℝ≥0)
          (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
      {b : Fin d →
        TauCeti.HolderSpace (1 / 2 : ℝ≥0)
          (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
      {x₀ : EuclideanSpace ℝ (Fin d)} {c : ℝ}, 0 < c →
      ∀ (S : ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
          (fun t v ↦ A (y t) v) g hT₁_pos a b x₀ c),
      ∀ r ∈ Set.Icc t₁ T₁,
        ∫ x, japaneseBracket x ^ γ * ‖gradient (S.w r) x‖ ≤
          C_grad * ∫ x, japaneseBracket x ^ γ * |g x| := by
  obtain ⟨C_loc, hCloc_nn, hloc⟩ :=
    exists_localized_weighted_grad_bound hsys hinit hsol hT₁_pos hT₁_lt ht₁_pos ht₁_lt hγ
  refine ⟨C_loc, hCloc_nn, fun {g} hg_cd hg_cs {a b x₀ c} hc S r hr ↦ ?_⟩
  have hr_0T : r ∈ Set.Icc 0 T₁ := ⟨ht₁_pos.le.trans hr.1, hr.2⟩
  obtain ⟨ψ, hψ_cd, hψ_cs, hψ_nn, _, hsplit⟩ := exists_smooth_pos_neg_approx hg_cd hg_cs
  have hψ_int : Integrable (fun x ↦ japaneseBracket x ^ γ * ψ x) volume :=
    ((continuous_japaneseBracket_rpow γ).mul hψ_cd.continuous).integrable_of_hasCompactSupport
      hψ_cs.mul_left
  have hg_abs_int : Integrable (fun x ↦ japaneseBracket x ^ γ * |g x|) volume :=
    ((continuous_japaneseBracket_rpow γ).mul hg_cd.continuous.abs).integrable_of_hasCompactSupport
      (hg_cs.comp_left abs_zero).mul_left
  set I_ψ : ℝ := ∫ x, japaneseBracket x ^ γ * ψ x
  have hIψ_nn : 0 ≤ I_ψ := integral_nonneg fun x ↦
    mul_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg x) γ) (hψ_nn x)
  obtain ⟨Lam_d, L_t, hLam_d, hLt, hA_nn_d, hA_bdd_d, hA_cont_d, hA_c1_d, hA_lip_d⟩ :=
    hsol.exists_timeDep_diffusion_bounds hsys hinit hT₁_pos hT₁_lt
  have hstep : ∀ ε > 0, ∫ x, japaneseBracket x ^ γ * ‖gradient (S.w r) x‖ ≤
      C_loc * (∫ x, japaneseBracket x ^ γ * |g x|) + C_loc * I_ψ * ε := by
    intro ε hε
    obtain ⟨gp, gn, hgp_cd, hgp_cs, hgp_nn, hgn_cd, hgn_cs, hgn_nn, hsub, hadd⟩ := hsplit hε
    obtain ⟨ap, bp, ⟨Sp⟩⟩ := hsol.exists_classicalExpDecaySolution hsys hinit hT₁_pos hT₁_lt
      hgp_cd hgp_cs 0 one_pos
    obtain ⟨an, bn, ⟨Sn⟩⟩ := hsol.exists_classicalExpDecaySolution hsys hinit hT₁_pos hT₁_lt
      hgn_cd hgn_cs 0 one_pos
    have hlin := S.eq_linear_comb hLam_d hLt hA_nn_d hA_bdd_d hA_cont_d hA_c1_d hA_lip_d
      Sp Sn 1 (-1) (fun x ↦ by simp [hsub x, sub_eq_add_neg]) r hr_0T
    have hgrad_sub : ∀ x, gradient (S.w r) x = gradient (Sp.w r) x - gradient (Sn.w r) x := by
      intro x
      have hfun : S.w r = fun z ↦ Sp.w r z - Sn.w r z := funext fun z ↦ by
        have := hlin z; simp only [one_mul, neg_one_mul] at this
        rwa [← sub_eq_add_neg] at this
      rw [hfun]
      have hfd : fderiv ℝ (fun z ↦ Sp.w r z - Sn.w r z) x =
          fderiv ℝ (Sp.w r) x - fderiv ℝ (Sn.w r) x :=
        (((Sp.contDiff_two r hr_0T).differentiable (by norm_num) x).hasFDerivAt.sub
          ((Sn.contDiff_two r hr_0T).differentiable (by norm_num) x).hasFDerivAt).fderiv
      simp only [gradient, hfd, map_sub]
    have hgp_int : Integrable (fun x ↦ japaneseBracket x ^ γ * gp x) volume :=
      ((continuous_japaneseBracket_rpow γ).mul hgp_cd.continuous).integrable_of_hasCompactSupport
        hgp_cs.mul_left
    have hgn_int : Integrable (fun x ↦ japaneseBracket x ^ γ * gn x) volume :=
      ((continuous_japaneseBracket_rpow γ).mul hgn_cd.continuous).integrable_of_hasCompactSupport
        hgn_cs.mul_left
    have hint_S := integrable_japaneseBracket_rpow_mul_norm_gradient (γ := γ) hc S hr_0T
    have hint_Sp := integrable_japaneseBracket_rpow_mul_norm_gradient (γ := γ) one_pos Sp hr_0T
    have hint_Sn := integrable_japaneseBracket_rpow_mul_norm_gradient (γ := γ) one_pos Sn hr_0T
    calc ∫ x, japaneseBracket x ^ γ * ‖gradient (S.w r) x‖
        ≤ ∫ x, (japaneseBracket x ^ γ * ‖gradient (Sp.w r) x‖ +
              japaneseBracket x ^ γ * ‖gradient (Sn.w r) x‖) :=
          integral_mono hint_S (hint_Sp.add hint_Sn) fun x ↦ by
            rw [hgrad_sub x, ← mul_add]
            exact mul_le_mul_of_nonneg_left (norm_sub_le _ _)
              (Real.rpow_nonneg (japaneseBracket_nonneg x) γ)
      _ = (∫ x, japaneseBracket x ^ γ * ‖gradient (Sp.w r) x‖) +
            (∫ x, japaneseBracket x ^ γ * ‖gradient (Sn.w r) x‖) :=
          integral_add hint_Sp hint_Sn
      _ ≤ C_loc * (∫ x, japaneseBracket x ^ γ * gp x) +
            C_loc * (∫ x, japaneseBracket x ^ γ * gn x) :=
          add_le_add
            (weighted_grad_smoothing_of_nonneg hsys hinit hsol hT₁_lt ht₁_pos hloc
              hgp_cd hgp_cs hgp_nn one_pos Sp hr)
            (weighted_grad_smoothing_of_nonneg hsys hinit hsol hT₁_lt ht₁_pos hloc
              hgn_cd hgn_cs hgn_nn one_pos Sn hr)
      _ = C_loc * ∫ x, japaneseBracket x ^ γ * (gp x + gn x) := by
          rw [← mul_add, ← integral_add hgp_int hgn_int]
          congr 1; exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      _ ≤ C_loc * ∫ x, (japaneseBracket x ^ γ * |g x| + ε * (japaneseBracket x ^ γ * ψ x)) := by
          refine mul_le_mul_of_nonneg_left ?_ hCloc_nn
          refine integral_mono ((hgp_int.add hgn_int).congr (Eventually.of_forall fun x ↦ by
            dsimp only [Pi.add_apply]; ring)) (hg_abs_int.add (hψ_int.const_mul ε)) fun x ↦ ?_
          have := mul_le_mul_of_nonneg_left (hadd x)
            (Real.rpow_nonneg (japaneseBracket_nonneg x) γ)
          linarith
      _ = C_loc * (∫ x, japaneseBracket x ^ γ * |g x|) + C_loc * I_ψ * ε := by
          rw [integral_add hg_abs_int (hψ_int.const_mul ε), integral_const_mul]; ring
  by_contra hnot
  push Not at hnot
  set δ : ℝ := (∫ x, japaneseBracket x ^ γ * ‖gradient (S.w r) x‖) -
    C_loc * ∫ x, japaneseBracket x ^ γ * |g x|
  have hδ_pos : 0 < δ := sub_pos.mpr hnot
  have hε_pos : 0 < δ / (2 * (C_loc * I_ψ + 1)) := by positivity
  have hbd := hstep (δ / (2 * (C_loc * I_ψ + 1))) hε_pos
  have hlt : C_loc * I_ψ * (δ / (2 * (C_loc * I_ψ + 1))) < δ := by
    calc C_loc * I_ψ * (δ / (2 * (C_loc * I_ψ + 1)))
        ≤ (C_loc * I_ψ + 1) * (δ / (2 * (C_loc * I_ψ + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ_pos
  dsimp only [δ] at hlt
  linarith

end TauCeti.PDE
