/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.NonlocalTransport.Characteristics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Liouville Determinant Formula, Change of Variables, and Jacobian PDE for 1D Transport

Spatial Jacobian determinant evolution along characteristics, strict positivity, one-dimensional
change of variables along backward characteristic maps, and the continuity PDE satisfied by the
spatial Jacobian for parameter-preserving one-dimensional transport
$\partial_t f(t, \eta, r) + \partial_r(V(t, \eta, r)\, f(t, \eta, r)) = 0$.

## Main results

* `PaperLib.KineticTransport.deriv_nonautFlow_frozen_eq_exp`: Liouville determinant formula for
  the frozen-parameter flow
  $\partial_r \mathrm{nonautFlow}(\tau \mapsto V(\tau, \eta, \cdot), 0, T, t_0, r, s)
  = \exp\bigl(\int_{t_0}^s (\partial_r V)(\tau, \eta,
  \mathrm{nonautFlow}(\tau' \mapsto V(\tau', \eta, \cdot), 0, T, t_0, r, \tau))\, d\tau\bigr)$.
* `PaperLib.KineticTransport.deriv_backwardChar_eq_exp` and
  `PaperLib.KineticTransport.deriv_backwardChar_pos`: Liouville Jacobian formula
  $\partial_r r_0(t, \eta, r) = \exp\bigl(-\int_0^t (\partial_r V)(s, \eta,
  \mathrm{nonautFlow}(\tau \mapsto V(\tau, \eta, \cdot), 0, T, t, r, s))\, ds\bigr)$ and its
  strict positivity $\partial_r r_0(t, \eta, r) > 0$.
* `PaperLib.KineticTransport.integral_comp_backwardChar_mul_deriv`: one-dimensional
  change-of-variables identity
  $\int_{\mathbb{R}} g(r_0(t, \eta, r))\, \partial_r r_0(t, \eta, r)\, dr
  = \int_{\mathbb{R}} g(y)\, dy$.
* `PaperLib.KineticTransport.hasDerivWithinAt_jacobian_time`: continuity equation for the
  Jacobian $J(t, \eta, r) \coloneqq \partial_r r_0(t, \eta, r)$, namely
  $\partial_t\big|_{[0, T]} J(t, \eta, r) + \partial_r(V(t, \eta, r)\, J(t, \eta, r)) = 0$.

## References

* R. J. DiPerna and P.-L. Lions, *Ordinary differential equations, transport theory and Sobolev
  spaces*, Invent. Math. **98** (1989), 511–547. DOI: `10.1007/bf01393835`.
* L. Ambrosio, *Transport equation and Cauchy problem for BV vector fields*, Invent. Math. **158**
  (2004), 227–260. DOI: `10.1007/s00222-004-0367-2`.
* P. Hartman, *Ordinary Differential Equations*, SIAM, 2002. DOI: `10.1137/1.9780898719222`.
* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS, 2012.
  DOI: `10.1090/gsm/140`.
-/

public section

open KineticTransport

namespace PaperLib.KineticTransport

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped ContDiff

section LiouvilleFormula

variable {P : Type*}

private lemma hasDerivAt_of_contDiff1_real {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (x : ℝ) :
    HasDerivAt g (deriv g x) x :=
  (hg.differentiable one_ne_zero x).hasDerivAt

private lemma fderiv_eq_smulRight_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (x : ℝ) :
    fderiv ℝ g x = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv g x) :=
  (hasDerivAt_of_contDiff1_real hg x).hasFDerivAt.fderiv

private lemma abs_sub_le_of_mem_uIcc {s t u : ℝ} (hs : s ∈ uIcc t u) : |s - t| ≤ |u - t| := by
  rw [mem_uIcc] at hs
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact by rw [abs_le]; constructor <;> linarith [le_abs_self (u - t), neg_le_abs (u - t)]

private lemma iter_le1_continuousOn_banach {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E} {s : Set ℝ}
    (hF_cont : ContinuousOn (uncurry F) (s ×ˢ univ))
    (hF_fd : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (F p.1) p.2) (s ×ˢ univ)) :
    ∀ k : ℕ, (k : ℕ∞) ≤ (0 : ℕ∞) + 1 →
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (F p.1) p.2) (s ×ˢ univ) := by
  intro k hk
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by exact_mod_cast hk) with rfl | rfl
  · have hfun : (fun p : ℝ × E ↦ iteratedFDeriv ℝ 0 (F p.1) p.2) =
        (continuousMultilinearCurryFin0 ℝ E E).symm ∘ (uncurry F) := by
      ext p; simp [iteratedFDeriv_zero_eq_comp, uncurry]
    rw [hfun]
    exact (continuousMultilinearCurryFin0 ℝ E E).symm.continuous.comp_continuousOn hF_cont
  · have hfun : (fun p : ℝ × E ↦ iteratedFDeriv ℝ 1 (F p.1) p.2) =
        (continuousMultilinearCurryFin1 ℝ E E).symm ∘ (fun p : ℝ × E ↦ fderiv ℝ (F p.1) p.2) := by
      ext p; simp
    rw [hfun]
    exact (continuousMultilinearCurryFin1 ℝ E E).symm.continuous.comp_continuousOn hF_fd

private lemma iter_le1_continuousOn {F : ℝ → ℝ → ℝ} {s : Set ℝ}
    (hF_cont : ContinuousOn (uncurry F) (s ×ˢ univ))
    (hF_smooth : ∀ τ ∈ s, ContDiff ℝ 1 (F τ))
    (hF_deriv : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (F p.1) p.2) (s ×ˢ univ)) :
    ∀ k : ℕ, (k : ℕ∞) ≤ (0 : ℕ∞) + 1 →
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedFDeriv ℝ k (F p.1) p.2) (s ×ˢ univ) := by
  refine iter_le1_continuousOn_banach hF_cont ?_
  have hlin : Continuous (fun c : ℝ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous
  exact (hlin.comp_continuousOn hF_deriv).congr fun p hp ↦
    fderiv_eq_smulRight_deriv (hF_smooth p.1 hp.1) p.2

/-- **Liouville Jacobian formula for the frozen-velocity flow** (`\label{thm:nt-liouville}`):
for all $t_0, s \in [0, T]$,
\[
  \partial_r \mathrm{nonautFlow}(\tau \mapsto V(\tau, \eta, \cdot), 0, T, t_0, r, s)
  = \exp\!\left(\int_{t_0}^s (\partial_r V)\bigl(\tau, \eta,
    \mathrm{nonautFlow}(\tau' \mapsto V(\tau', \eta, \cdot), 0, T, t_0, r, \tau)\bigr)\,
    d\tau\right).
\] -/
theorem deriv_nonautFlow_frozen_eq_exp {V : ℝ → P → ℝ → ℝ} {T L_V t₀ s : ℝ} {η : P}
    (ht₀ : t₀ ∈ Icc 0 T) (hs : s ∈ Icc 0 T)
    (hV_cont : ContinuousOn (fun p : ℝ × ℝ ↦ V p.1 η p.2) (Icc 0 T ×ˢ univ))
    (hV_smooth : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (V τ η))
    (hV_deriv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (V p.1 η) p.2) (Icc 0 T ×ˢ univ))
    (hV_lip : ∀ τ ∈ Icc 0 T, ∀ r₁ r₂ : ℝ, |V τ η r₁ - V τ η r₂| ≤ L_V * |r₁ - r₂|) (r : ℝ) :
    deriv (fun y : ℝ ↦ ODE.nonautFlow (fun τ z ↦ V τ η z) 0 T t₀ y s) r =
      Real.exp (∫ τ in t₀..s,
        deriv (V τ η) (ODE.nonautFlow (fun τ' z ↦ V τ' η z) 0 T t₀ r τ)) := by
  have hab : 0 ≤ T := ht₀.1.trans ht₀.2
  have hF_lip : ∀ τ ∈ Icc 0 T, ∀ x y : ℝ, ‖V τ η x - V τ η y‖ ≤ L_V * ‖x - y‖ :=
    fun τ hτ x y ↦ by simpa only [Real.norm_eq_abs] using hV_lip τ hτ x y
  let Φ : ℝ → C(Icc 0 T, ℝ) := fun y ↦
    ⟨fun τ : Icc 0 T ↦ ODE.nonautFlow (fun τ' z ↦ V τ' η z) 0 T t₀ y τ,
      (ODE.continuousOn_nonautFlow ht₀ hV_cont hF_lip y).comp_continuous continuous_subtype_val
        fun τ ↦ τ.2⟩
  have hV_unc : ContinuousOn (uncurry fun τ y ↦ V τ η y) (Icc 0 T ×ˢ univ) := hV_cont
  have hΦ_cd1 : ContDiff ℝ 1 Φ := by
    simpa using ODE.contDiff_nonautFlow_path (n := (0 : ℕ∞)) ht₀ hV_cont
      (fun τ hτ ↦ by simpa using hV_smooth τ hτ)
      (iter_le1_continuousOn hV_unc hV_smooth hV_deriv_cont) hF_lip
  have hderiv_eval (y : ℝ) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
      deriv (fun z : ℝ ↦ ODE.nonautFlow (fun τ' w ↦ V τ' η w) 0 T t₀ z τ) y =
        (fderiv ℝ Φ y 1) ⟨τ, hτ⟩ := by
    have hfd := ((ContinuousMap.evalCLM (R := ℝ) (⟨τ, hτ⟩ : Icc 0 T)).hasFDerivAt.comp y
      (hΦ_cd1.differentiable one_ne_zero y).hasFDerivAt)
    exact congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hfd.fderiv
  let J : ℝ → ℝ := fun τ ↦ deriv (fun z : ℝ ↦ ODE.nonautFlow (fun τ' w ↦ V τ' η w) 0 T t₀ z τ) r
  have hJ_cont : ContinuousOn J (Icc 0 T) :=
    ((fderiv ℝ Φ r 1).continuous.comp (continuous_projIcc (h := hab))).continuousOn.congr
      fun τ hτ ↦ by simp only [Function.comp_apply, projIcc_of_mem hab hτ, J, hderiv_eval r hτ]
  have hJ_init : J t₀ = 1 := by
    have hfun : (fun z : ℝ ↦ ODE.nonautFlow (fun τ' w ↦ V τ' η w) 0 T t₀ z t₀) = id :=
      funext fun z ↦ ODE.nonautFlow_init _ ht₀ z
    simp [J, hfun]
  have hJ_int {u : ℝ} (hu : u ∈ Icc 0 T) :
      J u = 1 + ∫ τ in t₀..u,
        deriv (V τ η) (ODE.nonautFlow (fun τ' z ↦ V τ' η z) 0 T t₀ r τ) * J τ := by
    let G' : ℝ → ℝ → ℝ := fun y τ ↦
      deriv (V τ η) (ODE.nonautFlow (fun τ' z ↦ V τ' η z) 0 T t₀ y τ) *
        deriv (fun z ↦ ODE.nonautFlow (fun τ' w ↦ V τ' η w) 0 T t₀ z τ) y
    have hev : Continuous (fun q : C(Icc 0 T, ℝ) × Icc 0 T ↦ q.1 q.2) := continuous_eval
    have hflow_joint : ContinuousOn
        (fun p : ℝ × ℝ ↦ ODE.nonautFlow (fun τ' z ↦ V τ' η z) 0 T t₀ p.1 p.2)
        (univ ×ˢ Icc 0 T) :=
      (hev.comp ((hΦ_cd1.continuous.comp continuous_fst).prodMk
        ((continuous_projIcc (h := hab)).comp continuous_snd))).continuousOn.congr fun p hp ↦ by
          simp [Φ, projIcc_of_mem hab hp.2]
    have hG'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G' p.1 p.2) (univ ×ˢ Icc 0 T) :=
      (hV_deriv_cont.comp (continuousOn_snd.prodMk hflow_joint) fun p hp ↦ ⟨hp.2, mem_univ _⟩).mul
        ((hev.comp ((((hΦ_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
            continuous_fst).prodMk
          ((continuous_projIcc (h := hab)).comp continuous_snd))).continuousOn.congr fun p hp ↦ by
            dsimp only [Function.comp_apply]
            rw [projIcc_of_mem hab hp.2, hderiv_eval p.1 hp.2])
    obtain ⟨C, hC⟩ := ((isCompact_closedBall r 1).prod isCompact_Icc).exists_bound_of_continuousOn
      (hG'_cont.mono (prod_mono (subset_univ _) le_rfl))
    have hsub_u : uIcc t₀ u ⊆ Icc 0 T := uIcc_subset_Icc ht₀ hu
    have hdiff_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (F := fun y τ ↦ V τ η (ODE.nonautFlow (fun τ' z ↦ V τ' η z) 0 T t₀ y τ))
      (F' := G') (bound := fun _ ↦ max C 0) (Metric.ball_mem_nhds r one_pos)
      (Eventually.of_forall fun y ↦
        (((hV_cont.comp (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow ht₀ hV_cont hF_lip y))
          fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mono hsub_u).mono uIoc_subset_uIcc).aestronglyMeasurable
          measurableSet_uIoc)
      ((hV_cont.comp (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow ht₀ hV_cont hF_lip r))
        fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mono hsub_u).intervalIntegrable
      (show AEStronglyMeasurable (G' r) (volume.restrict (uIoc t₀ u)) from
        (((hG'_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun τ hτ ↦ ⟨mem_univ r, hτ⟩).mono hsub_u).mono
          uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (Eventually.of_forall fun τ hτ y hy ↦ by
        rw [Real.norm_eq_abs]
        exact (hC (y, τ) ⟨Metric.ball_subset_closedBall hy, hsub_u (uIoc_subset_uIcc hτ)⟩).trans
          (le_max_left _ _))
      intervalIntegrable_const
      (Eventually.of_forall fun τ hτ y _ ↦ by
        have hτ_mem : τ ∈ Icc 0 T := hsub_u (uIoc_subset_uIcc hτ)
        exact (hasDerivAt_of_contDiff1_real (hV_smooth τ hτ_mem) _).comp y
          (hasDerivAt_of_contDiff1_real
            (contDiff_nonautFlow_frozen ht₀ hτ_mem hV_cont hV_smooth hV_deriv_cont hV_lip) y))
    have htot : HasDerivAt (fun y : ℝ ↦ ODE.nonautFlow (fun τ' z ↦ V τ' η z) 0 T t₀ y u)
        (1 + ∫ τ in t₀..u, G' r τ) r :=
      ((hasDerivAt_id r).add hdiff_int.2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦
        ODE.nonautFlow_eq_integral ht₀ hV_cont hF_lip y hu)
    exact htot.deriv
  let α : ℝ → ℝ := fun τ ↦ deriv (V τ η) (ODE.nonautFlow (fun τ' z ↦ V τ' η z) 0 T t₀ r τ)
  have hα_cont : ContinuousOn α (Icc 0 T) :=
    hV_deriv_cont.comp (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow ht₀ hV_cont hF_lip r))
      fun τ hτ ↦ ⟨hτ, mem_univ _⟩
  let αp : ℝ → ℝ := fun τ ↦ α (projIcc 0 T hab τ)
  have hαp_cont : Continuous αp :=
    hα_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
      fun τ ↦ (projIcc 0 T hab τ).2
  have hJ_deriv : ∀ u ∈ Ioo 0 T, HasDerivAt J (α u * J u) u := fun u hu ↦ by
    have hu_mem : u ∈ Icc 0 T := Ioo_subset_Icc_self hu
    have hgc : Continuous (fun τ : ℝ ↦ αp τ * J (projIcc 0 T hab τ)) :=
      hαp_cont.mul (hJ_cont.comp_continuous
        (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
        fun τ ↦ (projIcc 0 T hab τ).2)
    have hprim := ((hgc.integral_hasStrictDerivAt t₀ u).hasDerivAt.const_add 1)
    simp only [αp, projIcc_of_mem hab hu_mem] at hprim
    refine hprim.congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds hu.1 hu.2)
      fun w hw ↦ ?_)
    rw [hJ_int hw]
    exact congrArg (1 + ·) (intervalIntegral.integral_congr fun τ hτ ↦ by
      simp only [projIcc_of_mem hab (uIcc_subset_Icc ht₀ hw hτ)]; rfl)
  let E : ℝ → ℝ := fun u ↦ Real.exp (∫ τ in t₀..u, αp τ)
  have hE_cont : ContinuousOn E (Icc 0 T) :=
    (Real.continuous_exp.comp (intervalIntegral.continuous_primitive
      (fun a b ↦ hαp_cont.intervalIntegrable a b) t₀)).continuousOn
  have hE_init : E t₀ = 1 := by simp [E]
  have hE_deriv : ∀ u ∈ Ioo 0 T, HasDerivAt E (α u * E u) u := fun u hu ↦ by
    have hcomp := (Real.hasDerivAt_exp _).comp u
      (hαp_cont.integral_hasStrictDerivAt t₀ u).hasDerivAt
    simp only [αp, projIcc_of_mem hab (Ioo_subset_Icc_self hu)] at hcomp
    exact hcomp.congr_deriv (mul_comm _ _)
  obtain ⟨C_α, hCα⟩ := isCompact_Icc.exists_bound_of_continuousOn hα_cont
  let F_lin : ℝ → ℝ → ℝ := fun τ z ↦ αp τ * z
  have hFlin_cont : ContinuousOn (uncurry F_lin) (Icc 0 T ×ˢ univ) :=
    ((hαp_cont.comp continuous_fst).mul continuous_snd).continuousOn
  have hFlin_lip : ∀ τ ∈ Icc 0 T, ∀ x y : ℝ, ‖F_lin τ x - F_lin τ y‖ ≤ max C_α 0 * ‖x - y‖ :=
    fun τ hτ x y ↦ by
      simp only [F_lin, Real.norm_eq_abs, ← mul_sub, abs_mul, αp, projIcc_of_mem hab hτ]
      exact mul_le_mul_of_nonneg_right ((hCα τ hτ).trans (le_max_left _ _)) (abs_nonneg _)
  have hJ_eq := ODE.eq_nonautFlow_of_hasDerivAt ht₀ hFlin_cont hFlin_lip hJ_cont hJ_init
    (fun u hu ↦ by
      simpa [F_lin, αp, projIcc_of_mem hab (Ioo_subset_Icc_self hu)] using hJ_deriv u hu)
  have hE_eq := ODE.eq_nonautFlow_of_hasDerivAt ht₀ hFlin_cont hFlin_lip hE_cont hE_init
    (fun u hu ↦ by
      simpa [F_lin, αp, projIcc_of_mem hab (Ioo_subset_Icc_self hu)] using hE_deriv u hu)
  have hJs : J s = E s := (hJ_eq hs).trans (hE_eq hs).symm
  dsimp only [J, E] at hJs
  rw [hJs]
  congr 1
  exact intervalIntegral.integral_congr fun τ hτ ↦ by
    dsimp only [αp, α]
    rw [projIcc_of_mem hab (uIcc_subset_Icc ht₀ hs hτ)]

/-- **Liouville Jacobian determinant formula** (`\label{thm:nt-liouville}`):
\[
  \partial_r r_0(t, \eta, r)
  = \exp\!\left(-\int_0^t (\partial_r V)\bigl(s, \eta,
    \mathrm{nonautFlow}(\tau \mapsto V(\tau, \eta, \cdot), 0, T, t, r, s)\bigr)\, ds\right).
\] -/
theorem deriv_backwardChar_eq_exp {V : ℝ → P → ℝ → ℝ} {T L_V t : ℝ} {η : P}
    (ht : t ∈ Icc 0 T)
    (hV_cont : ContinuousOn (fun p : ℝ × ℝ ↦ V p.1 η p.2) (Icc 0 T ×ˢ univ))
    (hV_smooth : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (V τ η))
    (hV_deriv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (V p.1 η) p.2) (Icc 0 T ×ˢ univ))
    (hV_lip : ∀ τ ∈ Icc 0 T, ∀ r₁ r₂ : ℝ, |V τ η r₁ - V τ η r₂| ≤ L_V * |r₁ - r₂|) (r : ℝ) :
    deriv (fun y : ℝ ↦ backwardChar V T t η y) r =
      Real.exp (-∫ s in (0 : ℝ)..t,
        deriv (fun y : ℝ ↦ V s η y) (ODE.nonautFlow (fun τ y ↦ V τ η y) 0 T t r s)) := by
  rw [backwardChar_def, deriv_nonautFlow_frozen_eq_exp ht ⟨le_rfl, ht.1.trans ht.2⟩
    hV_cont hV_smooth hV_deriv_cont hV_lip r, intervalIntegral.integral_symm]

/-- **Strict positivity of the Liouville Jacobian** (`\label{cor:nt-jacobian-pos}`):
$\partial_r r_0(t, \eta, r) > 0$ for all $(t, \eta, r) \in [0, T] \times P \times \mathbb{R}$. -/
theorem deriv_backwardChar_pos {V : ℝ → P → ℝ → ℝ} {T L_V t : ℝ} {η : P}
    (ht : t ∈ Icc 0 T)
    (hV_cont : ContinuousOn (fun p : ℝ × ℝ ↦ V p.1 η p.2) (Icc 0 T ×ˢ univ))
    (hV_smooth : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (V τ η))
    (hV_deriv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (V p.1 η) p.2) (Icc 0 T ×ˢ univ))
    (hV_lip : ∀ τ ∈ Icc 0 T, ∀ r₁ r₂ : ℝ, |V τ η r₁ - V τ η r₂| ≤ L_V * |r₁ - r₂|) (r : ℝ) :
    0 < deriv (fun y : ℝ ↦ backwardChar V T t η y) r := by
  rw [deriv_backwardChar_eq_exp ht hV_cont hV_smooth hV_deriv_cont hV_lip r]
  exact Real.exp_pos _

/-- **One-dimensional change-of-variables integral identity** (`\label{thm:nt-char-cov}`):
for any $t \in [0, T]$, $\eta \in P$, and $g \colon \mathbb{R} \to \mathbb{R}$,
\[
  \int_{\mathbb{R}} g\bigl(r_0(t, \eta, r)\bigr)\, \partial_r r_0(t, \eta, r)\, dr
  = \int_{\mathbb{R}} g(y)\, dy.
\] -/
theorem integral_comp_backwardChar_mul_deriv {V : ℝ → P → ℝ → ℝ} {T L_V t : ℝ} {η : P}
    (ht : t ∈ Icc 0 T)
    (hV_cont : ContinuousOn (fun p : ℝ × ℝ ↦ V p.1 η p.2) (Icc 0 T ×ˢ univ))
    (hV_smooth : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (V τ η))
    (hV_deriv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (V p.1 η) p.2) (Icc 0 T ×ˢ univ))
    (hV_lip : ∀ τ ∈ Icc 0 T, ∀ r₁ r₂ : ℝ, |V τ η r₁ - V τ η r₂| ≤ L_V * |r₁ - r₂|)
    (g : ℝ → ℝ) :
    ∫ r : ℝ, g (backwardChar V T t η r) * deriv (fun y : ℝ ↦ backwardChar V T t η y) r =
      ∫ y : ℝ, g y := by
  let ψ : ℝ → ℝ := fun r ↦ backwardChar V T t η r
  have hψ_cd := contDiff_backwardChar_r ht hV_cont hV_smooth hV_deriv_cont hV_lip
  have hψ_bij := bijective_backwardChar ht hV_cont hV_lip
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := univ) (f := ψ) (f' := fun r ↦ deriv ψ r) MeasurableSet.univ
    (fun r _ ↦ (hasDerivAt_of_contDiff1_real hψ_cd r).hasDerivWithinAt) hψ_bij.injective.injOn g
  rw [Set.image_univ, hψ_bij.surjective.range_eq] at hcov
  simp only [Measure.restrict_univ] at hcov
  rw [hcov]
  refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
  dsimp only [ψ]
  rw [abs_of_pos (deriv_backwardChar_pos ht hV_cont hV_smooth hV_deriv_cont hV_lip r),
    smul_eq_mul, mul_comm]

/-- **Continuity / transport PDE for the Liouville Jacobian** (`\label{thm:nt-jacobian-pde}`):
when $\partial_r V$ is $C^1$ in $r$ with continuous second spatial derivative $\partial_r^2 V$,
the Jacobian $J(t, \eta, r) \coloneqq \partial_r r_0(t, \eta, r)$ solves
\[
  \partial_t\big|_{[0, T]} J(t, \eta, r) + \partial_r\bigl(V(t, \eta, r)\, J(t, \eta, r)\bigr) = 0.
\] -/
theorem hasDerivWithinAt_jacobian_time {V : ℝ → P → ℝ → ℝ} {T L_V t : ℝ} {η : P}
    (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hV_cont : ContinuousOn (fun p : ℝ × ℝ ↦ V p.1 η p.2) (Icc 0 T ×ˢ univ))
    (hV_smooth : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (V τ η))
    (hV_deriv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (V p.1 η) p.2) (Icc 0 T ×ˢ univ))
    (hV_deriv_smooth : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (deriv (V τ η)))
    (hV_deriv2_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (V p.1 η)) p.2) (Icc 0 T ×ˢ univ))
    (hV_lip : ∀ τ ∈ Icc 0 T, ∀ r₁ r₂ : ℝ, |V τ η r₁ - V τ η r₂| ≤ L_V * |r₁ - r₂|) (r : ℝ) :
    HasDerivWithinAt (fun u : ℝ ↦ deriv (fun y : ℝ ↦ backwardChar V T u η y) r)
      (-(deriv (fun y : ℝ ↦ V t η y * deriv (fun z : ℝ ↦ backwardChar V T t η z) y) r))
      (Icc 0 T) t := by
  have hF_lip : ∀ τ ∈ Icc 0 T, ∀ x y : ℝ, ‖V τ η x - V τ η y‖ ≤ L_V * ‖x - y‖ :=
    fun τ hτ x y ↦ by simpa only [Real.norm_eq_abs] using hV_lip τ hτ x y
  let X : ℝ → ℝ → ℝ → ℝ := fun u y s ↦ ODE.nonautFlow (fun τ z ↦ V τ η z) 0 T u y s
  let Y : ℝ → ℝ → ℝ → ℝ := fun u y s ↦ deriv (fun z ↦ X u z s) y
  let I : ℝ → ℝ → ℝ := fun u y ↦ ∫ s in (0 : ℝ)..u, deriv (V s η) (X u y s)
  have hJ_eq {u : ℝ} (hu : u ∈ Icc 0 T) (y : ℝ) :
      deriv (fun z ↦ backwardChar V T u η z) y = Real.exp (-I u y) :=
    deriv_backwardChar_eq_exp hu hV_cont hV_smooth hV_deriv_cont hV_lip y
  have hX_split {u : ℝ} (hu : u ∈ Icc 0 T) {s : ℝ} (hs : s ∈ Icc 0 T) :
      X u r s = X 0 (backwardChar V T u η r) s :=
    ((ODE.nonautFlow_comp ⟨le_rfl, hT.le⟩ hu hs hV_cont hF_lip (backwardChar V T u η r)).symm.trans
      (congrArg (fun w ↦ ODE.nonautFlow (fun τ z ↦ V τ η z) 0 T u w s)
        (nonautFlow_zero_backwardChar hu hV_cont hV_lip r))).symm
  have hr₀_cont : ContinuousOn (fun u : ℝ ↦ backwardChar V T u η r) (Icc 0 T) := fun u hu ↦
    (hasDerivWithinAt_backwardChar_time hu hV_cont hV_smooth hV_deriv_cont hV_lip
      r).continuousWithinAt
  have hV_unc : ContinuousOn (uncurry fun τ y ↦ V τ η y) (Icc 0 T ×ˢ univ) := hV_cont
  have hiter := iter_le1_continuousOn hV_unc hV_smooth hV_deriv_cont
  let Φ0 : ℝ → C(Icc 0 T, ℝ) := fun y ↦
    ⟨fun s : Icc 0 T ↦ X 0 y s,
      (ODE.continuousOn_nonautFlow ⟨le_rfl, hT.le⟩ hV_cont hF_lip y).comp_continuous
        continuous_subtype_val fun s ↦ s.2⟩
  have hΦ0 : ContDiff ℝ 1 Φ0 := by
    simpa using ODE.contDiff_nonautFlow_path (n := (0 : ℕ∞)) ⟨le_rfl, hT.le⟩ hV_cont
      (fun τ hτ ↦ by simpa using hV_smooth τ hτ) hiter hF_lip
  have hX0_joint : ContinuousOn (fun p : ℝ × ℝ ↦ X 0 p.1 p.2) (univ ×ˢ Icc 0 T) := by
    have hev : Continuous (fun q : C(Icc 0 T, ℝ) × Icc 0 T ↦ q.1 q.2) := continuous_eval
    exact (hev.comp ((hΦ0.continuous.comp continuous_fst).prodMk
      ((continuous_projIcc (h := hT.le)).comp continuous_snd))).continuousOn.congr fun p hp ↦ by
        simp [Φ0, projIcc_of_mem hT.le hp.2]
  have h1_cont : ContinuousOn (fun p : ℝ × ℝ ↦ backwardChar V T p.1 η r) (Icc 0 T ×ˢ Icc 0 T) :=
    hr₀_cont.comp (continuousOn_fst (s := Icc 0 T ×ˢ Icc 0 T)) fun _ hp ↦ hp.1
  have hX_us_cont : ContinuousOn (fun p : ℝ × ℝ ↦ X p.1 r p.2) (Icc 0 T ×ˢ Icc 0 T) :=
    (hX0_joint.comp (h1_cont.prodMk continuousOn_snd)
      fun p hp ↦ ⟨mem_univ _, hp.2⟩).congr fun p hp ↦ hX_split hp.1 hp.2
  have hH_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (V p.2 η) (X p.1 r p.2))
      (Icc 0 T ×ˢ Icc 0 T) :=
    hV_deriv_cont.comp (continuousOn_snd.prodMk hX_us_cont) fun p hp ↦ ⟨hp.2, mem_univ _⟩
  let Φt : ℝ → C(Icc 0 T, ℝ) := fun y ↦
    ⟨fun s : Icc 0 T ↦ X t y s,
      (ODE.continuousOn_nonautFlow ht hV_cont hF_lip y).comp_continuous
        continuous_subtype_val fun s ↦ s.2⟩
  have hΦt : ContDiff ℝ 1 Φt := by
    simpa using ODE.contDiff_nonautFlow_path (n := (0 : ℕ∞)) ht hV_cont
      (fun τ hτ ↦ by simpa using hV_smooth τ hτ) hiter hF_lip
  have hXt_joint : ContinuousOn (fun p : ℝ × ℝ ↦ X t p.1 p.2) (univ ×ˢ Icc 0 T) := by
    have hev : Continuous (fun q : C(Icc 0 T, ℝ) × Icc 0 T ↦ q.1 q.2) := continuous_eval
    exact (hev.comp ((hΦt.continuous.comp continuous_fst).prodMk
      ((continuous_projIcc (h := hT.le)).comp continuous_snd))).continuousOn.congr fun p hp ↦ by
        simp [Φt, projIcc_of_mem hT.le hp.2]
  have hYt_joint : ContinuousOn (fun p : ℝ × ℝ ↦ Y t p.1 p.2) (univ ×ˢ Icc 0 T) := by
    have hev : Continuous (fun q : C(Icc 0 T, ℝ) × Icc 0 T ↦ q.1 q.2) := continuous_eval
    refine (hev.comp ((((hΦt.continuous_fderiv one_ne_zero).clm_apply
        (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))).comp
        continuous_fst).prodMk
      ((continuous_projIcc (h := hT.le)).comp continuous_snd))).continuousOn.congr fun p hp ↦ ?_
    have hfd := ((ContinuousMap.evalCLM (R := ℝ) (⟨p.2, hp.2⟩ : Icc 0 T)).hasFDerivAt.comp p.1
      (hΦt.differentiable one_ne_zero p.1).hasFDerivAt)
    simp only [Function.comp_apply, projIcc_of_mem hT.le hp.2, Y]
    exact congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hfd.fderiv
  let Ir_integrand : ℝ → ℝ → ℝ := fun y s ↦ deriv (deriv (V s η)) (X t y s) * Y t y s
  have hIr_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ir_integrand p.1 p.2) (univ ×ˢ Icc 0 T) :=
    (hV_deriv2_cont.comp (continuousOn_snd.prodMk hXt_joint) fun p hp ↦ ⟨hp.2, mem_univ _⟩).mul
      hYt_joint
  obtain ⟨C_r, hCr⟩ := ((isCompact_closedBall r 1).prod isCompact_Icc).exists_bound_of_continuousOn
    (hIr_cont.mono (prod_mono (subset_univ _) le_rfl))
  have hsub_t : uIcc 0 t ⊆ Icc 0 T := uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht
  have hIr_deriv : HasDerivAt (fun y ↦ I t y) (∫ s in (0 : ℝ)..t, Ir_integrand r s) r :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (F := fun y s ↦ deriv (V s η) (X t y s)) (F' := Ir_integrand)
      (bound := fun _ ↦ max C_r 0) (Metric.ball_mem_nhds r one_pos)
      (Eventually.of_forall fun y ↦
        show AEStronglyMeasurable (fun s ↦ deriv (V s η) (X t y s)) (volume.restrict (uIoc 0 t))
          from (((hV_deriv_cont.comp
            (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow ht hV_cont hF_lip y))
            fun s hs ↦ ⟨hs, mem_univ _⟩).mono hsub_t).mono
          uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      ((hV_deriv_cont.comp
          (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow ht hV_cont hF_lip r))
          fun s hs ↦ ⟨hs, mem_univ _⟩).mono hsub_t).intervalIntegrable
      (show AEStronglyMeasurable (Ir_integrand r) (volume.restrict (uIoc 0 t)) from
        (((hIr_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun s hs ↦ ⟨mem_univ r, hs⟩).mono hsub_t).mono
          uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (Eventually.of_forall fun s hs y hy ↦ by
        rw [Real.norm_eq_abs]
        exact (hCr (y, s) ⟨Metric.ball_subset_closedBall hy, hsub_t (uIoc_subset_uIcc hs)⟩).trans
          (le_max_left _ _))
      intervalIntegrable_const
      (Eventually.of_forall fun s hs y _ ↦ by
        have hs_mem : s ∈ Icc 0 T := hsub_t (uIoc_subset_uIcc hs)
        exact (hasDerivAt_of_contDiff1_real (hV_deriv_smooth s hs_mem) _).comp y
          (hasDerivAt_of_contDiff1_real
            (contDiff_nonautFlow_frozen ht hs_mem hV_cont hV_smooth hV_deriv_cont hV_lip) y))).2
  have hJr_deriv : HasDerivAt (fun y ↦ deriv (fun z ↦ backwardChar V T t η z) y)
      (-(Real.exp (-I t r) * ∫ s in (0 : ℝ)..t, Ir_integrand r s)) r :=
    (((Real.hasDerivAt_exp (-I t r)).comp r hIr_deriv.neg).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ hJ_eq ht y)).congr_deriv (by ring)
  have hflux_deriv : deriv (fun y : ℝ ↦ V t η y * deriv (fun z ↦ backwardChar V T t η z) y) r =
      deriv (V t η) r * Real.exp (-I t r) -
        V t η r * (Real.exp (-I t r) * ∫ s in (0 : ℝ)..t, Ir_integrand r s) := by
    rw [((hasDerivAt_of_contDiff1_real (hV_smooth t ht) r).fun_mul hJr_deriv).deriv, hJ_eq ht r]
    ring
  let A : ℝ → ℝ := fun u ↦ ∫ s in t..u, deriv (V s η) (X u r s)
  let B : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..t, deriv (V s η) (X u r s)
  have hI_split {u : ℝ} (hu : u ∈ Icc 0 T) : I u r = I t r + A u + (B u - B t) := by
    have h1 : IntervalIntegrable (fun s ↦ deriv (V s η) (X u r s)) volume 0 t :=
      ((hH_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨hu, hs⟩).mono hsub_t).intervalIntegrable
    have h2 : IntervalIntegrable (fun s ↦ deriv (V s η) (X u r s)) volume t u :=
      ((hH_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨hu, hs⟩).mono (uIcc_subset_Icc ht hu)).intervalIntegrable
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    dsimp only [I, A, B]; linarith
  have hA_deriv : HasDerivWithinAt A (deriv (V t η) r) (Icc 0 T) t := by
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuousWithinAt_iff.mp
      (hH_cont (t, t) ⟨ht, ht⟩) c hc
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ)] with u hu hu_ball
    rw [Metric.mem_ball, Real.dist_eq] at hu_ball
    have hA0 : A t = 0 := by simp [A]
    have hXtt : X t r t = r := ODE.nonautFlow_init _ ht r
    rw [hA0, sub_zero]
    change ‖(∫ s in t..u, deriv (V s η) (X u r s)) - (u - t) • deriv (V t η) r‖ ≤ c * ‖u - t‖
    have h_int_u : IntervalIntegrable (fun s ↦ deriv (V s η) (X u r s)) volume t u :=
      ((hH_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨hu, hs⟩).mono (uIcc_subset_Icc ht hu)).intervalIntegrable
    rw [show (u - t) • deriv (V t η) r = ∫ _ in t..u, deriv (V t η) (X t r t) by
          rw [intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, hXtt],
      ← intervalIntegral.integral_sub (f := fun s ↦ deriv (V s η) (X u r s))
        (g := fun _ ↦ deriv (V t η) (X t r t)) h_int_u continuousOn_const.intervalIntegrable,
      Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ deriv (V s η) (X u r s) - deriv (V t η) (X t r t))
      fun s hs ↦ ?_).trans_eq (by rw [Real.norm_eq_abs, mul_comm])
    have hs_mem : s ∈ Icc 0 T := uIcc_subset_Icc ht hu (uIoc_subset_uIcc hs)
    have hpair : dist (u, s) (t, t) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt hu_ball ((abs_sub_le_of_mem_uIcc (uIoc_subset_uIcc hs)).trans_lt hu_ball)
    have hd := hδ_bound ⟨hu, hs_mem⟩ hpair
    rw [Real.dist_eq] at hd
    simpa only [Real.norm_eq_abs] using hd.le
  let Hext : ℝ × ℝ → ℝ := fun p ↦
    deriv (V (projIcc 0 T hT.le p.2) η) (X (projIcc 0 T hT.le p.1) r (projIcc 0 T hT.le p.2))
  have hHext_cont : Continuous Hext :=
    hH_cont.comp_continuous
      ((continuous_subtype_val.comp ((continuous_projIcc (h := hT.le)).comp continuous_fst)).prodMk
        (continuous_subtype_val.comp ((continuous_projIcc (h := hT.le)).comp continuous_snd)))
      fun p ↦ ⟨(projIcc 0 T hT.le p.1).2, (projIcc 0 T hT.le p.2).2⟩
  obtain ⟨C_H, hCH⟩ := ((isCompact_Icc (a := 0) (b := T)).prod
    (isCompact_Icc (a := 0) (b := T))).exists_bound_of_continuousOn hHext_cont.continuousOn
  have hHext_bd : ∀ u τ : ℝ, ‖Hext (u, τ)‖ ≤ max C_H 0 := by
    intro u τ
    have heq : Hext (u, τ) = Hext (projIcc 0 T hT.le u, projIcc 0 T hT.le τ) := by
      dsimp only [Hext]
      rw [projIcc_of_mem hT.le (projIcc 0 T hT.le u).2,
        projIcc_of_mem hT.le (projIcc 0 T hT.le τ).2]
    rw [heq]
    exact (hCH (projIcc 0 T hT.le u, projIcc 0 T hT.le τ)
      ⟨(projIcc 0 T hT.le u).2, (projIcc 0 T hT.le τ).2⟩).trans (le_max_left _ _)
  have hprim_cont (b : ℝ) : Continuous (fun u : ℝ ↦ ∫ τ in (0 : ℝ)..b, Hext (u, τ)) :=
    intervalIntegral.continuous_of_dominated_interval
      (fun u ↦ (hHext_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun u ↦ Eventually.of_forall fun τ _ ↦ hHext_bd u τ)
      intervalIntegrable_const
      (Eventually.of_forall fun τ _ ↦ hHext_cont.comp (continuous_id.prodMk continuous_const))
  have hY_us_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Y p.1 r p.2) (Icc 0 T ×ˢ Icc 0 T) := by
    have hsplit_int : Continuous (fun p : ℝ × ℝ ↦ ∫ τ in p.1..p.2, Hext (p.1, τ)) := by
      have h1 : Continuous (fun p : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..p.2, Hext (p.1, τ)) := by
        rw [continuous_iff_continuousAt]; intro p₀; rw [Metric.continuousAt_iff]; intro ε hε
        let δ₁ : ℝ := ε / (2 * (max C_H 0 + 1))
        obtain ⟨δ₂, hδ₂, hcont2⟩ := Metric.continuousAt_iff.mp
          ((hprim_cont p₀.2).continuousAt (x := p₀.1)) (ε / 2) (half_pos hε)
        refine ⟨min δ₁ δ₂, lt_min (div_pos hε (by positivity)) hδ₂, fun p hp ↦ ?_⟩
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hp
        have hp1 : |p.1 - p₀.1| < δ₂ := (le_max_left _ _).trans_lt (hp.trans_le (min_le_right _ _))
        have hp2 : |p.2 - p₀.2| < δ₁ := (le_max_right _ _).trans_lt (hp.trans_le (min_le_left _ _))
        have hH_p : Continuous (fun τ ↦ Hext (p.1, τ)) :=
          hHext_cont.comp (continuous_const.prodMk continuous_id)
        have hsub_int : (∫ τ in (0 : ℝ)..p.2, Hext (p.1, τ)) -
            (∫ τ in (0 : ℝ)..p₀.2, Hext (p₀.1, τ)) =
            (∫ τ in p₀.2..p.2, Hext (p.1, τ)) +
              ((∫ τ in (0 : ℝ)..p₀.2, Hext (p.1, τ)) -
                ∫ τ in (0 : ℝ)..p₀.2, Hext (p₀.1, τ)) := by
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hH_p.intervalIntegrable 0 p₀.2) (hH_p.intervalIntegrable p₀.2 p.2)]; ring
        rw [Real.dist_eq, hsub_int]
        have ht1 : |∫ τ in p₀.2..p.2, Hext (p.1, τ)| < ε / 2 := by
          have hle := intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun τ ↦ Hext (p.1, τ)) (a := p₀.2) (b := p.2) fun τ _ ↦
              (hHext_bd p.1 τ).trans (le_add_of_nonneg_right zero_le_one)
          rw [Real.norm_eq_abs] at hle
          calc |∫ τ in p₀.2..p.2, Hext (p.1, τ)|
            _ ≤ (max C_H 0 + 1) * |p.2 - p₀.2| := hle
            _ < (max C_H 0 + 1) * δ₁ := by gcongr
            _ = ε / 2 := by dsimp [δ₁]; field_simp
        have ht2 : |(∫ τ in (0 : ℝ)..p₀.2, Hext (p.1, τ)) -
            ∫ τ in (0 : ℝ)..p₀.2, Hext (p₀.1, τ)| < ε / 2 := by
          simpa [Real.dist_eq] using hcont2 hp1
        exact (abs_add_le _ _).trans_lt (by linarith)
      have h2 : Continuous (fun p : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..p.1, Hext (p.1, τ)) :=
        h1.comp (continuous_fst.prodMk continuous_fst)
      exact (h1.sub h2).congr fun p ↦ by
        dsimp only [Pi.sub_apply]
        have hH_p : Continuous (fun τ ↦ Hext (p.1, τ)) :=
          hHext_cont.comp (continuous_const.prodMk continuous_id)
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hH_p.intervalIntegrable (μ := volume) 0 p.1)
          (hH_p.intervalIntegrable (μ := volume) p.1 p.2)
        rw [← hadd]; ring
    refine (Real.continuous_exp.comp hsplit_int).continuousOn.congr fun p hp ↦ ?_
    change Y p.1 r p.2 = Real.exp (∫ τ in p.1..p.2, Hext (p.1, τ))
    dsimp only [Y, X]
    rw [deriv_nonautFlow_frozen_eq_exp hp.1 hp.2 hV_cont hV_smooth hV_deriv_cont hV_lip r]
    congr 1
    exact intervalIntegral.integral_congr fun τ hτ ↦ by
      have hτ_mem : τ ∈ Icc 0 T := uIcc_subset_Icc hp.1 hp.2 hτ
      dsimp only [Hext]; rw [projIcc_of_mem hT.le hp.1, projIcc_of_mem hT.le hτ_mem]
  let G_B : ℝ → ℝ → ℝ := fun u s ↦
    -(V u η r) * deriv (deriv (V s η)) (X u r s) * Y u r s
  have hGB_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G_B p.1 p.2) (Icc 0 T ×ˢ Icc 0 T) := by
    have hV_u : ContinuousOn (fun p : ℝ × ℝ ↦ -(V p.1 η r)) (Icc 0 T ×ˢ Icc 0 T) :=
      (hV_cont.comp ((continuousOn_fst.prodMk continuousOn_const :
        ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, r)) (Icc 0 T ×ˢ Icc 0 T)))
        fun p hp ↦ ⟨hp.1, mem_univ _⟩).neg
    have hV2 : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (V p.2 η)) (X p.1 r p.2))
        (Icc 0 T ×ˢ Icc 0 T) :=
      hV_deriv2_cont.comp (continuousOn_snd.prodMk hX_us_cont) fun p hp ↦ ⟨hp.2, mem_univ _⟩
    exact (hV_u.mul hV2).mul hY_us_cont
  have hGB_diff : ∀ u ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun w ↦ deriv (V s η) (X w r s)) (G_B u s) (Icc 0 T) u := by
    intro u hu s hs
    have hcd := contDiff_nonautFlow_frozen hu hs hV_cont hV_smooth hV_deriv_cont hV_lip
    have hinit := ODE.hasDerivWithinAt_nonautFlow_initTime (F := fun τ z ↦ V τ η z)
      hu hs hV_cont hF_lip (hcd.differentiable one_ne_zero r)
    have hfd : fderiv ℝ (fun y ↦ X u y s) r (-V u η r) = -(V u η r) * Y u r s := by
      rw [fderiv_eq_smulRight_deriv hcd r, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, smul_eq_mul]
    rw [hfd] at hinit
    have hcomp := (hasDerivAt_of_contDiff1_real
      (hV_deriv_smooth s hs) (X u r s)).comp_hasDerivWithinAt u hinit
    exact hcomp.congr_deriv (by dsimp only [G_B]; ring)
  have hB_deriv : HasDerivWithinAt B (∫ s in (0 : ℝ)..t, G_B t s) (Icc 0 T) t := by
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hGB_cont)
      (c / (t + 1)) (div_pos hc (by linarith [ht.1]))
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ)] with u hu hu_ball
    rw [Metric.mem_ball, Real.dist_eq] at hu_ball
    have hB_u : IntervalIntegrable (fun s ↦ deriv (V s η) (X u r s)) volume 0 t :=
      ((hH_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨hu, hs⟩).mono hsub_t).intervalIntegrable
    have hB_t : IntervalIntegrable (fun s ↦ deriv (V s η) (X t r s)) volume 0 t :=
      ((hH_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨ht, hs⟩).mono hsub_t).intervalIntegrable
    have hGB_t : IntervalIntegrable (fun s ↦ G_B t s) volume 0 t :=
      ((hGB_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨ht, hs⟩).mono hsub_t).intervalIntegrable
    dsimp only [B]
    rw [← intervalIntegral.integral_sub hB_u hB_t,
      show (u - t) • (∫ s in (0 : ℝ)..t, G_B t s) =
        ∫ s in (0 : ℝ)..t, (u - t) * G_B t s by
          rw [intervalIntegral.integral_const_mul, smul_eq_mul],
      ← intervalIntegral.integral_sub (hB_u.sub hB_t) (hGB_t.const_mul (u - t)),
      Real.norm_eq_abs]
    have hpt_le : ∀ s ∈ Icc 0 t,
        |deriv (V s η) (X u r s) - deriv (V s η) (X t r s) - (u - t) * G_B t s| ≤
          (c / (t + 1)) * |u - t| := fun s hs ↦ by
      have hs_mem : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hmvt := (convex_uIcc t u).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun z ↦ deriv (V s η) (X z r s) - z * G_B t s)
        (f' := fun w ↦ G_B w s - G_B t s)
        (fun w hw ↦ by
          simpa only [id_eq, one_mul] using
            ((hGB_diff w (uIcc_subset_Icc ht hu hw) s hs_mem).fun_sub
              ((hasDerivWithinAt_id w (Icc 0 T)).mul_const (G_B t s))).mono
              (uIcc_subset_Icc ht hu))
        (fun w hw ↦ by
          have hpair : dist (w, s) (t, s) < δ := by
            rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
            exact (abs_sub_le_of_mem_uIcc hw).trans_lt hu_ball
          exact (hδ_bound (w, s) ⟨uIcc_subset_Icc ht hu hw, hs_mem⟩ (t, s) ⟨ht, hs_mem⟩ hpair).le)
        left_mem_uIcc right_mem_uIcc
      simpa only [Real.norm_eq_abs, sub_mul, sub_sub_sub_comm] using hmvt
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (f := fun s ↦ deriv (V s η) (X u r s) - deriv (V s η) (X t r s) - (u - t) * G_B t s) ht.1
      (Eventually.of_forall fun s hs ↦ hpt_le s ⟨hs.1.le, hs.2⟩)
      continuousOn_const.intervalIntegrable).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, Real.norm_eq_abs]
    calc t * (c / (t + 1) * |u - t|)
      _ = (c * (t / (t + 1))) * |u - t| := by ring
      _ ≤ (c * 1) * |u - t| := by gcongr; exact (div_le_one (by linarith [ht.1])).mpr (by linarith)
      _ = c * |u - t| := by ring
  have hI_deriv : HasDerivWithinAt (fun u ↦ I u r)
      (deriv (V t η) r + ∫ s in (0 : ℝ)..t, G_B t s) (Icc 0 T) t := by
    have hsum := ((hasDerivWithinAt_const t (Icc 0 T) (I t r)).add hA_deriv).add
      (hB_deriv.sub_const (B t))
    simpa only [zero_add] using hsum.congr_of_eventuallyEq
      (Eventually.mono self_mem_nhdsWithin fun u hu ↦ hI_split hu) (by simp [A])
  have hJ_time := (Real.hasDerivAt_exp (-I t r)).comp_hasDerivWithinAt t hI_deriv.neg
  refine (hJ_time.congr_of_eventuallyEq (Eventually.mono self_mem_nhdsWithin fun u hu ↦ hJ_eq hu r)
    (hJ_eq ht r)).congr_deriv ?_
  rw [hflux_deriv]
  have hGB_eq : (∫ s in (0 : ℝ)..t, G_B t s) =
      -(V t η r) * ∫ s in (0 : ℝ)..t, Ir_integrand r s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [G_B, Ir_integrand]; ring
  rw [hGB_eq]; ring

end LiouvilleFormula

end PaperLib.KineticTransport
