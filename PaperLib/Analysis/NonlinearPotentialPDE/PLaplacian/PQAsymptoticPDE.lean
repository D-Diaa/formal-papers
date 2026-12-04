module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.PQEigenfunction
public import PaperLib.Analysis.Viscosity.Semijet

import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Asymptotic Sublinear `∞`-Eigenvalue Viscosity PDE Limit of `(p, q)`-Eigenfunctions

This module passes to the viscosity limit along sequences of nonnegative `L^{q_k}`-normalized
`(p_k, q_k)`-eigenfunctions `u_k ∈ W^{1,p_k}_0(Ω, m)` as `p_k, q_k → ∞` with `q_k / p_k → ℓ > 0`.
Using the unconditional superquadratic weak-to-viscosity equivalence, exact-constant Morrey
pre-compactness, and quadratic test-function perturbations, any convergent subsequence yields a
nonnegative globally `λ_{1,∞}(Ω)`-Lipschitz function `v_ℓ` vanishing outside `Ω` with
`sup_Ω v_ℓ = 1` that is a viscosity solution of the sublinear `∞`-eigenvalue PDE

`min { -Δ_∞ v_ℓ, ‖∇v_ℓ‖ - λ_{1,∞}(Ω) v_ℓ ^ ℓ } = 0` in `Ω`.

## Main declarations

* `TauCeti.PDE.tendsto_pqEigenfunction_sublinearInfty`:
  subsequential uniform convergence of nonnegative `L^{q_k}`-normalized `(p_k, q_k)`-eigenfunctions
  to a nonnegative globally `λ_{1,∞}(Ω)`-Lipschitz function `v_ℓ` with `v_ℓ = 0` outside `Ω`,
  `sup_Ω v_ℓ = 1`, solving `min { -Δ_∞ v_ℓ, ‖∇v_ℓ‖ - λ_{1,∞}(Ω) v_ℓ ^ ℓ } = 0` in the viscosity
  sense on `Ω`.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Module PaperLib.PDE Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ### Asymptotic Viscosity Passage to the Limit as `p_k, q_k → ∞`, `q_k / p_k → ℓ > 0` -/

section AsymptoticViscosityLimit

/-- Diagonal evaluation limit `fs j (xs j) → v x₀` under uniform convergence on `K` and
`xs j → x₀`. -/
private lemma tendsto_eval_of_tendstoUniformlyOn {E : Type*} [PseudoMetricSpace E]
    {K : Set E} {fs : ℕ → E → ℝ} {v : E → ℝ} {xs : ℕ → E} {x₀ : E} (hv_cont : Continuous v)
    (hunif : TendstoUniformlyOn fs v atTop K) (hxs_lim : Tendsto xs atTop (𝓝 x₀))
    (hxs_mem : ∀ᶠ j in atTop, xs j ∈ K) :
    Tendsto (fun j ↦ fs j (xs j)) atTop (𝓝 (v x₀)) := by
  have h1 : Tendsto (fun j ↦ v (xs j)) atTop (𝓝 (v x₀)) := (hv_cont.tendsto x₀).comp hxs_lim
  rw [Metric.tendsto_atTop] at h1 ⊢; intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hxs_mem
  obtain ⟨N₁, hN₁⟩ := (Metric.tendstoUniformlyOn_iff.1 hunif (ε / 2)
    (half_pos hε)).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := h1 (ε / 2) (half_pos hε)
  refine ⟨max N₀ (max N₁ N₂), fun j hj ↦ ?_⟩
  have hA : dist (fs j (xs j)) (v (xs j)) < ε / 2 := by
    rw [dist_comm]
    exact hN₁ j (((le_max_left _ _).trans (le_max_right _ _)).trans hj) (xs j)
      (hN₀ j ((le_max_left _ _).trans hj))
  have hB := hN₂ j (((le_max_right _ _).trans (le_max_right _ _)).trans hj)
  exact (dist_triangle _ (v (xs j)) _).trans_lt ((add_lt_add hA hB).trans_eq (add_halves ε))

/-- Limit `a_j ^ e_j → a ^ ℓ` for nonnegative `a_j → a` and positive limit exponent
`e_j → ℓ > 0`. -/
private lemma tendsto_rpow_of_nonneg_of_pos_exp {a e : ℕ → ℝ} {a₀ ell : ℝ}
    (ha_nn : ∀ j, 0 ≤ a j) (ha_lim : Tendsto a atTop (𝓝 a₀))
    (he_lim : Tendsto e atTop (𝓝 ell)) (hell : 0 < ell) :
    Tendsto (fun j ↦ (a j) ^ (e j)) atTop (𝓝 (a₀ ^ ell)) := by
  rcases eq_or_lt_of_le (ge_of_tendsto' ha_lim ha_nn) with rfl | ha₀_pos
  · rw [Real.zero_rpow hell.ne', Metric.tendsto_atTop]; intro ε hε
    set m : ℝ := min 1 ((ε / 2) ^ (2 / ell))
    have hm_pos : 0 < m := lt_min zero_lt_one (Real.rpow_pos_of_pos (half_pos hε) _)
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((ha_lim.eventually (gt_mem_nhds hm_pos)).and
      (he_lim.eventually (lt_mem_nhds (half_lt_self hell))))
    refine ⟨N, fun j hj ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (ha_nn j) _)]
    calc (a j) ^ (e j)
        ≤ m ^ (e j) :=
          Real.rpow_le_rpow (ha_nn j) (hN j hj).1.le ((half_pos hell).trans (hN j hj).2).le
      _ ≤ m ^ (ell / 2) :=
          Real.rpow_le_rpow_of_exponent_ge hm_pos (min_le_left _ _) (hN j hj).2.le
      _ ≤ ((ε / 2) ^ (2 / ell)) ^ (ell / 2) :=
          Real.rpow_le_rpow hm_pos.le (min_le_right _ _) (half_pos hell).le
      _ = ε / 2 := by
          rw [← Real.rpow_mul (half_pos hε).le, show (2 / ell) * (ell / 2) = 1 by
            field_simp [hell.ne'], Real.rpow_one]
      _ < ε := half_lt_self hε
  · exact ha_lim.rpow he_lim (Or.inl ha₀_pos.ne')

/-- For `0 < C` and `p_j → ∞`, `(C * p_j) ^ (1 / p_j) → 1`. -/
private lemma tendsto_const_mul_rpow_one_div {C : ℝ} (hC : 0 < C) {ps : ℕ → ℝ}
    (hps : Tendsto ps atTop atTop) :
    Tendsto (fun j ↦ (C * ps j) ^ (1 / ps j)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun j ↦ Real.exp ((Real.log C + Real.log (ps j)) / ps j)) atTop (𝓝 1) := by
    have hlogp : Tendsto (fun j ↦ Real.log (ps j) / ps j) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hps
    have hsum : Tendsto (fun j ↦ (Real.log C + Real.log (ps j)) / ps j) atTop (𝓝 0) := by
      simpa only [add_div, add_zero] using (tendsto_const_nhds.div_atTop hps).add hlogp
    simpa only [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hsum
  refine h1.congr' ?_
  filter_upwards [hps.eventually (eventually_gt_atTop (0 : ℝ))] with j hj
  rw [Real.rpow_def_of_pos (mul_pos hC hj), Real.log_mul hC.ne' hj.ne', mul_one_div]

section OpsCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Calculus of a quadratic perturbation `φ_s(y) = φ(y) + s * ‖y - x₀‖ ^ 2`: regularity,
value, gradient, Hessian, and `∞`-Laplacian at `x₀`. -/
private lemma quadPerturb_calculus {φ : E → ℝ} {x₀ : E} (hφ : ContDiffAt ℝ 2 φ x₀) (s : ℝ) :
    let φs : E → ℝ := fun y ↦ φ y + s * ‖y - x₀‖ ^ 2
    ContDiffAt ℝ 2 φs x₀ ∧ φs x₀ = φ x₀ ∧ ∇ φs x₀ = ∇ φ x₀ ∧
      hessianOperator φs x₀ = hessianOperator φ x₀ + (2 * s) • ContinuousLinearMap.id ℝ E ∧
      infinityLaplacian φs x₀ = infinityLaplacian φ x₀ + 2 * s * ‖∇ φ x₀‖ ^ 2 := by
  intro φs
  have hsq_eq : (fun y : E ↦ s * ‖y - x₀‖ ^ 2) = fun y ↦ s * ⟪y - x₀, y - x₀⟫_ℝ :=
    funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
  have hsq_cd : ContDiff ℝ 2 (fun y : E ↦ s * ‖y - x₀‖ ^ 2) := by
    rw [hsq_eq]
    exact contDiff_const.mul ((contDiff_id.sub contDiff_const).inner ℝ
      (contDiff_id.sub contDiff_const))
  have hsq_grad : ∀ y : E, HasGradientAt (fun z : E ↦ s * ‖z - x₀‖ ^ 2) ((2 * s) • (y - x₀)) y := by
    intro y; rw [hasGradientAt_iff_hasFDerivAt, hsq_eq]
    have hsub : HasFDerivAt (fun z : E ↦ z - x₀) (ContinuousLinearMap.id ℝ E) y :=
      (hasFDerivAt_id y).sub_const x₀
    refine ((hsub.inner ℝ hsub).const_mul s).congr_fderiv ?_; ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, smul_eq_mul, real_inner_comm v (y - x₀)]; ring
  have hgrad_ev : ∇ φs =ᶠ[𝓝 x₀] fun y ↦ ∇ φ y + (2 * s) • (y - x₀) := by
    filter_upwards [hφ.eventually (by simp)] with y hy
    exact (hasGradientAt_iff_hasFDerivAt.mpr (by
      rw [map_add]
      exact (hasGradientAt_iff_hasFDerivAt.mp (hy.differentiableAt (by norm_num)).hasGradientAt).add
        (hasGradientAt_iff_hasFDerivAt.mp (hsq_grad y)))).gradient
  have hgrad0 : ∇ φs x₀ = ∇ φ x₀ := by simpa using hgrad_ev.self_of_nhds
  have hhess0 : hessianOperator φs x₀ =
      hessianOperator φ x₀ + (2 * s) • ContinuousLinearMap.id ℝ E := by
    have hderiv : HasFDerivAt (fun y ↦ ∇ φ y + (2 * s) • (y - x₀))
        (hessianOperator φ x₀ + (2 * s) • ContinuousLinearMap.id ℝ E) x₀ :=
      hφ.hasFDerivAt_gradient.add (((hasFDerivAt_id x₀).sub_const x₀).const_smul (2 * s))
    rw [← fderiv_gradient, hgrad_ev.fderiv_eq, hderiv.fderiv]
  have hinf0 : infinityLaplacian φs x₀ = infinityLaplacian φ x₀ + 2 * s * ‖∇ φ x₀‖ ^ 2 := by
    rw [infinityLaplacian_def, infinityLaplacian_def, hhess0, hgrad0]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact ⟨hφ.add hsq_cd.contDiffAt, by simp [φs], hgrad0, hhess0, hinf0⟩

/-- Continuity of `∇ φ`, `hessianOperator φ`, `tr(D² φ)`, and `Δ_∞ φ` at a `C²` point `x₀`. -/
private lemma contDiffAt_two_ops_continuousAt {φ : E → ℝ} {x₀ : E} (hφ : ContDiffAt ℝ 2 φ x₀) :
    ContinuousAt (∇ φ) x₀ ∧ ContinuousAt (hessianOperator φ) x₀ ∧
      ContinuousAt (fun y ↦ LinearMap.trace ℝ E (hessianOperator φ y)) x₀ ∧
      ContinuousAt (infinityLaplacian φ) x₀ := by
  have hgrad_c1 : ContDiffAt ℝ 1 (∇ φ) x₀ := by
    rw [show ∇ φ = (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv ∘ fderiv ℝ φ from
      funext fun y ↦ ((InnerProductSpace.toDual ℝ E).eq_symm_apply.2 toDual_gradient).symm]
    exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x₀
      (hφ.fderiv_right (m := 1) le_rfl)
  have hhess_cont : ContinuousAt (hessianOperator φ) x₀ := by
    rw [show hessianOperator φ = fderiv ℝ (∇ φ) from funext fun y ↦ (fderiv_gradient φ y).symm]
    exact (hgrad_c1.fderiv_right (m := 0) le_rfl).continuousAt
  have htr_cont : ContinuousAt (fun y ↦ LinearMap.trace ℝ E (hessianOperator φ y)) x₀ := by
    set b := stdOrthonormalBasis ℝ E
    rw [show (fun y ↦ LinearMap.trace ℝ E (hessianOperator φ y)) =
        fun y ↦ ∑ i, ⟪b i, hessianOperator φ y (b i)⟫_ℝ from
      funext fun _ ↦ LinearMap.trace_eq_sum_inner _ b]
    exact (show Continuous (fun A : E →L[ℝ] E ↦ ∑ i, ⟪b i, A (b i)⟫_ℝ) by
      fun_prop).continuousAt.comp hhess_cont
  have hinf_cont : ContinuousAt (infinityLaplacian φ) x₀ := by
    rw [show infinityLaplacian φ = fun y ↦ ⟪hessianOperator φ y (∇ φ y), ∇ φ y⟫_ℝ from
      funext (infinityLaplacian_def φ)]
    exact (hhess_cont.clm_apply hgrad_c1.continuousAt).inner hgrad_c1.continuousAt
  exact ⟨hgrad_c1.continuousAt, hhess_cont, htr_cont, hinf_cont⟩

/-- Pointwise upper bound on `|pLaplaceDiv p φ x|` for `2 < p`. -/
private lemma abs_pLaplaceDiv_le {p : ℝ} (hp2 : 2 < p) (φ : E → ℝ) (x : E) :
    |pLaplaceDiv p φ x| ≤
      (|LinearMap.trace ℝ E (hessianOperator φ x)| + (p - 2) * ‖hessianOperator φ x‖) *
        ‖∇ φ x‖ ^ (p - 2) := by
  have hp2_pos : 0 < p - 2 := sub_pos.mpr hp2
  rw [pLaplaceDiv_def]
  rcases eq_or_ne (∇ φ x) 0 with h0 | hne
  · simp [h0, Real.zero_rpow hp2_pos.ne']
  · have hg_pos : 0 < ‖∇ φ x‖ := norm_pos_iff.mpr hne
    have hpow : ‖∇ φ x‖ ^ (p - 4) * ‖∇ φ x‖ ^ 2 = ‖∇ φ x‖ ^ (p - 2) := by
      rw [← Real.rpow_natCast ‖∇ φ x‖ 2, ← Real.rpow_add hg_pos]; congr 1; push_cast; ring
    have h1 : |‖∇ φ x‖ ^ (p - 2) * LinearMap.trace ℝ E (hessianOperator φ x)| =
        |LinearMap.trace ℝ E (hessianOperator φ x)| * ‖∇ φ x‖ ^ (p - 2) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hg_pos _), mul_comm]
    have hinner : |⟪hessianOperator φ x (∇ φ x), ∇ φ x⟫_ℝ| ≤
        ‖hessianOperator φ x‖ * ‖∇ φ x‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans (by
        have := mul_le_mul_of_nonneg_right ((hessianOperator φ x).le_opNorm (∇ φ x))
          (norm_nonneg (∇ φ x))
        linarith [sq ‖∇ φ x‖])
    have h2 : |(p - 2) * ‖∇ φ x‖ ^ (p - 4) * ⟪hessianOperator φ x (∇ φ x), ∇ φ x⟫_ℝ| ≤
        (p - 2) * ‖hessianOperator φ x‖ * ‖∇ φ x‖ ^ (p - 2) := by
      rw [abs_mul, abs_mul, abs_of_pos hp2_pos, abs_of_pos (Real.rpow_pos_of_pos hg_pos _),
        ← hpow, show (p - 2) * ‖hessianOperator φ x‖ * (‖∇ φ x‖ ^ (p - 4) * ‖∇ φ x‖ ^ 2) =
          (p - 2) * ‖∇ φ x‖ ^ (p - 4) * (‖hessianOperator φ x‖ * ‖∇ φ x‖ ^ 2) by ring]
      gcongr
    exact (abs_add_le _ _).trans (by linarith)

/-- Dividing `-pLaplaceDiv p φ x` by `(p - 2) * ‖∇ φ x‖ ^ (p - 4)` isolates `-Δ_∞ φ x`. -/
private lemma neg_pLaplaceDiv_div_eq {p : ℝ} (hp2 : 2 < p) (φ : E → ℝ) (x : E)
    (hg_pos : 0 < ‖∇ φ x‖) :
    -pLaplaceDiv p φ x / ((p - 2) * ‖∇ φ x‖ ^ (p - 4)) =
      -‖∇ φ x‖ ^ 2 * LinearMap.trace ℝ E (hessianOperator φ x) / (p - 2) -
        infinityLaplacian φ x := by
  rw [pLaplaceDiv_def, infinityLaplacian_def, show ‖∇ φ x‖ ^ (p - 2) =
    ‖∇ φ x‖ ^ (p - 4) * ‖∇ φ x‖ ^ 2 by
      rw [← Real.rpow_natCast ‖∇ φ x‖ 2, ← Real.rpow_add hg_pos]; congr 1; push_cast; ring]
  have hp2_ne : p - 2 ≠ 0 := (sub_pos.mpr hp2).ne'
  have hgp4_ne : ‖∇ φ x‖ ^ (p - 4) ≠ 0 := (Real.rpow_pos_of_pos hg_pos _).ne'
  field_simp [hp2_ne, hgp4_ne]; ring

/-- Limit `-‖∇φ(x_j)‖² tr(D²φ(x_j)) / (p_j - 2) - Δ_∞φ(x_j) → -Δ_∞φ(x₀)`. -/
private lemma tendsto_div_pLaplaceDiv {φ : E → ℝ} {x₀ : E} {xs : ℕ → E} {ps : ℕ → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x₀) (hxs : Tendsto xs atTop (𝓝 x₀)) (hps : Tendsto ps atTop atTop) :
    Tendsto (fun j ↦ -‖∇ φ (xs j)‖ ^ 2 * LinearMap.trace ℝ E (hessianOperator φ (xs j)) /
        (ps j - 2) - infinityLaplacian φ (xs j)) atTop (𝓝 (-infinityLaplacian φ x₀)) := by
  obtain ⟨hg_cont, _, htr_cont, hinf_cont⟩ := contDiffAt_two_ops_continuousAt hφ
  have hp2 : Tendsto (fun j ↦ ps j - 2) atTop atTop := by
    simpa only [sub_eq_add_neg] using hps.atTop_add (tendsto_const_nhds (x := (-2 : ℝ)))
  simpa only [zero_sub, Function.comp_def] using
    ((((hg_cont.norm.tendsto.comp hxs).pow 2).neg.mul (htr_cont.tendsto.comp hxs)).div_atTop
      hp2).sub (hinf_cont.tendsto.comp hxs)

section ViscosityPassage

variable [MeasurableSpace E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]

/-- Shared limit `Λ_{p_j,q_j}^{1/p_j} u_j(x_j)^{(q_j - 1)/p_j} → lam * v(x₀)^ell`. -/
private lemma tendsto_pqReaction_root {Ω : Opens E} {ell lam : ℝ} (hell : 0 < ell)
    {ps : ℕ → ℝ≥0} [∀ j, Fact (1 ≤ (ps j : ℝ≥0∞))]
    (hps_gt : ∀ j, (finrank ℝ E : ℝ≥0) < ps j)
    (hps_top : Tendsto (fun j ↦ (ps j : ℝ)) atTop atTop)
    {qs : ℕ → ℝ≥0∞} (hquot : Tendsto (fun j ↦ (qs j).toReal / (ps j : ℝ)) atTop (𝓝 ell))
    (hlam_lim : Tendsto (fun j ↦ pqFirstEigenvalue m Ω (ps j : ℝ≥0∞) (qs j) ^ (1 / (ps j : ℝ)))
      atTop (𝓝 lam))
    (us : ∀ j, W1p0 m Ω (ps j : ℝ≥0∞))
    (hnn : ∀ j x, 0 ≤ W1p0.morreyRep (hps_gt j) (us j) x)
    {v : E → ℝ} (hv_cont : Continuous v)
    (hunif : TendstoUniformlyOn (fun j ↦ W1p0.morreyRep (hps_gt j) (us j)) v atTop
      (closure (Ω : Set E)))
    {xs : ℕ → E} {x₀ : E} (hxs_lim : Tendsto xs atTop (𝓝 x₀))
    (hxs_mem : ∀ᶠ j in atTop, xs j ∈ closure (Ω : Set E)) :
    Tendsto (fun j ↦ pqFirstEigenvalue m Ω (ps j : ℝ≥0∞) (qs j) ^ (1 / (ps j : ℝ)) *
        W1p0.morreyRep (hps_gt j) (us j) (xs j) ^ (((qs j).toReal - 1) / (ps j : ℝ)))
      atTop (𝓝 (lam * (v x₀) ^ ell)) :=
  hlam_lim.mul (tendsto_rpow_of_nonneg_of_pos_exp (fun j ↦ hnn j (xs j))
    (tendsto_eval_of_tendstoUniformlyOn hv_cont hunif hxs_lim hxs_mem)
    (by simpa only [sub_div, sub_zero] using hquot.sub (tendsto_const_nhds.div_atTop hps_top)) hell)

/-- Viscosity subsolution passage to the limit for nonnegative normalized
`(p_j, q_j)`-eigenfunctions converging uniformly to `v` on `closure Ω`. -/
private lemma viscosity_subsol_of_tendsto_pqEigenfunction [Nontrivial E] {Ω : Opens E}
    {ell lam : ℝ} (hell : 0 < ell) (hlam_nn : 0 ≤ lam)
    {ps : ℕ → ℝ≥0} [∀ j, Fact (1 ≤ (ps j : ℝ≥0∞))]
    (hps_gt : ∀ j, (finrank ℝ E : ℝ≥0) < ps j)
    (hps_top : Tendsto (fun j ↦ (ps j : ℝ)) atTop atTop)
    {qs : ℕ → ℝ≥0∞} (hqs1 : ∀ j, 1 < qs j) (hqs_top : ∀ j, qs j ≠ ∞)
    (hquot : Tendsto (fun j ↦ (qs j).toReal / (ps j : ℝ)) atTop (𝓝 ell))
    (hlam_lim : Tendsto (fun j ↦ pqFirstEigenvalue m Ω (ps j : ℝ≥0∞) (qs j) ^ (1 / (ps j : ℝ)))
      atTop (𝓝 lam))
    (us : ∀ j, W1p0 m Ω (ps j : ℝ≥0∞))
    (hnorm : ∀ j, eLpNorm (W1p.value (us j : W1p m Ω (ps j : ℝ≥0∞))) (qs j) (m.restrict Ω) = 1)
    (hnn : ∀ j x, 0 ≤ W1p0.morreyRep (hps_gt j) (us j) x)
    (heig : ∀ j, IsPQEigenfunction m Ω (ps j : ℝ≥0∞) (qs j) (us j))
    {v : E → ℝ} (hv_cont : Continuous v)
    (hunif : TendstoUniformlyOn (fun j ↦ W1p0.morreyRep (hps_gt j) (us j)) v atTop
      (closure (Ω : Set E)))
    {x₀ : E} {φ : E → ℝ} (hφ : ContDiffAt ℝ 2 φ x₀)
    (htouch : TouchesFromAboveOn (Ω : Set E) v φ x₀) :
    -infinityLaplacian φ x₀ ≤ 0 ∨ ‖∇ φ x₀‖ - lam * (φ x₀) ^ ell ≤ 0 := by
  by_contra hnot; push Not at hnot
  rcases hnot with ⟨hinf_pos, hgrad_gt⟩
  have hx₀ : x₀ ∈ (Ω : Set E) := (touchesFromAboveOn_iff.mp htouch).1
  have hv_eq : v x₀ = φ x₀ := (touchesFromAboveOn_iff.mp htouch).2.1
  have hv0_nn : 0 ≤ v x₀ :=
    ge_of_tendsto' (hunif.tendsto_at (subset_closure hx₀)) (fun j ↦ hnn j x₀)
  have hgrad_pos : 0 < ‖∇ φ x₀‖ :=
    lt_of_le_of_lt (mul_nonneg hlam_nn (Real.rpow_nonneg (hv_eq ▸ hv0_nn) _)) (sub_pos.mp hgrad_gt)
  have hle_delta : ∀ δ : ℝ, 0 < δ → -infinityLaplacian φ x₀ ≤ 2 * δ * ‖∇ φ x₀‖ ^ 2 := by
    intro δ hδ
    let φδ : E → ℝ := fun y ↦ φ y + δ * ‖y - x₀‖ ^ 2
    obtain ⟨hφδ_cd, hφδ0, hφδ_g, _, hφδ_inf⟩ := quadPerturb_calculus hφ δ
    have hstrict : StrictTouchesFromAboveOn (Ω : Set E) v φδ x₀ := by
      rw [strictTouchesFromAboveOn_iff]
      refine ⟨hx₀, by rw [hv_eq]; exact hφδ0.symm, ?_⟩
      filter_upwards [(touchesFromAboveOn_iff.mp htouch).2.2] with y hy hne
      have hpos : 0 < δ * ‖y - x₀‖ ^ 2 := mul_pos hδ (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))
      dsimp only [φδ]; linarith
    obtain ⟨N, xs, hxs_lim, hxs_touch⟩ := exists_touchesFromAboveOn_of_tendstoLocallyUniformlyOn
      Ω.isOpen (fun j ↦ (W1p0.continuous_morreyRep (hps_gt j) (us j)).continuousOn)
      (hunif.mono subset_closure).tendstoLocallyUniformlyOn
      ((hφδ_cd.eventually (by simp)).mono fun _ h ↦ h.continuousAt) hstrict
    obtain ⟨hg_cont, _, _, _⟩ := contDiffAt_two_ops_continuousAt hφδ_cd
    have hgn_lim : Tendsto (fun j ↦ ‖∇ φδ (xs j)‖) atTop (𝓝 ‖∇ φ x₀‖) := by
      simpa only [Function.comp_def, hφδ_g] using hg_cont.norm.tendsto.comp hxs_lim
    have hbase_lim := (tendsto_pqReaction_root hell hps_gt hps_top hquot hlam_lim us hnn hv_cont
      hunif hxs_lim (eventually_atTop.2 ⟨N, fun j hj ↦ subset_closure (hxs_touch j hj).1⟩)).div
      hgn_lim hgrad_pos.ne'
    set b₀ : ℝ := lam * (v x₀) ^ ell / ‖∇ φ x₀‖
    have hb₀_lt_one : b₀ < 1 := by dsimp only [b₀]; rw [div_lt_one hgrad_pos, hv_eq]; linarith
    have hb₀_nn : 0 ≤ b₀ :=
      div_nonneg (mul_nonneg hlam_nn (Real.rpow_nonneg hv0_nn _)) hgrad_pos.le
    set θ : ℝ := (b₀ + 1) / 2
    have hθ_lt : θ < 1 := by dsimp only [θ]; linarith
    have hb₀_lt_θ : b₀ < θ := by dsimp only [θ]; linarith
    have hdiv_rhs : Tendsto (fun j ↦ ‖∇ φδ (xs j)‖ ^ 4 / ((ps j : ℝ) - 2) * θ ^ (ps j : ℝ))
        atTop (𝓝 0) := by
      have hp2_top : Tendsto (fun j ↦ (ps j : ℝ) - 2) atTop atTop := by
        simpa only [sub_eq_add_neg] using hps_top.atTop_add (tendsto_const_nhds (x := (-2 : ℝ)))
      simpa only [Function.comp_def, mul_zero] using ((hgn_lim.pow 4).div_atTop hp2_top).mul
        ((tendsto_rpow_atTop_of_base_lt_one θ (by dsimp only [θ]; linarith) hθ_lt).comp hps_top)
    have hle_ev : ∀ᶠ j in atTop,
        -‖∇ φδ (xs j)‖ ^ 2 * LinearMap.trace ℝ E (hessianOperator φδ (xs j)) / ((ps j : ℝ) - 2) -
          infinityLaplacian φδ (xs j) ≤
        ‖∇ φδ (xs j)‖ ^ 4 / ((ps j : ℝ) - 2) * θ ^ (ps j : ℝ) := by
      filter_upwards [eventually_ge_atTop N, hps_top.eventually (eventually_gt_atTop (2 : ℝ)),
        hgn_lim.eventually (Ioi_mem_nhds hgrad_pos),
        hxs_lim.eventually (hφδ_cd.eventually (by simp)),
        hbase_lim.eventually (Iio_mem_nhds hb₀_lt_θ)] with j hjN hp2 hg_pos hφδ_xj hbase_lt
      have hq_gt : 1 < (qs j).toReal := by
        simpa using ENNReal.toReal_strict_mono (hqs_top j) (hqs1 j)
      have htouch_j := (hxs_touch j hjN).2
      have hx_mem : xs j ∈ (Ω : Set E) := (hxs_touch j hjN).1
      have hvisc := isWeakPLaplaceSubsolOn_viscosity (m := m) (Ω := Ω) (p := (ps j : ℝ≥0∞))
        (by simpa using hp2) ENNReal.coe_ne_top (continuous_pqReaction hq_gt)
        (heig j).isWeakPLaplaceSolOn.isWeakPLaplaceSubsolOn
        (W1p0.value_ae_eq_morreyRep (hps_gt j) (us j))
        (W1p0.continuous_morreyRep (hps_gt j) (us j)).continuousOn hx_mem
        (hφδ_xj.add contDiffAt_const) (touchesFromAboveOn_iff.mp htouch_j).2.1
        (nhdsWithin_eq_nhds.mpr (Ω.isOpen.mem_nhds hx_mem) ▸
          (touchesFromAboveOn_iff.mp htouch_j).2.2)
      rw [ENNReal.coe_toReal, pLaplaceDiv_add_const, hnorm j, ENNReal.toReal_one,
        show φδ (xs j) + (W1p0.morreyRep (hps_gt j) (us j) (xs j) - φδ (xs j)) =
          W1p0.morreyRep (hps_gt j) (us j) (xs j) by ring,
        pqReaction_of_nonneg hq_gt (hnn j (xs j)), Real.one_rpow, mul_one] at hvisc
      set pj : ℝ := (ps j : ℝ)
      set gj : ℝ := ‖∇ φδ (xs j)‖
      have hp2_pos : 0 < pj - 2 := sub_pos.mpr hp2
      have hp_pos : 0 < pj := by linarith
      have hdiv := div_le_div_of_nonneg_right hvisc
        (mul_pos hp2_pos (Real.rpow_pos_of_pos hg_pos (pj - 4))).le
      rw [neg_pLaplaceDiv_div_eq hp2 φδ (xs j) hg_pos] at hdiv
      have hlam_nn_j : 0 ≤ pqFirstEigenvalue m Ω (ps j : ℝ≥0∞) (qs j) :=
        pqFirstEigenvalue_nonneg m Ω _ _
      have hbase_nn : 0 ≤ pqFirstEigenvalue m Ω (ps j : ℝ≥0∞) (qs j) ^ (1 / pj) *
          W1p0.morreyRep (hps_gt j) (us j) (xs j) ^ (((qs j).toReal - 1) / pj) / gj :=
        div_nonneg (mul_nonneg (Real.rpow_nonneg hlam_nn_j _)
          (Real.rpow_nonneg (hnn j (xs j)) _)) hg_pos.le
      have hpow_id : (pqFirstEigenvalue m Ω (ps j : ℝ≥0∞) (qs j) ^ (1 / pj) *
          W1p0.morreyRep (hps_gt j) (us j) (xs j) ^ (((qs j).toReal - 1) / pj) / gj) ^ pj =
          pqFirstEigenvalue m Ω (ps j : ℝ≥0∞) (qs j) *
            W1p0.morreyRep (hps_gt j) (us j) (xs j) ^ ((qs j).toReal - 1) / gj ^ pj := by
        rw [Real.div_rpow (mul_nonneg (Real.rpow_nonneg hlam_nn_j _)
            (Real.rpow_nonneg (hnn j (xs j)) _)) hg_pos.le,
          Real.mul_rpow (Real.rpow_nonneg hlam_nn_j _) (Real.rpow_nonneg (hnn j (xs j)) _),
          ← Real.rpow_mul hlam_nn_j, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
          ← Real.rpow_mul (hnn j (xs j)), div_mul_cancel₀ _ hp_pos.ne']
      have hrhs_eq : pqFirstEigenvalue m Ω (ps j : ℝ≥0∞) (qs j) *
            W1p0.morreyRep (hps_gt j) (us j) (xs j) ^ ((qs j).toReal - 1) /
            ((pj - 2) * gj ^ (pj - 4)) =
          gj ^ 4 / (pj - 2) *
            (pqFirstEigenvalue m Ω (ps j : ℝ≥0∞) (qs j) ^ (1 / pj) *
              W1p0.morreyRep (hps_gt j) (us j) (xs j) ^ (((qs j).toReal - 1) / pj) / gj) ^ pj := by
        rw [hpow_id, ← show gj ^ pj / gj ^ (pj - 4) = gj ^ 4 by
          rw [← Real.rpow_sub hg_pos, show pj - (pj - 4) = (4 : ℕ) by push_cast; ring,
            Real.rpow_natCast]]
        have h1 : gj ^ pj ≠ 0 := (Real.rpow_pos_of_pos hg_pos _).ne'
        have h2 : gj ^ (pj - 4) ≠ 0 := (Real.rpow_pos_of_pos hg_pos _).ne'
        field_simp [hp2_pos.ne', h1, h2]
      exact hdiv.trans (hrhs_eq ▸ mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hbase_nn hbase_lt.le hp_pos.le)
        (div_nonneg (pow_nonneg hg_pos.le 4) hp2_pos.le))
    have hlim_le := le_of_tendsto_of_tendsto (tendsto_div_pLaplaceDiv hφδ_cd hxs_lim hps_top)
      hdiv_rhs hle_ev
    rw [hφδ_inf] at hlim_le; linarith
  have hbad := hle_delta (-infinityLaplacian φ x₀ / (4 * ‖∇ φ x₀‖ ^ 2))
    (div_pos hinf_pos (by positivity))
  have hsimp : 2 * (-infinityLaplacian φ x₀ / (4 * ‖∇ φ x₀‖ ^ 2)) * ‖∇ φ x₀‖ ^ 2 =
      -infinityLaplacian φ x₀ / 2 := by field_simp [hgrad_pos.ne']; ring
  linarith

/-- Viscosity supersolution passage to the limit for nonnegative normalized
`(p_j, q_j)`-eigenfunctions converging uniformly to `v` on `closure Ω`. -/
private lemma viscosity_supersol_of_tendsto_pqEigenfunction [Nontrivial E] {Ω : Opens E}
    {ell lam : ℝ} (hell : 0 < ell)
    {ps : ℕ → ℝ≥0} [∀ j, Fact (1 ≤ (ps j : ℝ≥0∞))]
    (hps_gt : ∀ j, (finrank ℝ E : ℝ≥0) < ps j)
    (hps_top : Tendsto (fun j ↦ (ps j : ℝ)) atTop atTop)
    {qs : ℕ → ℝ≥0∞} (hqs1 : ∀ j, 1 < qs j) (hqs_top : ∀ j, qs j ≠ ∞)
    (hquot : Tendsto (fun j ↦ (qs j).toReal / (ps j : ℝ)) atTop (𝓝 ell))
    (hlam_lim : Tendsto (fun j ↦ pqFirstEigenvalue m Ω (ps j : ℝ≥0∞) (qs j) ^ (1 / (ps j : ℝ)))
      atTop (𝓝 lam))
    (us : ∀ j, W1p0 m Ω (ps j : ℝ≥0∞))
    (hnorm : ∀ j, eLpNorm (W1p.value (us j : W1p m Ω (ps j : ℝ≥0∞))) (qs j) (m.restrict Ω) = 1)
    (hnn : ∀ j x, 0 ≤ W1p0.morreyRep (hps_gt j) (us j) x)
    (heig : ∀ j, IsPQEigenfunction m Ω (ps j : ℝ≥0∞) (qs j) (us j))
    {v : E → ℝ} (hv_cont : Continuous v)
    (hunif : TendstoUniformlyOn (fun j ↦ W1p0.morreyRep (hps_gt j) (us j)) v atTop
      (closure (Ω : Set E)))
    {x₀ : E} {φ : E → ℝ} (hφ : ContDiffAt ℝ 2 φ x₀)
    (htouch : TouchesFromBelowOn (Ω : Set E) v φ x₀) :
    0 ≤ -infinityLaplacian φ x₀ ∧ 0 ≤ ‖∇ φ x₀‖ - lam * (φ x₀) ^ ell := by
  have hx₀ : x₀ ∈ (Ω : Set E) := (touchesFromBelowOn_iff.mp htouch).1
  have hv_eq : v x₀ = φ x₀ := (touchesFromBelowOn_iff.mp htouch).2.1
  have hv0_nn : 0 ≤ v x₀ :=
    ge_of_tendsto' (hunif.tendsto_at (subset_closure hx₀)) (fun j ↦ hnn j x₀)
  have hpert : ∀ δ : ℝ, 0 < δ →
      ∃ (N : ℕ) (xs : ℕ → E), Tendsto xs atTop (𝓝 x₀) ∧ (∀ j ≥ N, xs j ∈ (Ω : Set E)) ∧
        (∀ᶠ j in atTop, pqFirstEigenvalue m Ω (ps j : ℝ≥0∞) (qs j) *
            W1p0.morreyRep (hps_gt j) (us j) (xs j) ^ ((qs j).toReal - 1) ≤
          -pLaplaceDiv (ps j : ℝ) (fun y ↦ φ y + (-δ) * ‖y - x₀‖ ^ 2) (xs j)) := by
    intro δ hδ
    let φδ : E → ℝ := fun y ↦ φ y + (-δ) * ‖y - x₀‖ ^ 2
    obtain ⟨hφδ_cd, hφδ0, _, _, _⟩ := quadPerturb_calculus hφ (-δ)
    have hstrict : StrictTouchesFromBelowOn (Ω : Set E) v φδ x₀ := by
      rw [strictTouchesFromBelowOn_iff]
      refine ⟨hx₀, by rw [hv_eq]; exact hφδ0.symm, ?_⟩
      filter_upwards [(touchesFromBelowOn_iff.mp htouch).2.2] with y hy hne
      have hpos : 0 < δ * ‖y - x₀‖ ^ 2 := mul_pos hδ (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))
      dsimp only [φδ]; linarith
    obtain ⟨N, xs, hxs_lim, hxs_touch⟩ := exists_touchesFromBelowOn_of_tendstoLocallyUniformlyOn
      Ω.isOpen (fun j ↦ (W1p0.continuous_morreyRep (hps_gt j) (us j)).continuousOn)
      (hunif.mono subset_closure).tendstoLocallyUniformlyOn
      ((hφδ_cd.eventually (by simp)).mono fun _ h ↦ h.continuousAt) hstrict
    refine ⟨N, xs, hxs_lim, fun j hj ↦ (hxs_touch j hj).1, ?_⟩
    filter_upwards [eventually_ge_atTop N, hps_top.eventually (eventually_gt_atTop (2 : ℝ)),
      hxs_lim.eventually (hφδ_cd.eventually (by simp))] with j hjN hp2 hφδ_xj
    have hq_gt : 1 < (qs j).toReal := by
      simpa using ENNReal.toReal_strict_mono (hqs_top j) (hqs1 j)
    have htouch_j := (hxs_touch j hjN).2
    have hx_mem : xs j ∈ (Ω : Set E) := (hxs_touch j hjN).1
    have hvisc := isWeakPLaplaceSupersolOn_viscosity (m := m) (Ω := Ω) (p := (ps j : ℝ≥0∞))
      (by simpa using hp2) ENNReal.coe_ne_top (continuous_pqReaction hq_gt)
      (heig j).isWeakPLaplaceSolOn.isWeakPLaplaceSupersolOn
      (W1p0.value_ae_eq_morreyRep (hps_gt j) (us j))
      (W1p0.continuous_morreyRep (hps_gt j) (us j)).continuousOn hx_mem
      (hφδ_xj.add contDiffAt_const) (touchesFromBelowOn_iff.mp htouch_j).2.1
      (nhdsWithin_eq_nhds.mpr (Ω.isOpen.mem_nhds hx_mem) ▸
        (touchesFromBelowOn_iff.mp htouch_j).2.2)
    rw [ENNReal.coe_toReal, pLaplaceDiv_add_const, hnorm j, ENNReal.toReal_one,
      show φ (xs j) + -δ * ‖xs j - x₀‖ ^ 2 +
        (W1p0.morreyRep (hps_gt j) (us j) (xs j) - (φ (xs j) + -δ * ‖xs j - x₀‖ ^ 2)) =
        W1p0.morreyRep (hps_gt j) (us j) (xs j) by ring,
      pqReaction_of_nonneg hq_gt (hnn j (xs j)), Real.one_rpow, mul_one] at hvisc
    exact hvisc
  constructor
  · rcases eq_or_ne (∇ φ x₀) 0 with h0 | hne
    · simp [infinityLaplacian_def, h0]
    · have hgrad_pos : 0 < ‖∇ φ x₀‖ := norm_pos_iff.mpr hne
      have hge_delta : ∀ δ : ℝ, 0 < δ → -2 * δ * ‖∇ φ x₀‖ ^ 2 ≤ -infinityLaplacian φ x₀ := by
        intro δ hδ
        let φδ : E → ℝ := fun y ↦ φ y + (-δ) * ‖y - x₀‖ ^ 2
        obtain ⟨hφδ_cd, _, hφδ_g, _, hφδ_inf⟩ := quadPerturb_calculus hφ (-δ)
        obtain ⟨_, xs, hxs_lim, _, hvisc_ev⟩ := hpert δ hδ
        obtain ⟨hg_cont, _, _, _⟩ := contDiffAt_two_ops_continuousAt hφδ_cd
        have hgn_lim : Tendsto (fun j ↦ ‖∇ φδ (xs j)‖) atTop (𝓝 ‖∇ φ x₀‖) := by
          simpa only [Function.comp_def, hφδ_g] using hg_cont.norm.tendsto.comp hxs_lim
        have hnn_ev : ∀ᶠ j in atTop,
            0 ≤ -‖∇ φδ (xs j)‖ ^ 2 * LinearMap.trace ℝ E (hessianOperator φδ (xs j)) /
              ((ps j : ℝ) - 2) - infinityLaplacian φδ (xs j) := by
          filter_upwards [hvisc_ev, hps_top.eventually (eventually_gt_atTop (2 : ℝ)),
            hgn_lim.eventually (Ioi_mem_nhds hgrad_pos)] with j hvisc hp2 hg_pos
          have hnonneg : 0 ≤ -pLaplaceDiv (ps j : ℝ) φδ (xs j) :=
            (mul_nonneg (pqFirstEigenvalue_nonneg m Ω _ _)
              (Real.rpow_nonneg (hnn j (xs j)) _)).trans hvisc
          rw [← neg_pLaplaceDiv_div_eq hp2 φδ (xs j) hg_pos]
          exact div_nonneg hnonneg
            (mul_pos (sub_pos.mpr hp2) (Real.rpow_pos_of_pos hg_pos ((ps j : ℝ) - 4))).le
        have h0 := ge_of_tendsto (tendsto_div_pLaplaceDiv hφδ_cd hxs_lim hps_top) hnn_ev
        rw [hφδ_inf] at h0; linarith
      by_contra hlt; push Not at hlt
      have hbad := hge_delta (infinityLaplacian φ x₀ / (4 * ‖∇ φ x₀‖ ^ 2))
        (div_pos (by linarith) (by positivity))
      have hsimp : -2 * (infinityLaplacian φ x₀ / (4 * ‖∇ φ x₀‖ ^ 2)) * ‖∇ φ x₀‖ ^ 2 =
          -infinityLaplacian φ x₀ / 2 := by field_simp [hgrad_pos.ne']; ring
      linarith
  · rw [sub_nonneg, ← hv_eq]
    rcases eq_or_lt_of_le hv0_nn with hv0 | _
    · rw [← hv0, Real.zero_rpow hell.ne', mul_zero]; exact norm_nonneg _
    · let φ1 : E → ℝ := fun y ↦ φ y + (-1 : ℝ) * ‖y - x₀‖ ^ 2
      obtain ⟨hφ1_cd, _, hφ1_g, _, _⟩ := quadPerturb_calculus hφ (-1)
      obtain ⟨N, xs, hxs_lim, hxs_mem, hvisc_ev⟩ := hpert 1 zero_lt_one
      obtain ⟨hg_cont, hhess_cont, htr_cont, _⟩ := contDiffAt_two_ops_continuousAt hφ1_cd
      have hgn_lim : Tendsto (fun j ↦ ‖∇ φ1 (xs j)‖) atTop (𝓝 ‖∇ φ x₀‖) := by
        simpa only [Function.comp_def, hφ1_g] using hg_cont.norm.tendsto.comp hxs_lim
      have hlhs_lim := tendsto_pqReaction_root hell hps_gt hps_top hquot hlam_lim us hnn hv_cont
        hunif hxs_lim (eventually_atTop.2 ⟨N, fun j hj ↦ subset_closure (hxs_mem j hj)⟩)
      set C : ℝ := |LinearMap.trace ℝ E (hessianOperator φ1 x₀)| + ‖hessianOperator φ1 x₀‖ + 2
      have hC_pos : 0 < C := by positivity
      refine le_of_forall_gt_imp_ge_of_dense fun M hM ↦ ?_
      have hM_pos : 0 < M := (norm_nonneg _).trans_lt hM
      have hrhs_lim : Tendsto (fun j ↦ (C * (ps j : ℝ)) ^ (1 / (ps j : ℝ)) *
          M ^ (((ps j : ℝ) - 2) / (ps j : ℝ))) atTop (𝓝 M) := by
        have hMexp1 : Tendsto (fun j ↦ 1 - 2 / (ps j : ℝ)) atTop (𝓝 1) := by
          simpa only [sub_zero] using
            (tendsto_const_nhds (x := (1 : ℝ))).sub
              ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hps_top)
        have hMexp : Tendsto (fun j ↦ ((ps j : ℝ) - 2) / (ps j : ℝ)) atTop (𝓝 1) := by
          refine hMexp1.congr' ?_
          filter_upwards [hps_top.eventually (eventually_gt_atTop (0 : ℝ))] with j hj
          rw [sub_div, div_self hj.ne']
        simpa only [Function.comp_def, Real.rpow_one, one_mul] using
          (tendsto_const_mul_rpow_one_div hC_pos hps_top).mul
            ((Real.continuousAt_const_rpow hM_pos.ne').tendsto.comp hMexp)
      refine le_of_tendsto_of_tendsto hlhs_lim hrhs_lim ?_
      filter_upwards [hvisc_ev, hps_top.eventually (eventually_gt_atTop (2 : ℝ)),
        hgn_lim.eventually (Iio_mem_nhds hM),
        (htr_cont.abs.tendsto.comp hxs_lim).eventually (Iio_mem_nhds (lt_add_one _)),
        (hhess_cont.norm.tendsto.comp hxs_lim).eventually (Iio_mem_nhds (lt_add_one _))] with
          j hvisc hp2 hgj htrj hHj
      set pj : ℝ := (ps j : ℝ)
      have hp_pos : 0 < pj := by linarith
      have hlam_nn_j : 0 ≤ pqFirstEigenvalue m Ω (ps j : ℝ≥0∞) (qs j) :=
        pqFirstEigenvalue_nonneg m Ω _ _
      have htrj' : |LinearMap.trace ℝ E (hessianOperator φ1 (xs j))| <
          |LinearMap.trace ℝ E (hessianOperator φ1 x₀)| + 1 := htrj
      have hHj' : ‖hessianOperator φ1 (xs j)‖ < ‖hessianOperator φ1 x₀‖ + 1 := hHj
      have hcoef : |LinearMap.trace ℝ E (hessianOperator φ1 (xs j))| +
          (pj - 2) * ‖hessianOperator φ1 (xs j)‖ ≤ C * pj := by
        have h1 : |LinearMap.trace ℝ E (hessianOperator φ1 (xs j))| ≤
            (|LinearMap.trace ℝ E (hessianOperator φ1 x₀)| + 1) * pj := by
          nlinarith [abs_nonneg (LinearMap.trace ℝ E (hessianOperator φ1 x₀))]
        have h2 : (pj - 2) * ‖hessianOperator φ1 (xs j)‖ ≤
            (‖hessianOperator φ1 x₀‖ + 1) * pj := by
          nlinarith [norm_nonneg (hessianOperator φ1 x₀), norm_nonneg (hessianOperator φ1 (xs j))]
        dsimp only [C]; linarith
      have hdiv_le : -pLaplaceDiv pj φ1 (xs j) ≤ (C * pj) * M ^ (pj - 2) :=
        (neg_le_abs _).trans ((abs_pLaplaceDiv_le hp2 φ1 (xs j)).trans
          (mul_le_mul hcoef (Real.rpow_le_rpow (norm_nonneg _) hgj.le (sub_pos.mpr hp2).le)
            (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg hC_pos.le hp_pos.le)))
      have hrpow := Real.rpow_le_rpow
        (mul_nonneg hlam_nn_j (Real.rpow_nonneg (hnn j (xs j)) _)) (hvisc.trans hdiv_le)
        (by positivity : 0 ≤ 1 / pj)
      rwa [Real.mul_rpow hlam_nn_j (Real.rpow_nonneg (hnn j (xs j)) _),
        ← Real.rpow_mul (hnn j (xs j)), mul_one_div,
        Real.mul_rpow (mul_nonneg hC_pos.le hp_pos.le) (Real.rpow_nonneg hM_pos.le _),
        ← Real.rpow_mul hM_pos.le, mul_one_div] at hrpow

/-- **Asymptotic viscosity PDE limit for nonnegative normalized `(p_k, q_k)`-eigenfunctions**:
for any bounded nonempty open set `Ω` in a nontrivial finite-dimensional real inner product space,
any limit ratio `0 < ell`, sequences `p_k → ∞` (`finrank ℝ E < p_k < ∞`) and `1 < q_k < ∞` with
`q_k / p_k → ell`, and nonnegative `L^{q_k}`-normalized `(p_k, q_k)`-eigenfunctions
`u_k ∈ W^{1,p_k}_0(Ω, m)`, there exist a strictly increasing subsequence `φ` and a continuous
function `v_ell : E → ℝ` such that:
1. `W1p0.morreyRep _ (u_{φ j}) → v_ell` uniformly on `closure Ω` and on all of `E`,
2. `v_ell = 0` outside `Ω` (in particular on `frontier Ω`),
3. `0 ≤ v_ell` everywhere, `sSup (v_ell '' Ω) = 1`, and `v_ell` is globally
   `λ_{1,∞}(Ω)`-Lipschitz,
4. `v_ell` is a viscosity subsolution and viscosity supersolution of
   `min { -Δ_∞ v_ell, ‖∇ v_ell‖ - λ_{1,∞}(Ω) v_ell ^ ell } = 0` in `Ω`. -/
theorem tendsto_pqEigenfunction_sublinearInfty [Nontrivial E] {Ω : Opens E}
    (hΩ_ne : (Ω : Set E).Nonempty) (hΩ_bdd : IsBounded (Ω : Set E))
    {ell : ℝ} (hell : 0 < ell)
    {ps : ℕ → ℝ≥0} [∀ k, Fact (1 ≤ (ps k : ℝ≥0∞))]
    (hps_gt : ∀ k, (finrank ℝ E : ℝ≥0) < ps k)
    (hps_top : Tendsto (fun k ↦ (ps k : ℝ)) atTop atTop)
    {qs : ℕ → ℝ≥0∞} (hqs1 : ∀ k, 1 < qs k) (hqs_top : ∀ k, qs k ≠ ∞)
    (hquot : Tendsto (fun k ↦ (qs k).toReal / (ps k : ℝ)) atTop (𝓝 ell))
    (us : ∀ k, W1p0 m Ω (ps k : ℝ≥0∞))
    (hnorm : ∀ k, eLpNorm (W1p.value (us k : W1p m Ω (ps k : ℝ≥0∞))) (qs k) (m.restrict Ω) = 1)
    (hnn : ∀ k x, 0 ≤ W1p0.morreyRep (hps_gt k) (us k) x)
    (heig : ∀ k, IsPQEigenfunction m Ω (ps k : ℝ≥0∞) (qs k) (us k)) :
    ∃ (φ : ℕ → ℕ) (v_ell : E → ℝ), StrictMono φ ∧
      Continuous v_ell ∧
      TendstoUniformlyOn (fun j ↦ W1p0.morreyRep (hps_gt (φ j)) (us (φ j))) v_ell
        atTop (closure (Ω : Set E)) ∧
      TendstoUniformly (fun j ↦ W1p0.morreyRep (hps_gt (φ j)) (us (φ j))) v_ell atTop ∧
      (∀ x ∉ (Ω : Set E), v_ell x = 0) ∧
      (∀ x : E, 0 ≤ v_ell x) ∧
      sSup (v_ell '' (Ω : Set E)) = 1 ∧
      LipschitzWith (Real.toNNReal (infinityFirstEigenvalue (Ω : Set E))) v_ell ∧
      (∀ x₀ ∈ (Ω : Set E), ∀ φ_test : E → ℝ, ContDiffAt ℝ 2 φ_test x₀ →
        TouchesFromAboveOn (Ω : Set E) v_ell φ_test x₀ →
        -infinityLaplacian φ_test x₀ ≤ 0 ∨
          ‖∇ φ_test x₀‖ - infinityFirstEigenvalue (Ω : Set E) * (φ_test x₀) ^ ell ≤ 0) ∧
      (∀ x₀ ∈ (Ω : Set E), ∀ φ_test : E → ℝ, ContDiffAt ℝ 2 φ_test x₀ →
        TouchesFromBelowOn (Ω : Set E) v_ell φ_test x₀ →
        0 ≤ -infinityLaplacian φ_test x₀ ∧
          0 ≤ ‖∇ φ_test x₀‖ - infinityFirstEigenvalue (Ω : Set E) * (φ_test x₀) ^ ell) := by
  have hqs_lim : Tendsto (fun k ↦ (qs k).toReal) atTop atTop := by
    refine (Filter.Tendsto.pos_mul_atTop hell hquot hps_top).congr' ?_
    filter_upwards [hps_top.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
    rw [div_mul_cancel₀ _ hk.ne']
  have hlam_lim : Tendsto (fun k ↦ pqFirstEigenvalue m Ω (ps k : ℝ≥0∞) (qs k) ^ (1 / (ps k : ℝ)))
      atTop (𝓝 (infinityFirstEigenvalue (Ω : Set E))) := by
    simpa only [ENNReal.coe_toReal] using
      tendsto_pqFirstEigenvalue_rpow_seq (m := m) hΩ_ne hΩ_bdd
        (ps := fun k ↦ (ps k : ℝ≥0∞)) (qs := qs) (fun _ ↦ ENNReal.coe_ne_top)
        (fun k ↦ (hqs1 k).le) hqs_top (by simpa only [ENNReal.coe_toReal] using hps_top) hqs_lim
  set p₀ : ℝ≥0 := (finrank ℝ E : ℝ≥0) + 1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((hps_top.eventually (eventually_ge_atTop (p₀ : ℝ))).and
      (hlam_lim.eventually (Iio_mem_nhds (lt_add_one (infinityFirstEigenvalue (Ω : Set E))))))
  let ps' : ℕ → ℝ≥0 := fun k ↦ ps (k + N₀)
  let qs' : ℕ → ℝ≥0∞ := fun k ↦ qs (k + N₀)
  let us' : ∀ k, W1p0 m Ω (ps' k : ℝ≥0∞) := fun k ↦ us (k + N₀)
  have hps'_ge : ∀ k, p₀ ≤ ps' k := fun k ↦ by
    exact_mod_cast (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).1
  have hM' : ∀ k, pqFirstEigenvalue m Ω (ps' k : ℝ≥0∞) (qs' k) ^ (1 / (ps' k : ℝ)) *
      (eLpNorm (W1p.value (us' k : W1p m Ω (ps' k : ℝ≥0∞))) (qs' k) (m.restrict Ω)).toReal ≤
      infinityFirstEigenvalue (Ω : Set E) + 1 := fun k ↦ by
    rw [hnorm (k + N₀), ENNReal.toReal_one, mul_one]
    exact (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2.le
  obtain ⟨φ', v_ell, hφ'_mono, hv_zero, hv_cont, hv_unif_cl, hv_unif, hv_lip⟩ :=
    pqEigenfunction_subseq_lipschitz_limit (m := m) hΩ_bdd (lt_add_one _) hps'_ge
      (hps_top.comp (tendsto_add_atTop_nat N₀)) (fun k ↦ hqs1 (k + N₀))
      (fun k ↦ hqs_top (k + N₀)) us'
      (fun k ↦ by simpa only [ENNReal.coe_toReal] using (heig (k + N₀)).isWeakPLaplaceSolOn) hM'
  let φ : ℕ → ℕ := fun j ↦ φ' j + N₀
  have hφ_mono : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hφ'_mono hab) N₀
  have hv_nn : ∀ x : E, 0 ≤ v_ell x := fun x ↦
    ge_of_tendsto' (hv_unif.tendsto_at x) (fun j ↦ hnn (φ j) x)
  rw [show Filter.liminf (fun k ↦
      pqFirstEigenvalue m Ω (ps' k : ℝ≥0∞) (qs' k) ^ (1 / (ps' k : ℝ)) *
        (eLpNorm (W1p.value (us' k : W1p m Ω (ps' k : ℝ≥0∞))) (qs' k) (m.restrict Ω)).toReal)
      atTop = infinityFirstEigenvalue (Ω : Set E) by
    simpa only [ps', qs', us', hnorm, ENNReal.toReal_one, mul_one, Function.comp_def] using
      (hlam_lim.comp (tendsto_add_atTop_nat N₀)).liminf_eq] at hv_lip
  have hv_sup : sSup (v_ell '' (Ω : Set E)) = 1 := by
    have habs := sSup_eq_one_of_tendstoUniformlyOn_norm_eq_one (m := m) hΩ_bdd hΩ_ne
      (qs := fun j ↦ qs (φ j)) (fun j ↦ (hqs1 (φ j)).le) (fun j ↦ hqs_top (φ j))
      (hqs_lim.comp hφ_mono.tendsto_atTop)
      (fun j ↦ (W1p0.continuous_morreyRep (hps_gt (φ j)) (us (φ j))).continuousOn)
      (fun j ↦ by
        rw [← eLpNorm_congr_ae (W1p0.value_ae_eq_morreyRep (hps_gt (φ j)) (us (φ j)))]
        exact hnorm (φ j))
      hv_unif_cl
    rwa [show (fun x ↦ |v_ell x|) = v_ell from funext fun x ↦ abs_of_nonneg (hv_nn x)] at habs
  refine ⟨φ, v_ell, hφ_mono, hv_cont, hv_unif_cl, hv_unif, hv_zero, hv_nn, hv_sup, hv_lip,
    fun x₀ _ φ_test hφt ht ↦ viscosity_subsol_of_tendsto_pqEigenfunction (m := m) (Ω := Ω) hell
      (infinityFirstEigenvalue_pos Ω.isOpen hΩ_ne hΩ_bdd).le (fun j ↦ hps_gt (φ j))
      (hps_top.comp hφ_mono.tendsto_atTop) (fun j ↦ hqs1 (φ j)) (fun j ↦ hqs_top (φ j))
      (hquot.comp hφ_mono.tendsto_atTop) (hlam_lim.comp hφ_mono.tendsto_atTop)
      (fun j ↦ us (φ j)) (fun j ↦ hnorm (φ j)) (fun j ↦ hnn (φ j)) (fun j ↦ heig (φ j))
      hv_cont hv_unif_cl hφt ht,
    fun x₀ _ φ_test hφt ht ↦ viscosity_supersol_of_tendsto_pqEigenfunction (m := m) (Ω := Ω) hell
      (fun j ↦ hps_gt (φ j)) (hps_top.comp hφ_mono.tendsto_atTop)
      (fun j ↦ hqs1 (φ j)) (fun j ↦ hqs_top (φ j))
      (hquot.comp hφ_mono.tendsto_atTop) (hlam_lim.comp hφ_mono.tendsto_atTop)
      (fun j ↦ us (φ j)) (fun j ↦ hnorm (φ j)) (fun j ↦ hnn (φ j)) (fun j ↦ heig (φ j))
      hv_cont hv_unif_cl hφt ht⟩

end ViscosityPassage

end OpsCalculus

end AsymptoticViscosityLimit

end TauCeti.PDE
