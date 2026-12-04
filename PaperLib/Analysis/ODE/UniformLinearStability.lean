module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Uniform Exponential Decay from Uniform Attractivity for Linear Time-Varying ODEs

Standard stability theory for homogeneous linear time-varying (LTV) ordinary differential
equations $\dot x(t) = M(t) x(t)$ on Euclidean space $\mathbb{R}^I$ with uniformly bounded
coefficients on $[t_0, +\infty)$ (cf. H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall,
2002, §4.5; M. Vidyasagar, *Nonlinear Systems Analysis*, 2nd ed., SIAM, 2002, §5.2):

1. **Forward uniqueness (`ODE.eq_zero_of_hasDerivWithinAt_bounded_linear`)**: any forward solution
   vanishing at $s \ge t_0$ vanishes identically on $[s, +\infty)$, via Grönwall uniqueness.
2. **Finite-horizon exponential growth (`ODE.norm_le_exp_of_hasDerivWithinAt_bounded_linear`)**:
   any forward solution satisfies $\|x(t)\| \le e^{M_{\mathrm{bnd}}(t - s)} \|x(s)\|$ for
   $t \ge s \ge t_0$, via the two-sided Grönwall estimate.
3. **Uniform attractivity implies uniform exponential stability
   (`ODE.exists_uniform_exp_decay_of_asymptotic_ltv`)**: for bounded LTV systems, uniform
   attractivity yields uniform exponential decay $\|x(t)\| \le m e^{-\alpha(t - s)} \|x(s)\|$
   by linearity rescaling, geometric halving across discrete steps of length $T_1 = \max(T, 1)$,
   and finite-horizon Grönwall interpolation.
4. **Concrete witnesses (`ODE.exists_uniform_exp_decay_diag_fin_two`,
   `ODE.exists_bounded_ltv_pointwise_attr_not_uniform`)**: a two-dimensional diagonal system with
   distinct decay rates $-1, -2$ satisfying all hypotheses of the main theorem, and a bounded
   one-dimensional LTV system $\dot x(t) = -(t + 1)^{-1} x(t)$ that is pointwise attractive on
   $[0, +\infty)$ yet fails both uniform attractivity and uniform exponential stability.

## Main declarations

- `ODE.eq_zero_of_hasDerivWithinAt_bounded_linear`
- `ODE.norm_le_exp_of_hasDerivWithinAt_bounded_linear`
- `ODE.exists_uniform_exp_decay_of_asymptotic_ltv`
- `ODE.exists_uniform_exp_decay_diag_fin_two`
- `ODE.exists_bounded_ltv_pointwise_attr_not_uniform`
-/

public section

open Filter Set
open scoped Topology

namespace ODE

private lemma toEuclideanLin_eq_toEuclideanCLM_apply
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanLin A v = Matrix.toEuclideanCLM (𝕜 := ℝ) A v :=
  (LinearMap.congr_fun (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin A) v).symm

private lemma norm_toEuclideanLin_le_of_bounded
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℝ} {t₀ M_bnd : ℝ}
    (hM_ub : ∀ τ ∈ Ici t₀, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M τ)‖ ≤ M_bnd)
    {τ : ℝ} (hτ : τ ∈ Ici t₀) (v : EuclideanSpace ℝ ι) :
    ‖Matrix.toEuclideanLin (M τ) v‖ ≤ M_bnd * ‖v‖ := by
  rw [toEuclideanLin_eq_toEuclideanCLM_apply]
  exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) (M τ)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hM_ub τ hτ) (norm_nonneg v))

/-- Forward uniqueness for bounded homogeneous linear time-varying ODEs: if $M(\tau)$ is
uniformly bounded on $[t_0, +\infty)$ and $x$ solves $\dot x(\tau) = M(\tau) x(\tau)$ on
$[s, +\infty)$ with $s \ge t_0$ and $x(s) = 0$, then $x(t) = 0$ for all $t \ge s$. -/
theorem eq_zero_of_hasDerivWithinAt_bounded_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℝ} {t₀ M_bnd s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t)
    (hM_ub : ∀ τ ∈ Ici t₀, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M τ)‖ ≤ M_bnd)
    {x : ℝ → EuclideanSpace ℝ ι}
    (hx : ∀ τ ∈ Ici s, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ)
    (hxs : x s = 0) :
    x t = 0 :=
  TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    (fun τ hτ ↦ (hx τ hτ.1).mono Icc_subset_Ici_self)
    (fun τ hτ ↦ norm_toEuclideanLin_le_of_bounded hM_ub (hs.trans hτ.1) (x τ))
    ⟨le_rfl, hst⟩ hxs t ⟨hst, le_rfl⟩

/-- Finite-horizon exponential growth bound for bounded homogeneous linear time-varying ODEs:
if $\|M(\tau)\| \le M_{\mathrm{bnd}}$ on $[t_0, +\infty)$ with $M_{\mathrm{bnd}} \ge 0$, then
any forward solution $x$ on $[s, +\infty)$ with $s \ge t_0$ satisfies
$\|x(t)\| \le e^{M_{\mathrm{bnd}}(t - s)} \|x(s)\|$ for all $t \ge s$. -/
theorem norm_le_exp_of_hasDerivWithinAt_bounded_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℝ} {t₀ M_bnd s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) (hMb : 0 ≤ M_bnd)
    (hM_ub : ∀ τ ∈ Ici t₀, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M τ)‖ ≤ M_bnd)
    {x : ℝ → EuclideanSpace ℝ ι}
    (hx : ∀ τ ∈ Ici s, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ) :
    ‖x t‖ ≤ Real.exp (M_bnd * (t - s)) * ‖x s‖ := by
  have hg := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
    (a := s) (b := t) (t₀ := s) (δ := ‖x s‖) (K := M_bnd) (ε := 0)
    ⟨le_rfl, hst⟩
    (fun τ hτ ↦ (hx τ hτ.1).mono Icc_subset_Ici_self)
    le_rfl
    (fun τ hτ ↦ by
      simpa only [add_zero] using norm_toEuclideanLin_le_of_bounded hM_ub (hs.trans hτ.1) (x τ))
    t ⟨hst, le_rfl⟩
  rcases hMb.eq_or_lt with rfl | hMb_pos
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hst), gronwallBound_K0, zero_mul, add_zero,
      Real.exp_zero, one_mul] using hg
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hst), gronwallBound_of_K_ne_0 hMb_pos.ne',
      zero_div, zero_mul, add_zero, mul_comm (‖x s‖)] using hg

private lemma ltv_norm_half_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℝ} {t₀ M_bnd δ₀ T T₁ : ℝ}
    (hM_ub : ∀ τ ∈ Ici t₀, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M τ)‖ ≤ M_bnd)
    (hδ₀ : 0 < δ₀) (hT_le : T ≤ T₁) (hT₁_pos : 0 < T₁)
    (hAttrT : ∀ s ≥ t₀, ∀ x : ℝ → EuclideanSpace ℝ ι,
      (∀ τ ∈ Ici s, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ) →
      ‖x s‖ < δ₀ → ∀ t ≥ s + T, ‖x t‖ < δ₀ / 4)
    {r : ℝ} (hr : t₀ ≤ r) {x : ℝ → EuclideanSpace ℝ ι}
    (hx : ∀ τ ∈ Ici r, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici r) τ) :
    ‖x (r + T₁)‖ ≤ (1 / 2 : ℝ) * ‖x r‖ := by
  by_cases hxr : x r = 0
  · have hzero := eq_zero_of_hasDerivWithinAt_bounded_linear
      hr (by linarith : r ≤ r + T₁) hM_ub hx hxr
    rw [hzero, norm_zero]
    exact mul_nonneg (by norm_num) (norm_nonneg _)
  · have hxr_pos : 0 < ‖x r‖ := norm_pos_iff.mpr hxr
    let c : ℝ := (δ₀ / 2) / ‖x r‖
    have hc_pos : 0 < c := by positivity
    let y : ℝ → EuclideanSpace ℝ ι := fun τ ↦ c • x τ
    have hy_sol : ∀ τ ∈ Ici r,
        HasDerivWithinAt y (Matrix.toEuclideanLin (M τ) (y τ)) (Ici r) τ := by
      intro τ hτ
      have hd := (hx τ hτ).const_smul c
      rwa [← LinearMap.map_smul (Matrix.toEuclideanLin (M τ)) c (x τ)] at hd
    have hy_norm : ∀ τ : ℝ, ‖y τ‖ = c * ‖x τ‖ := fun τ ↦ by
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    have hyr : ‖y r‖ < δ₀ := by
      rw [hy_norm r]
      simp only [c, div_mul_cancel₀ _ hxr_pos.ne']
      exact half_lt_self hδ₀
    have hy_end : ‖y (r + T₁)‖ < δ₀ / 4 :=
      hAttrT r hr y hy_sol hyr (r + T₁) (by linarith)
    rw [hy_norm (r + T₁)] at hy_end
    have hmul : c * ‖x (r + T₁)‖ < c * ((1 / 2 : ℝ) * ‖x r‖) := by
      have hcr : c * ((1 / 2 : ℝ) * ‖x r‖) = δ₀ / 4 := by
        simp only [c]
        field_simp
        ring
      linarith
    exact (lt_of_mul_lt_mul_left hmul hc_pos.le).le

private lemma ltv_norm_iterate_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℝ} {t₀ M_bnd δ₀ T T₁ : ℝ}
    (hM_ub : ∀ τ ∈ Ici t₀, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M τ)‖ ≤ M_bnd)
    (hδ₀ : 0 < δ₀) (hT_le : T ≤ T₁) (hT₁_pos : 0 < T₁)
    (hAttrT : ∀ s ≥ t₀, ∀ x : ℝ → EuclideanSpace ℝ ι,
      (∀ τ ∈ Ici s, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ) →
      ‖x s‖ < δ₀ → ∀ t ≥ s + T, ‖x t‖ < δ₀ / 4)
    {s : ℝ} (hs : t₀ ≤ s) {x : ℝ → EuclideanSpace ℝ ι}
    (hx : ∀ τ ∈ Ici s, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ) :
    ∀ k : ℕ, ‖x (s + (k : ℝ) * T₁)‖ ≤ (1 / 2 : ℝ) ^ k * ‖x s‖ := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      let r : ℝ := s + (k : ℝ) * T₁
      have hsr : s ≤ r := by
        have hk : (0 : ℝ) ≤ (k : ℝ) * T₁ := mul_nonneg (Nat.cast_nonneg k) hT₁_pos.le
        linarith
      have hx_r : ∀ τ ∈ Ici r,
          HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici r) τ :=
        fun τ hτ ↦ (hx τ (hsr.trans hτ)).mono (Ici_subset_Ici.mpr hsr)
      have hhalf := ltv_norm_half_step hM_ub hδ₀ hT_le hT₁_pos hAttrT (hs.trans hsr) hx_r
      have heq : s + ((k + 1 : ℕ) : ℝ) * T₁ = r + T₁ := by
        simp only [r, Nat.cast_add, Nat.cast_one]
        ring
      rw [heq]
      calc ‖x (r + T₁)‖
          ≤ (1 / 2 : ℝ) * ‖x r‖ := hhalf
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖x s‖) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) * ‖x s‖ := by
            rw [pow_succ']
            ring

/-- **Uniform exponential stability from uniform attractivity for bounded LTV systems.**
If $M(\tau)$ is uniformly bounded in Euclidean operator norm on $[t_0, +\infty)$ and the system
$\dot x(\tau) = M(\tau) x(\tau)$ is uniformly attractive on $[t_0, +\infty)$, then there exist
uniform constants $m > 0$ and $\alpha > 0$ such that every forward solution $x$ on $[s, +\infty)$
with $s \ge t_0$ satisfies $\|x(t)\| \le m e^{-\alpha(t - s)} \|x(s)\|$ for all $t \ge s$. -/
theorem exists_uniform_exp_decay_of_asymptotic_ltv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℝ} {t₀ M_bnd : ℝ} (hMb : 0 ≤ M_bnd)
    (hM_ub : ∀ τ ∈ Ici t₀, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M τ)‖ ≤ M_bnd)
    (hAttr : ∃ δ₀ > 0, ∀ η > 0, ∃ T ≥ 0, ∀ s ≥ t₀, ∀ x : ℝ → EuclideanSpace ℝ ι,
      (∀ τ ∈ Ici s, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ) →
      ‖x s‖ < δ₀ → ∀ t ≥ s + T, ‖x t‖ < η) :
    ∃ m α : ℝ, 0 < m ∧ 0 < α ∧ ∀ s ≥ t₀, ∀ x : ℝ → EuclideanSpace ℝ ι,
      (∀ τ ∈ Ici s, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ) →
      ∀ t ≥ s, ‖x t‖ ≤ m * Real.exp (-α * (t - s)) * ‖x s‖ := by
  obtain ⟨δ₀, hδ₀, hAttr'⟩ := hAttr
  obtain ⟨T, _, hAttrT⟩ := hAttr' (δ₀ / 4) (by positivity)
  let T₁ : ℝ := max T 1
  have hT_le : T ≤ T₁ := le_max_left T 1
  have hT₁_ge_one : 1 ≤ T₁ := le_max_right T 1
  have hT₁_pos : 0 < T₁ := by linarith
  let m : ℝ := 2 * Real.exp (M_bnd * T₁)
  let α : ℝ := Real.log 2 / T₁
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨m, α, by positivity, div_pos hlog2_pos hT₁_pos, fun s hs x hx t hts ↦ ?_⟩
  let k : ℕ := Nat.floor ((t - s) / T₁)
  have hdiv_nonneg : 0 ≤ (t - s) / T₁ := div_nonneg (sub_nonneg.mpr hts) hT₁_pos.le
  have hk_le : (k : ℝ) * T₁ ≤ t - s := (le_div_iff₀ hT₁_pos).mp (Nat.floor_le hdiv_nonneg)
  have hlt_k1 : t - s < ((k : ℝ) + 1) * T₁ :=
    (div_lt_iff₀ hT₁_pos).mp (Nat.lt_floor_add_one ((t - s) / T₁))
  let r : ℝ := s + (k : ℝ) * T₁
  have hsr : s ≤ r := by
    have hk : (0 : ℝ) ≤ (k : ℝ) * T₁ := mul_nonneg (Nat.cast_nonneg k) hT₁_pos.le
    linarith
  have hrt : r ≤ t := by dsimp [r]; linarith
  have hdiff_le : t - r ≤ T₁ := by dsimp [r]; linarith
  have hx_r : ∀ τ ∈ Ici r,
      HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici r) τ :=
    fun τ hτ ↦ (hx τ (hsr.trans hτ)).mono (Ici_subset_Ici.mpr hsr)
  have hgrow := norm_le_exp_of_hasDerivWithinAt_bounded_linear
    (hs.trans hsr) hrt hMb hM_ub hx_r
  have hexp_grow : Real.exp (M_bnd * (t - r)) ≤ Real.exp (M_bnd * T₁) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdiff_le hMb)
  have hiter := ltv_norm_iterate_step hM_ub hδ₀ hT_le hT₁_pos hAttrT hs hx k
  have hhalf_pow : (1 / 2 : ℝ) ^ k = 2 * Real.exp (-Real.log 2 * ((k : ℝ) + 1)) := by
    have hhalf_eq : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log two_pos, one_div]
    calc (1 / 2 : ℝ) ^ k
        = 2 * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ']; ring
      _ = 2 * (Real.exp (-Real.log 2)) ^ (k + 1) := by rw [hhalf_eq]
      _ = 2 * Real.exp (((k + 1 : ℕ) : ℝ) * (-Real.log 2)) := by rw [← Real.exp_nat_mul]
      _ = 2 * Real.exp (-Real.log 2 * ((k : ℝ) + 1)) := by
          congr 2; push_cast; ring
  have hexp_decay : Real.exp (-Real.log 2 * ((k : ℝ) + 1)) ≤ Real.exp (-α * (t - s)) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul : α * (t - s) ≤ Real.log 2 * ((k : ℝ) + 1) := by
      have hdiv_le : (t - s) / T₁ ≤ (k : ℝ) + 1 := (div_le_iff₀ hT₁_pos).mpr hlt_k1.le
      calc α * (t - s) = Real.log 2 * ((t - s) / T₁) := by dsimp [α]; ring
        _ ≤ Real.log 2 * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left hdiv_le hlog2_pos.le
    linarith
  calc ‖x t‖
      ≤ Real.exp (M_bnd * (t - r)) * ‖x r‖ := hgrow
    _ ≤ Real.exp (M_bnd * T₁) * ((1 / 2 : ℝ) ^ k * ‖x s‖) :=
        mul_le_mul hexp_grow hiter (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (M_bnd * T₁) * (2 * Real.exp (-Real.log 2 * ((k : ℝ) + 1)) * ‖x s‖) := by
        rw [hhalf_pow]
    _ ≤ Real.exp (M_bnd * T₁) * (2 * Real.exp (-α * (t - s)) * ‖x s‖) := by
        gcongr
    _ = m * Real.exp (-α * (t - s)) * ‖x s‖ := by dsimp [m]; ring

private lemma norm_toEuclideanCLM_diagonal_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ i, |d i| ≤ C) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have happly : (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) v) i = d i * v i := by
    rw [← toEuclideanLin_eq_toEuclideanCLM_apply]
    simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  simp only [Real.norm_eq_abs, sq_abs, happly, mul_pow]
  have hsq : d i ^ 2 ≤ C ^ 2 := by
    calc d i ^ 2 = |d i| ^ 2 := (sq_abs _).symm
      _ ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

private lemma coord_eq_exp_mul_of_diag_ode {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) {s t : ℝ} (hst : s ≤ t) {x : ℝ → EuclideanSpace ℝ ι}
    (hx : ∀ τ ∈ Ici s,
      HasDerivWithinAt x (Matrix.toEuclideanLin (Matrix.diagonal d) (x τ)) (Ici s) τ)
    (i : ι) :
    x t i = Real.exp (d i * (t - s)) * x s i := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  · let g : ℝ → ℝ := fun τ ↦ Real.exp (-d i * τ) * x τ i
    have hg_deriv_Ici : ∀ τ ∈ Ici s, HasDerivWithinAt g 0 (Ici s) τ := fun τ hτ ↦ by
      let proj : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
      have hx_i : HasDerivWithinAt (fun r ↦ x r i) (d i * x τ i) (Ici s) τ := by
        have hp := proj.hasFDerivAt.comp_hasDerivWithinAt τ (hx τ hτ)
        refine hp.congr_deriv ?_
        simp [proj, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
      have hexp : HasDerivWithinAt (fun r ↦ Real.exp (-d i * r))
          (-d i * Real.exp (-d i * τ)) (Ici s) τ := by
        have hcomp := (Real.hasDerivAt_exp (-d i * τ)).scomp τ
          ((hasDerivAt_id τ).const_mul (-d i))
        refine hcomp.hasDerivWithinAt.congr_deriv ?_
        simp [mul_comm]
      refine (hexp.mul hx_i).congr_deriv ?_
      ring
    have hg_cont : ContinuousOn g (Icc s t) :=
      fun τ hτ ↦ (hg_deriv_Ici τ hτ.1).continuousWithinAt.mono Icc_subset_Ici_self
    have hg_deriv_Ioo : ∀ τ ∈ Ioo s t, HasDerivAt g 0 τ := fun τ hτ ↦
      (hg_deriv_Ici τ hτ.1.le).hasDerivAt
        (mem_of_superset (Ioi_mem_nhds hτ.1) Ioi_subset_Ici_self)
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt hg_cont hg_deriv_Ioo
    have hg_eq : g t = g s := sub_eq_zero.mp
      ((div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))
    have hmul := congrArg (Real.exp (d i * t) * ·) hg_eq
    dsimp only [g] at hmul
    rw [← mul_assoc, ← Real.exp_add, show d i * t + -d i * t = 0 by ring, Real.exp_zero, one_mul,
      ← mul_assoc, ← Real.exp_add, show d i * t + -d i * s = d i * (t - s) by ring] at hmul
    exact hmul

/-- **Nontrivial `Fin 2` diagonal witness** (standard Lean axioms): the constant diagonal system
$\dot x(t) = \mathrm{diag}(-1, -2) x(t)$ on $[0, +\infty)$ satisfies the uniform operator bound
$\|M(\tau)\| \le 2$ and uniform attractivity, and therefore satisfies uniform exponential
stability by `ODE.exists_uniform_exp_decay_of_asymptotic_ltv`. -/
theorem exists_uniform_exp_decay_diag_fin_two :
    let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![-1, -2]
    (∀ τ ∈ Ici (0 : ℝ), ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M τ)‖ ≤ 2) ∧
    (∃ δ₀ > 0, ∀ η > 0, ∃ T ≥ 0, ∀ s ≥ (0 : ℝ), ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ τ ∈ Ici s, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ) →
      ‖x s‖ < δ₀ → ∀ t ≥ s + T, ‖x t‖ < η) ∧
    (∃ m α : ℝ, 0 < m ∧ 0 < α ∧ ∀ s ≥ (0 : ℝ), ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ τ ∈ Ici s, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ) →
      ∀ t ≥ s, ‖x t‖ ≤ m * Real.exp (-α * (t - s)) * ‖x s‖) := by
  intro M
  have hM_ub : ∀ τ ∈ Ici (0 : ℝ), ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M τ)‖ ≤ 2 := fun _ _ ↦
    norm_toEuclideanCLM_diagonal_le ![-1, -2] (by norm_num) fun i ↦ by
      fin_cases i <;> norm_num
  have hAttr : ∃ δ₀ > 0, ∀ η > 0, ∃ T ≥ 0, ∀ s ≥ (0 : ℝ), ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ τ ∈ Ici s, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ) →
      ‖x s‖ < δ₀ → ∀ t ≥ s + T, ‖x t‖ < η := by
    refine ⟨1, one_pos, fun η hη ↦ ⟨max 0 (Real.log (1 / η) + 1), le_max_left _ _, ?_⟩⟩
    intro s _ x hx hxs t ht
    have hts : s ≤ t := by linarith [le_max_left (0 : ℝ) (Real.log (1 / η) + 1)]
    have h0 := coord_eq_exp_mul_of_diag_ode ![-1, -2] hts hx 0
    have h1 := coord_eq_exp_mul_of_diag_ode ![-1, -2] hts hx 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    have hnorm_sq : ‖x t‖ ^ 2 ≤ (Real.exp (-(t - s)) * ‖x s‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, h0, h1, neg_mul, one_mul]
      calc (Real.exp (-(t - s)) * x s 0) ^ 2 + (Real.exp (-(2 * (t - s))) * x s 1) ^ 2
          = (Real.exp (-(t - s))) ^ 2 * x s 0 ^ 2 +
              (Real.exp (-(2 * (t - s)))) ^ 2 * x s 1 ^ 2 := by ring
        _ ≤ (Real.exp (-(t - s))) ^ 2 * x s 0 ^ 2 +
              (Real.exp (-(t - s))) ^ 2 * x s 1 ^ 2 := by
            gcongr
            linarith [sub_nonneg.mpr hts]
        _ = Real.exp (-(t - s)) ^ 2 * (x s 0 ^ 2 + x s 1 ^ 2) := by ring
    have hnorm_le : ‖x t‖ ≤ Real.exp (-(t - s)) * ‖x s‖ :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq
    have hlog_lt : Real.log (1 / η) < t - s := by
      have h1' : Real.log (1 / η) + 1 ≤ t - s := by
        linarith [le_max_right (0 : ℝ) (Real.log (1 / η) + 1)]
      linarith
    have hexp_lt : Real.exp (-(t - s)) < η := by
      rw [← Real.exp_log hη, Real.exp_lt_exp]
      have hneg_log : Real.log η = -Real.log (1 / η) := by
        rw [one_div, Real.log_inv, neg_neg]
      linarith
    calc ‖x t‖
        ≤ Real.exp (-(t - s)) * ‖x s‖ := hnorm_le
      _ ≤ Real.exp (-(t - s)) * 1 := mul_le_mul_of_nonneg_left hxs.le (Real.exp_pos _).le
      _ = Real.exp (-(t - s)) := mul_one _
      _ < η := hexp_lt
  exact ⟨hM_ub, hAttr, exists_uniform_exp_decay_of_asymptotic_ltv (by norm_num) hM_ub hAttr⟩

/-- **Sharpness of uniform attractivity** (standard Lean axioms): on $\mathbb{R}^1$, the bounded
LTV system $\dot x(t) = -(t + 1)^{-1} x(t)$ satisfies $\|M(\tau)\| \le 1$ on $[0, +\infty)$ and
every forward solution decays to $0$ as $t \to +\infty$, yet both uniform attractivity and
uniform exponential stability fail. -/
theorem exists_bounded_ltv_pointwise_attr_not_uniform :
    let M : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun τ ↦ Matrix.diagonal (fun _ ↦ -(τ + 1)⁻¹)
    (∀ τ ∈ Ici (0 : ℝ), ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M τ)‖ ≤ 1) ∧
    (∀ s ≥ (0 : ℝ), ∀ x : ℝ → EuclideanSpace ℝ (Fin 1),
      (∀ τ ∈ Ici s, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ) →
      Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0)) ∧
    ¬ (∃ δ₀ > 0, ∀ η > 0, ∃ T ≥ 0, ∀ s ≥ (0 : ℝ), ∀ x : ℝ → EuclideanSpace ℝ (Fin 1),
      (∀ τ ∈ Ici s, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ) →
      ‖x s‖ < δ₀ → ∀ t ≥ s + T, ‖x t‖ < η) ∧
    ¬ (∃ m α : ℝ, 0 < m ∧ 0 < α ∧ ∀ s ≥ (0 : ℝ), ∀ x : ℝ → EuclideanSpace ℝ (Fin 1),
      (∀ τ ∈ Ici s, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ) →
      ∀ t ≥ s, ‖x t‖ ≤ m * Real.exp (-α * (t - s)) * ‖x s‖) := by
  intro M
  have hM_ub : ∀ τ ∈ Ici (0 : ℝ), ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M τ)‖ ≤ 1 := fun τ hτ ↦
    norm_toEuclideanCLM_diagonal_le (fun _ ↦ -(τ + 1)⁻¹) zero_le_one fun _ ↦ by
      have hτ1 : 1 ≤ τ + 1 := by linarith [show (0 : ℝ) ≤ τ from hτ]
      rw [abs_neg, abs_inv, abs_of_pos (by linarith : 0 < τ + 1)]
      exact inv_le_one_of_one_le₀ hτ1
  have hsol_formula : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ x : ℝ → EuclideanSpace ℝ (Fin 1),
      (∀ τ ∈ Ici s, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ) →
      x t 0 = ((s + 1) / (t + 1)) * x s 0 := by
    intro s t hs hst x hx
    rcases eq_or_lt_of_le hst with rfl | hlt
    · rw [div_self (by linarith), one_mul]
    · let g : ℝ → ℝ := fun τ ↦ (τ + 1) * x τ 0
      have hg_deriv_Ici : ∀ τ ∈ Ici s, HasDerivWithinAt g 0 (Ici s) τ := fun τ hτ ↦ by
        have hτ1 : τ + 1 ≠ 0 := by linarith [show s ≤ τ from hτ]
        let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
        have hx0 : HasDerivWithinAt (fun r ↦ x r 0) (-(τ + 1)⁻¹ * x τ 0) (Ici s) τ := by
          have hp := proj.hasFDerivAt.comp_hasDerivWithinAt τ (hx τ hτ)
          refine hp.congr_deriv ?_
          simp [proj, M, Matrix.toLpLin_apply]
        have hlin : HasDerivWithinAt (fun r : ℝ ↦ r + 1) 1 (Ici s) τ :=
          ((hasDerivAt_id τ).add_const 1).hasDerivWithinAt
        refine (hlin.mul hx0).congr_deriv ?_
        field_simp
        ring
      have hg_cont : ContinuousOn g (Icc s t) :=
        fun τ hτ ↦ (hg_deriv_Ici τ hτ.1).continuousWithinAt.mono Icc_subset_Ici_self
      have hg_deriv_Ioo : ∀ τ ∈ Ioo s t, HasDerivAt g 0 τ := fun τ hτ ↦
        (hg_deriv_Ici τ hτ.1.le).hasDerivAt
          (mem_of_superset (Ioi_mem_nhds hτ.1) Ioi_subset_Ici_self)
      obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt hg_cont hg_deriv_Ioo
      have hg_eq : (t + 1) * x t 0 = (s + 1) * x s 0 :=
        sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))
      have ht1 : t + 1 ≠ 0 := by linarith
      have hdiv : x t 0 = ((s + 1) * x s 0) / (t + 1) :=
        (eq_div_iff_mul_eq ht1).mpr (by linarith)
      rw [hdiv, div_mul_eq_mul_div]
  have hPointwise : ∀ s ≥ (0 : ℝ), ∀ x : ℝ → EuclideanSpace ℝ (Fin 1),
      (∀ τ ∈ Ici s, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ) →
      Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0) := by
    intro s hs x hx
    have hnorm_eq : ∀ᶠ t in atTop, ‖x t‖ = ((s + 1) * |x s 0|) * (t + 1)⁻¹ := by
      filter_upwards [eventually_ge_atTop s] with t ht
      have ht1 : 0 < t + 1 := by linarith
      have hs1 : 0 < s + 1 := by linarith
      have hnorm : ‖x t‖ = |x t 0| := by
        rw [EuclideanSpace.norm_eq]
        simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
      rw [hnorm, hsol_formula hs ht x hx, abs_mul, abs_div, abs_of_pos hs1, abs_of_pos ht1]
      ring
    have htend : Tendsto (fun t : ℝ ↦ ((s + 1) * |x s 0|) * (t + 1)⁻¹) atTop (𝓝 0) := by
      have hinv : Tendsto (fun t : ℝ ↦ (t + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
      simpa only [mul_zero] using tendsto_const_nhds.mul hinv
    exact htend.congr' (hnorm_eq.mono fun _ h ↦ h.symm)
  let e₀ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀]
  have hsol_e₀ : ∀ τ ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun r : ℝ ↦ (r + 1)⁻¹ • e₀)
        (Matrix.toEuclideanLin (M τ) ((τ + 1)⁻¹ • e₀)) (Ici 0) τ := by
    intro τ hτ
    have hτ1 : τ + 1 ≠ 0 := by linarith [show (0 : ℝ) ≤ τ from hτ]
    have hlin : HasDerivAt (fun r : ℝ ↦ r + 1) 1 τ := (hasDerivAt_id τ).add_const 1
    have hinv : HasDerivAt (fun r : ℝ ↦ (r + 1)⁻¹) (-(τ + 1)⁻¹ ^ 2) τ :=
      (hlin.inv hτ1).congr_deriv (by rw [neg_div, one_div, inv_pow])
    refine (hinv.smul_const e₀).hasDerivWithinAt.congr_deriv ?_
    ext i
    fin_cases i
    simp [e₀, M, Matrix.toLpLin_apply]
    field_simp [hτ1]
  have hNotExp : ¬ (∃ m α : ℝ, 0 < m ∧ 0 < α ∧ ∀ s ≥ (0 : ℝ),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 1),
      (∀ τ ∈ Ici s, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ) →
      ∀ t ≥ s, ‖x t‖ ≤ m * Real.exp (-α * (t - s)) * ‖x s‖) := by
    rintro ⟨m, α, hm, hα, hexp⟩
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun τ ↦ (τ + 1)⁻¹ • e₀
    let t : ℝ := max 1 (4 * m / α ^ 2 + 1)
    have ht1 : 1 ≤ t := le_max_left _ _
    have hbound := hexp 0 le_rfl x hsol_e₀ t (by linarith)
    have hx0 : ‖x 0‖ = 1 := by
      rw [norm_smul, he₀_norm, mul_one]
      simp
    have hxt : ‖x t‖ = (t + 1)⁻¹ := by
      have ht_pos : 0 < t + 1 := by linarith
      rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hx0, hxt, mul_one, sub_zero, neg_mul, Real.exp_neg] at hbound
    have hexp_ub : Real.exp (α * t) ≤ m * (t + 1) := by
      have ht_ne : t + 1 ≠ 0 := by linarith
      calc Real.exp (α * t)
          = Real.exp (α * t) * ((t + 1)⁻¹ * (t + 1)) := by field_simp [ht_ne]
        _ ≤ Real.exp (α * t) * ((m * (Real.exp (α * t))⁻¹) * (t + 1)) := by
            gcongr
        _ = m * (t + 1) := by field_simp [(Real.exp_pos (α * t)).ne']
    have hpow : (α * t) ^ 2 / 2 ≤ Real.exp (α * t) := by
      simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (α * t) (by positivity) 2
    have hquad : α ^ 2 * t ^ 2 ≤ 4 * m * t := by nlinarith
    have hlin : α ^ 2 * t ≤ 4 * m :=
      le_of_mul_le_mul_right (by nlinarith) (by linarith : 0 < t)
    have hgt : 4 * m / α ^ 2 < t := by
      have : 4 * m / α ^ 2 + 1 ≤ t := le_max_right _ _
      linarith
    have hcontra : 4 * m < α ^ 2 * t := (div_lt_iff₀' (sq_pos_of_pos hα)).mp hgt
    linarith
  have hNotAttr : ¬ (∃ δ₀ > 0, ∀ η > 0, ∃ T ≥ 0, ∀ s ≥ (0 : ℝ),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 1),
      (∀ τ ∈ Ici s, HasDerivWithinAt x (Matrix.toEuclideanLin (M τ) (x τ)) (Ici s) τ) →
      ‖x s‖ < δ₀ → ∀ t ≥ s + T, ‖x t‖ < η) :=
    fun hAttr ↦ hNotExp (exists_uniform_exp_decay_of_asymptotic_ltv zero_le_one hM_ub hAttr)
  exact ⟨hM_ub, hPointwise, hNotAttr, hNotExp⟩

end ODE
