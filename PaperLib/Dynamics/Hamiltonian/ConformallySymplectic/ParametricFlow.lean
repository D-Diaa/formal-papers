module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.Calculus.ContinuousMap.Local
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Parametric Smooth Nonautonomous Flows and Variational Equations

This module develops global existence, uniqueness, cocycle and time-shift laws, joint $C^{n+1}$ and
$C^\infty$ smoothness, spatial, parameter, and initial-time variational equations, and global
$C^1$-diffeomorphism properties for parameter-dependent nonautonomous ordinary differential
equations
$$
  \frac{d\gamma}{dt}(t) = F_p\bigl(t, \gamma(t)\bigr), \qquad \gamma(t_0) = x_0
$$
on real Banach spaces $E$ with continuous time-dependent spatial Lipschitz bounds
$\|F_p(t, x) - F_p(t, y)\| \le K_p(t)\,\|x - y\|$.

Unlike autonomous suspension approaches requiring a time-uniform global Lipschitz constant on
$\mathbb{R} \times E$, global existence is constructed by gluing iterated Picard contractions across
expanding compact intervals $[t_0 - (R + 1), t_0 + (R + 1)]$, and joint $C^{n+1}$ regularity of
$(p, t_0, t, x_0) \mapsto \Phi_p(t_0, x_0, t)$ on $U \times \mathbb{R} \times \mathbb{R} \times E$
is proved directly via the Banach-space implicit function theorem applied to the rescaled unit-time
Picard residual on $C([0, 1], E)$ with invertible linear Volterra Fréchet derivative
$\mathrm{id} - \mathcal{V}_A$.

## Main definitions

- `PaperLib.Dynamics.nonautFlow`: global evolution operator $\Phi_p(t_0, x_0, t)$ of
  $x' = F_p(t, x)$ with initial value $\gamma(t_0) = x_0$, together with
  `PaperLib.Dynamics.nonautFlow_def`, `PaperLib.Dynamics.nonautFlow_self`,
  `PaperLib.Dynamics.fderiv_nonautFlow_init_self`, and
  `PaperLib.Dynamics.fderiv_nonautFlow_param_self`.

## Main results

- `PaperLib.Dynamics.eq_of_hasDerivAt_nonaut`, `PaperLib.Dynamics.existsUnique_hasDerivAt_nonaut`,
  `PaperLib.Dynamics.hasDerivAt_nonautFlow`, `PaperLib.Dynamics.continuous_nonautFlow_time`,
  `PaperLib.Dynamics.eq_nonautFlow`, `PaperLib.Dynamics.nonautFlow_eq_integral`,
  `PaperLib.Dynamics.nonautFlow_trans`, `PaperLib.Dynamics.leftInverse_nonautFlow`,
  `PaperLib.Dynamics.rightInverse_nonautFlow`, `PaperLib.Dynamics.bijective_nonautFlow`,
  `PaperLib.Dynamics.nonautFlow_shift`: global existence and uniqueness, the Duhamel–Picard
  integral equation, two-time cocycle and inversion laws, and reduction to anchored initial time
  $0$ via time translation.
- `PaperLib.Dynamics.contDiffOn_nonautFlow`, `PaperLib.Dynamics.contDiffOn_infty_nonautFlow`,
  `PaperLib.Dynamics.contDiff_nonautFlow_of_mem`,
  `PaperLib.Dynamics.contDiff_nonautFlow_init_of_mem`, `PaperLib.Dynamics.contDiff_nonautFlow`,
  `PaperLib.Dynamics.contDiff_nonautFlow_init`, `PaperLib.Dynamics.contDiff_one_nonautFlow_init`,
  `PaperLib.Dynamics.contDiff_one_nonautFlow_init_of_mem`: joint $C^{n+1}$ and $C^\infty$
  smoothness of the four-variable evolution map $(p, t_0, t, x_0) \mapsto \Phi_p(t_0, x_0, t)$ and
  fixed-parameter specializations.
- `PaperLib.Dynamics.fderiv_nonautFlow_init_eq_integral`,
  `PaperLib.Dynamics.hasDerivAt_fderiv_nonautFlow_init`,
  `PaperLib.Dynamics.hasDerivAt_fderiv_nonautFlow_init_apply`,
  `PaperLib.Dynamics.hasDerivAt_fderiv_nonautFlow_init_apply_of_contDiff`,
  `PaperLib.Dynamics.fderiv_nonautFlow_param_eq_integral`,
  `PaperLib.Dynamics.hasDerivAt_fderiv_nonautFlow_param`,
  `PaperLib.Dynamics.hasDerivAt_fderiv_nonautFlow_param_apply`,
  `PaperLib.Dynamics.hasDerivAt_nonautFlow_initTime`, `PaperLib.Dynamics.deriv_nonautFlow_initTime`,
  `PaperLib.Dynamics.fderiv_nonautFlow_comp_inv`, `PaperLib.Dynamics.fderiv_nonautFlow_inv_comp`,
  `PaperLib.Dynamics.isInvertible_fderiv_nonautFlow_init`: spatial, parameter, and initial-time
  variational equations and global $C^1$-diffeomorphism invertibility of the evolution map
  $x_0 \mapsto \Phi_p(a, x_0, b)$.
- `PaperLib.Dynamics.nonautFlow_const_smul`, `PaperLib.Dynamics.nonautFlow_const_mul`,
  `PaperLib.Dynamics.deriv_nonautFlow_const_mul_param`,
  `PaperLib.Dynamics.nonautFlow_linear_time_smul`: concrete non-vacuity benchmarks with
  closed-form flows and unbounded-in-time Lipschitz rates.

## References

- C. Chicone, *Ordinary Differential Equations with Applications*, 2nd ed., Texts in Applied
  Mathematics 34, Springer, New York, 2006. doi:10.1007/0-387-35794-7.
- J. H. Hubbard and B. H. West, *Differential Equations: A Dynamical Systems Approach*, Texts in
  Applied Mathematics 5, Springer, New York, 1991. doi:10.1007/978-1-4612-0937-9.
- L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed., Texts in Applied Mathematics
  7, Springer, New York, 2001. doi:10.1007/978-1-4613-0003-8.
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, New York, 1989. doi:10.1007/978-1-4757-2063-1.
-/

public section

open Filter Function MeasureTheory Set intervalIntegral
open scoped ContDiff Interval Nat NNReal Topology

universe u

namespace PaperLib.Dynamics

/-! ### 1. Definition and Unconditional Anchoring Identities -/

section Defs

variable {P : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global nonautonomous flow $\Phi_p(t_0, x_0, t)$ of the parameter-dependent ordinary
differential equation $\gamma'(s) = F_p(s, \gamma(s))$ with initial condition $\gamma(t_0) = x_0$.
When a global differentiable solution exists on $\mathbb{R}$, `nonautFlow` evaluates a witness
at time $t$; otherwise it defaults to $x_0$. -/
noncomputable def nonautFlow (F : P → ℝ → E → E) (p : P) (t₀ : ℝ) (x₀ : E) (t : ℝ) : E := by
  classical
  exact if h : ∃ γ : ℝ → E, γ t₀ = x₀ ∧ ∀ s, HasDerivAt γ (F p s (γ s)) s then
    Classical.choose h t
  else x₀

/-- Unfolding equation for `PaperLib.Dynamics.nonautFlow`. -/
theorem nonautFlow_def (F : P → ℝ → E → E) (p : P) (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    nonautFlow F p t₀ x₀ t = by
      classical
      exact if h : ∃ γ : ℝ → E, γ t₀ = x₀ ∧ ∀ s, HasDerivAt γ (F p s (γ s)) s then
        Classical.choose h t
      else x₀ := by
  rfl

@[simp, grind =]
theorem nonautFlow_self (F : P → ℝ → E → E) (p : P) (t₀ : ℝ) (x₀ : E) :
    nonautFlow F p t₀ x₀ t₀ = x₀ := by
  classical
  rw [nonautFlow]
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · rfl

/-- At the initial time $t = t_0$, the spatial Fréchet derivative of
$x \mapsto \Phi_p(t_0, x, t_0)$ equals the identity operator on $E$. -/
theorem fderiv_nonautFlow_init_self (F : P → ℝ → E → E) (p : P) (t₀ : ℝ) (x₀ : E) :
    fderiv ℝ (fun x ↦ nonautFlow F p t₀ x t₀) x₀ = ContinuousLinearMap.id ℝ E := by
  have heq : (fun x ↦ nonautFlow F p t₀ x t₀) = id := funext (nonautFlow_self F p t₀)
  rw [heq, fderiv_id]

end Defs

section ParamSelf

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At the initial time $t = t_0$, the parameter Fréchet derivative of
$q \mapsto \Phi_q(t_0, x_0, t_0)$ vanishes identically. -/
theorem fderiv_nonautFlow_param_self (F : P → ℝ → E → E) (p : P) (t₀ : ℝ) (x₀ : E) :
    fderiv ℝ (fun q ↦ nonautFlow F q t₀ x₀ t₀) p = 0 := by
  have heq : (fun q ↦ nonautFlow F q t₀ x₀ t₀) = fun _ ↦ x₀ :=
    funext fun q ↦ nonautFlow_self F q t₀ x₀
  rw [heq]
  exact fderiv_const_apply x₀

end ParamSelf

/-! ### 2. Global Existence, Uniqueness, Integral Equation, Cocycle, and Time-Shift -/

section GlobalFlow

variable {P : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniqueness on an open interval for a nonautonomous ODE with continuous spatial Lipschitz
rate bound. -/
private theorem eqOn_Ioo_of_hasDerivAt {G : ℝ → E → E} {K : ℝ → ℝ} (hK : Continuous K)
    (hLip : ∀ t x y, ‖G t x - G t y‖ ≤ K t * ‖x - y‖) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    {γ₁ γ₂ : ℝ → E} (h₀ : γ₁ t₀ = γ₂ t₀)
    (h₁ : ∀ s ∈ Ioo a b, HasDerivAt γ₁ (G s (γ₁ s)) s)
    (h₂ : ∀ s ∈ Ioo a b, HasDerivAt γ₂ (G s (γ₂ s)) s) :
    EqOn γ₁ γ₂ (Ioo a b) := by
  intro t ht
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hK.continuousOn (s := Icc a b))
  have hLipOn : ∀ s ∈ Ioo a b, LipschitzOnWith (Real.toNNReal C) (G s) univ := by
    intro s hs
    refine (LipschitzWith.of_dist_le_mul fun x y ↦ ?_).lipschitzOnWith
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal']
    have hKs : K s ≤ max C 0 :=
      (le_abs_self (K s)).trans ((hC s (Ioo_subset_Icc_self hs)).trans (le_max_left C 0))
    exact (hLip s x y).trans (mul_le_mul_of_nonneg_right hKs (norm_nonneg _))
  exact ODE_solution_unique_of_mem_Ioo hLipOn ht₀
    (fun s hs ↦ ⟨h₁ s hs, mem_univ _⟩) (fun s hs ↦ ⟨h₂ s hs, mem_univ _⟩) h₀ ht

/-- Global uniqueness for solutions of $\gamma'(s) = F_p(s, \gamma(s))$ under a continuous
time-dependent spatial Lipschitz bound. -/
theorem eq_of_hasDerivAt_nonaut {F : P → ℝ → E → E} {p : P}
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    {t₀ : ℝ} {γ₁ γ₂ : ℝ → E} (h₀ : γ₁ t₀ = γ₂ t₀)
    (h₁ : ∀ s, HasDerivAt γ₁ (F p s (γ₁ s)) s)
    (h₂ : ∀ s, HasDerivAt γ₂ (F p s (γ₂ s)) s) :
    γ₁ = γ₂ := by
  obtain ⟨K, hK_cont, hK_lip⟩ := hF_lip
  funext t
  set a := min t t₀ - 1
  set b := max t t₀ + 1
  have ht₀ : t₀ ∈ Ioo a b := ⟨by grind, by grind⟩
  have ht : t ∈ Ioo a b := ⟨by grind, by grind⟩
  exact eqOn_Ioo_of_hasDerivAt hK_cont hK_lip ht₀ h₀ (fun s _ ↦ h₁ s) (fun s _ ↦ h₂ s) ht

/-- Compact-interval Picard operator on `C(Icc a b, E)` anchored at `t₀ ∈ Icc a b`. -/
private noncomputable def compactPicardMap {G : ℝ → E → E} (hG : Continuous (uncurry G))
    {a b : ℝ} (hab : a ≤ b) (t₀ : ℝ) (x₀ : E) (η : C(Icc a b, E)) : C(Icc a b, E) where
  toFun t := x₀ + ∫ s in t₀..t.1, G s (IccExtend hab η s)
  continuous_toFun := by
    have hcont : Continuous fun s ↦ G s (IccExtend hab η s) :=
      hG.comp (continuous_id.prodMk η.continuous.Icc_extend')
    exact continuous_const.add
      ((continuous_primitive (fun u v ↦ hcont.intervalIntegrable u v) t₀).comp
        continuous_subtype_val)

private theorem compactPicardMap_apply {G : ℝ → E → E} (hG : Continuous (uncurry G))
    {a b : ℝ} (hab : a ≤ b) (t₀ : ℝ) (x₀ : E) (η : C(Icc a b, E)) (t : Icc a b) :
    compactPicardMap hG hab t₀ x₀ η t = x₀ + ∫ s in t₀..t.1, G s (IccExtend hab η s) :=
  rfl

/-- Iterated factorial distance bound for `compactPicardMap` on `[a, b]`. -/
private theorem dist_iterate_compactPicardMap_apply_le {G : ℝ → E → E}
    (hG : Continuous (uncurry G)) {a b : ℝ} (hab : a ≤ b) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (x₀ : E) {L : ℝ} (hL₀ : 0 ≤ L)
    (hLip : ∀ s ∈ Icc a b, ∀ x y, ‖G s x - G s y‖ ≤ L * ‖x - y‖)
    (m : ℕ) (η₁ η₂ : C(Icc a b, E)) (t : Icc a b) :
    dist ((compactPicardMap hG hab t₀ x₀)^[m] η₁ t)
        ((compactPicardMap hG hab t₀ x₀)^[m] η₂ t) ≤
      (L * |t.1 - t₀|) ^ m / m ! * dist η₁ η₂ := by
  induction m generalizing t with
  | zero => simpa using ContinuousMap.dist_apply_le_dist t
  | succ m ih =>
    set Y := (compactPicardMap hG hab t₀ x₀)^[m] η₁
    set Z := (compactPicardMap hG hab t₀ x₀)^[m] η₂
    have hint : ∀ W : C(Icc a b, E),
        IntervalIntegrable (fun s ↦ G s (IccExtend hab W s)) volume t₀ t.1 := fun W ↦
      (hG.comp (continuous_id.prodMk W.continuous.Icc_extend')).intervalIntegrable _ _
    rw [iterate_succ_apply', iterate_succ_apply', dist_eq_norm, compactPicardMap_apply,
      compactPicardMap_apply, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hint Y) (hint Z)]
    set K_bd := L ^ (m + 1) * dist η₁ η₂ / (m ! : ℝ)
    have hbound : ∀ s ∈ Ι t₀ t.1,
        ‖G s (IccExtend hab Y s) - G s (IccExtend hab Z s)‖ ≤ K_bd * |s - t₀| ^ m := by
      intro s hs
      have hs_mem : s ∈ Icc a b := uIcc_subset_Icc ht₀ t.2 (uIoc_subset_uIcc hs)
      rw [IccExtend_of_mem hab Y hs_mem, IccExtend_of_mem hab Z hs_mem]
      calc ‖G s (Y ⟨s, hs_mem⟩) - G s (Z ⟨s, hs_mem⟩)‖
          ≤ L * ‖Y ⟨s, hs_mem⟩ - Z ⟨s, hs_mem⟩‖ := hLip s hs_mem _ _
        _ ≤ L * ((L * |s - t₀|) ^ m / (m ! : ℝ) * dist η₁ η₂) := by
            refine mul_le_mul_of_nonneg_left ?_ hL₀
            simpa [dist_eq_norm] using ih ⟨s, hs_mem⟩
        _ = K_bd * |s - t₀| ^ m := by
            simp only [K_bd, mul_pow, pow_succ]
            ring
    refine (norm_integral_le_abs_of_norm_le
      (ae_restrict_of_forall_mem measurableSet_uIoc hbound)
      ((by fun_prop : Continuous fun s : ℝ ↦ K_bd * |s - t₀| ^ m).intervalIntegrable _ _)).trans_eq
      ?_
    have hint_abs : |∫ s in t₀..t.1, |s - t₀| ^ m| = |t.1 - t₀| ^ (m + 1) / (m + 1) := by
      rw [abs_intervalIntegral_eq, integral_pow_abs_sub_uIoc, abs_of_nonneg (by positivity)]
    rw [intervalIntegral.integral_const_mul, abs_mul, hint_abs, abs_of_nonneg (by positivity),
      Nat.factorial_succ]
    simp only [K_bd]
    push_cast
    field_simp
    ring

/-- Some iterate of `compactPicardMap` is a strict contraction on `C(Icc a b, E)`. -/
private theorem exists_contractingWith_iterate_compactPicardMap {G : ℝ → E → E}
    (hG : Continuous (uncurry G)) {a b : ℝ} (hab : a ≤ b) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (x₀ : E) {K : ℝ → ℝ} (hK : Continuous K)
    (hLip : ∀ s x y, ‖G s x - G s y‖ ≤ K s * ‖x - y‖) :
    ∃ (m : ℕ) (c : ℝ≥0), ContractingWith c (compactPicardMap hG hab t₀ x₀)^[m] := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hK.continuousOn (s := Icc a b))
  set L := max M 0
  have hL₀ : 0 ≤ L := le_max_right M 0
  have hLipL : ∀ s ∈ Icc a b, ∀ x y, ‖G s x - G s y‖ ≤ L * ‖x - y‖ := by
    intro s hs x y
    have hKs : K s ≤ L := (le_abs_self (K s)).trans ((hM s hs).trans (le_max_left M 0))
    exact (hLip s x y).trans (mul_le_mul_of_nonneg_right hKs (norm_nonneg _))
  obtain ⟨m, hm⟩ := (FloorSemiring.tendsto_pow_div_factorial_atTop (L * (b - a))).eventually
    (gt_mem_nhds zero_lt_one) |>.exists
  have hc₀ : 0 ≤ (L * (b - a)) ^ m / m ! := by positivity
  refine ⟨m, ((L * (b - a)) ^ m / m !).toNNReal, Real.toNNReal_lt_one.2 hm,
    LipschitzWith.of_dist_le_mul fun η₁ η₂ ↦ ?_⟩
  rw [Real.coe_toNNReal _ hc₀, ContinuousMap.dist_le (by positivity)]
  intro t
  refine (dist_iterate_compactPicardMap_apply_le hG hab ht₀ x₀ hL₀ hLipL m η₁ η₂ t).trans ?_
  have hsub : |t.1 - t₀| ≤ b - a := by
    rw [abs_le]
    exact ⟨by linarith [t.2.1, ht₀.2], by linarith [t.2.2, ht₀.1]⟩
  have hmul : L * |t.1 - t₀| ≤ L * (b - a) := mul_le_mul_of_nonneg_left hsub hL₀
  gcongr

variable [CompleteSpace E]

/-- Compact-interval existence of an ODE solution on `(a, b)` for `t₀ ∈ (a, b)`. -/
private theorem exists_hasDerivAt_on_Ioo {G : ℝ → E → E} (hG : Continuous (uncurry G))
    {K : ℝ → ℝ} (hK : Continuous K) (hLip : ∀ s x y, ‖G s x - G s y‖ ≤ K s * ‖x - y‖)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (x₀ : E) :
    ∃ η : ℝ → E, η t₀ = x₀ ∧ ∀ s ∈ Ioo a b, HasDerivAt η (G s (η s)) s := by
  have hab : a ≤ b := (ht₀.1.trans ht₀.2).le
  have ht₀_Icc : t₀ ∈ Icc a b := Ioo_subset_Icc_self ht₀
  obtain ⟨m, c, hc⟩ :=
    exists_contractingWith_iterate_compactPicardMap hG hab ht₀_Icc x₀ hK hLip
  let y : C(Icc a b, E) := hc.fixedPoint
  have hy_fix : compactPicardMap hG hab t₀ x₀ y = y := hc.isFixedPt_fixedPoint_iterate
  let η : ℝ → E := IccExtend hab y
  have hη_cont : Continuous fun s ↦ G s (η s) :=
    hG.comp (continuous_id.prodMk y.continuous.Icc_extend')
  have hη_eq : ∀ t ∈ Icc a b, η t = x₀ + ∫ s in t₀..t, G s (η s) := by
    intro t ht
    change IccExtend hab y t = x₀ + ∫ s in t₀..t, G s (IccExtend hab y s)
    rw [IccExtend_of_mem hab y ht, ← compactPicardMap_apply hG hab t₀ x₀ y ⟨t, ht⟩, hy_fix]
  refine ⟨η, by simpa using hη_eq t₀ ht₀_Icc, fun s hs ↦ ?_⟩
  have hprim : HasDerivAt (fun r ↦ x₀ + ∫ u in t₀..r, G u (η u)) (G s (η s)) s :=
    (hη_cont.integral_hasStrictDerivAt t₀ s).hasDerivAt.const_add x₀
  exact hprim.congr_of_eventuallyEq
    ((EqOn.eventuallyEq_of_mem (fun r hr ↦ hη_eq r hr) (Icc_mem_nhds hs.1 hs.2)))

/-- Global existence and uniqueness for the nonautonomous Cauchy problem
$\gamma'(s) = F_p(s, \gamma(s))$, $\gamma(t_0) = x_0$ on a real Banach space $E$. -/
theorem existsUnique_hasDerivAt_nonaut {F : P → ℝ → E → E} {p : P}
    (hF_cont : Continuous (uncurry (F p)))
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    (t₀ : ℝ) (x₀ : E) :
    ∃! γ : ℝ → E, γ t₀ = x₀ ∧ ∀ s, HasDerivAt γ (F p s (γ s)) s := by
  obtain ⟨K, hK_cont, hK_lip⟩ := hF_lip
  have hex (R : ℕ) : ∃ η : ℝ → E, η t₀ = x₀ ∧
      ∀ s ∈ Ioo (t₀ - ((R : ℝ) + 1)) (t₀ + ((R : ℝ) + 1)), HasDerivAt η (F p s (η s)) s :=
    exists_hasDerivAt_on_Ioo hF_cont hK_cont hK_lip
      ⟨by linarith [show (0 : ℝ) ≤ R from R.cast_nonneg],
        by linarith [show (0 : ℝ) ≤ R from R.cast_nonneg]⟩ x₀
  choose η hη₀ hη_deriv using hex
  have hcompat {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) :
      EqOn (η R₁) (η R₂) (Ioo (t₀ - ((R₁ : ℝ) + 1)) (t₀ + ((R₁ : ℝ) + 1))) := by
    have hsub : Ioo (t₀ - ((R₁ : ℝ) + 1)) (t₀ + ((R₁ : ℝ) + 1)) ⊆
        Ioo (t₀ - ((R₂ : ℝ) + 1)) (t₀ + ((R₂ : ℝ) + 1)) := by
      have hcast : (R₁ : ℝ) ≤ (R₂ : ℝ) := Nat.cast_le.2 hR
      exact Ioo_subset_Ioo (by linarith) (by linarith)
    exact eqOn_Ioo_of_hasDerivAt hK_cont hK_lip
      ⟨by linarith [show (0 : ℝ) ≤ R₁ from R₁.cast_nonneg],
        by linarith [show (0 : ℝ) ≤ R₁ from R₁.cast_nonneg]⟩
      ((hη₀ R₁).trans (hη₀ R₂).symm) (hη_deriv R₁) (fun s hs ↦ hη_deriv R₂ s (hsub hs))
  let γ : ℝ → E := fun t ↦ η ⌊|t - t₀|⌋₊ t
  have hγ_eq (R : ℕ) {t : ℝ}
      (ht : t ∈ Ioo (t₀ - ((R : ℝ) + 1)) (t₀ + ((R : ℝ) + 1))) : γ t = η R t := by
    set N := ⌊|t - t₀|⌋₊
    have htN : t ∈ Ioo (t₀ - ((N : ℝ) + 1)) (t₀ + ((N : ℝ) + 1)) := by
      have hlt : |t - t₀| < (N : ℝ) + 1 := Nat.lt_floor_add_one |t - t₀|
      rw [abs_lt] at hlt
      exact ⟨by linarith, by linarith⟩
    have h1 := hcompat (le_max_left N R) htN
    have h2 := hcompat (le_max_right N R) ht
    exact h1.trans h2.symm
  refine ⟨γ, ⟨?_, fun s ↦ ?_⟩, fun γ' hγ' ↦ ?_⟩
  · rw [hγ_eq 0 ⟨by linarith, by linarith⟩, hη₀ 0]
  · set R := ⌊|s - t₀|⌋₊
    have hs : s ∈ Ioo (t₀ - ((R : ℝ) + 1)) (t₀ + ((R : ℝ) + 1)) := by
      have hlt : |s - t₀| < (R : ℝ) + 1 := Nat.lt_floor_add_one |s - t₀|
      rw [abs_lt] at hlt
      exact ⟨by linarith, by linarith⟩
    have hev : γ =ᶠ[𝓝 s] η R := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      exact hγ_eq R hr
    rw [hγ_eq R hs]
    exact (hη_deriv R s hs).congr_of_eventuallyEq hev
  · have hγ0 : γ t₀ = x₀ := by rw [hγ_eq 0 ⟨by linarith, by linarith⟩, hη₀ 0]
    refine eq_of_hasDerivAt_nonaut ⟨K, hK_cont, hK_lip⟩ (hγ'.1.trans hγ0.symm) hγ'.2 fun s ↦ ?_
    set R := ⌊|s - t₀|⌋₊
    have hs : s ∈ Ioo (t₀ - ((R : ℝ) + 1)) (t₀ + ((R : ℝ) + 1)) := by
      have hlt : |s - t₀| < (R : ℝ) + 1 := Nat.lt_floor_add_one |s - t₀|
      rw [abs_lt] at hlt
      exact ⟨by linarith, by linarith⟩
    rw [hγ_eq R hs]
    exact (hη_deriv R s hs).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr; exact hγ_eq R hr)

/-- The global flow `PaperLib.Dynamics.nonautFlow` solves $\frac{d}{dt}\Phi_p(t_0, x_0, t) =
F_p(t, \Phi_p(t_0, x_0, t))$ at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_nonautFlow {F : P → ℝ → E → E} {p : P}
    (hF_cont : Continuous (uncurry (F p)))
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    HasDerivAt (nonautFlow F p t₀ x₀) (F p t (nonautFlow F p t₀ x₀ t)) t := by
  classical
  have hex : ∃ γ : ℝ → E, γ t₀ = x₀ ∧ ∀ s, HasDerivAt γ (F p s (γ s)) s :=
    (existsUnique_hasDerivAt_nonaut hF_cont hF_lip t₀ x₀).exists
  have heq : nonautFlow F p t₀ x₀ = Classical.choose hex := by
    funext s
    rw [nonautFlow]
    exact dite_eq_left_of_eq_true (eq_true hex)
  rw [heq]
  exact (Classical.choose_spec hex).2 t

/-- Continuity in time of `PaperLib.Dynamics.nonautFlow`. -/
theorem continuous_nonautFlow_time {F : P → ℝ → E → E} {p : P}
    (hF_cont : Continuous (uncurry (F p)))
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    (t₀ : ℝ) (x₀ : E) :
    Continuous (nonautFlow F p t₀ x₀) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_nonautFlow hF_cont hF_lip t₀ x₀ t).continuousAt

/-- Every global solution of $\gamma'(s) = F_p(s, \gamma(s))$ with $\gamma(t_0) = x_0$ coincides
with `PaperLib.Dynamics.nonautFlow F p t₀ x₀`. -/
theorem eq_nonautFlow {F : P → ℝ → E → E} {p : P}
    (hF_cont : Continuous (uncurry (F p)))
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    {t₀ : ℝ} {x₀ : E} {γ : ℝ → E} (h₀ : γ t₀ = x₀)
    (hγ : ∀ s, HasDerivAt γ (F p s (γ s)) s) (t : ℝ) :
    γ t = nonautFlow F p t₀ x₀ t :=
  congrFun (eq_of_hasDerivAt_nonaut hF_lip (h₀.trans (nonautFlow_self F p t₀ x₀).symm) hγ
    (hasDerivAt_nonautFlow hF_cont hF_lip t₀ x₀)) t

/-- Integral equation $\Phi_p(t_0, x_0, t) = x_0 + \int_{t_0}^t F_p(s, \Phi_p(t_0, x_0, s))\,ds$
satisfied by `PaperLib.Dynamics.nonautFlow`. -/
theorem nonautFlow_eq_integral {F : P → ℝ → E → E} {p : P}
    (hF_cont : Continuous (uncurry (F p)))
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    nonautFlow F p t₀ x₀ t = x₀ + ∫ s in t₀..t, F p s (nonautFlow F p t₀ x₀ s) := by
  have hcont : Continuous fun s ↦ F p s (nonautFlow F p t₀ x₀ s) :=
    hF_cont.comp (continuous_id.prodMk (continuous_nonautFlow_time hF_cont hF_lip t₀ x₀))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_nonautFlow hF_cont hF_lip t₀ x₀ s) (hcont.intervalIntegrable t₀ t)]
  simp [nonautFlow_self]

/-- Two-time cocycle identity $\Phi_p(t_1, \Phi_p(t_0, x_0, t_1), t_2) = \Phi_p(t_0, x_0, t_2)$. -/
theorem nonautFlow_trans {F : P → ℝ → E → E} {p : P}
    (hF_cont : Continuous (uncurry (F p)))
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    (t₀ t₁ t₂ : ℝ) (x₀ : E) :
    nonautFlow F p t₁ (nonautFlow F p t₀ x₀ t₁) t₂ = nonautFlow F p t₀ x₀ t₂ :=
  (eq_nonautFlow hF_cont hF_lip rfl (hasDerivAt_nonautFlow hF_cont hF_lip t₀ x₀) t₂).symm

/-- Reversing initial and final times gives a left inverse of the evolution map. -/
theorem leftInverse_nonautFlow {F : P → ℝ → E → E} {p : P}
    (hF_cont : Continuous (uncurry (F p)))
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    (a b : ℝ) :
    LeftInverse (fun x₀ ↦ nonautFlow F p b x₀ a) (fun x₀ ↦ nonautFlow F p a x₀ b) :=
  fun x₀ ↦ (nonautFlow_trans hF_cont hF_lip a b a x₀).trans (nonautFlow_self F p a x₀)

/-- Reversing initial and final times gives a right inverse of the evolution map. -/
theorem rightInverse_nonautFlow {F : P → ℝ → E → E} {p : P}
    (hF_cont : Continuous (uncurry (F p)))
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    (a b : ℝ) :
    RightInverse (fun x₀ ↦ nonautFlow F p b x₀ a) (fun x₀ ↦ nonautFlow F p a x₀ b) :=
  leftInverse_nonautFlow hF_cont hF_lip b a

/-- The global evolution map $x_0 \mapsto \Phi_p(a, x_0, b)$ is bijective on $E$. -/
theorem bijective_nonautFlow {F : P → ℝ → E → E} {p : P}
    (hF_cont : Continuous (uncurry (F p)))
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    (a b : ℝ) :
    Bijective (fun x₀ ↦ nonautFlow F p a x₀ b) :=
  ⟨(leftInverse_nonautFlow hF_cont hF_lip a b).injective,
    (rightInverse_nonautFlow hF_cont hF_lip a b).surjective⟩

/-- Time-shift reduction to anchored initial time $0$: $\Phi_p(t_0, x_0, t)$ coincides with the
value at elapsed time $t - t_0$ of the shifted system $\tilde{F}_q(\sigma, x) = F_q(t_0 + \sigma,
x)$ anchored at $\sigma_0 = 0$. -/
theorem nonautFlow_shift {F : P → ℝ → E → E} {p : P}
    (hF_cont : Continuous (uncurry (F p)))
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    nonautFlow F p t₀ x₀ t =
      nonautFlow (fun q σ x ↦ F q (t₀ + σ) x) p 0 x₀ (t - t₀) := by
  obtain ⟨K, hK_cont, hK_lip⟩ := hF_lip
  let F' : P → ℝ → E → E := fun q σ x ↦ F q (t₀ + σ) x
  have hF'_cont : Continuous (uncurry (F' p)) :=
    hF_cont.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)
  have hF'_lip : ∃ K' : ℝ → ℝ, Continuous K' ∧ ∀ σ x y, ‖F' p σ x - F' p σ y‖ ≤ K' σ * ‖x - y‖ :=
    ⟨fun σ ↦ K (t₀ + σ), hK_cont.comp (continuous_const.add continuous_id),
      fun σ x y ↦ hK_lip (t₀ + σ) x y⟩
  let η : ℝ → E := fun σ ↦ nonautFlow F p t₀ x₀ (t₀ + σ)
  have hη₀ : η 0 = x₀ := by simp [η]
  have hη_deriv (σ : ℝ) : HasDerivAt η (F' p σ (η σ)) σ :=
    (hasDerivAt_nonautFlow hF_cont ⟨K, hK_cont, hK_lip⟩ t₀ x₀ (t₀ + σ)).comp_const_add t₀ σ
  have heq := eq_nonautFlow hF'_cont hF'_lip hη₀ hη_deriv (t - t₀)
  have harg : t₀ + (t - t₀) = t := by ring
  simpa only [η, F', harg] using heq

end GlobalFlow

/-! ### 3. Joint $C^{n+1}$ and $C^\infty$ Smoothness via Unit-Interval Banach IFT -/

section Smoothness

variable {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous linear map assembling `(q, η) = ((p, t₀, t, x₀), η)` into the continuous path
`σ ↦ (p, t₀ + σ (t - t₀), η σ)` in `C(Icc 0 1, P × ℝ × E)`. -/
private noncomputable def nonautPicardInput :
    (P × ℝ × ℝ × E) × C(Icc (0 : ℝ) 1, E) →L[ℝ] C(Icc (0 : ℝ) 1, P × ℝ × E) := by
  let L : (P × ℝ × ℝ × E) × C(Icc (0 : ℝ) 1, E) →ₗ[ℝ] C(Icc (0 : ℝ) 1, P × ℝ × E) :=
    { toFun := fun w ↦
        ⟨fun σ ↦ (w.1.1, w.1.2.1 + σ.1 * (w.1.2.2.1 - w.1.2.1), w.2 σ), by fun_prop⟩
      map_add' := fun u v ↦ by
        ext σ <;> simp
        ring
      map_smul' := fun c u ↦ by
        ext σ <;> simp
        ring }
  refine LinearMap.mkContinuous L 1 fun w ↦ ?_
  rw [one_mul]
  refine (ContinuousMap.norm_le _ (norm_nonneg w)).2 fun σ ↦ ?_
  have hp : ‖w.1.1‖ ≤ ‖w‖ := (norm_fst_le w.1).trans (norm_fst_le w)
  have ht₀ : |w.1.2.1| ≤ ‖w‖ :=
    (norm_fst_le w.1.2).trans ((norm_snd_le w.1).trans (norm_fst_le w))
  have ht₁ : |w.1.2.2.1| ≤ ‖w‖ :=
    (norm_fst_le w.1.2.2).trans ((norm_snd_le w.1.2).trans
      ((norm_snd_le w.1).trans (norm_fst_le w)))
  have hσ₀ : 0 ≤ σ.1 := σ.2.1
  have hσ₁ : 0 ≤ 1 - σ.1 := sub_nonneg.2 σ.2.2
  have htime : ‖w.1.2.1 + σ.1 * (w.1.2.2.1 - w.1.2.1)‖ ≤ ‖w‖ := by
    have hconv : w.1.2.1 + σ.1 * (w.1.2.2.1 - w.1.2.1) =
        (1 - σ.1) * w.1.2.1 + σ.1 * w.1.2.2.1 := by ring
    rw [Real.norm_eq_abs, hconv]
    calc |(1 - σ.1) * w.1.2.1 + σ.1 * w.1.2.2.1|
        ≤ |(1 - σ.1) * w.1.2.1| + |σ.1 * w.1.2.2.1| := abs_add_le _ _
      _ = (1 - σ.1) * |w.1.2.1| + σ.1 * |w.1.2.2.1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hσ₁, abs_of_nonneg hσ₀]
      _ ≤ (1 - σ.1) * ‖w‖ + σ.1 * ‖w‖ :=
          add_le_add (mul_le_mul_of_nonneg_left ht₀ hσ₁) (mul_le_mul_of_nonneg_left ht₁ hσ₀)
      _ = ‖w‖ := by ring
  have hη : ‖w.2 σ‖ ≤ ‖w‖ := (w.2.norm_coe_le_norm σ).trans (norm_snd_le w)
  exact max_le hp (max_le htime hη)

@[simp]
private theorem nonautPicardInput_apply (w : (P × ℝ × ℝ × E) × C(Icc (0 : ℝ) 1, E))
    (σ : Icc (0 : ℝ) 1) :
    nonautPicardInput w σ = (w.1.1, w.1.2.1 + σ.1 * (w.1.2.2.1 - w.1.2.1), w.2 σ) :=
  rfl

/-- Unit-interval Banach-space Picard residual
$\mathcal{R}(q, \eta)(\theta) = \eta(\theta) - x_0 - (t - t_0)\int_0^\theta
F_p(t_0 + \sigma(t - t_0), \eta(\sigma))\,d\sigma$. -/
private noncomputable def nonautPicardResidual (F : P → ℝ → E → E)
    (w : (P × ℝ × ℝ × E) × C(Icc (0 : ℝ) 1, E)) : C(Icc (0 : ℝ) 1, E) :=
  w.2 - ContinuousMap.const _ w.1.2.2.2 -
    (w.1.2.2.1 - w.1.2.1) • ContinuousMap.unitIntervalIntegral
      (ContinuousMap.mkD
        (fun σ ↦ F (nonautPicardInput w σ).1 (nonautPicardInput w σ).2.1
          (nonautPicardInput w σ).2.2) 0)

/-- The residual vanishes iff `η` solves the rescaled Picard integral equation on `[0, 1]`. -/
private theorem nonautPicardResidual_eq_zero_iff (F : P → ℝ → E → E) {U : Set P}
    (hcont : ContinuousOn (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U})
    (q : P × ℝ × ℝ × E) (hq : q.1 ∈ U) (η : C(Icc (0 : ℝ) 1, E)) :
    nonautPicardResidual F (q, η) = 0 ↔
      ∀ θ : Icc (0 : ℝ) 1, η θ = q.2.2.2 +
        (q.2.2.1 - q.2.1) • ∫ σ in (0 : ℝ)..θ.1,
          F q.1 (q.2.1 + (projIcc 0 1 zero_le_one σ).1 * (q.2.2.1 - q.2.1))
            (η (projIcc 0 1 zero_le_one σ)) := by
  have hpath_cont : Continuous (fun σ : Icc (0 : ℝ) 1 ↦
      F q.1 (q.2.1 + σ.1 * (q.2.2.1 - q.2.1)) (η σ)) := by
    have harg : Continuous fun σ : Icc (0 : ℝ) 1 ↦
        (q.1, q.2.1 + σ.1 * (q.2.2.1 - q.2.1), η σ) :=
      continuous_const.prodMk
        ((continuous_const.add (continuous_subtype_val.mul continuous_const)).prodMk η.continuous)
    exact hcont.comp_continuous harg (fun _ ↦ hq)
  have hmkD : ContinuousMap.mkD
      (fun σ ↦ F (nonautPicardInput (q, η) σ).1 (nonautPicardInput (q, η) σ).2.1
        (nonautPicardInput (q, η) σ).2.2) 0 =
      ⟨fun σ ↦ F q.1 (q.2.1 + σ.1 * (q.2.2.1 - q.2.1)) (η σ), hpath_cont⟩ := by
    simpa only [nonautPicardInput_apply] using ContinuousMap.mkD_of_continuous hpath_cont
  rw [nonautPicardResidual, hmkD]
  simp [ContinuousMap.ext_iff, sub_sub, sub_eq_zero]

/-- Smoothness of `nonautPicardResidual` on `{w | w.1.1 ∈ U}`. -/
private theorem contDiffOn_nonautPicardResidual (m : ℕ∞) (F : P → ℝ → E → E) {U : Set P}
    (hU : IsOpen U)
    (hSmooth : ContDiffOn ℝ (m : ℕ∞ω) (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U}) :
    ContDiffOn ℝ (m : ℕ∞ω) (nonautPicardResidual F)
      {w : (P × ℝ × ℝ × E) × C(Icc (0 : ℝ) 1, E) | w.1.1 ∈ U} := by
  intro w hw
  have hS : IsOpen {z : P × ℝ × E | z.1 ∈ U} := hU.preimage continuous_fst
  have hw_path : ∀ σ : Icc (0 : ℝ) 1, nonautPicardInput w σ ∈ {z : P × ℝ × E | z.1 ∈ U} :=
    fun _ ↦ hw
  have hcomp := (ContinuousMap.contDiffAt_mkD_comp m hS hSmooth hw_path 0).comp w
    (nonautPicardInput (P := P) (E := E)).contDiff.contDiffAt
  have hInt : ContDiff ℝ (m : ℕ∞ω)
      (ContinuousMap.unitIntervalIntegral : C(Icc (0 : ℝ) 1, E) → C(Icc (0 : ℝ) 1, E)) :=
    ContinuousLinearMap.contDiff _
  have hConstMap : ContDiff ℝ (m : ℕ∞ω)
      (fun u : (P × ℝ × ℝ × E) × C(Icc (0 : ℝ) 1, E) ↦
        ContinuousMap.const (Icc (0 : ℝ) 1) u.1.2.2.2) :=
    ((ContinuousLinearMap.const ℝ (Icc (0 : ℝ) 1) (M := E)).comp
      ((ContinuousLinearMap.snd ℝ ℝ E).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × E)).comp
          ((ContinuousLinearMap.snd ℝ P (ℝ × ℝ × E)).comp
            (ContinuousLinearMap.fst ℝ (P × ℝ × ℝ × E) C(Icc (0 : ℝ) 1, E)))))).contDiff
  have hDiffTime : ContDiffAt ℝ (m : ℕ∞ω)
      (fun u : (P × ℝ × ℝ × E) × C(Icc (0 : ℝ) 1, E) ↦ u.1.2.2.1 - u.1.2.1) w := by
    fun_prop
  exact ((contDiffAt_snd.sub hConstMap.contDiffAt).sub
    (hDiffTime.smul (hInt.comp_contDiffAt w hcomp))).contDiffWithinAt

/-- Linear Volterra operator $\mathcal{V}_A(\xi)(\theta) = \int_0^\theta A(\sigma)(\xi(\sigma))\,
d\sigma$ on $C([0, 1], E)$. -/
private noncomputable def volterraOp (A : C(Icc (0 : ℝ) 1, E →L[ℝ] E)) :
    C(Icc (0 : ℝ) 1, E) →L[ℝ] C(Icc (0 : ℝ) 1, E) :=
  ContinuousMap.unitIntervalIntegral.comp (ContinuousMap.applyContinuousLinearMap A)

/-- Factorial pointwise bound on powers of the linear Volterra operator `volterraOp A`. -/
private theorem norm_volterraOp_pow_apply_le (A : C(Icc (0 : ℝ) 1, E →L[ℝ] E)) (m : ℕ)
    (ξ : C(Icc (0 : ℝ) 1, E)) (θ : Icc (0 : ℝ) 1) :
    ‖((volterraOp A ^ m) ξ) θ‖ ≤ (‖A‖ * θ.1) ^ m / m ! * ‖ξ‖ := by
  induction m generalizing θ with
  | zero => simpa using ξ.norm_coe_le_norm θ
  | succ m ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      volterraOp, ContinuousLinearMap.comp_apply, ContinuousMap.unitIntervalIntegral_apply]
    set Y := (volterraOp A ^ m) ξ
    set K_bd := ‖A‖ ^ (m + 1) * ‖ξ‖ / (m ! : ℝ)
    have hbound : ∀ σ ∈ Ioc (0 : ℝ) θ.1,
        ‖ContinuousMap.applyContinuousLinearMap A Y (projIcc 0 1 zero_le_one σ)‖ ≤
          K_bd * σ ^ m := by
      intro σ hσ
      have hσ_mem : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1.le, hσ.2.trans θ.2.2⟩
      rw [projIcc_of_mem zero_le_one hσ_mem, ContinuousMap.applyContinuousLinearMap_apply]
      calc ‖A ⟨σ, hσ_mem⟩ (Y ⟨σ, hσ_mem⟩)‖
          ≤ ‖A ⟨σ, hσ_mem⟩‖ * ‖Y ⟨σ, hσ_mem⟩‖ := (A ⟨σ, hσ_mem⟩).le_opNorm _
        _ ≤ ‖A‖ * ((‖A‖ * σ) ^ m / m ! * ‖ξ‖) :=
            mul_le_mul (A.norm_coe_le_norm ⟨σ, hσ_mem⟩) (ih ⟨σ, hσ_mem⟩)
              (norm_nonneg _) (norm_nonneg A)
        _ = K_bd * σ ^ m := by
            simp only [K_bd, mul_pow, pow_succ]
            ring
    refine (intervalIntegral.norm_integral_le_of_norm_le θ.2.1
      (Eventually.of_forall hbound)
      ((by fun_prop : Continuous fun σ : ℝ ↦ K_bd * σ ^ m).intervalIntegrable _ _)).trans_eq
      ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow m.succ_ne_zero, sub_zero,
      Nat.factorial_succ]
    simp only [K_bd]
    push_cast
    field_simp
    ring

/-- Operator norm bound `‖volterraOp A ^ m‖ ≤ ‖A‖ ^ m / m!`. -/
private theorem norm_volterraOp_pow_le (A : C(Icc (0 : ℝ) 1, E →L[ℝ] E)) (m : ℕ) :
    ‖volterraOp A ^ m‖ ≤ ‖A‖ ^ m / m ! := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun θ ↦ ?_
  refine (norm_volterraOp_pow_apply_le A m ξ θ).trans ?_
  have hθ : ‖A‖ * θ.1 ≤ ‖A‖ := by
    calc ‖A‖ * θ.1 ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left θ.2.2 (norm_nonneg A)
      _ = ‖A‖ := mul_one _
  have hnn : 0 ≤ ‖A‖ * θ.1 := mul_nonneg (norm_nonneg A) θ.2.1
  gcongr

/-- Telescoping geometric sum identities `(1 - x) * ∑ i < m, x^i = 1 - x^m = (∑ i < m, x^i) *
(1 - x)` in any ring. -/
private theorem one_sub_mul_geom_sum {R : Type*} [Ring R] (x : R) (m : ℕ) :
    (1 - x) * (∑ i ∈ Finset.range m, x ^ i) = 1 - x ^ m ∧
      (∑ i ∈ Finset.range m, x ^ i) * (1 - x) = 1 - x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ']
    refine ⟨?_, ?_⟩
    · rw [mul_add, ih.1, sub_mul, one_mul]
      abel
    · rw [add_mul, ih.2, mul_sub, mul_one, ← pow_succ', pow_succ]
      abel

/-- For every continuous operator kernel `A`, `id - volterraOp A` is an invertible continuous
linear operator on the Banach space `C([0, 1], E)`. -/
private theorem isInvertible_id_sub_volterraOp [CompleteSpace E]
    (A : C(Icc (0 : ℝ) 1, E →L[ℝ] E)) :
    (ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) 1, E) - volterraOp A).IsInvertible := by
  set T : C(Icc (0 : ℝ) 1, E) →L[ℝ] C(Icc (0 : ℝ) 1, E) := volterraOp A
  obtain ⟨m, hm⟩ := (FloorSemiring.tendsto_pow_div_factorial_atTop ‖A‖).eventually
    (gt_mem_nhds zero_lt_one) |>.exists
  have hTm : ‖T ^ m‖ < 1 := (norm_volterraOp_pow_le A m).trans_lt hm
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one (x := T ^ m) hTm
  set S := ∑ i ∈ Finset.range m, T ^ i
  obtain ⟨hR_sum, hL_sum⟩ := one_sub_mul_geom_sum T m
  let r := S * ↑u⁻¹
  let l := ↑u⁻¹ * S
  have hr : (1 - T) * r = 1 := by
    calc (1 - T) * (S * ↑u⁻¹) = ((1 - T) * S) * ↑u⁻¹ := (mul_assoc _ _ _).symm
      _ = (1 - T ^ m) * ↑u⁻¹ := by rw [hR_sum]
      _ = ↑u * ↑u⁻¹ := by rw [hu]
      _ = 1 := Units.mul_inv u
  have hl : l * (1 - T) = 1 := by
    calc (↑u⁻¹ * S) * (1 - T) = ↑u⁻¹ * (S * (1 - T)) := mul_assoc _ _ _
      _ = ↑u⁻¹ * (1 - T ^ m) := by rw [hL_sum]
      _ = ↑u⁻¹ * ↑u := by rw [hu]
      _ = 1 := Units.inv_mul u
  have hrl : r = l := by
    calc r = 1 * r := (one_mul r).symm
      _ = (l * (1 - T)) * r := congrArg (· * r) hl.symm
      _ = l * ((1 - T) * r) := mul_assoc _ _ _
      _ = l * 1 := congrArg (l * ·) hr
      _ = l := mul_one l
  have hl' : r * (1 - T) = 1 := by rwa [hrl]
  exact ContinuousLinearMap.IsInvertible.of_inverse hr hl'

/-- Partial Fréchet derivative of `nonautPicardResidual` in the path direction at any `(q₀, η₀)`
with `q₀.1 ∈ U`. -/
private theorem hasFDerivAt_nonautPicardResidual_path (F : P → ℝ → E → E) {U : Set P}
    (hU : IsOpen U)
    (hSmooth : ContDiffOn ℝ 1 (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U})
    (q₀ : P × ℝ × ℝ × E) (hq₀ : q₀.1 ∈ U) (η₀ : C(Icc (0 : ℝ) 1, E)) :
    ∃ A : C(Icc (0 : ℝ) 1, E →L[ℝ] E),
      HasFDerivAt (fun η ↦ nonautPicardResidual F (q₀, η))
        (ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) 1, E) - volterraOp A) η₀ := by
  let F_unc : P × ℝ × E → E := fun z ↦ F z.1 z.2.1 z.2.2
  let S : Set (P × ℝ × E) := {z | z.1 ∈ U}
  have hS : IsOpen S := hU.preimage continuous_fst
  let g₀ : C(Icc (0 : ℝ) 1, P × ℝ × E) := nonautPicardInput (q₀, η₀)
  have hg₀ : ∀ σ, g₀ σ ∈ S := fun _ ↦ hq₀
  let Θ : C(Icc (0 : ℝ) 1, P × ℝ × E) → C(Icc (0 : ℝ) 1, E) :=
    fun h ↦ ContinuousMap.mkD (fun σ ↦ F_unc (h σ)) 0
  have hΘ_ev : ∀ᶠ h in 𝓝 g₀, ∀ σ, Θ h σ = F_unc (h σ) := by
    filter_upwards [ContinuousMap.eventually_mapsTo isCompact_univ hS (fun σ _ ↦ hg₀ σ)] with h hh σ
    exact ContinuousMap.mkD_apply_of_continuous
      (hSmooth.continuousOn.comp_continuous h.continuous (fun τ ↦ hh (mem_univ τ)))
  let Dg : C(Icc (0 : ℝ) 1, (P × ℝ × E) →L[ℝ] E) :=
    ⟨fun σ ↦ fderiv ℝ F_unc (g₀ σ),
      (hSmooth.fderiv_of_isOpen hS (m := 0) (by simp)).continuousOn.comp_continuous
        g₀.continuous hg₀⟩
  have hΘ_deriv : HasFDerivAt Θ (ContinuousMap.applyContinuousLinearMap Dg) g₀ :=
    ContinuousMap.hasFDerivAt_of_eventually_apply_eq hS hSmooth hg₀ hΘ_ev
  have hin : HasFDerivAt (fun η : C(Icc (0 : ℝ) 1, E) ↦ nonautPicardInput (q₀, η))
      (nonautPicardInput.comp (ContinuousLinearMap.inr ℝ (P × ℝ × ℝ × E) _)) η₀ :=
    ((nonautPicardInput (P := P) (E := E)).hasFDerivAt.comp η₀
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) q₀ η₀))
  let ιE : E →L[ℝ] P × ℝ × E :=
    (ContinuousLinearMap.inr ℝ P (ℝ × E)).comp (ContinuousLinearMap.inr ℝ ℝ E)
  let A : C(Icc (0 : ℝ) 1, E →L[ℝ] E) :=
    ⟨fun σ ↦ (q₀.2.2.1 - q₀.2.1) • (Dg σ).comp ιE, by fun_prop⟩
  refine ⟨A, ?_⟩
  have hInt_deriv : HasFDerivAt
      (fun η ↦ (q₀.2.2.1 - q₀.2.1) • ContinuousMap.unitIntervalIntegral
        (Θ (nonautPicardInput (q₀, η))))
      (volterraOp A) η₀ := by
    have hraw := ((ContinuousMap.unitIntervalIntegral (E := E)).hasFDerivAt.comp η₀
      (hΘ_deriv.comp η₀ hin)).const_smul (q₀.2.2.1 - q₀.2.1)
    have hclm : (q₀.2.2.1 - q₀.2.1) •
        (ContinuousMap.unitIntervalIntegral (E := E) ∘L
          ((ContinuousMap.applyContinuousLinearMap Dg) ∘L
            (nonautPicardInput.comp (ContinuousLinearMap.inr ℝ (P × ℝ × ℝ × E) _)))) =
        volterraOp A := by
      ext ξ θ
      simp only [volterraOp, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousMap.smul_apply, ContinuousMap.unitIntervalIntegral_apply,
        ContinuousMap.applyContinuousLinearMap_apply, ← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      simp [A, ιE, nonautPicardInput_apply]
    exact hclm ▸ hraw
  exact ((hasFDerivAt_id η₀).sub_const (ContinuousMap.const _ q₀.2.2.2)).sub hInt_deriv

variable [CompleteSpace P] [CompleteSpace E]

/-- Rescaled unit-interval trajectory
$\gamma_q(\theta) = \Phi_p(t_0, x_0, t_0 + \theta(t - t_0))$. -/
private noncomputable def rescaledNonautOrbit (F : P → ℝ → E → E) {q : P × ℝ × ℝ × E}
    (hcont : Continuous (uncurry (F q.1)))
    (hlip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F q.1 t x - F q.1 t y‖ ≤ K t * ‖x - y‖) :
    C(Icc (0 : ℝ) 1, E) :=
  ⟨fun θ ↦ nonautFlow F q.1 q.2.1 q.2.2.2 (q.2.1 + θ.1 * (q.2.2.1 - q.2.1)),
    (continuous_nonautFlow_time hcont hlip q.2.1 q.2.2.2).comp (by fun_prop)⟩

omit [CompleteSpace P] in
/-- `rescaledNonautOrbit` solves the unit-interval Picard equation, and is the unique solution in
`C(Icc 0 1, E)`. -/
private theorem rescaledNonautOrbit_eq_of_picardResidual_eq_zero (F : P → ℝ → E → E) {U : Set P}
    (hcontOn : ContinuousOn (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U})
    {q : P × ℝ × ℝ × E} (hq : q.1 ∈ U)
    (hlip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F q.1 t x - F q.1 t y‖ ≤ K t * ‖x - y‖) :
    nonautPicardResidual F (q, rescaledNonautOrbit F
        (hcontOn.comp_continuous (continuous_const.prodMk continuous_id) (fun _ ↦ hq)) hlip) = 0 ∧
      ∀ η : C(Icc (0 : ℝ) 1, E), nonautPicardResidual F (q, η) = 0 →
        η = rescaledNonautOrbit F
          (hcontOn.comp_continuous (continuous_const.prodMk continuous_id)
            (fun _ ↦ hq)) hlip := by
  have hF_cont : Continuous (uncurry (F q.1)) :=
    hcontOn.comp_continuous (continuous_const.prodMk continuous_id) (fun _ ↦ hq)
  let γ := rescaledNonautOrbit F hF_cont hlip
  have hγ_res : nonautPicardResidual F (q, γ) = 0 := by
    rw [nonautPicardResidual_eq_zero_iff F hcontOn q hq γ]
    intro θ
    let curve : ℝ → E := fun r ↦ nonautFlow F q.1 q.2.1 q.2.2.2 (q.2.1 + r * (q.2.2.1 - q.2.1))
    have hcurve_deriv (r : ℝ) : HasDerivAt curve
        ((q.2.2.1 - q.2.1) • F q.1 (q.2.1 + r * (q.2.2.1 - q.2.1)) (curve r)) r := by
      have h1 := hasDerivAt_nonautFlow hF_cont hlip q.2.1 q.2.2.2 (q.2.1 + r * (q.2.2.1 - q.2.1))
      have h2 : HasDerivAt (fun s : ℝ ↦ q.2.1 + s * (q.2.2.1 - q.2.1)) (q.2.2.1 - q.2.1) r := by
        simpa using ((hasDerivAt_id r).mul_const (q.2.2.1 - q.2.1)).const_add q.2.1
      have hc := h1.scomp r h2
      simpa only [curve, Function.comp_def, smul_eq_mul] using hc
    have hcurve_cont : Continuous fun r ↦
        (q.2.2.1 - q.2.1) • F q.1 (q.2.1 + r * (q.2.2.1 - q.2.1)) (curve r) :=
      continuous_const.smul (hF_cont.comp ((by fun_prop : Continuous fun r ↦
        q.2.1 + r * (q.2.2.1 - q.2.1)).prodMk
          ((continuous_nonautFlow_time hF_cont hlip q.2.1 q.2.2.2).comp (by fun_prop))))
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hcurve_deriv r)
      (hcurve_cont.intervalIntegrable 0 θ.1)
    have hcurve₀ : curve 0 = q.2.2.2 := by simp [curve]
    rw [hcurve₀, intervalIntegral.integral_smul] at hint
    have hcongr : ∫ σ in (0 : ℝ)..θ.1,
        F q.1 (q.2.1 + (projIcc 0 1 zero_le_one σ).1 * (q.2.2.1 - q.2.1))
          (γ (projIcc 0 1 zero_le_one σ)) =
        ∫ σ in (0 : ℝ)..θ.1, F q.1 (q.2.1 + σ * (q.2.2.1 - q.2.1)) (curve σ) := by
      refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      have hσ_mem : σ ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ θ.2 hσ
      simp [projIcc_of_mem zero_le_one hσ_mem, γ, rescaledNonautOrbit, curve]
    rw [hcongr, hint]
    simp [γ, rescaledNonautOrbit, curve]
  refine ⟨hγ_res, fun η hη ↦ ?_⟩
  obtain ⟨K, hK_cont, hK_lip⟩ := hlip
  let G : ℝ → E → E := fun σ y ↦ (q.2.2.1 - q.2.1) • F q.1 (q.2.1 + σ * (q.2.2.1 - q.2.1)) y
  have hG_cont : Continuous (uncurry G) :=
    continuous_const.smul (hF_cont.comp ((by fun_prop : Continuous fun z : ℝ × E ↦
      q.2.1 + z.1 * (q.2.2.1 - q.2.1)).prodMk continuous_snd))
  have hG_lip : ∀ σ x y, ‖G σ x - G σ y‖ ≤
      (|q.2.2.1 - q.2.1| * K (q.2.1 + σ * (q.2.2.1 - q.2.1))) * ‖x - y‖ := by
    intro σ x y
    simp only [G, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK_lip _ x y) (abs_nonneg _)
  have hK'_cont : Continuous fun σ ↦ |q.2.2.1 - q.2.1| * K (q.2.1 + σ * (q.2.2.1 - q.2.1)) :=
    continuous_const.mul (hK_cont.comp (by fun_prop))
  obtain ⟨m, c, hc⟩ := exists_contractingWith_iterate_compactPicardMap hG_cont zero_le_one
    ⟨le_rfl, zero_le_one⟩ q.2.2.2 hK'_cont hG_lip
  have hfix_of_res (ζ : C(Icc (0 : ℝ) 1, E)) (hζ : nonautPicardResidual F (q, ζ) = 0) :
      IsFixedPt (compactPicardMap hG_cont zero_le_one 0 q.2.2.2) ζ := by
    have hζ_eq := (nonautPicardResidual_eq_zero_iff F hcontOn q hq ζ).1 hζ
    ext θ
    rw [compactPicardMap_apply, hζ_eq θ, ← intervalIntegral.integral_smul]
    congr 1
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    have hσ_mem : σ ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ θ.2 hσ
    simp [G, projIcc_of_mem zero_le_one hσ_mem, IccExtend_of_mem zero_le_one ζ hσ_mem]
  exact hc.fixedPoint_unique' ((hfix_of_res η hη).iterate m) ((hfix_of_res γ hγ_res).iterate m)

/-- Joint $C^{n+1}$ smoothness of the four-variable nonautonomous evolution map
$(p, t_0, t, x_0) \mapsto \Phi_p(t_0, x_0, t)$ on $U \times \mathbb{R} \times \mathbb{R} \times E$
for $n \in \mathbb{N} \cup \{\infty\}$ (`n : ℕ∞`). -/
theorem contDiffOn_nonautFlow {F : P → ℝ → E → E} {U : Set P} (hU : IsOpen U)
    (hLip : ∀ p ∈ U, ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    {n : ℕ∞}
    (hSmooth : ContDiffOn ℝ (n + 1) (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U}) :
    ContDiffOn ℝ (n + 1)
      (fun q : P × ℝ × ℝ × E ↦ nonautFlow F q.1 q.2.1 q.2.2.2 q.2.2.1) {q | q.1 ∈ U} := by
  intro q₀ hq₀
  let R := nonautPicardResidual F
  let Ω : Set ((P × ℝ × ℝ × E) × C(Icc (0 : ℝ) 1, E)) := {w | w.1.1 ∈ U}
  have hΩ : IsOpen Ω := hU.preimage (continuous_fst.comp continuous_fst)
  have hSmooth₁ : ContDiffOn ℝ 1 (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U} :=
    hSmooth.of_le (by exact_mod_cast le_add_self)
  have hcontOn := hSmooth₁.continuousOn
  let γ₀ := rescaledNonautOrbit F
    (hcontOn.comp_continuous (continuous_const.prodMk continuous_id) (fun _ ↦ hq₀))
    (hLip q₀.1 hq₀)
  let u₀ : (P × ℝ × ℝ × E) × C(Icc (0 : ℝ) 1, E) := (q₀, γ₀)
  have hu₀ : u₀ ∈ Ω := hq₀
  have hR_on : ContDiffOn ℝ (n + 1) R Ω :=
    contDiffOn_nonautPicardResidual (n + 1) F hU (by exact_mod_cast hSmooth)
  have hR_at : ContDiffAt ℝ (n + 1) R u₀ := hR_on.contDiffAt (hΩ.mem_nhds hu₀)
  have hn : (n : ℕ∞ω) + 1 ≠ 0 := by simp
  obtain ⟨A, hpartial⟩ := hasFDerivAt_nonautPicardResidual_path F hU hSmooth₁ q₀ hq₀ γ₀
  have hinv : (fderiv ℝ R u₀ ∘L
      ContinuousLinearMap.inr ℝ (P × ℝ × ℝ × E) C(Icc (0 : ℝ) 1, E)).IsInvertible := by
    have heq := ((hR_at.differentiableAt hn).hasFDerivAt.comp γ₀
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) q₀ γ₀)).unique hpartial
    rw [heq]
    exact isInvertible_id_sub_volterraOp A
  obtain ⟨W, hW_open, hq₀W, hψW⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hR_on hΩ hu₀ hn hinv
  let ψ := hR_at.implicitFunction hn hinv
  have hR_zero : R u₀ = 0 :=
    (rescaledNonautOrbit_eq_of_picardResidual_eq_zero F hcontOn hq₀ (hLip q₀.1 hq₀)).1
  have hψ_zero : ∀ᶠ q in 𝓝 q₀, R (q, ψ q) = 0 := by
    filter_upwards [hR_at.eventually_apply_implicitFunction hn hinv] with q hq
    rw [hq, hR_zero]
  have hψ_at : ContDiffAt ℝ (n + 1) ψ q₀ := hψW.contDiffAt (hW_open.mem_nhds hq₀W)
  let oneIcc : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have heval_smooth : ContDiffAt ℝ (n + 1)
      (fun q : P × ℝ × ℝ × E ↦ ψ q oneIcc) q₀ := by
    have hclm := ((ContinuousMap.evalCLM (R := ℝ) oneIcc).contDiff
      (n := (n : ℕ∞ω) + 1)).comp_contDiffAt q₀ hψ_at
    simpa [Function.comp_def] using hclm
  have hQ_open : IsOpen {q : P × ℝ × ℝ × E | q.1 ∈ U} := hU.preimage continuous_fst
  refine (heval_smooth.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hQ_open.mem_nhds hq₀, hψ_zero] with q hqU hRq
  have huniq := (rescaledNonautOrbit_eq_of_picardResidual_eq_zero F hcontOn hqU
    (hLip q.1 hqU)).2 (ψ q) hRq
  have h1 := congrArg (fun η : C(Icc (0 : ℝ) 1, E) ↦ η oneIcc) huniq
  simpa [rescaledNonautOrbit, oneIcc] using h1.symm

/-- Joint $C^\infty$ smoothness of the four-variable nonautonomous evolution map
$(p, t_0, t, x_0) \mapsto \Phi_p(t_0, x_0, t)$ on
$U \times \mathbb{R} \times \mathbb{R} \times E$. -/
theorem contDiffOn_infty_nonautFlow {F : P → ℝ → E → E} {U : Set P} (hU : IsOpen U)
    (hLip : ∀ p ∈ U, ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    (hSmooth : ContDiffOn ℝ ∞ (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U}) :
    ContDiffOn ℝ ∞
      (fun q : P × ℝ × ℝ × E ↦ nonautFlow F q.1 q.2.1 q.2.2.2 q.2.2.1) {q | q.1 ∈ U} := by
  have htop : ((⊤ : ℕ∞) : ℕ∞ω) + 1 = ∞ := by
    rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
  rw [← htop] at hSmooth ⊢
  exact contDiffOn_nonautFlow hU hLip hSmooth

/-- For a fixed parameter $p \in U$, the three-variable map
$(t_0, t, x_0) \mapsto \Phi_p(t_0, x_0, t)$ is globally $C^{n+1}$ on
$\mathbb{R} \times \mathbb{R} \times E$. -/
theorem contDiff_nonautFlow_of_mem {F : P → ℝ → E → E} {U : Set P} (hU : IsOpen U) {p : P}
    (hp : p ∈ U)
    (hLip : ∀ q ∈ U, ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F q t x - F q t y‖ ≤ K t * ‖x - y‖)
    {n : ℕ∞}
    (hSmooth : ContDiffOn ℝ (n + 1) (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U}) :
    ContDiff ℝ (n + 1) (fun z : ℝ × ℝ × E ↦ nonautFlow F p z.1 z.2.2 z.2.1) :=
  (contDiffOn_nonautFlow hU hLip hSmooth).comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun _ ↦ hp)

/-- For a fixed parameter $p \in U$ and times $a, b \in \mathbb{R}$, the spatial evolution map
$x_0 \mapsto \Phi_p(a, x_0, b)$ is globally $C^{n+1}$ on $E$. -/
theorem contDiff_nonautFlow_init_of_mem {F : P → ℝ → E → E} {U : Set P} (hU : IsOpen U) {p : P}
    (hp : p ∈ U)
    (hLip : ∀ q ∈ U, ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F q t x - F q t y‖ ≤ K t * ‖x - y‖)
    {n : ℕ∞}
    (hSmooth : ContDiffOn ℝ (n + 1) (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U})
    (a b : ℝ) :
    ContDiff ℝ (n + 1) (fun x₀ ↦ nonautFlow F p a x₀ b) :=
  (contDiff_nonautFlow_of_mem hU hp hLip hSmooth).comp
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

end Smoothness

/-! ### 4. Spatial, Parameter, and Initial-Time Variational Equations and $C^1$-Diffeomorphism -/

section Variational

variable {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Integral form of the spatial variational equation:
$D_{x_0}(\Phi_p(t_0, \cdot, t))_{x_0} = \mathrm{id}_E + \int_{t_0}^t D_x(F_p(s, \cdot))_{\gamma(s)}
\circ D_{x_0}(\Phi_p(t_0, \cdot, s))_{x_0}\,ds$. -/
theorem fderiv_nonautFlow_init_eq_integral {F : P → ℝ → E → E} {U : Set P} (hU : IsOpen U)
    {p : P} (hp : p ∈ U)
    (hLip : ∀ q ∈ U, ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F q t x - F q t y‖ ≤ K t * ‖x - y‖)
    (hSmooth : ContDiffOn ℝ 1 (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U})
    (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    fderiv ℝ (fun x ↦ nonautFlow F p t₀ x t) x₀ = ContinuousLinearMap.id ℝ E +
      ∫ s in t₀..t, (fderiv ℝ (F p s) (nonautFlow F p t₀ x₀ s)).comp
        (fderiv ℝ (fun x ↦ nonautFlow F p t₀ x s) x₀) := by
  have hSmooth₀ : ContDiffOn ℝ ((0 : ℕ∞) + 1)
      (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U} := by simpa using hSmooth
  have hFlowC1 : ContDiff ℝ 1 (fun z : ℝ × ℝ × E ↦ nonautFlow F p z.1 z.2.2 z.2.1) := by
    simpa using contDiff_nonautFlow_of_mem hU hp hLip hSmooth₀
  have hF_p : ContDiff ℝ 1 (uncurry (F p)) :=
    hSmooth.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ ↦ hp)
  let f : E → ℝ → E := fun x s ↦ F p s (nonautFlow F p t₀ x s)
  have hf_c1 : ContDiff ℝ 1 f.uncurry := by
    have hinner : ContDiff ℝ 1 (fun z : E × ℝ ↦ (t₀, z.2, z.1)) :=
      contDiff_const.prodMk (contDiff_snd.prodMk contDiff_fst)
    exact hF_p.comp (contDiff_snd.prodMk (hFlowC1.comp hinner))
  have hInt := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (u := univ) univ_mem (a := t₀) (b := t) (x₀ := x₀) hf_c1.contDiffOn
  have hfderiv_eq (s : ℝ) :
      fderiv ℝ (fun x ↦ f x s) x₀ =
        (fderiv ℝ (F p s) (nonautFlow F p t₀ x₀ s)).comp
          (fderiv ℝ (fun x ↦ nonautFlow F p t₀ x s) x₀) := by
    have hF_s : ContDiff ℝ 1 (F p s) := hF_p.comp (contDiff_const.prodMk contDiff_id)
    have hφ_s : ContDiff ℝ 1 (fun x ↦ nonautFlow F p t₀ x s) :=
      hFlowC1.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    exact fderiv_comp x₀ (hF_s.differentiable one_ne_zero _) (hφ_s.differentiable one_ne_zero x₀)
  have heq_flow : (fun x ↦ nonautFlow F p t₀ x t) =
      fun x ↦ x + ∫ s in t₀..t, f x s :=
    funext fun x ↦ nonautFlow_eq_integral hF_p.continuous (hLip p hp) t₀ x t
  rw [heq_flow]
  have hsum : HasFDerivAt (fun x ↦ x + ∫ s in t₀..t, f x s)
      (ContinuousLinearMap.id ℝ E + ∫ s in t₀..t, fderiv ℝ (fun y ↦ f y s) x₀) x₀ :=
    (hasFDerivAt_id x₀).add hInt
  simpa only [hfderiv_eq] using hsum.fderiv

/-- Continuity in time of the spatial variational integrand. -/
private theorem continuous_spatial_variational_integrand {F : P → ℝ → E → E} {U : Set P}
    (hU : IsOpen U) {p : P} (hp : p ∈ U)
    (hLip : ∀ q ∈ U, ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F q t x - F q t y‖ ≤ K t * ‖x - y‖)
    (hSmooth : ContDiffOn ℝ 1 (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U})
    (t₀ : ℝ) (x₀ : E) :
    Continuous fun s : ℝ ↦
      (fderiv ℝ (F p s) (nonautFlow F p t₀ x₀ s)).comp
        (fderiv ℝ (fun x ↦ nonautFlow F p t₀ x s) x₀) := by
  have hSmooth₀ : ContDiffOn ℝ ((0 : ℕ∞) + 1)
      (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U} := by simpa using hSmooth
  have hFlowC1 : ContDiff ℝ 1 (fun z : ℝ × ℝ × E ↦ nonautFlow F p z.1 z.2.2 z.2.1) := by
    simpa using contDiff_nonautFlow_of_mem hU hp hLip hSmooth₀
  have hF_p : ContDiff ℝ 1 (uncurry (F p)) :=
    hSmooth.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ ↦ hp)
  have hDF_eq (s : ℝ) (y : E) :
      fderiv ℝ (F p s) y =
        (fderiv ℝ (uncurry (F p)) (s, y)).comp
          ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) := by
    have h1 := (hF_p.differentiable one_ne_zero (s, y)).hasFDerivAt
    exact (h1.comp y ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))).fderiv
  let ι_init : E →L[ℝ] ℝ × ℝ × E :=
    (0 : E →L[ℝ] ℝ).prod ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))
  have hDΦ_eq (s : ℝ) :
      fderiv ℝ (fun x ↦ nonautFlow F p t₀ x s) x₀ =
        (fderiv ℝ (fun z : ℝ × ℝ × E ↦ nonautFlow F p z.1 z.2.2 z.2.1) (t₀, s, x₀)).comp
          ι_init := by
    have h1 := (hFlowC1.differentiable one_ne_zero (t₀, s, x₀)).hasFDerivAt
    have h2 : HasFDerivAt (fun x : E ↦ (t₀, s, x)) ι_init x₀ :=
      (hasFDerivAt_const t₀ x₀).prodMk ((hasFDerivAt_const s x₀).prodMk (hasFDerivAt_id x₀))
    exact (h1.comp x₀ h2).fderiv
  have hγ_cont : Continuous (nonautFlow F p t₀ x₀) :=
    continuous_nonautFlow_time hF_p.continuous (hLip p hp) t₀ x₀
  have hc₁ : Continuous fun s : ℝ ↦ fderiv ℝ (F p s) (nonautFlow F p t₀ x₀ s) := by
    simp_rw [hDF_eq]
    exact ((hF_p.continuous_fderiv one_ne_zero).comp
      (continuous_id.prodMk hγ_cont)).clm_comp continuous_const
  have hc₂ : Continuous fun s : ℝ ↦ fderiv ℝ (fun x ↦ nonautFlow F p t₀ x s) x₀ := by
    simp_rw [hDΦ_eq]
    exact ((hFlowC1.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))).clm_comp continuous_const
  exact hc₁.clm_comp hc₂

/-- Operator-level differential spatial variational equation:
$\frac{d}{dt} D_{x_0}(\Phi_p(t_0, \cdot, t))_{x_0} = D_x(F_p(t, \cdot))_{\gamma(t)} \circ
D_{x_0}(\Phi_p(t_0, \cdot, t))_{x_0}$. -/
theorem hasDerivAt_fderiv_nonautFlow_init {F : P → ℝ → E → E} {U : Set P} (hU : IsOpen U)
    {p : P} (hp : p ∈ U)
    (hLip : ∀ q ∈ U, ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F q t x - F q t y‖ ≤ K t * ‖x - y‖)
    (hSmooth : ContDiffOn ℝ 1 (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U})
    (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    HasDerivAt (fun τ ↦ fderiv ℝ (fun x ↦ nonautFlow F p t₀ x τ) x₀)
      ((fderiv ℝ (F p t) (nonautFlow F p t₀ x₀ t)).comp
        (fderiv ℝ (fun x ↦ nonautFlow F p t₀ x t) x₀)) t := by
  have hcont := continuous_spatial_variational_integrand hU hp hLip hSmooth t₀ x₀
  have hprim := (hcont.integral_hasStrictDerivAt t₀ t).hasDerivAt.const_add
    (ContinuousLinearMap.id ℝ E)
  convert hprim using 1
  exact funext fun τ ↦ fderiv_nonautFlow_init_eq_integral hU hp hLip hSmooth t₀ x₀ τ

/-- Spatial variational equation applied to an initial perturbation $v \in E$:
$W(t) = D_{x_0}(\Phi_p(t_0, \cdot, t))_{x_0}(v)$ satisfies
$\frac{dW}{dt}(t) = D_x(F_p(t, \cdot))_{\Phi_p(t_0, x_0, t)}(W(t))$. -/
theorem hasDerivAt_fderiv_nonautFlow_init_apply {F : P → ℝ → E → E} {U : Set P} (hU : IsOpen U)
    {p : P} (hp : p ∈ U)
    (hLip : ∀ q ∈ U, ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F q t x - F q t y‖ ≤ K t * ‖x - y‖)
    (hSmooth : ContDiffOn ℝ 1 (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U})
    (t₀ : ℝ) (x₀ v : E) (t : ℝ) :
    HasDerivAt (fun τ ↦ fderiv ℝ (fun x ↦ nonautFlow F p t₀ x τ) x₀ v)
      (fderiv ℝ (F p t) (nonautFlow F p t₀ x₀ t)
        (fderiv ℝ (fun x ↦ nonautFlow F p t₀ x t) x₀ v)) t :=
  ((hasDerivAt_fderiv_nonautFlow_init hU hp hLip hSmooth t₀ x₀ t).clm_apply
    (hasDerivAt_const t v)).congr_deriv (by simp)

/-- Integral form of the parameter variational equation:
$D_p(\Phi_{(\cdot)}(t_0, x_0, t))_p = \int_{t_0}^t \bigl(D_p(q \mapsto F_q(s, \gamma(s)))_p +
D_x(F_p(s, \cdot))_{\gamma(s)} \circ D_p(\Phi_{(\cdot)}(t_0, x_0, s))_p\bigr)\,ds$. -/
theorem fderiv_nonautFlow_param_eq_integral {F : P → ℝ → E → E} {U : Set P} (hU : IsOpen U)
    {p : P} (hp : p ∈ U)
    (hLip : ∀ q ∈ U, ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F q t x - F q t y‖ ≤ K t * ‖x - y‖)
    (hSmooth : ContDiffOn ℝ 1 (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U})
    (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    fderiv ℝ (fun q ↦ nonautFlow F q t₀ x₀ t) p =
      ∫ s in t₀..t, (fderiv ℝ (fun q ↦ F q s (nonautFlow F p t₀ x₀ s)) p +
        (fderiv ℝ (F p s) (nonautFlow F p t₀ x₀ s)).comp
          (fderiv ℝ (fun q ↦ nonautFlow F q t₀ x₀ s) p)) := by
  have hSmooth₀ : ContDiffOn ℝ ((0 : ℕ∞) + 1)
      (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U} := by simpa using hSmooth
  have hFlowC1 : ContDiffOn ℝ 1
      (fun q : P × ℝ × ℝ × E ↦ nonautFlow F q.1 q.2.1 q.2.2.2 q.2.2.1) {q | q.1 ∈ U} := by
    simpa using contDiffOn_nonautFlow hU hLip hSmooth₀
  let f : P → ℝ → E := fun q s ↦ F q s (nonautFlow F q t₀ x₀ s)
  have hf_c1 : ContDiffOn ℝ 1 f.uncurry (U ×ˢ [[t₀, t]]) := by
    have hinner : ContDiff ℝ 1 (fun z : P × ℝ ↦ (z.1, t₀, z.2, x₀)) := by fun_prop
    have hφ_qs : ContDiffOn ℝ 1 (fun z : P × ℝ ↦ nonautFlow F z.1 t₀ x₀ z.2)
        (U ×ˢ [[t₀, t]]) :=
      hFlowC1.comp hinner.contDiffOn (fun z hz ↦ hz.1)
    exact hSmooth.comp (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk hφ_qs)) (fun z hz ↦ hz.1)
  have hInt := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (hU.mem_nhds hp) (a := t₀) (b := t) hf_c1
  have hfderiv_eq (s : ℝ) :
      fderiv ℝ (fun q ↦ f q s) p =
        fderiv ℝ (fun q ↦ F q s (nonautFlow F p t₀ x₀ s)) p +
          (fderiv ℝ (F p s) (nonautFlow F p t₀ x₀ s)).comp
            (fderiv ℝ (fun q ↦ nonautFlow F q t₀ x₀ s) p) := by
    let F_unc : P × ℝ × E → E := fun z ↦ F z.1 z.2.1 z.2.2
    let γs := nonautFlow F p t₀ x₀ s
    have hS : IsOpen {z : P × ℝ × E | z.1 ∈ U} := hU.preimage continuous_fst
    have hmemS : (p, s, γs) ∈ {z : P × ℝ × E | z.1 ∈ U} := hp
    have hF_diff : HasFDerivAt F_unc (fderiv ℝ F_unc (p, s, γs)) (p, s, γs) :=
      ((hSmooth.contDiffAt (hS.mem_nhds hmemS)).differentiableAt one_ne_zero).hasFDerivAt
    have hφ_s : ContDiffOn ℝ 1 (fun q ↦ nonautFlow F q t₀ x₀ s) U := by
      have hq_map : ContDiff ℝ 1 (fun q : P ↦ (q, t₀, s, x₀)) := by fun_prop
      exact hFlowC1.comp hq_map.contDiffOn (fun q hq ↦ hq)
    have hφ_diff : HasFDerivAt (fun q ↦ nonautFlow F q t₀ x₀ s)
        (fderiv ℝ (fun q ↦ nonautFlow F q t₀ x₀ s) p) p :=
      ((hφ_s.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
    have hchain := hF_diff.comp p ((hasFDerivAt_id p).prodMk
      ((hasFDerivAt_const s p).prodMk hφ_diff))
    have hP_map : HasFDerivAt (fun q : P ↦ (q, (s, γs)))
        ((ContinuousLinearMap.id ℝ P).prod (0 : P →L[ℝ] ℝ × E)) p :=
      (hasFDerivAt_id p).prodMk (hasFDerivAt_const (s, γs) p)
    have hP_raw := hF_diff.comp p hP_map
    have hE_map : HasFDerivAt (fun y : E ↦ (p, (s, y)))
        ((0 : E →L[ℝ] P).prod ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) γs :=
      (hasFDerivAt_const p γs).prodMk ((hasFDerivAt_const s γs).prodMk (hasFDerivAt_id γs))
    have hE_raw := hF_diff.comp γs hE_map
    have hcomp_eq : (fun q ↦ f q s) = F_unc ∘ fun x ↦ (id x, s, nonautFlow F x t₀ x₀ s) := rfl
    have hP_eq : (fun q ↦ F q s γs) = F_unc ∘ fun q : P ↦ (q, (s, γs)) := rfl
    have hE_eq : F p s = F_unc ∘ fun y : E ↦ (p, (s, y)) := rfl
    rw [hcomp_eq, hchain.fderiv, hP_eq, hP_raw.fderiv, hE_eq, hE_raw.fderiv]
    ext δp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply, add_apply]
    have hsplit : (δp, ((0 : ℝ), fderiv ℝ (fun q ↦ nonautFlow F q t₀ x₀ s) p δp)) =
        (δp, (0 : ℝ × E)) + (0, (0, fderiv ℝ (fun q ↦ nonautFlow F q t₀ x₀ s) p δp)) := by simp
    rw [hsplit, map_add]
  have heq_ev : (fun q ↦ nonautFlow F q t₀ x₀ t) =ᶠ[𝓝 p]
      (fun q ↦ x₀ + ∫ s in t₀..t, f q s) := by
    filter_upwards [hU.mem_nhds hp] with q hq
    have hFq_cont : Continuous (uncurry (F q)) :=
      hSmooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) (fun _ ↦ hq)
    exact nonautFlow_eq_integral hFq_cont (hLip q hq) t₀ x₀ t
  have hmain := (hInt.const_add x₀).congr_of_eventuallyEq heq_ev
  simpa only [hfderiv_eq] using hmain.fderiv

/-- Continuity in time of the parameter variational integrand. -/
private theorem continuous_param_variational_integrand {F : P → ℝ → E → E} {U : Set P}
    (hU : IsOpen U) {p : P} (hp : p ∈ U)
    (hLip : ∀ q ∈ U, ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F q t x - F q t y‖ ≤ K t * ‖x - y‖)
    (hSmooth : ContDiffOn ℝ 1 (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U})
    (t₀ : ℝ) (x₀ : E) :
    Continuous fun s : ℝ ↦
      fderiv ℝ (fun q ↦ F q s (nonautFlow F p t₀ x₀ s)) p +
        (fderiv ℝ (F p s) (nonautFlow F p t₀ x₀ s)).comp
          (fderiv ℝ (fun q ↦ nonautFlow F q t₀ x₀ s) p) := by
  have hSmooth₀ : ContDiffOn ℝ ((0 : ℕ∞) + 1)
      (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U} := by simpa using hSmooth
  have hFlowC1 : ContDiffOn ℝ 1
      (fun q : P × ℝ × ℝ × E ↦ nonautFlow F q.1 q.2.1 q.2.2.2 q.2.2.1) {q | q.1 ∈ U} := by
    simpa using contDiffOn_nonautFlow hU hLip hSmooth₀
  let F_unc : P × ℝ × E → E := fun z ↦ F z.1 z.2.1 z.2.2
  let Φ : P × ℝ × ℝ × E → E := fun q ↦ nonautFlow F q.1 q.2.1 q.2.2.2 q.2.2.1
  have hS : IsOpen {z : P × ℝ × E | z.1 ∈ U} := hU.preimage continuous_fst
  have hO : IsOpen {q : P × ℝ × ℝ × E | q.1 ∈ U} := hU.preimage continuous_fst
  have hF_p_cont : Continuous (uncurry (F p)) :=
    hSmooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) (fun _ ↦ hp)
  have hγ_cont : Continuous (nonautFlow F p t₀ x₀) :=
    continuous_nonautFlow_time hF_p_cont (hLip p hp) t₀ x₀
  have hDF_cont : Continuous fun s : ℝ ↦ fderiv ℝ F_unc (p, s, nonautFlow F p t₀ x₀ s) :=
    (hSmooth.fderiv_of_isOpen hS (m := 0) (by simp)).continuousOn.comp_continuous
      (continuous_const.prodMk (continuous_id.prodMk hγ_cont)) (fun _ ↦ hp)
  have hDΦ_cont : Continuous fun s : ℝ ↦ fderiv ℝ Φ (p, t₀, s, x₀) :=
    (hFlowC1.fderiv_of_isOpen hO (m := 0) (by simp)).continuousOn.comp_continuous
      (continuous_const.prodMk (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      (fun _ ↦ hp)
  have hP_eq (s : ℝ) :
      fderiv ℝ (fun q ↦ F q s (nonautFlow F p t₀ x₀ s)) p =
        (fderiv ℝ F_unc (p, s, nonautFlow F p t₀ x₀ s)).comp
          ((ContinuousLinearMap.id ℝ P).prod (0 : P →L[ℝ] ℝ × E)) := by
    have hmemS : (p, s, nonautFlow F p t₀ x₀ s) ∈ {z : P × ℝ × E | z.1 ∈ U} := hp
    have h1 := ((hSmooth.contDiffAt (hS.mem_nhds hmemS)).differentiableAt one_ne_zero).hasFDerivAt
    exact (h1.comp p (((hasFDerivAt_id p).prodMk
      (hasFDerivAt_const (s, nonautFlow F p t₀ x₀ s) p)) :
        HasFDerivAt (fun q : P ↦ (q, (s, nonautFlow F p t₀ x₀ s)))
          ((ContinuousLinearMap.id ℝ P).prod (0 : P →L[ℝ] ℝ × E)) p)).fderiv
  have hE_eq (s : ℝ) :
      fderiv ℝ (F p s) (nonautFlow F p t₀ x₀ s) =
        (fderiv ℝ F_unc (p, s, nonautFlow F p t₀ x₀ s)).comp
          ((0 : E →L[ℝ] P).prod ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) := by
    let y := nonautFlow F p t₀ x₀ s
    have hmemS : (p, s, y) ∈ {z : P × ℝ × E | z.1 ∈ U} := hp
    have h1 := ((hSmooth.contDiffAt (hS.mem_nhds hmemS)).differentiableAt one_ne_zero).hasFDerivAt
    exact (h1.comp y (((hasFDerivAt_const p y).prodMk
      ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))) :
        HasFDerivAt (fun x : E ↦ (p, (s, x)))
          ((0 : E →L[ℝ] P).prod ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) y)).fderiv
  have hΦ_eq (s : ℝ) :
      fderiv ℝ (fun q ↦ nonautFlow F q t₀ x₀ s) p =
        (fderiv ℝ Φ (p, t₀, s, x₀)).comp
          ((ContinuousLinearMap.id ℝ P).prod (0 : P →L[ℝ] ℝ × ℝ × E)) := by
    have hmemO : (p, t₀, s, x₀) ∈ {q : P × ℝ × ℝ × E | q.1 ∈ U} := hp
    have h1 := ((hFlowC1.contDiffAt (hO.mem_nhds hmemO)).differentiableAt one_ne_zero).hasFDerivAt
    exact (h1.comp p (((hasFDerivAt_id p).prodMk (hasFDerivAt_const (t₀, s, x₀) p)) :
      HasFDerivAt (fun q : P ↦ (q, (t₀, s, x₀)))
        ((ContinuousLinearMap.id ℝ P).prod (0 : P →L[ℝ] ℝ × ℝ × E)) p)).fderiv
  simp_rw [hP_eq, hE_eq, hΦ_eq]
  exact (hDF_cont.clm_comp continuous_const).add
    ((hDF_cont.clm_comp continuous_const).clm_comp (hDΦ_cont.clm_comp continuous_const))

/-- Operator-level differential parameter variational equation:
$\frac{d}{dt} D_p(\Phi_{(\cdot)}(t_0, x_0, t))_p = D_p(q \mapsto F_q(t, \gamma(t)))_p +
D_x(F_p(t, \cdot))_{\gamma(t)} \circ D_p(\Phi_{(\cdot)}(t_0, x_0, t))_p$. -/
theorem hasDerivAt_fderiv_nonautFlow_param {F : P → ℝ → E → E} {U : Set P} (hU : IsOpen U)
    {p : P} (hp : p ∈ U)
    (hLip : ∀ q ∈ U, ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F q t x - F q t y‖ ≤ K t * ‖x - y‖)
    (hSmooth : ContDiffOn ℝ 1 (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U})
    (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    HasDerivAt (fun τ ↦ fderiv ℝ (fun q ↦ nonautFlow F q t₀ x₀ τ) p)
      (fderiv ℝ (fun q ↦ F q t (nonautFlow F p t₀ x₀ t)) p +
        (fderiv ℝ (F p t) (nonautFlow F p t₀ x₀ t)).comp
          (fderiv ℝ (fun q ↦ nonautFlow F q t₀ x₀ t) p)) t := by
  have hcont := continuous_param_variational_integrand hU hp hLip hSmooth t₀ x₀
  have hprim := (hcont.integral_hasStrictDerivAt t₀ t).hasDerivAt
  convert hprim using 1
  exact funext fun τ ↦ fderiv_nonautFlow_param_eq_integral hU hp hLip hSmooth t₀ x₀ τ

/-- Parameter variational equation applied to a parameter perturbation $\delta p \in P$:
$V(t) = D_p(\Phi_{(\cdot)}(t_0, x_0, t))_p(\delta p)$ satisfies
$\frac{dV}{dt}(t) = D_p(q \mapsto F_q(t, \gamma(t)))_p(\delta p) +
D_x(F_p(t, \cdot))_{\gamma(t)}(V(t))$. -/
theorem hasDerivAt_fderiv_nonautFlow_param_apply {F : P → ℝ → E → E} {U : Set P} (hU : IsOpen U)
    {p : P} (hp : p ∈ U)
    (hLip : ∀ q ∈ U, ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F q t x - F q t y‖ ≤ K t * ‖x - y‖)
    (hSmooth : ContDiffOn ℝ 1 (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U})
    (t₀ : ℝ) (x₀ : E) (δp : P) (t : ℝ) :
    HasDerivAt (fun τ ↦ fderiv ℝ (fun q ↦ nonautFlow F q t₀ x₀ τ) p δp)
      (fderiv ℝ (fun q ↦ F q t (nonautFlow F p t₀ x₀ t)) p δp +
        fderiv ℝ (F p t) (nonautFlow F p t₀ x₀ t)
          (fderiv ℝ (fun q ↦ nonautFlow F q t₀ x₀ t) p δp)) t :=
  ((hasDerivAt_fderiv_nonautFlow_param hU hp hLip hSmooth t₀ x₀ t).clm_apply
    (hasDerivAt_const t δp)).congr_deriv (by simp)

/-- Initial-time variational equation:
$\frac{\partial}{\partial t_0}\Phi_p(t_0, x_0, t) =
-D_{x_0}(\Phi_p(t_0, \cdot, t))_{x_0}(F_p(t_0, x_0))$. -/
theorem hasDerivAt_nonautFlow_initTime {F : P → ℝ → E → E} {U : Set P} (hU : IsOpen U)
    {p : P} (hp : p ∈ U)
    (hLip : ∀ q ∈ U, ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F q t x - F q t y‖ ≤ K t * ‖x - y‖)
    (hSmooth : ContDiffOn ℝ 1 (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U})
    (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    HasDerivAt (fun τ ↦ nonautFlow F p τ x₀ t)
      (-fderiv ℝ (fun x ↦ nonautFlow F p t₀ x t) x₀ (F p t₀ x₀)) t₀ := by
  have hSmooth₀ : ContDiffOn ℝ ((0 : ℕ∞) + 1)
      (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U} := by simpa using hSmooth
  have hFlowC1 : ContDiff ℝ 1 (fun z : ℝ × ℝ × E ↦ nonautFlow F p z.1 z.2.2 z.2.1) := by
    simpa using contDiff_nonautFlow_of_mem hU hp hLip hSmooth₀
  let Ψ : ℝ × ℝ × E → E := fun z ↦ nonautFlow F p z.1 z.2.2 z.2.1
  have hΨ_diff : HasFDerivAt Ψ (fderiv ℝ Ψ (t₀, t, x₀)) (t₀, t, x₀) :=
    (hFlowC1.differentiable one_ne_zero (t₀, t, x₀)).hasFDerivAt
  have hF_p_cont : Continuous (uncurry (F p)) :=
    hSmooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) (fun _ ↦ hp)
  have hγ_deriv : HasDerivAt (nonautFlow F p t₀ x₀) (F p t₀ x₀) t₀ := by
    simpa [nonautFlow_self] using hasDerivAt_nonautFlow hF_p_cont (hLip p hp) t₀ x₀ t₀
  have hg_deriv : HasDerivAt (fun τ ↦ (τ, t, nonautFlow F p t₀ x₀ τ))
      (1, 0, F p t₀ x₀) t₀ :=
    (hasDerivAt_id t₀).prodMk ((hasDerivAt_const t₀ t).prodMk hγ_deriv)
  have hcocycle_deriv : HasDerivAt (fun τ ↦ Ψ (τ, t, nonautFlow F p t₀ x₀ τ))
      (fderiv ℝ Ψ (t₀, t, x₀) (1, 0, F p t₀ x₀)) t₀ :=
    hΨ_diff.comp_hasDerivAt_of_eq t₀ hg_deriv (by simp)
  have hconst_deriv : HasDerivAt (fun τ ↦ Ψ (τ, t, nonautFlow F p t₀ x₀ τ)) 0 t₀ :=
    (hasDerivAt_const t₀ (nonautFlow F p t₀ x₀ t)).congr_of_eventuallyEq
      (.of_forall fun τ ↦ nonautFlow_trans hF_p_cont (hLip p hp) t₀ τ t x₀)
  have hzero : fderiv ℝ Ψ (t₀, t, x₀) (1, 0, F p t₀ x₀) = 0 :=
    hcocycle_deriv.unique hconst_deriv
  have hslice_deriv : HasDerivAt (fun τ ↦ (τ, t, x₀)) (1, 0, 0) t₀ :=
    (hasDerivAt_id t₀).prodMk ((hasDerivAt_const t₀ t).prodMk (hasDerivAt_const t₀ x₀))
  have hinit_deriv : HasDerivAt (fun τ ↦ nonautFlow F p τ x₀ t)
      (fderiv ℝ Ψ (t₀, t, x₀) (1, 0, 0)) t₀ :=
    hΨ_diff.comp_hasDerivAt_of_eq t₀ hslice_deriv rfl
  have hspace_map : HasFDerivAt (fun x : E ↦ (t₀, (t, x)))
      ((0 : E →L[ℝ] ℝ).prod ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) x₀ :=
    (hasFDerivAt_const t₀ x₀).prodMk ((hasFDerivAt_const t x₀).prodMk (hasFDerivAt_id x₀))
  have hspace_raw := hΨ_diff.comp x₀ hspace_map
  have hspace_eq : fderiv ℝ (fun x ↦ nonautFlow F p t₀ x t) x₀ =
      (fderiv ℝ Ψ (t₀, t, x₀)).comp
        ((0 : E →L[ℝ] ℝ).prod ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) :=
    hspace_raw.fderiv
  have hsplit : ((1 : ℝ), ((0 : ℝ), F p t₀ x₀)) = (1, (0, 0)) + (0, (0, F p t₀ x₀)) := by simp
  rw [hsplit, map_add] at hzero
  have hval : fderiv ℝ Ψ (t₀, t, x₀) (1, 0, 0) =
      -fderiv ℝ (fun x ↦ nonautFlow F p t₀ x t) x₀ (F p t₀ x₀) := by
    rw [hspace_eq]
    exact eq_neg_of_add_eq_zero_left hzero
  rwa [hval] at hinit_deriv

/-- `deriv` form of the initial-time variational equation:
$\frac{\partial}{\partial t_0}\Phi_p(t_0, x_0, t) =
-D_{x_0}(\Phi_p(t_0, \cdot, t))_{x_0}(F_p(t_0, x_0))$. -/
theorem deriv_nonautFlow_initTime {F : P → ℝ → E → E} {U : Set P} (hU : IsOpen U)
    {p : P} (hp : p ∈ U)
    (hLip : ∀ q ∈ U, ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F q t x - F q t y‖ ≤ K t * ‖x - y‖)
    (hSmooth : ContDiffOn ℝ 1 (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U})
    (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    deriv (fun τ ↦ nonautFlow F p τ x₀ t) t₀ =
      -fderiv ℝ (fun x ↦ nonautFlow F p t₀ x t) x₀ (F p t₀ x₀) :=
  (hasDerivAt_nonautFlow_initTime hU hp hLip hSmooth t₀ x₀ t).deriv

/-- For a fixed parameter $p \in U$, the spatial evolution map $x_0 \mapsto \Phi_p(a, x_0, b)$ is
globally $C^1$ on $E$. -/
theorem contDiff_one_nonautFlow_init_of_mem {F : P → ℝ → E → E} {U : Set P} (hU : IsOpen U)
    {p : P} (hp : p ∈ U)
    (hLip : ∀ q ∈ U, ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F q t x - F q t y‖ ≤ K t * ‖x - y‖)
    (hSmooth : ContDiffOn ℝ 1 (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U})
    (a b : ℝ) :
    ContDiff ℝ 1 (fun x₀ ↦ nonautFlow F p a x₀ b) := by
  have hSmooth₀ : ContDiffOn ℝ ((0 : ℕ∞) + 1)
      (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U} := by simpa using hSmooth
  simpa using contDiff_nonautFlow_init_of_mem hU hp hLip hSmooth₀ a b

end Variational

/-! ### 5. Fixed-Parameter Smoothness and Global $C^1$-Diffeomorphism of the Evolution Map -/

section FixedParamDiffeo

variable {P : Type*} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- For a fixed parameter $p$ (with no norm or topology required on $P$), if $(t, x) \mapsto
F_p(t, x)$ is globally $C^{n+1}$ on $\mathbb{R} \times E$ with continuous spatial Lipschitz bound,
then $(t_0, t, x_0) \mapsto \Phi_p(t_0, x_0, t)$ is globally $C^{n+1}$ on
$\mathbb{R} \times \mathbb{R} \times E$. -/
theorem contDiff_nonautFlow {F : P → ℝ → E → E} {p : P}
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    {n : ℕ∞} (hF_smooth : ContDiff ℝ (n + 1) (uncurry (F p))) :
    ContDiff ℝ (n + 1) (fun z : ℝ × ℝ × E ↦ nonautFlow F p z.1 z.2.2 z.2.1) := by
  let F' : E → ℝ → E → E := fun _ ↦ F p
  have hSmooth' : ContDiffOn ℝ (n + 1) (fun z : E × ℝ × E ↦ F' z.1 z.2.1 z.2.2)
      {z | z.1 ∈ (univ : Set E)} :=
    (hF_smooth.comp contDiff_snd).contDiffOn
  exact contDiff_nonautFlow_of_mem (F := F') isOpen_univ (mem_univ (0 : E))
    (fun _ _ ↦ hF_lip) hSmooth'

/-- Global $C^{n+1}$ smoothness of the evolution map $x_0 \mapsto \Phi_p(a, x_0, b)$ on $E$. -/
theorem contDiff_nonautFlow_init {F : P → ℝ → E → E} {p : P}
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    {n : ℕ∞} (hF_smooth : ContDiff ℝ (n + 1) (uncurry (F p))) (a b : ℝ) :
    ContDiff ℝ (n + 1) (fun x₀ ↦ nonautFlow F p a x₀ b) :=
  (contDiff_nonautFlow hF_lip hF_smooth).comp
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

/-- Global $C^1$ smoothness of the evolution map $x_0 \mapsto \Phi_p(a, x_0, b)$ on $E$
(making $x_0 \mapsto \Phi_p(a, x_0, b)$ a global $C^1$ diffeomorphism of $E$ with $C^1$ two-sided
inverse $x_0 \mapsto \Phi_p(b, x_0, a)$). -/
theorem contDiff_one_nonautFlow_init {F : P → ℝ → E → E} {p : P}
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    (hF_smooth : ContDiff ℝ 1 (uncurry (F p))) (a b : ℝ) :
    ContDiff ℝ 1 (fun x₀ ↦ nonautFlow F p a x₀ b) := by
  have h₀ : ContDiff ℝ ((0 : ℕ∞) + 1) (uncurry (F p)) := by simpa using hF_smooth
  simpa using contDiff_nonautFlow_init hF_lip h₀ a b

/-- Fixed-parameter spatial variational equation for $(t, x) \mapsto F_p(t, x)$ of class $C^1$. -/
theorem hasDerivAt_fderiv_nonautFlow_init_apply_of_contDiff {F : P → ℝ → E → E} {p : P}
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    (hF_smooth : ContDiff ℝ 1 (uncurry (F p))) (t₀ : ℝ) (x₀ v : E) (t : ℝ) :
    HasDerivAt (fun τ ↦ fderiv ℝ (fun x ↦ nonautFlow F p t₀ x τ) x₀ v)
      (fderiv ℝ (F p t) (nonautFlow F p t₀ x₀ t)
        (fderiv ℝ (fun x ↦ nonautFlow F p t₀ x t) x₀ v)) t := by
  let F' : E → ℝ → E → E := fun _ ↦ F p
  exact hasDerivAt_fderiv_nonautFlow_init_apply (F := F') isOpen_univ (mem_univ (0 : E))
    (fun _ _ ↦ hF_lip) (hF_smooth.comp contDiff_snd).contDiffOn t₀ x₀ v t

/-- The derivative of the reverse evolution map $\Phi_p(b, \cdot, a)$ at $\Phi_p(a, x_0, b)$ is a
left inverse of $D_{x_0}(\Phi_p(a, \cdot, b))_{x_0}$. -/
theorem fderiv_nonautFlow_inv_comp {F : P → ℝ → E → E} {p : P}
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    (hF_smooth : ContDiff ℝ 1 (uncurry (F p))) (a b : ℝ) (x₀ : E) :
    (fderiv ℝ (fun y ↦ nonautFlow F p b y a) (nonautFlow F p a x₀ b)).comp
      (fderiv ℝ (fun x ↦ nonautFlow F p a x b) x₀) = ContinuousLinearMap.id ℝ E := by
  have hd_ab := (contDiff_one_nonautFlow_init hF_lip hF_smooth a b).differentiable one_ne_zero x₀
  have hd_ba := (contDiff_one_nonautFlow_init hF_lip hF_smooth b a).differentiable one_ne_zero
    (nonautFlow F p a x₀ b)
  rw [← fderiv_comp x₀ hd_ba hd_ab]
  have heq : (fun y ↦ nonautFlow F p b y a) ∘ (fun x ↦ nonautFlow F p a x b) = id :=
    funext (leftInverse_nonautFlow hF_smooth.continuous hF_lip a b)
  rw [heq, fderiv_id]

/-- The derivative of the reverse evolution map $\Phi_p(b, \cdot, a)$ at $\Phi_p(a, x_0, b)$ is a
right inverse of $D_{x_0}(\Phi_p(a, \cdot, b))_{x_0}$. -/
theorem fderiv_nonautFlow_comp_inv {F : P → ℝ → E → E} {p : P}
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    (hF_smooth : ContDiff ℝ 1 (uncurry (F p))) (a b : ℝ) (x₀ : E) :
    (fderiv ℝ (fun x ↦ nonautFlow F p a x b) x₀).comp
      (fderiv ℝ (fun y ↦ nonautFlow F p b y a) (nonautFlow F p a x₀ b)) =
      ContinuousLinearMap.id ℝ E := by
  have hcancel : nonautFlow F p b (nonautFlow F p a x₀ b) a = x₀ :=
    leftInverse_nonautFlow hF_smooth.continuous hF_lip a b x₀
  have h := fderiv_nonautFlow_inv_comp hF_lip hF_smooth b a (nonautFlow F p a x₀ b)
  rwa [hcancel] at h

/-- At every point $x_0 \in E$, the Fréchet differential of the evolution map
$x_0 \mapsto \Phi_p(a, x_0, b)$ is a continuous linear automorphism of $E$. -/
theorem isInvertible_fderiv_nonautFlow_init {F : P → ℝ → E → E} {p : P}
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    (hF_smooth : ContDiff ℝ 1 (uncurry (F p))) (a b : ℝ) (x₀ : E) :
    (fderiv ℝ (fun x ↦ nonautFlow F p a x b) x₀).IsInvertible :=
  ContinuousLinearMap.IsInvertible.of_inverse
    (fderiv_nonautFlow_comp_inv hF_lip hF_smooth a b x₀)
    (fderiv_nonautFlow_inv_comp hF_lip hF_smooth a b x₀)

end FixedParamDiffeo

/-! ### 6. Concrete Non-Vacuity Benchmarks -/

section Examples

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Benchmark 1 (Banach space): for the linear autonomous parameterized vector field
$F_p(t, x) = p \cdot x$ ($p \in \mathbb{R}$, $x \in E$), `nonautFlow` equals
$e^{p(t - t_0)} \cdot x_0$. -/
theorem nonautFlow_const_smul (p t₀ : ℝ) (x₀ : E) (t : ℝ) :
    nonautFlow (fun (q : ℝ) (_ : ℝ) (x : E) ↦ q • x) p t₀ x₀ t =
      Real.exp (p * (t - t₀)) • x₀ := by
  let F₀ : ℝ → ℝ → E → E := fun q _ x ↦ q • x
  have hcont : Continuous (uncurry (F₀ p)) := continuous_const.smul continuous_snd
  have hlip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ s x y, ‖F₀ p s x - F₀ p s y‖ ≤ K s * ‖x - y‖ :=
    ⟨fun _ ↦ |p|, continuous_const, fun _ x y ↦ by
      simp only [F₀, ← smul_sub, norm_smul, Real.norm_eq_abs, le_refl]⟩
  refine (eq_nonautFlow (F := F₀) (p := p) (γ := fun s ↦ Real.exp (p * (s - t₀)) • x₀)
    hcont hlip (by simp) (fun s ↦ ?_) t).symm
  have hlin : HasDerivAt (fun r : ℝ ↦ p * (r - t₀)) p s := by
    simpa using ((hasDerivAt_id s).sub_const t₀).const_mul p
  have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (p * (r - t₀)))
      (Real.exp (p * (s - t₀)) * p) s := hlin.exp
  simpa [F₀, mul_smul, smul_comm p] using hexp.smul_const x₀

/-- Scalar specialization of `nonautFlow_const_smul`: on $\mathbb{R}$, the parameterized flow of
$x' = p x$ is $e^{p(t - t_0)} x_0$. -/
theorem nonautFlow_const_mul (p t₀ x₀ t : ℝ) :
    nonautFlow (fun q _ x : ℝ ↦ q * x) p t₀ x₀ t = Real.exp (p * (t - t₀)) * x₀ :=
  nonautFlow_const_smul p t₀ x₀ t

/-- Parameter sensitivity benchmark for $x' = q x$ on $\mathbb{R}$:
$\frac{\partial}{\partial q}\Phi_q(t_0, x_0, t)\big|_{q = p} = (t - t_0) e^{p(t - t_0)} x_0$. -/
theorem deriv_nonautFlow_const_mul_param (p t₀ x₀ t : ℝ) :
    deriv (fun q : ℝ ↦ nonautFlow (fun r _ x : ℝ ↦ r * x) q t₀ x₀ t) p =
      (t - t₀) * Real.exp (p * (t - t₀)) * x₀ := by
  have heq : (fun q : ℝ ↦ nonautFlow (fun r _ x : ℝ ↦ r * x) q t₀ x₀ t) =
      fun q : ℝ ↦ Real.exp (q * (t - t₀)) * x₀ :=
    funext fun q ↦ nonautFlow_const_mul q t₀ x₀ t
  rw [heq]
  have h1 : HasDerivAt (fun q : ℝ ↦ q * (t - t₀)) (t - t₀) p := by
    simpa using (hasDerivAt_id p).mul_const (t - t₀)
  exact ((h1.exp.mul_const x₀).congr_deriv (by ring)).deriv

/-- Benchmark 2 (genuinely nonautonomous with unbounded-in-time Lipschitz rate $K(t) = |p t|$):
for $F_p(t, x) = (p t) \cdot x$ on a real Banach space $E$, `nonautFlow` equals
$e^{p(t^2 - t_0^2)/2} \cdot x_0$. -/
theorem nonautFlow_linear_time_smul (p t₀ : ℝ) (x₀ : E) (t : ℝ) :
    nonautFlow (fun (q : ℝ) (s : ℝ) (x : E) ↦ (q * s) • x) p t₀ x₀ t =
      Real.exp (p * (t ^ 2 - t₀ ^ 2) / 2) • x₀ := by
  let F₁ : ℝ → ℝ → E → E := fun q s x ↦ (q * s) • x
  have hcont : Continuous (uncurry (F₁ p)) :=
    (continuous_const.mul continuous_fst).smul continuous_snd
  have hlip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ s x y, ‖F₁ p s x - F₁ p s y‖ ≤ K s * ‖x - y‖ :=
    ⟨fun s ↦ |p * s|, continuous_abs.comp (continuous_const.mul continuous_id),
      fun s x y ↦ by simp only [F₁, ← smul_sub, norm_smul, Real.norm_eq_abs, le_refl]⟩
  refine (eq_nonautFlow (F := F₁) (p := p) (γ := fun s ↦ Real.exp (p * (s ^ 2 - t₀ ^ 2) / 2) • x₀)
    hcont hlip (by simp) (fun s ↦ ?_) t).symm
  have hquad : HasDerivAt (fun r : ℝ ↦ p * (r ^ 2 - t₀ ^ 2) / 2) (p * s) s := by
    have hp2 : HasDerivAt (fun r : ℝ ↦ r ^ 2 - t₀ ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).sub_const (t₀ ^ 2)
    exact ((hp2.const_mul p).div_const 2).congr_deriv (by ring)
  exact (hquad.exp.smul_const x₀).congr_deriv (by
    change (Real.exp (p * (s ^ 2 - t₀ ^ 2) / 2) * (p * s)) • x₀ =
      (p * s) • Real.exp (p * (s ^ 2 - t₀ ^ 2) / 2) • x₀
    rw [mul_smul, smul_comm (p * s)])

end Examples

end PaperLib.Dynamics
