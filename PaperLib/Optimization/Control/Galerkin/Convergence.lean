module

public import PaperLib.Optimization.Control.Galerkin.SpectralProjection
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Semigroups.Multiplication.Lp.Basic

import PaperLib.Analysis.PrimitiveEquations.IntegralGronwall
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Convergence and Error Estimates for Spectral Galerkin Optimal Control

This module establishes the mild-solution theory, Grönwall state error estimates, uniform-in-control
tail vanishing, uniform-in-control state convergence, optimal value convergence, and optimal control
error estimates for spectral Galerkin approximations of semilinear Hilbert-space optimal control
problems, following Chekroun, Kröner, and Liu:

1. **Admissible controls, mild solutions, and cost functionals**:
   `OptimalControl.IsBoundedAdmissibleControl`, `OptimalControl.IsAbstractMildSolution`,
   `OptimalControl.IsGalerkinMildSolution`, `OptimalControl.abstractControlCost`, and ODE-to-mild
   equivalence `OptimalControl.isGalerkinMildSolution_of_hasDerivAt`.
2. **Grönwall Galerkin state error estimates**: projected state error bound
   `OptimalControl.norm_galerkin_sub_proj_le` and $L^1$-to-$L^2$ state error bound
   `OptimalControl.integral_norm_galerkin_sub_le`.
3. **Uniform tail vanishing and uniform-in-control state convergence**: pointwise tail bound
   `OptimalControl.norm_galerkinProjPerp_mildSolution_le`, uniform-in-control tail vanishing
   `OptimalControl.tendsto_sup_norm_galerkinProjPerp_mildSolution`, and uniform-in-control Galerkin
   state convergence `OptimalControl.tendsto_sup_norm_galerkin_sub_mildSolution`.
4. **Optimal control cost and control error estimates**: cost perturbation estimate
   `OptimalControl.abs_abstractControlCost_sub_galerkin_le`, local-growth optimal control error
   estimate `OptimalControl.galerkin_optimalControl_error_estimate`, unconditional optimal value
   convergence `OptimalControl.tendsto_galerkin_optimalValue`, and optimal control convergence
   `OptimalControl.tendsto_galerkin_optimalControl`.
5. **Infinite-dimensional $\ell^2(\mathbb{N})$ non-vacuity witness**:
   `OptimalControl.witness_galerkinApproximation_lpTwo`, instantiating the framework on the
   dissipative diagonal multiplication semigroup with multiplier `k ↦ k + 1` on
   `lp (fun _ : ℕ ↦ ℝ) 2` and a genuinely infinite-dimensional initial datum `y₀ k = (1 / 2) ^ k`
   whose complementary projections `galerkinProjPerp e N y₀` are nonzero for every `N`.

## Main declarations

- `OptimalControl.IsBoundedAdmissibleControl`, `OptimalControl.IsAbstractMildSolution`,
  `OptimalControl.IsGalerkinMildSolution`, `OptimalControl.abstractControlCost`.
- `OptimalControl.isGalerkinMildSolution_of_hasDerivAt`.
- `OptimalControl.norm_galerkin_sub_proj_le`, `OptimalControl.integral_norm_galerkin_sub_le`.
- `OptimalControl.norm_galerkinProjPerp_mildSolution_le`,
  `OptimalControl.tendsto_sup_norm_galerkinProjPerp_mildSolution`,
  `OptimalControl.tendsto_sup_norm_galerkin_sub_mildSolution`.
- `OptimalControl.abs_abstractControlCost_sub_galerkin_le`,
  `OptimalControl.galerkin_optimalControl_error_estimate`,
  `OptimalControl.tendsto_galerkin_optimalValue`,
  `OptimalControl.tendsto_galerkin_optimalControl`.
- `OptimalControl.witness_galerkinApproximation_lpTwo`.

## References

- M. D. Chekroun, A. Kröner, and H. Liu, *Galerkin approximations of nonlinear optimal control
  problems in Hilbert spaces*, Electronic Journal of Differential Equations **2017** (2017),
  no. 189, 1–40.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace OptimalControl

/-! ### 1. Admissible Controls, Mild Solutions, and Cost Functionals -/

section AdmissibleControl

variable {V : Type*} [SeminormedAddCommGroup V]

/-- A control `u : ℝ → V` is admissible for exponent `q` on `(0, T]` with values in `U : Set V`
when `u ∈ L^q(0, T; V)` and `u(s) ∈ U` for almost every `s ∈ (0, T]`. -/
def IsBoundedAdmissibleControl (T : ℝ) (q : ℝ≥0∞) (U : Set V) (u : ℝ → V) : Prop :=
  MemLp u q (volume.restrict (Set.Ioc 0 T)) ∧ ∀ᵐ s ∂volume.restrict (Set.Ioc 0 T), u s ∈ U

lemma isBoundedAdmissibleControl_def (T : ℝ) (q : ℝ≥0∞) (U : Set V) (u : ℝ → V) :
    IsBoundedAdmissibleControl T q U u =
      (MemLp u q (volume.restrict (Set.Ioc 0 T)) ∧
        ∀ᵐ s ∂volume.restrict (Set.Ioc 0 T), u s ∈ U) := rfl

lemma isBoundedAdmissibleControl_iff {T : ℝ} {q : ℝ≥0∞} {U : Set V} {u : ℝ → V} :
    IsBoundedAdmissibleControl T q U u ↔
      MemLp u q (volume.restrict (Set.Ioc 0 T)) ∧
        ∀ᵐ s ∂volume.restrict (Set.Ioc 0 T), u s ∈ U := Iff.rfl

end AdmissibleControl

section AbstractMildSolution

variable {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Mild solution of the semilinear abstract Cauchy problem `y' = A y + F(y) + C(u)`, `y(0) = y₀`
on `[0, T]`. -/
def IsAbstractMildSolution (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (F : H → H) (C : V → H) (T : ℝ) (y₀ : H) (u : ℝ → V) (y : ℝ → H) : Prop :=
  0 ≤ T ∧ ContinuousOn y (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc 0 T,
      IntervalIntegrable (fun s ↦ S.realOperator (t - s) (F (y s))) volume 0 t ∧
      IntervalIntegrable (fun s ↦ S.realOperator (t - s) (C (u s))) volume 0 t ∧
      y t = S.realOperator t y₀ +
        (∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F (y s))) +
        ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (C (u s))

lemma isAbstractMildSolution_def (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (F : H → H) (C : V → H) (T : ℝ) (y₀ : H) (u : ℝ → V) (y : ℝ → H) :
    IsAbstractMildSolution S F C T y₀ u y =
      (0 ≤ T ∧ ContinuousOn y (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T,
          IntervalIntegrable (fun s ↦ S.realOperator (t - s) (F (y s))) volume 0 t ∧
          IntervalIntegrable (fun s ↦ S.realOperator (t - s) (C (u s))) volume 0 t ∧
          y t = S.realOperator t y₀ +
            (∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F (y s))) +
            ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (C (u s))) := rfl

lemma isAbstractMildSolution_iff {S : TauCeti.Semigroups.StronglyContinuousSemigroup H}
    {F : H → H} {C : V → H} {T : ℝ} {y₀ : H} {u : ℝ → V} {y : ℝ → H} :
    IsAbstractMildSolution S F C T y₀ u y ↔
      0 ≤ T ∧ ContinuousOn y (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T,
          IntervalIntegrable (fun s ↦ S.realOperator (t - s) (F (y s))) volume 0 t ∧
          IntervalIntegrable (fun s ↦ S.realOperator (t - s) (C (u s))) volume 0 t ∧
          y t = S.realOperator t y₀ +
            (∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F (y s))) +
            ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (C (u s)) := Iff.rfl

end AbstractMildSolution

section GalerkinMildSolution

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Mild solution of the `N`-mode Galerkin system
`y_N' = L_N y_N + Π_N F(y_N) + Π_N C(u)`, `y_N(0) = Π_N y₀` on `[0, T]`. -/
def IsGalerkinMildSolution (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ)
    (F : H → H) (C : V → H) (T : ℝ) (y₀ : H) (u : ℝ → V) (yN : ℝ → H) : Prop :=
  0 ≤ T ∧ ContinuousOn yN (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc 0 T,
      IntervalIntegrable (fun s ↦ galerkinFlow e β N (t - s) (F (yN s))) volume 0 t ∧
      IntervalIntegrable (fun s ↦ galerkinFlow e β N (t - s) (C (u s))) volume 0 t ∧
      yN t = galerkinFlow e β N t y₀ +
        (∫ s in (0 : ℝ)..t, galerkinFlow e β N (t - s) (F (yN s))) +
        ∫ s in (0 : ℝ)..t, galerkinFlow e β N (t - s) (C (u s))

lemma isGalerkinMildSolution_def (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ)
    (F : H → H) (C : V → H) (T : ℝ) (y₀ : H) (u : ℝ → V) (yN : ℝ → H) :
    IsGalerkinMildSolution e β N F C T y₀ u yN =
      (0 ≤ T ∧ ContinuousOn yN (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T,
          IntervalIntegrable (fun s ↦ galerkinFlow e β N (t - s) (F (yN s))) volume 0 t ∧
          IntervalIntegrable (fun s ↦ galerkinFlow e β N (t - s) (C (u s))) volume 0 t ∧
          yN t = galerkinFlow e β N t y₀ +
            (∫ s in (0 : ℝ)..t, galerkinFlow e β N (t - s) (F (yN s))) +
            ∫ s in (0 : ℝ)..t, galerkinFlow e β N (t - s) (C (u s))) := rfl

lemma isGalerkinMildSolution_iff {e : HilbertBasis ℕ ℝ H} {β : ℕ → ℝ} {N : ℕ}
    {F : H → H} {C : V → H} {T : ℝ} {y₀ : H} {u : ℝ → V} {yN : ℝ → H} :
    IsGalerkinMildSolution e β N F C T y₀ u yN ↔
      0 ≤ T ∧ ContinuousOn yN (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T,
          IntervalIntegrable (fun s ↦ galerkinFlow e β N (t - s) (F (yN s))) volume 0 t ∧
          IntervalIntegrable (fun s ↦ galerkinFlow e β N (t - s) (C (u s))) volume 0 t ∧
          yN t = galerkinFlow e β N t y₀ +
            (∫ s in (0 : ℝ)..t, galerkinFlow e β N (t - s) (F (yN s))) +
            ∫ s in (0 : ℝ)..t, galerkinFlow e β N (t - s) (C (u s)) := Iff.rfl

end GalerkinMildSolution

section ControlCost

variable {H V : Type*}

/-- Integral optimal control cost `J(y, u) = ∫_0^T (G(y(s)) + E(u(s))) ds`. -/
def abstractControlCost (G : H → ℝ) (E : V → ℝ) (T : ℝ) (y : ℝ → H) (u : ℝ → V) : ℝ :=
  ∫ s in (0 : ℝ)..T, (G (y s) + E (u s))

lemma abstractControlCost_def (G : H → ℝ) (E : V → ℝ) (T : ℝ) (y : ℝ → H) (u : ℝ → V) :
    abstractControlCost G E T y u = ∫ s in (0 : ℝ)..T, (G (y s) + E (u s)) := rfl

@[simp, grind =]
lemma abstractControlCost_apply (G : H → ℝ) (E : V → ℝ) (T : ℝ) (y : ℝ → H) (u : ℝ → V) :
    abstractControlCost G E T y u = ∫ s in (0 : ℝ)..T, (G (y s) + E (u s)) := rfl

end ControlCost

section OdeToMild

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Any differentiable solution of the Galerkin ODE
`y_N'(t) = L_N y_N(t) + Π_N F(y_N(t)) + Π_N C(u(t))` in `galerkinSubspace e N` with initial value
`y_N(0) = Π_N y₀` satisfies the variation-of-constants formula `IsGalerkinMildSolution`. -/
theorem isGalerkinMildSolution_of_hasDerivAt (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ)
    {F : H → H} {C : V → H} {T : ℝ} (hT : 0 ≤ T) {y₀ : H} {u : ℝ → V} {yN : ℝ → H}
    (hmem : ∀ t ∈ Set.Icc 0 T, yN t ∈ galerkinSubspace e N)
    (hinit : yN 0 = galerkinProj e N y₀)
    (hcont : ContinuousOn yN (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt yN
        (galerkinGen e β N (yN t) + galerkinProj e N (F (yN t)) + galerkinProj e N (C (u t))) t)
    (hFint : ∀ t ∈ Set.Icc 0 T,
      IntervalIntegrable (fun s ↦ galerkinFlow e β N (t - s) (F (yN s))) volume 0 t)
    (hCint : ∀ t ∈ Set.Icc 0 T,
      IntervalIntegrable (fun s ↦ galerkinFlow e β N (t - s) (C (u s))) volume 0 t) :
    IsGalerkinMildSolution e β N F C T y₀ u yN := by
  refine ⟨hT, hcont, fun t ht ↦ ⟨hFint t ht, hCint t ht, ?_⟩⟩
  let g : ℝ → H := fun s ↦ galerkinFlow e β N (t - s) (yN s)
  have hg_cont : ContinuousOn g (Set.Icc 0 t) := by
    have hfun :
        g = fun s ↦ ∑ k ∈ Finset.range N, (Real.exp (β k * (t - s)) * ⟪e k, yN s⟫_ℝ) • e k := by
      funext s; exact galerkinFlow_apply e β N (t - s) (yN s)
    rw [hfun]
    refine continuousOn_finsetSum _ fun k _ ↦ ?_
    have h1 : ContinuousOn (fun s ↦ Real.exp (β k * (t - s))) (Set.Icc 0 t) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
    have h2 : ContinuousOn (fun s ↦ ⟪e k, yN s⟫_ℝ) (Set.Icc 0 t) :=
      (innerSL ℝ (e k)).continuous.comp_continuousOn (hcont.mono (Set.Icc_subset_Icc_right ht.2))
    exact (h1.mul h2).smul continuousOn_const
  have hg_deriv : ∀ s ∈ Set.Ioo 0 t,
      HasDerivAt g
        (galerkinFlow e β N (t - s) (F (yN s)) + galerkinFlow e β N (t - s) (C (u s))) s := by
    intro s hs
    have hsT : s ∈ Set.Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hfun :
        g = fun r ↦ ∑ k ∈ Finset.range N, (Real.exp (β k * (t - r)) * ⟪e k, yN r⟫_ℝ) • e k := by
      funext r; exact galerkinFlow_apply e β N (t - r) (yN r)
    rw [hfun]
    have hsum_d : HasDerivAt
        (fun r ↦ ∑ k ∈ Finset.range N, (Real.exp (β k * (t - r)) * ⟪e k, yN r⟫_ℝ) • e k)
        (∑ k ∈ Finset.range N,
          ((Real.exp (β k * (t - s)) * (-β k)) * ⟪e k, yN s⟫_ℝ +
            Real.exp (β k * (t - s)) *
              ⟪e k, galerkinGen e β N (yN s) + galerkinProj e N (F (yN s)) +
                galerkinProj e N (C (u s))⟫_ℝ) • e k) s := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hexp : HasDerivAt (fun r ↦ Real.exp (β k * (t - r)))
          (Real.exp (β k * (t - s)) * (-β k)) s := by
        have hlin : HasDerivAt (fun r ↦ β k * (t - r)) (-β k) s := by
          have h := ((hasDerivAt_const s t).fun_sub (hasDerivAt_id s)).const_mul (β k)
          simpa using h
        exact hlin.exp
      have hyk : HasDerivAt (fun r ↦ ⟪e k, yN r⟫_ℝ)
          ⟪e k, galerkinGen e β N (yN s) + galerkinProj e N (F (yN s)) +
            galerkinProj e N (C (u s))⟫_ℝ s :=
        ((innerSL ℝ (e k)).hasFDerivAt.comp_hasDerivAt s (hderiv s hsT))
      exact (hexp.mul hyk).smul_const (e k)
    refine hsum_d.congr_deriv ?_
    rw [galerkinFlow_apply, galerkinFlow_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k < N := Finset.mem_range.mp hk
    simp only [inner_add_right, inner_eigenvec_galerkinGen, inner_eigenvec_galerkinProj, hkN,
      ↓reduceIte, ← add_smul]
    congr 1; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hg_cont hg_deriv
    ((hFint t ht).add (hCint t ht))
  rw [intervalIntegral.integral_add (hFint t ht) (hCint t ht)] at hftc
  have hgt : g t = yN t := by
    simp only [g, sub_self, galerkinFlow_zero]
    exact galerkinProj_eq_self_of_mem e (hmem t ht)
  have hg0 : g 0 = galerkinFlow e β N t y₀ := by
    simp only [g, sub_zero, hinit, galerkinFlow_galerkinProj]
  rw [hgt, hg0] at hftc
  rw [add_assoc]
  exact eq_add_of_sub_eq' hftc.symm

end OdeToMild

/-! ### 2. Grönwall Galerkin State Error Estimates -/

/-- Post-composition of an interval-integrable function with a continuous linear map remains
interval-integrable. -/
private lemma intervalIntegrable_clm_comp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a b : ℝ} {f : ℝ → H} (L : H →L[ℝ] H) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun s ↦ L (f s)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

section GronwallError

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Scalar $L^1$-to-$L^2$ Cauchy–Schwarz inequality on `[0, T]`:
`∫_0^T f(s) ds ≤ √T * √(∫_0^T f(s)² ds)` for nonnegative continuous `f`. -/
private lemma integral_le_sqrt_mul_sqrt_integral_sq {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf_cont : ContinuousOn f (Set.Icc 0 T)) (hf_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ f s) :
    (∫ s in (0 : ℝ)..T, f s) ≤ Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, f s ^ 2) := by
  have hint1 : IntervalIntegrable f volume 0 T := hf_cont.intervalIntegrable_of_Icc hT
  have hint2 : IntervalIntegrable (fun s ↦ f s ^ 2) volume 0 T :=
    (hf_cont.pow 2).intervalIntegrable_of_Icc hT
  have hsq_nn : 0 ≤ ∫ s in (0 : ℝ)..T, f s ^ 2 :=
    intervalIntegral.integral_nonneg hT fun s _ ↦ sq_nonneg (f s)
  have h1_nn : 0 ≤ ∫ s in (0 : ℝ)..T, f s :=
    intervalIntegral.integral_nonneg hT hf_nn
  have hquad : ∀ c : ℝ,
      0 ≤ c ^ 2 * T - 2 * c * (∫ s in (0 : ℝ)..T, f s) + (∫ s in (0 : ℝ)..T, f s ^ 2) := by
    intro c
    have h0 : 0 ≤ ∫ s in (0 : ℝ)..T, (c - f s) ^ 2 :=
      intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
    have hexpand : (fun s ↦ (c - f s) ^ 2) = fun s ↦ (c ^ 2 - 2 * c * f s) + f s ^ 2 := by
      funext s; ring
    rw [hexpand, intervalIntegral.integral_add
      ((intervalIntegrable_const).sub (hint1.const_mul (2 * c))) hint2,
      intervalIntegral.integral_sub intervalIntegrable_const (hint1.const_mul (2 * c)),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul] at h0
    linarith
  have hdisc : (∫ s in (0 : ℝ)..T, f s) ^ 2 ≤ T * (∫ s in (0 : ℝ)..T, f s ^ 2) := by
    rcases hT.eq_or_lt with rfl | hTpos
    · simp
    · have hspec := hquad ((∫ s in (0 : ℝ)..T, f s) / T)
      have hTne : T ≠ 0 := hTpos.ne'
      have hsimp : ((∫ s in (0 : ℝ)..T, f s) / T) ^ 2 * T -
          2 * ((∫ s in (0 : ℝ)..T, f s) / T) * (∫ s in (0 : ℝ)..T, f s) =
          -((∫ s in (0 : ℝ)..T, f s) ^ 2 / T) := by
        field_simp [hTne]; ring
      rw [hsimp] at hspec
      have hdiv : (∫ s in (0 : ℝ)..T, f s) ^ 2 / T ≤ ∫ s in (0 : ℝ)..T, f s ^ 2 := by linarith
      have hmul := (div_le_iff₀ hTpos).mp hdiv
      linarith
  have hprod : (∫ s in (0 : ℝ)..T, f s) ^ 2 ≤
      (Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, f s ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hT, Real.sq_sqrt hsq_nn]
    exact hdisc
  have hrhs_nn : 0 ≤ Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, f s ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

/-- Grönwall projected state error estimate: comparing a mild solution `y` and its `N`-mode
Galerkin mild solution `y_N` under common control `u` and ball-Lipschitz nonlinearity `F`. -/
theorem norm_galerkin_sub_proj_le (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (e : HilbertBasis ℕ ℝ H) {β : ℕ → ℝ} (hβ : Antitone β)
    (heig : ∀ k, ∃ hk : e k ∈ S.domain,
      S.generator ⟨e k, by rw [S.generator_domain]; exact hk⟩ = β k • e k)
    (N : ℕ) {F : H → H} {C : V → H} {T R L_F : ℝ}
    {y₀ : H} {u : ℝ → V} {y yN : ℝ → H}
    (hy : IsAbstractMildSolution S F C T y₀ u y)
    (hyN : IsGalerkinMildSolution e β N F C T y₀ u yN)
    (hyR : ∀ t ∈ Set.Icc 0 T, ‖y t‖ ≤ R) (hyNR : ∀ t ∈ Set.Icc 0 T, ‖yN t‖ ≤ R)
    (hL_F : 0 ≤ L_F) (hLip : IsBallLipschitzOn F R L_F) :
    let M_T := Real.exp (max (β 0) 0 * T)
    ∀ t ∈ Set.Icc 0 T,
      ‖yN t - galerkinProj e N (y t)‖ ≤
        (M_T * L_F * Real.exp (M_T * L_F * T)) *
          ∫ s in (0 : ℝ)..t, ‖galerkinProjPerp e N (y s)‖ := by
  intro M_T t ht
  have hT : 0 ≤ T := hy.1
  have hM_nn : 0 ≤ M_T := Real.exp_nonneg _
  have hK_nn : 0 ≤ M_T * L_F := mul_nonneg hM_nn hL_F
  let z : ℝ → ℝ := fun s ↦ ‖yN s - galerkinProj e N (y s)‖
  let b : ℝ → ℝ := fun s ↦ M_T * L_F * ‖galerkinProjPerp e N (y s)‖
  have hz_cont : ContinuousOn z (Set.Icc 0 T) :=
    (hyN.2.1.sub ((galerkinProj e N).continuous.comp_continuousOn hy.2.1)).norm
  have hb_cont : ContinuousOn b (Set.Icc 0 T) :=
    continuousOn_const.mul ((galerkinProjPerp e N).continuous.comp_continuousOn hy.2.1).norm
  have hz0 : z 0 = 0 := by
    have h0mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
    have hy0 := (hy.2.2 0 h0mem).2.2
    have hyN0 := (hyN.2.2 0 h0mem).2.2
    simp only [intervalIntegral.integral_same, add_zero, S.realOperator_zero_apply,
      galerkinFlow_zero] at hy0 hyN0
    simp [z, hy0, hyN0]
  have hineq : ∀ r ∈ Set.Icc 0 T,
      z r + (∫ _s in Set.Ioo 0 r, (0 : ℝ)) ≤
        z 0 + (∫ s in Set.Ioo 0 r, b s) + ∫ s in Set.Ioo 0 r, (M_T * L_F) * z s := by
    intro r hr
    rw [MeasureTheory.integral_zero, add_zero, hz0, zero_add]
    obtain ⟨hF_y, hC_y, hy_eq⟩ := hy.2.2 r hr
    obtain ⟨hF_yN, hC_yN, hyN_eq⟩ := hyN.2.2 r hr
    have hproj_y : galerkinProj e N (y r) =
        galerkinFlow e β N r y₀ +
          (∫ s in (0 : ℝ)..r, galerkinFlow e β N (r - s) (F (y s))) +
          ∫ s in (0 : ℝ)..r, galerkinFlow e β N (r - s) (C (u s)) := by
      rw [hy_eq, map_add, map_add,
        galerkinProj_comp_realOperator S e β heig N hr.1 y₀,
        ← (galerkinProj e N).intervalIntegral_comp_comm hF_y,
        ← (galerkinProj e N).intervalIntegral_comp_comm hC_y]
      have hF_congr : (∫ s in (0 : ℝ)..r, galerkinProj e N (S.realOperator (r - s) (F (y s)))) =
          ∫ s in (0 : ℝ)..r, galerkinFlow e β N (r - s) (F (y s)) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le hr.1] at hs
          exact galerkinProj_comp_realOperator S e β heig N (sub_nonneg.mpr hs.2) (F (y s))
      have hC_congr : (∫ s in (0 : ℝ)..r, galerkinProj e N (S.realOperator (r - s) (C (u s)))) =
          ∫ s in (0 : ℝ)..r, galerkinFlow e β N (r - s) (C (u s)) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le hr.1] at hs
          exact galerkinProj_comp_realOperator S e β heig N (sub_nonneg.mpr hs.2) (C (u s))
      rw [hF_congr, hC_congr]
    have hF_proj_int :
        IntervalIntegrable (fun s ↦ galerkinFlow e β N (r - s) (F (y s))) volume 0 r := by
      refine (intervalIntegrable_clm_comp (galerkinProj e N) hF_y).congr ?_
      intro s hs
      rw [Set.uIoc_of_le hr.1] at hs
      exact galerkinProj_comp_realOperator S e β heig N (sub_nonneg.mpr hs.2) (F (y s))
    have hdiff : yN r - galerkinProj e N (y r) =
        ∫ s in (0 : ℝ)..r, galerkinFlow e β N (r - s) (F (yN s) - F (y s)) := by
      rw [hyN_eq, hproj_y]
      have hcancel :
          (galerkinFlow e β N r y₀ +
            (∫ s in (0 : ℝ)..r, galerkinFlow e β N (r - s) (F (yN s))) +
            ∫ s in (0 : ℝ)..r, galerkinFlow e β N (r - s) (C (u s))) -
          (galerkinFlow e β N r y₀ +
            (∫ s in (0 : ℝ)..r, galerkinFlow e β N (r - s) (F (y s))) +
            ∫ s in (0 : ℝ)..r, galerkinFlow e β N (r - s) (C (u s))) =
          (∫ s in (0 : ℝ)..r, galerkinFlow e β N (r - s) (F (yN s))) -
            ∫ s in (0 : ℝ)..r, galerkinFlow e β N (r - s) (F (y s)) := by abel
      rw [hcancel, ← intervalIntegral.integral_sub hF_yN hF_proj_int]
      exact intervalIntegral.integral_congr fun _ _ ↦ (map_sub _ _ _).symm
    have hnorm_le :
        z r ≤ ∫ s in (0 : ℝ)..r, ‖galerkinFlow e β N (r - s) (F (yN s) - F (y s))‖ := by
      change ‖yN r - galerkinProj e N (y r)‖ ≤ _
      rw [hdiff]
      exact intervalIntegral.norm_integral_le_integral_norm hr.1
    have hrhs_int : IntervalIntegrable (fun s ↦ b s + M_T * L_F * z s) volume 0 r :=
      ((hb_cont.mono (Set.Icc_subset_Icc_right hr.2)).add
        (continuousOn_const.mul
          (hz_cont.mono (Set.Icc_subset_Icc_right hr.2)))).intervalIntegrable_of_Icc hr.1
    have hmono : (∫ s in (0 : ℝ)..r, ‖galerkinFlow e β N (r - s) (F (yN s) - F (y s))‖) ≤
        ∫ s in (0 : ℝ)..r, (b s + M_T * L_F * z s) := by
      refine intervalIntegral.integral_mono_on hr.1
        ((hF_yN.sub hF_proj_int).congr (fun _ _ ↦ (map_sub _ _ _).symm)).norm hrhs_int
        fun s hs ↦ ?_
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans hr.2⟩
      have hrs : 0 ≤ r - s := sub_nonneg.mpr hs.2
      have hflow : ‖galerkinFlow e β N (r - s)‖ ≤ M_T := by
        refine (norm_galerkinFlow_le e hβ N hrs).trans ?_
        apply Real.exp_le_exp.mpr
        calc β 0 * (r - s)
            ≤ max (β 0) 0 * (r - s) := mul_le_mul_of_nonneg_right (le_max_left _ _) hrs
          _ ≤ max (β 0) 0 * T :=
              mul_le_mul_of_nonneg_left (by linarith [hs.1, hr.2]) (le_max_right _ _)
      have htri : ‖yN s - y s‖ ≤ z s + ‖galerkinProjPerp e N (y s)‖ := by
        have hdecomp :
            yN s - y s = (yN s - galerkinProj e N (y s)) - galerkinProjPerp e N (y s) := by
          rw [galerkinProjPerp_apply]; abel
        rw [hdecomp]
        exact norm_sub_le _ _
      calc ‖galerkinFlow e β N (r - s) (F (yN s) - F (y s))‖
          ≤ ‖galerkinFlow e β N (r - s)‖ * ‖F (yN s) - F (y s)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M_T * (L_F * ‖yN s - y s‖) :=
            mul_le_mul hflow (hLip (yN s) (y s) (hyNR s hsT) (hyR s hsT)) (norm_nonneg _) hM_nn
        _ = M_T * L_F * ‖yN s - y s‖ := by ring
        _ ≤ M_T * L_F * (z s + ‖galerkinProjPerp e N (y s)‖) :=
            mul_le_mul_of_nonneg_left htri hK_nn
        _ = b s + M_T * L_F * z s := by dsimp [b]; ring
    have hsplit_int : (∫ s in (0 : ℝ)..r, (b s + M_T * L_F * z s)) =
        (∫ s in Set.Ioo 0 r, b s) + ∫ s in Set.Ioo 0 r, M_T * L_F * z s := by
      rw [intervalIntegral.integral_add
        ((hb_cont.mono (Set.Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1)
        (((hz_cont.mono (Set.Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1).const_mul
          (M_T * L_F)),
        intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    linarith [hnorm_le.trans hmono]
  have hz_bdd : ∀ r ∈ Set.Icc 0 T, z r ≤ 2 * R := fun r hr ↦ by
    calc z r ≤ ‖yN r‖ + ‖galerkinProj e N (y r)‖ := norm_sub_le _ _
      _ ≤ R + 1 * R := by
          gcongr
          · exact hyNR r hr
          · exact ((galerkinProj e N).le_opNorm (y r)).trans
              (mul_le_mul (norm_galerkinProj_le_one e N) (hyR r hr) (norm_nonneg _) zero_le_one)
      _ = 2 * R := by ring
  have hgron := TauCeti.PDE.gronwall_integral_with_dissipation
    (y := z) (d := fun _ ↦ 0) (a := fun _ ↦ M_T * L_F) (b := b) (T := T) (M := 2 * R)
    hz_bdd (fun _ _ ↦ le_rfl) (fun _ _ ↦ hK_nn)
    (fun _ _ ↦ mul_nonneg hK_nn (norm_nonneg _))
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) hb_cont.integrableOn_Icc
    (continuousOn_const.mul hz_cont).integrableOn_Icc hineq t ht
  rw [MeasureTheory.integral_zero, add_zero, hz0, zero_add, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioo_of_le ht.1, sub_zero] at hgron
  have hb_eq :
      (∫ s in Set.Ioo 0 t, b s) = M_T * L_F * ∫ s in (0 : ℝ)..t, ‖galerkinProjPerp e N (y s)‖ := by
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  rw [hb_eq] at hgron
  have hexp_le : Real.exp (t * (M_T * L_F)) ≤ Real.exp (M_T * L_F * T) :=
    Real.exp_le_exp.mpr (by nlinarith [ht.2])
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖galerkinProjPerp e N (y s)‖ :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
  calc ‖yN t - galerkinProj e N (y t)‖
      ≤ (M_T * L_F * ∫ s in (0 : ℝ)..t, ‖galerkinProjPerp e N (y s)‖) *
          Real.exp (t * (M_T * L_F)) := hgron
    _ ≤ (M_T * L_F * ∫ s in (0 : ℝ)..t, ‖galerkinProjPerp e N (y s)‖) *
          Real.exp (M_T * L_F * T) :=
        mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hK_nn hint_nn)
    _ = (M_T * L_F * Real.exp (M_T * L_F * T)) *
          ∫ s in (0 : ℝ)..t, ‖galerkinProjPerp e N (y s)‖ := by ring

/-- $L^1$-to-$L^2$ Galerkin state error bound on `[0, T]`:
`∫_0^T ‖y_N(t) - y(t)‖ dt ≤ (√T + γ T) * √(∫_0^T ‖Π_N^⊥ y(t)‖² dt)`, where
`γ = M_T L_F exp(M_T L_F T) √T`. -/
theorem integral_norm_galerkin_sub_le (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (e : HilbertBasis ℕ ℝ H) {β : ℕ → ℝ} (hβ : Antitone β)
    (heig : ∀ k, ∃ hk : e k ∈ S.domain,
      S.generator ⟨e k, by rw [S.generator_domain]; exact hk⟩ = β k • e k)
    (N : ℕ) {F : H → H} {C : V → H} {T R L_F : ℝ}
    {y₀ : H} {u : ℝ → V} {y yN : ℝ → H}
    (hy : IsAbstractMildSolution S F C T y₀ u y)
    (hyN : IsGalerkinMildSolution e β N F C T y₀ u yN)
    (hyR : ∀ t ∈ Set.Icc 0 T, ‖y t‖ ≤ R) (hyNR : ∀ t ∈ Set.Icc 0 T, ‖yN t‖ ≤ R)
    (hL_F : 0 ≤ L_F) (hLip : IsBallLipschitzOn F R L_F) :
    let M_T := Real.exp (max (β 0) 0 * T)
    let γ := M_T * L_F * Real.exp (M_T * L_F * T) * Real.sqrt T
    (∫ t in (0 : ℝ)..T, ‖yN t - y t‖) ≤
      (Real.sqrt T + γ * T) * Real.sqrt (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y t)‖ ^ 2) := by
  intro M_T γ
  have hT : 0 ≤ T := hy.1
  have hperp_cont : ContinuousOn (fun s ↦ ‖galerkinProjPerp e N (y s)‖) (Set.Icc 0 T) :=
    ((galerkinProjPerp e N).continuous.comp_continuousOn hy.2.1).norm
  have hperp_int : IntervalIntegrable (fun s ↦ ‖galerkinProjPerp e N (y s)‖) volume 0 T :=
    hperp_cont.intervalIntegrable_of_Icc hT
  have hdiff_int : IntervalIntegrable (fun t ↦ ‖yN t - y t‖) volume 0 T :=
    (hyN.2.1.sub hy.2.1).norm.intervalIntegrable_of_Icc hT
  have hproj_int : IntervalIntegrable (fun t ↦ ‖yN t - galerkinProj e N (y t)‖) volume 0 T :=
    (hyN.2.1.sub
      ((galerkinProj e N).continuous.comp_continuousOn hy.2.1)).norm.intervalIntegrable_of_Icc hT
  have htri : (∫ t in (0 : ℝ)..T, ‖yN t - y t‖) ≤
      (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y t)‖) +
        ∫ t in (0 : ℝ)..T, ‖yN t - galerkinProj e N (y t)‖ := by
    rw [← intervalIntegral.integral_add hperp_int hproj_int]
    refine intervalIntegral.integral_mono_on hT hdiff_int (hperp_int.add hproj_int) fun t _ ↦ ?_
    have hdecomp : yN t - y t = (yN t - galerkinProj e N (y t)) - galerkinProjPerp e N (y t) := by
      rw [galerkinProjPerp_apply]; abel
    rw [hdecomp, add_comm]
    exact norm_sub_le _ _
  have hcs : (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y t)‖) ≤
      Real.sqrt T * Real.sqrt (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y t)‖ ^ 2) :=
    integral_le_sqrt_mul_sqrt_integral_sq hT hperp_cont fun _ _ ↦ norm_nonneg _
  have hgron := norm_galerkin_sub_proj_le S e hβ heig N hy hyN hyR hyNR hL_F hLip
  set K := M_T * L_F * Real.exp (M_T * L_F * T)
  have hK_nn : 0 ≤ K := by positivity
  have hproj_bound : (∫ t in (0 : ℝ)..T, ‖yN t - galerkinProj e N (y t)‖) ≤
      (γ * T) * Real.sqrt (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y t)‖ ^ 2) := by
    have hpt : ∀ t ∈ Set.Icc 0 T,
        ‖yN t - galerkinProj e N (y t)‖ ≤
          γ * Real.sqrt (∫ s in (0 : ℝ)..T, ‖galerkinProjPerp e N (y s)‖ ^ 2) := by
      intro t ht
      have hmono_t : (∫ s in (0 : ℝ)..t, ‖galerkinProjPerp e N (y s)‖) ≤
          ∫ s in (0 : ℝ)..T, ‖galerkinProjPerp e N (y s)‖ := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hT]
        exact setIntegral_mono_set
          (hperp_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (ae_of_all _ fun _ ↦ norm_nonneg _)
          (Set.Ioc_subset_Ioc_right ht.2).eventuallySubset
      calc ‖yN t - galerkinProj e N (y t)‖
          ≤ K * ∫ s in (0 : ℝ)..t, ‖galerkinProjPerp e N (y s)‖ := hgron t ht
        _ ≤ K * ∫ s in (0 : ℝ)..T, ‖galerkinProjPerp e N (y s)‖ :=
            mul_le_mul_of_nonneg_left hmono_t hK_nn
        _ ≤ K * (Real.sqrt T *
              Real.sqrt (∫ s in (0 : ℝ)..T, ‖galerkinProjPerp e N (y s)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs hK_nn
        _ = γ * Real.sqrt (∫ s in (0 : ℝ)..T, ‖galerkinProjPerp e N (y s)‖ ^ 2) := by
            dsimp [γ, K]; ring
    calc (∫ t in (0 : ℝ)..T, ‖yN t - galerkinProj e N (y t)‖)
        ≤ ∫ _t in (0 : ℝ)..T,
            γ * Real.sqrt (∫ s in (0 : ℝ)..T, ‖galerkinProjPerp e N (y s)‖ ^ 2) :=
          intervalIntegral.integral_mono_on hT hproj_int intervalIntegrable_const hpt
      _ = (γ * T) * Real.sqrt (∫ s in (0 : ℝ)..T, ‖galerkinProjPerp e N (y s)‖ ^ 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
  linarith

end GronwallError

/-! ### 3. Uniform Tail Vanishing and Uniform-in-Control State Convergence -/

section UniformConvergence

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Pointwise tail bound for a mild solution when `β N < 0`:
`‖Π_N^⊥ y(t)‖ ≤ exp (max (β 0) 0 * T) * ‖Π_N^⊥ y₀‖ + (M_F + M_C) / (-β N)`. -/
theorem norm_galerkinProjPerp_mildSolution_le
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (e : HilbertBasis ℕ ℝ H) {β : ℕ → ℝ} (hβ : Antitone β)
    (heig : ∀ k, ∃ hk : e k ∈ S.domain,
      S.generator ⟨e k, by rw [S.generator_domain]; exact hk⟩ = β k • e k)
    {N : ℕ} (hβN : β N < 0) {F : H → H} {C : V → H} {T M_F M_C : ℝ}
    {y₀ : H} {u : ℝ → V} {y : ℝ → H}
    (hy : IsAbstractMildSolution S F C T y₀ u y)
    (hMF : 0 ≤ M_F) (hMC : 0 ≤ M_C)
    (hFy : ∀ s ∈ Set.Icc 0 T, ‖F (y s)‖ ≤ M_F)
    (hCu : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 T), ‖C (u s)‖ ≤ M_C) :
    ∀ t ∈ Set.Icc 0 T,
      ‖galerkinProjPerp e N (y t)‖ ≤
        Real.exp (max (β 0) 0 * T) * ‖galerkinProjPerp e N y₀‖ + (M_F + M_C) / (-β N) := by
  intro t ht
  obtain ⟨hF_int, hC_int, hy_eq⟩ := hy.2.2 t ht
  have hneg_pos : 0 < -β N := neg_pos.mpr hβN
  have hperp_eq : galerkinProjPerp e N (y t) =
      galerkinProjPerp e N (S.realOperator t y₀) +
        (∫ s in (0 : ℝ)..t, galerkinProjPerp e N (S.realOperator (t - s) (F (y s)))) +
        ∫ s in (0 : ℝ)..t, galerkinProjPerp e N (S.realOperator (t - s) (C (u s))) := by
    rw [hy_eq, map_add, map_add,
      ← (galerkinProjPerp e N).intervalIntegral_comp_comm hF_int,
      ← (galerkinProjPerp e N).intervalIntegral_comp_comm hC_int]
  have hterm0 : ‖galerkinProjPerp e N (S.realOperator t y₀)‖ ≤
      Real.exp (max (β 0) 0 * T) * ‖galerkinProjPerp e N y₀‖ := by
    refine (norm_galerkinProjPerp_realOperator_le S e hβ heig N ht.1 y₀).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have h1 : β N * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hβN.le ht.1
    have h2 : 0 ≤ max (β 0) 0 * T := mul_nonneg (le_max_right _ _) hy.1
    linarith
  have hexp_int : (∫ s in (0 : ℝ)..t, Real.exp (β N * (t - s))) ≤ 1 / (-β N) := by
    have hsub : (∫ s in (0 : ℝ)..t, Real.exp (β N * (t - s))) =
        ∫ r in (0 : ℝ)..t, Real.exp (β N * r) := by
      simpa only [sub_self, sub_zero] using
        intervalIntegral.integral_comp_sub_left (fun r ↦ Real.exp (β N * r)) t (a := 0) (b := t)
    rw [hsub, TauCeti.integral_exp_mul hβN.ne]
    rw [mul_zero, Real.exp_zero, ← neg_div_neg_eq, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (β N * t)]) hneg_pos.le
  have hexp_integrable : IntervalIntegrable (fun s ↦ Real.exp (β N * (t - s))) volume 0 t :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 t
  have htermF : ‖∫ s in (0 : ℝ)..t, galerkinProjPerp e N (S.realOperator (t - s) (F (y s)))‖ ≤
      M_F / (-β N) := by
    calc ‖∫ s in (0 : ℝ)..t, galerkinProjPerp e N (S.realOperator (t - s) (F (y s)))‖
        ≤ ∫ s in (0 : ℝ)..t, ‖galerkinProjPerp e N (S.realOperator (t - s) (F (y s)))‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, M_F * Real.exp (β N * (t - s)) := by
          refine intervalIntegral.integral_mono_on ht.1
            (intervalIntegrable_clm_comp (galerkinProjPerp e N) hF_int).norm
            (hexp_integrable.const_mul M_F) fun s hs ↦ ?_
          have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
          calc ‖galerkinProjPerp e N (S.realOperator (t - s) (F (y s)))‖
              ≤ Real.exp (β N * (t - s)) * ‖galerkinProjPerp e N (F (y s))‖ :=
                norm_galerkinProjPerp_realOperator_le S e hβ heig N (sub_nonneg.mpr hs.2) _
            _ ≤ Real.exp (β N * (t - s)) * (1 * ‖F (y s)‖) := by
                gcongr
                exact ((galerkinProjPerp e N).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_right (norm_galerkinProjPerp_le_one e N) (norm_nonneg _))
            _ ≤ Real.exp (β N * (t - s)) * M_F := by
                rw [one_mul]; exact mul_le_mul_of_nonneg_left (hFy s hsT) (Real.exp_nonneg _)
            _ = M_F * Real.exp (β N * (t - s)) := mul_comm _ _
      _ = M_F * ∫ s in (0 : ℝ)..t, Real.exp (β N * (t - s)) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ M_F * (1 / (-β N)) := mul_le_mul_of_nonneg_left hexp_int hMF
      _ = M_F / (-β N) := by ring
  have htermC : ‖∫ s in (0 : ℝ)..t, galerkinProjPerp e N (S.realOperator (t - s) (C (u s)))‖ ≤
      M_C / (-β N) := by
    have hCu_t : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t), ‖C (u s)‖ ≤ M_C :=
      ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right ht.2) hCu
    calc ‖∫ s in (0 : ℝ)..t, galerkinProjPerp e N (S.realOperator (t - s) (C (u s)))‖
        ≤ ∫ s in (0 : ℝ)..t, ‖galerkinProjPerp e N (S.realOperator (t - s) (C (u s)))‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, M_C * Real.exp (β N * (t - s)) := by
          rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
          refine integral_mono_ae
            ((intervalIntegrable_clm_comp (galerkinProjPerp e N) hC_int).norm.1)
            ((hexp_integrable.const_mul M_C).1) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc, hCu_t] with s hs hCs
          calc ‖galerkinProjPerp e N (S.realOperator (t - s) (C (u s)))‖
              ≤ Real.exp (β N * (t - s)) * ‖galerkinProjPerp e N (C (u s))‖ :=
                norm_galerkinProjPerp_realOperator_le S e hβ heig N (sub_nonneg.mpr hs.2) _
            _ ≤ Real.exp (β N * (t - s)) * (1 * ‖C (u s)‖) := by
                gcongr
                exact ((galerkinProjPerp e N).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_right (norm_galerkinProjPerp_le_one e N) (norm_nonneg _))
            _ ≤ Real.exp (β N * (t - s)) * M_C := by
                rw [one_mul]; exact mul_le_mul_of_nonneg_left hCs (Real.exp_nonneg _)
            _ = M_C * Real.exp (β N * (t - s)) := mul_comm _ _
      _ = M_C * ∫ s in (0 : ℝ)..t, Real.exp (β N * (t - s)) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ M_C * (1 / (-β N)) := mul_le_mul_of_nonneg_left hexp_int hMC
      _ = M_C / (-β N) := by ring
  calc ‖galerkinProjPerp e N (y t)‖
      ≤ ‖galerkinProjPerp e N (S.realOperator t y₀) +
          ∫ s in (0 : ℝ)..t, galerkinProjPerp e N (S.realOperator (t - s) (F (y s)))‖ +
          ‖∫ s in (0 : ℝ)..t, galerkinProjPerp e N (S.realOperator (t - s) (C (u s)))‖ := by
        rw [hperp_eq]; exact norm_add_le _ _
    _ ≤ ‖galerkinProjPerp e N (S.realOperator t y₀)‖ +
          ‖∫ s in (0 : ℝ)..t, galerkinProjPerp e N (S.realOperator (t - s) (F (y s)))‖ +
          ‖∫ s in (0 : ℝ)..t, galerkinProjPerp e N (S.realOperator (t - s) (C (u s)))‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ Real.exp (max (β 0) 0 * T) * ‖galerkinProjPerp e N y₀‖ + M_F / (-β N) + M_C / (-β N) := by
        linarith
    _ = Real.exp (max (β 0) 0 * T) * ‖galerkinProjPerp e N y₀‖ + (M_F + M_C) / (-β N) := by
        rw [add_div]; ring

/-- Uniform-in-control tail vanishing: `sup_{u ∈ U_ad} sup_{t ∈ [0, T]} ‖Π_N^⊥ y_u(t)‖ → 0` as
`N → ∞`, together with the explicit `ε`-`N₀` uniform convergence formulation. -/
theorem tendsto_sup_norm_galerkinProjPerp_mildSolution
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (e : HilbertBasis ℕ ℝ H) {β : ℕ → ℝ} (hβ : Antitone β) (hβ_lim : Tendsto β atTop atBot)
    (heig : ∀ k, ∃ hk : e k ∈ S.domain,
      S.generator ⟨e k, by rw [S.generator_domain]; exact hk⟩ = β k • e k)
    {F : H → H} {C : V → H} {T M_F M_C : ℝ} {y₀ : H}
    {U_ad : Set (ℝ → V)} {y : (ℝ → V) → ℝ → H}
    (hMF : 0 ≤ M_F) (hMC : 0 ≤ M_C)
    (hy : ∀ u ∈ U_ad, IsAbstractMildSolution S F C T y₀ u (y u))
    (hFy : ∀ u ∈ U_ad, ∀ s ∈ Set.Icc 0 T, ‖F (y u s)‖ ≤ M_F)
    (hCu : ∀ u ∈ U_ad, ∀ᵐ s ∂volume.restrict (Set.Ioc 0 T), ‖C (u s)‖ ≤ M_C) :
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ u ∈ U_ad, ∀ t ∈ Set.Icc 0 T,
      ‖galerkinProjPerp e N (y u t)‖ < ε) ∧
    Tendsto (fun N ↦ ⨆ u : U_ad, ⨆ t : Set.Icc 0 T, ‖galerkinProjPerp e N (y u.1 t.1)‖)
      atTop (𝓝 0) := by
  have hunif : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ u ∈ U_ad, ∀ t ∈ Set.Icc 0 T,
      ‖galerkinProjPerp e N (y u t)‖ < ε := by
    intro ε hε
    set M_T := Real.exp (max (β 0) 0 * T)
    have hM_pos : 0 < M_T := Real.exp_pos _
    have hlim1 : Tendsto (fun N ↦ M_T * ‖galerkinProjPerp e N y₀‖) atTop (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using
        (tendsto_galerkinProjPerp e y₀).norm.const_mul M_T
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim1) (ε / 2) (half_pos hε)
    have hB : ∃ N₂ : ℕ, ∀ N ≥ N₂, β N < 0 ∧ (M_F + M_C) / (-β N) < ε / 2 := by
      have hneg_lim : Tendsto (fun N ↦ -β N) atTop atTop := tendsto_neg_atBot_atTop.comp hβ_lim
      have hbound : ∃ N₂ : ℕ, ∀ N ≥ N₂, max 1 (2 * (M_F + M_C) / ε + 1) ≤ -β N :=
        Filter.eventually_atTop.mp (hneg_lim.eventually_ge_atTop _)
      obtain ⟨N₂, hN₂⟩ := hbound
      refine ⟨N₂, fun N hN ↦ ?_⟩
      have hge := hN₂ N hN
      have h1 : (1 : ℝ) ≤ -β N := (le_max_left _ _).trans hge
      have h2 : 2 * (M_F + M_C) / ε + 1 ≤ -β N := (le_max_right _ _).trans hge
      have hpos : 0 < -β N := by linarith
      refine ⟨by linarith, ?_⟩
      rw [div_lt_iff₀ hpos]
      have h3 : (M_F + M_C) < (ε / 2) * (-β N) := by
        have hlt : 2 * (M_F + M_C) / ε < -β N := by linarith
        have := (div_lt_iff₀ hε).mp hlt
        linarith
      linarith
    obtain ⟨N₂, hN₂⟩ := hB
    refine ⟨max N₁ N₂, fun N hN u hu t ht ↦ ?_⟩
    have hN1 : N ≥ N₁ := le_trans (le_max_left _ _) hN
    have hN2 : N ≥ N₂ := le_trans (le_max_right _ _) hN
    obtain ⟨hβN, hterm2⟩ := hN₂ N hN2
    have hterm1 : M_T * ‖galerkinProjPerp e N y₀‖ < ε / 2 := by
      have h := hN₁ N hN1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hM_pos.le (norm_nonneg _))] at h
      exact h
    have hpt := norm_galerkinProjPerp_mildSolution_le S e hβ heig hβN (hy u hu) hMF hMC
      (hFy u hu) (hCu u hu) t ht
    linarith
  refine ⟨hunif, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hsup_nn : 0 ≤ ⨆ u : U_ad, ⨆ t : Set.Icc 0 T, ‖galerkinProjPerp e N (y u.1 t.1)‖ :=
    Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hsup_le :
      (⨆ u : U_ad, ⨆ t : Set.Icc 0 T, ‖galerkinProjPerp e N (y u.1 t.1)‖) ≤ ε / 2 :=
    Real.iSup_le (fun u ↦ Real.iSup_le (fun t ↦ (hN₀ N hN u.1 u.2 t.1 t.2).le) (half_pos hε).le)
      (half_pos hε).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
  linarith

/-- Uniform-in-control Galerkin state convergence:
`sup_{u ∈ U_ad} sup_{t ∈ [0, T]} ‖y_N(t; u) - y(t; u)‖ → 0` as `N → ∞`. -/
theorem tendsto_sup_norm_galerkin_sub_mildSolution
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (e : HilbertBasis ℕ ℝ H) {β : ℕ → ℝ} (hβ : Antitone β) (hβ_lim : Tendsto β atTop atBot)
    (heig : ∀ k, ∃ hk : e k ∈ S.domain,
      S.generator ⟨e k, by rw [S.generator_domain]; exact hk⟩ = β k • e k)
    {F : H → H} {C : V → H} {T R L_F M_F M_C : ℝ} {y₀ : H}
    {U_ad : Set (ℝ → V)} {y : (ℝ → V) → ℝ → H} {yN : ℕ → (ℝ → V) → ℝ → H}
    (hT : 0 ≤ T) (hL_F : 0 ≤ L_F) (hLip : IsBallLipschitzOn F R L_F)
    (hMF : 0 ≤ M_F) (hMC : 0 ≤ M_C)
    (hy : ∀ u ∈ U_ad, IsAbstractMildSolution S F C T y₀ u (y u))
    (hyN : ∀ N, ∀ u ∈ U_ad, IsGalerkinMildSolution e β N F C T y₀ u (yN N u))
    (hyR : ∀ u ∈ U_ad, ∀ t ∈ Set.Icc 0 T, ‖y u t‖ ≤ R)
    (hyNR : ∀ N, ∀ u ∈ U_ad, ∀ t ∈ Set.Icc 0 T, ‖yN N u t‖ ≤ R)
    (hFy : ∀ u ∈ U_ad, ∀ s ∈ Set.Icc 0 T, ‖F (y u s)‖ ≤ M_F)
    (hCu : ∀ u ∈ U_ad, ∀ᵐ s ∂volume.restrict (Set.Ioc 0 T), ‖C (u s)‖ ≤ M_C) :
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ u ∈ U_ad, ∀ t ∈ Set.Icc 0 T,
      ‖yN N u t - y u t‖ < ε) ∧
    Tendsto (fun N ↦ ⨆ u : U_ad, ⨆ t : Set.Icc 0 T, ‖yN N u.1 t.1 - y u.1 t.1‖)
      atTop (𝓝 0) := by
  set M_T := Real.exp (max (β 0) 0 * T)
  set K := M_T * L_F * Real.exp (M_T * L_F * T)
  have hK_nn : 0 ≤ K := by positivity
  have hC_pos : 0 < 1 + K * T := by positivity
  have htail := (tendsto_sup_norm_galerkinProjPerp_mildSolution S e hβ hβ_lim heig
    hMF hMC hy hFy hCu).1
  have hunif : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ u ∈ U_ad, ∀ t ∈ Set.Icc 0 T,
      ‖yN N u t - y u t‖ < ε := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := htail (ε / (1 + K * T)) (div_pos hε hC_pos)
    refine ⟨N₀, fun N hN u hu t ht ↦ ?_⟩
    set δ := ε / (1 + K * T)
    have hδ_pos : 0 < δ := div_pos hε hC_pos
    have hperp_le : ∀ s ∈ Set.Icc 0 T, ‖galerkinProjPerp e N (y u s)‖ ≤ δ :=
      fun s hs ↦ (hN₀ N hN u hu s hs).le
    have hperp_lt : ‖galerkinProjPerp e N (y u t)‖ < δ := hN₀ N hN u hu t ht
    have hgron := norm_galerkin_sub_proj_le S e hβ heig N (hy u hu) (hyN N u hu)
      (hyR u hu) (hyNR N u hu) hL_F hLip t ht
    have hint_le : (∫ s in (0 : ℝ)..t, ‖galerkinProjPerp e N (y u s)‖) ≤ δ * T := by
      have hcont : ContinuousOn (fun s ↦ ‖galerkinProjPerp e N (y u s)‖) (Set.Icc 0 t) :=
        ((galerkinProjPerp e N).continuous.comp_continuousOn
          ((hy u hu).2.1.mono (Set.Icc_subset_Icc_right ht.2))).norm
      calc (∫ s in (0 : ℝ)..t, ‖galerkinProjPerp e N (y u s)‖)
          ≤ ∫ _s in (0 : ℝ)..t, δ :=
            intervalIntegral.integral_mono_on ht.1 (hcont.intervalIntegrable_of_Icc ht.1)
              intervalIntegrable_const fun s hs ↦ hperp_le s ⟨hs.1, hs.2.trans ht.2⟩
        _ = t * δ := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        _ ≤ T * δ := mul_le_mul_of_nonneg_right ht.2 hδ_pos.le
        _ = δ * T := mul_comm _ _
    have hdecomp : yN N u t - y u t =
        (yN N u t - galerkinProj e N (y u t)) - galerkinProjPerp e N (y u t) := by
      rw [galerkinProjPerp_apply]; abel
    have htri : ‖yN N u t - y u t‖ ≤
        ‖yN N u t - galerkinProj e N (y u t)‖ + ‖galerkinProjPerp e N (y u t)‖ := by
      rw [hdecomp]; exact norm_sub_le _ _
    have hproj_le : ‖yN N u t - galerkinProj e N (y u t)‖ ≤ K * (δ * T) :=
      hgron.trans (mul_le_mul_of_nonneg_left hint_le hK_nn)
    have hsum_eq : (1 + K * T) * δ = ε := mul_div_cancel₀ ε hC_pos.ne'
    linarith
  refine ⟨hunif, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hsup_nn : 0 ≤ ⨆ u : U_ad, ⨆ t : Set.Icc 0 T, ‖yN N u.1 t.1 - y u.1 t.1‖ :=
    Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hsup_le : (⨆ u : U_ad, ⨆ t : Set.Icc 0 T, ‖yN N u.1 t.1 - y u.1 t.1‖) ≤ ε / 2 :=
    Real.iSup_le (fun u ↦ Real.iSup_le (fun t ↦ (hN₀ N hN u.1 u.2 t.1 t.2).le) (half_pos hε).le)
      (half_pos hε).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
  linarith

end UniformConvergence

/-! ### 4. Optimal Control Cost and Control Error Estimates -/

section OptimalCostError

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Cost functional perturbation estimate between the exact mild trajectory `y` and its `N`-mode
Galerkin approximation `y_N` under the same control `u`. -/
theorem abs_abstractControlCost_sub_galerkin_le
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (e : HilbertBasis ℕ ℝ H) {β : ℕ → ℝ} (hβ : Antitone β)
    (heig : ∀ k, ∃ hk : e k ∈ S.domain,
      S.generator ⟨e k, by rw [S.generator_domain]; exact hk⟩ = β k • e k)
    (N : ℕ) {F : H → H} {C : V → H} {G : H → ℝ} {E : V → ℝ}
    {T R L_F L_G : ℝ} {y₀ : H} {u : ℝ → V} {y yN : ℝ → H}
    (hy : IsAbstractMildSolution S F C T y₀ u y)
    (hyN : IsGalerkinMildSolution e β N F C T y₀ u yN)
    (hyR : ∀ t ∈ Set.Icc 0 T, ‖y t‖ ≤ R) (hyNR : ∀ t ∈ Set.Icc 0 T, ‖yN t‖ ≤ R)
    (hL_F : 0 ≤ L_F) (hLipF : IsBallLipschitzOn F R L_F)
    (hL_G : 0 ≤ L_G) (hLipG : IsBallLipschitzOn G R L_G)
    (hG_y : IntervalIntegrable (fun s ↦ G (y s)) volume 0 T)
    (hG_yN : IntervalIntegrable (fun s ↦ G (yN s)) volume 0 T)
    (hE_u : IntervalIntegrable (fun s ↦ E (u s)) volume 0 T) :
    let M_T := Real.exp (max (β 0) 0 * T)
    let γ := M_T * L_F * Real.exp (M_T * L_F * T) * Real.sqrt T
    |abstractControlCost G E T y u - abstractControlCost G E T yN u| ≤
      L_G * (Real.sqrt T + γ * T) *
        Real.sqrt (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y t)‖ ^ 2) := by
  intro M_T γ
  have hT : 0 ≤ T := hy.1
  have hsub : abstractControlCost G E T y u - abstractControlCost G E T yN u =
      ∫ s in (0 : ℝ)..T, (G (y s) - G (yN s)) := by
    rw [abstractControlCost_apply, abstractControlCost_apply,
      intervalIntegral.integral_add hG_y hE_u, intervalIntegral.integral_add hG_yN hE_u,
      add_sub_add_right_eq_sub, ← intervalIntegral.integral_sub hG_y hG_yN]
  have hdiff_int : IntervalIntegrable (fun s ↦ ‖yN s - y s‖) volume 0 T :=
    (hyN.2.1.sub hy.2.1).norm.intervalIntegrable_of_Icc hT
  have hstate := integral_norm_galerkin_sub_le S e hβ heig N hy hyN hyR hyNR hL_F hLipF
  calc |abstractControlCost G E T y u - abstractControlCost G E T yN u|
      = ‖∫ s in (0 : ℝ)..T, (G (y s) - G (yN s))‖ := by rw [hsub, Real.norm_eq_abs]
    _ ≤ ∫ s in (0 : ℝ)..T, ‖G (y s) - G (yN s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hT
    _ ≤ ∫ s in (0 : ℝ)..T, L_G * ‖yN s - y s‖ := by
        refine intervalIntegral.integral_mono_on hT (hG_y.sub hG_yN).norm
          (hdiff_int.const_mul L_G) fun s hs ↦ ?_
        simpa only [norm_sub_rev] using hLipG (y s) (yN s) (hyR s hs) (hyNR s hs)
    _ = L_G * ∫ s in (0 : ℝ)..T, ‖yN s - y s‖ := intervalIntegral.integral_const_mul _ _
    _ ≤ L_G * ((Real.sqrt T + γ * T) *
          Real.sqrt (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y t)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hstate hL_G
    _ = L_G * (Real.sqrt T + γ * T) *
          Real.sqrt (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y t)‖ ^ 2) := by ring

/-- Unconditional convergence of Galerkin optimal values:
`J_N(y_N(u_N⋆), u_N⋆) → J(y(u⋆), u⋆)` as `N → ∞`. -/
theorem tendsto_galerkin_optimalValue
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (e : HilbertBasis ℕ ℝ H) {β : ℕ → ℝ} (hβ : Antitone β) (hβ_lim : Tendsto β atTop atBot)
    (heig : ∀ k, ∃ hk : e k ∈ S.domain,
      S.generator ⟨e k, by rw [S.generator_domain]; exact hk⟩ = β k • e k)
    {F : H → H} {C : V → H} {G : H → ℝ} {E : V → ℝ}
    {T R L_F L_G M_F M_C : ℝ} {y₀ : H}
    {U_ad : Set (ℝ → V)} {y : (ℝ → V) → ℝ → H} {yN : ℕ → (ℝ → V) → ℝ → H}
    {uStar : ℝ → V} {uNStar : ℕ → ℝ → V}
    (hT : 0 ≤ T) (hL_F : 0 ≤ L_F) (hLipF : IsBallLipschitzOn F R L_F)
    (hL_G : 0 ≤ L_G) (hLipG : IsBallLipschitzOn G R L_G)
    (hMF : 0 ≤ M_F) (hMC : 0 ≤ M_C)
    (huStar : uStar ∈ U_ad) (huNStar : ∀ N, uNStar N ∈ U_ad)
    (hy : ∀ u ∈ U_ad, IsAbstractMildSolution S F C T y₀ u (y u))
    (hyN : ∀ N, ∀ u ∈ U_ad, IsGalerkinMildSolution e β N F C T y₀ u (yN N u))
    (hyR : ∀ u ∈ U_ad, ∀ t ∈ Set.Icc 0 T, ‖y u t‖ ≤ R)
    (hyNR : ∀ N, ∀ u ∈ U_ad, ∀ t ∈ Set.Icc 0 T, ‖yN N u t‖ ≤ R)
    (hFy : ∀ u ∈ U_ad, ∀ s ∈ Set.Icc 0 T, ‖F (y u s)‖ ≤ M_F)
    (hCu : ∀ u ∈ U_ad, ∀ᵐ s ∂volume.restrict (Set.Ioc 0 T), ‖C (u s)‖ ≤ M_C)
    (hG_y : ∀ u ∈ U_ad, IntervalIntegrable (fun s ↦ G (y u s)) volume 0 T)
    (hG_yN : ∀ N, ∀ u ∈ U_ad, IntervalIntegrable (fun s ↦ G (yN N u s)) volume 0 T)
    (hE_u : ∀ u ∈ U_ad, IntervalIntegrable (fun s ↦ E (u s)) volume 0 T)
    (hopt : ∀ v ∈ U_ad,
      abstractControlCost G E T (y uStar) uStar ≤ abstractControlCost G E T (y v) v)
    (hoptN : ∀ N, ∀ v ∈ U_ad,
      abstractControlCost G E T (yN N (uNStar N)) (uNStar N) ≤
        abstractControlCost G E T (yN N v) v) :
    Tendsto (fun N ↦ abstractControlCost G E T (yN N (uNStar N)) (uNStar N))
      atTop (𝓝 (abstractControlCost G E T (y uStar) uStar)) := by
  set M_T := Real.exp (max (β 0) 0 * T)
  set γ := M_T * L_F * Real.exp (M_T * L_F * T) * Real.sqrt T
  set c := L_G * (Real.sqrt T + γ * T) * Real.sqrt T
  have hc_nn : 0 ≤ c := by positivity
  have htail := (tendsto_sup_norm_galerkinProjPerp_mildSolution S e hβ hβ_lim heig
    hMF hMC hy hFy hCu).1
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hc1_pos : 0 < c + 1 := by linarith
  obtain ⟨N₀, hN₀⟩ := htail (ε / (c + 1)) (div_pos hε hc1_pos)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  set δ := ε / (c + 1)
  have hδ_pos : 0 < δ := div_pos hε hc1_pos
  have hcost_u : ∀ u ∈ U_ad,
      |abstractControlCost G E T (y u) u - abstractControlCost G E T (yN N u) u| ≤ c * δ := by
    intro u hu
    have h1 := abs_abstractControlCost_sub_galerkin_le S e hβ heig N
      (hy u hu) (hyN N u hu) (hyR u hu) (hyNR N u hu) hL_F hLipF hL_G hLipG
      (hG_y u hu) (hG_yN N u hu) (hE_u u hu)
    have hcont : ContinuousOn (fun t ↦ ‖galerkinProjPerp e N (y u t)‖ ^ 2) (Set.Icc 0 T) :=
      (((galerkinProjPerp e N).continuous.comp_continuousOn (hy u hu).2.1).norm).pow 2
    have hsq_le : (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y u t)‖ ^ 2) ≤ T * δ ^ 2 := by
      calc (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y u t)‖ ^ 2)
          ≤ ∫ _t in (0 : ℝ)..T, δ ^ 2 :=
            intervalIntegral.integral_mono_on hT (hcont.intervalIntegrable_of_Icc hT)
              intervalIntegrable_const fun t ht ↦
                pow_le_pow_left₀ (norm_nonneg _) (hN₀ N hN u hu t ht).le 2
        _ = T * δ ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hrt_le : Real.sqrt (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y u t)‖ ^ 2) ≤
        Real.sqrt T * δ := by
      calc Real.sqrt (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y u t)‖ ^ 2)
          ≤ Real.sqrt (T * δ ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt T * Real.sqrt (δ ^ 2) := Real.sqrt_mul hT _
        _ = Real.sqrt T * δ := by rw [Real.sqrt_sq hδ_pos.le]
    calc |abstractControlCost G E T (y u) u - abstractControlCost G E T (yN N u) u|
        ≤ L_G * (Real.sqrt T + γ * T) *
            Real.sqrt (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y u t)‖ ^ 2) := h1
      _ ≤ L_G * (Real.sqrt T + γ * T) * (Real.sqrt T * δ) := by
          have hfac : 0 ≤ L_G * (Real.sqrt T + γ * T) := by positivity
          exact mul_le_mul_of_nonneg_left hrt_le hfac
      _ = c * δ := by dsimp [c]; ring
  have hA := abs_le.mp (hcost_u uStar huStar)
  have hB := abs_le.mp (hcost_u (uNStar N) (huNStar N))
  have hupper : abstractControlCost G E T (yN N (uNStar N)) (uNStar N) -
      abstractControlCost G E T (y uStar) uStar ≤ c * δ := by
    linarith [hoptN N uStar huStar]
  have hlower : -(c * δ) ≤ abstractControlCost G E T (yN N (uNStar N)) (uNStar N) -
      abstractControlCost G E T (y uStar) uStar := by
    linarith [hopt (uNStar N) (huNStar N)]
  rw [Real.dist_eq]
  have habs : |abstractControlCost G E T (yN N (uNStar N)) (uNStar N) -
      abstractControlCost G E T (y uStar) uStar| ≤ c * δ := abs_le.mpr ⟨hlower, hupper⟩
  have hlt : c * δ < ε := by
    have heq : (c + 1) * δ = ε := mul_div_cancel₀ ε hc1_pos.ne'
    linarith
  linarith

end OptimalCostError

section OptimalControlError

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeminormedAddCommGroup V]

/-- Optimal control error estimate under a local power growth condition on a neighborhood
`W ⊆ U_ad`: if `u⋆ ∈ U_ad`, `u_N⋆ ∈ W` minimizes the `N`-mode Galerkin cost over `U_ad`, and
`σ ∫_0^T ‖u⋆(t) - v(t)‖^q dt ≤ J(y_v, v) - J(y_{u⋆}, u⋆)` for all `v ∈ W`, then
`∫_0^T ‖u⋆(t) - u_N⋆(t)‖^q dt` is controlled by the projection tails of `y_{u⋆}` and `y_{u_N⋆}`. -/
theorem galerkin_optimalControl_error_estimate
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (e : HilbertBasis ℕ ℝ H) {β : ℕ → ℝ} (hβ : Antitone β)
    (heig : ∀ k, ∃ hk : e k ∈ S.domain,
      S.generator ⟨e k, by rw [S.generator_domain]; exact hk⟩ = β k • e k)
    (N : ℕ) {F : H → H} {C : V → H} {G : H → ℝ} {E : V → ℝ}
    {T R L_F L_G σ q : ℝ} {y₀ : H}
    {U_ad W : Set (ℝ → V)} {y yN : (ℝ → V) → ℝ → H} {uStar uNStar : ℝ → V}
    (hW : W ⊆ U_ad) (huStar : uStar ∈ U_ad) (huNStarW : uNStar ∈ W)
    (hy : ∀ u ∈ U_ad, IsAbstractMildSolution S F C T y₀ u (y u))
    (hyN : ∀ u ∈ U_ad, IsGalerkinMildSolution e β N F C T y₀ u (yN u))
    (hyR : ∀ u ∈ U_ad, ∀ t ∈ Set.Icc 0 T, ‖y u t‖ ≤ R)
    (hyNR : ∀ u ∈ U_ad, ∀ t ∈ Set.Icc 0 T, ‖yN u t‖ ≤ R)
    (hL_F : 0 ≤ L_F) (hLipF : IsBallLipschitzOn F R L_F)
    (hL_G : 0 ≤ L_G) (hLipG : IsBallLipschitzOn G R L_G)
    (hG_y : ∀ u ∈ U_ad, IntervalIntegrable (fun s ↦ G (y u s)) volume 0 T)
    (hG_yN : ∀ u ∈ U_ad, IntervalIntegrable (fun s ↦ G (yN u s)) volume 0 T)
    (hE_u : ∀ u ∈ U_ad, IntervalIntegrable (fun s ↦ E (u s)) volume 0 T)
    (hoptN : ∀ v ∈ U_ad,
      abstractControlCost G E T (yN uNStar) uNStar ≤ abstractControlCost G E T (yN v) v)
    (hσ : 0 < σ)
    (hgrowth : ∀ v ∈ W,
      σ * (∫ t in (0 : ℝ)..T, ‖uStar t - v t‖ ^ q) ≤
        abstractControlCost G E T (y v) v - abstractControlCost G E T (y uStar) uStar) :
    let M_T := Real.exp (max (β 0) 0 * T)
    let γ := M_T * L_F * Real.exp (M_T * L_F * T) * Real.sqrt T
    (∫ t in (0 : ℝ)..T, ‖uStar t - uNStar t‖ ^ q) ≤
      (1 / σ) * L_G * (Real.sqrt T + γ * T) *
        (Real.sqrt (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y uStar t)‖ ^ 2) +
          2 * Real.sqrt (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y uNStar t)‖ ^ 2)) := by
  intro M_T γ
  have huNStar : uNStar ∈ U_ad := hW huNStarW
  have h1 := abs_abstractControlCost_sub_galerkin_le S e hβ heig N
    (hy uStar huStar) (hyN uStar huStar) (hyR uStar huStar) (hyNR uStar huStar)
    hL_F hLipF hL_G hLipG (hG_y uStar huStar) (hG_yN uStar huStar) (hE_u uStar huStar)
  have h2 := abs_abstractControlCost_sub_galerkin_le S e hβ heig N
    (hy uNStar huNStar) (hyN uNStar huNStar) (hyR uNStar huNStar) (hyNR uNStar huNStar)
    hL_F hLipF hL_G hLipG (hG_y uNStar huNStar) (hG_yN uNStar huNStar) (hE_u uNStar huNStar)
  have h1' : abstractControlCost G E T (yN uStar) uStar -
      abstractControlCost G E T (y uStar) uStar ≤
      L_G * (Real.sqrt T + γ * T) *
        Real.sqrt (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y uStar t)‖ ^ 2) := by
    linarith [(abs_le.mp h1).1]
  have h2' : abstractControlCost G E T (y uNStar) uNStar -
      abstractControlCost G E T (yN uNStar) uNStar ≤
      L_G * (Real.sqrt T + γ * T) *
        Real.sqrt (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y uNStar t)‖ ^ 2) :=
    (abs_le.mp h2).2
  have hoptN_uStar := hoptN uStar huStar
  have hsqrt_nn : 0 ≤ L_G * (Real.sqrt T + γ * T) *
      Real.sqrt (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y uNStar t)‖ ^ 2) := by
    have hT : 0 ≤ T := (hy uStar huStar).1
    have hγ : 0 ≤ γ := by positivity
    positivity
  have hcost_diff : abstractControlCost G E T (y uNStar) uNStar -
      abstractControlCost G E T (y uStar) uStar ≤
      L_G * (Real.sqrt T + γ * T) *
        (Real.sqrt (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y uStar t)‖ ^ 2) +
          2 * Real.sqrt (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y uNStar t)‖ ^ 2)) := by
    linarith
  have hmul : σ * (∫ t in (0 : ℝ)..T, ‖uStar t - uNStar t‖ ^ q) ≤
      L_G * (Real.sqrt T + γ * T) *
        (Real.sqrt (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y uStar t)‖ ^ 2) +
          2 * Real.sqrt (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y uNStar t)‖ ^ 2)) :=
    (hgrowth uNStar huNStarW).trans hcost_diff
  have hdiv := (le_div_iff₀' hσ).mpr hmul
  linarith [show (1 / σ) * L_G * (Real.sqrt T + γ * T) *
      (Real.sqrt (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y uStar t)‖ ^ 2) +
        2 * Real.sqrt (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y uNStar t)‖ ^ 2)) =
      (L_G * (Real.sqrt T + γ * T) *
        (Real.sqrt (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y uStar t)‖ ^ 2) +
          2 * Real.sqrt (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y uNStar t)‖ ^ 2))) / σ by
    ring]

/-- Convergence of Galerkin optimal controls under the local power growth condition on a
neighborhood `W ⊆ U_ad`: `∫_0^T ‖u⋆(t) - u_N⋆(t)‖^q dt → 0` as `N → ∞`. -/
theorem tendsto_galerkin_optimalControl
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (e : HilbertBasis ℕ ℝ H) {β : ℕ → ℝ} (hβ : Antitone β) (hβ_lim : Tendsto β atTop atBot)
    (heig : ∀ k, ∃ hk : e k ∈ S.domain,
      S.generator ⟨e k, by rw [S.generator_domain]; exact hk⟩ = β k • e k)
    {F : H → H} {C : V → H} {G : H → ℝ} {E : V → ℝ}
    {T R L_F L_G M_F M_C σ q : ℝ} {y₀ : H}
    {U_ad W : Set (ℝ → V)} {y : (ℝ → V) → ℝ → H} {yN : ℕ → (ℝ → V) → ℝ → H}
    {uStar : ℝ → V} {uNStar : ℕ → ℝ → V}
    (hT : 0 ≤ T) (hL_F : 0 ≤ L_F) (hLipF : IsBallLipschitzOn F R L_F)
    (hL_G : 0 ≤ L_G) (hLipG : IsBallLipschitzOn G R L_G)
    (hMF : 0 ≤ M_F) (hMC : 0 ≤ M_C) (hσ : 0 < σ)
    (hW : W ⊆ U_ad) (huStar : uStar ∈ U_ad) (huNStarW : ∀ᶠ N in atTop, uNStar N ∈ W)
    (hy : ∀ u ∈ U_ad, IsAbstractMildSolution S F C T y₀ u (y u))
    (hyN : ∀ N, ∀ u ∈ U_ad, IsGalerkinMildSolution e β N F C T y₀ u (yN N u))
    (hyR : ∀ u ∈ U_ad, ∀ t ∈ Set.Icc 0 T, ‖y u t‖ ≤ R)
    (hyNR : ∀ N, ∀ u ∈ U_ad, ∀ t ∈ Set.Icc 0 T, ‖yN N u t‖ ≤ R)
    (hFy : ∀ u ∈ U_ad, ∀ s ∈ Set.Icc 0 T, ‖F (y u s)‖ ≤ M_F)
    (hCu : ∀ u ∈ U_ad, ∀ᵐ s ∂volume.restrict (Set.Ioc 0 T), ‖C (u s)‖ ≤ M_C)
    (hG_y : ∀ u ∈ U_ad, IntervalIntegrable (fun s ↦ G (y u s)) volume 0 T)
    (hG_yN : ∀ N, ∀ u ∈ U_ad, IntervalIntegrable (fun s ↦ G (yN N u s)) volume 0 T)
    (hE_u : ∀ u ∈ U_ad, IntervalIntegrable (fun s ↦ E (u s)) volume 0 T)
    (hoptN : ∀ N, ∀ v ∈ U_ad,
      abstractControlCost G E T (yN N (uNStar N)) (uNStar N) ≤
        abstractControlCost G E T (yN N v) v)
    (hgrowth : ∀ v ∈ W,
      σ * (∫ t in (0 : ℝ)..T, ‖uStar t - v t‖ ^ q) ≤
        abstractControlCost G E T (y v) v - abstractControlCost G E T (y uStar) uStar) :
    Tendsto (fun N ↦ ∫ t in (0 : ℝ)..T, ‖uStar t - uNStar N t‖ ^ q) atTop (𝓝 0) := by
  set M_T := Real.exp (max (β 0) 0 * T)
  set γ := M_T * L_F * Real.exp (M_T * L_F * T) * Real.sqrt T
  set c := (3 / σ) * L_G * (Real.sqrt T + γ * T) * Real.sqrt T
  have hc_nn : 0 ≤ c := by positivity
  have htail := (tendsto_sup_norm_galerkinProjPerp_mildSolution S e hβ hβ_lim heig
    hMF hMC hy hFy hCu).1
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp huNStarW
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hc1_pos : 0 < c + 1 := by linarith
  obtain ⟨N₂, hN₂⟩ := htail (ε / (c + 1)) (div_pos hε hc1_pos)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  set δ := ε / (c + 1)
  have hδ_pos : 0 < δ := div_pos hε hc1_pos
  have hN1 : N ≥ N₁ := le_trans (le_max_left _ _) hN
  have hN2 : N ≥ N₂ := le_trans (le_max_right _ _) hN
  have huN_W : uNStar N ∈ W := hN₁ N hN1
  have huN_U : uNStar N ∈ U_ad := hW huN_W
  have herr := galerkin_optimalControl_error_estimate S e hβ heig N hW huStar huN_W
    hy (hyN N) hyR (hyNR N) hL_F hLipF hL_G hLipG hG_y (hG_yN N) hE_u (hoptN N) hσ hgrowth
  have hrt_u : ∀ u ∈ U_ad,
      Real.sqrt (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y u t)‖ ^ 2) ≤ Real.sqrt T * δ := by
    intro u hu
    have hcont : ContinuousOn (fun t ↦ ‖galerkinProjPerp e N (y u t)‖ ^ 2) (Set.Icc 0 T) :=
      (((galerkinProjPerp e N).continuous.comp_continuousOn (hy u hu).2.1).norm).pow 2
    have hsq_le : (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y u t)‖ ^ 2) ≤ T * δ ^ 2 := by
      calc (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y u t)‖ ^ 2)
          ≤ ∫ _t in (0 : ℝ)..T, δ ^ 2 :=
            intervalIntegral.integral_mono_on hT (hcont.intervalIntegrable_of_Icc hT)
              intervalIntegrable_const fun t ht ↦
                pow_le_pow_left₀ (norm_nonneg _) (hN₂ N hN2 u hu t ht).le 2
        _ = T * δ ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    calc Real.sqrt (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y u t)‖ ^ 2)
        ≤ Real.sqrt (T * δ ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt T * Real.sqrt (δ ^ 2) := Real.sqrt_mul hT _
      _ = Real.sqrt T * δ := by rw [Real.sqrt_sq hδ_pos.le]
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, ‖uStar t - uNStar N t‖ ^ q :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q
  have hfac_nn : 0 ≤ (1 / σ) * L_G * (Real.sqrt T + γ * T) := by positivity
  have hle : (∫ t in (0 : ℝ)..T, ‖uStar t - uNStar N t‖ ^ q) ≤ c * δ := by
    calc (∫ t in (0 : ℝ)..T, ‖uStar t - uNStar N t‖ ^ q)
        ≤ (1 / σ) * L_G * (Real.sqrt T + γ * T) *
            (Real.sqrt (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y uStar t)‖ ^ 2) +
              2 * Real.sqrt (∫ t in (0 : ℝ)..T, ‖galerkinProjPerp e N (y (uNStar N) t)‖ ^ 2)) :=
          herr
      _ ≤ (1 / σ) * L_G * (Real.sqrt T + γ * T) * (Real.sqrt T * δ + 2 * (Real.sqrt T * δ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hfac_nn
          linarith [hrt_u uStar huStar, hrt_u (uNStar N) huN_U]
      _ = c * δ := by dsimp [c]; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have heq : (c + 1) * δ = ε := mul_div_cancel₀ ε hc1_pos.ne'
  linarith

end OptimalControlError

/-! ### 5. Infinite-Dimensional Non-Vacuity Witness on $\ell^2(\mathbb{N})$ -/

section Witness

/-- Concrete infinite-dimensional non-vacuity witness on `lp (fun _ : ℕ ↦ ℝ) 2`: the diagonal
dissipative multiplication semigroup with multiplier `m k = k + 1` has orthonormal eigenbasis
`e k = lp.single 2 k 1`, antitone eigenvalues `β k = -(k + 1) → -∞`, satisfies the spectral
hypotheses and uniform Galerkin stability, and for the genuinely infinite-dimensional initial
datum `y₀ k = (1 / 2) ^ k` satisfies `galerkinProjPerp e N y₀ ≠ 0` for all `N` while the
exact and Galerkin mild solutions converge uniformly to `0` error on `[0, 1]`. -/
theorem witness_galerkinApproximation_lpTwo :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let m : ℕ → ℝ≥0 := fun k ↦ (k : ℝ≥0) + 1
    let S := (TauCeti.Semigroups.ContractionSemigroup.ofLpMultiplication (p := 2)
      (by norm_num) m).toStronglyContinuousSemigroup
    let e : HilbertBasis ℕ ℝ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H)
    let β : ℕ → ℝ := fun k ↦ -((k : ℝ) + 1)
    Antitone β ∧ Tendsto β atTop atBot ∧
    (∀ k, ∃ hk : e k ∈ S.domain,
      S.generator ⟨e k, by rw [S.generator_domain]; exact hk⟩ = β k • e k) ∧
    (∀ N, ∀ t : ℝ, 0 ≤ t → ‖galerkinSemigroupOp e β N t‖ ≤ 1) ∧
    (∃ (y₀ : H) (y : ℝ → H) (yN : ℕ → ℝ → H),
      (∀ N, galerkinProjPerp e N y₀ ≠ 0) ∧
      IsAbstractMildSolution S (fun _ ↦ 0) (fun _ : ℝ ↦ (0 : H)) 1 y₀ (fun _ ↦ (0 : ℝ)) y ∧
      (∀ N, IsGalerkinMildSolution e β N (fun _ ↦ 0) (fun _ : ℝ ↦ (0 : H)) 1 y₀
        (fun _ ↦ (0 : ℝ)) (yN N)) ∧
      Tendsto (fun N ↦ ⨆ t : Set.Icc (0 : ℝ) 1, ‖yN N t.1 - y t.1‖) atTop (𝓝 0)) := by
  intro H m S e β
  have hβ_anti : Antitone β := fun a b hab ↦ by
    dsimp [β]; gcongr
  have hβ_lim : Tendsto β atTop atBot := by
    have hnat : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_neg_atTop_atBot.comp hnat
  have he_repr : ∀ x : H, ∀ k : ℕ, ⟪e k, x⟫_ℝ = x k := by
    intro x k
    have h1 : ⟪e k, x⟫_ℝ = (e.repr x) k := (e.repr_apply_apply x k).symm
    simpa [e] using h1
  have hek_eq : ∀ k : ℕ, e k = lp.single 2 k (1 : ℝ) := by
    intro k
    have h1 : e.repr (e k) = lp.single 2 k (1 : ℝ) := e.repr_self k
    simpa [e] using h1
  have heig : ∀ k, ∃ hk : e k ∈ S.domain,
      S.generator ⟨e k, by rw [S.generator_domain]; exact hk⟩ = β k • e k := by
    intro k
    have hek : e k = lp.single 2 k (1 : ℝ) := hek_eq k
    have hmem : e k ∈ S.domain := by
      rw [TauCeti.Semigroups.ContractionSemigroup.ofLpMultiplication_mem_domain_iff]
      have hfun : (fun i : ℕ ↦ (m i : ℝ) * (e k) i) =
          ⇑(lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (m k : ℝ)) := by
        funext i
        rw [hek, lp.single_apply, lp.single_apply]
        by_cases hik : i = k
        · subst hik; simp
        · simp [hik]
      rw [hfun]
      exact lp.memℓp _
    refine ⟨hmem, ?_⟩
    ext i
    rw [TauCeti.Semigroups.ContractionSemigroup.ofLpMultiplication_generator_apply_apply]
    change -(m i : ℝ) * (e k) i = β k * (e k) i
    rw [hek, lp.single_apply]
    by_cases hik : i = k
    · subst hik; simp [m, β]
    · simp [hik]
  have hstab : ∀ N, ∀ t : ℝ, 0 ≤ t → ‖galerkinSemigroupOp e β N t‖ ≤ 1 := by
    intro N t ht
    have h0 : max (β 0) 0 = 0 := max_eq_right (by norm_num [β])
    simpa only [h0, zero_mul, Real.exp_zero] using norm_galerkinSemigroupOp_le e hβ_anti N ht
  refine ⟨hβ_anti, hβ_lim, heig, hstab, ?_⟩
  have hy₀_mem : Memℓp (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    have hfun :
        (fun k : ℕ ↦ ‖(1 / 2 : ℝ) ^ k‖ ^ (2 : ℝ≥0∞).toReal) = fun k : ℕ ↦ (1 / 4 : ℝ) ^ k := by
      funext k
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ENNReal.toReal_ofNat, Real.rpow_two,
        ← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    rw [hfun]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let y₀ : H := ⟨fun k ↦ (1 / 2 : ℝ) ^ k, hy₀_mem⟩
  have hy₀_coord : ∀ k : ℕ, ⟪e k, y₀⟫_ℝ = (1 / 2 : ℝ) ^ k := fun k ↦ by
    rw [he_repr y₀ k]
  have hy₀_perp_ne : ∀ N : ℕ, galerkinProjPerp e N y₀ ≠ 0 := by
    intro N hzero
    have h0 : ⟪e N, galerkinProjPerp e N y₀⟫_ℝ = 0 := by rw [hzero, inner_zero_right]
    rw [inner_eigenvec_galerkinProjPerp] at h0
    simp only [lt_irrefl, ↓reduceIte, hy₀_coord] at h0
    exact (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ N).ne' h0
  have hy₀_norm_le : ‖y₀‖ ≤ 2 := by
    have hsum : HasSum (fun k : ℕ ↦ ⟪e k, y₀⟫_ℝ ^ 2) (‖y₀‖ ^ 2) := by
      simpa only [Real.norm_eq_abs, sq_abs] using e.hasSum_norm_sq_inner y₀
    have hgeom : HasSum (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) ((1 - (1 / 4 : ℝ))⁻¹) :=
      hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
    have hfun : (fun k : ℕ ↦ ⟪e k, y₀⟫_ℝ ^ 2) = fun k : ℕ ↦ (1 / 4 : ℝ) ^ k := by
      funext k
      rw [hy₀_coord, ← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    rw [hfun] at hsum
    have hsq : ‖y₀‖ ^ 2 = (1 - (1 / 4 : ℝ))⁻¹ := hsum.unique hgeom
    nlinarith [norm_nonneg y₀]
  let y : ℝ → H := fun t ↦ S.realOperator t y₀
  let yN : ℕ → ℝ → H := fun N t ↦ galerkinFlow e β N t y₀
  have hy_mild : IsAbstractMildSolution S (fun _ ↦ 0) (fun _ : ℝ ↦ (0 : H)) 1 y₀
      (fun _ ↦ (0 : ℝ)) y := by
    refine ⟨zero_le_one, (S.continuous_realOperator_apply y₀).continuousOn, fun t _ ↦ ?_⟩
    simp [y]
  have hyN_mild : ∀ N, IsGalerkinMildSolution e β N (fun _ ↦ 0) (fun _ : ℝ ↦ (0 : H)) 1 y₀
      (fun _ ↦ (0 : ℝ)) (yN N) := by
    intro N
    refine ⟨zero_le_one, ?_, fun t _ ↦ ?_⟩
    · have hfun :
          yN N = fun t ↦ ∑ k ∈ Finset.range N, (Real.exp (β k * t) * ⟪e k, y₀⟫_ℝ) • e k := by
        funext t; exact galerkinFlow_apply e β N t y₀
      rw [hfun]
      refine continuousOn_finsetSum _ fun k _ ↦ ?_
      exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).smul continuous_const).continuousOn
    · simp [yN]
  refine ⟨y₀, y, yN, hy₀_perp_ne, hy_mild, hyN_mild, ?_⟩
  have hconv := (tendsto_sup_norm_galerkin_sub_mildSolution S e hβ_anti hβ_lim heig
    (F := fun _ ↦ 0) (C := fun _ : ℝ ↦ (0 : H)) (T := 1) (R := 2) (L_F := 0) (M_F := 0) (M_C := 0)
    (y₀ := y₀) (U_ad := {fun _ : ℝ ↦ (0 : ℝ)}) (y := fun _ ↦ y) (yN := fun N _ ↦ yN N)
    zero_le_one le_rfl (fun _ _ _ _ ↦ by simp) le_rfl le_rfl
    (fun _ _ ↦ hy_mild) (fun N _ _ ↦ hyN_mild N)
    (fun _ _ t _ ↦ by
      have hc := (TauCeti.Semigroups.ContractionSemigroup.ofLpMultiplication (p := 2)
        (by norm_num) m).contracting_real t
      calc ‖S.realOperator t y₀‖
          ≤ ‖S.realOperator t‖ * ‖y₀‖ := (S.realOperator t).le_opNorm y₀
        _ ≤ 1 * 2 := mul_le_mul hc hy₀_norm_le (norm_nonneg _) zero_le_one
        _ = 2 := one_mul 2)
    (fun N _ _ t ht ↦ by
      have hfl := norm_galerkinFlow_le e hβ_anti N ht.1
      have hexp1 : Real.exp (β 0 * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num [β]) ht.1)
      calc ‖galerkinFlow e β N t y₀‖
          ≤ ‖galerkinFlow e β N t‖ * ‖y₀‖ := (galerkinFlow e β N t).le_opNorm y₀
        _ ≤ 1 * 2 := mul_le_mul (hfl.trans hexp1) hy₀_norm_le (norm_nonneg _) zero_le_one
        _ = 2 := one_mul 2)
    (fun _ _ _ _ ↦ by simp) (fun _ _ ↦ ae_of_all _ fun _ ↦ by simp)).2
  refine hconv.congr fun N ↦ ?_
  have _ : Unique ({fun _ : ℝ ↦ (0 : ℝ)} : Set (ℝ → ℝ)) :=
    { default := ⟨fun _ ↦ 0, Set.mem_singleton _⟩
      uniq := fun ⟨u, hu⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hu) }
  exact ciSup_unique (s := fun _ : ({fun _ : ℝ ↦ (0 : ℝ)} : Set (ℝ → ℝ)) ↦
    ⨆ t : Set.Icc (0 : ℝ) 1, ‖yN N t.1 - y t.1‖)

end Witness

end OptimalControl
