/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Semigroups.SectorialForm.FractionalPower

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.CompletelyMonotone.Bernstein.LevyKhintchine.Representation
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Inverse Contraction Semigroup and Balakrishnan Integral for Closed Accretive Forms

For a closed densely defined accretive sesquilinear form `a : ClosedAccretiveForm H` on a complex
Hilbert space `H`, this module proves:

1. If the associated operator `L = a.operator` is injective (`a.operator.ker = ⊥`), then `L` has
   dense range in `H` and its inverse `L⁻¹ = a.operator.inverse` is densely defined and
   m-accretive, so `-L⁻¹` generates a complex-linear strongly continuous contraction semigroup
   `U(s) = e^{-s L⁻¹}` (`a.inverseSemigroup hinj`) with explicit resolvent formula
   `∫₀^∞ e^{-λ t} U(t) f dt = λ⁻¹ (f - λ⁻¹ (L + λ⁻¹)⁻¹ f)` and Laplace transform
   `∫₀^∞ e^{-t} U(κ t) f dt = f - κ (L + κ)⁻¹ f`.
2. `U(s)` commutes with `a.resolvent` and `a.semigroup`, together with shared resolvent algebraic
   and continuity identities for `a.resolvent`.
3. For every `α ∈ (0, 1)`, the subordinated fractional power `L^α = a.fracPower hα` satisfies the
   Balakrishnan resolvent representation
   `L^α u = (sin(π α) / π) ∫₀^∞ s^{α - 1} L (L + s I)⁻¹ u ds` on `D(L)`, with integrable integrand.

## Main declarations

* `PaperLib.SectorialForm.ClosedAccretiveForm.denseRange_operator`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.denseRange_operator_of_injective`:
  injectivity of `a.operator` implies dense range in `H`.
* `PaperLib.SectorialForm.ClosedAccretiveForm.dense_inverse_operator_domain`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.isMDissipative_neg_inverse_operator`:
  dense domain and m-dissipativity of `(-a.operator.inverse).restrictScalars ℝ`.
* `PaperLib.SectorialForm.ClosedAccretiveForm.inverseSemigroup`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.inverseSemigroup_zero`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.inverseSemigroup_generator_eq`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.isComplexLinear_inverseSemigroup`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.inverseSemigroup_resolvent_apply`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.integral_exp_neg_inverseSemigroup_apply`:
  the complex-linear contraction semigroup `U(s) = e^{-s L⁻¹}` and its resolvent identification.
* `PaperLib.SectorialForm.ClosedAccretiveForm.norm_inverseSemigroup_apply_le`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.resolvent_comm_resolvent`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.inverseSemigroup_comm_resolvent`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.inverseSemigroup_comm_semigroup`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.resolvent_shift_eq`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.resolvent_sub_resolvent_apply`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.continuousOn_operator_resolvent_neg`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.norm_resolvent_operator_le_two_mul`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.continuousOn_resolvent_operator_apply`:
  shared resolvent and commutation helpers.
* `PaperLib.SectorialForm.ClosedAccretiveForm.integrableOn_balakrishnan_integrand`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.fracPower_eq_balakrishnan_integral`:
  Balakrishnan resolvent integral representation of `a.fracPower hα` on `D(L)` for `α ∈ (0, 1)`.
* Non-vacuity witness on `ℂ`: `PaperLib.SectorialForm.ker_operator_identityForm`.

## References

* T. Kato, *Fractional powers of dissipative operators*, J. Math. Soc. Japan (1961),
  doi:10.2969/jmsj/01330246.
* T. Kato, *Nonlinear semigroups and evolution equations*, J. Math. Soc. Japan (1967),
  doi:10.2969/jmsj/01940508.
* T. Kato, *Perturbation Theory for Linear Operators*, Springer, 1995,
  doi:10.1007/978-3-642-66282-9.
* E. M. Ouhabaz, *Analysis of Heat Equations on Domains*, Princeton Univ. Press, 2005,
  doi:10.1515/9781400826483.
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer, 1983, doi:10.1007/978-1-4612-5561-1.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib.SectorialForm

namespace ClosedAccretiveForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Dense range of injective associated operators -/

private lemma contraction_fix_of_adjoint_fix (V : H →L[ℂ] H) (hV : ‖V‖ ≤ 1) {y : H}
    (hfix : ContinuousLinearMap.adjoint V y = y) : V y = y := by
  have hnorm_le : ‖V y‖ ≤ ‖y‖ :=
    (V.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg y) hV)
  have hinner : ⟪V y, y⟫_ℂ = ⟪y, y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hfix]
  have hsq : ‖V y - y‖ ^ 2 ≤ 0 := by
    have hexp : ‖V y - y‖ ^ 2 = ‖V y‖ ^ 2 - 2 * (⟪V y, y⟫_ℂ).re + ‖y‖ ^ 2 := by
      have h1 := norm_sub_sq (𝕜 := ℂ) (V y) y
      simpa only [RCLike.re_to_complex] using h1
    have hself : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) y).symm
    have hsq_le : ‖V y‖ ^ 2 ≤ ‖y‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (V y), norm_nonneg y]) hnorm_le
    rw [hexp, hinner, hself]
    linarith
  have h0 : ‖V y - y‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (V y - y)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- If `a.operator` is injective (`a.operator.ker = ⊥`), then `a.operator` has dense range. -/
theorem denseRange_operator (a : ClosedAccretiveForm H) (hinj : a.operator.ker = ⊥) :
    DenseRange a.operator := by
  have hcl : a.operator.toFun.range.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro y hy
    have hy_orth : ∀ u : a.operator.domain, ⟪a.operator u, y⟫_ℂ = 0 := fun u ↦
      (Submodule.mem_orthogonal _ y).mp hy (a.operator u) ⟨u, rfl⟩
    have hR1_adj : a.adjoint.resolvent one_pos y = y := by
      refine ext_inner_left ℂ fun f ↦ ?_
      have hpair := ContinuousLinearMap.adjoint_inner_right (a.resolvent one_pos) f y
      rw [a.adjoint_resolvent one_pos] at hpair
      rw [hpair]
      have hres := a.operator_resolvent_add_smul one_pos f
      simp only [Complex.ofReal_one, one_smul] at hres
      have h0 : ⟪a.operator ⟨a.resolvent one_pos f, a.resolvent_mem_operator_domain one_pos f⟩,
          y⟫_ℂ = 0 := hy_orth _
      have hadd := congrArg (fun z ↦ ⟪z, y⟫_ℂ) hres
      rw [inner_add_left, h0, zero_add] at hadd
      exact hadd
    have hR1_norm : ‖a.resolvent one_pos‖ ≤ 1 := by
      simpa only [inv_one] using a.norm_resolvent_le one_pos
    have hR1_fix : a.resolvent one_pos y = y :=
      contraction_fix_of_adjoint_fix (a.resolvent one_pos) hR1_norm
        (by rw [a.adjoint_resolvent one_pos]; exact hR1_adj)
    have hy_dom : y ∈ a.operator.domain := hR1_fix ▸ a.resolvent_mem_operator_domain one_pos y
    have hLy : a.operator ⟨y, hy_dom⟩ = 0 := by
      have hres := a.operator_resolvent_add_smul one_pos y
      simp only [Complex.ofReal_one, one_smul] at hres
      have hsub : (⟨a.resolvent one_pos y, a.resolvent_mem_operator_domain one_pos y⟩ :
          a.operator.domain) = ⟨y, hy_dom⟩ := Subtype.ext hR1_fix
      rw [hsub, hR1_fix] at hres
      exact add_right_cancel (hres.trans (zero_add y).symm)
    have hy0 : (⟨y, hy_dom⟩ : a.operator.domain) = 0 :=
      (LinearPMap.ker_eq_bot'.mp hinj) ⟨y, hy_dom⟩ hLy
    exact congrArg Subtype.val hy0
  rw [DenseRange, show range a.operator = (a.operator.toFun.range : Set H) from rfl]
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr hcl

/-- Bridge from `Function.Injective a.operator` to `DenseRange a.operator`. -/
theorem denseRange_operator_of_injective (a : ClosedAccretiveForm H)
    (hinj : Function.Injective a.operator) : DenseRange a.operator :=
  a.denseRange_operator (LinearPMap.ker_eq_bot.mpr hinj)

/-- The inverse operator `a.operator.inverse` is densely defined when `a.operator` is injective. -/
theorem dense_inverse_operator_domain (a : ClosedAccretiveForm H) (hinj : a.operator.ker = ⊥) :
    Dense (a.operator.inverse.domain : Set H) := by
  rw [LinearPMap.inverse_domain]
  have hd : Dense (range a.operator) := a.denseRange_operator hinj
  have heq : (a.operator.toFun.range : Set H) = range a.operator := rfl
  rwa [heq]

/-! ### The inverse semigroup `U(s) = e^{-s L⁻¹}` -/

private lemma dense_neg_inverse_restrictScalars_domain (a : ClosedAccretiveForm H)
    (hinj : a.operator.ker = ⊥) :
    Dense (((-a.operator.inverse).restrictScalars ℝ).domain : Set H) := by
  have hset : (((-a.operator.inverse).restrictScalars ℝ).domain : Set H) =
      (a.operator.inverse.domain : Set H) := by
    ext x; exact LinearPMap.mem_restrictScalars_domain ℝ (-a.operator.inverse)
  rw [hset]
  exact a.dense_inverse_operator_domain hinj

/-- For an injective closed accretive form, `(-a.operator.inverse).restrictScalars ℝ` is
m-dissipative on `H`. -/
theorem isMDissipative_neg_inverse_operator (a : ClosedAccretiveForm H)
    (hinj : a.operator.ker = ⊥) :
    TauCeti.Semigroups.IsMDissipative ((-a.operator.inverse).restrictScalars ℝ) := by
  have hdiss : TauCeti.Semigroups.IsDissipative ((-a.operator.inverse).restrictScalars ℝ) := by
    let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    refine (TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos _).mpr fun y ↦ ?_
    have hy_dom : (y : H) ∈ a.operator.inverse.domain :=
      (LinearPMap.mem_restrictScalars_domain ℝ (-a.operator.inverse)).mp y.2
    have hy_ran : (y : H) ∈ a.operator.toFun.range :=
      (LinearPMap.inverse_domain (f := a.operator)) ▸ hy_dom
    rcases hy_ran with ⟨u, hu⟩
    have hinv : a.operator.inverse ⟨y.1, hy_dom⟩ = (u : H) :=
      LinearPMap.inverse_apply_eq (f := a.operator) hinj (y := ⟨y.1, hy_dom⟩) hu
    rw [real_inner_eq_re_inner, RCLike.re_to_complex, LinearPMap.restrictScalars_apply,
      LinearPMap.neg_apply, hinv, inner_neg_left, Complex.neg_re, neg_nonpos, ← hu]
    exact a.re_inner_operator_nonneg u
  refine hdiss.isMDissipative one_pos fun f ↦ ?_
  set u : a.operator.domain := ⟨a.resolvent one_pos f, a.resolvent_mem_operator_domain one_pos f⟩
  set y : H := a.operator u
  have hy_inv : y ∈ a.operator.inverse.domain := by
    rw [LinearPMap.inverse_domain]; exact ⟨u, rfl⟩
  refine ⟨⟨y, (LinearPMap.mem_restrictScalars_domain ℝ (-a.operator.inverse)).mpr hy_inv⟩, ?_⟩
  dsimp only
  rw [LinearPMap.restrictScalars_apply, LinearPMap.neg_apply, one_smul, sub_neg_eq_add,
    LinearPMap.inverse_apply_eq (f := a.operator) hinj (y := ⟨y, hy_inv⟩) (x := u) rfl]
  simpa only [u, y, Complex.ofReal_one, one_smul] using a.operator_resolvent_add_smul one_pos f

/-- The contraction semigroup `U(s) = e^{-s L⁻¹}` generated by `-a.operator.inverse` for an
injective closed accretive form `a`. -/
def inverseSemigroup (a : ClosedAccretiveForm H) (hinj : a.operator.ker = ⊥) :
    TauCeti.Semigroups.ContractionSemigroup H :=
  (a.isMDissipative_neg_inverse_operator hinj).yosidaLimitSemigroup
    (a.dense_neg_inverse_restrictScalars_domain hinj)

/-- At `s = 0`, `a.inverseSemigroup hinj 0` is the identity operator. -/
@[simp, grind =]
theorem inverseSemigroup_zero (a : ClosedAccretiveForm H) (hinj : a.operator.ker = ⊥) :
    a.inverseSemigroup hinj 0 = ContinuousLinearMap.id ℝ H :=
  (a.inverseSemigroup hinj).toStronglyContinuousSemigroup.map_zero

/-- The real infinitesimal generator of `a.inverseSemigroup hinj` is
`(-a.operator.inverse).restrictScalars ℝ`. -/
theorem inverseSemigroup_generator_eq (a : ClosedAccretiveForm H) (hinj : a.operator.ker = ⊥) :
    (a.inverseSemigroup hinj).toStronglyContinuousSemigroup.generator =
      (-a.operator.inverse).restrictScalars ℝ :=
  (a.isMDissipative_neg_inverse_operator hinj).yosidaLimitSemigroup_generator
    (a.dense_neg_inverse_restrictScalars_domain hinj)

/-- The inverse contraction semigroup `a.inverseSemigroup hinj` is complex linear. -/
theorem isComplexLinear_inverseSemigroup (a : ClosedAccretiveForm H) (hinj : a.operator.ker = ⊥) :
    (a.inverseSemigroup hinj).toStronglyContinuousSemigroup.IsComplexLinear :=
  TauCeti.Semigroups.StronglyContinuousSemigroup.isComplexLinear_of_generator_eq_restrictScalars
    (a.inverseSemigroup hinj).toStronglyContinuousSemigroup
    (a.inverseSemigroup_generator_eq hinj)

/-- Explicit resolvent formula for `a.inverseSemigroup hinj`:
`∫₀^∞ e^{-λ t} U(t) f dt = λ⁻¹ (f - λ⁻¹ (L + λ⁻¹)⁻¹ f)` for all `λ > 0`. -/
theorem inverseSemigroup_resolvent_apply (a : ClosedAccretiveForm H) (hinj : a.operator.ker = ⊥)
    {lam : ℝ} (hlam : 0 < lam) (f : H) :
    (a.inverseSemigroup hinj).resolvent lam hlam f =
      (lam⁻¹ : ℂ) • (f - (lam⁻¹ : ℂ) • a.resolvent (inv_pos.mpr hlam) f) := by
  set U := a.inverseSemigroup hinj
  set x : H := U.resolvent lam hlam f
  have hx_dom : x ∈ U.toStronglyContinuousSemigroup.generator.domain := by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
    exact U.resolvent_mem_domain lam hlam f
  have hri : lam • x - U.toStronglyContinuousSemigroup.generator ⟨x, hx_dom⟩ = f :=
    U.resolventRightInv lam hlam f
  have hx_inv : x ∈ a.operator.inverse.domain := by
    have h1 : x ∈ ((-a.operator.inverse).restrictScalars ℝ).domain :=
      (a.inverseSemigroup_generator_eq hinj) ▸ hx_dom
    exact (LinearPMap.mem_restrictScalars_domain ℝ (-a.operator.inverse)).mp h1
  have hgen_x : U.toStronglyContinuousSemigroup.generator ⟨x, hx_dom⟩ =
      -a.operator.inverse ⟨x, hx_inv⟩ := by
    have h1 := LinearPMap.congr_fun (a.inverseSemigroup_generator_eq hinj) hx_dom
      ((LinearPMap.mem_restrictScalars_domain ℝ (-a.operator.inverse)).mpr hx_inv)
    rw [h1, LinearPMap.restrictScalars_apply, LinearPMap.neg_apply]
  have hx_ran : x ∈ a.operator.toFun.range :=
    (LinearPMap.inverse_domain (f := a.operator)) ▸ hx_inv
  rcases hx_ran with ⟨u, hu⟩
  have hinv_x : a.operator.inverse ⟨x, hx_inv⟩ = (u : H) :=
    LinearPMap.inverse_apply_eq (f := a.operator) hinj (y := ⟨x, hx_inv⟩) hu
  have hu' : a.operator u = x := hu
  rw [hgen_x, hinv_x, sub_neg_eq_add, ← hu'] at hri
  have hri' : (lam : ℂ) • a.operator u + (u : H) = f := by
    rw [Complex.coe_smul]; exact hri
  have hlinv : 0 < lam⁻¹ := inv_pos.mpr hlam
  have hres_eq : a.operator u + ((lam⁻¹ : ℝ) : ℂ) • (u : H) = ((lam⁻¹ : ℝ) : ℂ) • f := by
    have hmul := congrArg (fun v : H ↦ ((lam⁻¹ : ℝ) : ℂ) • v) hri'
    rw [smul_add, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hlam.ne',
      Complex.ofReal_one, one_smul] at hmul
    exact hmul
  have hu_eq : (u : H) = ((lam⁻¹ : ℝ) : ℂ) • a.resolvent hlinv f := by
    have h1 := congrArg (a.resolvent hlinv) hres_eq
    rw [a.resolvent_operator_add_smul hlinv u, map_smul] at h1
    exact h1
  have hLu : a.operator u =
      ((lam⁻¹ : ℝ) : ℂ) • (f - ((lam⁻¹ : ℝ) : ℂ) • a.resolvent hlinv f) := by
    have hsub : a.operator u = ((lam⁻¹ : ℝ) : ℂ) • f - ((lam⁻¹ : ℝ) : ℂ) • (u : H) :=
      eq_sub_of_add_eq hres_eq
    rw [hsub, hu_eq, ← smul_sub]
  simpa only [Complex.ofReal_inv] using hu'.symm.trans hLu

/-- For `κ > 0`, the Laplace transform `∫₀^∞ e^{-t} U(κ t) f dt` equals `f - κ (L + κ)⁻¹ f`. -/
theorem integral_exp_neg_inverseSemigroup_apply (a : ClosedAccretiveForm H)
    (hinj : a.operator.ker = ⊥) {κ : ℝ} (hκ : 0 < κ) (f : H) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • a.inverseSemigroup hinj (κ * t).toNNReal f =
      f - (κ : ℂ) • a.resolvent hκ f := by
  set U := a.inverseSemigroup hinj
  have hκinv : 0 < κ⁻¹ := inv_pos.mpr hκ
  have hcomp := integral_comp_mul_left_Ioi
    (fun s : ℝ ↦ Real.exp (-(κ⁻¹ * s)) • U.realOperator s f) 0 hκ
  rw [mul_zero] at hcomp
  have hres : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(κ⁻¹ * s)) • U.realOperator s f =
      U.resolvent κ⁻¹ hκinv f := (U.resolvent_apply κ⁻¹ hκinv f).symm
  rw [hres, a.inverseSemigroup_resolvent_apply hinj hκinv f] at hcomp
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • U (κ * t).toNNReal f =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(κ⁻¹ * (κ * t))) • U.realOperator (κ * t) f := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul,
      TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
    rfl
  have hres_eq : a.resolvent (inv_pos.mpr hκinv) = a.resolvent hκ := by
    rw [a.resolvent_eq_neg_operator_resolvent, a.resolvent_eq_neg_operator_resolvent, inv_inv]
  rw [hcongr, hcomp, hres_eq, ← Complex.coe_smul, smul_smul, Complex.ofReal_inv, inv_inv,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hκ.ne'), one_smul]

/-! ### Commutation and shared resolvent helpers -/

/-- Contractivity bound `‖a.inverseSemigroup hinj s x‖ ≤ ‖x‖`. -/
theorem norm_inverseSemigroup_apply_le (a : ClosedAccretiveForm H)
    (hinj : a.operator.ker = ⊥) (s : ℝ≥0) (x : H) :
    ‖a.inverseSemigroup hinj s x‖ ≤ ‖x‖ :=
  ((a.inverseSemigroup hinj s).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg x) ((a.inverseSemigroup hinj).contracting s))

/-- The resolvents `a.resolvent hlam` and `a.resolvent hmu` commute. -/
theorem resolvent_comm_resolvent (a : ClosedAccretiveForm H) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (x : H) :
    a.resolvent hlam (a.resolvent hmu x) = a.resolvent hmu (a.resolvent hlam x) := by
  have h1 := LinearPMap.resolvent_comm
    (a.neg_ofReal_mem_resolventSet_operator hlam)
    (a.neg_ofReal_mem_resolventSet_operator hmu)
  have h2 := DFunLike.congr_fun h1 x
  simp only [ContinuousLinearMap.comp_apply] at h2
  rw [a.resolvent_eq_neg_operator_resolvent hlam, a.resolvent_eq_neg_operator_resolvent hmu]
  simp only [neg_apply, map_neg, neg_neg, h2]

/-- `a.inverseSemigroup hinj s` commutes with `a.resolvent hlam`. -/
theorem inverseSemigroup_comm_resolvent (a : ClosedAccretiveForm H)
    (hinj : a.operator.ker = ⊥) {lam : ℝ} (hlam : 0 < lam) (s : ℝ≥0) (x : H) :
    a.inverseSemigroup hinj s (a.resolvent hlam x) =
      a.resolvent hlam (a.inverseSemigroup hinj s x) := by
  set U := a.inverseSemigroup hinj
  set A := (-a.operator.inverse).restrictScalars ℝ
  have hmd := a.isMDissipative_neg_inverse_operator hinj
  have hdense := a.dense_neg_inverse_restrictScalars_domain hinj
  have hR_comm : ∀ (mu : ℝ), 0 < mu →
      Commute (LinearPMap.resolvent A mu) ((a.resolvent hlam).restrictScalars ℝ) := by
    intro mu hmu
    have hU_res : LinearPMap.resolvent A mu = U.resolvent mu hmu := by
      have h1 := U.generator_resolvent_eq hmu
      rwa [a.inverseSemigroup_generator_eq hinj] at h1
    rw [Commute, SemiconjBy]
    ext y
    change LinearPMap.resolvent A mu (a.resolvent hlam y) =
      a.resolvent hlam (LinearPMap.resolvent A mu y)
    rw [hU_res, a.inverseSemigroup_resolvent_apply hinj hmu,
      a.inverseSemigroup_resolvent_apply hinj hmu, map_smul, map_sub, map_smul,
      a.resolvent_comm_resolvent hlam (inv_pos.mpr hmu)]
  have hyos_comm : ∀ (mu : ℝ), 0 < mu →
      Commute (NormedSpace.exp ((s : ℝ) • LinearPMap.yosidaApproximation A mu))
        ((a.resolvent hlam).restrictScalars ℝ) := fun mu hmu ↦ by
    have hY : Commute ((s : ℝ) • LinearPMap.yosidaApproximation A mu)
        ((a.resolvent hlam).restrictScalars ℝ) := by
      rw [LinearPMap.yosidaApproximation_def, smul_sub, smul_smul, smul_smul]
      exact (((hR_comm mu hmu).smul_left _).sub_left ((Commute.one_left _).smul_left _))
    exact hY.exp_left
  have ht1 : Tendsto
      (fun mu : ℝ ↦ NormedSpace.exp ((s : ℝ) • LinearPMap.yosidaApproximation A mu)
        (a.resolvent hlam x)) atTop (𝓝 (U s (a.resolvent hlam x))) :=
    hmd.tendsto_yosidaLimitSemigroup hdense s (a.resolvent hlam x)
  have ht2 : Tendsto
      (fun mu : ℝ ↦ a.resolvent hlam
        (NormedSpace.exp ((s : ℝ) • LinearPMap.yosidaApproximation A mu) x))
      atTop (𝓝 (a.resolvent hlam (U s x))) :=
    ((a.resolvent hlam).continuous.tendsto (U s x)).comp
      (hmd.tendsto_yosidaLimitSemigroup hdense s x)
  refine tendsto_nhds_unique ht1 (ht2.congr' ?_)
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with mu (hmu : 0 < mu)
  have h := DFunLike.congr_fun (hyos_comm mu hmu).eq x
  exact h.symm

/-- `a.inverseSemigroup hinj s` commutes with `a.semigroup t`. -/
theorem inverseSemigroup_comm_semigroup (a : ClosedAccretiveForm H)
    (hinj : a.operator.ker = ⊥) (s t : ℝ≥0) (x : H) :
    a.inverseSemigroup hinj s (a.semigroup t x) =
      a.semigroup t (a.inverseSemigroup hinj s x) := by
  set S := a.semigroup
  set A := (-a.operator).restrictScalars ℝ
  have hmd := a.isMDissipative_neg_operator
  have hdense : Dense (A.domain : Set H) := by
    have hset : (A.domain : Set H) = (a.operator.domain : Set H) := by
      ext y; exact LinearPMap.mem_restrictScalars_domain ℝ (-a.operator)
    rw [hset]
    exact a.dense_operator_domain
  have hS_eq : hmd.yosidaLimitSemigroup hdense = S :=
    TauCeti.Semigroups.ContractionSemigroup.eq_of_generator_eq
      ((hmd.yosidaLimitSemigroup_generator hdense).trans a.semigroup_generator_eq.symm)
  have hR_comm : ∀ (mu : ℝ), 0 < mu →
      Commute (LinearPMap.resolvent A mu) (a.inverseSemigroup hinj s) := by
    intro mu hmu
    have hS_res : LinearPMap.resolvent A mu = (a.resolvent hmu).restrictScalars ℝ := by
      have h1 := a.generator_resolvent_eq_resolvent hmu
      rwa [a.semigroup_generator_eq] at h1
    rw [Commute, SemiconjBy]
    ext y
    change LinearPMap.resolvent A mu (a.inverseSemigroup hinj s y) =
      a.inverseSemigroup hinj s (LinearPMap.resolvent A mu y)
    rw [hS_res]
    exact (a.inverseSemigroup_comm_resolvent hinj hmu s y).symm
  have hyos_comm : ∀ (mu : ℝ), 0 < mu →
      Commute (NormedSpace.exp ((t : ℝ) • LinearPMap.yosidaApproximation A mu))
        (a.inverseSemigroup hinj s) := fun mu hmu ↦ by
    have hY : Commute ((t : ℝ) • LinearPMap.yosidaApproximation A mu)
        (a.inverseSemigroup hinj s) := by
      rw [LinearPMap.yosidaApproximation_def, smul_sub, smul_smul, smul_smul]
      exact (((hR_comm mu hmu).smul_left _).sub_left ((Commute.one_left _).smul_left _))
    exact hY.exp_left
  have ht1 : Tendsto
      (fun mu : ℝ ↦ a.inverseSemigroup hinj s
        (NormedSpace.exp ((t : ℝ) • LinearPMap.yosidaApproximation A mu) x))
      atTop (𝓝 (a.inverseSemigroup hinj s (S t x))) := by
    have h0 := hmd.tendsto_yosidaLimitSemigroup hdense t x
    rw [hS_eq] at h0
    exact ((a.inverseSemigroup hinj s).continuous.tendsto (S t x)).comp h0
  have ht2 : Tendsto
      (fun mu : ℝ ↦ NormedSpace.exp ((t : ℝ) • LinearPMap.yosidaApproximation A mu)
        (a.inverseSemigroup hinj s x))
      atTop (𝓝 (S t (a.inverseSemigroup hinj s x))) := by
    have h0 := hmd.tendsto_yosidaLimitSemigroup hdense t (a.inverseSemigroup hinj s x)
    rwa [hS_eq] at h0
  refine tendsto_nhds_unique ht1 (ht2.congr' ?_)
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with mu (hmu : 0 < mu)
  exact DFunLike.congr_fun (hyos_comm mu hmu).eq x

/-- The resolvent of `a.shift hκ` at `mu > 0` equals the resolvent of `a` at `mu + κ`. -/
theorem resolvent_shift_eq (a : ClosedAccretiveForm H) {κ : ℝ} (hκ : 0 ≤ κ)
    {mu : ℝ} (hmu : 0 < mu) :
    (a.shift hκ).resolvent hmu = a.resolvent (add_pos_of_pos_of_nonneg hmu hκ) := by
  ext f
  have hmk : 0 < mu + κ := add_pos_of_pos_of_nonneg hmu hκ
  set u : (a.shift hκ).operator.domain :=
    ⟨(a.shift hκ).resolvent hmu f, (a.shift hκ).resolvent_mem_operator_domain hmu f⟩
  have huL : (u : H) ∈ a.operator.domain := (a.operator_shift_domain hκ) ▸ u.2
  have heq : a.operator ⟨u, huL⟩ + ((mu + κ : ℝ) : ℂ) • (u : H) = f := by
    have h1 := (a.shift hκ).operator_resolvent_add_smul hmu f
    have h2 : (a.shift hκ).operator u = a.operator ⟨u, huL⟩ + (κ : ℂ) • (u : H) :=
      a.operator_shift_apply hκ u
    have h1' : (a.shift hκ).operator u + (mu : ℂ) • (u : H) = f := h1
    rw [h2] at h1'
    rw [Complex.ofReal_add, add_smul, ← h1']
    abel
  simpa only [a.resolvent_operator_add_smul hmk ⟨u, huL⟩] using congrArg (a.resolvent hmk) heq

/-- The first resolvent identity for `a.resolvent`:
`R_μ x - R_λ x = (λ - μ) • R_μ (R_λ x)`. -/
theorem resolvent_sub_resolvent_apply (a : ClosedAccretiveForm H) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (x : H) :
    a.resolvent hmu x - a.resolvent hlam x =
      ((lam - mu : ℝ) : ℂ) • a.resolvent hmu (a.resolvent hlam x) := by
  have h1 := LinearPMap.resolvent_sub_resolvent_apply
    (a.neg_ofReal_mem_resolventSet_operator hmu)
    (a.neg_ofReal_mem_resolventSet_operator hlam) x
  have heq : ∀ {r : ℝ} (hr : 0 < r) (v : H),
      a.operator.resolvent (-(r : ℂ)) v = -a.resolvent hr v := fun hr v ↦ by
    rw [a.resolvent_eq_neg_operator_resolvent hr, neg_apply, neg_neg]
  rw [heq hmu x, heq hlam x, map_neg, heq hmu (a.resolvent hlam x), neg_neg] at h1
  have hsub : -a.resolvent hmu x - -a.resolvent hlam x =
      -(a.resolvent hmu x - a.resolvent hlam x) := by abel
  have hsc : (-(lam : ℂ) - -(mu : ℂ)) = -((lam - mu : ℝ) : ℂ) := by rw [Complex.ofReal_sub]; ring
  rw [hsub, hsc, neg_smul] at h1
  exact neg_inj.mp h1

/-- Continuity of `s ↦ a.operator.resolvent (-(s : ℂ))` on `Set.Ioi 0`. -/
theorem continuousOn_operator_resolvent_neg (a : ClosedAccretiveForm H) :
    ContinuousOn (fun s : ℝ ↦ a.operator.resolvent (-(s : ℂ))) (Set.Ioi 0) := by
  intro s hs
  have hmem := a.neg_ofReal_mem_resolventSet_operator (mem_Ioi.mp hs)
  have hcont_at : ContinuousAt a.operator.resolvent (-(s : ℂ)) :=
    (TauCeti.LinearPMap.analyticAt_resolvent hmem).continuousAt
  have hmap : ContinuousAt (fun t : ℝ ↦ -(t : ℂ)) s :=
    Complex.continuous_ofReal.neg.continuousAt
  exact (hcont_at.comp (f := fun t : ℝ ↦ -(t : ℂ)) hmap).continuousWithinAt

/-- Uniform bound `‖(L + s I)⁻¹ (L u)‖ ≤ 2 ‖u‖` for `u ∈ D(L)` and `s > 0`. -/
theorem norm_resolvent_operator_le_two_mul (a : ClosedAccretiveForm H)
    (u : a.operator.domain) {s : ℝ} (hs : 0 < s) :
    ‖a.resolvent hs (a.operator u)‖ ≤ 2 * ‖(u : H)‖ := by
  have h1 : a.resolvent hs (a.operator u) = (u : H) - (s : ℂ) • a.resolvent hs (u : H) := by
    have h := a.resolvent_operator_add_smul hs u
    rw [map_add, map_smul] at h
    exact eq_sub_of_add_eq h
  rw [h1]
  have h2 : ‖(s : ℂ) • a.resolvent hs (u : H)‖ ≤ ‖(u : H)‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    calc s * ‖a.resolvent hs (u : H)‖
        ≤ s * (s⁻¹ * ‖(u : H)‖) := mul_le_mul_of_nonneg_left
            (((a.resolvent hs).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (a.norm_resolvent_le hs) (norm_nonneg _))) hs.le
      _ = ‖(u : H)‖ := by rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  linarith [norm_sub_le (u : H) ((s : ℂ) • a.resolvent hs (u : H))]

/-- Continuity of `s ↦ a.resolvent hs (a.operator u)` on `Set.Ioi 0`. -/
theorem continuousOn_resolvent_operator_apply (a : ClosedAccretiveForm H)
    (u : a.operator.domain) :
    ContinuousOn (fun s : ℝ ↦ if hs : 0 < s then a.resolvent hs (a.operator u) else 0)
      (Set.Ioi 0) := by
  refine (a.continuousOn_operator_resolvent_neg.clm_apply
    (continuousOn_const (c := -(a.operator u)))).congr fun s (hs : 0 < s) ↦ ?_
  simp only [hs, ↓reduceDIte, a.resolvent_eq_neg_operator_resolvent hs, neg_apply, map_neg]

/-! ### Balakrishnan resolvent integral representation of `a.fracPower hα` -/

private noncomputable def rpowLevyWeight (α : ℝ) (t : ℝ≥0) : ℝ≥0 :=
  ((α / Real.Gamma (1 - α)) * (t : ℝ) ^ (-(α + 1))).toNNReal

private noncomputable def rpowLevyMeasure (α : ℝ) : Measure ℝ≥0 :=
  ((volume.restrict (Set.Ioi (0 : ℝ))).map Real.toNNReal).withDensity
    fun t : ℝ≥0 ↦ (rpowLevyWeight α t : ℝ≥0∞)

private lemma measurable_rpowLevyWeight (α : ℝ) : Measurable (rpowLevyWeight α) :=
  measurable_real_toNNReal.comp
    (measurable_const.mul (measurable_coe_nnreal_real.pow_const _))

private lemma integral_rpowLevyMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {g : ℝ≥0 → E} (hg : Continuous g) :
    ∫ t : ℝ≥0, g t ∂(rpowLevyMeasure α) =
      (α / Real.Gamma (1 - α)) •
        ∫ t in Set.Ioi (0 : ℝ), t ^ (-(α + 1)) • g t.toNNReal := by
  have hc_pos : 0 < α / Real.Gamma (1 - α) := div_pos hα0 (Real.Gamma_pos_of_pos (sub_pos.mpr hα1))
  rw [rpowLevyMeasure, integral_withDensity_eq_integral_smul (measurable_rpowLevyWeight α)]
  have hmeas_smul : AEStronglyMeasurable (fun t : ℝ≥0 ↦ rpowLevyWeight α t • g t)
      ((volume.restrict (Set.Ioi (0 : ℝ))).map Real.toNNReal) :=
    ((measurable_rpowLevyWeight α).coe_nnreal_real.aestronglyMeasurable).smul
      hg.aestronglyMeasurable
  rw [integral_map measurable_real_toNNReal.aemeasurable hmeas_smul, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  change (rpowLevyWeight α t.toNNReal : ℝ) • g t.toNNReal = _
  dsimp only [rpowLevyWeight]
  rw [Real.coe_toNNReal t ht.le,
    Real.coe_toNNReal _ (mul_nonneg hc_pos.le (Real.rpow_nonneg ht.le _)), mul_smul]

private lemma isBernsteinLevyMeasure_rpowLevyMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    TauCeti.IsBernsteinLevyMeasure (rpowLevyMeasure α) := by
  have hc_pos : 0 < α / Real.Gamma (1 - α) := div_pos hα0 (Real.Gamma_pos_of_pos (sub_pos.mpr hα1))
  rw [TauCeti.isBernsteinLevyMeasure_iff]
  constructor
  · rw [rpowLevyMeasure, withDensity_apply _ (measurableSet_singleton (0 : ℝ≥0))]
    have hzero : ((volume.restrict (Set.Ioi (0 : ℝ))).map Real.toNNReal) {0} = 0 := by
      rw [Measure.map_apply measurable_real_toNNReal (measurableSet_singleton 0),
        Measure.restrict_apply (measurable_real_toNNReal (measurableSet_singleton 0))]
      have hemp : Real.toNNReal ⁻¹' {0} ∩ Set.Ioi (0 : ℝ) = ∅ := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioi,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro h0 ht
        linarith [Real.toNNReal_eq_zero.mp h0]
      rw [hemp, measure_empty]
    exact setLIntegral_measure_zero _ _ hzero
  · rw [rpowLevyMeasure, integrable_withDensity_iff_integrable_smul (measurable_rpowLevyWeight α)]
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ≥0 ↦ rpowLevyWeight α x • min 1 (x : ℝ))
        ((volume.restrict (Set.Ioi (0 : ℝ))).map Real.toNNReal) :=
      ((measurable_rpowLevyWeight α).coe_nnreal_real.aestronglyMeasurable).smul
        (measurable_const.min measurable_coe_nnreal_real).aestronglyMeasurable
    rw [integrable_map_measure hmeas measurable_real_toNNReal.aemeasurable]
    have hdom : IntegrableOn (fun t : ℝ ↦
        (α / Real.Gamma (1 - α)) * (t ^ (-(α + 1)) * min 1 t)) (Set.Ioi (0 : ℝ)) := by
      have hbase : IntegrableOn (fun t : ℝ ↦ t ^ (-(α + 1)) * min 1 t) (Set.Ioi (0 : ℝ)) := by
        have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
          (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
        rw [hsplit, integrableOn_union]
        constructor
        · have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ (-α)) (Set.Ioc 0 1) := by
            rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
            exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
          refine IntegrableOn.congr_fun hint1 (fun t ht ↦ ?_) measurableSet_Ioc
          rw [min_eq_right ht.2, ← Real.rpow_add_one ht.1.ne', show -(α + 1) + 1 = -α by ring]
        · have hint2 : IntegrableOn (fun t : ℝ ↦ t ^ (-(α + 1))) (Set.Ioi 1) :=
            integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
          refine IntegrableOn.congr_fun hint2 (fun t ht ↦ ?_) measurableSet_Ioi
          rw [min_eq_left (mem_Ioi.mp ht).le, mul_one]
      exact hbase.const_mul _
    refine IntegrableOn.congr_fun hdom (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    change _ = (rpowLevyWeight α t.toNNReal : ℝ) * min 1 (t.toNNReal : ℝ)
    dsimp only [rpowLevyWeight]
    rw [Real.coe_toNNReal t ht.le,
      Real.coe_toNNReal _ (mul_nonneg hc_pos.le (Real.rpow_nonneg ht.le _)), mul_assoc]

private lemma eqOn_rpow_bernsteinLevyKhintchineExponent {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Set.EqOn (fun s : ℝ ↦ s ^ α)
      (TauCeti.bernsteinLevyKhintchineExponent 0 0 (rpowLevyMeasure α)) (Set.Ici 0) := by
  intro s hs
  rw [TauCeti.bernsteinLevyKhintchineExponent_apply, TauCeti.bernsteinLevyJumpExponent_apply,
    zero_add, zero_mul, zero_add]
  by_cases hs0 : s = 0
  · subst hs0
    simp [Real.zero_rpow hα0.ne']
  have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  have hcont_ker : Continuous (fun t : ℝ≥0 ↦ 1 - Real.exp (-(s * (t : ℝ)))) :=
    continuous_const.sub (Real.continuous_exp.comp
      (continuous_const.mul continuous_subtype_val).neg)
  rw [integral_rpowLevyMeasure hα0 hα1 hcont_ker]
  have hcongr : ∫ t in Set.Ioi (0 : ℝ),
        t ^ (-(α + 1)) • (1 - Real.exp (-(s * (t.toNNReal : ℝ)))) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ (-(α + 1)) * (1 - Real.exp (-(s * t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [Real.coe_toNNReal t ht.le, smul_eq_mul]
  rw [hcongr, smul_eq_mul]
  have hftc : ∀ t : ℝ, 0 < t →
      1 - Real.exp (-(s * t)) = ∫ r in Set.Ioo (0 : ℝ) s, t * Real.exp (-(r * t)) := by
    intro t _
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs_pos.le]
    have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) s,
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-(x * t))) (t * Real.exp (-(r * t))) r := fun r _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -(x * t)) (-t) r := by
        have h0 : HasDerivAt (fun x : ℝ ↦ x * (-t)) (1 * (-t)) r :=
          (hasDerivAt_id r).mul_const (-t)
        rw [one_mul] at h0
        exact h0.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by ring)
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x * t)))
          (Real.exp (-(r * t)) * (-t)) r := (Real.hasDerivAt_exp _).comp r h1
      exact h2.neg.congr_deriv (by ring)
    have hcont : ContinuousOn (fun r : ℝ ↦ t * Real.exp (-(r * t))) (Set.uIcc 0 s) := by
      fun_prop
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    simp only [zero_mul, neg_zero, Real.exp_zero, sub_neg_eq_add] at hval
    linarith
  have hprod : Integrable
      (Function.uncurry fun t r : ℝ ↦ t ^ (-α) * Real.exp (-(r * t)))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (0 : ℝ) s))) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun t r : ℝ ↦ t ^ (-α) * Real.exp (-(r * t)))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (0 : ℝ) s))) :=
      Measurable.aestronglyMeasurable (by fun_prop)
    rw [integrable_prod_iff' hmeas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have h := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 1 - α) (r := r)
        (sub_pos.mpr hα1) hr.1
      refine IntegrableOn.congr_fun h (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp only [Function.uncurry]
      rw [show (1 - α) - 1 = -α by ring]
    · have hint_r : IntegrableOn (fun r : ℝ ↦ (1 / r) ^ (1 - α) * Real.Gamma (1 - α))
          (Set.Ioo (0 : ℝ) s) := by
        have h1 : IntegrableOn (fun r : ℝ ↦ r ^ (α - 1)) (Set.Ioo 0 s) := by
          rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
            ← intervalIntegrable_iff_integrableOn_Ioc_of_le hs_pos.le]
          exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have h2 : IntegrableOn (fun r : ℝ ↦ r ^ (α - 1) * Real.Gamma (1 - α)) (Set.Ioo 0 s) :=
          h1.mul_const (Real.Gamma (1 - α))
        refine IntegrableOn.congr_fun h2 (fun r hr ↦ ?_) measurableSet_Ioo
        rw [one_div, Real.inv_rpow hr.1.le, ← Real.rpow_neg hr.1.le, show -(1 - α) = α - 1 by ring]
      refine IntegrableOn.congr_fun hint_r (fun r hr ↦ ?_) measurableSet_Ioo
      dsimp only [Function.uncurry]
      have hnn : ∫ t in Set.Ioi (0 : ℝ), ‖t ^ (-α) * Real.exp (-(r * t))‖ =
          ∫ t in Set.Ioi (0 : ℝ), t ^ ((1 - α) - 1) * Real.exp (-(r * t)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)),
          show (1 - α) - 1 = -α by ring]
      rw [hnn, Real.integral_rpow_mul_exp_neg_mul_Ioi (sub_pos.mpr hα1) hr.1]
  have h1 : ∫ t in Set.Ioi (0 : ℝ), t ^ (-(α + 1)) * (1 - Real.exp (-(s * t))) =
      ∫ t in Set.Ioi (0 : ℝ), ∫ r in Set.Ioo (0 : ℝ) s, t ^ (-α) * Real.exp (-(r * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [hftc t ht, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
    rw [← mul_assoc, ← Real.rpow_add_one ht.ne', show -(α + 1) + 1 = -α by ring]
  rw [h1, integral_integral_swap hprod]
  have h2 : ∫ r in Set.Ioo (0 : ℝ) s, ∫ t in Set.Ioi (0 : ℝ), t ^ (-α) * Real.exp (-(r * t)) =
      Real.Gamma (1 - α) * ∫ r in Set.Ioo (0 : ℝ) s, r ^ (α - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have heq : ∫ t in Set.Ioi (0 : ℝ), t ^ (-α) * Real.exp (-(r * t)) =
        ∫ t in Set.Ioi (0 : ℝ), t ^ ((1 - α) - 1) * Real.exp (-(r * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [show (1 - α) - 1 = -α by ring]
    rw [heq, Real.integral_rpow_mul_exp_neg_mul_Ioi (sub_pos.mpr hα1) hr.1,
      one_div, Real.inv_rpow hr.1.le, ← Real.rpow_neg hr.1.le, show -(1 - α) = α - 1 by ring,
      mul_comm]
  rw [h2, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs_pos.le,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 1)),
    show (α - 1) + 1 = α by ring, Real.zero_rpow hα0.ne', sub_zero]
  have hGne : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
  have hαne : α ≠ 0 := hα0.ne'
  field_simp

/-- Integrability of the Balakrishnan integrand `s ↦ s^{α - 1} (L + s I)⁻¹ (L u)` on `(0, ∞)` for
`α ∈ (0, 1)` and `u ∈ D(L)`. -/
theorem integrableOn_balakrishnan_integrand (a : ClosedAccretiveForm H)
    {α : ℝ} (hα0 : 0 < α) (hαlt : α < 1) (u : a.operator.domain) :
    IntegrableOn (fun s : ℝ ↦
        if hs : 0 < s then s ^ (α - 1) • a.resolvent hs (a.operator u) else 0) (Set.Ioi 0) := by
  have hRLu_cont := a.continuousOn_resolvent_operator_apply u
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, integrableOn_union]
  constructor
  · have hdom : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1) * (2 * ‖(u : H)‖)) (Set.Ioc 0 1) := by
      have hpow : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1)) (Set.Ioc 0 1) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact hpow.mul_const _
    refine hdom.mono' ?_ ?_
    · have h1 : ContinuousOn (fun s : ℝ ↦ s ^ (α - 1) •
          (if hs : 0 < s then a.resolvent hs (a.operator u) else 0)) (Set.Ioc 0 1) :=
        ((continuousOn_id.rpow_const fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne').smul
          hRLu_cont).mono Set.Ioc_subset_Ioi_self
      refine (h1.aestronglyMeasurable measurableSet_Ioc).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simp only [hs.1, ↓reduceDIte]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simp only [hs.1, ↓reduceDIte]
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
      exact mul_le_mul_of_nonneg_left (a.norm_resolvent_operator_le_two_mul u hs.1)
        (Real.rpow_nonneg hs.1.le _)
  · have hdom : IntegrableOn (fun s : ℝ ↦ s ^ (α - 2) * ‖a.operator u‖) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).mul_const _
    refine hdom.mono' ?_ ?_
    · have h1 : ContinuousOn (fun s : ℝ ↦ s ^ (α - 1) •
          (if hs : 0 < s then a.resolvent hs (a.operator u) else 0)) (Set.Ioi 1) :=
        ((continuousOn_id.rpow_const fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne').smul
          hRLu_cont).mono (Set.Ioi_subset_Ioi zero_le_one)
      refine (h1.aestronglyMeasurable measurableSet_Ioi).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
      have hs0 : 0 < s := lt_trans zero_lt_one hs
      simp only [hs0, ↓reduceDIte]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
      have hs0 : 0 < s := lt_trans zero_lt_one hs
      simp only [hs0, ↓reduceDIte]
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
      have hbd2 : ‖a.resolvent hs0 (a.operator u)‖ ≤ s⁻¹ * ‖a.operator u‖ :=
        ((a.resolvent hs0).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (a.norm_resolvent_le hs0) (norm_nonneg _))
      calc s ^ (α - 1) * ‖a.resolvent hs0 (a.operator u)‖
          ≤ s ^ (α - 1) * (s⁻¹ * ‖a.operator u‖) :=
            mul_le_mul_of_nonneg_left hbd2 (Real.rpow_nonneg hs0.le _)
        _ = s ^ (α - 2) * ‖a.operator u‖ := by
            rw [← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hs0,
              show α - 1 + -1 = α - 2 by ring]

/-- **Balakrishnan resolvent representation** of `a.fracPower hα` on `D(L)` for `α ∈ (0, 1)`. -/
theorem fracPower_eq_balakrishnan_integral (a : ClosedAccretiveForm H)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hαlt : α < 1) (u : a.operator.domain) :
    a.fracPower hα ⟨u, a.operator_domain_le_fracPower_domain hα u.2⟩ =
      (Real.sin (Real.pi * α) / Real.pi) •
        ∫ s in Set.Ioi (0 : ℝ),
          if hs : 0 < s then s ^ (α - 1) • a.resolvent hs (a.operator u) else 0 := by
  have hα0 : 0 < α := hα.1
  have h1α : 0 < 1 - α := sub_pos.mpr hαlt
  have hf : TauCeti.IsBernsteinFunction (fun s : ℝ ↦ s ^ α) :=
    TauCeti.isBernsteinFunction_rpow hα0.le hα.2
  have hν := isBernsteinLevyMeasure_rpowLevyMeasure hα0 hαlt
  have hf_eq := eqOn_rpow_bernsteinLevyKhintchineExponent hα0 hαlt
  have huS : (u : H) ∈ a.semigroup.toStronglyContinuousSemigroup.domain := by
    rw [← a.semigroup.toStronglyContinuousSemigroup.generator_domain, a.semigroup_generator_eq]
    exact (LinearPMap.mem_restrictScalars_domain ℝ (-a.operator)).mpr u.2
  have hgen := a.semigroup.generator_subordinate hf le_rfl hν hf_eq huS
  have hfp : a.fracPower hα ⟨u, a.operator_domain_le_fracPower_domain hα u.2⟩ =
      -((a.semigroup.subordinate hf).toStronglyContinuousSemigroup.generator
        ⟨u, by
          rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
          exact a.semigroup.mem_subordinate_domain hf huS⟩) := by
    have hdom := a.operator_domain_le_fracPower_domain hα u.2
    have hdom_c : (u : H) ∈
        (-((a.fracSemigroup hα).toStronglyContinuousSemigroup.complexGenerator
          (a.isComplexLinear_fracSemigroup hα))).domain := (a.fracPower_def hα) ▸ hdom
    rw [LinearPMap.congr_fun (a.fracPower_def hα) hdom hdom_c, LinearPMap.neg_apply,
      TauCeti.Semigroups.StronglyContinuousSemigroup.complexGenerator_apply]
    have hgen_eq : (a.fracSemigroup hα).toStronglyContinuousSemigroup.generator =
        (a.semigroup.subordinate hf).toStronglyContinuousSemigroup.generator := by
      rw [a.fracSemigroup_eq_subordinate hα hf]
    exact congrArg Neg.neg (LinearPMap.congr_fun hgen_eq _ _)
  rw [hfp, hgen, zero_smul, neg_zero, zero_smul, zero_add, zero_add]
  have hcont_orb : Continuous (fun t : ℝ≥0 ↦ a.semigroup t (u : H) - (u : H)) :=
    (a.semigroup.continuous_orbit (u : H)).sub continuous_const
  rw [integral_rpowLevyMeasure hα0 hαlt hcont_orb, ← smul_neg, ← integral_neg]
  have hcongr1 : ∫ t in Set.Ioi (0 : ℝ), -(t ^ (-(α + 1)) • (a.semigroup t.toNNReal (u : H) - u)) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ (-(α + 1)) • ((u : H) - a.semigroup t.toNNReal (u : H)) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [← smul_neg, neg_sub]
  rw [hcongr1]
  have hint_Ioi : IntegrableOn
      (fun t : ℝ ↦ t ^ (-(α + 1)) • ((u : H) - a.semigroup t.toNNReal (u : H))) (Set.Ioi 0) := by
    have hc_pos : 0 < α / Real.Gamma (1 - α) := div_pos hα0 (Real.Gamma_pos_of_pos h1α)
    have h1 := (a.semigroup.integrable_orbit_sub_of_isBernsteinLevyMeasure hν huS).neg
    rw [rpowLevyMeasure, integrable_withDensity_iff_integrable_smul (measurable_rpowLevyWeight α)]
      at h1
    have h2 : IntegrableOn (fun t : ℝ ↦
        (rpowLevyWeight α t.toNNReal : ℝ) • -(a.semigroup t.toNNReal (u : H) - (u : H)))
        (Set.Ioi 0) :=
      (integrable_map_measure h1.aestronglyMeasurable
        measurable_real_toNNReal.aemeasurable).mp h1
    have h3 : IntegrableOn (fun t : ℝ ↦
        (α / Real.Gamma (1 - α)) • (t ^ (-(α + 1)) • ((u : H) - a.semigroup t.toNNReal (u : H))))
        (Set.Ioi 0) := by
      refine IntegrableOn.congr_fun h2 (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
      dsimp only [rpowLevyWeight]
      rw [Real.coe_toNNReal t ht.le,
        Real.coe_toNNReal _ (mul_nonneg hc_pos.le (Real.rpow_nonneg ht.le _)),
        mul_smul, neg_sub]
    have h4 : IntegrableOn (fun t : ℝ ↦ (α / Real.Gamma (1 - α))⁻¹ •
        ((α / Real.Gamma (1 - α)) • (t ^ (-(α + 1)) • ((u : H) - a.semigroup t.toNNReal (u : H)))))
        (Set.Ioi 0) := h3.smul (α / Real.Gamma (1 - α))⁻¹
    refine IntegrableOn.congr_fun h4 (fun t _ ↦ ?_) measurableSet_Ioi
    rw [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
  rw [TauCeti.integral_Ioi_rpow_neg_smul (by linarith : -1 < α) hint_Ioi, smul_smul]
  have hconst : (α / Real.Gamma (1 - α)) * (Real.Gamma (α + 1))⁻¹ =
      Real.sin (Real.pi * α) / Real.pi := by
    rw [Real.Gamma_add_one hα0.ne', mul_inv,
      show α / Real.Gamma (1 - α) * (α⁻¹ * (Real.Gamma α)⁻¹) =
        (α * α⁻¹) * (Real.Gamma α * Real.Gamma (1 - α))⁻¹ by ring,
      mul_inv_cancel₀ hα0.ne', one_mul, Real.Gamma_mul_Gamma_one_sub α, inv_div]
  rw [hconst]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  simp only [hs, ↓reduceDIte]
  have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(t * s)) • (u : H)) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ (t ^ ((1 : ℝ) - 1) * Real.exp (-(s * t))) • (u : H))
        (Set.Ioi 0) :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi one_pos hs).smul_const (u : H)
    refine IntegrableOn.congr_fun h1 (fun t _ ↦ ?_) measurableSet_Ioi
    rw [sub_self, Real.rpow_zero, one_mul, mul_comm s t]
  have hint_semi : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(t * s)) • a.semigroup t.toNNReal (u : H)) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ (t ^ ((1 : ℝ) - 1) * Real.exp (-(s * t))) * ‖(u : H)‖)
        (Set.Ioi 0) :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi one_pos hs).mul_const ‖(u : H)‖
    refine h1.mono' ?_ ?_
    · have hcont : ContinuousOn
          (fun t : ℝ ↦ Real.exp (-(t * s)) • a.semigroup t.toNNReal (u : H)) (Set.Ioi 0) :=
        ((Real.continuous_exp.comp (continuous_id.mul continuous_const).neg).smul
          ((a.semigroup.continuous_orbit (u : H)).comp continuous_real_toNNReal)).continuousOn
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [sub_self, Real.rpow_zero, one_mul, mul_comm s t, norm_smul,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (((a.semigroup _).le_opNorm (u : H)).trans
          (mul_le_of_le_one_left (norm_nonneg _) (a.semigroup.contracting _)))
        (Real.exp_nonneg _)
  have hsub_int : ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(t * s)) • ((u : H) - a.semigroup t.toNNReal (u : H)) =
      s⁻¹ • (u : H) - a.resolvent hs (u : H) := by
    rw [show (∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-(t * s)) • ((u : H) - a.semigroup t.toNNReal (u : H))) =
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t * s)) • (u : H)) -
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t * s)) • a.semigroup t.toNNReal (u : H) from by
      rw [← integral_sub hint_exp hint_semi]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ smul_sub _ _ _]
    congr 1
    · rw [integral_smul_const]
      have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi one_pos hs
      simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one,
        one_div] at h1
      rw [← h1]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [mul_comm t s]
    · have heq_op : a.semigroup.resolvent s hs (u : H) = a.resolvent hs (u : H) := by
        rw [← a.semigroup.generator_resolvent_eq hs, a.generator_resolvent_eq_resolvent hs]; rfl
      rw [← heq_op, a.semigroup.resolvent_apply s hs (u : H)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [mul_comm t s, TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
      rfl
  rw [hsub_int, smul_sub, smul_smul,
    show s ^ α * s⁻¹ = s ^ (α - 1) by rw [Real.rpow_sub_one hs.ne', div_eq_mul_inv]]
  have hRLu : a.resolvent hs (a.operator u) = (u : H) - (s : ℂ) • a.resolvent hs (u : H) := by
    have h1 := a.resolvent_operator_add_smul hs u
    rw [map_add, map_smul] at h1
    exact eq_sub_of_add_eq h1
  rw [hRLu, smul_sub, Complex.coe_smul, smul_smul,
    show s ^ (α - 1) * s = s ^ α by rw [Real.rpow_sub_one hs.ne', div_mul_cancel₀ _ hs.ne']]

end ClosedAccretiveForm

/-! ### Non-vacuity witness on `ℂ` -/

section Witness

/-- Non-vacuity witness: `identityForm.operator` is injective (`ker = ⊥`). -/
theorem ker_operator_identityForm : identityForm.operator.ker = ⊥ := by
  rw [LinearPMap.ker_eq_bot']
  intro u hu
  have hcoerc := identityForm.re_inner_operator_ge_of_isCoercive isCoercive_identityForm u
  rw [hu, inner_zero_right, Complex.zero_re, one_mul] at hcoerc
  have hn : ‖(u : ℂ)‖ = 0 := by nlinarith [norm_nonneg (u : ℂ)]
  exact Subtype.ext (norm_eq_zero.mp hn)

end Witness

end PaperLib.SectorialForm
