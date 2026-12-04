/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.UnboundedGenerator
public import TauCeti.MeasureTheory.Function.BoundedBorel

import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.ODE.Gronwall

/-!
# Spectral Truncation Approximation and CPTP for Unbounded GKSL Semigroups

This module constructs bounded spectral truncations `spectralCutHamiltonian H₀ hH₀ N` of an
unbounded self-adjoint Hamiltonian `H₀`, proves strong trace-norm convergence
`tendsto_exp_smul_lindbladianCLM_spectralCut` via Duhamel's variation-of-constants identity and
Gronwall's inequality, and deduces complete positivity, trace preservation, positivity
preservation, density-state preservation, and exact trace-norm contraction for
`PaperLib.QuantumDynamics.unboundedLindbladSemigroup`.

## Main declarations

- `PaperLib.QuantumDynamics.spectralCutSymbol`, `PaperLib.QuantumDynamics.spectralCutSymbol_apply`,
  `PaperLib.QuantumDynamics.spectralCutHamiltonian`,
  `PaperLib.QuantumDynamics.isSelfAdjoint_spectralCutHamiltonian`: bounded spectral cutoffs
  `H_N = ∫_{[-N, N]} λ dP_{H₀}(λ)`.
- `PaperLib.QuantumDynamics.tendsto_exp_smul_lindbladianCLM_spectralCut`: strong trace-norm
  convergence of truncated bounded GKSL semigroups to `unboundedLindbladSemigroup`.
- `PaperLib.QuantumDynamics.isTraceClassCPTP_unboundedLindbladSemigroup`,
  `PaperLib.QuantumDynamics.isTraceClassPositive_unboundedLindbladSemigroup`,
  `PaperLib.QuantumDynamics.isDensityState_unboundedLindbladSemigroup`,
  `PaperLib.QuantumDynamics.traceClassTraceCLM_unboundedLindbladSemigroup`,
  `PaperLib.QuantumDynamics.norm_unboundedLindbladSemigroup_apply_le`,
  `PaperLib.QuantumDynamics.norm_unboundedLindbladSemigroup_le_one`,
  `PaperLib.QuantumDynamics.norm_unboundedLindbladSemigroup_eq_one`: CPTP and contraction theorems.

## References

* O. Bratteli and D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics*, Vol. 2,
  2nd ed., Springer, 1997, `doi:10.1007/978-3-662-03444-6`.
* B. Simon, *Trace Ideals and Their Applications*, 2nd ed., AMS, 2005, `doi:10.1090/surv/120`.
* G. Lindblad, "On the generators of quantum dynamical semigroups", *Commun. Math. Phys.* **48**
  (1976), 119–130, `doi:10.1007/BF01608499`.
* A. M. Chebotarev and F. Fagnola, "Sufficient conditions for conservativity of quantum dynamical
  semigroups", *J. Funct. Anal.* **118** (1993), 131–153, `doi:10.1006/jfan.1993.1140`.
* A. M. Chebotarev and F. Fagnola, "Sufficient conditions for conservativity of minimal quantum
  dynamical semigroups", *J. Funct. Anal.* **153** (1998), 382–404, `doi:10.1006/jfan.1997.3189`.

All results are proved under standard Lean axioms.
-/

public section
noncomputable section

open ContinuousLinearMap (adjoint)
open Filter Finset InnerProductSpace MeasureTheory Set TauCeti intervalIntegral
open PaperLib.OperatorIdeal
open scoped ComplexOrder ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.QuantumDynamics

universe u

section PositivityLimit

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma isPositive_of_tendsto_op {α : Type*} {l : Filter α} [l.NeBot]
    {F : α → H →L[ℂ] H} {A : H →L[ℂ] H}
    (hF : ∀ᶠ a in l, (F a).IsPositive) (hlim : Tendsto F l (𝓝 A)) : A.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  let psi : H →L[ℝ] ℂ :=
    (Complex.conjCLE.toContinuousLinearMap).comp ((innerSL ℂ x).restrictScalars ℝ)
  have hpsi : ∀ y : H, psi y = ⟪y, x⟫_ℂ := fun y ↦ by simp [psi, inner_conj_symm]
  have h_in : Tendsto (fun a ↦ ⟪F a x, x⟫_ℂ) l (𝓝 ⟪A x, x⟫_ℂ) := by
    have h1 := ((ContinuousLinearMap.apply ℂ H x).continuous.tendsto A).comp hlim
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, hpsi] using
      (psi.continuous.tendsto (A x)).comp h1
  have h_re : Tendsto (fun a ↦ RCLike.re ⟪F a x, x⟫_ℂ) l (𝓝 (RCLike.re ⟪A x, x⟫_ℂ)) :=
    (RCLike.reCLM.continuous.tendsto _).comp h_in
  have h_coe : Tendsto (fun a ↦ (RCLike.re ⟪F a x, x⟫_ℂ : ℂ)) l (𝓝 (RCLike.re ⟪A x, x⟫_ℂ : ℂ)) :=
    (Complex.ofRealCLM.continuous.tendsto _).comp h_re
  have h_eq : ∀ᶠ a in l, ⟪F a x, x⟫_ℂ = (RCLike.re ⟪F a x, x⟫_ℂ : ℂ) :=
    hF.mono fun a ha ↦ ((ContinuousLinearMap.isPositive_iff_complex (F a)).1 ha x).1.symm
  exact ⟨tendsto_nhds_unique h_coe (h_in.congr' h_eq),
    ge_of_tendsto h_re (hF.mono fun a ha ↦
      ((ContinuousLinearMap.isPositive_iff_complex (F a)).1 ha x).2)⟩

private lemma norm_unitaryGroupCLM_le_one (U : TauCeti.Semigroups.StronglyContinuousGroup H)
    (hU : U.IsUnitary) (t : ℝ) : ‖PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, PaperLib.ContinuousLinearMap.unitaryGroupCLM_apply]
    exact (U t).le_opNorm x |>.trans (mul_le_of_le_one_left (norm_nonneg x) (hU.opNorm_le_one t))

end PositivityLimit

section UnboundedCPTPSec

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma linearPMap_eq_apply_real {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {f g : E →ₗ.[ℝ] F} (h : f = g) {x : E}
    (hf : x ∈ f.domain) (hg : x ∈ g.domain) : f ⟨x, hf⟩ = g ⟨x, hg⟩ := by
  subst h
  rfl

private lemma norm_unitaryConjCLM_le_of_norm_le_one (W' : H →L[ℂ] H) (hW' : ‖W'‖ ≤ 1) :
    ‖unitaryConjCLM W'‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun σ' ↦ ?_
  rw [one_mul]
  calc ‖unitaryConjCLM W' σ'‖
      ≤ (‖W'‖ * ‖adjoint W'‖) * ‖σ'‖ := (unitaryConjCLM W').le_opNorm σ' |>.trans
        (mul_le_mul_of_nonneg_right
          (unitaryConjCLM_def W' ▸ norm_sandwichCLM_le _ _) (norm_nonneg σ'))
    _ ≤ (1 * 1) * ‖σ'‖ := by
        gcongr
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact hW'
    _ = ‖σ'‖ := by ring

private lemma norm_add_three_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)

/-- Bounded Borel truncation symbol `λ ↦ 1_{[-N, N]}(λ) * λ` for spectral cutoffs. -/
def spectralCutSymbol (N : ℕ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun r : ℝ ↦ if r ∈ Set.Icc (-(N : ℝ)) N then (r : ℂ) else 0)
    (Complex.continuous_ofReal.measurable.ite measurableSet_Icc measurable_const)
    ⟨(N : ℝ), Nat.cast_nonneg N, fun r ↦ by
      split_ifs with hr
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.2 hr
      · simp⟩

/-- Pointwise evaluation of `PaperLib.QuantumDynamics.spectralCutSymbol`. -/
@[grind =]
theorem spectralCutSymbol_apply (N : ℕ) (r : ℝ) :
    spectralCutSymbol N r = if r ∈ Set.Icc (-(N : ℝ)) N then (r : ℂ) else 0 :=
  BoundedBorelFunction.ofFunction_apply ..

/-- Bounded spectral truncation `H_N = ∫_{[-N, N]} λ dP_{H₀}(λ)`. -/
def spectralCutHamiltonian (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (N : ℕ) : H →L[ℂ] H :=
  (H₀.realSpectralPVM hH₀).integral (spectralCutSymbol N)

/-- Every spectral truncation `spectralCutHamiltonian H₀ hH₀ N` is self-adjoint. -/
theorem isSelfAdjoint_spectralCutHamiltonian (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (N : ℕ) : IsSelfAdjoint (spectralCutHamiltonian H₀ hH₀ N) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', ← ContinuousLinearMap.star_eq_adjoint,
    spectralCutHamiltonian, ← map_star]
  congr 1
  ext r
  simp only [BoundedBorelFunction.star_apply, spectralCutSymbol_apply]
  split_ifs <;> simp

private def mulLeftRingHom : (H →L[ℂ] H) →+* (TraceClassEnd H →L[ℂ] TraceClassEnd H) where
  toFun := mulLeftCLM
  map_one' := mulLeftCLM_one
  map_mul' _ _ := by ext ρ x; simp
  map_zero' := by ext ρ x; simp
  map_add' _ _ := by ext ρ x; simp

private def mulRightAdjointRingHom :
    (H →L[ℂ] H) →+* (TraceClassEnd H →L[ℂ] TraceClassEnd H) where
  toFun A := mulRightCLM (adjoint A)
  map_one' := by ext ρ x; simp [ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
  map_mul' _ _ := by ext ρ x; simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp]
  map_zero' := by ext ρ x; simp
  map_add' _ _ := by ext ρ x; simp [map_add]

private lemma exp_smul_hamiltonianLiouvillianCLM_eq_unitaryConjCLM
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (t : ℝ) :
    NormedSpace.exp (t • hamiltonianLiouvillianCLM A) =
      unitaryConjCLM (NormedSpace.exp (t • ((-Complex.I) • A))) := by
  let +nondep : NormedAlgebra ℚ (TraceClassEnd H →L[ℂ] TraceClassEnd H) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  have hA_adj : adjoint A = A := hA
  let X : H →L[ℂ] H := t • ((-Complex.I) • A)
  have hX_adj : adjoint X = t • (Complex.I • A) := by
    simp only [X, ← algebraMap_smul ℂ t]
    rw [map_smulₛₗ, map_smulₛₗ, hA_adj, Complex.coe_algebraMap, Complex.conj_ofReal, map_neg,
      Complex.conj_I, neg_neg]
  have hsplit : t • hamiltonianLiouvillianCLM A = mulLeftRingHom X + mulRightAdjointRingHom X := by
    ext ρ x
    rw [add_apply]
    change ((t • hamiltonianLiouvillianCLM A) ρ).toContinuousLinearMap x =
      (mulLeftCLM X ρ + mulRightCLM (adjoint X) ρ).toContinuousLinearMap x
    rw [OperatorGauge.Carrier.toContinuousLinearMap_add, add_apply,
      toContinuousLinearMap_mulLeftCLM, toContinuousLinearMap_mulRightCLM, hX_adj]
    change ((t : ℂ) • hamiltonianLiouvillianCLM A ρ).toContinuousLinearMap x = _
    rw [OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply,
      toContinuousLinearMap_hamiltonianLiouvillianCLM]
    simp only [X, ← algebraMap_smul ℂ t, Complex.coe_algebraMap, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, sub_apply, smul_apply, ContinuousLinearMap.comp_apply]
    module
  have hcomm : Commute (mulLeftRingHom X) (mulRightAdjointRingHom X) := by
    ext ρ x
    simp [mulLeftRingHom, mulRightAdjointRingHom, mul_apply_eq_comp]
  have hcL : Continuous (mulLeftRingHom (H := H)) := LipschitzWith.continuous (K := 1) fun A B ↦ by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ENNReal.coe_one, one_mul]
    rw [show mulLeftRingHom A - mulLeftRingHom B = mulLeftCLM (A - B) by
      ext ρ x; simp [mulLeftRingHom, ContinuousLinearMap.sub_comp]]
    exact ENNReal.ofReal_le_ofReal (norm_mulLeftCLM_le (A - B))
  have hcR : Continuous (mulRightAdjointRingHom (H := H)) :=
    LipschitzWith.continuous (K := 1) fun A B ↦ by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ENNReal.coe_one, one_mul]
      rw [show mulRightAdjointRingHom A - mulRightAdjointRingHom B =
        mulRightCLM (adjoint (A - B)) by ext ρ x; simp [mulRightAdjointRingHom, map_sub]]
      exact ENNReal.ofReal_le_ofReal ((norm_mulRightCLM_le (adjoint (A - B))).trans_eq
        (ContinuousLinearMap.adjoint.norm_map (A - B)))
  rw [hsplit, NormedSpace.exp_add_of_commute hcomm, ← NormedSpace.map_exp mulLeftRingHom hcL X,
    ← NormedSpace.map_exp mulRightAdjointRingHom hcR X]
  ext ρ x
  dsimp only [X]
  simp [mulLeftRingHom, mulRightAdjointRingHom, mul_apply_eq_comp, unitaryConjCLM_def]

private def evalBorelRingHom (r : ℝ) : BoundedBorelFunction ℝ →+* ℂ where
  toFun f := f r
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma exp_smul_spectralCutHamiltonian_eq_integral
    (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (N : ℕ) (t : ℝ) :
    NormedSpace.exp (t • ((-Complex.I) • spectralCutHamiltonian H₀ hH₀ N)) =
      (H₀.realSpectralPVM hH₀).integral
        (NormedSpace.exp (t • ((-Complex.I) • spectralCutSymbol N))) := by
  let +nondep : NormedAlgebra ℚ (BoundedBorelFunction ℝ) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  let P := H₀.realSpectralPVM hH₀
  rw [show t • ((-Complex.I) • spectralCutHamiltonian H₀ hH₀ N) =
    P.integral (t • ((-Complex.I) • spectralCutSymbol N)) by
      rw [← algebraMap_smul ℂ t, ← algebraMap_smul ℂ t, map_smul, map_smul, spectralCutHamiltonian]]
  exact (NormedSpace.map_exp P.integral.toRingHom P.continuous_integral
    (t • ((-Complex.I) • spectralCutSymbol N))).symm

private lemma exp_smul_spectralCutSymbol_apply (N : ℕ) (t r : ℝ) :
    (NormedSpace.exp (t • ((-Complex.I) • spectralCutSymbol N))) r =
      Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * spectralCutSymbol N r) := by
  let +nondep : NormedAlgebra ℚ (BoundedBorelFunction ℝ) := .restrictScalars ℚ ℂ _
  have hc : Continuous (evalBorelRingHom r) := LipschitzWith.continuous (K := 1) fun f g ↦ by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ENNReal.coe_one, one_mul]
    exact ENNReal.ofReal_le_ofReal ((f - g).norm_coe_le_norm r)
  have h1 := NormedSpace.map_exp (evalBorelRingHom r) hc (t • ((-Complex.I) • spectralCutSymbol N))
  change (NormedSpace.exp (t • ((-Complex.I) • spectralCutSymbol N))) r =
    NormedSpace.exp ((t • ((-Complex.I) • spectralCutSymbol N)) r) at h1
  rw [h1, Complex.exp_eq_exp_ℂ]
  congr 1
  change (t : ℝ) • ((-Complex.I) * spectralCutSymbol N r) = _
  rw [← algebraMap_smul ℂ t, Complex.coe_algebraMap, Complex.ofReal_neg]
  ring

private lemma norm_exp_smul_spectralCutHamiltonian_le_one
    (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (N : ℕ) (t : ℝ) :
    ‖NormedSpace.exp (t • ((-Complex.I) • spectralCutHamiltonian H₀ hH₀ N))‖ ≤ 1 := by
  rw [exp_smul_spectralCutHamiltonian_eq_integral]
  refine (H₀.realSpectralPVM hH₀).norm_integral_le zero_le_one fun r ↦ ?_
  rw [exp_smul_spectralCutSymbol_apply, Complex.norm_exp, spectralCutSymbol_apply]
  split_ifs <;> simp

private lemma norm_exp_spectralCut_sub_unitaryGroup_le
    (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (N : ℕ) (t : ℝ) (x : H) :
    ‖NormedSpace.exp (t • ((-Complex.I) • spectralCutHamiltonian H₀ hH₀ N)) x -
      PaperLib.ContinuousLinearMap.unitaryGroupCLM
        (hH₀.existsUnique_isUnitary_complexGenerator_eq_I_smul).choose
        (hH₀.existsUnique_isUnitary_complexGenerator_eq_I_smul).choose_spec.1.1 (-t) x‖ ≤
      2 * Real.sqrt (((H₀.realSpectralPVM hH₀).diag x).real (Set.Icc (-(N : ℝ)) N)ᶜ) := by
  set P := H₀.realSpectralPVM hH₀
  set U := (hH₀.existsUnique_isUnitary_complexGenerator_eq_I_smul).choose
  have hU := (hH₀.existsUnique_isUnitary_complexGenerator_eq_I_smul).choose_spec.1.1
  have hgen := (hH₀.existsUnique_isUnitary_complexGenerator_eq_I_smul).choose_spec.1.2
  have hV_eq : PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-t) x =
      P.integral (TauCeti.ProjValMeasure.expISymbol (-t)) x := by
    rw [PaperLib.ContinuousLinearMap.unitaryGroupCLM_apply]
    exact LinearPMap.apply_eq_integral_expISymbol_of_complexGenerator_eq hH₀ hU hgen (-t) x
  rw [exp_smul_spectralCutHamiltonian_eq_integral H₀ hH₀ N t, hV_eq, ← sub_apply, ← map_sub]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [P.norm_sq_integral_apply]
  have hle : ∫ r : ℝ, ‖(NormedSpace.exp (t • ((-Complex.I) • spectralCutSymbol N)) -
        TauCeti.ProjValMeasure.expISymbol (-t)) r‖ ^ 2 ∂(P.diag x) ≤
      ∫ r : ℝ, (Set.Icc (-(N : ℝ)) N)ᶜ.indicator (fun _ : ℝ ↦ (4 : ℝ)) r ∂(P.diag x) := by
    refine MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((integrable_const (4 : ℝ)).indicator measurableSet_Icc.compl)
      (Eventually.of_forall fun r ↦ ?_)
    dsimp only
    rw [BoundedBorelFunction.sub_apply, exp_smul_spectralCutSymbol_apply,
      TauCeti.ProjValMeasure.expISymbol_apply]
    by_cases hr : r ∈ Set.Icc (-(N : ℝ)) N
    · simp [spectralCutSymbol_apply, hr, show r ∉ (Set.Icc (-(N : ℝ)) N)ᶜ from not_not.2 hr]
    · rw [Set.indicator_of_mem hr]
      have h1 : ‖Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * spectralCutSymbol N r)‖ ≤ 1 := by
        rw [Complex.norm_exp, spectralCutSymbol_apply]
        split_ifs
        simp
      have h2 : ‖Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (r : ℂ))‖ ≤ 1 := by
        rw [Complex.norm_exp]
        simp
      have hsub : ‖Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * spectralCutSymbol N r) -
          Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (r : ℂ))‖ ≤ 2 :=
        (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by norm_num))
      exact (pow_le_pow_left₀ (norm_nonneg _) hsub 2).trans_eq (by norm_num)
  refine hle.trans_eq ?_
  rw [MeasureTheory.integral_indicator measurableSet_Icc.compl, MeasureTheory.integral_const,
    Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul, Measure.real_def, mul_pow,
    Real.sq_sqrt ENNReal.toReal_nonneg]
  ring

private lemma tendstoUniformly_unitaryConjCLM_spectralCutHamiltonian
    (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (ρ : TraceClassEnd H) :
    TendstoUniformly
      (fun (N : ℕ) (t : ℝ) ↦
        unitaryConjCLM (NormedSpace.exp (t • ((-Complex.I) • spectralCutHamiltonian H₀ hH₀ N))) ρ)
      (fun t : ℝ ↦ unitaryConjCLM
        (PaperLib.ContinuousLinearMap.unitaryGroupCLM
          (hH₀.existsUnique_isUnitary_complexGenerator_eq_I_smul).choose
          (hH₀.existsUnique_isUnitary_complexGenerator_eq_I_smul).choose_spec.1.1 (-t)) ρ)
      atTop := by
  set P := H₀.realSpectralPVM hH₀
  have hU := (hH₀.existsUnique_isUnitary_complexGenerator_eq_I_smul).choose_spec.1.1
  let errVec : ℕ → H → ℝ := fun N x ↦ 2 * Real.sqrt ((P.diag x).real (Set.Icc (-(N : ℝ)) N)ᶜ)
  have herrVec_tend (x : H) : Tendsto (fun N ↦ errVec N x) atTop (𝓝 0) := by
    have hinter : (⋂ N : ℕ, (Set.Icc (-(N : ℝ)) N)ᶜ) = ∅ := by
      ext r
      simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_forall, not_not]
      obtain ⟨N, hN⟩ := exists_nat_ge |r|
      exact ⟨N, abs_le.1 (hN.trans (Nat.cast_le.mpr le_rfl))⟩
    have hanti : Antitone (fun N : ℕ ↦ (Set.Icc (-(N : ℝ)) N)ᶜ) := fun m n hmn ↦
      Set.compl_subset_compl.2 fun r ⟨h1, h2⟩ ↦
        ⟨by linarith [show (m : ℝ) ≤ n by exact_mod_cast hmn],
         by linarith [show (m : ℝ) ≤ n by exact_mod_cast hmn]⟩
    have ht := MeasureTheory.tendsto_measure_iInter_atTop
      (fun _ ↦ measurableSet_Icc.compl.nullMeasurableSet) hanti ⟨0, measure_ne_top (P.diag x) _⟩
    rw [hinter, measure_empty] at ht
    simpa [errVec, Measure.real_def] using
      (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht).sqrt.const_mul 2)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨ι, F, e, f, σ, hσ₀, _⟩ := exists_finset_sum_rankOne_near ρ (by positivity : 0 < ε / 4)
  have hev : ∀ᶠ N in atTop, ∀ i ∈ F,
      σ i * (errVec N (f i) * ‖e i‖ + ‖f i‖ * errVec N (e i)) < ε / (2 * ((F.card : ℝ) + 1)) := by
    rw [Finset.eventually_all]
    intro i _
    have hpos : 0 < (σ i + 1) * (2 * ((F.card : ℝ) + 1)) :=
      mul_pos (by linarith [hσ₀ i]) (by positivity)
    have ht : Tendsto (fun N ↦ errVec N (f i) * ‖e i‖ + ‖f i‖ * errVec N (e i)) atTop (𝓝 0) := by
      simpa using ((herrVec_tend (f i)).mul_const ‖e i‖).add
        (tendsto_const_nhds.mul (herrVec_tend (e i)))
    filter_upwards [ht.eventually_lt_const (div_pos hε hpos)] with N hN
    calc σ i * (errVec N (f i) * ‖e i‖ + ‖f i‖ * errVec N (e i))
        ≤ (σ i + 1) * (errVec N (f i) * ‖e i‖ + ‖f i‖ * errVec N (e i)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ < (σ i + 1) * (ε / ((σ i + 1) * (2 * ((F.card : ℝ) + 1)))) :=
          mul_lt_mul_of_pos_left hN (by linarith [hσ₀ i])
      _ = ε / (2 * ((F.card : ℝ) + 1)) := by
          rw [← mul_div_assoc, mul_div_mul_left _ _ (by linarith [hσ₀ i])]
  filter_upwards [hev] with N hN t
  rw [dist_comm, dist_eq_norm]
  refine (norm_unitaryConjCLM_sub_le_of_finset
    (norm_exp_smul_spectralCutHamiltonian_le_one H₀ hH₀ N t)
    (norm_unitaryGroupCLM_le_one _ hU (-t)) ρ F e f σ hσ₀).trans_lt ?_
  have hmul : ((F.card : ℝ) + 1) * (ε / (2 * ((F.card : ℝ) + 1))) = ε / 2 := by field_simp
  have hsum_lt : ∑ i ∈ F, σ i * (‖NormedSpace.exp (t • ((-Complex.I) •
      spectralCutHamiltonian H₀ hH₀ N)) (f i) -
        PaperLib.ContinuousLinearMap.unitaryGroupCLM _ hU (-t) (f i)‖ * ‖e i‖ +
      ‖f i‖ * ‖NormedSpace.exp (t • ((-Complex.I) • spectralCutHamiltonian H₀ hH₀ N)) (e i) -
        PaperLib.ContinuousLinearMap.unitaryGroupCLM _ hU (-t) (e i)‖) < ε / 2 :=
    calc _ ≤ ∑ i ∈ F, σ i * (errVec N (f i) * ‖e i‖ + ‖f i‖ * errVec N (e i)) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_right
              (norm_exp_spectralCut_sub_unitaryGroup_le H₀ hH₀ N t (f i)) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left
              (norm_exp_spectralCut_sub_unitaryGroup_le H₀ hH₀ N t (e i)) (norm_nonneg _))) (hσ₀ i)
      _ ≤ ∑ _i ∈ F, ε / (2 * ((F.card : ℝ) + 1)) := Finset.sum_le_sum fun i hi ↦ (hN i hi).le
      _ = F.card * (ε / (2 * ((F.card : ℝ) + 1))) := by simp
      _ < ((F.card : ℝ) + 1) * (ε / (2 * ((F.card : ℝ) + 1))) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε / 2 := hmul
  linarith

private lemma realOperator_eq_add_integral_of_generator_eq_vadd
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (T S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : X →L[ℝ] X)
    (hgen : S.generator = (B : X →ₗ[ℝ] X) +ᵥ T.generator) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    S.realOperator t x = T.realOperator t x +
      ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (B (S.realOperator s x)) := by
  have hint_fn (y : X) : IntervalIntegrable
      (fun s : ℝ ↦ T.realOperator (t - s) (B (S.realOperator s y))) volume 0 t :=
    (T.continuousOn_realOperator_apply (continuous_sub_left t).continuousOn
      (B.continuous.continuousOn.comp ((S.realOperator_continuousOn_Ici y).mono
        Set.Icc_subset_Ici_self) (Set.mapsTo_univ _ _))).intervalIntegrable_of_Icc ht
  have hdom : ∀ y ∈ S.domain, S.realOperator t y = T.realOperator t y +
      ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (B (S.realOperator s y)) := by
    intro y hy
    rcases ht.eq_or_lt with rfl | _htpos
    · simp
    let φ : ℝ → X := fun s ↦ T.realOperator (t - s) (S.realOperator s y)
    have hderiv (s : ℝ) (hs : s ∈ Set.Ico 0 t) :
        HasDerivWithinAt φ (T.realOperator (t - s) (B (S.realOperator s y))) (Set.Ici s) s := by
      have hrpos : 0 < t - s := sub_pos.2 hs.2
      set z : X := S.realOperator s y
      have hzS : z ∈ S.domain := S.realOperator_mem_domain hy
      have hzS' : z ∈ S.generator.domain := by rw [S.generator_domain]; exact hzS
      have hzT' : z ∈ T.generator.domain := by
        rw [hgen, LinearPMap.vadd_domain] at hzS'
        exact hzS'
      have hzT : z ∈ T.domain := by rw [← T.generator_domain]; exact hzT'
      have hab : S.generator ⟨z, hzS'⟩ = B z + T.generator ⟨z, hzT'⟩ := by
        have h1 := linearPMap_eq_apply_real hgen hzS' (by rw [LinearPMap.vadd_domain]; exact hzT')
        rwa [LinearPMap.vadd_apply] at h1
      have houter : HasDerivAt (fun u : ℝ ↦ T.realOperator (t - u) z)
          (-(T.realOperator (t - s) (T.generator ⟨z, hzT'⟩))) s := by
        have hp : HasDerivAt (fun u : ℝ ↦ T.realOperator u z)
            (T.realOperator (t - s) (T.generator ⟨z, hzT'⟩)) (t - s) := by
          have h := T.realOperator_hasDerivWithinAt_Ici ⟨z, hzT⟩ hrpos.le
          rw [T.realOperator_generator_map ⟨z, hzT⟩] at h
          exact h.hasDerivAt (Ici_mem_nhds hrpos)
        exact hp.comp_const_sub t s
      have hd := T.hasDerivWithinAt_realOperator_apply_realOperator S (f := fun u ↦ t - u)
        hs.1 (((continuous_sub_left t).tendsto s).mono_left nhdsWithin_le_nhds)
        (S.generator_tendsto_comp_sub_const ⟨z, hzS⟩ s) houter.hasDerivWithinAt
      have heq_deriv : T.realOperator (t - s) (S.generator ⟨z, hzS'⟩) +
          -(T.realOperator (t - s) (T.generator ⟨z, hzT'⟩)) =
          T.realOperator (t - s) (B z) := by
        rw [hab, map_add]
        abel
      rwa [heq_deriv] at hd
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      (T.continuousOn_realOperator_apply (continuous_sub_left t).continuousOn
        ((S.realOperator_continuousOn_Ici y).mono Set.Icc_subset_Ici_self))
      (fun s hs ↦ (hderiv s ⟨hs.1.le, hs.2⟩).mono Set.Ioi_subset_Ici_self) (hint_fn y)
    simp only [sub_self, sub_zero, T.realOperator_zero_apply, S.realOperator_zero_apply] at hftc
    exact (eq_add_of_sub_eq hftc.symm).trans (add_comm _ _)
  obtain ⟨ωT, MT, hbT⟩ := T.existsGrowthBound
  obtain ⟨ωS, MS, hbS⟩ := S.existsGrowthBound
  set CT : ℝ := MT * Real.exp (max ωT 0 * t)
  set CS : ℝ := MS * Real.exp (max ωS 0 * t)
  have hCT_nonneg : 0 ≤ CT := mul_nonneg (zero_le_one.trans hbT.one_le) (Real.exp_nonneg _)
  have hCS_nonneg : 0 ≤ CS := mul_nonneg (zero_le_one.trans hbS.one_le) (Real.exp_nonneg _)
  let K : ℝ≥0 := ⟨t * (CT * ‖B‖ * CS),
    mul_nonneg ht (mul_nonneg (mul_nonneg hCT_nonneg (norm_nonneg B)) hCS_nonneg)⟩
  refine congrFun (Continuous.ext_on S.dense_domain (S.realOperator t).continuous
    ((T.realOperator t).continuous.add (LipschitzWith.continuous (K := K) fun y₁ y₂ ↦ ?_)) hdom) x
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg K),
    ← intervalIntegral.integral_sub (hint_fn y₁) (hint_fn y₂)]
  refine ENNReal.ofReal_le_ofReal ((intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t) (C := CT * ‖B‖ * CS * ‖y₁ - y₂‖) fun s hs ↦ ?_).trans_eq ?_)
  · rw [uIoc_of_le ht] at hs
    rw [show T.realOperator (t - s) (B (S.realOperator s y₁)) -
        T.realOperator (t - s) (B (S.realOperator s y₂)) =
        T.realOperator (t - s) (B (S.realOperator s (y₁ - y₂))) by simp only [← map_sub]]
    calc ‖T.realOperator (t - s) (B (S.realOperator s (y₁ - y₂)))‖
        ≤ ‖T.realOperator (t - s)‖ * ‖B (S.realOperator s (y₁ - y₂))‖ :=
          (T.realOperator (t - s)).le_opNorm _
      _ ≤ CT * (‖B‖ * ‖S.realOperator s (y₁ - y₂)‖) :=
          mul_le_mul (hbT.norm_le_mul_exp_max_zero_mul_of_le (sub_nonneg.2 hs.2)
            (sub_le_self t hs.1.le)) (B.le_opNorm _) (norm_nonneg _) hCT_nonneg
      _ ≤ CT * (‖B‖ * (CS * ‖y₁ - y₂‖)) := by
          gcongr
          exact (S.realOperator s).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right
            (hbS.norm_le_mul_exp_max_zero_mul_of_le hs.1.le hs.2) (norm_nonneg _))
      _ = CT * ‖B‖ * CS * ‖y₁ - y₂‖ := by ring
  · rw [sub_zero, abs_of_nonneg ht]
    change CT * ‖B‖ * CS * ‖y₁ - y₂‖ * t = (t * (CT * ‖B‖ * CS)) * ‖y₁ - y₂‖
    ring

private lemma restrictScalars_exp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (A : X →L[ℂ] X) :
    (NormedSpace.exp A).restrictScalars ℝ = NormedSpace.exp (A.restrictScalars ℝ) := by
  let φ : (X →L[ℂ] X) →+* (X →L[ℝ] X) :=
    { toFun := fun T ↦ T.restrictScalars ℝ, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hcont : Continuous φ := LipschitzWith.continuous (K := 1) fun T₁ T₂ ↦ by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ENNReal.coe_one, one_mul]
    exact ENNReal.ofReal_le_ofReal
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ (T₁ - T₂).le_opNorm x)
  let +nondep : NormedAlgebra ℚ (X →L[ℂ] X) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _
  exact NormedSpace.map_exp φ hcont A

private lemma tendsto_restrictScalars_sum_jumpDissipatorCLM (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S)) :
    Tendsto (fun N ↦ (∑ j : Fin N, jumpDissipatorCLM (W j.1)).restrictScalars ℝ) atTop
      (𝓝 ((jumpDissipatorSeriesCLM W hW).restrictScalars ℝ)) := by
  have ht1 := tendsto_sum_jumpDissipatorCLM W hW
  rw [tendsto_iff_norm_sub_tendsto_zero] at ht1 ⊢
  refine ht1.congr fun N ↦ ?_
  have heq : (∑ j : Fin N, jumpDissipatorCLM (W j.1)).restrictScalars ℝ -
      (jumpDissipatorSeriesCLM W hW).restrictScalars ℝ =
      ((∑ j ∈ Finset.range N, jumpDissipatorCLM (W j)) -
        jumpDissipatorSeriesCLM W hW).restrictScalars ℝ := by
    ext σ x
    simp [Fin.sum_univ_eq_sum_range (fun j ↦ jumpDissipatorCLM (W j)) N]
  rw [heq]
  exact le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun σ ↦
      ((∑ j ∈ Finset.range N, jumpDissipatorCLM (W j)) - jumpDissipatorSeriesCLM W hW).le_opNorm σ)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun σ ↦
      ((∑ j ∈ Finset.range N, jumpDissipatorCLM (W j)) -
        jumpDissipatorSeriesCLM W hW).restrictScalars ℝ |>.le_opNorm σ)

private lemma tendstoUniformly_on_compact_spectralCutHamiltonian
    (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) {K : Set (TraceClassEnd H)} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ σ ∈ K, ∀ r : ℝ,
      ‖unitaryConjCLM (NormedSpace.exp (r • ((-Complex.I) • spectralCutHamiltonian H₀ hH₀ N))) σ -
        unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM
          (hH₀.existsUnique_isUnitary_complexGenerator_eq_I_smul).choose
          (hH₀.existsUnique_isUnitary_complexGenerator_eq_I_smul).choose_spec.1.1 (-r)) σ‖ <
        δ := by
  have hU := (hH₀.existsUnique_isUnitary_complexGenerator_eq_I_smul).choose_spec.1.1
  obtain ⟨F_K, -, hF_K_fin, hF_K_cov⟩ := Metric.finite_approx_of_totallyBounded
    hK.totallyBounded (δ / 3) (by positivity)
  have hev : ∀ᶠ N in atTop, ∀ z ∈ F_K, ∀ r : ℝ,
      ‖unitaryConjCLM (NormedSpace.exp (r • ((-Complex.I) • spectralCutHamiltonian H₀ hH₀ N))) z -
        unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM _ hU (-r)) z‖ < δ / 3 := by
    rw [Set.Finite.eventually_all hF_K_fin]
    intro z _
    have hz := (Metric.tendstoUniformly_iff.1
      (tendstoUniformly_unitaryConjCLM_spectralCutHamiltonian H₀ hH₀ z)) (δ / 3) (by positivity)
    filter_upwards [hz] with N hN r
    have hr := hN r
    rwa [dist_comm, dist_eq_norm] at hr
  filter_upwards [hev] with N hN σ hσ r
  obtain ⟨z, hzF, hdist⟩ := Set.mem_iUnion₂.1 (hF_K_cov hσ)
  rw [Metric.mem_ball, dist_eq_norm] at hdist
  have h1 : ‖unitaryConjCLM (NormedSpace.exp (r • ((-Complex.I) •
      spectralCutHamiltonian H₀ hH₀ N))) σ -
      unitaryConjCLM (NormedSpace.exp (r • ((-Complex.I) •
      spectralCutHamiltonian H₀ hH₀ N))) z‖ < δ / 3 := by
    rw [← map_sub]
    exact ((unitaryConjCLM _).le_opNorm _).trans_lt ((mul_le_of_le_one_left
      (norm_nonneg _) (norm_unitaryConjCLM_le_of_norm_le_one _
        (norm_exp_smul_spectralCutHamiltonian_le_one H₀ hH₀ N r))).trans_lt hdist)
  have h3 : ‖unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM _ hU (-r)) z -
      unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM _ hU (-r)) σ‖ < δ / 3 := by
    rw [← map_sub, norm_unitaryConjCLM_apply_of_mem_unitary
      (PaperLib.ContinuousLinearMap.unitaryGroupCLM_mem_unitary _ hU (-r)), norm_sub_rev]
    exact hdist
  rw [show unitaryConjCLM (NormedSpace.exp (r • ((-Complex.I) •
      spectralCutHamiltonian H₀ hH₀ N))) σ -
      unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM _ hU (-r)) σ =
      (unitaryConjCLM (NormedSpace.exp (r • ((-Complex.I) •
        spectralCutHamiltonian H₀ hH₀ N))) σ -
        unitaryConjCLM (NormedSpace.exp (r • ((-Complex.I) •
        spectralCutHamiltonian H₀ hH₀ N))) z) +
      (unitaryConjCLM (NormedSpace.exp (r • ((-Complex.I) •
        spectralCutHamiltonian H₀ hH₀ N))) z -
        unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM _ hU (-r)) z) +
      (unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM _ hU (-r)) z -
        unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM _ hU (-r)) σ) by abel]
  exact (norm_add_three_le _ _ _).trans_lt (by linarith [hN z hzF r])

/-- **Strong convergence of spectral-and-jump truncations.** -/
theorem tendsto_exp_smul_lindbladianCLM_spectralCut
    (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S))
    {t : ℝ} (ht : 0 ≤ t) (ρ : TraceClassEnd H) :
    Tendsto (fun N ↦ NormedSpace.exp
      (t • lindbladianCLM (spectralCutHamiltonian H₀ hH₀ N) (fun j : Fin N ↦ W j.1)) ρ)
      atTop (𝓝 (unboundedLindbladSemigroup H₀ hH₀ W hW t ρ)) := by
  let S := unboundedLindbladStronglyContinuousSemigroup H₀ hH₀ W hW
  let T₀ := (unitaryConjSemigroup H₀ hH₀).toStronglyContinuousSemigroup
  let B : TraceClassEnd H →L[ℝ] TraceClassEnd H := (jumpDissipatorSeriesCLM W hW).restrictScalars ℝ
  let B_N : ℕ → TraceClassEnd H →L[ℝ] TraceClassEnd H := fun N ↦
    (∑ j : Fin N, jumpDissipatorCLM (W j.1)).restrictScalars ℝ
  let H_N : ℕ → H →L[ℂ] H := fun N ↦ spectralCutHamiltonian H₀ hH₀ N
  let L₀_N : ℕ → TraceClassEnd H →L[ℂ] TraceClassEnd H := fun N ↦ hamiltonianLiouvillianCLM (H_N N)
  let L_N : ℕ → TraceClassEnd H →L[ℂ] TraceClassEnd H := fun N ↦
    lindbladianCLM (H_N N) (fun j : Fin N ↦ W j.1)
  let T₀_N : ℕ → TauCeti.Semigroups.StronglyContinuousSemigroup (TraceClassEnd H) := fun N ↦
    TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded ((L₀_N N).restrictScalars ℝ)
  let S_N : ℕ → TauCeti.Semigroups.StronglyContinuousSemigroup (TraceClassEnd H) := fun N ↦
    TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded ((L_N N).restrictScalars ℝ)
  have hS_N_eval (N : ℕ) {u : ℝ} (hu : 0 ≤ u) (σ : TraceClassEnd H) :
      (S_N N).realOperator u σ = NormedSpace.exp (u • L_N N) σ := by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg _ hu,
      show (u • (L_N N).restrictScalars ℝ) = (u • L_N N).restrictScalars ℝ by ext σ' x; rfl,
      ← restrictScalars_exp]
    rfl
  have hT₀_N_real (N : ℕ) {u : ℝ} (hu : 0 ≤ u) (σ : TraceClassEnd H) :
      (T₀_N N).realOperator u σ =
        unitaryConjCLM (NormedSpace.exp (u • ((-Complex.I) • H_N N))) σ := by
    rw [← exp_smul_hamiltonianLiouvillianCLM_eq_unitaryConjCLM
        (isSelfAdjoint_spectralCutHamiltonian H₀ hH₀ N) u,
      TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg _ hu,
      show (u • (L₀_N N).restrictScalars ℝ) = (u • L₀_N N).restrictScalars ℝ by ext σ' x; rfl,
      ← restrictScalars_exp]
    rfl
  have hT₀_real {u : ℝ} (hu : 0 ≤ u) (σ : TraceClassEnd H) :
      T₀.realOperator u σ = unitaryConjCLM
        (PaperLib.ContinuousLinearMap.unitaryGroupCLM
          (hH₀.existsUnique_isUnitary_complexGenerator_eq_I_smul).choose
          (hH₀.existsUnique_isUnitary_complexGenerator_eq_I_smul).choose_spec.1.1 (-u)) σ := by
    rw [T₀.realOperator_def,
      TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      unitaryConjSemigroup_apply]
    exact congrArg
      (fun r ↦ unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM _ _ (-r)) σ)
      (Real.coe_toNNReal u hu)
  have hS_gen : S.generator = (B : TraceClassEnd H →ₗ[ℝ] TraceClassEnd H) +ᵥ T₀.generator := by
    have hT₀_gen : T₀.generator = (unboundedHamiltonianLiouvillian H₀ hH₀).restrictScalars ℝ := by
      rw [← complexGenerator_unitaryConjSemigroup H₀ hH₀]
      exact (T₀.complexGenerator_restrictScalars
        (isComplexLinear_unitaryConjSemigroup H₀ hH₀)).symm
    rw [generator_unboundedLindbladStronglyContinuousSemigroup H₀ hH₀ W hW, hT₀_gen,
      unboundedLindbladian_def]
    refine LinearPMap.ext ?_ fun σ _ _ ↦ ?_
    · ext σ
      simp [LinearPMap.vadd_domain, LinearPMap.restrictScalars_domain]
    · rw [LinearPMap.restrictScalars_apply, LinearPMap.vadd_apply, LinearPMap.vadd_apply,
        LinearPMap.restrictScalars_apply]
      rfl
  have hS_N_gen (N : ℕ) : (S_N N).generator =
      (B_N N : TraceClassEnd H →ₗ[ℝ] TraceClassEnd H) +ᵥ (T₀_N N).generator := by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_generator,
      TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_generator]
    refine LinearPMap.ext rfl fun σ _ _ ↦ ?_
    change L_N N σ = (∑ j : Fin N, jumpDissipatorCLM (W j.1)) σ + L₀_N N σ
    dsimp only [L_N]
    rw [lindbladianCLM_def, add_apply, add_comm]
  have hB_tend : Tendsto B_N atTop (𝓝 B) := tendsto_restrictScalars_sum_jumpDissipatorCLM W hW
  obtain ⟨MB, hMB⟩ : ∃ MB : ℝ, ∀ N : ℕ, ‖B_N N‖ ≤ MB := by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hB_tend 1 zero_lt_one
    refine ⟨max (‖B‖ + 1) ((Finset.range (N₀ + 1)).sup'
      ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N₀)⟩ fun N ↦ ‖B_N N‖), fun N ↦ ?_⟩
    by_cases hN : N₀ ≤ N
    · have hlt := hN₀ N hN
      rw [dist_eq_norm] at hlt
      exact le_max_of_le_left (by linarith [norm_sub_norm_le (B_N N) B])
    · push Not at hN
      exact le_max_of_le_right
        (Finset.le_sup' (fun k ↦ ‖B_N k‖) (Finset.mem_range.2 (Nat.lt_succ_of_lt hN)))
  have hMB_nonneg : 0 ≤ MB := (norm_nonneg (B_N 0)).trans (hMB 0)
  have hK_compact : IsCompact ((fun s : ℝ ↦ B (S.realOperator s ρ)) '' Set.Icc 0 t) :=
    isCompact_Icc.image_of_continuousOn (B.continuous.continuousOn.comp
      ((S.realOperator_continuousOn_Ici ρ).mono Set.Icc_subset_Ici_self) (Set.mapsTo_univ _ _))
  obtain ⟨MS, _, hS_bd⟩ : ∃ MS : ℝ, 0 ≤ MS ∧ ∀ s ∈ Set.Icc 0 t, ‖S.realOperator s ρ‖ ≤ MS := by
    obtain ⟨ωS, MS₀, hbS⟩ := S.existsGrowthBound
    refine ⟨MS₀ * Real.exp (max ωS 0 * t) * ‖ρ‖,
      mul_nonneg (mul_nonneg (zero_le_one.trans hbS.one_le) (Real.exp_nonneg _)) (norm_nonneg ρ),
      fun s hs ↦ (S.realOperator s).le_opNorm ρ |>.trans (mul_le_mul_of_nonneg_right
        (hbS.norm_le_mul_exp_max_zero_mul_of_le hs.1 hs.2) (norm_nonneg ρ))⟩
  have hT₀_N_op_le (N : ℕ) {u : ℝ} (hu : 0 ≤ u) : ‖(T₀_N N).realOperator u‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun σ ↦ ?_
    rw [one_mul, hT₀_N_real N hu σ]
    exact (unitaryConjCLM _).le_opNorm σ |>.trans (mul_le_of_le_one_left (norm_nonneg σ)
      (norm_unitaryConjCLM_le_of_norm_le_one _
        (norm_exp_smul_spectralCutHamiltonian_le_one H₀ hH₀ N u)))
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ψ : ℝ → ℝ := fun ε' ↦ MB * gronwallBound 0 MB ε' t + ε'
  have hψ_cont : Continuous ψ :=
    (continuous_const.mul (gronwallBound_continuous_ε 0 MB t)).add continuous_id
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := Metric.continuousAt_iff.1 hψ_cont.continuousAt ε hε
  set ε₁ : ℝ := ε₀ / 2
  have hψ_ε₁ : ψ ε₁ < ε := by
    have hlt := hε₀ (show dist ε₁ 0 < ε₀ by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε₀_pos)]
      exact half_lt_self hε₀_pos)
    rw [show ψ 0 = 0 by simp [ψ, gronwallBound_ε0], Real.dist_eq, sub_zero] at hlt
    exact (le_abs_self _).trans_lt hlt
  set δ : ℝ := ε₁ / (2 * t + 1)
  have hδ : 0 < δ := div_pos (half_pos hε₀_pos) (by positivity)
  have hU_ρ := (Metric.tendstoUniformly_iff.1
    (tendstoUniformly_unitaryConjCLM_spectralCutHamiltonian H₀ hH₀ ρ)) δ hδ
  have hU_K := tendstoUniformly_on_compact_spectralCutHamiltonian H₀ hH₀ hK_compact hδ
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hB_tend (δ / (MS + 1)) (by positivity)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hU_ρ.and (hU_K.and (eventually_atTop.2 ⟨N₀, hN₀⟩)))
  refine ⟨N₁, fun N hN ↦ ?_⟩
  obtain ⟨hU_ρN, hU_KN, hBN⟩ := hN₁ N hN
  rw [dist_eq_norm] at hBN
  let g : ℝ → ℝ := fun s ↦ ‖(S_N N).realOperator s ρ - S.realOperator s ρ‖
  let f : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, g s
  have hg_cont : Continuous g :=
    (((S_N N).continuous_realOperator_apply ρ).sub (S.continuous_realOperator_apply ρ)).norm
  have hf_deriv (u : ℝ) : HasDerivAt f (g u) u :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 u)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hg_cont.continuousAt
  have hg_le (u : ℝ) (hu : u ∈ Set.Icc 0 t) : g u ≤ MB * f u + ε₁ := by
    have hu0 : 0 ≤ u := hu.1
    have hut : u ≤ t := hu.2
    have hint1 : IntervalIntegrable
        (fun s : ℝ ↦ (T₀_N N).realOperator (u - s) (B_N N ((S_N N).realOperator s ρ))) volume 0 u :=
      ((T₀_N N).continuousOn_realOperator_apply (continuous_sub_left u).continuousOn
        ((B_N N).continuous.continuousOn.comp (((S_N N).realOperator_continuousOn_Ici ρ).mono
          Set.Icc_subset_Ici_self) (Set.mapsTo_univ _ _))).intervalIntegrable_of_Icc hu0
    have hint2 : IntervalIntegrable
        (fun s : ℝ ↦ T₀.realOperator (u - s) (B (S.realOperator s ρ))) volume 0 u :=
      (T₀.continuousOn_realOperator_apply (continuous_sub_left u).continuousOn
        (B.continuous.continuousOn.comp ((S.realOperator_continuousOn_Ici ρ).mono
          Set.Icc_subset_Ici_self) (Set.mapsTo_univ _ _))).intervalIntegrable_of_Icc hu0
    have hsub : (S_N N).realOperator u ρ - S.realOperator u ρ =
        ((T₀_N N).realOperator u ρ - T₀.realOperator u ρ) + ∫ s in (0 : ℝ)..u,
          ((T₀_N N).realOperator (u - s) (B_N N ((S_N N).realOperator s ρ)) -
            T₀.realOperator (u - s) (B (S.realOperator s ρ))) := by
      rw [realOperator_eq_add_integral_of_generator_eq_vadd (T₀_N N) (S_N N) (B_N N) (hS_N_gen N)
        hu0 ρ, realOperator_eq_add_integral_of_generator_eq_vadd T₀ S B hS_gen hu0 ρ,
        add_sub_add_comm, ← intervalIntegral.integral_sub hint1 hint2]
    have hterm0 : ‖(T₀_N N).realOperator u ρ - T₀.realOperator u ρ‖ ≤ δ := by
      rw [hT₀_N_real N hu0 ρ, hT₀_real hu0 ρ]
      have h := hU_ρN u
      rw [dist_comm, dist_eq_norm] at h
      exact h.le
    have hint_le : ‖∫ s in (0 : ℝ)..u,
        ((T₀_N N).realOperator (u - s) (B_N N ((S_N N).realOperator s ρ)) -
          T₀.realOperator (u - s) (B (S.realOperator s ρ)))‖ ≤ MB * f u + 2 * t * δ := by
      have hint_g : IntervalIntegrable (fun s : ℝ ↦ MB * g s + 2 * δ) volume 0 u :=
        ((continuous_const.mul hg_cont).add continuous_const).intervalIntegrable 0 u
      refine (intervalIntegral.norm_integral_le_of_norm_le hu0 (ae_of_all _ fun s hs ↦ ?_)
        hint_g).trans ?_
      · have hs0 : 0 ≤ s := hs.1.le
        have hus0 : 0 ≤ u - s := sub_nonneg.2 hs.2
        have hst : s ≤ t := hs.2.trans hut
        rw [show (T₀_N N).realOperator (u - s) (B_N N ((S_N N).realOperator s ρ)) -
            T₀.realOperator (u - s) (B (S.realOperator s ρ)) =
            (T₀_N N).realOperator (u - s) (B_N N ((S_N N).realOperator s ρ - S.realOperator s ρ)) +
            (T₀_N N).realOperator (u - s) ((B_N N - B) (S.realOperator s ρ)) +
            ((T₀_N N).realOperator (u - s) (B (S.realOperator s ρ)) -
              T₀.realOperator (u - s) (B (S.realOperator s ρ))) by
          simp only [sub_apply, map_sub]; abel]
        have ha : ‖(T₀_N N).realOperator (u - s)
            (B_N N ((S_N N).realOperator s ρ - S.realOperator s ρ))‖ ≤ MB * g s :=
          (((T₀_N N).realOperator (u - s)).le_opNorm _).trans <|
            (mul_le_mul (hT₀_N_op_le N hus0) ((B_N N).le_opNorm _) (norm_nonneg _)
              zero_le_one).trans
              (by rw [one_mul]; exact mul_le_mul_of_nonneg_right (hMB N) (norm_nonneg _))
        have hb : ‖(T₀_N N).realOperator (u - s) ((B_N N - B) (S.realOperator s ρ))‖ ≤ δ := by
          calc ‖(T₀_N N).realOperator (u - s) ((B_N N - B) (S.realOperator s ρ))‖
              ≤ 1 * ((δ / (MS + 1)) * MS) :=
                (((T₀_N N).realOperator (u - s)).le_opNorm _).trans (mul_le_mul (hT₀_N_op_le N hus0)
                  (((B_N N - B).le_opNorm _).trans (mul_le_mul hBN.le (hS_bd s ⟨hs0, hst⟩)
                    (norm_nonneg _) (by positivity))) (norm_nonneg _) zero_le_one)
            _ = δ * (MS / (MS + 1)) := by ring
            _ ≤ δ * 1 :=
                mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hδ.le
            _ = δ := mul_one _
        have hc : ‖(T₀_N N).realOperator (u - s) (B (S.realOperator s ρ)) -
            T₀.realOperator (u - s) (B (S.realOperator s ρ))‖ ≤ δ := by
          rw [hT₀_N_real N hus0 _, hT₀_real hus0 _]
          exact (hU_KN (B (S.realOperator s ρ)) ⟨s, ⟨hs0, hst⟩, rfl⟩ (u - s)).le
        exact (norm_add_three_le _ _ _).trans (by linarith)
      · rw [intervalIntegral.integral_add ((hg_cont.const_mul MB).intervalIntegrable 0 u)
            intervalIntegrable_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        have hu_le : (2 * δ) * u ≤ 2 * t * δ := by nlinarith [hδ.le, hut]
        linarith
    have hε₁_eq : δ + 2 * t * δ = ε₁ := by
      calc δ + 2 * t * δ = (2 * t + 1) * (ε₁ / (2 * t + 1)) := by simp only [δ]; ring
        _ = ε₁ := mul_div_cancel₀ ε₁ (by positivity)
    dsimp only [g]
    rw [hsub]
    exact (norm_add_le _ _).trans (by linarith)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := f) (f' := g) (δ := 0) (K := MB) (ε := ε₁) (a := 0) (b := t)
    (fun u _ ↦ (hf_deriv u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hf_deriv u).hasDerivWithinAt) (by simp [f]) (fun u hu ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (hg_le u ⟨hu.1, hu.2.le⟩).trans
        (add_le_add (mul_le_mul_of_nonneg_left (Real.le_norm_self (f u)) hMB_nonneg) le_rfl))
    t ⟨ht, le_rfl⟩
  rw [sub_zero] at hgron
  have hgt_lt : g t < ε := (hg_le t ⟨ht, le_rfl⟩).trans_lt
    ((add_le_add (mul_le_mul_of_nonneg_left ((Real.le_norm_self (f t)).trans hgron) hMB_nonneg)
      le_rfl).trans_lt hψ_ε₁)
  rw [dist_eq_norm, ← hS_N_eval N ht ρ, unboundedLindbladSemigroup_def,
    TauCeti.Semigroups.StronglyContinuousSemigroup.complexLinearOperator_apply,
    ← TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
  exact hgt_lt

private theorem isTraceClassCPTP_of_tendsto_apply {α : Type*} {l : Filter α} [l.NeBot]
    {F : α → TraceClassEnd H →L[ℂ] TraceClassEnd H} {Φ : TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hF : ∀ᶠ a in l, IsTraceClassCPTP (F a))
    (hlim : ∀ ρ : TraceClassEnd H, Tendsto (fun a ↦ F a ρ) l (𝓝 (Φ ρ))) : IsTraceClassCPTP Φ := by
  rw [isTraceClassCPTP_iff, isTraceClassCP_iff, isTracePreserving_iff]
  refine ⟨fun k M hM ↦ ?_, fun ρ ↦ ?_⟩
  · rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro B
    have hterm (i j : Fin k) :
        Tendsto (fun a ↦ star (B i) * (F a (M i j)).toContinuousLinearMap * B j) l
          (𝓝 (star (B i) * (Φ (M i j)).toContinuousLinearMap * B j)) := by
      have hev : Tendsto (fun a ↦ (F a (M i j)).toContinuousLinearMap) l
          (𝓝 (Φ (M i j)).toContinuousLinearMap) := by
        simpa only [Function.comp_def, OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
          ((OperatorGauge.Carrier.toContinuousLinearMapL _).continuous.tendsto _).comp
            (hlim (M i j))
      exact (hev.const_mul (star (B i))).mul_const (B j)
    have hsum :
        Tendsto (fun a ↦ ∑ i, ∑ j, star (B i) * (F a (M i j)).toContinuousLinearMap * B j) l
          (𝓝 (∑ i, ∑ j, star (B i) * (Φ (M i j)).toContinuousLinearMap * B j)) :=
      tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ hterm i j
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    exact isPositive_of_tendsto_op (hF.mono fun a ha ↦ ContinuousLinearMap.nonneg_iff_isPositive.1
      ((CStarMatrix.nonneg_iff_forall_sum_nonneg.1
        ((isTraceClassCP_iff.1 (isTraceClassCPTP_iff.1 ha).1) k M hM)) B)) hsum
  · have h1 := ((traceClassTraceCLM ℂ H).continuous.tendsto _).comp (hlim ρ)
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr'
      (hF.mono fun a ha ↦ ((isTracePreserving_iff.1 (isTraceClassCPTP_iff.1 ha).2) ρ).symm))

/-- **CPTP Theorem for Unbounded Quantum Dynamical Semigroups.** -/
theorem isTraceClassCPTP_unboundedLindbladSemigroup
    (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S : H →L[ℂ] H, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S))
    {t : ℝ} (ht : 0 ≤ t) : IsTraceClassCPTP (unboundedLindbladSemigroup H₀ hH₀ W hW t) :=
  isTraceClassCPTP_of_tendsto_apply
    (Eventually.of_forall fun N ↦ isTraceClassCPTP_exp_smul_lindbladianCLM
      (isSelfAdjoint_spectralCutHamiltonian H₀ hH₀ N) (fun j : Fin N ↦ W j.1) ht)
    (tendsto_exp_smul_lindbladianCLM_spectralCut H₀ hH₀ W hW ht)

/-- **Positivity preservation** under `unboundedLindbladSemigroup`. -/
theorem isTraceClassPositive_unboundedLindbladSemigroup
    (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S : H →L[ℂ] H, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S))
    {t : ℝ} (ht : 0 ≤ t) {ρ : TraceClassEnd H} (hρ : IsTraceClassPositive ρ) :
    IsTraceClassPositive (unboundedLindbladSemigroup H₀ hH₀ W hW t ρ) :=
  (isTraceClassCPTP_iff.1
    (isTraceClassCPTP_unboundedLindbladSemigroup H₀ hH₀ W hW ht)).1.map_isTraceClassPositive hρ

/-- **Density-state preservation** under `unboundedLindbladSemigroup`. -/
theorem isDensityState_unboundedLindbladSemigroup
    (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S : H →L[ℂ] H, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S))
    {t : ℝ} (ht : 0 ≤ t) {ρ : TraceClassEnd H} (hρ : IsDensityState ρ) :
    IsDensityState (unboundedLindbladSemigroup H₀ hH₀ W hW t ρ) :=
  (isTraceClassCPTP_unboundedLindbladSemigroup H₀ hH₀ W hW ht).map_isDensityState hρ

/-- **Trace preservation** under `unboundedLindbladSemigroup`. -/
theorem traceClassTraceCLM_unboundedLindbladSemigroup
    (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S : H →L[ℂ] H, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S))
    {t : ℝ} (ht : 0 ≤ t) (ρ : TraceClassEnd H) :
    traceClassTraceCLM ℂ H (unboundedLindbladSemigroup H₀ hH₀ W hW t ρ) =
      traceClassTraceCLM ℂ H ρ :=
  isTracePreserving_iff.1
    (isTraceClassCPTP_iff.1 (isTraceClassCPTP_unboundedLindbladSemigroup H₀ hH₀ W hW ht)).2 ρ

/-- **Trace-norm contraction (pointwise)** under `unboundedLindbladSemigroup`. -/
theorem norm_unboundedLindbladSemigroup_apply_le
    (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S : H →L[ℂ] H, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S))
    {t : ℝ} (ht : 0 ≤ t) (ρ : TraceClassEnd H) :
    ‖unboundedLindbladSemigroup H₀ hH₀ W hW t ρ‖ ≤ ‖ρ‖ :=
  (isTraceClassCPTP_unboundedLindbladSemigroup H₀ hH₀ W hW ht).norm_apply_le ρ

/-- **Superoperator-norm contraction** under `unboundedLindbladSemigroup`. -/
theorem norm_unboundedLindbladSemigroup_le_one
    (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S : H →L[ℂ] H, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S))
    {t : ℝ} (ht : 0 ≤ t) : ‖unboundedLindbladSemigroup H₀ hH₀ W hW t‖ ≤ 1 :=
  (isTraceClassCPTP_unboundedLindbladSemigroup H₀ hH₀ W hW ht).norm_le_one

/-- **Exact superoperator norm** `‖unboundedLindbladSemigroup H₀ hH₀ W hW t‖ = 1` for `0 ≤ t`
when `H` is nontrivial. -/
theorem norm_unboundedLindbladSemigroup_eq_one [Nontrivial H]
    (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S : H →L[ℂ] H, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S))
    {t : ℝ} (ht : 0 ≤ t) : ‖unboundedLindbladSemigroup H₀ hH₀ W hW t‖ = 1 :=
  (isTraceClassCPTP_unboundedLindbladSemigroup H₀ hH₀ W hW ht).norm_eq_one

end UnboundedCPTPSec

end PaperLib.QuantumDynamics
