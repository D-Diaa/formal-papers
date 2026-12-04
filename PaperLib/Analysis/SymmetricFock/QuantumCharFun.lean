/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Analysis.SymmetricFock.Weyl
public import Mathlib.Analysis.InnerProductSpace.Positive

import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace

/-!
# Normal Quantum States and Quantum Characteristic Functions on Symmetric Fock Space

Normal quantum states (positive trace-class operators of unit trace) on complex Hilbert spaces,
strong continuity of Weyl displacement orbits, quantum characteristic functions
$\hat{\rho}(z) = \mathrm{Tr}(\rho\,W(z))$ on symmetric bosonic Fock spaces
`SymmetricFock.SymFock H`, and continuity, boundedness, conjugate symmetry, and twisted Weyl-kernel
positive semidefiniteness in arbitrary Hilbert dimension.

## Main declarations

* `ContinuousLinearMap.IsQuantumState`, `ContinuousLinearMap.isQuantumState_iff`,
  `ContinuousLinearMap.isQuantumState_rankOne`, `ContinuousLinearMap.convex_setOf_isQuantumState`
* `SymmetricFock.weylCLM`, `SymmetricFock.continuous_weylOp_apply`
* `SymmetricFock.quantumCharFun`, `SymmetricFock.continuous_quantumCharFun`,
  `SymmetricFock.norm_quantumCharFun_le_one`, `SymmetricFock.quantumCharFun_neg_of_isQuantumState`
* `SymmetricFock.weylKernel`, `SymmetricFock.posSemidef_weylKernel_quantumCharFun`
-/

public section

noncomputable section

open Complex Filter InnerProductSpace Set Submodule TauCeti
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace NNReal Topology

namespace ContinuousLinearMap

section QuantumState

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A normal quantum state (density operator) on a complex Hilbert space `K`: a positive bounded
linear operator belonging to the trace-class ideal with operator trace equal to `1`. -/
def IsQuantumState (ρ : K →L[ℂ] K) : Prop :=
  ρ.IsPositive ∧
    ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule ∧
    ρ.operatorTrace = 1

/-- Unfolding lemma for `ContinuousLinearMap.IsQuantumState`. -/
theorem isQuantumState_def (ρ : K →L[ℂ] K) :
    ρ.IsQuantumState =
      (ρ.IsPositive ∧
        ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule ∧
        ρ.operatorTrace = 1) := by rfl

@[simp, grind =]
theorem isQuantumState_iff (ρ : K →L[ℂ] K) :
    ρ.IsQuantumState ↔
      ρ.IsPositive ∧
        ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule ∧
        ρ.operatorTrace = 1 := by exact Iff.rfl

/-- Every normal quantum state is positive. -/
theorem IsQuantumState.isPositive {ρ : K →L[ℂ] K} (hρ : ρ.IsQuantumState) : ρ.IsPositive :=
  hρ.1

/-- Every normal quantum state is self-adjoint (`ρ.adjoint = ρ`). -/
theorem IsQuantumState.adjoint_eq {ρ : K →L[ℂ] K} (hρ : ρ.IsQuantumState) :
    ρ.adjoint = ρ :=
  ContinuousLinearMap.IsPositive.isSelfAdjoint hρ.isPositive

/-- Every normal quantum state belongs to the trace-class submodule. -/
theorem IsQuantumState.mem_traceClass {ρ : K →L[ℂ] K} (hρ : ρ.IsQuantumState) :
    ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule :=
  hρ.2.1

/-- Every normal quantum state has finite nuclear extended norm. -/
theorem IsQuantumState.nuclearENorm_lt_top {ρ : K →L[ℂ] K} (hρ : ρ.IsQuantumState) :
    ρ.nuclearENorm < ∞ :=
  TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mp
    (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mpr hρ.mem_traceClass)

/-- Every normal quantum state has unit operator trace. -/
@[grind =]
theorem IsQuantumState.operatorTrace {ρ : K →L[ℂ] K} (hρ : ρ.IsQuantumState) :
    ρ.operatorTrace = 1 :=
  hρ.2.2

/-- Every normal quantum state has nuclear norm equal to `1`. -/
theorem IsQuantumState.nuclearENorm_toReal {ρ : K →L[ℂ] K} (hρ : ρ.IsQuantumState) :
    ρ.nuclearENorm.toReal = 1 := by
  have h := PaperLib.ContinuousLinearMap.re_operatorTrace_eq_nuclearENorm_of_isPositive
    hρ.isPositive hρ.nuclearENorm_lt_top
  rw [hρ.operatorTrace] at h
  exact h.symm

/-- Every normal quantum state is a contraction (`‖ρ‖ ≤ 1`). -/
theorem IsQuantumState.norm_le_one {ρ : K →L[ℂ] K} (hρ : ρ.IsQuantumState) : ‖ρ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  by_cases hx : ‖ρ x‖ = 0
  · rw [hx]; positivity
  · let v : K := ((‖ρ x‖ : ℂ)⁻¹) • ρ x
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ hx]
    have hcomp : rankOne ℂ x v ∘L ρ = rankOne ℂ x (ρ v) := by
      ext y
      rw [ContinuousLinearMap.coe_comp, Function.comp_apply, rankOne_apply, rankOne_apply,
        ← ContinuousLinearMap.adjoint_inner_left, hρ.adjoint_eq]
    have htr := (PaperLib.ContinuousLinearMap.norm_operatorTrace_comp_le_of_isPositive
      (rankOne ℂ x v) hρ.isPositive hρ.nuclearENorm_lt_top).2
    rw [hcomp, ContinuousLinearMap.operatorTrace_rankOne, hρ.operatorTrace,
      RCLike.one_re, mul_one] at htr
    have hsym : ⟪ρ v, x⟫_ℂ = ⟪v, ρ x⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hρ.adjoint_eq]
    have hinner : ⟪v, ρ x⟫_ℂ = (‖ρ x‖ : ℂ) := by
      dsimp [v]
      rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
      simp [hx, sq]
    rw [hsym, hinner, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at htr
    have hr1 : ‖rankOne ℂ x v‖ ≤ 1 * ‖x‖ := by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ ?_
      rw [rankOne_apply, norm_smul]
      exact (mul_le_mul_of_nonneg_right (norm_inner_le_norm v y) (norm_nonneg x)).trans_eq
        (by rw [hv, one_mul, mul_comm])
    exact htr.trans hr1

/-- Every unit vector `ψ` (`‖ψ‖ = 1`) induces a pure rank-one normal quantum state
`InnerProductSpace.rankOne ℂ ψ ψ`. -/
theorem isQuantumState_rankOne {ψ : K} (hψ : ‖ψ‖ = 1) :
    (rankOne ℂ ψ ψ).IsQuantumState := by
  refine ⟨?_, ContinuousLinearMap.rankOne_mem_traceClass ψ ψ, ?_⟩
  · rw [ContinuousLinearMap.isPositive_def]
    refine ⟨?_, fun x ↦ ?_⟩
    · intro x y
      simp only [coe_coe, rankOne_apply, inner_smul_left, inner_smul_right, inner_conj_symm]
      ring
    · change 0 ≤ (⟪rankOne ℂ ψ ψ x, x⟫_ℂ).re
      have hmul : ⟪rankOne ℂ ψ ψ x, x⟫_ℂ = ((‖⟪ψ, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [rankOne_apply, inner_smul_left, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hmul, Complex.ofReal_re]
      exact sq_nonneg _
  · rw [ContinuousLinearMap.operatorTrace_rankOne, inner_self_eq_norm_sq_to_K, hψ]
    simp

/-- The set of normal quantum states on `K` is convex over `ℝ`. -/
theorem convex_setOf_isQuantumState : Convex ℝ {ρ : K →L[ℂ] K | ρ.IsQuantumState} := by
  intro ρ₁ h₁ ρ₂ h₂ a b ha hb hab
  have hsmul : ∀ (c : ℝ) (ρ : K →L[ℂ] K), 0 ≤ c → ρ.IsPositive →
      ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule →
      ((c : ℂ) • ρ).IsPositive ∧
        ((c : ℂ) • ρ) ∈
          ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule ∧
        ((c : ℂ) • ρ).operatorTrace = (c : ℂ) * ρ.operatorTrace := by
    intro c ρ hc hpos hmem
    refine ⟨?_, Submodule.smul_mem _ (c : ℂ) hmem, ?_⟩
    · rw [ContinuousLinearMap.isPositive_def] at hpos ⊢
      refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
      · change ⟪((c : ℂ) • ρ) x, y⟫_ℂ = ⟪x, ((c : ℂ) • ρ) y⟫_ℂ
        have hsym : ⟪ρ x, y⟫_ℂ = ⟪x, ρ y⟫_ℂ := hpos.1 x y
        rw [smul_apply, smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hsym]
      · change 0 ≤ (⟪((c : ℂ) • ρ) x, x⟫_ℂ).re
        rw [smul_apply, inner_smul_left, Complex.conj_ofReal, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_nonneg hc (hpos.2 x)
    · let b₀ := (exists_hilbertBasis ℂ K).choose_spec.choose
      have hs := ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem b₀
      have hsc := ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
        (Submodule.smul_mem _ (c : ℂ) hmem) b₀
      rw [← hsc, ← hs, ← tsum_mul_left]
      exact tsum_congr fun i ↦ by rw [smul_apply, inner_smul_right]
  have ha' := hsmul a ρ₁ ha h₁.isPositive h₁.mem_traceClass
  have hb' := hsmul b ρ₂ hb h₂.isPositive h₂.mem_traceClass
  have hcast : a • ρ₁ + b • ρ₂ = (a : ℂ) • ρ₁ + (b : ℂ) • ρ₂ := by
    ext x; simp
  rw [mem_ofPred_eq, hcast, isQuantumState_iff]
  refine ⟨?_, Submodule.add_mem _ ha'.2.1 hb'.2.1, ?_⟩
  · rw [ContinuousLinearMap.isPositive_def]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · change ⟪((a : ℂ) • ρ₁ + (b : ℂ) • ρ₂) x, y⟫_ℂ =
        ⟪x, ((a : ℂ) • ρ₁ + (b : ℂ) • ρ₂) y⟫_ℂ
      have h1s : ⟪((a : ℂ) • ρ₁) x, y⟫_ℂ = ⟪x, ((a : ℂ) • ρ₁) y⟫_ℂ :=
        (ContinuousLinearMap.isPositive_def.mp ha'.1).1 x y
      have h2s : ⟪((b : ℂ) • ρ₂) x, y⟫_ℂ = ⟪x, ((b : ℂ) • ρ₂) y⟫_ℂ :=
        (ContinuousLinearMap.isPositive_def.mp hb'.1).1 x y
      rw [add_apply, add_apply, inner_add_left, inner_add_right, h1s, h2s]
    · change 0 ≤ (⟪((a : ℂ) • ρ₁ + (b : ℂ) • ρ₂) x, x⟫_ℂ).re
      rw [add_apply, inner_add_left, Complex.add_re]
      exact add_nonneg ((ContinuousLinearMap.isPositive_def.mp ha'.1).2 x)
        ((ContinuousLinearMap.isPositive_def.mp hb'.1).2 x)
  · rw [ContinuousLinearMap.operatorTrace_add_of_mem_traceClass ha'.2.1 hb'.2.1,
      ha'.2.2, hb'.2.2, h₁.operatorTrace, h₂.operatorTrace, mul_one, mul_one,
      ← Complex.ofReal_add, hab, Complex.ofReal_one]

end QuantumState

end ContinuousLinearMap

namespace SymmetricFock

open PaperLib.SymmetricFock

universe u

private lemma continuous_sum_finset_aux {α X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset α) (f : α → X → E)
    (hf : ∀ g ∈ s, Continuous (f g)) : Continuous (fun x ↦ ∑ g ∈ s, f g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert g t hgt ih =>
    simp_rw [Finset.sum_insert hgt]
    exact (hf g (Finset.mem_insert_self g t)).add
      (ih fun g' hg' ↦ hf g' (Finset.mem_insert_of_mem hg'))

section ArbitraryHilbert

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Bounded continuous linear map underlying the unitary Weyl operator `weylOp z`. -/
def weylCLM (z : H) : SymFock H →L[ℂ] SymFock H :=
  (weylOp z).toContinuousLinearEquiv.toContinuousLinearMap

/-- Unfolding lemma for `SymmetricFock.weylCLM`. -/
theorem weylCLM_def (z : H) :
    weylCLM z = (weylOp z).toContinuousLinearEquiv.toContinuousLinearMap := by rfl

@[simp, grind =]
theorem weylCLM_apply (z : H) (Ψ : SymFock H) : weylCLM z Ψ = weylOp z Ψ := by rfl

@[simp, grind =]
theorem weylCLM_zero : weylCLM (0 : H) = ContinuousLinearMap.id ℂ (SymFock H) := by
  ext Ψ; simp [weylCLM_apply]

@[simp, grind =]
theorem weylCLM_adjoint (z : H) : (weylCLM z).adjoint = weylCLM (-z) :=
  weylOp_adjoint z

theorem norm_weylCLM_le_one (z : H) : ‖weylCLM z‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Ψ ↦ by
    rw [one_mul, weylCLM_apply, LinearIsometryEquiv.norm_map]

/-- Strong continuity of the Weyl orbit `z ↦ weylOp z Ψ` on the full Hilbert space `H`. -/
theorem continuous_weylOp_apply (Ψ : SymFock H) :
    Continuous (fun z : H ↦ weylOp z Ψ) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hd : Dense (Set.range (expCombo (H := H))) := denseRange_expCombo
  obtain ⟨Φ, ⟨c, rfl⟩, hΦ⟩ := Metric.mem_closure_iff.mp (hd Ψ) (ε / 3) (by positivity)
  have hc_cont : Continuous (fun z : H ↦ weylOp z (expCombo c)) := by
    have hexp_sum : expCombo c = ∑ g ∈ c.support, c g • expVec g := by
      change ((expComboDom c : (numberOpSqrt (H := H)).domain) : SymFock H) = _
      rw [expComboDom_eq_sum]
      exact map_sum (Submodule.subtype (numberOpSqrt (H := H)).domain) _ _
    have hsum : (fun z : H ↦ weylOp z (expCombo c)) =
        fun z : H ↦ ∑ g ∈ c.support, (c g * weylScalar z g) • expVec (g + z) := by
      funext z
      rw [hexp_sum, map_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [map_smul, weylOp_expVec, ← weylScalar_def, smul_smul]
    rw [hsum]
    refine continuous_sum_finset_aux c.support _ fun g _ ↦ ?_
    have hsc : Continuous (fun z : H ↦ c g * weylScalar z g) := by
      simp_rw [weylScalar_def]
      refine continuous_const.mul (Complex.continuous_exp.comp ?_)
      refine Continuous.sub ?_ (continuous_id.inner continuous_const)
      exact ((Complex.continuous_ofReal.comp (continuous_norm.pow 2)).div_const 2).neg
    exact hsc.smul (continuous_expVec.comp (continuous_const.add continuous_id))
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hc_cont.continuousAt (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun {z} hz ↦ ?_⟩
  have h1 : dist (weylOp z Ψ) (weylOp z (expCombo c)) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm]
    exact hΦ
  have h2 : dist (weylOp z (expCombo c)) (weylOp z₀ (expCombo c)) < ε / 3 := hδ_ball hz
  have h3 : dist (weylOp z₀ (expCombo c)) (weylOp z₀ Ψ) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm, dist_comm]
    exact hΦ
  linarith [dist_triangle4 (weylOp z Ψ) (weylOp z (expCombo c))
    (weylOp z₀ (expCombo c)) (weylOp z₀ Ψ)]

/-- The quantum characteristic function $\hat{\rho}(z) = \mathrm{Tr}(\rho\,W(z))$ of a bounded
operator `ρ` on `SymFock H`. -/
def quantumCharFun (ρ : SymFock H →L[ℂ] SymFock H) (z : H) : ℂ :=
  (ρ ∘L weylCLM z).operatorTrace

/-- Unfolding lemma for `SymmetricFock.quantumCharFun`. -/
theorem quantumCharFun_def (ρ : SymFock H →L[ℂ] SymFock H) (z : H) :
    quantumCharFun ρ z = (ρ ∘L weylCLM z).operatorTrace := by rfl

@[simp, grind =]
theorem quantumCharFun_zero (ρ : SymFock H →L[ℂ] SymFock H) :
    quantumCharFun ρ 0 = ρ.operatorTrace := by
  simp [quantumCharFun_def]

@[simp, grind =]
theorem quantumCharFun_rankOne (ψ φ : SymFock H) (z : H) :
    quantumCharFun (rankOne ℂ ψ φ) z = ⟪φ, weylOp z ψ⟫_ℂ := by
  have hcomp : rankOne ℂ ψ φ ∘L weylCLM z = rankOne ℂ ψ (weylOp (-z) φ) := by
    ext ξ
    rw [ContinuousLinearMap.coe_comp, Function.comp_apply, rankOne_apply, rankOne_apply,
      ← weylCLM_apply, ← weylCLM_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rw [quantumCharFun_def, hcomp, ContinuousLinearMap.operatorTrace_rankOne,
    ← weylCLM_apply, ← weylCLM_adjoint, ContinuousLinearMap.adjoint_inner_left, weylCLM_apply]

/-- The twisted Weyl kernel $K_f(z, z') = f(z' - z)\,\exp(i\,\mathrm{Im}\langle z, z' \rangle)$
associated with `f : H → ℂ`. -/
def weylKernel (f : H → ℂ) (z z' : H) : ℂ :=
  f (z' - z) * Complex.exp (Complex.I * ((⟪z, z'⟫_ℂ).im : ℂ))

/-- Unfolding lemma for `SymmetricFock.weylKernel`. -/
theorem weylKernel_def (f : H → ℂ) (z z' : H) :
    weylKernel f z z' = f (z' - z) * Complex.exp (Complex.I * ((⟪z, z'⟫_ℂ).im : ℂ)) := by rfl

@[simp, grind =]
theorem weylKernel_apply (f : H → ℂ) (z z' : H) :
    weylKernel f z z' = f (z' - z) * Complex.exp (Complex.I * ((⟪z, z'⟫_ℂ).im : ℂ)) := by rfl

@[grind =]
theorem weylKernel_diag (f : H → ℂ) (z : H) : weylKernel f z z = f 0 := by
  have him : (⟪z, z⟫_ℂ).im = 0 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [weylKernel_def, sub_self, him, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]

/-- Continuity of `quantumCharFun ρ` on `H` for every trace-class operator `ρ` on `SymFock H`. -/
theorem continuous_quantumCharFun {ρ : SymFock H →L[ℂ] SymFock H}
    (hρ : ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (SymFock H) (SymFock H)).finiteSubmodule) :
    Continuous (quantumCharFun ρ) := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hρ_eq, _, _, _⟩ :=
    ContinuousLinearMap.exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hρ
  subst hρ_eq
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ (SymFock H)
  have hterm_eq : ∀ z : H, quantumCharFun (S₂.adjoint ∘L S₁) z =
      ∑' i : ι, ⟪S₁.adjoint (b i), weylOp z (S₂.adjoint (b i))⟫_ℂ := fun z ↦ by
    have hcomm := hS₂.adjoint.operatorTrace_comp_comm (hS₁.comp_right (weylCLM z))
    have hassoc : (S₂.adjoint ∘L S₁) ∘L weylCLM z = S₂.adjoint ∘L (S₁ ∘L weylCLM z) := by
      ext ξ; rfl
    have hmem2 : (S₁ ∘L weylCLM z) ∘L S₂.adjoint ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          (SymFock H) (SymFock H)).finiteSubmodule :=
      (hS₁.comp_right (weylCLM z)).comp_mem_traceClass hS₂.adjoint
    rw [quantumCharFun_def, hassoc, hcomm,
      ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem2 b]
    refine tsum_congr fun i ↦ ?_
    change ⟪b i, S₁ (weylOp z (S₂.adjoint (b i)))⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_left]
  rw [funext hterm_eq]
  have hs1 := hS₁.adjoint.summable_norm_sq_apply b
  have hs2 := hS₂.adjoint.summable_norm_sq_apply b
  have hmaj : Summable fun i : ι ↦ ‖S₁.adjoint (b i)‖ * ‖S₂.adjoint (b i)‖ := by
    refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_) (hs1.add hs2)
    nlinarith [sq_nonneg (‖S₁.adjoint (b i)‖ - ‖S₂.adjoint (b i)‖)]
  refine continuous_tsum (fun i ↦ continuous_const.inner (continuous_weylOp_apply _)) hmaj
    fun i z ↦ ?_
  calc ‖⟪S₁.adjoint (b i), weylOp z (S₂.adjoint (b i))⟫_ℂ‖
      ≤ ‖S₁.adjoint (b i)‖ * ‖weylOp z (S₂.adjoint (b i))‖ := norm_inner_le_norm _ _
    _ = ‖S₁.adjoint (b i)‖ * ‖S₂.adjoint (b i)‖ := by rw [LinearIsometryEquiv.norm_map]

/-- Uniform bound `‖quantumCharFun ρ z‖ ≤ 1` for every normal quantum state `ρ` on `SymFock H`. -/
theorem norm_quantumCharFun_le_one {ρ : SymFock H →L[ℂ] SymFock H}
    (hρ : ρ.IsQuantumState) (z : H) : ‖quantumCharFun ρ z‖ ≤ 1 := by
  rw [quantumCharFun_def,
    ← ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hρ.mem_traceClass (weylCLM z)]
  have hb := (PaperLib.ContinuousLinearMap.norm_operatorTrace_comp_le_of_isPositive
    (weylCLM z) hρ.isPositive hρ.nuclearENorm_lt_top).2
  rw [hρ.operatorTrace, RCLike.one_re, mul_one] at hb
  exact hb.trans (norm_weylCLM_le_one z)

/-- Conjugate reflection `quantumCharFun ρ (-z) = conj (quantumCharFun ρ z)` for any normal quantum
state `ρ` on `SymFock H`. -/
theorem quantumCharFun_neg_of_isQuantumState {ρ : SymFock H →L[ℂ] SymFock H}
    (hρ : ρ.IsQuantumState) (z : H) :
    quantumCharFun ρ (-z) = conj (quantumCharFun ρ z) := by
  have hadj : (ρ ∘L weylCLM z).adjoint = weylCLM (-z) ∘L ρ := by
    rw [ContinuousLinearMap.adjoint_comp, weylCLM_adjoint, hρ.adjoint_eq]
  rw [quantumCharFun_def,
    ← ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hρ.mem_traceClass
      (weylCLM (-z)),
    ← hadj, ContinuousLinearMap.operatorTrace_adjoint, RCLike.star_def, quantumCharFun_def]

/-- Positive semidefiniteness of the twisted Weyl kernel `weylKernel (quantumCharFun ρ)` for every
positive trace-class operator `ρ` on `SymFock H`. -/
theorem posSemidef_weylKernel_quantumCharFun {ρ : SymFock H →L[ℂ] SymFock H}
    (hpos : ρ.IsPositive)
    (hρ : ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (SymFock H) (SymFock H)).finiteSubmodule) :
    Matrix.PosSemidef (weylKernel (quantumCharFun ρ)) := by
  have hfin : ρ.nuclearENorm < ∞ :=
    TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mp
      (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mpr hρ)
  have hadj_ρ : ρ.adjoint = ρ := ContinuousLinearMap.IsPositive.isSelfAdjoint hpos
  refine ⟨Matrix.IsHermitian.ext fun z z' ↦ ?_, fun c ↦ ?_⟩
  · change conj (weylKernel (quantumCharFun ρ) z' z) = weylKernel (quantumCharFun ρ) z z'
    have hq : conj (quantumCharFun ρ (z - z')) = quantumCharFun ρ (z' - z) := by
      have hadj : (ρ ∘L weylCLM (z - z')).adjoint = weylCLM (z' - z) ∘L ρ := by
        rw [ContinuousLinearMap.adjoint_comp, weylCLM_adjoint, neg_sub, hadj_ρ]
      rw [quantumCharFun_def, ← RCLike.star_def, ← ContinuousLinearMap.operatorTrace_adjoint,
        hadj, ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hρ (weylCLM (z' - z)),
        quantumCharFun_def]
    have him : (⟪z', z⟫_ℂ).im = -(⟪z, z'⟫_ℂ).im := by
      rw [← inner_conj_symm z' z]; exact Complex.conj_im _
    rw [weylKernel_def, weylKernel_def, map_mul, hq, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal, him, Complex.ofReal_neg, neg_mul_neg]
  · let s := c.support
    change 0 ≤ ∑ z ∈ s, ∑ z' ∈ s, conj (c z) * weylKernel (quantumCharFun ρ) z z' * c z'
    let A : SymFock H →L[ℂ] SymFock H := ∑ z ∈ s, c z • weylCLM z
    have hAA_pos : (A.adjoint ∘L A).IsPositive := by
      rw [ContinuousLinearMap.isPositive_def]
      refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
      · change ⟪A.adjoint (A x), y⟫_ℂ = ⟪x, A.adjoint (A y)⟫_ℂ
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
      · change 0 ≤ (⟪A.adjoint (A x), x⟫_ℂ).re
        rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
        norm_cast
        exact sq_nonneg _
    have hweyl_pair : ∀ z z' : H,
        (weylCLM z).adjoint ∘L weylCLM z' =
          Complex.exp (Complex.I * ((⟪z, z'⟫_ℂ).im : ℂ)) • weylCLM (z' - z) := fun z z' ↦ by
      ext Ψ
      have him : -Complex.I * ((⟪-z, z'⟫_ℂ).im : ℂ) = Complex.I * ((⟪z, z'⟫_ℂ).im : ℂ) := by
        rw [inner_neg_left, Complex.neg_im, Complex.ofReal_neg]; ring
      rw [weylCLM_adjoint, ContinuousLinearMap.coe_comp, Function.comp_apply, weylCLM_apply,
        weylCLM_apply, weylOp_comp_apply, him, sub_eq_add_neg, add_comm z' (-z)]
      rfl
    have hadj_A : A.adjoint = ∑ z ∈ s, conj (c z) • (weylCLM z).adjoint := by
      simp only [A, map_sum, map_smulₛₗ]
    have hρAA : ρ ∘L (A.adjoint ∘L A) =
        ∑ z ∈ s, ∑ z' ∈ s,
          (conj (c z) * c z' * Complex.exp (Complex.I * ((⟪z, z'⟫_ℂ).im : ℂ))) •
            (ρ ∘L weylCLM (z' - z)) := by
      refine ContinuousLinearMap.ext fun Ψ ↦ ?_
      simp only [hadj_A, A, ContinuousLinearMap.coe_comp, Function.comp_apply, sum_apply,
        smul_apply, map_sum, map_smul, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun z' _ ↦ ?_
      have hp := DFunLike.congr_fun (hweyl_pair z z') Ψ
      rw [ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply] at hp
      rw [hp, map_smul, smul_smul, smul_smul]
      congr 1
      ring
    let b₀ := (exists_hilbertBasis ℂ (SymFock H)).choose_spec.choose
    have hmem_term : ∀ z z' : H, ρ ∘L weylCLM (z' - z) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          (SymFock H) (SymFock H)).finiteSubmodule :=
      fun z z' ↦ ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hfin _
    have hmem_AA : ρ ∘L (A.adjoint ∘L A) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          (SymFock H) (SymFock H)).finiteSubmodule :=
      ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hfin _
    have htr_sum : (ρ ∘L (A.adjoint ∘L A)).operatorTrace =
        ∑ z ∈ s, ∑ z' ∈ s, conj (c z) * weylKernel (quantumCharFun ρ) z z' * c z' := by
      rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem_AA b₀,
        hρAA]
      have h_inner_sum : (fun i ↦ ⟪b₀ i,
          (∑ z ∈ s, ∑ z' ∈ s,
            (conj (c z) * c z' * Complex.exp (Complex.I * ((⟪z, z'⟫_ℂ).im : ℂ))) •
              (ρ ∘L weylCLM (z' - z))) (b₀ i)⟫_ℂ) =
          fun i ↦ ∑ z ∈ s, ∑ z' ∈ s,
            (conj (c z) * c z' * Complex.exp (Complex.I * ((⟪z, z'⟫_ℂ).im : ℂ))) *
              ⟪b₀ i, (ρ ∘L weylCLM (z' - z)) (b₀ i)⟫_ℂ := by
        ext i
        simp only [sum_apply, smul_apply, inner_sum, inner_smul_right]
      rw [h_inner_sum, Summable.tsum_finsetSum]
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Summable.tsum_finsetSum]
        · refine Finset.sum_congr rfl fun z' _ ↦ ?_
          rw [tsum_mul_left,
            ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
              (hmem_term z z') b₀,
            ← quantumCharFun_def, weylKernel_def]
          ring
        · intro z' _
          exact ((ContinuousLinearMap.hasSummableDiagonalTrace_iff _ b₀).mp
            (ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
              (hmem_term z z') b₀)).mul_left _
      · intro z _
        refine summable_sum fun z' _ ↦ ?_
        exact ((ContinuousLinearMap.hasSummableDiagonalTrace_iff _ b₀).mp
          (ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
            (hmem_term z z') b₀)).mul_left _
    have hadj_AA : (A.adjoint ∘L A).adjoint = A.adjoint ∘L A := by
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    have hself : (ρ ∘L (A.adjoint ∘L A)).adjoint = (A.adjoint ∘L A) ∘L ρ := by
      rw [ContinuousLinearMap.adjoint_comp, hadj_ρ, hadj_AA]
    have hreal : ((ρ ∘L (A.adjoint ∘L A)).operatorTrace).im = 0 := by
      have hc : star (ρ ∘L (A.adjoint ∘L A)).operatorTrace =
          (ρ ∘L (A.adjoint ∘L A)).operatorTrace := by
        rw [← ContinuousLinearMap.operatorTrace_adjoint, hself,
          ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hρ (A.adjoint ∘L A)]
      exact Complex.conj_eq_iff_im.mp hc
    have hre_nonneg : 0 ≤ ((ρ ∘L (A.adjoint ∘L A)).operatorTrace).re := by
      rw [← ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hρ (A.adjoint ∘L A)]
      exact PaperLib.ContinuousLinearMap.re_operatorTrace_comp_nonneg_of_isPositive
        hAA_pos hpos hfin
    rw [← htr_sum, Complex.nonneg_iff]
    exact ⟨hre_nonneg, hreal.symm⟩

end ArbitraryHilbert

end SymmetricFock

end
