/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.MeasureTheory.Function.Lp.Restriction

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Zero-Mean Neumann Elliptic Problems, Galerkin Discretization, and Energy Sensitivity

General-dimension (`d : ℕ`, `Ω : Opens (EuclideanSpace ℝ (Fin d))`) weak zero-mean Neumann
divergence-form elliptic theory for `-∂ᵢ(aⁱʲ ∂ⱼp) = S` in `Ω`, `aⁱʲ ∂ⱼp νᵢ = 0` on `∂Ω`:
zero-mean Sobolev hyperplane `w1pZeroMeanSubmodule` and mean-shift `w1pZeroMeanShiftL`;
Poincaré–Wirtinger bounds on convex and Lipschitz domains; Lax–Milgram well-posedness and `H¹`
stability; full-space `H¹(Ω)` compatibility (`∫_Ω S = 0`) and constant-shift non-uniqueness;
Galerkin discretization, symmetric Céa optimality, Ritz minimization, and Danskin directional energy
sensitivity under perturbations `a + t • b`; and concrete planar unit-ball witnesses.

## Main declarations
* `TauCeti.PDE.w1pMeanL`, `TauCeti.PDE.w1pMeanL_apply`, `TauCeti.PDE.w1pZeroMeanSubmodule`,
  `TauCeti.PDE.mem_w1pZeroMeanSubmodule_iff`, `TauCeti.PDE.isClosed_w1pZeroMeanSubmodule`,
  `TauCeti.PDE.completeSpace_w1pZeroMeanSubmodule`, `TauCeti.PDE.w1pZeroMeanShiftL`,
  `TauCeti.PDE.w1pZeroMeanShiftL_of_mem`, `TauCeti.PDE.w1pZeroMeanShiftL_idem`
* `TauCeti.PDE.w1pZeroMeanSubmodule_poincare_of_convex`,
  `TauCeti.PDE.exists_w1pZeroMeanSubmodule_poincare_of_isLipschitzDomainWith`
* `TauCeti.PDE.neumannForcing`, `TauCeti.PDE.neumannForcing_apply`,
  `TauCeti.PDE.norm_neumannForcing_le`, `TauCeti.PDE.zeroMeanNeumannForm`,
  `TauCeti.PDE.zeroMeanNeumannForm_apply`, `TauCeti.PDE.zeroMeanNeumannForm_comm_of_isSymm_ae`,
  `TauCeti.PDE.norm_zeroMeanNeumannForm_le_of_bounds`,
  `TauCeti.PDE.mul_norm_sq_le_zeroMeanNeumannForm_self_of_poincare`,
  `TauCeti.PDE.isCoercive_zeroMeanNeumannForm_of_poincare`
* `TauCeti.PDE.IsWeakZeroMeanNeumannSolution`, `TauCeti.PDE.isWeakZeroMeanNeumannSolution_iff`,
  `TauCeti.PDE.neumannSolution`, `TauCeti.PDE.existsUnique_isWeakZeroMeanNeumannSolution`,
  `TauCeti.PDE.norm_neumannSolution_le`
* `TauCeti.PDE.forall_w1p_energyFormH1_eq_iff_zeroMean_and_integral_eq_zero`,
  `TauCeti.PDE.not_exists_full_h1_neumann_of_integral_ne_zero`,
  `TauCeti.PDE.exists_not_unique_full_h1_neumann`
* `TauCeti.PDE.w1pZeroMeanInclusionL`, `TauCeti.PDE.neumannGalerkinSolution`,
  `TauCeti.PDE.existsUnique_neumannGalerkinSolution`, `TauCeti.PDE.norm_neumannGalerkinSolution_le`,
  `TauCeti.PDE.norm_sub_neumannGalerkinSolution_le_sqrt`,
  `TauCeti.PDE.neumannDirichletEnergy_galerkin_le`
* `TauCeti.PDE.coerciveDualEnergy`, `TauCeti.PDE.hasDerivAt_coerciveDualEnergy_eventually`,
  `TauCeti.PDE.exists_pos_coercive_add_smul_and_hasDerivAt`,
  `TauCeti.PDE.neumannDualEnergy_hasDerivAt_add_smul`,
  `TauCeti.PDE.neumannGalerkinDualEnergy_hasDerivAt_add_smul`
* `TauCeti.PDE.exists_nontrivial_neumannSolution_unitBall2`,
  `TauCeti.PDE.not_exists_full_h1_neumann_const_unitBall2`,
  `TauCeti.PDE.exists_not_unique_full_h1_neumann_unitBall2`,
  `TauCeti.PDE.exists_galerkin_and_danskin_witness_unitBall2`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace Matrix NNReal

namespace TauCeti.PDE
attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p
private local instance instNormedAddCommGroupW1p {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : NormedAddCommGroup (W1p volume Ω 2) := inferInstance

private local instance instInnerProductSpaceW1p {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : InnerProductSpace ℝ (W1p volume Ω 2) := inferInstance
/-! ### 1. Zero-mean Sobolev space and mean-shift projection -/
section ZeroMeanSpace
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma measureReal_opens_pos (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
  ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_fin.ne

private lemma isFiniteMeasure_opens (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  isFiniteMeasure_restrict.2 hΩ_fin.ne

/-- The domain-integral functional `q ↦ ∫_Ω q` on `W^{1,2}(Ω)` when `Ω` has finite measure. -/
def w1pMeanL (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    W1p volume Ω 2 →L[ℝ] ℝ :=
  (Set.setIntegralLp (𝕜 := ℝ) (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
    Set.univ (by rwa [Measure.restrict_apply_univ])).comp
    (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))

/-- Definitional unfolding of `TauCeti.PDE.w1pMeanL`. -/
theorem w1pMeanL_def (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    w1pMeanL hΩ_fin =
      (Set.setIntegralLp (𝕜 := ℝ) (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        Set.univ (by rwa [Measure.restrict_apply_univ])).comp
        (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) := by rfl

/-- Evaluation of `TauCeti.PDE.w1pMeanL` as the set integral of the value component over `Ω`. -/
@[simp, grind =]
theorem w1pMeanL_apply (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (q : W1p volume Ω 2) : w1pMeanL hΩ_fin q = ∫ x in ↑Ω, W1p.value q x := by
  rw [w1pMeanL_def, ContinuousLinearMap.comp_apply, Set.setIntegralLp_apply, setIntegral_univ,
    W1p.valueL_apply]

/-- The closed zero-mean Sobolev hyperplane `Q = {q ∈ W^{1,2}(Ω) : ∫_Ω q = 0}`. -/
def w1pZeroMeanSubmodule (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    Submodule ℝ (W1p volume Ω 2) := (w1pMeanL hΩ_fin).ker

/-- Definitional unfolding of `TauCeti.PDE.w1pZeroMeanSubmodule`. -/
theorem w1pZeroMeanSubmodule_def (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    w1pZeroMeanSubmodule hΩ_fin = (w1pMeanL hΩ_fin).ker := by rfl

/-- Membership in `TauCeti.PDE.w1pZeroMeanSubmodule` is equivalent to vanishing integral over `Ω`.
-/
@[simp, grind =]
theorem mem_w1pZeroMeanSubmodule_iff (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (q : W1p volume Ω 2) : q ∈ w1pZeroMeanSubmodule hΩ_fin ↔ ∫ x in ↑Ω, W1p.value q x = 0 := by
  rw [w1pZeroMeanSubmodule_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, w1pMeanL_apply]

/-- The zero-mean Sobolev subspace is closed in `W^{1,2}(Ω)`. -/
theorem isClosed_w1pZeroMeanSubmodule (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    IsClosed (w1pZeroMeanSubmodule hΩ_fin : Set (W1p volume Ω 2)) := (w1pMeanL hΩ_fin).isClosed_ker
end ZeroMeanSpace

/-- Shortcut seminormed group instance on `TauCeti.PDE.w1pZeroMeanSubmodule`. -/
instance instSeminormedAddCommGroupW1pZeroMean {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    SeminormedAddCommGroup (w1pZeroMeanSubmodule hΩ_fin) := inferInstance

/-- Shortcut normed space instance on `TauCeti.PDE.w1pZeroMeanSubmodule`. -/
instance instNormedSpaceW1pZeroMean {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    NormedSpace ℝ (w1pZeroMeanSubmodule hΩ_fin) := inferInstance

private local instance instNormedAddCommGroupW1pZeroMean {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    NormedAddCommGroup (w1pZeroMeanSubmodule hΩ_fin) := inferInstance

private local instance instInnerProductSpaceW1pZeroMean {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    InnerProductSpace ℝ (w1pZeroMeanSubmodule hΩ_fin) := inferInstance
section ZeroMeanSpaceCont
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
/-- The zero-mean Sobolev subspace is a complete Hilbert space. -/
instance completeSpace_w1pZeroMeanSubmodule
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    CompleteSpace (w1pZeroMeanSubmodule hΩ_fin) :=
  (isClosed_w1pZeroMeanSubmodule hΩ_fin).completeSpace_coe

private lemma value_smul_const_one_ae
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (q : W1p volume Ω 2) (c : ℝ) :
    W1p.value (q - c • (W1p.const 1 : W1p volume Ω 2)) =ᵐ[volume.restrict ↑Ω]
      fun x ↦ W1p.value q x - c := by
  filter_upwards [W1p.value_sub_ae q (c • W1p.const 1),
    W1p.value_smul_ae c (W1p.const 1 : W1p volume Ω 2),
    Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ)]
    with x hsub hsmul h1
  rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, W1p.value_const, h1,
    Function.const_apply, mul_one]

private lemma mean_sub_smul_const_eq_zero (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hΩ_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) (q : W1p volume Ω 2) :
    let _ := isFiniteMeasure_opens hΩ_fin
    q - (⨍ x in ↑Ω, W1p.value q x) • (W1p.const 1 : W1p volume Ω 2) ∈
      w1pZeroMeanSubmodule hΩ_fin := by
  let _ := isFiniteMeasure_opens hΩ_fin
  rw [mem_w1pZeroMeanSubmodule_iff]
  set c : ℝ := ⨍ x in ↑Ω, W1p.value q x
  rw [integral_congr_ae (value_smul_const_one_ae q c),
    integral_sub ((Lp.memLp (W1p.value q)).integrable one_le_two) (integrable_const c),
    setIntegral_const, smul_eq_mul]
  dsimp only [c]
  rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hΩ_pos.ne', one_mul, sub_self]

/-- The continuous linear projection `q ↦ q - (⨍_Ω q) • 1` from `W^{1,2}(Ω)` onto the zero-mean
subspace `w1pZeroMeanSubmodule hΩ_fin`. -/
def w1pZeroMeanShiftL (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hΩ_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    W1p volume Ω 2 →L[ℝ] w1pZeroMeanSubmodule hΩ_fin :=
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.2 hΩ_fin.ne
  ContinuousLinearMap.codRestrict
    (ContinuousLinearMap.id ℝ (W1p volume Ω 2) -
      (((volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))⁻¹ • w1pMeanL hΩ_fin).smulRight
        (W1p.const 1 : W1p volume Ω 2)))
    (w1pZeroMeanSubmodule hΩ_fin) fun q ↦ by
      rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, smul_eq_mul, w1pMeanL_apply,
        ← smul_eq_mul (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))⁻¹, ← setAverage_eq]
      exact mean_sub_smul_const_eq_zero hΩ_fin hΩ_pos q

/-- Definitional unfolding of `TauCeti.PDE.w1pZeroMeanShiftL` in `W^{1,2}(Ω)`. -/
theorem coe_w1pZeroMeanShiftL
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hΩ_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) (q : W1p volume Ω 2) :
    (w1pZeroMeanShiftL hΩ_fin hΩ_pos q : W1p volume Ω 2) =
      q - (⨍ x in ↑Ω, W1p.value q x) • W1p.const 1 := by simp [w1pZeroMeanShiftL, setAverage_eq]

/-- Almost-everywhere value formula for `TauCeti.PDE.w1pZeroMeanShiftL`. -/
theorem value_w1pZeroMeanShiftL_ae (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hΩ_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) (q : W1p volume Ω 2) :
    W1p.value (w1pZeroMeanShiftL hΩ_fin hΩ_pos q : W1p volume Ω 2) =ᵐ[volume.restrict ↑Ω]
      fun x ↦ W1p.value q x - ⨍ y in ↑Ω, W1p.value q y := by
  let _ := isFiniteMeasure_opens hΩ_fin
  rw [coe_w1pZeroMeanShiftL hΩ_fin hΩ_pos q]; exact value_smul_const_one_ae q _

/-- The mean-shift projection leaves the weak gradient unchanged. -/
@[simp]
theorem gradient_w1pZeroMeanShiftL (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hΩ_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) (q : W1p volume Ω 2) :
    W1p.gradient (w1pZeroMeanShiftL hΩ_fin hΩ_pos q : W1p volume Ω 2) = W1p.gradient q := by
  let _ := isFiniteMeasure_opens hΩ_fin
  rw [coe_w1pZeroMeanShiftL hΩ_fin hΩ_pos q, W1p.gradient_sub,
    ← W1p.gradientL_apply ((⨍ x in ↑Ω, W1p.value q x) • (W1p.const 1 : W1p volume Ω 2)),
    map_smul, W1p.gradientL_apply, W1p.gradient_const, smul_zero, sub_zero]

/-- `TauCeti.PDE.w1pZeroMeanShiftL` fixes every element already in the zero-mean subspace. -/
@[simp]
theorem w1pZeroMeanShiftL_of_mem (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hΩ_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) {q : W1p volume Ω 2}
    (hq : q ∈ w1pZeroMeanSubmodule hΩ_fin) :
    (w1pZeroMeanShiftL hΩ_fin hΩ_pos q : W1p volume Ω 2) = q := by
  let _ := isFiniteMeasure_opens hΩ_fin
  rw [coe_w1pZeroMeanShiftL hΩ_fin hΩ_pos q, setAverage_eq,
    (mem_w1pZeroMeanSubmodule_iff hΩ_fin q).1 hq, smul_zero, zero_smul, sub_zero]

/-- Idempotence of `TauCeti.PDE.w1pZeroMeanShiftL`. -/
@[simp]
theorem w1pZeroMeanShiftL_idem (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hΩ_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) (q : W1p volume Ω 2) :
    w1pZeroMeanShiftL hΩ_fin hΩ_pos (w1pZeroMeanShiftL hΩ_fin hΩ_pos q : W1p volume Ω 2) =
      w1pZeroMeanShiftL hΩ_fin hΩ_pos q :=
  Subtype.ext (w1pZeroMeanShiftL_of_mem hΩ_fin hΩ_pos (w1pZeroMeanShiftL hΩ_fin hΩ_pos q).2)
end ZeroMeanSpaceCont
/-! ### 2. Poincaré–Wirtinger inequalities on the zero-mean Sobolev space -/
section PoincareWirtinger
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma diam_opens_pos (hd : 0 < d)
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    0 < Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨x, hx⟩ := hne; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  let y : EuclideanSpace ℝ (Fin d) := x + (r / 2) • EuclideanSpace.single ⟨0, hd⟩ 1
  have hy_dist : dist x y = r / 2 := by
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    simp
  have hy_mem : y ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    hball (by rw [Metric.mem_ball, dist_comm, hy_dist]; linarith)
  linarith [Metric.dist_le_diam_of_mem hb hx hy_mem]

private lemma norm_value_le_of_eLpNorm_sub_setAverage_le {C : ℝ} (hC : 0 ≤ C)
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) {q : W1p volume Ω 2}
    (hq : q ∈ w1pZeroMeanSubmodule hΩ_fin)
    (hPW : eLpNorm (fun x ↦ W1p.value q x - ⨍ y in ↑Ω, W1p.value q y) 2
        (volume.restrict ↑Ω) ≤ ENNReal.ofReal C * ‖W1p.gradient q‖ₑ) :
    ‖W1p.value q‖ ≤ C * ‖W1p.gradient q‖ := by
  have havg : ⨍ y in ↑Ω, W1p.value q y = 0 := by
    rw [setAverage_eq, (mem_w1pZeroMeanSubmodule_iff hΩ_fin q).1 hq, smul_zero]
  simp only [havg, sub_zero, ← MeasureTheory.Lp.eNorm_def] at hPW
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top) hPW
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, toReal_eNorm, toReal_eNorm] at htoReal

/-- **Poincaré–Wirtinger inequality on `w1pZeroMeanSubmodule` for convex domains.** -/
theorem w1pZeroMeanSubmodule_poincare_of_convex (hd : 0 < d)
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (d + 1) /
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∀ q ∈ w1pZeroMeanSubmodule hΩ_fin,
        ‖W1p.value q‖ ≤ (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (d + 1) /
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) * ‖W1p.gradient q‖ := by
  have hball_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hdiam_pos := diam_opens_pos hd hb hne; have hΩ_pos := measureReal_opens_pos hΩ_fin hne
  have hP_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
      Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (d + 1) /
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by positivity
  refine ⟨hP_pos, fun q hq ↦ ?_⟩
  have hPW := TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex (mu := volume) (Omega := Ω)
    (p := 2) (S := (Ω : Set (EuclideanSpace ℝ (Fin d)))) ENNReal.ofNat_ne_top hconv hb
    Ω.isOpen.measurableSet.nullMeasurableSet subset_rfl (Ω.isOpen.measure_pos volume hne).ne' q
  rw [finrank_euclideanSpace_fin] at hPW
  exact norm_value_le_of_eLpNorm_sub_setAverage_le hP_pos.le hΩ_fin hq hPW

/-- **Poincaré–Wirtinger inequality on `w1pZeroMeanSubmodule` for bounded connected Lipschitz
domains.** -/
theorem exists_w1pZeroMeanSubmodule_poincare_of_isLipschitzDomainWith
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {L : ℝ≥0}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (hΩ_lip : (e '' (Ω : Set (EuclideanSpace ℝ (Fin d)))).IsLipschitzDomainWith L)
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    ∃ P > 0, ∀ q ∈ w1pZeroMeanSubmodule hΩ_fin, ‖W1p.value q‖ ≤ P * ‖W1p.gradient q‖ := by
  let V : Opens (WithLp 2 (ℝ × E)) := ⟨e '' ↑Ω, e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hVΩ : (V : Set (WithLp 2 (ℝ × E))) = e.symm ⁻¹' ↑Ω := by
    ext y; simp only [V, mem_preimage]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, e.symm_apply_apply]; exact hx,
      fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  obtain ⟨C₀, hC₀_nonneg, hPW⟩ :=
    TauCeti.W1p.exists_eLpNorm_value_sub_setAverage_le_of_isLipschitzDomainWith (Ω := V) (p := 2)
      hΩ_lip (e.isometry.lipschitzWith.isBounded_image hb) (hconn.image e e.continuous.continuousOn)
      subset_rfl (V.isOpen.measure_pos volume (hne.image e)).ne'
  have hmp : MeasurePreserving e.symm (volume.restrict ↑V) (volume.restrict ↑Ω) := by
    simpa only [← hVΩ] using e.symm.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
  refine ⟨C₀ + 1, by linarith, fun q hq ↦ ?_⟩
  let v : W1p volume V 2 := W1p.compAffineIsometryEquivL e.symm hVΩ q
  have hval_ae := W1p.value_compAffineIsometryEquivL_ae e.symm hVΩ q
  have havg : ⨍ z in ↑V, W1p.value v z = 0 := by
    rw [setAverage_eq, integral_congr_ae hval_ae,
      hmp.integral_comp e.symm.toHomeomorph.measurableEmbedding (fun x ↦ W1p.value q x),
      (mem_w1pZeroMeanSubmodule_iff hΩ_fin q).1 hq, smul_zero]
  have hval_norm : ‖W1p.value v‖ = ‖W1p.value q‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hval_ae]
    exact congrArg ENNReal.toReal
      (eLpNorm_comp_measurePreserving (Lp.memLp (W1p.value q)).aestronglyMeasurable hmp)
  have hgrad_norm : ‖W1p.gradient v‖ = ‖W1p.gradient q‖ := by
    have hgrad_ae := W1p.gradient_compAffineIsometryEquivL_ae e.symm hVΩ q
    have hmeas : AEStronglyMeasurable (fun z ↦ W1p.gradient q (e.symm z)) (volume.restrict ↑V) :=
      (Lp.memLp (W1p.gradient q)).aestronglyMeasurable.comp_measurePreserving hmp
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hgrad_ae,
      eLpNorm_congr_norm_ae
        (e.symm.linearIsometryEquiv.symm.continuous.comp_aestronglyMeasurable hmeas)
        hmeas (Eventually.of_forall fun z ↦ e.symm.linearIsometryEquiv.symm.norm_map _)]
    exact congrArg ENNReal.toReal
      (eLpNorm_comp_measurePreserving (Lp.memLp (W1p.gradient q)).aestronglyMeasurable hmp)
  have hv_pw := hPW v; simp only [havg, sub_zero, ← MeasureTheory.Lp.eNorm_def] at hv_pw
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top) hv_pw
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₀_nonneg, toReal_eNorm, toReal_eNorm,
    hval_norm, hgrad_norm] at htoReal
  exact htoReal.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
end PoincareWirtinger
/-! ### 3. Zero-mean Neumann weak formulation and Lax–Milgram well-posedness -/
section WeakFormulation
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The `L²(Ω)` right-hand side `S` viewed as a continuous linear functional `q ↦ ∫_Ω S q` on
`w1pZeroMeanSubmodule hΩ_fin`. -/
def neumannForcing (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    StrongDual ℝ (w1pZeroMeanSubmodule hΩ_fin) :=
  ((innerSL ℝ S).comp (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))).comp
    (w1pZeroMeanSubmodule hΩ_fin).subtypeL

/-- Definitional unfolding of `TauCeti.PDE.neumannForcing`. -/
theorem neumannForcing_def (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    neumannForcing hΩ_fin S =
      ((innerSL ℝ S).comp (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))).comp
        (w1pZeroMeanSubmodule hΩ_fin).subtypeL := by rfl

/-- Evaluation of `TauCeti.PDE.neumannForcing` as the `L²` integral `∫_Ω S q`. -/
@[simp]
theorem neumannForcing_apply (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (q : w1pZeroMeanSubmodule hΩ_fin) :
    neumannForcing hΩ_fin S q = ∫ x in ↑Ω, S x * W1p.value (q : W1p volume Ω 2) x := by
  have hval : neumannForcing hΩ_fin S q = ⟪S, W1p.value (q : W1p volume Ω 2)⟫_ℝ := by
    rw [neumannForcing_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, W1p.valueL_apply, innerSL_apply_apply]
  rw [hval, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [RCLike.inner_apply, mul_comm])

/-- The operator norm of `TauCeti.PDE.neumannForcing` is bounded by `‖S‖_{L²(Ω)}`. -/
theorem norm_neumannForcing_le (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖neumannForcing hΩ_fin S‖ ≤ ‖S‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun q ↦ ?_
  have hval : neumannForcing hΩ_fin S q = ⟪S, W1p.value (q : W1p volume Ω 2)⟫_ℝ := by
    rw [neumannForcing_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, W1p.valueL_apply, innerSL_apply_apply]
  rw [hval, ← Submodule.norm_coe q]
  exact (abs_real_inner_le_norm S _).trans
    (mul_le_mul_of_nonneg_left (W1p.norm_value_le (q : W1p volume Ω 2)) (norm_nonneg S))

/-- The principal divergence-form Neumann bilinear form `∫_Ω ⟨∇v, a ∇u⟩` restricted to
`w1pZeroMeanSubmodule hΩ_fin`. -/
def zeroMeanNeumannForm {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    w1pZeroMeanSubmodule hΩ_fin →L[ℝ] w1pZeroMeanSubmodule hΩ_fin →L[ℝ] ℝ :=
  (energyFormH1L (mu := volume) (Omega := Ω) (a := a) (b := 0) (c := 0) hcoeff).bilinearComp
    (w1pZeroMeanSubmodule hΩ_fin).subtypeL (w1pZeroMeanSubmodule hΩ_fin).subtypeL

/-- Definitional unfolding of `TauCeti.PDE.zeroMeanNeumannForm`. -/
theorem zeroMeanNeumannForm_def {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    zeroMeanNeumannForm hcoeff hΩ_fin =
      (energyFormH1L (mu := volume) (Omega := Ω) (a := a) (b := 0) (c := 0) hcoeff).bilinearComp
        (w1pZeroMeanSubmodule hΩ_fin).subtypeL (w1pZeroMeanSubmodule hΩ_fin).subtypeL := by rfl

/-- Evaluation of `TauCeti.PDE.zeroMeanNeumannForm` in terms of `TauCeti.PDE.energyFormH1`. -/
@[simp, grind =]
theorem zeroMeanNeumannForm_apply {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (u v : w1pZeroMeanSubmodule hΩ_fin) :
    zeroMeanNeumannForm hcoeff hΩ_fin u v =
      energyFormH1 a 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) :=
  energyFormH1L_apply hcoeff (u : W1p volume Ω 2) (v : W1p volume Ω 2)

/-- Symmetry of `TauCeti.PDE.zeroMeanNeumannForm` when `a` is almost everywhere symmetric on `Ω`. -/
theorem zeroMeanNeumannForm_comm_of_isSymm_ae
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (ha : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (a x).IsSymm)
    (u v : w1pZeroMeanSubmodule hΩ_fin) :
    zeroMeanNeumannForm hcoeff hΩ_fin u v = zeroMeanNeumannForm hcoeff hΩ_fin v u :=
  (zeroMeanNeumannForm_apply hcoeff hΩ_fin u v).trans
    ((energyFormH1_comm_of_isSymm_ae ha u v).trans
      (zeroMeanNeumannForm_apply hcoeff hΩ_fin v u).symm)

/-- Operator-norm bound for `TauCeti.PDE.zeroMeanNeumannForm` from an a.e. bilinear upper bound.
-/
theorem norm_zeroMeanNeumannForm_le_of_bounds
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) {Lam : ℝ} (hLam : 0 ≤ Lam)
    (ha_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ η ξ : EuclideanSpace ℝ (Fin d), |η ⬝ᵥ (a x *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) :
    ‖zeroMeanNeumannForm hcoeff hΩ_fin‖ ≤ Lam := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ hLam fun u v ↦ ?_
  have hbd := norm_energyFormH1_le_of_bounds (mu := volume) (Omega := Ω) (a := a) (b := 0) (c := 0)
    (beta := 0) (gamma := 0) hLam ha_bound (ae_of_all _ fun _ ↦ by simp)
    (ae_of_all _ fun _ ↦ by simp) (u : W1p volume Ω 2) (v : W1p volume Ω 2)
  rw [zeroMeanNeumannForm_apply hcoeff hΩ_fin u v, ← Submodule.norm_coe u, ← Submodule.norm_coe v,
    mul_assoc]
  simpa only [add_zero] using hbd

/-- Explicit coercivity lower bound `(λ / (P² + 1)) ‖q‖² ≤ zeroMeanNeumannForm q q` from uniform
ellipticity and a Poincaré inequality on `w1pZeroMeanSubmodule`. -/
theorem mul_norm_sq_le_zeroMeanNeumannForm_self_of_poincare
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {lam Lam P : ℝ}
    (h : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hpoincare : ∀ q ∈ w1pZeroMeanSubmodule hΩ_fin, ‖W1p.value q‖ ≤ P * ‖W1p.gradient q‖)
    (q : w1pZeroMeanSubmodule hΩ_fin) :
    lam / (P ^ 2 + 1) * ‖q‖ ^ 2 ≤ zeroMeanNeumannForm hcoeff hΩ_fin q q := by
  rw [zeroMeanNeumannForm_apply hcoeff hΩ_fin q q, ← Submodule.norm_coe q]
  exact h.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift (b := 0) (c := 0) (gamma := 0)
    ha aestronglyMeasurable_const (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
    (hpoincare q q.2)

/-- **Coercivity of the zero-mean Neumann form** from uniform ellipticity and a Poincaré inequality
on `w1pZeroMeanSubmodule`. -/
theorem isCoercive_zeroMeanNeumannForm_of_poincare
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {lam Lam P : ℝ}
    (h : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hpoincare : ∀ q ∈ w1pZeroMeanSubmodule hΩ_fin, ‖W1p.value q‖ ≤ P * ‖W1p.gradient q‖) :
    IsCoercive (zeroMeanNeumannForm hcoeff hΩ_fin) :=
  ⟨lam / (P ^ 2 + 1), div_pos h.pos (by positivity), fun q ↦ by
    calc lam / (P ^ 2 + 1) * ‖q‖ * ‖q‖ = lam / (P ^ 2 + 1) * ‖q‖ ^ 2 := by ring
      _ ≤ zeroMeanNeumannForm hcoeff hΩ_fin q q :=
        mul_norm_sq_le_zeroMeanNeumannForm_self_of_poincare h ha hcoeff hΩ_fin hpoincare q⟩

/-- Weak formulation of the zero-mean Neumann problem `-∂ᵢ(aⁱʲ ∂ⱼp) = S` on `w1pZeroMeanSubmodule`:
`a(p, q) = ∫_Ω S q` for all `q ∈ w1pZeroMeanSubmodule hΩ_fin`. -/
def IsWeakZeroMeanNeumannSolution {hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤}
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (p : w1pZeroMeanSubmodule hΩ_fin) : Prop :=
  ∀ q ∈ w1pZeroMeanSubmodule hΩ_fin,
    energyFormH1 a 0 0 (p : W1p volume Ω 2) q = ∫ x in ↑Ω, S x * W1p.value q x

/-- Definitional unfolding of `TauCeti.PDE.IsWeakZeroMeanNeumannSolution`. -/
theorem isWeakZeroMeanNeumannSolution_def
    {hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤}
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (p : w1pZeroMeanSubmodule hΩ_fin) :
    IsWeakZeroMeanNeumannSolution a S p =
      (∀ q ∈ w1pZeroMeanSubmodule hΩ_fin,
        energyFormH1 a 0 0 (p : W1p volume Ω 2) q = ∫ x in ↑Ω, S x * W1p.value q x) := by rfl

/-- Characteristic restatement of `TauCeti.PDE.IsWeakZeroMeanNeumannSolution`. -/
@[simp]
theorem isWeakZeroMeanNeumannSolution_iff
    {hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤}
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (p : w1pZeroMeanSubmodule hΩ_fin) :
    IsWeakZeroMeanNeumannSolution a S p ↔
      ∀ q ∈ w1pZeroMeanSubmodule hΩ_fin,
        energyFormH1 a 0 0 (p : W1p volume Ω 2) q = ∫ x in ↑Ω, S x * W1p.value q x := by rfl

/-- The Lax–Milgram weak solution of the zero-mean Neumann problem in `w1pZeroMeanSubmodule`. -/
def neumannSolution {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hcoercive : IsCoercive (zeroMeanNeumannForm hcoeff hΩ_fin))
    (S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    w1pZeroMeanSubmodule hΩ_fin :=
  hcoercive.solutionOfFunctional (neumannForcing hΩ_fin S)

/-- Definitional unfolding of `TauCeti.PDE.neumannSolution`. -/
theorem neumannSolution_def {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hcoercive : IsCoercive (zeroMeanNeumannForm hcoeff hΩ_fin))
    (S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    neumannSolution hcoeff hΩ_fin hcoercive S =
      hcoercive.solutionOfFunctional (neumannForcing hΩ_fin S) := by rfl

/-- The constructed `TauCeti.PDE.neumannSolution` satisfies `IsWeakZeroMeanNeumannSolution`. -/
theorem isWeakZeroMeanNeumannSolution_neumannSolution
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hcoercive : IsCoercive (zeroMeanNeumannForm hcoeff hΩ_fin))
    (S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsWeakZeroMeanNeumannSolution a S (neumannSolution hcoeff hΩ_fin hcoercive S) := fun q hq ↦ by
  have h := hcoercive.apply_solutionOfFunctional_eq (neumannForcing hΩ_fin S) ⟨q, hq⟩
  simpa only [neumannSolution_def, zeroMeanNeumannForm_apply, neumannForcing_apply] using h

/-- Uniqueness characterization of `TauCeti.PDE.neumannSolution`. -/
theorem eq_neumannSolution {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hcoercive : IsCoercive (zeroMeanNeumannForm hcoeff hΩ_fin))
    {S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {p : w1pZeroMeanSubmodule hΩ_fin} (hp : IsWeakZeroMeanNeumannSolution a S p) :
    p = neumannSolution hcoeff hΩ_fin hcoercive S := by
  rw [neumannSolution_def]
  refine hcoercive.eq_solutionOfFunctional fun q ↦ ?_
  rw [zeroMeanNeumannForm_apply, neumannForcing_apply]; exact hp q.1 q.2

/-- **Existence and uniqueness for the weak zero-mean Neumann problem.** -/
theorem existsUnique_isWeakZeroMeanNeumannSolution
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hcoercive : IsCoercive (zeroMeanNeumannForm hcoeff hΩ_fin))
    (S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! p : w1pZeroMeanSubmodule hΩ_fin, IsWeakZeroMeanNeumannSolution a S p :=
  ⟨neumannSolution hcoeff hΩ_fin hcoercive S,
    isWeakZeroMeanNeumannSolution_neumannSolution hcoeff hΩ_fin hcoercive S,
    fun _ hp ↦ eq_neumannSolution hcoeff hΩ_fin hcoercive hp⟩

/-- **A priori stability estimate** `‖p‖_{H¹(Ω)} ≤ ‖S‖_{L²(Ω)} / C` under coercivity `C > 0`. -/
theorem norm_neumannSolution_le {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hcoercive : IsCoercive (zeroMeanNeumannForm hcoeff hΩ_fin))
    {C : ℝ} (hC : 0 < C)
    (hlower : ∀ q : w1pZeroMeanSubmodule hΩ_fin,
      C * ‖q‖ ^ 2 ≤ zeroMeanNeumannForm hcoeff hΩ_fin q q)
    (S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖neumannSolution hcoeff hΩ_fin hcoercive S‖ ≤ ‖S‖ / C := by
  rw [neumannSolution_def]
  exact (hcoercive.norm_solutionOfFunctional_le hC hlower (neumannForcing hΩ_fin S)).trans
    (div_le_div_of_nonneg_right (norm_neumannForcing_le hΩ_fin S) hC.le)
end WeakFormulation
/-! ### 4. Full `H¹(Ω)` compatibility (`∫_Ω S = 0`) and constant-shift sharpness -/
section FullH1Compatibility

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma energyFormH1_zero_zero_eq_shift
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hΩ_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u v : W1p volume Ω 2) :
    energyFormH1 a 0 0 (w1pZeroMeanShiftL hΩ_fin hΩ_pos u : W1p volume Ω 2)
        (w1pZeroMeanShiftL hΩ_fin hΩ_pos v : W1p volume Ω 2) = energyFormH1 a 0 0 u v := by
  rw [energyFormH1_zero_zero_eq_setIntegral, energyFormH1_zero_zero_eq_setIntegral,
    gradient_w1pZeroMeanShiftL, gradient_w1pZeroMeanShiftL]

private lemma energyFormH1_zero_zero_const_right
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (p : W1p volume Ω 2) (c : ℝ) : energyFormH1 a 0 0 p (W1p.const c) = 0 := by
  rw [energyFormH1_zero_zero_eq_setIntegral, W1p.gradient_const]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx; rw [hx]; simp

private lemma setIntegral_mul_const_one
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∫ x in ↑Ω, S x * W1p.value (W1p.const 1 : W1p volume Ω 2) x = ∫ x in ↑Ω, S x := by
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ)]
    with x hx; rw [W1p.value_const, hx, Function.const_apply, mul_one]

/-- **Full $H^1(\Omega)$ solvability compatibility**: on a finite-measure nonempty open set `Ω`,
`p ∈ W^{1,2}(Ω)` solves the full-space weak Neumann equation if and only if `∫_Ω S = 0` and
`w1pZeroMeanShiftL ... p` is a weak zero-mean Neumann solution. -/
theorem forall_w1p_energyFormH1_eq_iff_zeroMean_and_integral_eq_zero
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (p : W1p volume Ω 2) :
    (∀ v : W1p volume Ω 2, energyFormH1 a 0 0 p v = ∫ x in ↑Ω, S x * W1p.value v x) ↔
      (∫ x in ↑Ω, S x = 0) ∧
        IsWeakZeroMeanNeumannSolution a S
          (w1pZeroMeanShiftL hΩ_fin
            (ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_fin.ne) p) := by
  have hΩ_pos := measureReal_opens_pos hΩ_fin hΩ_ne
  let _ := isFiniteMeasure_opens hΩ_fin
  constructor
  · intro hv; refine ⟨?_, fun q hq ↦ ?_⟩
    · have h1 := hv (W1p.const 1)
      rw [energyFormH1_zero_zero_const_right a p 1, setIntegral_mul_const_one S] at h1
      exact h1.symm
    · calc energyFormH1 a 0 0 (w1pZeroMeanShiftL hΩ_fin hΩ_pos p : W1p volume Ω 2) q
          = energyFormH1 a 0 0 (w1pZeroMeanShiftL hΩ_fin hΩ_pos p : W1p volume Ω 2)
              (w1pZeroMeanShiftL hΩ_fin hΩ_pos q : W1p volume Ω 2) := by
            congr 1; exact (w1pZeroMeanShiftL_of_mem hΩ_fin hΩ_pos hq).symm
        _ = energyFormH1 a 0 0 p q := energyFormH1_zero_zero_eq_shift a hΩ_fin hΩ_pos p q
        _ = ∫ x in ↑Ω, S x * W1p.value q x := hv q
  · rintro ⟨hS, hp⟩ v
    let q := w1pZeroMeanShiftL hΩ_fin hΩ_pos v
    set c : ℝ := ⨍ y in ↑Ω, W1p.value v y
    have hval : (fun x ↦ S x * W1p.value v x) =ᵐ[volume.restrict ↑Ω]
        fun x ↦ S x * W1p.value (q : W1p volume Ω 2) x + c * S x := by
      filter_upwards [value_w1pZeroMeanShiftL_ae hΩ_fin hΩ_pos v] with x hx; rw [hx]; ring
    have hint1 : Integrable (fun x ↦ S x * W1p.value (q : W1p volume Ω 2) x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      (Lp.memLp S).integrable_mul (Lp.memLp (W1p.value (q : W1p volume Ω 2)))
    have hint2 : Integrable (fun x ↦ c * S x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      ((Lp.memLp S).integrable one_le_two).const_mul c
    calc energyFormH1 a 0 0 p v
        = energyFormH1 a 0 0 (w1pZeroMeanShiftL hΩ_fin hΩ_pos p : W1p volume Ω 2)
            (q : W1p volume Ω 2) := (energyFormH1_zero_zero_eq_shift a hΩ_fin hΩ_pos p v).symm
      _ = ∫ x in ↑Ω, S x * W1p.value (q : W1p volume Ω 2) x := hp q.1 q.2
      _ = ∫ x in ↑Ω, (S x * W1p.value (q : W1p volume Ω 2) x + c * S x) := by
          rw [integral_add hint1 hint2, integral_const_mul, hS, mul_zero, add_zero]
      _ = ∫ x in ↑Ω, S x * W1p.value v x := integral_congr_ae hval.symm

/-- **Incompatible forcing obstruction**: if `∫_Ω S ≠ 0`, no full `W^{1,2}(Ω)` weak Neumann
solution can exist. -/
theorem not_exists_full_h1_neumann_of_integral_ne_zero
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hS : ∫ x in ↑Ω, S x ≠ 0) :
    ¬ ∃ p : W1p volume Ω 2, ∀ v : W1p volume Ω 2,
      energyFormH1 a 0 0 p v = ∫ x in ↑Ω, S x * W1p.value v x := by
  rintro ⟨p, hp⟩; let _ := isFiniteMeasure_opens hΩ_fin; have h1 := hp (W1p.const 1)
  rw [energyFormH1_zero_zero_const_right a p 1, setIntegral_mul_const_one S] at h1
  exact hS h1.symm

/-- **Constant-shift non-uniqueness on full `H¹(Ω)`**: on any nonempty finite-measure domain `Ω`,
for any compatible forcing `S` (`∫_Ω S = 0`) and coercive zero-mean form, distinct full `W^{1,2}`
solutions exist differing by constants. -/
theorem exists_not_unique_full_h1_neumann
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hcoercive : IsCoercive (zeroMeanNeumannForm hcoeff hΩ_fin))
    {S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hS : ∫ x in ↑Ω, S x = 0) :
    ∃ p₁ p₂ : W1p volume Ω 2, p₁ ≠ p₂ ∧
      (∀ v : W1p volume Ω 2, energyFormH1 a 0 0 p₁ v = ∫ x in ↑Ω, S x * W1p.value v x) ∧
      (∀ v : W1p volume Ω 2, energyFormH1 a 0 0 p₂ v = ∫ x in ↑Ω, S x * W1p.value v x) := by
  have hΩ_pos := measureReal_opens_pos hΩ_fin hΩ_ne; let _ := isFiniteMeasure_opens hΩ_fin
  let p₀ := neumannSolution hcoeff hΩ_fin hcoercive S
  let p₁ : W1p volume Ω 2 := (p₀ : W1p volume Ω 2); let p₂ : W1p volume Ω 2 := p₁ + W1p.const 1
  have hp₁_sol : ∀ v : W1p volume Ω 2,
      energyFormH1 a 0 0 p₁ v = ∫ x in ↑Ω, S x * W1p.value v x := by
    refine (forall_w1p_energyFormH1_eq_iff_zeroMean_and_integral_eq_zero hΩ_fin hΩ_ne a S p₁).2
      ⟨hS, ?_⟩
    rw [Subtype.ext (w1pZeroMeanShiftL_of_mem hΩ_fin hΩ_pos p₀.2)]
    exact isWeakZeroMeanNeumannSolution_neumannSolution hcoeff hΩ_fin hcoercive S
  have hp₂_sol : ∀ v : W1p volume Ω 2,
      energyFormH1 a 0 0 p₂ v = ∫ x in ↑Ω, S x * W1p.value v x := fun v ↦ by
    dsimp only [p₂]; rw [energyFormH1_add_const_left, hp₁_sol v]
  refine ⟨p₁, p₂, fun heq ↦ ?_, hp₁_sol, hp₂_sol⟩
  have hconst_zero : (W1p.const 1 : W1p volume Ω 2) = 0 := by
    dsimp only [p₂] at heq; exact add_left_cancel (heq.symm.trans (add_zero p₁).symm)
  have hint_one : ∫ x in ↑Ω, W1p.value (W1p.const 1 : W1p volume Ω 2) x =
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [integral_congr_ae (by
      filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (1 : ℝ)] with x hx
      rw [W1p.value_const, hx, Function.const_apply]), setIntegral_const, smul_eq_mul, mul_one]
  have hint_zero : ∫ x in ↑Ω, W1p.value (W1p.const 1 : W1p volume Ω 2) x = 0 := by
    rw [hconst_zero, ← W1p.valueL_apply, map_zero,
      integral_congr_ae (Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))]
    simp
  linarith
end FullH1Compatibility
/-! ### 5. Galerkin discretization, Céa optimality, Ritz energy, and Danskin sensitivity -/
section GalerkinAndDanskin
section GalerkinNeumann
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- Isometric inclusion `Qₕ →L[ℝ] w1pZeroMeanSubmodule hΩ_fin` of a subspace `Qₕ ≤ W^{1,2}(Ω)`
satisfying `Qₕ ≤ w1pZeroMeanSubmodule hΩ_fin`. -/
def w1pZeroMeanInclusionL {hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤}
    (Qₕ : Submodule ℝ (W1p volume Ω 2)) (hQₕ : Qₕ ≤ w1pZeroMeanSubmodule hΩ_fin) :
    Qₕ →L[ℝ] w1pZeroMeanSubmodule hΩ_fin :=
  (Submodule.inclusion hQₕ).mkContinuous 1 fun q ↦ by
    change ‖(⟨q.1, hQₕ q.2⟩ : w1pZeroMeanSubmodule hΩ_fin)‖ ≤ 1 * ‖q‖
    rw [one_mul, ← Submodule.norm_coe]; exact le_rfl

@[simp]
theorem coe_w1pZeroMeanInclusionL {hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤}
    (Qₕ : Submodule ℝ (W1p volume Ω 2)) (hQₕ : Qₕ ≤ w1pZeroMeanSubmodule hΩ_fin) (q : Qₕ) :
    ((w1pZeroMeanInclusionL Qₕ hQₕ q : w1pZeroMeanSubmodule hΩ_fin) : W1p volume Ω 2) = q := by rfl

/-- `TauCeti.PDE.w1pZeroMeanInclusionL` preserves the `W^{1,2}` graph norm. -/
theorem norm_w1pZeroMeanInclusionL_apply
    {hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤}
    (Qₕ : Submodule ℝ (W1p volume Ω 2)) (hQₕ : Qₕ ≤ w1pZeroMeanSubmodule hΩ_fin) (q : Qₕ) :
    ‖w1pZeroMeanInclusionL Qₕ hQₕ q‖ = ‖q‖ := by
  rw [← Submodule.norm_coe, coe_w1pZeroMeanInclusionL, Submodule.norm_coe]

variable {Vₕ : Type*} [NormedAddCommGroup Vₕ] [InnerProductSpace ℝ Vₕ]
/-- Restricting `zeroMeanNeumannForm` along any norm-preserving continuous linear map
`ιₕ : Vₕ →L[ℝ] w1pZeroMeanSubmodule hΩ_fin` preserves coercivity. -/
theorem isCoercive_zeroMeanNeumannForm_comp_inclusion
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hcoercive : IsCoercive (zeroMeanNeumannForm hcoeff hΩ_fin))
    (ιₕ : Vₕ →L[ℝ] w1pZeroMeanSubmodule hΩ_fin) (hιₕ : ∀ v : Vₕ, ‖ιₕ v‖ = ‖v‖) :
    IsCoercive ((zeroMeanNeumannForm hcoeff hΩ_fin).bilinearComp ιₕ ιₕ) := by
  obtain ⟨α, hα, hcoer⟩ := hcoercive
  refine ⟨α, hα, fun v ↦ ?_⟩
  simpa only [ContinuousLinearMap.bilinearComp_apply, hιₕ v] using hcoer (ιₕ v)

variable [CompleteSpace Vₕ]
/-- The discrete Galerkin solution of the zero-mean Neumann problem on a complete Hilbert trial
space `Vₕ` isometrically embedded into `w1pZeroMeanSubmodule hΩ_fin` via `ιₕ`. -/
def neumannGalerkinSolution
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hcoercive : IsCoercive (zeroMeanNeumannForm hcoeff hΩ_fin))
    (ιₕ : Vₕ →L[ℝ] w1pZeroMeanSubmodule hΩ_fin) (hιₕ : ∀ v : Vₕ, ‖ιₕ v‖ = ‖v‖)
    (S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : Vₕ :=
  (isCoercive_zeroMeanNeumannForm_comp_inclusion hcoeff hΩ_fin hcoercive ιₕ
    hιₕ).solutionOfFunctional
    ((neumannForcing hΩ_fin S).comp ιₕ)

/-- Definitional unfolding of `TauCeti.PDE.neumannGalerkinSolution`. -/
theorem neumannGalerkinSolution_def
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hcoercive : IsCoercive (zeroMeanNeumannForm hcoeff hΩ_fin))
    (ιₕ : Vₕ →L[ℝ] w1pZeroMeanSubmodule hΩ_fin) (hιₕ : ∀ v : Vₕ, ‖ιₕ v‖ = ‖v‖)
    (S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    neumannGalerkinSolution hcoeff hΩ_fin hcoercive ιₕ hιₕ S =
      (isCoercive_zeroMeanNeumannForm_comp_inclusion hcoeff hΩ_fin hcoercive ιₕ
        hιₕ).solutionOfFunctional
        ((neumannForcing hΩ_fin S).comp ιₕ) := by rfl

/-- Discrete variational identity for `TauCeti.PDE.neumannGalerkinSolution`. -/
@[simp]
theorem energyFormH1_neumannGalerkinSolution_eq
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hcoercive : IsCoercive (zeroMeanNeumannForm hcoeff hΩ_fin))
    (ιₕ : Vₕ →L[ℝ] w1pZeroMeanSubmodule hΩ_fin) (hιₕ : ∀ v : Vₕ, ‖ιₕ v‖ = ‖v‖)
    (S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (q : Vₕ) :
    energyFormH1 a 0 0
        ((ιₕ (neumannGalerkinSolution hcoeff hΩ_fin hcoercive ιₕ hιₕ S) :
          w1pZeroMeanSubmodule hΩ_fin) : W1p volume Ω 2)
        ((ιₕ q : w1pZeroMeanSubmodule hΩ_fin) : W1p volume Ω 2) =
      ∫ x in ↑Ω, S x * W1p.value ((ιₕ q : w1pZeroMeanSubmodule hΩ_fin) : W1p volume Ω 2) x := by
  have hvar := (isCoercive_zeroMeanNeumannForm_comp_inclusion hcoeff hΩ_fin hcoercive ιₕ
    hιₕ).apply_solutionOfFunctional_eq ((neumannForcing hΩ_fin S).comp ιₕ) q
  simpa only [neumannGalerkinSolution_def, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, zeroMeanNeumannForm_apply, neumannForcing_apply] using hvar

/-- **Existence and uniqueness of the discrete zero-mean Neumann Galerkin solution** in `Vₕ`. -/
theorem existsUnique_neumannGalerkinSolution
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hcoercive : IsCoercive (zeroMeanNeumannForm hcoeff hΩ_fin))
    (ιₕ : Vₕ →L[ℝ] w1pZeroMeanSubmodule hΩ_fin) (hιₕ : ∀ v : Vₕ, ‖ιₕ v‖ = ‖v‖)
    (S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! pₕ : Vₕ, ∀ q : Vₕ,
      energyFormH1 a 0 0 ((ιₕ pₕ : w1pZeroMeanSubmodule hΩ_fin) : W1p volume Ω 2)
          ((ιₕ q : w1pZeroMeanSubmodule hΩ_fin) : W1p volume Ω 2) =
        ∫ x in ↑Ω, S x * W1p.value ((ιₕ q : w1pZeroMeanSubmodule hΩ_fin) : W1p volume Ω 2) x := by
  refine ⟨neumannGalerkinSolution hcoeff hΩ_fin hcoercive ιₕ hιₕ S,
    energyFormH1_neumannGalerkinSolution_eq hcoeff hΩ_fin hcoercive ιₕ hιₕ S, fun v hveq ↦ ?_⟩
  rw [neumannGalerkinSolution_def]
  refine (isCoercive_zeroMeanNeumannForm_comp_inclusion hcoeff hΩ_fin hcoercive ιₕ
    hιₕ).eq_solutionOfFunctional fun q ↦ ?_
  simpa only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
    zeroMeanNeumannForm_apply, neumannForcing_apply] using hveq q

/-- **Discrete Galerkin stability bound** `‖pₕ‖ ≤ ‖S‖ / C` under coercivity constant `C > 0`. -/
theorem norm_neumannGalerkinSolution_le
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hcoercive : IsCoercive (zeroMeanNeumannForm hcoeff hΩ_fin))
    (ιₕ : Vₕ →L[ℝ] w1pZeroMeanSubmodule hΩ_fin) (hιₕ : ∀ v : Vₕ, ‖ιₕ v‖ = ‖v‖)
    {C : ℝ} (hC : 0 < C)
    (hlower : ∀ q : w1pZeroMeanSubmodule hΩ_fin,
      C * ‖q‖ ^ 2 ≤ zeroMeanNeumannForm hcoeff hΩ_fin q q)
    (S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖neumannGalerkinSolution hcoeff hΩ_fin hcoercive ιₕ hιₕ S‖ ≤ ‖S‖ / C := by
  rw [neumannGalerkinSolution_def]
  have hnorm_ι : ‖ιₕ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [hιₕ v, one_mul]
  refine ((isCoercive_zeroMeanNeumannForm_comp_inclusion hcoeff hΩ_fin hcoercive ιₕ
    hιₕ).norm_solutionOfFunctional_le hC
    (fun q ↦ by simpa only [ContinuousLinearMap.bilinearComp_apply, hιₕ q] using hlower (ιₕ q))
    ((neumannForcing hΩ_fin S).comp ιₕ)).trans (div_le_div_of_nonneg_right ?_ hC.le)
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (ContinuousLinearMap.opNorm_nonneg _) hnorm_ι)).trans
    (norm_neumannForcing_le hΩ_fin S)
end GalerkinNeumann
section GalerkinAbstract
variable {W Vₕ : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
  [SeminormedAddCommGroup Vₕ] [NormedSpace ℝ Vₕ]

private lemma norm_sub_le_sqrt_of_bilinear_orthog (B : W →L[ℝ] W →L[ℝ] ℝ) (ℓ : StrongDual ℝ W)
    (ιₕ : Vₕ →L[ℝ] W) (hcoer : ∀ w : W, 0 ≤ B w w) (hsymm : ∀ x y : W, B x y = B y x)
    {C : ℝ} (hC : 0 < C) (hlower : ∀ w : W, C * ‖w‖ ^ 2 ≤ B w w)
    {p : W} (hp : ∀ v : Vₕ, B p (ιₕ v) = ℓ (ιₕ v))
    {uₕ : Vₕ} (huₕ : ∀ v : Vₕ, B (ιₕ uₕ) (ιₕ v) = ℓ (ιₕ v)) (q : Vₕ) :
    ‖p - ιₕ uₕ‖ ≤ Real.sqrt (‖B‖ / C) * ‖p - ιₕ q‖ := by
  have hez : B (p - ιₕ uₕ) (ιₕ (uₕ - q)) = 0 := by
    rw [map_sub, sub_apply, hp (uₕ - q), huₕ (uₕ - q), sub_self]
  have hez2 : B (ιₕ (uₕ - q)) (p - ιₕ uₕ) = 0 := (hsymm _ _).trans hez
  have hdec : p - ιₕ q = (p - ιₕ uₕ) + ιₕ (uₕ - q) := by
    rw [ιₕ.map_sub uₕ q]; exact (sub_add_sub_cancel p (ιₕ uₕ) (ιₕ q)).symm
  have hpyth : B (p - ιₕ q) (p - ιₕ q) =
      B (p - ιₕ uₕ) (p - ιₕ uₕ) + B (ιₕ (uₕ - q)) (ιₕ (uₕ - q)) := by
    rw [hdec, B.map_add, add_apply, map_add, map_add, hez, hez2]; ring
  have hchain : C * ‖p - ιₕ uₕ‖ ^ 2 ≤ ‖B‖ * ‖p - ιₕ q‖ ^ 2 := calc
    C * ‖p - ιₕ uₕ‖ ^ 2 ≤ B (p - ιₕ uₕ) (p - ιₕ uₕ) := hlower _
    _ ≤ B (p - ιₕ q) (p - ιₕ q) := by linarith [hpyth, hcoer (ιₕ (uₕ - q))]
    _ ≤ |B (p - ιₕ q) (p - ιₕ q)| := le_abs_self _
    _ ≤ ‖B‖ * ‖p - ιₕ q‖ * ‖p - ιₕ q‖ := by
      simpa only [Real.norm_eq_abs] using B.le_opNorm₂ (p - ιₕ q) (p - ιₕ q)
    _ = ‖B‖ * ‖p - ιₕ q‖ ^ 2 := by ring
  have hdiv : ‖p - ιₕ uₕ‖ ^ 2 ≤ (‖B‖ / C) * ‖p - ιₕ q‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hC]; linarith
  have hrhs : 0 ≤ Real.sqrt (‖B‖ / C) * ‖p - ιₕ q‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  rwa [← sq_le_sq₀ (norm_nonneg _) hrhs, mul_pow,
    Real.sq_sqrt (div_nonneg (norm_nonneg B) hC.le)]

private lemma dirichletEnergy_le_of_bilinear_var (B : W →L[ℝ] W →L[ℝ] ℝ) (ℓ : StrongDual ℝ W)
    (ιₕ : Vₕ →L[ℝ] W) (hcoer : ∀ w : W, 0 ≤ B w w) (hsymm : ∀ x y : W, B x y = B y x)
    {uₕ : Vₕ} (huₕ : ∀ v : Vₕ, B (ιₕ uₕ) (ιₕ v) = ℓ (ιₕ v)) (q : Vₕ) :
    B.dirichletEnergy ℓ (ιₕ uₕ) ≤ B.dirichletEnergy ℓ (ιₕ q) := by
  have hvar : B (ιₕ uₕ) (ιₕ (q - uₕ)) = ℓ (ιₕ (q - uₕ)) := huₕ (q - uₕ)
  have hsym : B (ιₕ (q - uₕ)) (ιₕ uₕ) = B (ιₕ uₕ) (ιₕ (q - uₕ)) := hsymm _ _
  have hq_eq : ιₕ q = ιₕ uₕ + ιₕ (q - uₕ) := by
    rw [ιₕ.map_sub q uₕ]; exact (add_sub_cancel (ιₕ uₕ) (ιₕ q)).symm
  rw [ContinuousLinearMap.dirichletEnergy_def, ContinuousLinearMap.dirichletEnergy_def, hq_eq,
    B.map_add, add_apply, map_add, map_add, ℓ.map_add]
  linarith [hcoer (ιₕ (q - uₕ))]
end GalerkinAbstract
section GalerkinNeumannOpt
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Vₕ : Type*} [NormedAddCommGroup Vₕ] [InnerProductSpace ℝ Vₕ] [CompleteSpace Vₕ]

/-- **Symmetric Céa quasi-optimality** for the zero-mean Neumann Galerkin approximation:
`‖p - ιₕ pₕ‖ ≤ √(‖zeroMeanNeumannForm‖ / C) ‖p - ιₕ q‖` for all `q : Vₕ`. -/
theorem norm_sub_neumannGalerkinSolution_le_sqrt
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hcoercive : IsCoercive (zeroMeanNeumannForm hcoeff hΩ_fin))
    (ha_symm : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (a x).IsSymm)
    (ιₕ : Vₕ →L[ℝ] w1pZeroMeanSubmodule hΩ_fin) (hιₕ : ∀ v : Vₕ, ‖ιₕ v‖ = ‖v‖)
    {C : ℝ} (hC : 0 < C)
    (hlower : ∀ q : w1pZeroMeanSubmodule hΩ_fin,
      C * ‖q‖ ^ 2 ≤ zeroMeanNeumannForm hcoeff hΩ_fin q q)
    (S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (q : Vₕ) :
    ‖neumannSolution hcoeff hΩ_fin hcoercive S -
        ιₕ (neumannGalerkinSolution hcoeff hΩ_fin hcoercive ιₕ hιₕ S)‖ ≤
      Real.sqrt (‖zeroMeanNeumannForm hcoeff hΩ_fin‖ / C) *
        ‖neumannSolution hcoeff hΩ_fin hcoercive S - ιₕ q‖ :=
  norm_sub_le_sqrt_of_bilinear_orthog (zeroMeanNeumannForm hcoeff hΩ_fin)
    (neumannForcing hΩ_fin S) ιₕ hcoercive.apply_self_nonneg
    (zeroMeanNeumannForm_comm_of_isSymm_ae hcoeff hΩ_fin ha_symm) hC hlower
    (fun v ↦ (zeroMeanNeumannForm_apply hcoeff hΩ_fin _ _).trans
      ((isWeakZeroMeanNeumannSolution_neumannSolution hcoeff hΩ_fin hcoercive S _
        (ιₕ v).2).trans (neumannForcing_apply hΩ_fin S (ιₕ v)).symm))
    (fun v ↦ (zeroMeanNeumannForm_apply hcoeff hΩ_fin _ _).trans
      ((energyFormH1_neumannGalerkinSolution_eq hcoeff hΩ_fin hcoercive ιₕ hιₕ S v).trans
        (neumannForcing_apply hΩ_fin S (ιₕ v)).symm))
    q

/-- **Ritz energy minimization** for the discrete zero-mean Neumann Galerkin solution: for any
almost-everywhere symmetric `a`, `ιₕ pₕ` minimizes the Dirichlet quadratic energy over `ιₕ '' univ`.
-/
theorem neumannDirichletEnergy_galerkin_le
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hcoercive : IsCoercive (zeroMeanNeumannForm hcoeff hΩ_fin))
    (ha_symm : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (a x).IsSymm)
    (ιₕ : Vₕ →L[ℝ] w1pZeroMeanSubmodule hΩ_fin) (hιₕ : ∀ v : Vₕ, ‖ιₕ v‖ = ‖v‖)
    (S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (q : Vₕ) :
    (zeroMeanNeumannForm hcoeff hΩ_fin).dirichletEnergy (neumannForcing hΩ_fin S)
        (ιₕ (neumannGalerkinSolution hcoeff hΩ_fin hcoercive ιₕ hιₕ S)) ≤
      (zeroMeanNeumannForm hcoeff hΩ_fin).dirichletEnergy (neumannForcing hΩ_fin S) (ιₕ q) :=
  dirichletEnergy_le_of_bilinear_var (zeroMeanNeumannForm hcoeff hΩ_fin)
    (neumannForcing hΩ_fin S) ιₕ
    hcoercive.apply_self_nonneg (zeroMeanNeumannForm_comm_of_isSymm_ae hcoeff hΩ_fin ha_symm)
    (fun v ↦ (zeroMeanNeumannForm_apply hcoeff hΩ_fin _ _).trans
      ((energyFormH1_neumannGalerkinSolution_eq hcoeff hΩ_fin hcoercive ιₕ hιₕ S v).trans
        (neumannForcing_apply hΩ_fin S (ιₕ v)).symm))
    q
end GalerkinNeumannOpt
section DanskinAbstract

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private lemma isCoercive_add_smul_of_ball {B₀ : W →L[ℝ] W →L[ℝ] ℝ} (hB₀ : IsCoercive B₀)
    (B₁ : W →L[ℝ] W →L[ℝ] ℝ) :
    ∃ α > 0, (∀ w : W, α * ‖w‖ ^ 2 ≤ B₀ w w) ∧
      ∃ δ > 0, ∀ t : ℝ, |t| < δ → ∀ w : W, (α / 2) * ‖w‖ ^ 2 ≤ (B₀ + t • B₁) w w := by
  obtain ⟨α, hα, hcoer⟩ := hB₀
  refine ⟨α, hα, fun w ↦ by simpa only [sq, mul_assoc] using hcoer w,
    α / (2 * (‖B₁‖ + 1)), div_pos hα (by positivity), fun t ht w ↦ ?_⟩
  have h1 : α * ‖w‖ ^ 2 ≤ B₀ w w := by simpa only [sq, mul_assoc] using hcoer w
  have h2 : |t * B₁ w w| ≤ |t| * ‖B₁‖ * ‖w‖ ^ 2 := by
    rw [abs_mul]
    calc
      |t| * |B₁ w w| ≤ |t| * (‖B₁‖ * ‖w‖ * ‖w‖) := mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using B₁.le_opNorm₂ w w) (abs_nonneg t)
      _ = |t| * ‖B₁‖ * ‖w‖ ^ 2 := by ring
  have ht_mul : |t| * ‖B₁‖ ≤ α / 2 := by
    have hlt : |t| * (‖B₁‖ + 1) < α / 2 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (‖B₁‖ + 1))).1 ht; linarith
    exact (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)).trans hlt.le
  have h3 := mul_le_mul_of_nonneg_right ht_mul (sq_nonneg ‖w‖)
  simp only [add_apply, smul_apply, smul_eq_mul]
  linarith [neg_abs_le (t * B₁ w w)]

variable [CompleteSpace W]

/-- The dual quadratic energy `ℓ (hB.solutionOfFunctional ℓ)` of a coercive bilinear form `B` and
forcing `ℓ`. When `B` is symmetric, this equals `-2 * J(u)` where `J` is the minimum Dirichlet
energy. -/
def coerciveDualEnergy (B : W →L[ℝ] W →L[ℝ] ℝ) (hB : IsCoercive B) (ℓ : StrongDual ℝ W) : ℝ :=
  ℓ (hB.solutionOfFunctional ℓ)

/-- Definitional unfolding of `TauCeti.PDE.coerciveDualEnergy`. -/
theorem coerciveDualEnergy_def (B : W →L[ℝ] W →L[ℝ] ℝ) (hB : IsCoercive B)
    (ℓ : StrongDual ℝ W) : coerciveDualEnergy B hB ℓ = ℓ (hB.solutionOfFunctional ℓ) := by rfl

/-- `TauCeti.PDE.coerciveDualEnergy` is independent of the choice of coercivity witness. -/
theorem coerciveDualEnergy_congr_proof (B : W →L[ℝ] W →L[ℝ] ℝ) (hB₁ hB₂ : IsCoercive B)
    (ℓ : StrongDual ℝ W) : coerciveDualEnergy B hB₁ ℓ = coerciveDualEnergy B hB₂ ℓ := by
  simp only [coerciveDualEnergy_def]

/-- Relation between `TauCeti.PDE.coerciveDualEnergy` and the minimal Dirichlet energy:
`J(u) = -(1 / 2) * coerciveDualEnergy B hB ℓ`. -/
theorem dirichletEnergy_solutionOfFunctional_eq (B : W →L[ℝ] W →L[ℝ] ℝ) (hB : IsCoercive B)
    (ℓ : StrongDual ℝ W) :
    B.dirichletEnergy ℓ (hB.solutionOfFunctional ℓ) = -(1 / 2 : ℝ) * coerciveDualEnergy B hB ℓ := by
  rw [ContinuousLinearMap.dirichletEnergy_def, coerciveDualEnergy_def,
    hB.apply_solutionOfFunctional_eq]; ring

omit [CompleteSpace W] in
/-- **Danskin directional derivative of dual quadratic energy along any solution curve**: if `B₀` is
symmetric and coercive and `u : ℝ → W` solves `(B₀ + t • B₁)(u t) = ℓ` for `t` near `0`, then
`t ↦ ℓ (u t)` is differentiable at `0` with derivative `-B₁ (u 0) (u 0)`. -/
theorem hasDerivAt_coerciveDualEnergy_eventually
    {B₀ : W →L[ℝ] W →L[ℝ] ℝ} (hB₀ : IsCoercive B₀) (hB₀_symm : ∀ x y : W, B₀ x y = B₀ y x)
    (B₁ : W →L[ℝ] W →L[ℝ] ℝ) (ℓ : StrongDual ℝ W) {u : ℝ → W}
    (hu : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ w : W, (B₀ + t • B₁) (u t) w = ℓ w) :
    HasDerivAt (fun t ↦ ℓ (u t)) (-B₁ (u 0) (u 0)) 0 := by
  obtain ⟨α, hα, hcoer, δ, hδ, hball⟩ := isCoercive_add_smul_of_ball hB₀ B₁
  have hu0 : ∀ w : W, B₀ (u 0) w = ℓ w := fun w ↦ by
    simpa only [add_apply, smul_apply, zero_smul, zero_mul, add_zero] using hu.self_of_nhds w
  have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < δ :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hδ) fun t ht ↦ by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
  have hbound : ∀ᶠ t in 𝓝 (0 : ℝ), ‖u t‖ ≤ (2 * ‖ℓ‖) / α := by
    filter_upwards [hu, hnhds] with t hut htd
    rcases eq_or_lt_of_le (norm_nonneg (u t)) with h0 | hpos
    · rw [← h0]; positivity
    · have h4 : (α / 2) * ‖u t‖ * ‖u t‖ ≤ ‖ℓ‖ * ‖u t‖ := calc
        (α / 2) * ‖u t‖ * ‖u t‖ = (α / 2) * ‖u t‖ ^ 2 := by ring
        _ ≤ (B₀ + t • B₁) (u t) (u t) := hball t htd (u t)
        _ = ℓ (u t) := hut (u t)
        _ ≤ ‖ℓ‖ * ‖u t‖ :=
          (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using ℓ.le_opNorm (u t))
      rw [le_div_iff₀ hα]; linarith [le_of_mul_le_mul_right h4 hpos]
  have hu_cont : Tendsto u (𝓝 (0 : ℝ)) (𝓝 (u 0)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle : ∀ᶠ t in 𝓝 (0 : ℝ), ‖u t - u 0‖ ≤ (2 * ‖B₁‖ * ‖ℓ‖ / α ^ 2) * |t| := by
      filter_upwards [hu, hbound] with t hut hbd
      have hdiff : B₀ (u t - u 0) (u t - u 0) = -t * B₁ (u t) (u t - u 0) := by
        have h1 := hut (u t - u 0); have h2 := hu0 (u t - u 0)
        simp only [add_apply, smul_apply, smul_eq_mul] at h1
        rw [map_sub B₀ (u t) (u 0), sub_apply]; linarith
      have hB₁_bd : |B₁ (u t) (u t - u 0)| ≤ ‖B₁‖ * ‖u t‖ * ‖u t - u 0‖ :=
        (Real.norm_eq_abs _).symm.trans_le (B₁.le_opNorm₂ (u t) (u t - u 0))
      have h_est : α * ‖u t - u 0‖ * ‖u t - u 0‖ ≤
          |t| * ‖B₁‖ * (2 * ‖ℓ‖ / α) * ‖u t - u 0‖ := calc
        α * ‖u t - u 0‖ * ‖u t - u 0‖ = α * ‖u t - u 0‖ ^ 2 := by ring
        _ ≤ B₀ (u t - u 0) (u t - u 0) := hcoer (u t - u 0)
        _ = -t * B₁ (u t) (u t - u 0) := hdiff
        _ ≤ |(-t) * B₁ (u t) (u t - u 0)| := le_abs_self _
        _ = |t| * |B₁ (u t) (u t - u 0)| := by rw [abs_mul, abs_neg]
        _ ≤ |t| * (‖B₁‖ * ‖u t‖ * ‖u t - u 0‖) := mul_le_mul_of_nonneg_left hB₁_bd (abs_nonneg t)
        _ ≤ |t| * (‖B₁‖ * (2 * ‖ℓ‖ / α) * ‖u t - u 0‖) := by gcongr
        _ = |t| * ‖B₁‖ * (2 * ‖ℓ‖ / α) * ‖u t - u 0‖ := by ring
      rcases eq_or_lt_of_le (norm_nonneg (u t - u 0)) with h0 | hpos
      · rw [← h0]; positivity
      · exact ((le_div_iff₀' hα).2 (le_of_mul_le_mul_right h_est hpos)).trans_eq (by ring)
    have hcont : Continuous (fun t : ℝ ↦ (2 * ‖B₁‖ * ‖ℓ‖ / α ^ 2) * |t|) :=
      continuous_const.mul continuous_abs
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hle
      (by simpa using hcont.tendsto 0)
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope : ∀ᶠ t in 𝓝[≠] (0 : ℝ), slope (fun s ↦ ℓ (u s)) 0 t = -B₁ (u t) (u 0) := by
    filter_upwards [hu.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hut ht0
    have ha := hut (u 0); have hb := hu0 (u t)
    simp only [add_apply, smul_apply, smul_eq_mul] at ha
    have hdiff : ℓ (u t) - ℓ (u 0) = -t * B₁ (u t) (u 0) := by
      rw [← ha, ← hb, hB₀_symm (u 0) (u t)]; ring
    rw [slope_def_field, sub_zero, hdiff, neg_mul, neg_div, mul_div_cancel_left₀ _ ht0]
  exact (((B₁.flip (u 0)).continuous.neg.tendsto (u 0)).comp
    (hu_cont.mono_left nhdsWithin_le_nhds)).congr' (hslope.mono fun _ h ↦ h.symm)

/-- **Unconditional perturbative coercivity and Danskin derivative**: for symmetric coercive `B₀`,
`B₀ + t • B₁` remains coercive on `|t| < δ` (`δ > 0`) and `t ↦ coerciveDualEnergy (B₀ + t • B₁) _ ℓ`
is differentiable at `0` with derivative `-B₁ (u₀) (u₀)`. -/
theorem exists_pos_coercive_add_smul_and_hasDerivAt
    {B₀ : W →L[ℝ] W →L[ℝ] ℝ} (hB₀ : IsCoercive B₀) (hB₀_symm : ∀ x y : W, B₀ x y = B₀ y x)
    (B₁ : W →L[ℝ] W →L[ℝ] ℝ) (ℓ : StrongDual ℝ W) :
    ∃ δ > 0, ∃ u : ℝ → W,
      (∀ t : ℝ, |t| < δ → IsCoercive (B₀ + t • B₁)) ∧
      (∀ t : ℝ, |t| < δ → ∀ w : W, (B₀ + t • B₁) (u t) w = ℓ w) ∧
      (∀ (t : ℝ) (ht : IsCoercive (B₀ + t • B₁)), |t| < δ →
        ℓ (u t) = coerciveDualEnergy (B₀ + t • B₁) ht ℓ) ∧
      u 0 = hB₀.solutionOfFunctional ℓ ∧
      HasDerivAt (fun t ↦ ℓ (u t)) (-B₁ (u 0) (u 0)) 0 := by
  classical
  obtain ⟨α, hα, _, δ, hδ, hball⟩ := isCoercive_add_smul_of_ball hB₀ B₁
  have hcoer : ∀ t : ℝ, |t| < δ → IsCoercive (B₀ + t • B₁) := fun t ht ↦
    ⟨α / 2, half_pos hα, fun w ↦ by simpa only [mul_assoc, ← sq] using hball t ht w⟩
  let u : ℝ → W := fun t ↦ if ht : |t| < δ then (hcoer t ht).solutionOfFunctional ℓ else 0
  have hu_eq : ∀ t : ℝ, ∀ ht : |t| < δ, ∀ w : W, (B₀ + t • B₁) (u t) w = ℓ w := fun t ht w ↦ by
    simp only [u, ht, ↓reduceDIte]; exact (hcoer t ht).apply_solutionOfFunctional_eq ℓ w
  have hu0 : u 0 = hB₀.solutionOfFunctional ℓ := hB₀.eq_solutionOfFunctional fun w ↦ by
    simpa only [add_apply, smul_apply, zero_smul, zero_mul, add_zero] using
      hu_eq 0 (by simpa using hδ) w
  have hu_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ w : W, (B₀ + t • B₁) (u t) w = ℓ w :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hδ) fun t ht w ↦
      hu_eq t (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht) w
  refine ⟨δ, hδ, u, hcoer, hu_eq, fun t htB ht ↦ ?_, hu0,
    hasDerivAt_coerciveDualEnergy_eventually hB₀ hB₀_symm B₁ ℓ hu_nhds⟩
  rw [coerciveDualEnergy_def]; congr 1; exact htB.eq_solutionOfFunctional (hu_eq t ht)
end DanskinAbstract
section DanskinGalerkinAbstract

private lemma exists_galerkin_danskin_abstract (W : Type*) [SeminormedAddCommGroup W]
    [NormedSpace ℝ W] {Vₕ : Type*} [NormedAddCommGroup Vₕ] [InnerProductSpace ℝ Vₕ]
    [CompleteSpace Vₕ] (B₀ B₁ : W →L[ℝ] W →L[ℝ] ℝ) (hB₀_symm : ∀ x y : W, B₀ x y = B₀ y x)
    (ℓ : StrongDual ℝ W) (ιₕ : Vₕ →L[ℝ] W) (hιₕ : ∀ v : Vₕ, ‖ιₕ v‖ = ‖v‖)
    {α : ℝ} (hα : 0 < α) (hcoer : ∀ w : W, α * ‖w‖ * ‖w‖ ≤ B₀ w w) :
    ∃ δ > 0, ∃ pₕ : ℝ → Vₕ,
      (∀ t : ℝ, |t| < δ → ∀ q : Vₕ, B₀ (ιₕ (pₕ t)) (ιₕ q) + t * B₁ (ιₕ (pₕ t)) (ιₕ q) = ℓ (ιₕ q)) ∧
      (∀ q : Vₕ, B₀ (ιₕ (pₕ 0)) (ιₕ q) = ℓ (ιₕ q)) ∧
      HasDerivAt (fun t ↦ ℓ (ιₕ (pₕ t))) (-B₁ (ιₕ (pₕ 0)) (ιₕ (pₕ 0))) 0 := by
  let mkPull (B : W →L[ℝ] W →L[ℝ] ℝ) : Vₕ →L[ℝ] Vₕ →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      { toFun := fun u ↦
          { toFun := fun v ↦ B (ιₕ u) (ιₕ v)
            map_add' := fun v₁ v₂ ↦ by rw [ιₕ.map_add, map_add]
            map_smul' := fun c v ↦ by rw [ιₕ.map_smul, map_smul]; rfl }
        map_add' := fun u₁ u₂ ↦ by ext v; dsimp; rw [ιₕ.map_add, B.map_add, add_apply]
        map_smul' := fun c u ↦ by ext v; dsimp; rw [ιₕ.map_smul, B.map_smul, smul_apply]; rfl }
      ‖B‖ fun u v ↦ by
        simpa only [LinearMap.coe_mk, AddHom.coe_mk, hιₕ u, hιₕ v] using B.le_opNorm₂ (ιₕ u) (ιₕ v)
  have hcoer₀ : IsCoercive (mkPull B₀) := ⟨α, hα, fun v ↦ by
    simpa only [mkPull, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk, hιₕ v]
      using hcoer (ιₕ v)⟩
  obtain ⟨δ, hδ, pₕ, _, hpₕ_eq, _, hpₕ0, hderiv⟩ := exists_pos_coercive_add_smul_and_hasDerivAt
    hcoer₀ (fun x y ↦ hB₀_symm (ιₕ x) (ιₕ y)) (mkPull B₁) (ℓ.comp ιₕ)
  refine ⟨δ, hδ, pₕ, fun t ht q ↦ ?_, fun q ↦ ?_, ?_⟩
  · simpa only [mkPull, add_apply, smul_apply, smul_eq_mul, LinearMap.mkContinuous₂_apply,
      LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.comp_apply] using hpₕ_eq t ht q
  · simpa only [mkPull, hpₕ0, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.comp_apply] using hcoer₀.apply_solutionOfFunctional_eq (ℓ.comp ιₕ) q
  · simpa only [mkPull, ContinuousLinearMap.comp_apply, LinearMap.mkContinuous₂_apply,
      LinearMap.coe_mk, AddHom.coe_mk] using hderiv
end DanskinGalerkinAbstract
section DanskinNeumann

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma memLp_energyIntegrand_add_smul
    {a b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (ha : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤ (volume.restrict ↑Ω))
    (hb : MemLp (fun x ↦ energyIntegrand (b x) 0 0) ⊤ (volume.restrict ↑Ω)) (t : ℝ) :
    MemLp (fun x ↦ energyIntegrand ((a + t • b) x) 0 0) ⊤ (volume.restrict ↑Ω) := by
  let _ : NormedAddCommGroup
      ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ
      ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) := inferInstance
  refine (ha.add (hb.const_smul t)).ae_eq (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, Pi.smul_apply]
  have hadd := energyIntegrand_add (a x) (t • b x) (0 : EuclideanSpace ℝ (Fin d)) 0 0 0
  have hsmul : energyIntegrand (t • b x) (0 : EuclideanSpace ℝ (Fin d)) 0 =
      t • energyIntegrand (b x) 0 0 := by
    simpa only [smul_zero, mul_zero] using
      energyIntegrand_smul (b := (0 : EuclideanSpace ℝ (Fin d))) (c := 0) (b x) t
  simpa only [add_zero] using (hadd.trans (congrArg (energyIntegrand (a x) 0 0 + ·) hsmul)).symm

private lemma energyFormH1_add_smul {a b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (ha : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤ (volume.restrict ↑Ω))
    (hb : MemLp (fun x ↦ energyIntegrand (b x) 0 0) ⊤ (volume.restrict ↑Ω))
    (t : ℝ) (u v : W1p volume Ω 2) :
    energyFormH1 (a + t • b) 0 0 u v = energyFormH1 a 0 0 u v + t * energyFormH1 b 0 0 u v := by
  have hint (m : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
      (hm : MemLp (fun x ↦ energyIntegrand (m x) 0 0) ⊤ (volume.restrict ↑Ω)) :
      Integrable (fun x ↦ matrixBilinearForm (m x) (W1p.gradient v x) (W1p.gradient u x))
        (volume.restrict ↑Ω) := by
    simpa only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply,
      inner_zero_left, zero_mul, add_zero] using integrable_energyIntegrand_jetField hm u v
  rw [energyFormH1_zero_zero_eq_setIntegral, energyFormH1_zero_zero_eq_setIntegral,
    energyFormH1_zero_zero_eq_setIntegral, ← integral_const_mul,
    ← integral_add (hint a ha) ((hint b hb).const_mul t)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    simp [Pi.add_apply, Pi.smul_apply, Matrix.add_mulVec, dotProduct_add,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul])

/-- **Danskin directional sensitivity for zero-mean Neumann problems**: perturbing the principal
coefficient matrix `a ↦ a + t • b` keeps `zeroMeanNeumannForm` coercive for `|t| < δ` and gives
`d/dt|_{t=0} ∫_Ω S p(t) = -∫_Ω ⟨∇p(0), b ∇p(0)⟩`. -/
theorem neumannDualEnergy_hasDerivAt_add_smul
    {a b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (ha_coeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hb_coeff : MemLp (fun x ↦ energyIntegrand (b x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hcoer : IsCoercive (zeroMeanNeumannForm ha_coeff hΩ_fin))
    (ha_symm : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (a x).IsSymm)
    (S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃ δ > 0, ∃ p : ℝ → w1pZeroMeanSubmodule hΩ_fin,
      (∀ t : ℝ, |t| < δ →
        ∃ hcoeff_t : MemLp (fun x ↦ energyIntegrand ((a + t • b) x) 0 0) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
          IsCoercive (zeroMeanNeumannForm hcoeff_t hΩ_fin)) ∧
      (∀ t : ℝ, |t| < δ → IsWeakZeroMeanNeumannSolution (a + t • b) S (p t)) ∧
      p 0 = neumannSolution ha_coeff hΩ_fin hcoer S ∧
      HasDerivAt (fun t ↦ ∫ x in ↑Ω, S x * W1p.value (p t : W1p volume Ω 2) x)
        (-energyFormH1 b 0 0 (p 0 : W1p volume Ω 2) (p 0 : W1p volume Ω 2)) 0 := by
  obtain ⟨δ, hδ, p, hp_coer, hp_eq, _, hp0, hderiv⟩ :=
    exists_pos_coercive_add_smul_and_hasDerivAt hcoer
      (zeroMeanNeumannForm_comm_of_isSymm_ae ha_coeff hΩ_fin ha_symm)
      (zeroMeanNeumannForm hb_coeff hΩ_fin) (neumannForcing hΩ_fin S)
  refine ⟨δ, hδ, p, fun t ht ↦ ?_, fun t ht q hq ↦ ?_, hp0,
    by simpa only [neumannForcing_apply, zeroMeanNeumannForm_apply] using hderiv⟩
  · let hct := memLp_energyIntegrand_add_smul ha_coeff hb_coeff t
    refine ⟨hct, ?_⟩
    have hform : zeroMeanNeumannForm hct hΩ_fin =
        zeroMeanNeumannForm ha_coeff hΩ_fin + t • zeroMeanNeumannForm hb_coeff hΩ_fin := by
      ext u v; simp only [zeroMeanNeumannForm_apply, add_apply, smul_apply, smul_eq_mul]
      exact energyFormH1_add_smul ha_coeff hb_coeff t u v
    rw [hform]; exact hp_coer t ht
  · have heq := hp_eq t ht ⟨q, hq⟩
    simp only [add_apply, smul_apply, smul_eq_mul, zeroMeanNeumannForm_apply,
      neumannForcing_apply] at heq
    rw [energyFormH1_add_smul ha_coeff hb_coeff t]; exact heq

/-- **Danskin directional sensitivity on any closed Galerkin trial space `Vₕ`**: for `a + t • b`
with `a` symmetric and coercive, the discrete Galerkin dual energy has derivative
`-energyFormH1 b 0 0 (ιₕ pₕ(0)) (ιₕ pₕ(0))` at `t = 0`. -/
theorem neumannGalerkinDualEnergy_hasDerivAt_add_smul
    {Vₕ : Type*} [NormedAddCommGroup Vₕ] [InnerProductSpace ℝ Vₕ] [CompleteSpace Vₕ]
    {a b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (ha_coeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hb_coeff : MemLp (fun x ↦ energyIntegrand (b x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hcoer : IsCoercive (zeroMeanNeumannForm ha_coeff hΩ_fin))
    (ha_symm : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (a x).IsSymm)
    (ιₕ : Vₕ →L[ℝ] w1pZeroMeanSubmodule hΩ_fin) (hιₕ : ∀ v : Vₕ, ‖ιₕ v‖ = ‖v‖)
    (S : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃ δ > 0, ∃ pₕ : ℝ → Vₕ,
      (∀ t : ℝ, |t| < δ → ∀ q : Vₕ,
        energyFormH1 (a + t • b) 0 0 (ιₕ (pₕ t)).1 (ιₕ q).1 =
          ∫ x in ↑Ω, S x * W1p.value (ιₕ q).1 x) ∧
      pₕ 0 = neumannGalerkinSolution ha_coeff hΩ_fin hcoer ιₕ hιₕ S ∧
      HasDerivAt (fun t ↦ ∫ x in ↑Ω, S x * W1p.value (ιₕ (pₕ t)).1 x)
        (-energyFormH1 b 0 0 (ιₕ (pₕ 0)).1 (ιₕ (pₕ 0)).1) 0 :=
  Exists.elim hcoer fun _ hαc ↦
    Exists.elim (exists_galerkin_danskin_abstract (w1pZeroMeanSubmodule hΩ_fin)
      (zeroMeanNeumannForm ha_coeff hΩ_fin) (zeroMeanNeumannForm hb_coeff hΩ_fin)
      (zeroMeanNeumannForm_comm_of_isSymm_ae ha_coeff hΩ_fin ha_symm)
      (neumannForcing hΩ_fin S) ιₕ hιₕ
      hαc.1 hαc.2) fun δ hδp ↦
    Exists.elim hδp.2 fun pₕ hpₕ ↦
      ⟨δ, hδp.1, pₕ,
        fun t ht q ↦ (energyFormH1_add_smul ha_coeff hb_coeff t (ιₕ (pₕ t)).1 (ιₕ q).1).trans <|
          ((congrArg₂ (· + ·) (zeroMeanNeumannForm_apply ha_coeff hΩ_fin _ _).symm
            (congrArg (t * ·) (zeroMeanNeumannForm_apply hb_coeff hΩ_fin _ _).symm)).trans
            (hpₕ.1 t ht q)).trans (neumannForcing_apply hΩ_fin S (ιₕ q)),
        (existsUnique_neumannGalerkinSolution ha_coeff hΩ_fin hcoer ιₕ hιₕ S).unique
          (fun q ↦ ((zeroMeanNeumannForm_apply ha_coeff hΩ_fin _ _).symm.trans (hpₕ.2.1 q)).trans
            (neumannForcing_apply hΩ_fin S (ιₕ q)))
          (energyFormH1_neumannGalerkinSolution_eq ha_coeff hΩ_fin hcoer ιₕ hιₕ S),
        (zeroMeanNeumannForm_apply hb_coeff hΩ_fin (ιₕ (pₕ 0)) (ιₕ (pₕ 0)) ▸
          hpₕ.2.2.congr_of_eventuallyEq (Eventually.of_forall fun t ↦
            (neumannForcing_apply hΩ_fin S (ιₕ (pₕ t))).symm))⟩
end DanskinNeumann
end GalerkinAndDanskin
/-! ### 6. Planar unit-ball non-vacuity and sharpness witnesses -/
section PlanarWitnesses
/-- The open unit disk `B(0, 1) ⊂ ℝ²` as a `TopologicalSpace.Opens`. -/
abbrev unitBall2 : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- Definitional unfolding of `TauCeti.PDE.unitBall2`. -/
theorem unitBall2_def :
    unitBall2 = (⟨Metric.ball 0 1, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 2))) := by rfl

/-- Finite Lebesgue volume of the planar open unit disk. -/
theorem unitBall2_vol_lt_top : volume (unitBall2 : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ :=
  measure_ball_lt_top

private lemma unitBall2_nonempty : (unitBall2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨0, Metric.mem_ball_self zero_lt_one⟩

private lemma unitBall2_memLp_one :
    MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) x) 0 0) ⊤
      (volume.restrict (unitBall2 : Set (EuclideanSpace ℝ (Fin 2)))) :=
  memLp_energyIntegrand_of_bounds (ι := Fin 2) (mu := volume) (Omega := unitBall2)
    (b := 0) (c := 0) (beta := 0) (gamma := 0)
    (uniformlyEllipticOn_const_one_one (n := Fin 2)
      (unitBall2 : Set (EuclideanSpace ℝ (Fin 2)))).upper_nonneg
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hx η xi ↦
      (uniformlyEllipticOn_const_one_one (n := Fin 2)
        (unitBall2 : Set (EuclideanSpace ℝ (Fin 2)))).upper_bound hx η xi)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

private lemma exists_nonzero_zeroMean_unitBall2 :
    ∃ q₀ : w1pZeroMeanSubmodule unitBall2_vol_lt_top, (q₀ : W1p volume unitBall2 2) ≠ 0 ∧
      W1p.value (q₀ : W1p volume unitBall2 2) ≠ 0 := by
  let proj0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  obtain ⟨q₀, hval, hgrad⟩ := W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (Omega := unitBall2) (p := 2) Metric.isBounded_ball proj0
  have hneg_pre : (- · : EuclideanSpace ℝ (Fin 2) → _) ⁻¹' Metric.ball 0 1 = Metric.ball 0 1 := by
    ext x; simp [Metric.mem_ball, dist_zero_right]
  have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x)
      (volume.restrict ↑unitBall2) (volume.restrict ↑unitBall2) := by
    simpa only [unitBall2_def, Opens.coe_mk, LinearIsometryEquiv.coe_neg, hneg_pre] using
      (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 2))).measurePreserving
        |>.restrict_preimage
          (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := 1)).measurableSet
  have hint_proj : ∫ x in ↑unitBall2, proj0 x = 0 := by
    have heq := hmp.integral_comp (Homeomorph.neg _).measurableEmbedding proj0
    have hneg : ∫ x in ↑unitBall2, proj0 (-x) = -∫ x in ↑unitBall2, proj0 x := by
      simp only [map_neg, integral_neg]
    linarith
  have hmem : q₀ ∈ w1pZeroMeanSubmodule unitBall2_vol_lt_top := by
    rw [mem_w1pZeroMeanSubmodule_iff, integral_congr_ae hval]; exact hint_proj
  have hne : q₀ ≠ 0 := fun hzero ↦ by
    have hgrad0 : W1p.gradient q₀ = 0 := by rw [hzero, ← W1p.gradientL_apply, map_zero]
    have hae : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2))) =ᵐ[
        volume.restrict ↑unitBall2]
        fun _ ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm proj0 := by
      filter_upwards [hgrad, Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
        (volume.restrict (unitBall2 : Set (EuclideanSpace ℝ (Fin 2))))] with x hx h0
      exact (show W1p.gradient q₀ x = 0 by rw [hgrad0]; exact h0).symm.trans hx
    let _ : NeZero (volume.restrict (unitBall2 : Set (EuclideanSpace ℝ (Fin 2)))) :=
      ⟨fun hμ ↦ (unitBall2.isOpen.measure_pos volume unitBall2_nonempty).ne'
        (by rw [← Measure.restrict_apply_univ, hμ]; rfl)⟩
    obtain ⟨_, hpt⟩ := hae.exists; dsimp only at hpt
    have hval0 : proj0 (EuclideanSpace.single 0 1) = 0 := by
      rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2)), ← hpt,
        inner_zero_left]
    simp [proj0] at hval0
  exact ⟨⟨q₀, hmem⟩, hne, fun h0 ↦ hne <| W1p.ext_value <|
    (show W1p.value q₀ = 0 from h0).trans (by rw [← W1p.valueL_apply, map_zero])⟩

private lemma isCoercive_unitBall2_lip :
    IsCoercive (zeroMeanNeumannForm unitBall2_memLp_one unitBall2_vol_lt_top) := by
  let e_lin : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) :=
    { toFun := fun x ↦ WithLp.toLp 2 (x 0, x 1)
      invFun := fun y ↦ WithLp.toLp 2 ![y.fst, y.snd]
      map_add' := fun _ _ ↦ by apply (WithLp.ofLp_injective 2); ext <;> rfl
      map_smul' := fun _ _ ↦ by apply (WithLp.ofLp_injective 2); ext <;> rfl
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ by apply (WithLp.ofLp_injective 2); ext <;> rfl
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp }
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ) := e_lin.toAffineIsometryEquiv
  have he0 : e 0 = 0 := by apply (WithLp.ofLp_injective 2); ext <;> simp [e, e_lin]
  have he_symm0 : e.symm 0 = 0 := by rw [AffineIsometryEquiv.symm_apply_eq, he0]
  have himg : e '' ↑unitBall2 = Metric.ball 0 1 := by
    ext y; simp only [mem_image, unitBall2_def, Opens.coe_mk, Metric.mem_ball]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, ← he0, e.dist_map]; exact hx,
      fun hy ↦ ⟨e.symm y, by rw [← he_symm0, e.symm.dist_map]; exact hy, e.apply_symm_apply y⟩⟩
  obtain ⟨P, _, hPW⟩ := exists_w1pZeroMeanSubmodule_poincare_of_isLipschitzDomainWith
    Metric.isBounded_ball (convex_ball 0 1).isPreconnected unitBall2_nonempty e
    (himg ▸ isLipschitzDomainWith_ball 0 one_pos one_pos) unitBall2_vol_lt_top
  exact isCoercive_zeroMeanNeumannForm_of_poincare (uniformlyEllipticOn_const_one_one _)
    aestronglyMeasurable_const unitBall2_memLp_one unitBall2_vol_lt_top hPW

private lemma unitBall2_self_forcing_pos (q₀ : W1p volume unitBall2 2)
    (hS : W1p.value q₀ ≠ 0) :
    0 < ∫ x in ↑unitBall2, W1p.value q₀ x * W1p.value q₀ x := by
  rw [(W1p.inner_value_eq_setIntegral q₀ q₀).symm.trans (real_inner_self_eq_norm_sq _)]
  exact sq_pos_of_pos (norm_pos_iff.mpr hS)

/-- **Concrete non-vacuity witness on `B(0, 1) ⊂ ℝ²`**: there exist a nonzero zero-mean forcing
`S₀ ∈ L²(B(0, 1))` (`∫ S₀ = 0`, `S₀ ≠ 0`) and a nonzero weak zero-mean Neumann solution `p₀` for
`-Δp₀ = S₀`. -/
theorem exists_nontrivial_neumannSolution_unitBall2 :
    ∃ (S₀ : Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)))
      (p₀ : w1pZeroMeanSubmodule unitBall2_vol_lt_top),
      S₀ ≠ 0 ∧ (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, S₀ x) = 0 ∧
        (p₀ : W1p volume unitBall2 2) ≠ 0 ∧ IsWeakZeroMeanNeumannSolution (fun _ ↦ 1) S₀ p₀ := by
  obtain ⟨q₀, _, hS₀_ne⟩ := exists_nonzero_zeroMean_unitBall2
  let S₀ := W1p.value (q₀ : W1p volume unitBall2 2)
  have hcoer := isCoercive_unitBall2_lip
  let p₀ := neumannSolution unitBall2_memLp_one unitBall2_vol_lt_top hcoer S₀
  have hp₀_sol := isWeakZeroMeanNeumannSolution_neumannSolution unitBall2_memLp_one
    unitBall2_vol_lt_top hcoer S₀
  refine ⟨S₀, p₀, hS₀_ne, (mem_w1pZeroMeanSubmodule_iff unitBall2_vol_lt_top q₀.1).1 q₀.2,
    fun h0 ↦ ?_, hp₀_sol⟩
  have htest := hp₀_sol q₀.1 q₀.2
  rw [h0, energyFormH1_zero_left] at htest
  linarith [unitBall2_self_forcing_pos q₀.1 hS₀_ne]

/-- **Sharpness witness for the zero-mean compatibility obstruction on `B(0, 1) ⊂ ℝ²`**: the
constant forcing `S₁ ≡ 1` violates `∫ S₁ = 0`, so no full `W^{1,2}` weak Neumann solution exists.
-/
theorem not_exists_full_h1_neumann_const_unitBall2 :
    let _ : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
      isFiniteMeasure_restrict.2 (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin 2)))).ne
    ¬ ∃ p : W1p volume unitBall2 2, ∀ v : W1p volume unitBall2 2,
      energyFormH1 (fun _ ↦ 1) 0 0 p v =
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (Lp.const 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) (1 : ℝ)) x *
            W1p.value v x := by
  let _ : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
    isFiniteMeasure_restrict.2 (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin 2)))).ne
  refine not_exists_full_h1_neumann_of_integral_ne_zero unitBall2_vol_lt_top (fun _ ↦ 1) ?_
  have hint : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (Lp.const 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) (1 : ℝ)) x =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [integral_congr_ae (by
      filter_upwards [Lp.coeFn_const 2
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) (1 : ℝ)] with x hx
      rw [hx, Function.const_apply]), setIntegral_const, smul_eq_mul, mul_one]
  exact hint.trans_ne (measureReal_opens_pos unitBall2_vol_lt_top unitBall2_nonempty).ne'

/-- **Sharpness witness for constant-shift non-uniqueness on `B(0, 1) ⊂ ℝ²`**: for the zero-mean
forcing `S₀`, full `W^{1,2}` solutions exist and fail uniqueness. -/
theorem exists_not_unique_full_h1_neumann_unitBall2 :
    ∃ (S₀ : Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)))
      (p₁ p₂ : W1p volume unitBall2 2), p₁ ≠ p₂ ∧
      (∀ v : W1p volume unitBall2 2, energyFormH1 (fun _ ↦ 1) 0 0 p₁ v =
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, S₀ x * W1p.value v x) ∧
      (∀ v : W1p volume unitBall2 2, energyFormH1 (fun _ ↦ 1) 0 0 p₂ v =
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, S₀ x * W1p.value v x) := by
  obtain ⟨S₀, _, _, hS₀_mean, _, _⟩ := exists_nontrivial_neumannSolution_unitBall2
  obtain ⟨p₁, p₂, hne, h1, h2⟩ := exists_not_unique_full_h1_neumann unitBall2_memLp_one
    unitBall2_vol_lt_top unitBall2_nonempty isCoercive_unitBall2_lip hS₀_mean
  exact ⟨S₀, p₁, p₂, hne, h1, h2⟩

private lemma exists_line_witness_abstract (W : Type*) [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (B : W →L[ℝ] W →L[ℝ] ℝ) (hB_symm : ∀ x y : W, B x y = B y x) (hB_coer : IsCoercive B)
    (ℓ : StrongDual ℝ W) (q₀ : W) (hℓ_pos : 0 < ℓ q₀) :
    ∃ (ιₕ : ℝ →L[ℝ] W) (_ : ∀ c : ℝ, ‖ιₕ c‖ = ‖c‖) (pₕ : ℝ → ℝ) (δ : ℝ),
      0 < δ ∧ ιₕ (pₕ 0) ≠ 0 ∧ HasDerivAt (fun t ↦ ℓ (ιₕ (pₕ t))) (-B (ιₕ (pₕ 0)) (ιₕ (pₕ 0))) 0 ∧
      -B (ιₕ (pₕ 0)) (ιₕ (pₕ 0)) < 0 := by
  have hpos : 0 < ‖q₀‖ := by
    by_contra hle; push Not at hle
    have hz : ‖q₀‖ = 0 := le_antisymm hle (norm_nonneg q₀)
    have hbd := ℓ.le_opNorm q₀
    rw [hz, mul_zero, Real.norm_eq_abs] at hbd
    linarith [le_abs_self (ℓ q₀)]
  let ιₕ : ℝ →L[ℝ] W := (ContinuousLinearMap.id ℝ ℝ).smulRight ((‖q₀‖⁻¹) • q₀)
  have hιₕ : ∀ c : ℝ, ‖ιₕ c‖ = ‖c‖ := fun c ↦ by
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, norm_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', mul_one]
  have hι_q₀ : ιₕ ‖q₀‖ = q₀ := by
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_smul,
      mul_inv_cancel₀ hpos.ne', one_smul]
  rcases hB_coer with ⟨α, hα, hcoer_low⟩
  obtain ⟨δ, hδ, pₕ, _, hp0_var, hderiv⟩ :=
    exists_galerkin_danskin_abstract W B B hB_symm ℓ ιₕ hιₕ hα hcoer_low
  have hp0_ne : ιₕ (pₕ 0) ≠ 0 := fun h0 ↦ by
    have htest := hp0_var ‖q₀‖
    rw [hι_q₀, h0, B.map_zero, zero_apply] at htest; linarith
  have hp0_pos : pₕ 0 ≠ 0 := fun h0 ↦ hp0_ne (by rw [h0, map_zero])
  have hpos_norm : 0 < ‖ιₕ (pₕ 0)‖ := by rw [hιₕ]; exact norm_pos_iff.mpr hp0_pos
  have hneg : -B (ιₕ (pₕ 0)) (ιₕ (pₕ 0)) < 0 := by
    linarith [mul_pos (mul_pos hα hpos_norm) hpos_norm, hcoer_low (ιₕ (pₕ 0))]
  exact ⟨ιₕ, hιₕ, pₕ, δ, hδ, hp0_ne, hderiv, hneg⟩

/-- **Concrete Galerkin and Danskin sensitivity witness on `B(0, 1) ⊂ ℝ²`**: on a 1D isometric
Galerkin line `ιₕ : ℝ →L[ℝ] Q(B(0, 1))`, `pₕ(0)` is nonzero and the dual energy derivative for
`(1 + t) I₂` at `t = 0` is strictly negative. -/
theorem exists_galerkin_and_danskin_witness_unitBall2 :
    ∃ (ιₕ : ℝ →L[ℝ] w1pZeroMeanSubmodule unitBall2_vol_lt_top) (_ : ∀ c : ℝ, ‖ιₕ c‖ = ‖c‖)
      (S₀ : Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)))
      (pₕ : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ (ιₕ (pₕ 0)).1 ≠ 0 ∧
      HasDerivAt
        (fun t ↦ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          S₀ x * W1p.value (ιₕ (pₕ t)).1 x)
        (-energyFormH1 (fun _ ↦ 1) 0 0 (ιₕ (pₕ 0)).1 (ιₕ (pₕ 0)).1) 0 ∧
      -energyFormH1 (fun _ ↦ 1) 0 0 (ιₕ (pₕ 0)).1 (ιₕ (pₕ 0)).1 < 0 :=
  Exists.elim exists_nonzero_zeroMean_unitBall2 fun q₀ hq₀ ↦
    Exists.elim
      (exists_line_witness_abstract (w1pZeroMeanSubmodule unitBall2_vol_lt_top)
        (zeroMeanNeumannForm unitBall2_memLp_one unitBall2_vol_lt_top)
        (zeroMeanNeumannForm_comm_of_isSymm_ae unitBall2_memLp_one unitBall2_vol_lt_top
          (ae_of_all _ fun _ ↦ Matrix.isSymm_one))
        isCoercive_unitBall2_lip
        (neumannForcing unitBall2_vol_lt_top (W1p.value q₀.1)) q₀
        ((neumannForcing_apply unitBall2_vol_lt_top (W1p.value q₀.1) q₀).symm ▸
          unitBall2_self_forcing_pos q₀.1 hq₀.2))
      fun ιₕ hrest ↦ Exists.elim hrest fun hιₕ hrest2 ↦ Exists.elim hrest2 fun pₕ hrest3 ↦
        Exists.elim hrest3 fun δ hprops ↦
          ⟨ιₕ, hιₕ, W1p.value q₀.1, pₕ, δ, hprops.1, fun h0 ↦ hprops.2.1 (Subtype.ext h0),
            zeroMeanNeumannForm_apply unitBall2_memLp_one unitBall2_vol_lt_top
              (ιₕ (pₕ 0)) (ιₕ (pₕ 0)) ▸
              hprops.2.2.1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦
                (neumannForcing_apply unitBall2_vol_lt_top (W1p.value q₀.1) (ιₕ (pₕ t))).symm),
            zeroMeanNeumannForm_apply unitBall2_memLp_one unitBall2_vol_lt_top
              (ιₕ (pₕ 0)) (ιₕ (pₕ 0)) ▸
              hprops.2.2.2⟩
end PlanarWitnesses
end TauCeti.PDE
end
