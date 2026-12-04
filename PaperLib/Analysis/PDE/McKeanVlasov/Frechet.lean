module

public import PaperLib.Analysis.PDE.McKeanVlasov.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Banach-Space Regularity and Analytic Fréchet Derivatives for McKean–Vlasov Maps

This module establishes the Banach-space and Hilbert-space functional-analytic framework for the
1D periodic McKean–Vlasov consistency operator on `AddCircle L` (`L > 0`).

## Main declarations

* **Periodic convolution operators on `L^2` and `C(AddCircle L, ℝ)`**:
  `PaperLib.McKeanVlasov.continuous_periodicConv_lp`, `PaperLib.McKeanVlasov.periodicConvContCLM`,
  `PaperLib.McKeanVlasov.periodicConvContCLM_apply`,
  `PaperLib.McKeanVlasov.norm_periodicConvContCLM_le`,
  `PaperLib.McKeanVlasov.opNorm_periodicConvContCLM_le`, `PaperLib.McKeanVlasov.periodicConvL2CLM`,
  `PaperLib.McKeanVlasov.periodicConvL2CLM_def`, `PaperLib.McKeanVlasov.periodicConvL2CLM_ae_eq`.
* **Smoothness (`ContDiff ℝ ⊤`) of the Gibbs–Boltzmann and consistency operators**:
  `PaperLib.McKeanVlasov.integralCLM`, `PaperLib.McKeanVlasov.integralCLM_apply`,
  `PaperLib.McKeanVlasov.gibbsBoltzmannCont`, `PaperLib.McKeanVlasov.gibbsBoltzmannCont_def`,
  `PaperLib.McKeanVlasov.gibbsBoltzmannCont_apply`,
  `PaperLib.McKeanVlasov.contDiff_gibbsBoltzmannCont`,
  `PaperLib.McKeanVlasov.consistencyContMap`, `PaperLib.McKeanVlasov.consistencyContMap_apply`,
  `PaperLib.McKeanVlasov.consistencyContMap_eq_gibbsBoltzmannCont`,
  `PaperLib.McKeanVlasov.contDiff_consistencyContMap`, `PaperLib.McKeanVlasov.consistencyL2Map`,
  `PaperLib.McKeanVlasov.consistencyL2Map_def`, `PaperLib.McKeanVlasov.consistencyL2Map_ae_eq`,
  `PaperLib.McKeanVlasov.consistencyL2Map_toLp`, `PaperLib.McKeanVlasov.contDiff_consistencyL2Map`.
* **Closed-form analytic Fréchet derivative and tangent-space conservation**:
  `PaperLib.McKeanVlasov.consistencyFDerivContCLM`,
  `PaperLib.McKeanVlasov.consistencyFDerivContCLM_apply`,
  `PaperLib.McKeanVlasov.consistencyFDerivCLM`, `PaperLib.McKeanVlasov.consistencyFDerivCLM_def`,
  `PaperLib.McKeanVlasov.consistencyFDerivCLM_apply`,
  `PaperLib.McKeanVlasov.consistencyFDerivCLM_ae_eq`,
  `PaperLib.McKeanVlasov.hasFDerivAt_consistencyL2Map`,
  `PaperLib.McKeanVlasov.integral_consistencyFDerivCLM_eq_zero`.
* **Homogeneous state, parameter derivative, and cosine spectrum**:
  `PaperLib.McKeanVlasov.homogeneousL2`, `PaperLib.McKeanVlasov.homogeneousL2_def`,
  `PaperLib.McKeanVlasov.homogeneousL2_ae_eq`, `PaperLib.McKeanVlasov.consistencyL2Map_homogeneous`,
  `PaperLib.McKeanVlasov.hasDerivAt_consistencyL2Map_param`, `PaperLib.McKeanVlasov.torusCosModeL2`,
  `PaperLib.McKeanVlasov.torusCosModeL2_def`, `PaperLib.McKeanVlasov.torusCosModeL2_ae_eq`,
  `PaperLib.McKeanVlasov.inner_torusCosModeL2_eq_ite`, `PaperLib.McKeanVlasov.norm_torusCosModeL2`,
  `PaperLib.McKeanVlasov.consistencyFDerivCLM_homogeneous_apply`,
  `PaperLib.McKeanVlasov.consistencyFDerivCLM_homogeneous_torusCosMode`.
* **Spectral and bifurcation-threshold witnesses on `AddCircle π`**:
  `PaperLib.McKeanVlasov.consistencyL2Map_pi_homogeneous`,
  `PaperLib.McKeanVlasov.consistencyFDerivCLM_pi_torusCosMode_one`.

## Source correspondence

Self-contained Banach-space regularity, Fréchet differentiation, and cosine linearization of the
1D periodic McKean–Vlasov consistency operator on `AddCircle L`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory MeasureTheory.Measure Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace PaperLib.McKeanVlasov

/-! ### 1. Periodic Convolution Operators on `L^2` and `C(AddCircle L, ℝ)` -/

section ConvolutionOperators

private lemma integrable_of_continuous {L : ℝ} [Fact (0 < L)] {f : AddCircle L → ℝ}
    (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integrable_of_lp {L : ℝ} [Fact (0 < L)]
    (u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    Integrable (u : AddCircle L → ℝ) :=
  (Lp.memLp u).integrable one_le_two

private lemma periodicConv_ae_congr {L : ℝ} [Fact (0 < L)] {W₁ W₂ u₁ u₂ : AddCircle L → ℝ}
    (hW : W₁ =ᵐ[volume] W₂) (hu : u₁ =ᵐ[volume] u₂) (x : AddCircle L) :
    periodicConv L W₁ u₁ x = periodicConv L W₂ u₂ x := by
  rw [periodicConv_def, periodicConv_def]
  refine integral_congr_ae ?_
  have hW_sub : (fun y : AddCircle L ↦ W₁ (x - y)) =ᵐ[volume] fun y ↦ W₂ (x - y) :=
    (measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hW
  filter_upwards [hW_sub, hu] with y hyW hyu
  rw [hyW, hyu]

private def shiftLeftLp (L : ℝ) [Fact (0 < L)]
    (W : Lp ℝ 2 (volume : Measure (AddCircle L))) (x : AddCircle L) :
    Lp ℝ 2 (volume : Measure (AddCircle L)) :=
  Lp.compMeasurePreserving (fun y ↦ x - y) (measurePreserving_sub_left volume x) W

private lemma inner_shiftLeftLp_eq_periodicConv {L : ℝ} [Fact (0 < L)]
    (W u : Lp ℝ 2 (volume : Measure (AddCircle L))) (x : AddCircle L) :
    ⟪shiftLeftLp L W x, u⟫_ℝ = periodicConv L W u x := by
  rw [MeasureTheory.L2.inner_def, periodicConv_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving W (measurePreserving_sub_left volume x)] with y hy
  simp only [Function.comp_apply, RCLike.inner_apply, conj_trivial] at hy ⊢
  dsimp only [shiftLeftLp]
  rw [hy, mul_comm]

private lemma continuous_shiftLeftLp {L : ℝ} [Fact (0 < L)]
    (W : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    Continuous (shiftLeftLp L W) := by
  let g : C(AddCircle L, C(AddCircle L, AddCircle L)) :=
    (ContinuousMap.mk (fun p : AddCircle L × AddCircle L ↦ p.1 - p.2) continuous_sub).curry
  exact continuous_const.compMeasurePreservingLp g.continuous
    (fun x ↦ measurePreserving_sub_left volume x) (by norm_num)

/-- Continuity of `periodicConv L W u` on `AddCircle L` for `W, u ∈ L²(AddCircle L)`. -/
theorem continuous_periodicConv_lp {L : ℝ} [Fact (0 < L)]
    (W u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    Continuous (periodicConv L W u) := by
  have heq : periodicConv L W u = fun x ↦ ⟪shiftLeftLp L W x, u⟫_ℝ :=
    funext fun x ↦ (inner_shiftLeftLp_eq_periodicConv W u x).symm
  rw [heq]
  exact continuous_inner.comp ((continuous_shiftLeftLp W).prodMk continuous_const)

private lemma abs_periodicConv_lp_le {L : ℝ} [Fact (0 < L)]
    (W u : Lp ℝ 2 (volume : Measure (AddCircle L))) (x : AddCircle L) :
    |periodicConv L W u x| ≤ ‖W‖ * ‖u‖ := by
  rw [← inner_shiftLeftLp_eq_periodicConv]
  calc |⟪shiftLeftLp L W x, u⟫_ℝ|
      ≤ ‖shiftLeftLp L W x‖ * ‖u‖ := abs_real_inner_le_norm _ _
    _ = ‖W‖ * ‖u‖ := by rw [shiftLeftLp, Lp.norm_compMeasurePreserving]

/-- Bounded linear periodic convolution operator `L²(AddCircle L) →L[ℝ] C(AddCircle L, ℝ)`. -/
def periodicConvContCLM (L : ℝ) [Fact (0 < L)]
    (W : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    Lp ℝ 2 (volume : Measure (AddCircle L)) →L[ℝ] C(AddCircle L, ℝ) :=
  let f : Lp ℝ 2 (volume : Measure (AddCircle L)) →ₗ[ℝ] C(AddCircle L, ℝ) :=
    { toFun := fun u ↦ ⟨periodicConv L W u, continuous_periodicConv_lp W u⟩
      map_add' := fun u v ↦ by
        ext x
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply,
          ← inner_shiftLeftLp_eq_periodicConv, inner_add_right]
      map_smul' := fun c u ↦ by
        ext x
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, ← inner_shiftLeftLp_eq_periodicConv, inner_smul_right] }
  { toLinearMap := f
    cont := AddMonoidHomClass.continuous_of_bound f ‖W‖ fun u ↦
      (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ by
        simpa only [f, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk,
          Real.norm_eq_abs] using abs_periodicConv_lp_le W u x }

/-- Pointwise evaluation of `periodicConvContCLM L W u`. -/
@[simp]
theorem periodicConvContCLM_apply (L : ℝ) [Fact (0 < L)]
    (W u : Lp ℝ 2 (volume : Measure (AddCircle L))) (x : AddCircle L) :
    periodicConvContCLM L W u x = periodicConv L W u x :=
  by rfl

/-- Cauchy–Schwarz uniform bound `‖periodicConvContCLM L W u‖ ≤ ‖W‖ * ‖u‖`. -/
theorem norm_periodicConvContCLM_le (L : ℝ) [Fact (0 < L)]
    (W u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    ‖periodicConvContCLM L W u‖ ≤ ‖W‖ * ‖u‖ :=
  (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ by
    simpa only [periodicConvContCLM_apply, Real.norm_eq_abs] using abs_periodicConv_lp_le W u x

/-- Operator norm bound `‖periodicConvContCLM L W‖ ≤ ‖W‖`. -/
theorem opNorm_periodicConvContCLM_le (L : ℝ) [Fact (0 < L)]
    (W : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    ‖periodicConvContCLM L W‖ ≤ ‖W‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg W) (norm_periodicConvContCLM_le L W)

/-- Bounded linear periodic convolution operator `L²(AddCircle L) →L[ℝ] L²(AddCircle L)`. -/
def periodicConvL2CLM (L : ℝ) [Fact (0 < L)]
    (W : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    Lp ℝ 2 (volume : Measure (AddCircle L)) →L[ℝ] Lp ℝ 2 (volume : Measure (AddCircle L)) :=
  (ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ).comp (periodicConvContCLM L W)

/-- Definitional unfolding of `periodicConvL2CLM`. -/
theorem periodicConvL2CLM_def (L : ℝ) [Fact (0 < L)]
    (W : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    periodicConvL2CLM L W =
      (ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ).comp (periodicConvContCLM L W) :=
  by rfl

/-- Almost-everywhere equality between `periodicConvL2CLM L W u` and `periodicConv L W u`. -/
theorem periodicConvL2CLM_ae_eq (L : ℝ) [Fact (0 < L)]
    (W u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    (periodicConvL2CLM L W u : AddCircle L → ℝ) =ᵐ[volume] periodicConv L W u := by
  rw [periodicConvL2CLM_def, ContinuousLinearMap.comp_apply]
  exact ContinuousMap.coeFn_toLp volume (periodicConvContCLM L W u)

end ConvolutionOperators

/-! ### 2. Smoothness (`ContDiff ℝ ⊤`) of the Gibbs–Boltzmann and Consistency Maps -/

section Smoothness

/-- Continuous integration functional `f ↦ ∫ y, f y` on `C(AddCircle L, ℝ)`. -/
def integralCLM (L : ℝ) [Fact (0 < L)] : C(AddCircle L, ℝ) →L[ℝ] ℝ :=
  let f : C(AddCircle L, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ ∫ y : AddCircle L, g y
      map_add' := fun g₁ g₂ ↦ integral_add
        (g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g₁))
        (g₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g₂))
      map_smul' := fun c g ↦ by
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          integral_const_mul] }
  { toLinearMap := f
    cont := AddMonoidHomClass.continuous_of_bound f L fun g ↦ by
      rw [Real.norm_eq_abs]
      calc |f g|
          = ‖∫ y : AddCircle L, g y‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ y : AddCircle L, ‖g y‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : AddCircle L, ‖g‖ := by
            refine integral_mono
              (g.continuous.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace g)).norm
              (integrable_const ‖g‖) fun y ↦ g.norm_coe_le_norm y
        _ = L * ‖g‖ := by
            rw [integral_const, smul_eq_mul, Measure.real_def, AddCircle.measure_univ,
              ENNReal.toReal_ofReal (Fact.out : 0 < L).le] }

/-- Pointwise evaluation of `integralCLM L f`. -/
@[simp]
theorem integralCLM_apply (L : ℝ) [Fact (0 < L)] (f : C(AddCircle L, ℝ)) :
    integralCLM L f = ∫ y : AddCircle L, f y :=
  by rfl

private lemma exp_continuousMap_apply (L : ℝ) [Fact (0 < L)] (g : C(AddCircle L, ℝ))
    (x : AddCircle L) :
    (NormedSpace.exp g : C(AddCircle L, ℝ)) x = Real.exp (g x) := by
  have hmap := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ x)
    (continuous_eval_const x) g
  change (NormedSpace.exp g : C(AddCircle L, ℝ)) x = NormedSpace.exp (g x) at hmap
  rwa [← Real.exp_eq_exp_ℝ] at hmap

private lemma exp_continuousMap_eq_mk (L : ℝ) [Fact (0 < L)] (g : C(AddCircle L, ℝ)) :
    (⟨fun x ↦ Real.exp (g x), Real.continuous_exp.comp g.continuous⟩ : C(AddCircle L, ℝ)) =
      NormedSpace.exp g := by
  ext x
  exact (exp_continuousMap_apply L g x).symm

private lemma contDiff_exp_continuousMap (L : ℝ) [Fact (0 < L)] :
    ContDiff ℝ ⊤ (NormedSpace.exp : C(AddCircle L, ℝ) → C(AddCircle L, ℝ)) := by
  have han : AnalyticOnNhd ℝ (NormedSpace.exp : C(AddCircle L, ℝ) → C(AddCircle L, ℝ)) univ :=
    fun g _ ↦ NormedSpace.exp_analytic g
  exact contDiffOn_univ.mp han.contDiffOn_of_completeSpace

private lemma integral_exp_pos (L : ℝ) [Fact (0 < L)] (g : C(AddCircle L, ℝ)) :
    0 < ∫ y : AddCircle L, Real.exp (g y) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
  have hlow : ∀ y : AddCircle L, Real.exp (-M) ≤ Real.exp (g y) := fun y ↦ by
    refine Real.exp_le_exp.mpr ?_
    have hy : |g y| ≤ M := by simpa only [Real.norm_eq_abs] using hM y (mem_univ y)
    exact (abs_le.mp hy).1
  have hint_exp : Integrable (fun y : AddCircle L ↦ Real.exp (g y)) :=
    integrable_of_continuous (Real.continuous_exp.comp g.continuous)
  have hle : ∫ _ : AddCircle L, Real.exp (-M) ≤ ∫ y : AddCircle L, Real.exp (g y) :=
    integral_mono (integrable_const _) hint_exp hlow
  have hconst_pos : 0 < ∫ _ : AddCircle L, Real.exp (-M) := by
    rw [integral_const, smul_eq_mul, Measure.real_def, AddCircle.measure_univ,
      ENNReal.toReal_ofReal (Fact.out : 0 < L).le]
    exact mul_pos Fact.out (Real.exp_pos (-M))
  exact hconst_pos.trans_le hle

/-- Normalized Gibbs–Boltzmann functional `g ↦ exp(g) / ∫ y, exp(g y)` on `C(AddCircle L, ℝ)`. -/
def gibbsBoltzmannCont (L : ℝ) [Fact (0 < L)] (g : C(AddCircle L, ℝ)) : C(AddCircle L, ℝ) :=
  (∫ y : AddCircle L, Real.exp (g y))⁻¹ •
    ⟨fun x ↦ Real.exp (g x), Real.continuous_exp.comp g.continuous⟩

/-- Definitional unfolding of `gibbsBoltzmannCont`. -/
theorem gibbsBoltzmannCont_def (L : ℝ) [Fact (0 < L)] (g : C(AddCircle L, ℝ)) :
    gibbsBoltzmannCont L g =
      (∫ y : AddCircle L, Real.exp (g y))⁻¹ •
        ⟨fun x ↦ Real.exp (g x), Real.continuous_exp.comp g.continuous⟩ :=
  by rfl

/-- Pointwise evaluation of `gibbsBoltzmannCont L g`. -/
@[simp]
theorem gibbsBoltzmannCont_apply (L : ℝ) [Fact (0 < L)] (g : C(AddCircle L, ℝ))
    (x : AddCircle L) :
    gibbsBoltzmannCont L g x = Real.exp (g x) / ∫ y : AddCircle L, Real.exp (g y) := by
  simp only [gibbsBoltzmannCont, ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul,
    div_eq_inv_mul]

/-- Smoothness (`ContDiff ℝ ⊤`) of `gibbsBoltzmannCont L` on `C(AddCircle L, ℝ)`. -/
theorem contDiff_gibbsBoltzmannCont (L : ℝ) [Fact (0 < L)] :
    ContDiff ℝ ⊤ (gibbsBoltzmannCont L) := by
  have heq : gibbsBoltzmannCont L =
      fun g : C(AddCircle L, ℝ) ↦
        (integralCLM L (NormedSpace.exp g))⁻¹ • NormedSpace.exp g := by
    ext g x
    rw [gibbsBoltzmannCont_apply, ContinuousMap.smul_apply, smul_eq_mul, integralCLM_apply]
    simp_rw [exp_continuousMap_apply]
    rw [div_eq_inv_mul]
  rw [heq]
  have hZ : ContDiff ℝ ⊤ (fun g : C(AddCircle L, ℝ) ↦ integralCLM L (NormedSpace.exp g)) :=
    (integralCLM L).contDiff.comp (contDiff_exp_continuousMap L)
  have hZ_ne : ∀ g : C(AddCircle L, ℝ), integralCLM L (NormedSpace.exp g) ≠ 0 := by
    intro g
    rw [integralCLM_apply]
    simp_rw [exp_continuousMap_apply]
    exact (integral_exp_pos L g).ne'
  exact (hZ.inv hZ_ne).smul (contDiff_exp_continuousMap L)

private lemma periodicConv_lp_cont {L : ℝ} [Fact (0 < L)]
    (W : Lp ℝ 2 (volume : Measure (AddCircle L))) (u : C(AddCircle L, ℝ)) (x : AddCircle L) :
    periodicConv L W u x =
      periodicConvContCLM L W (ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ u) x := by
  rw [periodicConvContCLM_apply]
  exact periodicConv_ae_congr EventuallyEq.rfl (ContinuousMap.coeFn_toLp volume u).symm x

/-- Continuity of `consistencyMap L σ κ W u` for `W ∈ L²(AddCircle L)` and
`u ∈ C(AddCircle L, ℝ)`. -/
theorem continuous_consistencyMap_cont {L : ℝ} [Fact (0 < L)] (σ κ : ℝ)
    (W : Lp ℝ 2 (volume : Measure (AddCircle L))) (u : C(AddCircle L, ℝ)) :
    Continuous (consistencyMap L σ κ W u) := by
  have heq : consistencyMap L σ κ W u =
      fun x ↦ Real.exp (-σ⁻¹ * κ * periodicConv L W u x) / partitionFun L σ κ W u := by
    ext x
    rw [consistencyMap_def]
  rw [heq]
  have hconv : Continuous (periodicConv L W u) := by
    have hfn : periodicConv L W u =
        periodicConvContCLM L W (ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ u) :=
      funext (periodicConv_lp_cont W u)
    rw [hfn]
    exact (periodicConvContCLM L W _).continuous
  exact (Real.continuous_exp.comp (continuous_const.mul hconv)).div_const _

/-- Consistency operator on `ℝ × C(AddCircle L, ℝ)` with kernel `W ∈ L²(AddCircle L)`. -/
def consistencyContMap (L σ : ℝ) [Fact (0 < L)]
    (W : Lp ℝ 2 (volume : Measure (AddCircle L)))
    (p : ℝ × C(AddCircle L, ℝ)) : C(AddCircle L, ℝ) :=
  ⟨consistencyMap L σ p.1 W p.2, continuous_consistencyMap_cont σ p.1 W p.2⟩

/-- Pointwise evaluation of `consistencyContMap L σ W`. -/
@[simp]
theorem consistencyContMap_apply (L σ : ℝ) [Fact (0 < L)]
    (W : Lp ℝ 2 (volume : Measure (AddCircle L))) (κ : ℝ) (u : C(AddCircle L, ℝ))
    (x : AddCircle L) :
    consistencyContMap L σ W (κ, u) x = consistencyMap L σ κ W u x :=
  by rfl

/-- Factorization of `consistencyContMap` through `gibbsBoltzmannCont` and
`periodicConvContCLM`. -/
theorem consistencyContMap_eq_gibbsBoltzmannCont (L σ : ℝ) [Fact (0 < L)]
    (W : Lp ℝ 2 (volume : Measure (AddCircle L))) (κ : ℝ) (u : C(AddCircle L, ℝ)) :
    consistencyContMap L σ W (κ, u) =
      gibbsBoltzmannCont L
        ((-σ⁻¹ * κ) •
          periodicConvContCLM L W (ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ u)) := by
  ext x
  rw [consistencyContMap_apply, consistencyMap_def, partitionFun_def, gibbsBoltzmannCont_apply]
  simp only [ContinuousMap.smul_apply, smul_eq_mul, periodicConvContCLM_apply]
  have hconv : ∀ z : AddCircle L,
      periodicConv L W (ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ u) z =
        periodicConv L W u z :=
    fun z ↦ periodicConv_ae_congr EventuallyEq.rfl (ContinuousMap.coeFn_toLp volume u) z
  simp_rw [hconv]

/-- Joint smoothness (`ContDiff ℝ ⊤`) of `consistencyContMap L σ W` on `ℝ × C(AddCircle L, ℝ)`. -/
theorem contDiff_consistencyContMap (L σ : ℝ) [Fact (0 < L)]
    (W : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    ContDiff ℝ ⊤ (consistencyContMap L σ W) := by
  have heq : consistencyContMap L σ W =
      fun p : ℝ × C(AddCircle L, ℝ) ↦
        gibbsBoltzmannCont L
          ((-σ⁻¹ * p.1) •
            periodicConvContCLM L W
              (ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ p.2)) := by
    ext p x
    exact congr_fun (congr_arg DFunLike.coe
      (consistencyContMap_eq_gibbsBoltzmannCont L σ W p.1 p.2)) x
  rw [heq]
  let convCont : C(AddCircle L, ℝ) →L[ℝ] C(AddCircle L, ℝ) :=
    (periodicConvContCLM L W).comp (ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ)
  have hinner : ContDiff ℝ ⊤
      (fun p : ℝ × C(AddCircle L, ℝ) ↦ (-σ⁻¹ * p.1) • convCont p.2) :=
    (contDiff_const.mul contDiff_fst).smul (convCont.contDiff.comp contDiff_snd)
  exact (contDiff_gibbsBoltzmannCont L).comp hinner

/-- Consistency operator on `ℝ × L²(AddCircle L)` factored through `periodicConvContCLM`. -/
def consistencyL2Map (L σ : ℝ) [Fact (0 < L)]
    (W : Lp ℝ 2 (volume : Measure (AddCircle L)))
    (p : ℝ × Lp ℝ 2 (volume : Measure (AddCircle L))) :
    Lp ℝ 2 (volume : Measure (AddCircle L)) :=
  ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ
    (gibbsBoltzmannCont L ((-σ⁻¹ * p.1) • periodicConvContCLM L W p.2))

/-- Definitional unfolding of `consistencyL2Map`. -/
theorem consistencyL2Map_def (L σ : ℝ) [Fact (0 < L)]
    (W : Lp ℝ 2 (volume : Measure (AddCircle L))) (κ : ℝ)
    (u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    consistencyL2Map L σ W (κ, u) =
      ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ
        (gibbsBoltzmannCont L ((-σ⁻¹ * κ) • periodicConvContCLM L W u)) :=
  by rfl

/-- Almost-everywhere equality between `consistencyL2Map L σ W (κ, u)` and
`consistencyMap L σ κ W u`. -/
theorem consistencyL2Map_ae_eq (L σ : ℝ) [Fact (0 < L)]
    (W : Lp ℝ 2 (volume : Measure (AddCircle L))) (κ : ℝ)
    (u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    (consistencyL2Map L σ W (κ, u) : AddCircle L → ℝ) =ᵐ[volume] consistencyMap L σ κ W u := by
  rw [consistencyL2Map_def]
  refine EventuallyEq.trans (ContinuousMap.coeFn_toLp volume _) (Eventually.of_forall fun x ↦ ?_)
  rw [gibbsBoltzmannCont_apply, consistencyMap_def, partitionFun_def]
  simp only [ContinuousMap.smul_apply, smul_eq_mul, periodicConvContCLM_apply, mul_assoc]

/-- Compatibility of `consistencyL2Map` and `consistencyContMap` on embedded continuous
functions. -/
theorem consistencyL2Map_toLp (L σ : ℝ) [Fact (0 < L)]
    (W : Lp ℝ 2 (volume : Measure (AddCircle L))) (κ : ℝ) (u : C(AddCircle L, ℝ)) :
    consistencyL2Map L σ W (κ, ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ u) =
      ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ (consistencyContMap L σ W (κ, u)) :=
  congrArg (ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ)
    (consistencyContMap_eq_gibbsBoltzmannCont L σ W κ u).symm

/-- Joint smoothness (`ContDiff ℝ ⊤`) of `consistencyL2Map L σ W` on `ℝ × L²(AddCircle L)`. -/
theorem contDiff_consistencyL2Map (L σ : ℝ) [Fact (0 < L)]
    (W : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    ContDiff ℝ ⊤ (consistencyL2Map L σ W) := by
  have hinner : ContDiff ℝ ⊤
      (fun p : ℝ × Lp ℝ 2 (volume : Measure (AddCircle L)) ↦
        (-σ⁻¹ * p.1) • periodicConvContCLM L W p.2) :=
    (contDiff_const.mul contDiff_fst).smul ((periodicConvContCLM L W).contDiff.comp contDiff_snd)
  exact (ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ).contDiff.comp
    ((contDiff_gibbsBoltzmannCont L).comp hinner)

end Smoothness

/-! ### 3. Closed-Form Analytic Fréchet Derivative and Tangent-Space Conservation -/

section FrechetDerivative

/-- Continuous representative of `consistencyL2Map L σ W (κ, u)` in `C(AddCircle L, ℝ)`. -/
def consistencyCont (L σ κ : ℝ) [Fact (0 < L)]
    (W u : Lp ℝ 2 (volume : Measure (AddCircle L))) : C(AddCircle L, ℝ) :=
  gibbsBoltzmannCont L ((-σ⁻¹ * κ) • periodicConvContCLM L W u)

/-- Pointwise evaluation of `consistencyCont L σ κ W u`. -/
@[simp]
theorem consistencyCont_apply (L σ κ : ℝ) [Fact (0 < L)]
    (W u : Lp ℝ 2 (volume : Measure (AddCircle L))) (x : AddCircle L) :
    consistencyCont L σ κ W u x = consistencyMap L σ κ W u x := by
  rw [consistencyCont, gibbsBoltzmannCont_apply, consistencyMap_def, partitionFun_def]
  simp only [ContinuousMap.smul_apply, smul_eq_mul, periodicConvContCLM_apply, mul_assoc]

private lemma integral_consistencyMap_lp_eq_one (L σ κ : ℝ) [Fact (0 < L)]
    (W u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    ∫ x : AddCircle L, consistencyMap L σ κ W u x = 1 := by
  simp_rw [← consistencyCont_apply L σ κ W u, consistencyCont, gibbsBoltzmannCont_apply,
    integral_div]
  have hpos : 0 < ∫ y : AddCircle L, Real.exp (((-σ⁻¹ * κ) • periodicConvContCLM L W u) y) :=
    integral_exp_pos L _
  exact div_self hpos.ne'

/-- Continuous representative `L²(AddCircle L) →L[ℝ] C(AddCircle L, ℝ)` of the Fréchet derivative
of `consistencyL2Map L σ W (κ, ·)` at `u`. -/
def consistencyFDerivContCLM (L σ κ : ℝ) [Fact (0 < L)]
    (W u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    Lp ℝ 2 (volume : Measure (AddCircle L)) →L[ℝ] C(AddCircle L, ℝ) :=
  let Tu := consistencyCont L σ κ W u
  let mulTu : C(AddCircle L, ℝ) →L[ℝ] C(AddCircle L, ℝ) :=
    ContinuousLinearMap.mul ℝ C(AddCircle L, ℝ) Tu
  let projTu : C(AddCircle L, ℝ) →L[ℝ] C(AddCircle L, ℝ) :=
    mulTu - ContinuousLinearMap.smulRight ((integralCLM L).comp mulTu) Tu
  ((-σ⁻¹ * κ) • projTu).comp (periodicConvContCLM L W)

/-- Pointwise evaluation of `consistencyFDerivContCLM L σ κ W u φ`. -/
theorem consistencyFDerivContCLM_apply (L σ κ : ℝ) [Fact (0 < L)]
    (W u φ : Lp ℝ 2 (volume : Measure (AddCircle L))) (x : AddCircle L) :
    consistencyFDerivContCLM L σ κ W u φ x =
      -σ⁻¹ * κ * consistencyMap L σ κ W u x *
        (periodicConv L W φ x -
          ∫ y : AddCircle L, consistencyMap L σ κ W u y * periodicConv L W φ y) := by
  simp only [consistencyFDerivContCLM, ContinuousLinearMap.comp_apply,
    smul_apply, sub_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.smulRight_apply, integralCLM_apply, ContinuousMap.smul_apply,
    ContinuousMap.sub_apply, ContinuousMap.mul_apply, smul_eq_mul, periodicConvContCLM_apply,
    consistencyCont_apply]
  ring

/-- Closed-form Fréchet derivative `D T(κ, u) : L²(AddCircle L) →L[ℝ] L²(AddCircle L)` of the
McKean–Vlasov consistency map with respect to the density argument `u`. -/
def consistencyFDerivCLM (L σ κ : ℝ) [Fact (0 < L)]
    (W u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    Lp ℝ 2 (volume : Measure (AddCircle L)) →L[ℝ] Lp ℝ 2 (volume : Measure (AddCircle L)) :=
  (ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ).comp
    (consistencyFDerivContCLM L σ κ W u)

/-- Definitional unfolding of `consistencyFDerivCLM`. -/
theorem consistencyFDerivCLM_def (L σ κ : ℝ) [Fact (0 < L)]
    (W u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    consistencyFDerivCLM L σ κ W u =
      (ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ).comp
        (consistencyFDerivContCLM L σ κ W u) :=
  by rfl

/-- Almost-everywhere formula for `consistencyFDerivCLM L σ κ W u φ` in terms of
`consistencyMap L σ κ W u`. -/
theorem consistencyFDerivCLM_apply (L σ κ : ℝ) [Fact (0 < L)]
    (W u φ : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    (consistencyFDerivCLM L σ κ W u φ : AddCircle L → ℝ) =ᵐ[volume]
      fun x ↦ -σ⁻¹ * κ * consistencyMap L σ κ W u x *
        (periodicConv L W φ x -
          ∫ y : AddCircle L, consistencyMap L σ κ W u y * periodicConv L W φ y) := by
  rw [consistencyFDerivCLM_def, ContinuousLinearMap.comp_apply]
  refine EventuallyEq.trans
    (ContinuousMap.coeFn_toLp volume (consistencyFDerivContCLM L σ κ W u φ))
    (Eventually.of_forall fun x ↦ ?_)
  exact consistencyFDerivContCLM_apply L σ κ W u φ x

/-- Almost-everywhere formula for `consistencyFDerivCLM L σ κ W u φ` in terms of
`consistencyL2Map L σ W (κ, u)`. -/
theorem consistencyFDerivCLM_ae_eq (L σ κ : ℝ) [Fact (0 < L)]
    (W u φ : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    (consistencyFDerivCLM L σ κ W u φ : AddCircle L → ℝ) =ᵐ[volume]
      fun x ↦ -σ⁻¹ * κ * (consistencyL2Map L σ W (κ, u) : AddCircle L → ℝ) x *
        (periodicConv L W φ x -
          ∫ y : AddCircle L,
            (consistencyL2Map L σ W (κ, u) : AddCircle L → ℝ) y * periodicConv L W φ y) := by
  have hint_eq :
      (∫ y : AddCircle L, consistencyMap L σ κ W u y * periodicConv L W φ y) =
      ∫ y : AddCircle L,
        (consistencyL2Map L σ W (κ, u) : AddCircle L → ℝ) y * periodicConv L W φ y := by
    refine integral_congr_ae ?_
    filter_upwards [(consistencyL2Map_ae_eq L σ W κ u).symm] with y hy
    rw [hy]
  filter_upwards [consistencyFDerivCLM_apply L σ κ W u φ,
    (consistencyL2Map_ae_eq L σ W κ u).symm] with x hx hTx
  rw [hx, hTx, hint_eq]

/-- Analytic Fréchet differentiability of `v ↦ consistencyL2Map L σ W (κ, v)` with derivative
`consistencyFDerivCLM L σ κ W u`. -/
theorem hasFDerivAt_consistencyL2Map (L σ κ : ℝ) [Fact (0 < L)]
    (W u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    HasFDerivAt (fun v ↦ consistencyL2Map L σ W (κ, v)) (consistencyFDerivCLM L σ κ W u) u := by
  let A : Lp ℝ 2 (volume : Measure (AddCircle L)) →L[ℝ] C(AddCircle L, ℝ) :=
    (-σ⁻¹ * κ) • periodicConvContCLM L W
  let g₀ : C(AddCircle L, ℝ) := A u
  have hA : HasFDerivAt A A u := A.hasFDerivAt
  have hexp0 : HasFDerivAt (NormedSpace.exp : C(AddCircle L, ℝ) → C(AddCircle L, ℝ))
      (NormedSpace.exp g₀ • (1 : C(AddCircle L, ℝ) →L[ℝ] C(AddCircle L, ℝ))) g₀ :=
    hasFDerivAt_exp
  have hE : HasFDerivAt (fun v ↦ NormedSpace.exp (A v))
      ((NormedSpace.exp g₀ • (1 : C(AddCircle L, ℝ) →L[ℝ] C(AddCircle L, ℝ))).comp A) u :=
    hexp0.comp u hA
  let Z : Lp ℝ 2 (volume : Measure (AddCircle L)) → ℝ :=
    fun v ↦ integralCLM L (NormedSpace.exp (A v))
  let DZ : Lp ℝ 2 (volume : Measure (AddCircle L)) →L[ℝ] ℝ :=
    (integralCLM L).comp
      ((NormedSpace.exp g₀ • (1 : C(AddCircle L, ℝ) →L[ℝ] C(AddCircle L, ℝ))).comp A)
  have hZ : HasFDerivAt Z DZ u := (integralCLM L).hasFDerivAt.comp u hE
  have hZ₀_pos : 0 < Z u := by
    dsimp only [Z]
    rw [integralCLM_apply]
    simp_rw [exp_continuousMap_apply]
    exact integral_exp_pos L g₀
  let DZinv : Lp ℝ 2 (volume : Measure (AddCircle L)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.toSpanSingleton ℝ (-(Z u ^ 2)⁻¹)).comp DZ
  have hZinv : HasFDerivAt (fun v ↦ (Z v)⁻¹) DZinv u :=
    (hasDerivAt_inv hZ₀_pos.ne').hasFDerivAt.comp u hZ
  have hGB := HasFDerivAt.smul (𝕜 := ℝ) hZinv hE
  have hL2 := (ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ).hasFDerivAt.comp u hGB
  have hfun : (fun v ↦ consistencyL2Map L σ W (κ, v)) =
      ⇑(ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ) ∘
        ((fun y ↦ y⁻¹) ∘ Z • fun v ↦ NormedSpace.exp (A v)) := by
    ext1 v
    rw [consistencyL2Map_def]
    congr 1
    rw [gibbsBoltzmannCont_def, exp_continuousMap_eq_mk]
    change (∫ y : AddCircle L, Real.exp ((A v) y))⁻¹ • NormedSpace.exp (A v) =
      (integralCLM L (NormedSpace.exp (A v)))⁻¹ • NormedSpace.exp (A v)
    congr 2
    rw [integralCLM_apply]
    exact integral_congr_ae
      (Eventually.of_forall fun y ↦ (exp_continuousMap_apply L (A v) y).symm)
  have hL2' := hL2.congr_of_eventuallyEq (Eventually.of_forall (congr_fun hfun))
  refine hL2'.congr_fderiv ?_
  ext1 φ
  rw [consistencyFDerivCLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  congr 1
  ext x
  rw [consistencyFDerivContCLM_apply]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, one_apply_eq_self, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, ContinuousMap.mul_apply, smul_eq_mul]
  have hdz : DZinv φ = -(Z u ^ 2)⁻¹ * DZ φ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      mul_comm]
  change (Z u)⁻¹ * (NormedSpace.exp g₀ x * A φ x) +
      DZinv φ * NormedSpace.exp g₀ x =
    -σ⁻¹ * κ * consistencyMap L σ κ W u x *
      (periodicConv L W φ x - ∫ y : AddCircle L, consistencyMap L σ κ W u y * periodicConv L W φ y)
  rw [hdz]
  have hdz_val : DZ φ = ∫ y : AddCircle L, Real.exp (g₀ y) * A φ y := by
    dsimp only [DZ]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      smul_apply, one_apply_eq_self, integralCLM_apply]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    rw [smul_eq_mul, ContinuousMap.mul_apply, exp_continuousMap_apply]
  have hZu_val : Z u = ∫ y : AddCircle L, Real.exp (g₀ y) := by
    dsimp only [Z]
    rw [integralCLM_apply]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    exact exp_continuousMap_apply L g₀ y
  have hg₀_val : ∀ y : AddCircle L, g₀ y = -σ⁻¹ * κ * periodicConv L W u y := fun y ↦ by
    dsimp only [g₀, A]
    rw [smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
      periodicConvContCLM_apply, mul_assoc]
  have hAφ_val : ∀ y : AddCircle L, A φ y = -σ⁻¹ * κ * periodicConv L W φ y := fun y ↦ by
    dsimp only [A]
    rw [smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
      periodicConvContCLM_apply, mul_assoc]
  have hTu_val : ∀ y : AddCircle L,
      consistencyMap L σ κ W u y = Real.exp (g₀ y) / Z u := fun y ↦ by
    rw [consistencyMap_def, partitionFun_def, hZu_val]
    simp_rw [hg₀_val]
  have hint_pull :
      (∫ y : AddCircle L, consistencyMap L σ κ W u y * periodicConv L W φ y) =
      (Z u)⁻¹ * ∫ y : AddCircle L, Real.exp (g₀ y) * periodicConv L W φ y := by
    simp_rw [hTu_val, div_eq_inv_mul, mul_assoc, integral_const_mul]
  have hdz_pull : DZ φ =
      (-σ⁻¹ * κ) * ∫ y : AddCircle L, Real.exp (g₀ y) * periodicConv L W φ y := by
    have hrew : (fun y : AddCircle L ↦ Real.exp (g₀ y) * A φ y) =
        fun y ↦ (-σ⁻¹ * κ) * (Real.exp (g₀ y) * periodicConv L W φ y) :=
      funext fun y ↦ by rw [hAφ_val y]; ring
    rw [hdz_val, hrew, integral_const_mul]
  rw [exp_continuousMap_apply, hTu_val x, hAφ_val x, hint_pull, hdz_pull]
  have hZu_ne : Z u ≠ 0 := hZ₀_pos.ne'
  field_simp
  ring

/-- Zero-mean tangent-space invariance: the integral of `consistencyFDerivCLM L σ κ W u φ`
over `AddCircle L` vanishes identically. -/
theorem integral_consistencyFDerivCLM_eq_zero (L σ κ : ℝ) [Fact (0 < L)]
    (W u φ : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    ∫ x : AddCircle L, (consistencyFDerivCLM L σ κ W u φ : AddCircle L → ℝ) x = 0 := by
  rw [integral_congr_ae (consistencyFDerivCLM_apply L σ κ W u φ)]
  set c : ℝ := ∫ y : AddCircle L, consistencyMap L σ κ W u y * periodicConv L W φ y
  have hTu_cont : Continuous (consistencyMap L σ κ W u) := by
    have hfn : consistencyMap L σ κ W u = consistencyCont L σ κ W u :=
      funext (fun x ↦ (consistencyCont_apply L σ κ W u x).symm)
    rw [hfn]
    exact (consistencyCont L σ κ W u).continuous
  have hWφ_cont : Continuous (periodicConv L W φ) := continuous_periodicConv_lp W φ
  have hint1 :
      Integrable (fun x : AddCircle L ↦ consistencyMap L σ κ W u x * periodicConv L W φ x) :=
    integrable_of_continuous (hTu_cont.mul hWφ_cont)
  have hint2 : Integrable (fun x : AddCircle L ↦ consistencyMap L σ κ W u x * c) :=
    (integrable_of_continuous hTu_cont).mul_const c
  have hrew : (fun x : AddCircle L ↦
      -σ⁻¹ * κ * consistencyMap L σ κ W u x * (periodicConv L W φ x - c)) =
      fun x : AddCircle L ↦
        (-σ⁻¹ * κ) * (consistencyMap L σ κ W u x * periodicConv L W φ x -
          consistencyMap L σ κ W u x * c) := by
    ext x
    ring
  rw [hrew, integral_const_mul, integral_sub hint1 hint2, integral_mul_const,
    integral_consistencyMap_lp_eq_one L σ κ W u, one_mul, sub_self, mul_zero]

end FrechetDerivative

/-! ### 4. Homogeneous State, Parameter Derivative, and Cosine Spectrum -/

section HomogeneousAndSpectrum

/-- Uniform unit-mass density `x ↦ L⁻¹` as an element of `L²(AddCircle L)`. -/
def homogeneousL2 (L : ℝ) [Fact (0 < L)] : Lp ℝ 2 (volume : Measure (AddCircle L)) :=
  ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ (ContinuousMap.const (AddCircle L) L⁻¹)

/-- Definitional unfolding of `homogeneousL2`. -/
theorem homogeneousL2_def (L : ℝ) [Fact (0 < L)] :
    homogeneousL2 L =
      ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ
        (ContinuousMap.const (AddCircle L) L⁻¹) :=
  by rfl

/-- Almost-everywhere equality `(homogeneousL2 L : AddCircle L → ℝ) =ᵐ[volume] fun _ ↦ L⁻¹`. -/
theorem homogeneousL2_ae_eq (L : ℝ) [Fact (0 < L)] :
    (homogeneousL2 L : AddCircle L → ℝ) =ᵐ[volume] fun _ ↦ L⁻¹ := by
  rw [homogeneousL2_def]
  exact ContinuousMap.coeFn_toLp volume (ContinuousMap.const (AddCircle L) L⁻¹)

private lemma periodicConv_homogeneousL2 (L : ℝ) [Fact (0 < L)]
    (W : Lp ℝ 2 (volume : Measure (AddCircle L))) (x : AddCircle L) :
    periodicConv L W (homogeneousL2 L) x = L⁻¹ * ∫ y : AddCircle L, (W : AddCircle L → ℝ) y := by
  rw [periodicConv_ae_congr EventuallyEq.rfl (homogeneousL2_ae_eq L) x,
    periodicConv_const_right]

/-- The uniform unit-mass state `homogeneousL2 L` is a fixed point of `consistencyL2Map L σ W`. -/
theorem consistencyL2Map_homogeneous (L σ κ : ℝ) [Fact (0 < L)]
    (W : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    consistencyL2Map L σ W (κ, homogeneousL2 L) = homogeneousL2 L := by
  rw [consistencyL2Map_def]
  have hcont_eq :
      gibbsBoltzmannCont L ((-σ⁻¹ * κ) • periodicConvContCLM L W (homogeneousL2 L)) =
        ContinuousMap.const (AddCircle L) L⁻¹ := by
    ext x
    rw [gibbsBoltzmannCont_apply, ContinuousMap.const_apply]
    let c₀ : ℝ := -σ⁻¹ * κ * (L⁻¹ * ∫ y : AddCircle L, (W : AddCircle L → ℝ) y)
    have hval : ∀ z : AddCircle L,
        ((-σ⁻¹ * κ) • periodicConvContCLM L W (homogeneousL2 L)) z = c₀ := fun z ↦ by
      rw [ContinuousMap.smul_apply, smul_eq_mul, periodicConvContCLM_apply,
        periodicConv_homogeneousL2]
    have hint_eq :
        (∫ y : AddCircle L,
          Real.exp (((-σ⁻¹ * κ) • periodicConvContCLM L W (homogeneousL2 L)) y)) =
        ∫ _ : AddCircle L, Real.exp c₀ :=
      integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [hval y])
    rw [hval x, hint_eq, integral_const, smul_eq_mul, Measure.real_def, AddCircle.measure_univ,
      ENNReal.toReal_ofReal (Fact.out : 0 < L).le]
    have hexp_ne : Real.exp c₀ ≠ 0 := Real.exp_ne_zero c₀
    have hL_ne : L ≠ 0 := (Fact.out : 0 < L).ne'
    field_simp
  rw [hcont_eq, homogeneousL2_def]

/-- The parameter derivative of `κ ↦ consistencyL2Map L σ W (κ, homogeneousL2 L)` vanishes
identically along the trivial branch. -/
theorem hasDerivAt_consistencyL2Map_param (L σ κ₀ : ℝ) [Fact (0 < L)]
    (W : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    HasDerivAt (fun κ ↦ consistencyL2Map L σ W (κ, homogeneousL2 L)) 0 κ₀ := by
  have hconst : (fun κ ↦ consistencyL2Map L σ W (κ, homogeneousL2 L)) =
      fun _ ↦ homogeneousL2 L :=
    funext fun κ ↦ consistencyL2Map_homogeneous L σ κ W
  rw [hconst]
  exact hasDerivAt_const κ₀ (homogeneousL2 L)

/-- Continuity of `torusCosMode L k` on `AddCircle L`. -/
theorem continuous_torusCosMode (L : ℝ) (k : ℕ) :
    Continuous (torusCosMode L k) :=
  continuous_iff_continuous_torusLift.mpr (contDiff_torusLift_torusCosMode L k 0).continuous

/-- Orthonormal cosine mode `torusCosMode L k` embedded in `L²(AddCircle L)`. -/
def torusCosModeL2 (L : ℝ) [Fact (0 < L)] (k : ℕ) :
    Lp ℝ 2 (volume : Measure (AddCircle L)) :=
  ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ
    ⟨torusCosMode L k, continuous_torusCosMode L k⟩

/-- Definitional unfolding of `torusCosModeL2`. -/
theorem torusCosModeL2_def (L : ℝ) [Fact (0 < L)] (k : ℕ) :
    torusCosModeL2 L k =
      ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ
        ⟨torusCosMode L k, continuous_torusCosMode L k⟩ :=
  by rfl

/-- Almost-everywhere equality `(torusCosModeL2 L k : AddCircle L → ℝ) =ᵐ[volume] torusCosMode L k`.
-/
theorem torusCosModeL2_ae_eq (L : ℝ) [Fact (0 < L)] (k : ℕ) :
    (torusCosModeL2 L k : AddCircle L → ℝ) =ᵐ[volume] torusCosMode L k := by
  let f : C(AddCircle L, ℝ) := ⟨torusCosMode L k, continuous_torusCosMode L k⟩
  rw [torusCosModeL2_def]
  exact ContinuousMap.coeFn_toLp volume f

/-- `L²(AddCircle L)` inner product orthonormality of `torusCosModeL2 L`. -/
theorem inner_torusCosModeL2_eq_ite (L : ℝ) [Fact (0 < L)] (m k : ℕ) :
    ⟪torusCosModeL2 L m, torusCosModeL2 L k⟫_ℝ = if m = k then 1 else 0 := by
  rw [MeasureTheory.L2.inner_def, ← integral_torusCosMode_mul_eq_ite (L := L) m k]
  refine integral_congr_ae ?_
  filter_upwards [torusCosModeL2_ae_eq L m, torusCosModeL2_ae_eq L k] with x hm hk
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hm, hk, mul_comm]

/-- Unit `L²(AddCircle L)` norm of `torusCosModeL2 L k`. -/
theorem norm_torusCosModeL2 (L : ℝ) [Fact (0 < L)] (k : ℕ) :
    ‖torusCosModeL2 L k‖ = 1 := by
  have hsq : ‖torusCosModeL2 L k‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_torusCosModeL2_eq_ite L k k]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Linearized consistency operator at the homogeneous state `homogeneousL2 L`. -/
theorem consistencyFDerivCLM_homogeneous_apply (L σ κ : ℝ) [Fact (0 < L)]
    (W φ : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    (consistencyFDerivCLM L σ κ W (homogeneousL2 L) φ : AddCircle L → ℝ) =ᵐ[volume]
      fun x ↦ -σ⁻¹ * κ * L⁻¹ *
        (periodicConv L W φ x - L⁻¹ * ∫ y : AddCircle L, periodicConv L W φ y) := by
  have hTu_ae :
      (consistencyL2Map L σ W (κ, homogeneousL2 L) : AddCircle L → ℝ) =ᵐ[volume] fun _ ↦ L⁻¹ := by
    rw [consistencyL2Map_homogeneous]
    exact homogeneousL2_ae_eq L
  have hint_eq :
      (∫ y : AddCircle L,
        (consistencyL2Map L σ W (κ, homogeneousL2 L) : AddCircle L → ℝ) y * periodicConv L W φ y) =
      L⁻¹ * ∫ y : AddCircle L, periodicConv L W φ y := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hTu_ae] with y hy
    rw [hy]
  filter_upwards [consistencyFDerivCLM_ae_eq L σ κ W (homogeneousL2 L) φ, hTu_ae] with x hx hTx
  rw [hx, hTx, hint_eq]

private lemma periodicConv_even_lp_torusCosMode (L : ℝ) [Fact (0 < L)]
    (W : Lp ℝ 2 (volume : Measure (AddCircle L))) (hWeven : ∀ᵐ x : AddCircle L, W (-x) = W x)
    {k : ℕ} (hk : 1 ≤ k) (x : AddCircle L) :
    periodicConv L W (torusCosMode L k) x =
      Real.sqrt (L / 2) * cosFourierCoeff L W k * torusCosMode L k x := by
  let W_even : AddCircle L → ℝ := fun y ↦ (W y + W (-y)) / 2
  have hW_int : Integrable (W : AddCircle L → ℝ) := integrable_of_lp W
  have hW_neg_int : Integrable (fun y : AddCircle L ↦ W (-y)) :=
    hW_int.comp_neg
  have hWeven_int : Integrable W_even := (hW_int.add hW_neg_int).div_const 2
  have hWeven_pt : ∀ y : AddCircle L, W_even (-y) = W_even y := fun y ↦ by
    dsimp only [W_even]
    rw [neg_neg, add_comm]
  have hW_ae : W_even =ᵐ[volume] W := by
    filter_upwards [hWeven] with y hy
    dsimp only [W_even]
    rw [hy]
    ring
  have hconv_eq : periodicConv L W (torusCosMode L k) x =
      periodicConv L W_even (torusCosMode L k) x :=
    periodicConv_ae_congr hW_ae.symm EventuallyEq.rfl x
  have hcoeff_eq : cosFourierCoeff L W_even k = cosFourierCoeff L W k := by
    rw [cosFourierCoeff_def, cosFourierCoeff_def]
    refine integral_congr_ae ?_
    filter_upwards [hW_ae] with y hy
    rw [hy]
  rw [hconv_eq, periodicConv_torusCosMode_right hWeven_int hWeven_pt hk x, hcoeff_eq]

private lemma eig_factor_eq {L σ κ c : ℝ} (hL : 0 < L) :
    -σ⁻¹ * κ * L⁻¹ * (Real.sqrt (L / 2) * c) = -κ * c / (σ * Real.sqrt (2 * L)) := by
  have hsqrt_eq : Real.sqrt (L / 2) = Real.sqrt L / Real.sqrt 2 :=
    Real.sqrt_div hL.le 2
  have hsqrt_mul : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL.le
  have hsqrt_twoL : Real.sqrt (2 * L) = Real.sqrt 2 * Real.sqrt L :=
    Real.sqrt_mul zero_le_two L
  have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hL_sq_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  rw [hsqrt_eq, hsqrt_twoL, ← hsqrt_mul]
  field_simp
  rw [Real.sqrt_sq (Real.sqrt_nonneg L)]

/-- Exact cosine-mode eigenvalue formula for the linearized McKean–Vlasov consistency operator
at the homogeneous state `homogeneousL2 L` for even interaction kernels `W`. -/
theorem consistencyFDerivCLM_homogeneous_torusCosMode (L σ κ : ℝ) [Fact (0 < L)]
    (W : Lp ℝ 2 (volume : Measure (AddCircle L))) (hWeven : ∀ᵐ x : AddCircle L, W (-x) = W x)
    {k : ℕ} (hk : 1 ≤ k) :
    consistencyFDerivCLM L σ κ W (homogeneousL2 L) (torusCosModeL2 L k) =
      (-κ * cosFourierCoeff L W k / (σ * Real.sqrt (2 * L))) • torusCosModeL2 L k := by
  let eig : ℝ := -κ * cosFourierCoeff L W k / (σ * Real.sqrt (2 * L))
  let ψ : C(AddCircle L, ℝ) := ⟨torusCosMode L k, continuous_torusCosMode L k⟩
  have hL : 0 < L := Fact.out
  have hcont_eq : consistencyFDerivContCLM L σ κ W (homogeneousL2 L) (torusCosModeL2 L k) =
      eig • ψ := by
    ext x
    rw [consistencyFDerivContCLM_apply, ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul]
    have hTu_val : ∀ z : AddCircle L,
        consistencyMap L σ κ W (homogeneousL2 L) z = L⁻¹ := fun z ↦ by
      rw [← consistencyCont_apply, consistencyCont]
      have hhom : gibbsBoltzmannCont L ((-σ⁻¹ * κ) • periodicConvContCLM L W (homogeneousL2 L)) =
          ContinuousMap.const (AddCircle L) L⁻¹ :=
        (ContinuousMap.toLp_inj (volume : Measure (AddCircle L))).mp
          (consistencyL2Map_homogeneous L σ κ W)
      exact ContinuousMap.congr_fun hhom z
    have hconv_val : ∀ z : AddCircle L,
        periodicConv L W (torusCosModeL2 L k) z =
          Real.sqrt (L / 2) * cosFourierCoeff L W k * torusCosMode L k z := fun z ↦ by
      rw [periodicConv_ae_congr EventuallyEq.rfl (torusCosModeL2_ae_eq L k) z]
      exact periodicConv_even_lp_torusCosMode L W hWeven hk z
    simp_rw [hTu_val, hconv_val, ← mul_assoc, integral_const_mul,
      integral_torusCosMode_eq_zero hk, mul_zero, sub_zero]
    have heig : -σ⁻¹ * κ * L⁻¹ * (Real.sqrt (L / 2) * cosFourierCoeff L W k) = eig :=
      eig_factor_eq hL
    calc -σ⁻¹ * κ * L⁻¹ * (Real.sqrt (L / 2) * cosFourierCoeff L W k * torusCosMode L k x)
        = (-σ⁻¹ * κ * L⁻¹ * (Real.sqrt (L / 2) * cosFourierCoeff L W k)) *
            torusCosMode L k x := by ring
      _ = eig * torusCosMode L k x := by rw [heig]
  rw [consistencyFDerivCLM_def, ContinuousLinearMap.comp_apply, hcont_eq, map_smul,
    torusCosModeL2_def]

end HomogeneousAndSpectrum

/-! ### 5. Spectral and Bifurcation-Threshold Witnesses on `AddCircle π` -/

section Witnesses

private lemma consistencyFDerivCLM_neg_cos_one (L κ : ℝ) [Fact (0 < L)]
    (W : Lp ℝ 2 (volume : Measure (AddCircle L))) (hW : W = -torusCosModeL2 L 1) :
    consistencyFDerivCLM L 1 κ W (homogeneousL2 L) (torusCosModeL2 L 1) =
      (κ / Real.sqrt (2 * L)) • torusCosModeL2 L 1 := by
  have hneg_ae : (W : AddCircle L → ℝ) =ᵐ[volume] fun x ↦ -torusCosMode L 1 x := by
    rw [hW]
    refine EventuallyEq.trans (Lp.coeFn_neg (torusCosModeL2 L 1)) ?_
    filter_upwards [torusCosModeL2_ae_eq L 1] with x hx
    rw [Pi.neg_apply, hx]
  have hWeven : ∀ᵐ x : AddCircle L,
      (W : AddCircle L → ℝ) (-x) = (W : AddCircle L → ℝ) x := by
    have hsub :=
      (measurePreserving_sub_left volume (0 : AddCircle L)).quasiMeasurePreserving.ae_eq_comp
        hneg_ae
    have hneg_ae' : (fun x : AddCircle L ↦ (W : AddCircle L → ℝ) (-x)) =ᵐ[volume]
        fun x ↦ -torusCosMode L 1 (-x) := by
      simpa only [zero_sub, Function.comp_def] using hsub
    filter_upwards [hneg_ae, hneg_ae'] with x hx hx'
    rw [hx', hx, torusCosMode_neg]
  rw [consistencyFDerivCLM_homogeneous_torusCosMode L 1 κ W hWeven le_rfl]
  have hcoeff : cosFourierCoeff L (W : AddCircle L → ℝ) 1 = -1 := by
    rw [cosFourierCoeff_def]
    have hint_eq :
        (∫ x : AddCircle L, (W : AddCircle L → ℝ) x * torusCosMode L 1 x) =
        ∫ x : AddCircle L, -(torusCosMode L 1 x * torusCosMode L 1 x) := by
      refine integral_congr_ae ?_
      filter_upwards [hneg_ae] with x hx
      rw [hx, neg_mul]
    rw [hint_eq, integral_neg, integral_torusCosMode_mul_eq_ite 1 1]
    simp
  rw [hcoeff]
  ring_nf

/-- Non-vacuity witness on `AddCircle π`: `homogeneousL2 π` is fixed by `consistencyL2Map`
for interaction `W = -torusCosModeL2 π 1` and all `κ : ℝ`. -/
theorem consistencyL2Map_pi_homogeneous (κ : ℝ) :
    let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
    consistencyL2Map Real.pi 1 (-torusCosModeL2 Real.pi 1) (κ, homogeneousL2 Real.pi) =
      homogeneousL2 Real.pi := by
  let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  exact consistencyL2Map_homogeneous Real.pi 1 κ (-torusCosModeL2 Real.pi 1)

/-- Spectral eigenvalue witness on `AddCircle π`: for `σ = 1` and `W = -torusCosModeL2 π 1`,
`torusCosModeL2 π 1` is an eigenvector of `consistencyFDerivCLM` at `homogeneousL2 π` with
eigenvalue `κ / √(2π)`. -/
theorem consistencyFDerivCLM_pi_torusCosMode_one (κ : ℝ) :
    let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
    consistencyFDerivCLM Real.pi 1 κ (-torusCosModeL2 Real.pi 1) (homogeneousL2 Real.pi)
        (torusCosModeL2 Real.pi 1) =
      (κ / Real.sqrt (2 * Real.pi)) • torusCosModeL2 Real.pi 1 := by
  let _ : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  exact consistencyFDerivCLM_neg_cos_one Real.pi κ (-torusCosModeL2 Real.pi 1) rfl

end Witnesses

end PaperLib.McKeanVlasov

end
