module

public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AdjointComp

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Periodic Antiderivative and Weak Transport Operator on `L²([0, 1])`

This module constructs the mean-zero subspace, the bounded `1`-periodic antiderivative operator,
and the skew-adjoint weak `1`-periodic transport (derivative) operator on `L²([0, 1])`
(`MeasureTheory.unitIccMeasure`).

## Main declarations

- `MeasureTheory.meanZeroL2Submodule`: closed mean-zero subspace of `Lp ℝ 2 unitIccMeasure`,
  characterized as `(ℝ ∙ Lp.const 2 unitIccMeasure 1)ᗮ`.
- `MeasureTheory.periodicAntiderivFun`, `MeasureTheory.periodicAntiderivCLM`: bounded `1`-periodic
  antiderivative `𝒥 : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure`, together with the Fubini
  identity `MeasureTheory.integral_primitive_eq_integral_one_sub_mul`, mean-zero range, endpoint
  equality, skew-symmetry, parity reversal, and injectivity.
- `MeasureTheory.periodicDerivOp`: densely defined closed skew-adjoint weak `1`-periodic derivative
  operator `𝒟_per : Lp ℝ 2 unitIccMeasure →ₗ.[ℝ] Lp ℝ 2 unitIccMeasure`, with weak-derivative
  characterization `MeasureTheory.mem_periodicDerivOp_domain_and_apply_iff`, skew-adjointness
  `MeasureTheory.adjoint_periodicDerivOp_eq_neg`, self-adjointness of `periodicDerivOp.adjointComp`,
  kernel/range split, two-sided inversion with `periodicAntiderivCLM`, parity reversal, and
  concrete witnesses.
-/

public section

noncomputable section

open MeasureTheory Set Filter intervalIntegral
open scoped Topology LinearPMap InnerProductSpace ContDiff ENNReal Interval

namespace MeasureTheory

section UnitIntervalHelpers

private lemma unitIccMeasure_eq : unitIccMeasure = volume.restrict (Icc (0 : ℝ) 1) := rfl

private lemma unitIccMeasure_real_univ : unitIccMeasure.real univ = 1 := by
  rw [unitIccMeasure_eq, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num

private lemma integral_unitIccMeasure (f : ℝ → ℝ) :
    ∫ θ, f θ ∂unitIccMeasure = ∫ θ in (0 : ℝ)..1, f θ := by
  rw [unitIccMeasure_eq, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

private lemma integrableOn_Icc_of_lp (f : Lp ℝ 2 unitIccMeasure) :
    IntegrableOn f (Icc (0 : ℝ) 1) volume := (Lp.memLp f).integrable one_le_two

private lemma intervalIntegrable_zero_one_of_lp (f : Lp ℝ 2 unitIccMeasure) :
    IntervalIntegrable f volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 (integrableOn_Icc_of_lp f)

private lemma intervalIntegrable_sub_of_lp (f : Lp ℝ 2 unitIccMeasure) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_zero_one_of_lp f).mono_set
    (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ha hb)

private lemma continuousOn_primitive_unitIcc (f : Lp ℝ 2 unitIccMeasure) :
    ContinuousOn (fun σ ↦ ∫ τ in (0 : ℝ)..σ, f τ) (Icc 0 1) := by
  simpa [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_zero_one_of_lp f) left_mem_uIcc

private lemma continuousOn_primitive_uIcc (f : Lp ℝ 2 unitIccMeasure) :
    ContinuousOn (fun σ ↦ ∫ τ in (0 : ℝ)..σ, f τ) [[0, 1]] := by
  rw [uIcc_of_le zero_le_one]; exact continuousOn_primitive_unitIcc f

private lemma memLp_unitIcc_of_continuous {φ : ℝ → ℝ} (hφ : Continuous φ) :
    MemLp φ 2 unitIccMeasure :=
  hφ.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc Subset.rfl 2

private lemma ae_mem_unitIcc : ∀ᵐ θ ∂unitIccMeasure, θ ∈ Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

private lemma ae_unitIcc_of_ae_Ioo {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g) : f =ᵐ[unitIccMeasure] g := by
  have hEq : unitIccMeasure = volume.restrict (Ioo (0 : ℝ) 1) :=
    Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1)).symm
  exact hEq ▸ h

private lemma integral_congr_ae_unitIcc {u v : ℝ → ℝ} (h : u =ᵐ[unitIccMeasure] v) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : (∫ τ in a..b, u τ) = ∫ τ in a..b, v τ := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 h] with τ hτ hmem
    using hτ ((uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)) hmem)

private lemma integral_zero_one_congr_ae_unitIcc {u v : ℝ → ℝ} (h : u =ᵐ[unitIccMeasure] v) :
    (∫ τ in (0 : ℝ)..1, u τ) = ∫ τ in (0 : ℝ)..1, v τ :=
  integral_congr_ae_unitIcc h ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

private lemma inner_unitIcc_eq_intervalIntegral (f g : Lp ℝ 2 unitIccMeasure) :
    ⟪f, g⟫_ℝ = ∫ θ in (0 : ℝ)..1, f θ * g θ := by
  rw [L2.inner_def, ← integral_unitIccMeasure]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)

private lemma inner_const_one_unitIcc (f : Lp ℝ 2 unitIccMeasure) :
    ⟪Lp.const 2 unitIccMeasure (1 : ℝ), f⟫_ℝ = ∫ θ in (0 : ℝ)..1, f θ := by
  rw [inner_unitIcc_eq_intervalIntegral, ← integral_unitIccMeasure, ← integral_unitIccMeasure]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 unitIccMeasure (1 : ℝ)] with θ hθ
  have hθ' : (Lp.const 2 unitIccMeasure (1 : ℝ) : ℝ → ℝ) θ = 1 := hθ
  rw [hθ', one_mul]

private lemma norm_const_one_unitIcc : ‖Lp.const 2 unitIccMeasure (1 : ℝ)‖ = 1 := by
  rw [Lp.norm_const' 2 _ _ two_ne_zero ENNReal.ofNat_ne_top, unitIccMeasure_real_univ]; norm_num

end UnitIntervalHelpers

section MeanZeroSubmodule

/-- The closed submodule of `L²([0, 1])` consisting of classes with zero integral over `[0, 1]`. -/
def meanZeroL2Submodule : Submodule ℝ (Lp ℝ 2 unitIccMeasure) :=
  LinearMap.ker (innerSL ℝ (Lp.const 2 unitIccMeasure (1 : ℝ))).toLinearMap

/-- Membership in `MeasureTheory.meanZeroL2Submodule` is vanishing of `∫ θ in 0..1, f θ`. -/
@[simp]
theorem mem_meanZeroL2Submodule_iff (f : Lp ℝ 2 unitIccMeasure) :
    f ∈ meanZeroL2Submodule ↔ (∫ θ in (0 : ℝ)..1, f θ) = 0 := by
  change ⟪Lp.const 2 unitIccMeasure (1 : ℝ), f⟫_ℝ = 0 ↔ _; rw [inner_const_one_unitIcc]

/-- The mean-zero subspace `meanZeroL2Submodule` is closed in `L²([0, 1])`. -/
theorem isClosed_meanZeroL2Submodule :
    IsClosed (meanZeroL2Submodule : Set (Lp ℝ 2 unitIccMeasure)) :=
  (innerSL ℝ (Lp.const 2 unitIccMeasure (1 : ℝ))).isClosed_ker

/-- `meanZeroL2Submodule` equals the orthogonal complement of constant functions `ℝ ∙ 1`. -/
theorem meanZeroL2Submodule_eq_orthogonal_const :
    meanZeroL2Submodule = (ℝ ∙ Lp.const 2 unitIccMeasure (1 : ℝ))ᗮ := by
  ext f; rw [Submodule.mem_orthogonal_singleton_iff_inner_right]; rfl

end MeanZeroSubmodule

section PeriodicAntideriv

/-- **Fubini identity for iterated primitives on `[0, 1]`.** For any `f ∈ L²([0, 1])`,
`∫ σ in 0..1, ∫ τ in 0..σ, f τ = ∫ τ in 0..1, (1 - τ) * f τ`. -/
theorem integral_primitive_eq_integral_one_sub_mul (f : Lp ℝ 2 unitIccMeasure) :
    (∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..σ, f τ) = ∫ τ in (0 : ℝ)..1, (1 - τ) * f τ := by
  have hf := intervalIntegrable_zero_one_of_lp f
  have h := TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le
    (φ := fun x : ℝ ↦ x) zero_le_one contDiff_id hf
  simp only [show deriv (fun x : ℝ ↦ x) = fun _ ↦ (1 : ℝ) from funext deriv_id,
    smul_eq_mul, one_mul] at h
  rw [h, ← intervalIntegral.integral_sub hf
    (hf.continuousOn_mul (g := fun t : ℝ ↦ t) continuousOn_id)]
  exact intervalIntegral.integral_congr fun τ _ ↦ by ring

/-- Pointwise continuous primitive representative of the `1`-periodic antiderivative of
`f ∈ L²([0, 1])`: `θ ↦ ∫ τ in 0..θ, f τ - ∫ σ in 0..1, ∫ τ in 0..σ, f τ`. -/
@[expose] def periodicAntiderivFun (f : Lp ℝ 2 unitIccMeasure) (θ : ℝ) : ℝ :=
  (∫ τ in (0 : ℝ)..θ, f τ) - ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..σ, f τ

/-- Definitional unfolding of `MeasureTheory.periodicAntiderivFun`. -/
theorem periodicAntiderivFun_def (f : Lp ℝ 2 unitIccMeasure) (θ : ℝ) :
    periodicAntiderivFun f θ =
      (∫ τ in (0 : ℝ)..θ, f τ) - ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..σ, f τ := rfl

/-- The pointwise periodic antiderivative representative `periodicAntiderivFun f` is continuous
on `[0, 1]`. -/
theorem continuousOn_periodicAntiderivFun (f : Lp ℝ 2 unitIccMeasure) :
    ContinuousOn (periodicAntiderivFun f) (Icc 0 1) :=
  (continuousOn_primitive_unitIcc f).sub continuousOn_const

/-- For `f ∈ meanZeroL2Submodule`, the continuous representative `periodicAntiderivFun f` takes the
same value at `0` and `1`. -/
theorem periodicAntiderivFun_zero_eq_one {f : Lp ℝ 2 unitIccMeasure}
    (hf : f ∈ meanZeroL2Submodule) : periodicAntiderivFun f 0 = periodicAntiderivFun f 1 := by
  simp [periodicAntiderivFun_def, (mem_meanZeroL2Submodule_iff f).1 hf]

private lemma norm_periodicAntiderivFun_le (f : Lp ℝ 2 unitIccMeasure) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) : ‖periodicAntiderivFun f θ‖ ≤ 2 * ‖f‖ := by
  have hL1_le_L2 : (∫ τ, ‖f τ‖ ∂unitIccMeasure) ≤ ‖f‖ := by
    have hnorm_lp : MemLp (fun τ ↦ ‖f τ‖) 2 unitIccMeasure := (Lp.memLp f).norm
    have hcs := norm_inner_le_norm (𝕜 := ℝ) (Lp.const 2 unitIccMeasure (1 : ℝ))
      (hnorm_lp.toLp fun τ ↦ ‖f τ‖)
    have hnorm_eq : ‖hnorm_lp.toLp fun τ ↦ ‖f τ‖‖ = ‖f‖ := by
      rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable f)]
    rw [inner_const_one_unitIcc, ← integral_unitIccMeasure,
      integral_congr_ae hnorm_lp.coeFn_toLp, norm_const_one_unitIcc, one_mul, hnorm_eq] at hcs
    exact le_of_abs_le hcs
  have hprim_le : ∀ σ ∈ Icc (0 : ℝ) 1, ‖∫ τ in (0 : ℝ)..σ, f τ‖ ≤ ‖f‖ := fun σ hσ ↦
    intervalIntegral.norm_integral_le_integral_norm_uIoc.trans <|
      (setIntegral_mono_set (integrableOn_Icc_of_lp f).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall
          (uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hσ)))).trans
        hL1_le_L2
  have havg_le : ‖∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..σ, f τ‖ ≤ ‖f‖ :=
    (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans <| by
      simpa using intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        ((continuousOn_primitive_unitIcc f).norm.intervalIntegrable_of_Icc zero_le_one)
        intervalIntegrable_const hprim_le
  have hsub := norm_sub_le (∫ τ in (0 : ℝ)..θ, f τ) (∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..σ, f τ)
  rw [periodicAntiderivFun_def]; linarith [hprim_le θ hθ]

private lemma memLp_periodicAntiderivFun (f : Lp ℝ 2 unitIccMeasure) :
    MemLp (periodicAntiderivFun f) 2 unitIccMeasure := by
  refine MemLp.of_bound
    ((continuousOn_periodicAntiderivFun f).aestronglyMeasurable measurableSet_Icc) (2 * ‖f‖) ?_
  filter_upwards [ae_mem_unitIcc] with θ hθ using norm_periodicAntiderivFun_le f hθ

private lemma norm_toLp_periodicAntiderivFun_le (f : Lp ℝ 2 unitIccMeasure) :
    ‖(memLp_periodicAntiderivFun f).toLp (periodicAntiderivFun f)‖ ≤ 2 * ‖f‖ := by
  have hle := Lp.norm_le_of_ae_bound
    (f := (memLp_periodicAntiderivFun f).toLp (periodicAntiderivFun f)) (C := 2 * ‖f‖)
    (by positivity) (by
      filter_upwards [(memLp_periodicAntiderivFun f).coeFn_toLp, ae_mem_unitIcc] with θ hθ hmem
      rw [hθ]; exact norm_periodicAntiderivFun_le f hmem)
  simpa [show (measureUnivNNReal unitIccMeasure : ℝ) = 1 from unitIccMeasure_real_univ] using hle

private lemma periodicAntiderivFun_add (f g : Lp ℝ 2 unitIccMeasure) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    periodicAntiderivFun (f + g) θ = periodicAntiderivFun f θ + periodicAntiderivFun g θ := by
  have hprim : ∀ σ ∈ Icc (0 : ℝ) 1,
      (∫ τ in (0 : ℝ)..σ, (f + g : Lp ℝ 2 unitIccMeasure) τ) =
        (∫ τ in (0 : ℝ)..σ, f τ) + ∫ τ in (0 : ℝ)..σ, g τ := fun σ hσ ↦ by
    rw [integral_congr_ae_unitIcc (Lp.coeFn_add f g) ⟨le_rfl, zero_le_one⟩ hσ]
    exact intervalIntegral.integral_add (intervalIntegrable_sub_of_lp f ⟨le_rfl, zero_le_one⟩ hσ)
      (intervalIntegrable_sub_of_lp g ⟨le_rfl, zero_le_one⟩ hσ)
  have havg : (∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..σ, (f + g : Lp ℝ 2 unitIccMeasure) τ) =
      (∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..σ, f τ) +
        ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..σ, g τ := by
    rw [intervalIntegral.integral_congr
          (fun σ hσ ↦ hprim σ (by simpa [uIcc_of_le zero_le_one] using hσ)),
      intervalIntegral.integral_add
        ((continuousOn_primitive_unitIcc f).intervalIntegrable_of_Icc zero_le_one)
        ((continuousOn_primitive_unitIcc g).intervalIntegrable_of_Icc zero_le_one)]
  simp only [periodicAntiderivFun_def, hprim θ hθ, havg]; ring

private lemma periodicAntiderivFun_smul (c : ℝ) (f : Lp ℝ 2 unitIccMeasure) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    periodicAntiderivFun (c • f) θ = c * periodicAntiderivFun f θ := by
  have hprim : ∀ σ ∈ Icc (0 : ℝ) 1,
      (∫ τ in (0 : ℝ)..σ, (c • f : Lp ℝ 2 unitIccMeasure) τ) =
        c * ∫ τ in (0 : ℝ)..σ, f τ := fun σ hσ ↦ by
    rw [integral_congr_ae_unitIcc (Lp.coeFn_smul c f) ⟨le_rfl, zero_le_one⟩ hσ]; simp [smul_eq_mul]
  have havg : (∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..σ, (c • f : Lp ℝ 2 unitIccMeasure) τ) =
      c * ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..σ, f τ := by
    rw [intervalIntegral.integral_congr
          (fun σ hσ ↦ hprim σ (by simpa [uIcc_of_le zero_le_one] using hσ)),
      intervalIntegral.integral_const_mul]
  simp only [periodicAntiderivFun_def, hprim θ hθ, havg]; ring

/-- The bounded `1`-periodic antiderivative operator `𝒥 : L²([0, 1]) →L[ℝ] L²([0, 1])`, sending
`f` to the `L²([0, 1])` class of `θ ↦ ∫ τ in 0..θ, f τ - ∫ σ in 0..1, ∫ τ in 0..σ, f τ`. -/
def periodicAntiderivCLM : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_periodicAntiderivFun f).toLp (periodicAntiderivFun f)
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_mem_unitIcc] with θ hθ using periodicAntiderivFun_add f g hθ
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_mem_unitIcc] with θ hθ using periodicAntiderivFun_smul c f hθ }
    2 norm_toLp_periodicAntiderivFun_le

/-- Almost-everywhere representative of `MeasureTheory.periodicAntiderivCLM`. -/
theorem coeFn_periodicAntiderivCLM (f : Lp ℝ 2 unitIccMeasure) :
    (periodicAntiderivCLM f : ℝ → ℝ) =ᵐ[unitIccMeasure] periodicAntiderivFun f :=
  (memLp_periodicAntiderivFun f).coeFn_toLp

/-- Operator-norm bound `‖periodicAntiderivCLM‖ ≤ 2`. -/
theorem norm_periodicAntiderivCLM_le : ‖periodicAntiderivCLM‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ zero_le_two norm_toLp_periodicAntiderivFun_le

/-- Pointwise bound `‖periodicAntiderivCLM f‖ ≤ 2 * ‖f‖`. -/
theorem norm_periodicAntiderivCLM_apply_le (f : Lp ℝ 2 unitIccMeasure) :
    ‖periodicAntiderivCLM f‖ ≤ 2 * ‖f‖ :=
  norm_toLp_periodicAntiderivFun_le f

/-- The image of `MeasureTheory.periodicAntiderivCLM` lies in `meanZeroL2Submodule`. -/
theorem periodicAntiderivCLM_mem_meanZeroL2Submodule (f : Lp ℝ 2 unitIccMeasure) :
    periodicAntiderivCLM f ∈ meanZeroL2Submodule := by
  rw [mem_meanZeroL2Submodule_iff,
    integral_zero_one_congr_ae_unitIcc (coeFn_periodicAntiderivCLM f)]
  simp only [periodicAntiderivFun_def]
  rw [intervalIntegral.integral_sub
    ((continuousOn_primitive_unitIcc f).intervalIntegrable_of_Icc zero_le_one)
    intervalIntegrable_const]
  simp

/-- **Skew-symmetry of `periodicAntiderivCLM` on `meanZeroL2Submodule`.** -/
theorem inner_periodicAntiderivCLM_eq_neg {f g : Lp ℝ 2 unitIccMeasure}
    (hf : f ∈ meanZeroL2Submodule) (hg : g ∈ meanZeroL2Submodule) :
    ⟪periodicAntiderivCLM f, g⟫_ℝ = -⟪f, periodicAntiderivCLM g⟫_ℝ := by
  have hf0 : (∫ θ in (0 : ℝ)..1, f θ) = 0 := (mem_meanZeroL2Submodule_iff f).1 hf
  have hg0 : (∫ θ in (0 : ℝ)..1, g θ) = 0 := (mem_meanZeroL2Submodule_iff g).1 hg
  set cf : ℝ := ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..σ, f τ
  set cg : ℝ := ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..σ, g τ
  have hfi : Integrable f (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegrable_zero_one_of_lp f)
  have hgi : Integrable g (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegrable_zero_one_of_lp g)
  set G : ℝ → ℝ → ℝ := fun θ τ ↦ (Iio θ).indicator f τ * g θ with hG_def
  have hGi : IntegrableOn (Function.uncurry G) (Ι (0 : ℝ) 1 ×ˢ Ι 0 1) := by
    rw [uIoc_of_le zero_le_one, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine Integrable.mono' (hgi.norm.mul_prod hfi.norm) ?_ ?_
    · have heq : Function.uncurry G = fun p : ℝ × ℝ ↦
          {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ f p.2) p * g p.1 := by
        ext ⟨θ, τ⟩; simp [G, indicator]
      rw [heq]
      exact ((hfi.aestronglyMeasurable.comp_snd.indicator
        (measurableSet_lt measurable_snd measurable_fst)).mul hgi.aestronglyMeasurable.comp_fst)
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p _
      simp only [Function.uncurry, G, norm_mul]; rw [mul_comm ‖g p.1‖]
      exact mul_le_mul_of_nonneg_right (norm_indicator_le_norm_self _ _) (norm_nonneg _)
  have hleft : EqOn (fun θ ↦ ∫ τ in (0 : ℝ)..1, G θ τ)
      (fun θ ↦ (∫ τ in (0 : ℝ)..θ, f τ) * g θ) (uIcc 0 1) := by
    intro θ hθ; rw [uIcc_of_le zero_le_one] at hθ
    have hset : Ioc (0 : ℝ) 1 ∩ Iio θ = Ioo 0 θ := by
      ext τ; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, by linarith [hθ.2]⟩, h.2⟩⟩
    simp only [hG_def, intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hθ.1,
      setIntegral_indicator measurableSet_Iio, hset, integral_Ioc_eq_integral_Ioo]
  have hright : EqOn (fun τ ↦ ∫ θ in (0 : ℝ)..1, G θ τ)
      (fun τ ↦ -(f τ * ∫ θ in (0 : ℝ)..τ, g θ)) (uIcc 0 1) := by
    intro τ hτ; rw [uIcc_of_le zero_le_one] at hτ
    have hGτ : ∀ θ, G θ τ = f τ * (Ioi τ).indicator g θ := fun θ ↦ by
      by_cases hτθ : τ < θ <;> simp [G, indicator, hτθ]
    have hsplit : (∫ θ in τ..1, g θ) = -∫ θ in (0 : ℝ)..τ, g θ := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sub_of_lp g ⟨le_rfl, zero_le_one⟩ hτ)
        (intervalIntegrable_sub_of_lp g hτ ⟨zero_le_one, le_rfl⟩)
      linarith [hg0]
    calc (∫ θ in (0 : ℝ)..1, G θ τ) = f τ * ∫ θ in (0 : ℝ)..1, (Ioi τ).indicator g θ := by
          simp only [hGτ, intervalIntegral.integral_const_mul]
      _ = f τ * ∫ θ in τ..1, g θ := by
          rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Ioi,
            Ioc_inter_Ioi, sup_eq_right.2 hτ.1, ← intervalIntegral.integral_of_le hτ.2]
      _ = -(f τ * ∫ θ in (0 : ℝ)..τ, g θ) := by rw [hsplit, mul_neg]
  have hswap : (∫ θ in (0 : ℝ)..1, (∫ τ in (0 : ℝ)..θ, f τ) * g θ) =
      -∫ τ in (0 : ℝ)..1, f τ * ∫ θ in (0 : ℝ)..τ, g θ := by
    rw [← intervalIntegral.integral_congr hleft,
      MeasureTheory.intervalIntegral_intervalIntegral_swap hGi,
      intervalIntegral.integral_congr hright, intervalIntegral.integral_neg]
  have hL : ⟪periodicAntiderivCLM f, g⟫_ℝ = ∫ θ in (0 : ℝ)..1, (∫ τ in (0 : ℝ)..θ, f τ) * g θ := by
    rw [inner_unitIcc_eq_intervalIntegral, ← integral_unitIccMeasure]
    have hae : (fun θ ↦ (periodicAntiderivCLM f : ℝ → ℝ) θ * g θ) =ᵐ[unitIccMeasure]
        fun θ ↦ (∫ τ in (0 : ℝ)..θ, f τ) * g θ - cf * g θ := by
      filter_upwards [coeFn_periodicAntiderivCLM f] with θ hθ
      simp only [hθ, periodicAntiderivFun_def, cf]; ring
    rw [integral_congr_ae hae, integral_unitIccMeasure,
      intervalIntegral.integral_sub
        ((intervalIntegrable_zero_one_of_lp g).continuousOn_mul (continuousOn_primitive_uIcc f))
        ((intervalIntegrable_zero_one_of_lp g).const_mul cf),
      intervalIntegral.integral_const_mul, hg0, mul_zero, sub_zero]
  have hR : ⟪f, periodicAntiderivCLM g⟫_ℝ = ∫ τ in (0 : ℝ)..1, f τ * ∫ θ in (0 : ℝ)..τ, g θ := by
    rw [inner_unitIcc_eq_intervalIntegral, ← integral_unitIccMeasure]
    have hae : (fun τ ↦ f τ * (periodicAntiderivCLM g : ℝ → ℝ) τ) =ᵐ[unitIccMeasure]
        fun τ ↦ f τ * (∫ θ in (0 : ℝ)..τ, g θ) - cg * f τ := by
      filter_upwards [coeFn_periodicAntiderivCLM g] with τ hτ
      simp only [hτ, periodicAntiderivFun_def, cg]; ring
    rw [integral_congr_ae hae, integral_unitIccMeasure,
      intervalIntegral.integral_sub
        ((intervalIntegrable_zero_one_of_lp f).mul_continuousOn (continuousOn_primitive_uIcc g))
        ((intervalIntegrable_zero_one_of_lp f).const_mul cg),
      intervalIntegral.integral_const_mul, hf0, mul_zero, sub_zero]
  rw [hL, hR, hswap]

private lemma measurePreserving_one_sub_unitIcc :
    MeasurePreserving (fun θ : ℝ ↦ 1 - θ) unitIccMeasure unitIccMeasure := by
  have hm : Measurable fun θ : ℝ ↦ 1 - θ := by fun_prop
  have hpre : ∀ s : Set ℝ,
      (fun θ : ℝ ↦ 1 - θ) ⁻¹' s ∩ Icc 0 1 = (fun θ : ℝ ↦ 1 - θ) ⁻¹' (s ∩ Icc 0 1) := fun s ↦ by
    ext θ; simp only [mem_inter_iff, mem_preimage, mem_Icc]
    exact ⟨fun ⟨hs, h1, h2⟩ ↦ ⟨hs, by linarith, by linarith⟩,
      fun ⟨hs, h1, h2⟩ ↦ ⟨hs, by linarith, by linarith⟩⟩
  refine ⟨hm, ?_⟩; ext s hs
  rw [Measure.map_apply hm hs, unitIccMeasure_eq, Measure.restrict_apply (hs.preimage hm),
    Measure.restrict_apply hs, hpre, ← Measure.map_apply hm (hs.inter measurableSet_Icc),
    ((volume : Measure ℝ).measurePreserving_sub_left 1).map_eq]

/-- **Parity reversal of `periodicAntiderivCLM`.** If `f ∈ meanZeroL2Submodule` satisfies
`f (1 - θ) = ε * f θ` almost everywhere on `[0, 1]` with `ε ∈ {1, -1}`, then
`periodicAntiderivCLM f (1 - θ) = -ε * periodicAntiderivCLM f θ` almost everywhere on `[0, 1]`. -/
theorem periodicAntiderivCLM_one_sub_ae_eq {f : Lp ℝ 2 unitIccMeasure}
    (hf : f ∈ meanZeroL2Submodule) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hpar : ∀ᵐ θ ∂unitIccMeasure, f (1 - θ) = ε * f θ) :
    ∀ᵐ θ ∂unitIccMeasure,
      (periodicAntiderivCLM f : ℝ → ℝ) (1 - θ) = -ε * (periodicAntiderivCLM f : ℝ → ℝ) θ := by
  have hf0 : (∫ θ in (0 : ℝ)..1, f θ) = 0 := (mem_meanZeroL2Submodule_iff f).1 hf
  set cf : ℝ := ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..σ, f τ
  have hprim : ∀ θ ∈ Icc (0 : ℝ) 1,
      (∫ τ in (0 : ℝ)..(1 - θ), f τ) = -ε * ∫ τ in (0 : ℝ)..θ, f τ := fun θ hθ ↦ by
    have hcomp : (∫ τ in (0 : ℝ)..(1 - θ), f τ) = ∫ τ in θ..1, f (1 - τ) := by
      have h := (intervalIntegral.integral_comp_sub_left f (1 : ℝ) (a := θ) (b := 1)).symm
      simp only [sub_self] at h; exact h
    have hsplit : (∫ τ in θ..1, f τ) = -∫ τ in (0 : ℝ)..θ, f τ := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sub_of_lp f ⟨le_rfl, zero_le_one⟩ hθ)
        (intervalIntegrable_sub_of_lp f hθ ⟨zero_le_one, le_rfl⟩)
      linarith [hf0]
    rw [hcomp, integral_congr_ae_unitIcc hpar hθ ⟨zero_le_one, le_rfl⟩,
      intervalIntegral.integral_const_mul, hsplit, mul_neg, neg_mul]
  have hconst_zero : (1 + ε) * cf = 0 := by
    rcases hε with rfl | rfl
    · have havg : (∫ θ in (0 : ℝ)..1, periodicAntiderivFun f θ) = 0 := by
        rw [← integral_zero_one_congr_ae_unitIcc (coeFn_periodicAntiderivCLM f)]
        exact (mem_meanZeroL2Submodule_iff _).1 (periodicAntiderivCLM_mem_meanZeroL2Submodule f)
      have href : (∫ θ in (0 : ℝ)..1, periodicAntiderivFun f (1 - θ)) =
          ∫ θ in (0 : ℝ)..1, periodicAntiderivFun f θ := by
        have h := intervalIntegral.integral_comp_sub_left (periodicAntiderivFun f) (1 : ℝ)
          (a := (0 : ℝ)) (b := 1)
        simp only [sub_zero, sub_self] at h; exact h
      have hsum : ∀ θ ∈ uIcc (0 : ℝ) 1,
          periodicAntiderivFun f (1 - θ) + (1 : ℝ) * periodicAntiderivFun f θ =
            -(1 + 1) * cf := fun θ hθ ↦ by
        rw [uIcc_of_le zero_le_one] at hθ
        simp only [periodicAntiderivFun_def, hprim θ hθ, cf]; ring
      have h1 : (∫ θ in (0 : ℝ)..1,
          (periodicAntiderivFun f (1 - θ) + (1 : ℝ) * periodicAntiderivFun f θ)) =
          -(1 + 1) * cf := by rw [intervalIntegral.integral_congr hsum]; simp
      have hcont := continuousOn_periodicAntiderivFun f
      have hcont_ref : ContinuousOn (fun θ ↦ periodicAntiderivFun f (1 - θ)) (Icc 0 1) :=
        hcont.comp (continuousOn_const.sub continuousOn_id)
          fun θ ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
      rw [intervalIntegral.integral_add (hcont_ref.intervalIntegrable_of_Icc zero_le_one)
        ((hcont.intervalIntegrable_of_Icc zero_le_one).const_mul 1),
        intervalIntegral.integral_const_mul, href, havg] at h1
      linarith
    · ring
  have hpt : ∀ θ ∈ Icc (0 : ℝ) 1,
      periodicAntiderivFun f (1 - θ) = -ε * periodicAntiderivFun f θ := fun θ hθ ↦ by
    have h1 : periodicAntiderivFun f (1 - θ) + ε * periodicAntiderivFun f θ = -(1 + ε) * cf := by
      simp only [periodicAntiderivFun_def, hprim θ hθ, cf]; ring
    linarith [hconst_zero]
  have hae_comp := measurePreserving_one_sub_unitIcc.quasiMeasurePreserving.ae_eq_comp
    (coeFn_periodicAntiderivCLM f)
  filter_upwards [hae_comp, coeFn_periodicAntiderivCLM f, ae_mem_unitIcc] with θ h1 h2 hmem
  change (periodicAntiderivCLM f : ℝ → ℝ) (1 - θ) = periodicAntiderivFun f (1 - θ) at h1
  rw [h1, h2, hpt θ hmem]

/-- `periodicAntiderivCLM` is injective on `L²([0, 1])`. -/
theorem periodicAntiderivCLM_injective : Function.Injective periodicAntiderivCLM := by
  intro h₁ h₂ heq
  set h := h₁ - h₂
  have hsub_zero : periodicAntiderivCLM h = 0 := by rw [map_sub, heq, sub_self]
  have hh0 : (periodicAntiderivFun h : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    have hae : (periodicAntiderivFun h : ℝ → ℝ) =ᵐ[unitIccMeasure] 0 := by
      filter_upwards [(coeFn_periodicAntiderivCLM h).symm, Lp.coeFn_zero ℝ 2 unitIccMeasure]
        with θ h1 h2
      rw [h1, hsub_zero, h2]
    have hEq : volume.restrict (Icc (0 : ℝ) 1) = volume.restrict (Ioo (0 : ℝ) 1) :=
      Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1)).symm
    exact hEq ▸ hae
  have hEqOn : EqOn (periodicAntiderivFun h) 0 (Ioo (0 : ℝ) 1) :=
    Measure.eqOn_open_of_ae_eq hh0 isOpen_Ioo
      ((continuousOn_periodicAntiderivFun h).mono Ioo_subset_Icc_self) continuousOn_const
  set ch : ℝ := ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..σ, h τ
  have hprim_const : ∀ θ ∈ Ioo (0 : ℝ) 1, (∫ τ in (0 : ℝ)..θ, h τ) = ch := fun θ hθ ↦ by
    have h0 := hEqOn hθ; simp only [periodicAntiderivFun_def, Pi.zero_apply] at h0; linarith
  have hh_ae_Ioo : (h : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [(intervalIntegrable_zero_one_of_lp h).ae_hasDerivAt_integral] with θ hθ hmem
    have hd1 : HasDerivAt (fun t ↦ ∫ τ in (0 : ℝ)..t, h τ) (h θ) θ :=
      hθ (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hmem) 0 left_mem_uIcc
    have hd2 : HasDerivAt (fun t ↦ ∫ τ in (0 : ℝ)..t, h τ) 0 θ :=
      (hasDerivAt_const θ ch).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hmem.1 hmem.2) hprim_const)
    exact hd1.unique hd2
  exact sub_eq_zero.1 <| Lp.ext <| by
    filter_upwards [ae_unitIcc_of_ae_Ioo hh_ae_Ioo, Lp.coeFn_zero ℝ 2 unitIccMeasure] with θ h1 h2
    rw [h1, h2]

end PeriodicAntideriv

section PeriodicDerivOp

private lemma periodicDeriv_decomp_unique {h₁ h₂ : Lp ℝ 2 unitIccMeasure} {c₁ c₂ : ℝ}
    (heq : periodicAntiderivCLM h₁ + c₁ • Lp.const 2 unitIccMeasure (1 : ℝ) =
      periodicAntiderivCLM h₂ + c₂ • Lp.const 2 unitIccMeasure (1 : ℝ)) :
    h₁ = h₂ ∧ c₁ = c₂ := by
  have hc : c₁ = c₂ := by
    have hin := congrArg (inner ℝ (Lp.const 2 unitIccMeasure (1 : ℝ))) heq
    have h1 : ⟪Lp.const 2 unitIccMeasure (1 : ℝ), periodicAntiderivCLM h₁⟫_ℝ = 0 := by
      rw [inner_const_one_unitIcc]
      exact (mem_meanZeroL2Submodule_iff _).1 (periodicAntiderivCLM_mem_meanZeroL2Submodule h₁)
    have h2 : ⟪Lp.const 2 unitIccMeasure (1 : ℝ), periodicAntiderivCLM h₂⟫_ℝ = 0 := by
      rw [inner_const_one_unitIcc]
      exact (mem_meanZeroL2Submodule_iff _).1 (periodicAntiderivCLM_mem_meanZeroL2Submodule h₂)
    have hone : ⟪Lp.const 2 unitIccMeasure (1 : ℝ), Lp.const 2 unitIccMeasure (1 : ℝ)⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_const_one_unitIcc, one_pow]
    simp only [inner_add_right, inner_smul_right, h1, h2, hone, zero_add, mul_one] at hin
    exact hin
  subst hc
  exact ⟨periodicAntiderivCLM_injective (add_right_cancel heq), rfl⟩

private def periodicDerivDomain : Submodule ℝ (Lp ℝ 2 unitIccMeasure) where
  carrier := {f | ∃ h ∈ meanZeroL2Submodule, ∃ c : ℝ,
    f = periodicAntiderivCLM h + c • Lp.const 2 unitIccMeasure (1 : ℝ)}
  zero_mem' := ⟨0, Submodule.zero_mem _, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨h₁, hh₁, c₁, rfl⟩ ⟨h₂, hh₂, c₂, rfl⟩
    refine ⟨h₁ + h₂, Submodule.add_mem _ hh₁ hh₂, c₁ + c₂, ?_⟩
    rw [map_add, add_smul]; abel
  smul_mem' := by
    rintro a _ ⟨h, hh, c, rfl⟩
    refine ⟨a • h, Submodule.smul_mem _ a hh, a * c, ?_⟩
    rw [smul_add, map_smul, smul_smul]

/-- The weak `1`-periodic derivative operator `𝒟_per : L²([0, 1]) →ₗ.[ℝ] L²([0, 1])` with domain
`{f | ∃ h ∈ meanZeroL2Submodule, ∃ c : ℝ, f = periodicAntiderivCLM h + c • 1}`, mapping
`periodicAntiderivCLM h + c • 1 ↦ h`. -/
def periodicDerivOp : Lp ℝ 2 unitIccMeasure →ₗ.[ℝ] Lp ℝ 2 unitIccMeasure where
  domain := periodicDerivDomain
  toFun :=
    { toFun := fun f ↦ f.2.choose
      map_add' := fun f g ↦ by
        set hf_v := f.2.choose; set hg_v := g.2.choose; set hfg_v := (f + g).2.choose
        obtain ⟨_, cf, hfeq⟩ := f.2.choose_spec
        obtain ⟨_, cg, hgeq⟩ := g.2.choose_spec
        obtain ⟨_, cfg, hfgeq⟩ := (f + g).2.choose_spec
        have hfg : ((f + g : periodicDerivDomain) : Lp ℝ 2 unitIccMeasure) = f.1 + g.1 := rfl
        have heq : periodicAntiderivCLM hfg_v + cfg • Lp.const 2 unitIccMeasure (1 : ℝ) =
            periodicAntiderivCLM (hf_v + hg_v) + (cf + cg) • Lp.const 2 unitIccMeasure 1 := by
          rw [← hfgeq, hfg, hfeq, hgeq, map_add, add_smul]; abel
        exact (periodicDeriv_decomp_unique heq).1
      map_smul' := fun a f ↦ by
        set hf_v := f.2.choose; set haf_v := (a • f).2.choose
        obtain ⟨_, cf, hfeq⟩ := f.2.choose_spec
        obtain ⟨_, caf, hafeq⟩ := (a • f).2.choose_spec
        have haf : ((a • f : periodicDerivDomain) : Lp ℝ 2 unitIccMeasure) = a • f.1 := rfl
        have heq : periodicAntiderivCLM haf_v + caf • Lp.const 2 unitIccMeasure (1 : ℝ) =
            periodicAntiderivCLM (a • hf_v) + (a * cf) • Lp.const 2 unitIccMeasure 1 := by
          rw [← hafeq, haf, hfeq, smul_add, map_smul, smul_smul]
        exact (periodicDeriv_decomp_unique heq).1 }

/-- Membership characterization of `periodicDerivOp.domain`. -/
theorem mem_periodicDerivOp_domain_iff {f : Lp ℝ 2 unitIccMeasure} :
    f ∈ periodicDerivOp.domain ↔ ∃ h ∈ meanZeroL2Submodule, ∃ c : ℝ,
      f = periodicAntiderivCLM h + c • Lp.const 2 unitIccMeasure (1 : ℝ) := Iff.rfl

/-- Every value `periodicDerivOp f` lies in `meanZeroL2Submodule`. -/
theorem periodicDerivOp_mem_meanZeroL2Submodule (f : periodicDerivOp.domain) :
    periodicDerivOp f ∈ meanZeroL2Submodule := f.2.choose_spec.1

/-- Evaluation of `periodicDerivOp` on a decomposed element `periodicAntiderivCLM h + c • 1`. -/
theorem periodicDerivOp_apply_eq {f h : Lp ℝ 2 unitIccMeasure} {c : ℝ}
    (heq : f = periodicAntiderivCLM h + c • Lp.const 2 unitIccMeasure (1 : ℝ))
    (hf : f ∈ periodicDerivOp.domain) : periodicDerivOp ⟨f, hf⟩ = h := by
  obtain ⟨_, _, hfeq⟩ := hf.choose_spec
  exact (periodicDeriv_decomp_unique (hfeq.symm.trans heq)).1

private lemma exists_eq_periodicAntiderivCLM_add_const (f : periodicDerivOp.domain) :
    ∃ c : ℝ, (f : Lp ℝ 2 unitIccMeasure) =
      periodicAntiderivCLM (periodicDerivOp f) + c • Lp.const 2 unitIccMeasure (1 : ℝ) :=
  f.2.choose_spec.2

/-- **Two-sided inversion (right inverse):** `periodicAntiderivCLM h ∈ periodicDerivOp.domain` for
every `h ∈ meanZeroL2Submodule`. -/
theorem periodicAntiderivCLM_mem_periodicDerivOp_domain {h : Lp ℝ 2 unitIccMeasure}
    (hh : h ∈ meanZeroL2Submodule) : periodicAntiderivCLM h ∈ periodicDerivOp.domain :=
  ⟨h, hh, 0, by simp⟩

/-- `periodicDerivOp` is a left inverse of `periodicAntiderivCLM` on `meanZeroL2Submodule`. -/
theorem periodicDerivOp_periodicAntiderivCLM {h : Lp ℝ 2 unitIccMeasure}
    (hh : h ∈ meanZeroL2Submodule) :
    periodicDerivOp ⟨periodicAntiderivCLM h, periodicAntiderivCLM_mem_periodicDerivOp_domain hh⟩ =
      h :=
  periodicDerivOp_apply_eq (c := 0) (by simp) _

/-- **Two-sided inversion (left inverse modulo constants):** for every `f ∈ periodicDerivOp.domain`,
`periodicAntiderivCLM (periodicDerivOp f) = f - (∫ θ in 0..1, f θ) • 1`. -/
theorem periodicAntiderivCLM_periodicDerivOp (f : periodicDerivOp.domain) :
    periodicAntiderivCLM (periodicDerivOp f) =
      (f : Lp ℝ 2 unitIccMeasure) -
        (∫ θ in (0 : ℝ)..1, (f : Lp ℝ 2 unitIccMeasure) θ) • Lp.const 2 unitIccMeasure (1 : ℝ) := by
  obtain ⟨c, hfeq⟩ := exists_eq_periodicAntiderivCLM_add_const f
  have hc : (∫ θ in (0 : ℝ)..1, (f : Lp ℝ 2 unitIccMeasure) θ) = c := by
    rw [← inner_const_one_unitIcc, hfeq, inner_add_right, inner_smul_right, inner_const_one_unitIcc,
      (mem_meanZeroL2Submodule_iff _).1 (periodicAntiderivCLM_mem_meanZeroL2Submodule _),
      real_inner_self_eq_norm_sq, norm_const_one_unitIcc]
    ring
  rw [hc, hfeq, add_sub_cancel_right]

private lemma integral_mul_deriv_of_mem_periodicDerivOp {f : Lp ℝ 2 unitIccMeasure}
    (hf : f ∈ periodicDerivOp.domain) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hper : φ 0 = φ 1) :
    (∫ θ in (0 : ℝ)..1, f θ * deriv φ θ) =
      -∫ θ in (0 : ℝ)..1, (periodicDerivOp ⟨f, hf⟩ : ℝ → ℝ) θ * φ θ := by
  set h' : Lp ℝ 2 unitIccMeasure := periodicDerivOp ⟨f, hf⟩
  have hh0 : (∫ τ in (0 : ℝ)..1, h' τ) = 0 :=
    (mem_meanZeroL2Submodule_iff h').1 (periodicDerivOp_mem_meanZeroL2Submodule ⟨f, hf⟩)
  obtain ⟨c, hfeq⟩ : ∃ c : ℝ,
      f = periodicAntiderivCLM h' + c • Lp.const 2 unitIccMeasure (1 : ℝ) :=
    exists_eq_periodicAntiderivCLM_add_const ⟨f, hf⟩
  set ch : ℝ := ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..σ, h' τ
  have hφd : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hmul_ae : (fun θ ↦ f θ * deriv φ θ) =ᵐ[unitIccMeasure]
      fun θ ↦ deriv φ θ * (∫ τ in (0 : ℝ)..θ, h' τ) + (c - ch) * deriv φ θ := by
    have hae : (f : ℝ → ℝ) =ᵐ[unitIccMeasure] fun θ ↦ (∫ τ in (0 : ℝ)..θ, h' τ) + (c - ch) := by
      rw [hfeq]
      filter_upwards [Lp.coeFn_add (periodicAntiderivCLM h')
          (c • Lp.const 2 unitIccMeasure (1 : ℝ)),
        coeFn_periodicAntiderivCLM h', Lp.coeFn_smul c (Lp.const 2 unitIccMeasure (1 : ℝ)),
        Lp.coeFn_const 2 unitIccMeasure (1 : ℝ)] with θ h1 h2 h3 h4
      have h4' : (Lp.const 2 unitIccMeasure (1 : ℝ) : ℝ → ℝ) θ = 1 := h4
      rw [h1, Pi.add_apply, h2, periodicAntiderivFun_def, h3, Pi.smul_apply, smul_eq_mul, h4']
      dsimp [ch]; ring
    filter_upwards [hae] with θ hθ; rw [hθ]; ring
  have hibp := TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le zero_le_one
    hφ (intervalIntegrable_zero_one_of_lp h')
  simp only [smul_eq_mul, hh0, mul_zero, zero_sub] at hibp
  have hconst_int : (∫ θ in (0 : ℝ)..1, (c - ch) * deriv φ θ) = 0 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hφ.differentiable one_ne_zero x)
        (hφd.intervalIntegrable 0 1), hper, sub_self, mul_zero]
  have hint1 : IntervalIntegrable (fun θ ↦ deriv φ θ * ∫ τ in (0 : ℝ)..θ, h' τ) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      (hφd.continuousOn.mul (continuousOn_primitive_unitIcc h'))
  rw [integral_zero_one_congr_ae_unitIcc hmul_ae,
    intervalIntegral.integral_add hint1 ((hφd.intervalIntegrable 0 1).const_mul (c - ch)),
    hibp, hconst_int, add_zero]
  congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _

/-- **Weak-derivative characterization of `periodicDerivOp`.** An element `f ∈ L²([0, 1])` lies in
`periodicDerivOp.domain` with `periodicDerivOp f = h` if and only if for every `C¹` function
`φ : ℝ → ℝ` with `φ 0 = φ 1`, `∫ θ in 0..1, f θ * deriv φ θ = -∫ θ in 0..1, h θ * φ θ`. -/
theorem mem_periodicDerivOp_domain_and_apply_iff {f h : Lp ℝ 2 unitIccMeasure} :
    (∃ hf : f ∈ periodicDerivOp.domain, periodicDerivOp ⟨f, hf⟩ = h) ↔
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ 0 = φ 1 →
        (∫ θ in (0 : ℝ)..1, f θ * deriv φ θ) = -∫ θ in (0 : ℝ)..1, h θ * φ θ := by
  constructor
  · rintro ⟨hf, rfl⟩ φ hφ hper; exact integral_mul_deriv_of_mem_periodicDerivOp hf hφ hper
  · intro hweak
    have hh : h ∈ meanZeroL2Submodule := by
      rw [mem_meanZeroL2Submodule_iff]
      have h1 := hweak (fun _ ↦ 1) contDiff_const rfl
      simp only [deriv_const', mul_zero, mul_one, intervalIntegral.integral_zero] at h1; linarith
    set g : Lp ℝ 2 unitIccMeasure := f - periodicAntiderivCLM h with hg_def
    have htest : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo (0 : ℝ) 1 →
        (∫ x, deriv ψ x • g x) = 0 := fun ψ hψ_top hψsupp ↦ by
      have hψ : ContDiff ℝ 1 ψ := hψ_top.of_le (by simp)
      have hψ0 : ψ 0 = 0 := by_contra fun hne ↦ (not_lt.2 le_rfl) (hψsupp (subset_tsupport ψ hne)).1
      have hψ1 : ψ 1 = 0 := by_contra fun hne ↦ (not_lt.2 le_rfl) (hψsupp (subset_tsupport ψ hne)).2
      have hJ : (∫ θ in (0 : ℝ)..1, (periodicAntiderivCLM h : ℝ → ℝ) θ * deriv ψ θ) =
          -∫ θ in (0 : ℝ)..1, h θ * ψ θ := by
        simpa [periodicDerivOp_periodicAntiderivCLM hh] using
          integral_mul_deriv_of_mem_periodicDerivOp
            (periodicAntiderivCLM_mem_periodicDerivOp_domain hh) hψ (by rw [hψ0, hψ1])
      have hg_int0 : (∫ θ in (0 : ℝ)..1, deriv ψ θ * g θ) = 0 := by
        have hφd := hψ.continuous_deriv le_rfl
        have hae : (fun θ ↦ deriv ψ θ * g θ) =ᵐ[unitIccMeasure]
            fun θ ↦ f θ * deriv ψ θ - (periodicAntiderivCLM h : ℝ → ℝ) θ * deriv ψ θ := by
          filter_upwards [Lp.coeFn_sub f (periodicAntiderivCLM h)] with θ hθ
          simp only [g, hθ, Pi.sub_apply]; ring
        rw [integral_zero_one_congr_ae_unitIcc hae,
          intervalIntegral.integral_sub
            ((intervalIntegrable_zero_one_of_lp f).mul_continuousOn hφd.continuousOn)
            ((intervalIntegrable_zero_one_of_lp (periodicAntiderivCLM h)).mul_continuousOn
              hφd.continuousOn),
          hweak ψ hψ (by rw [hψ0, hψ1]), hJ, sub_self]
      have hsupp : Function.support (fun x ↦ deriv ψ x • g x) ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦
        hψsupp (tsupport_deriv_subset (subset_tsupport _ fun h0 ↦ hx (by simp [h0])))
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (0 : ℝ) 1)
        (fun x hx ↦ by_contra fun hne ↦ hx (hsupp hne)),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      simpa [smul_eq_mul] using hg_int0
    obtain ⟨c, hc⟩ :=
      (((integrableOn_Icc_of_lp g).mono_set Ioo_subset_Icc_self).locallyIntegrableOn
        ).exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero htest
    have hg_eq : g = c • Lp.const 2 unitIccMeasure (1 : ℝ) := Lp.ext <| by
      filter_upwards [ae_unitIcc_of_ae_Ioo hc, Lp.coeFn_smul c (Lp.const 2 unitIccMeasure (1 : ℝ)),
        Lp.coeFn_const 2 unitIccMeasure (1 : ℝ)] with θ h1 h2 h3
      have h3' : (Lp.const 2 unitIccMeasure (1 : ℝ) : ℝ → ℝ) θ = 1 := h3
      simp only [h1, h2, Pi.smul_apply, smul_eq_mul, h3', mul_one]
    have hfeq : f = periodicAntiderivCLM h + c • Lp.const 2 unitIccMeasure (1 : ℝ) :=
      eq_add_of_sub_eq' (hg_def.symm.trans hg_eq)
    exact ⟨⟨h, hh, c, hfeq⟩, periodicDerivOp_apply_eq hfeq ⟨h, hh, c, hfeq⟩⟩

private lemma mem_periodicDerivOp_domain_of_contDiff_periodic {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hper : φ 0 = φ 1) :
    let hφ_lp : MemLp φ 2 unitIccMeasure := memLp_unitIcc_of_continuous hφ.continuous
    let hφ'_lp : MemLp (deriv φ) 2 unitIccMeasure :=
      memLp_unitIcc_of_continuous (hφ.continuous_deriv le_rfl)
    ∃ hf : hφ_lp.toLp φ ∈ periodicDerivOp.domain,
      periodicDerivOp ⟨hφ_lp.toLp φ, hf⟩ = hφ'_lp.toLp (deriv φ) := by
  intro hφ_lp hφ'_lp
  refine mem_periodicDerivOp_domain_and_apply_iff.2 fun ψ hψ hψper ↦ ?_
  have h1 : (∫ θ in (0 : ℝ)..1, (hφ_lp.toLp φ : ℝ → ℝ) θ * deriv ψ θ) =
      ∫ θ in (0 : ℝ)..1, φ θ * deriv ψ θ := by
    refine integral_zero_one_congr_ae_unitIcc ?_
    filter_upwards [hφ_lp.coeFn_toLp] with θ hθ; rw [hθ]
  have h2 : (∫ θ in (0 : ℝ)..1, (hφ'_lp.toLp (deriv φ) : ℝ → ℝ) θ * ψ θ) =
      ∫ θ in (0 : ℝ)..1, deriv φ θ * ψ θ := by
    refine integral_zero_one_congr_ae_unitIcc ?_
    filter_upwards [hφ'_lp.coeFn_toLp] with θ hθ; rw [hθ]
  have hd_pt : ∀ x, deriv (fun t ↦ φ t * ψ t) x = deriv φ x * ψ x + φ x * deriv ψ x := fun x ↦
    ((hφ.differentiable one_ne_zero x).hasDerivAt.mul
      (hψ.differentiable one_ne_zero x).hasDerivAt).deriv
  have hi1 : IntervalIntegrable (fun x ↦ deriv φ x * ψ x) volume 0 1 :=
    ((hφ.continuous_deriv le_rfl).mul hψ.continuous).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun x ↦ φ x * deriv ψ x) volume 0 1 :=
    (hφ.continuous.mul (hψ.continuous_deriv le_rfl)).intervalIntegrable 0 1
  have hprod := intervalIntegral.integral_deriv_eq_sub (f := fun x ↦ φ x * ψ x)
    (fun x _ ↦ (hφ.differentiable one_ne_zero x).mul (hψ.differentiable one_ne_zero x))
    ((hi1.add hi2).congr fun x _ ↦ (hd_pt x).symm)
  have hd_eq : (∫ θ in (0 : ℝ)..1, deriv (fun x ↦ φ x * ψ x) θ) =
      (∫ θ in (0 : ℝ)..1, deriv φ θ * ψ θ) + ∫ θ in (0 : ℝ)..1, φ θ * deriv ψ θ := by
    rw [intervalIntegral.integral_congr fun x _ ↦ hd_pt x, intervalIntegral.integral_add hi1 hi2]
  rw [hper, hψper, sub_self] at hprod
  rw [h1, h2]; linarith

/-- The domain of `MeasureTheory.periodicDerivOp` is dense in `L²([0, 1])`. -/
theorem dense_periodicDerivOp_domain :
    Dense (periodicDerivOp.domain : Set (Lp ℝ 2 unitIccMeasure)) := by
  let Ω : TopologicalSpace.Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩
  let μΩ : Measure Ω := volume.comap ((↑) : Ω → ℝ)
  have hopen : Topology.IsOpenEmbedding ((↑) : Ω → ℝ) := isOpen_Ioo.isOpenEmbedding_subtypeVal
  have : μΩ.Regular := Measure.Regular.comap' volume hopen
  have hIoo_eq : unitIccMeasure = volume.restrict (Ioo (0 : ℝ) 1) :=
    Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1)).symm
  have hmp : MeasurePreserving ((↑) : Ω → ℝ) μΩ unitIccMeasure := by
    refine ⟨hopen.continuous.measurable, ?_⟩
    rw [hIoo_eq]; exact map_comap_subtype_coe isOpen_Ioo.measurableSet volume
  refine fun f ↦ (Metric.mem_closure_iff).2 fun ε hε ↦ ?_
  have hfΩ : MemLp (fun z : Ω ↦ f z.1) 2 μΩ := (Lp.memLp f).comp_measurePreserving hmp
  obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ := (Metric.mem_closure_iff).1
    (TestFunction.denseRange_toLp (E := ℝ) (Ω := Ω) (F := ℝ) (n := (⊤ : ℕ∞)) (p := 2) (μ := μΩ)
      ENNReal.ofNat_ne_top (hfΩ.toLp _)) ε hε
  have hφ0 : φ 0 = 0 := by
    by_contra h; exact (not_lt.2 le_rfl) (φ.tsupport_subset (subset_tsupport _ h)).1
  have hφ1 : φ 1 = 0 := by
    by_contra h; exact (not_lt.2 le_rfl) (φ.tsupport_subset (subset_tsupport _ h)).2
  have hφ1_cd : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
  have hφ_lp : MemLp (φ : ℝ → ℝ) 2 unitIccMeasure := memLp_unitIcc_of_continuous hφ1_cd.continuous
  obtain ⟨hmem, _⟩ := mem_periodicDerivOp_domain_of_contDiff_periodic hφ1_cd (by rw [hφ0, hφ1])
  refine ⟨hφ_lp.toLp (φ : ℝ → ℝ), hmem, ?_⟩
  have heq_dist : dist f (hφ_lp.toLp (φ : ℝ → ℝ)) =
      dist (hfΩ.toLp _) (TestFunction.toLp 2 μΩ φ) := by
    rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]; congr 1
    rw [eLpNorm_congr_ae ((Lp.coeFn_sub f _).trans (Filter.EventuallyEq.sub .rfl hφ_lp.coeFn_toLp)),
      eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans
        (Filter.EventuallyEq.sub hfΩ.coeFn_toLp (TestFunction.coeFn_toLp φ)))]
    exact (eLpNorm_comp_measurePreserving
      ((Lp.aestronglyMeasurable f).sub hφ_lp.aestronglyMeasurable) hmp).symm
  rwa [heq_dist]

/-- Equivalently, the topological closure of `periodicDerivOp.domain` is `⊤`. -/
theorem topologicalClosure_periodicDerivOp_domain_eq_top :
    periodicDerivOp.domain.topologicalClosure = ⊤ :=
  Submodule.dense_iff_topologicalClosure_eq_top.1 dense_periodicDerivOp_domain

/-- **Skew-adjointness of `periodicDerivOp`:** `periodicDerivOp† = -periodicDerivOp`. -/
theorem adjoint_periodicDerivOp_eq_neg :
    periodicDerivOp† = -periodicDerivOp := by
  have hfa : periodicDerivOp.IsFormalAdjoint (-periodicDerivOp) := fun f g ↦ by
    set g' : periodicDerivOp.domain := ⟨g.1, g.2⟩
    have hf_mem := periodicDerivOp_mem_meanZeroL2Submodule f
    have hg_mem := periodicDerivOp_mem_meanZeroL2Submodule g'
    obtain ⟨cf, hfeq⟩ := exists_eq_periodicAntiderivCLM_add_const f
    obtain ⟨cg, hgeq⟩ := exists_eq_periodicAntiderivCLM_add_const g'
    have hDg : (-periodicDerivOp) g = -periodicDerivOp g' := rfl
    change ⟪periodicDerivOp f, (g' : Lp ℝ 2 unitIccMeasure)⟫_ℝ =
      ⟪(f : Lp ℝ 2 unitIccMeasure), (-periodicDerivOp) g⟫_ℝ
    rw [hDg, hfeq, hgeq, inner_neg_right, inner_add_right, inner_add_left,
      inner_smul_right, inner_smul_left]
    have h1 : ⟪periodicDerivOp f, Lp.const 2 unitIccMeasure (1 : ℝ)⟫_ℝ = 0 := by
      rw [real_inner_comm, inner_const_one_unitIcc]; exact (mem_meanZeroL2Submodule_iff _).1 hf_mem
    have h2 : ⟪Lp.const 2 unitIccMeasure (1 : ℝ), periodicDerivOp g'⟫_ℝ = 0 := by
      rw [inner_const_one_unitIcc]; exact (mem_meanZeroL2Submodule_iff _).1 hg_mem
    rw [h1, h2, mul_zero, add_zero, mul_zero, add_zero,
      real_inner_comm (periodicAntiderivCLM (periodicDerivOp g')) (periodicDerivOp f),
      inner_periodicAntiderivCLM_eq_neg hg_mem hf_mem, real_inner_comm]
  have hle : -periodicDerivOp ≤ periodicDerivOp† := hfa.le_adjoint dense_periodicDerivOp_domain
  have hge : periodicDerivOp† ≤ -periodicDerivOp := by
    have hconst_mem : Lp.const 2 unitIccMeasure (1 : ℝ) ∈ periodicDerivOp.domain :=
      ⟨0, Submodule.zero_mem _, 1, by simp⟩
    have hconst_val : periodicDerivOp ⟨Lp.const 2 unitIccMeasure (1 : ℝ), hconst_mem⟩ = 0 :=
      periodicDerivOp_apply_eq (c := 1) (by simp) hconst_mem
    have key : ∀ y : (periodicDerivOp†).domain,
        ∃ hm : (y : Lp ℝ 2 unitIccMeasure) ∈ periodicDerivOp.domain,
          periodicDerivOp ⟨(y : Lp ℝ 2 unitIccMeasure), hm⟩ = -periodicDerivOp† y := fun y ↦ by
      set w := periodicDerivOp† y
      have hw_mem : w ∈ meanZeroL2Submodule := by
        rw [mem_meanZeroL2Submodule_iff, ← inner_const_one_unitIcc, real_inner_comm]
        simpa [w, hconst_val] using LinearPMap.adjoint_isFormalAdjoint
          dense_periodicDerivOp_domain y ⟨Lp.const 2 unitIccMeasure (1 : ℝ), hconst_mem⟩
      have horth : (y : Lp ℝ 2 unitIccMeasure) + periodicAntiderivCLM w ∈ meanZeroL2Submoduleᗮ := by
        rw [Submodule.mem_orthogonal]; intro h hh
        have hadj := LinearPMap.adjoint_isFormalAdjoint dense_periodicDerivOp_domain y
          ⟨periodicAntiderivCLM h, periodicAntiderivCLM_mem_periodicDerivOp_domain hh⟩
        rw [periodicDerivOp_periodicAntiderivCLM hh] at hadj
        rw [real_inner_comm, inner_add_left, ← hadj,
          inner_periodicAntiderivCLM_eq_neg hw_mem hh, add_neg_cancel]
      let : CompleteSpace (ℝ ∙ Lp.const 2 unitIccMeasure (1 : ℝ)) :=
        FiniteDimensional.completeSpace ℝ _
      rw [meanZeroL2Submodule_eq_orthogonal_const, Submodule.orthogonal_orthogonal,
        Submodule.mem_span_singleton] at horth
      obtain ⟨c, hc⟩ := horth
      have hy_eq : (y : Lp ℝ 2 unitIccMeasure) =
          periodicAntiderivCLM (-w) + c • Lp.const 2 unitIccMeasure (1 : ℝ) := by
        rw [map_neg]; exact eq_add_of_sub_eq' (by simpa [sub_eq_add_neg, add_comm] using hc.symm)
      have hm : (y : Lp ℝ 2 unitIccMeasure) ∈ periodicDerivOp.domain :=
        ⟨-w, Submodule.neg_mem _ hw_mem, c, hy_eq⟩
      exact ⟨hm, periodicDerivOp_apply_eq hy_eq hm⟩
    refine ⟨fun y hy ↦ (key ⟨y, hy⟩).choose, fun a b hab ↦ ?_⟩
    obtain ⟨hm, hval⟩ := key a
    have hb : b = ⟨(a : Lp ℝ 2 unitIccMeasure), hm⟩ := Subtype.ext hab.symm
    change periodicDerivOp† a = -periodicDerivOp b; rw [hb, hval, neg_neg]
  exact LinearPMap.eq_of_le_of_domain_eq hge (le_antisymm hge.1 hle.1)

/-- `MeasureTheory.periodicDerivOp` is a closed operator. -/
theorem isClosed_periodicDerivOp : periodicDerivOp.IsClosed := by
  have hcl : (-periodicDerivOp).IsClosed :=
    adjoint_periodicDerivOp_eq_neg ▸ LinearPMap.adjoint_isClosed dense_periodicDerivOp_domain
  change _root_.IsClosed ((periodicDerivOp.graph : Submodule ℝ _) :
    Set (Lp ℝ 2 unitIccMeasure × Lp ℝ 2 unitIccMeasure))
  have hpre : ((periodicDerivOp.graph : Submodule ℝ _) :
      Set (Lp ℝ 2 unitIccMeasure × Lp ℝ 2 unitIccMeasure)) =
      (fun p : Lp ℝ 2 unitIccMeasure × Lp ℝ 2 unitIccMeasure ↦ (p.1, -p.2)) ⁻¹'
        (((-periodicDerivOp).graph : Submodule ℝ _) : Set _) := by
    ext ⟨x, y⟩; simp only [mem_preimage, SetLike.mem_coe, LinearPMap.mem_graph_iff]
    exact ⟨fun ⟨u, hux, huy⟩ ↦ ⟨⟨u.1, u.2⟩, hux, huy ▸ rfl⟩,
      fun ⟨u, hux, huy⟩ ↦ ⟨⟨u.1, u.2⟩, hux, neg_injective (huy : -periodicDerivOp ⟨u.1, u.2⟩ = -y)⟩⟩
  exact hpre ▸ hcl.preimage (continuous_fst.prodMk continuous_snd.neg)

/-- The nonnegative operator `periodicDerivOp† ∘ periodicDerivOp` (`= -periodicDerivOp²`) on its
maximal composition domain is self-adjoint. -/
theorem isSelfAdjoint_adjointComp_periodicDerivOp :
    IsSelfAdjoint periodicDerivOp.adjointComp :=
  LinearPMap.isSelfAdjoint_adjointComp periodicDerivOp isClosed_periodicDerivOp
    dense_periodicDerivOp_domain

/-- The kernel of `periodicDerivOp` is the one-dimensional subspace `ℝ ∙ 1` of constant
functions. -/
theorem ker_periodicDerivOp :
    periodicDerivOp.ker = ℝ ∙ Lp.const 2 unitIccMeasure (1 : ℝ) := by
  ext f; rw [LinearPMap.mem_ker_iff, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨u, rfl, hzero⟩
    obtain ⟨c, hfeq⟩ := exists_eq_periodicAntiderivCLM_add_const u
    exact ⟨c, by rw [hfeq, hzero, map_zero, zero_add]⟩
  · rintro ⟨c, rfl⟩
    have hf : c • Lp.const 2 unitIccMeasure (1 : ℝ) ∈ periodicDerivOp.domain :=
      ⟨0, Submodule.zero_mem _, c, by simp⟩
    exact ⟨⟨_, hf⟩, rfl, periodicDerivOp_apply_eq (c := c) (by simp) hf⟩

/-- The range of `periodicDerivOp` equals `meanZeroL2Submodule`. -/
theorem range_periodicDerivOp :
    LinearMap.range periodicDerivOp.toFun = meanZeroL2Submodule := by
  ext h; rw [LinearMap.mem_range]
  exact ⟨by rintro ⟨f, rfl⟩; exact periodicDerivOp_mem_meanZeroL2Submodule f,
    fun hh ↦ ⟨⟨periodicAntiderivCLM h, periodicAntiderivCLM_mem_periodicDerivOp_domain hh⟩,
      periodicDerivOp_periodicAntiderivCLM hh⟩⟩

/-- **Parity reversal of `periodicDerivOp`.** If `f ∈ periodicDerivOp.domain` satisfies
`f (1 - θ) = ε * f θ` almost everywhere on `[0, 1]` with `ε ∈ {1, -1}`, then
`(periodicDerivOp f) (1 - θ) = -ε * (periodicDerivOp f) θ` almost everywhere on `[0, 1]`. -/
theorem periodicDerivOp_one_sub_ae_eq (f : periodicDerivOp.domain) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1)
    (hpar : ∀ᵐ θ ∂unitIccMeasure, (f : ℝ → ℝ) (1 - θ) = ε * (f : ℝ → ℝ) θ) :
    ∀ᵐ θ ∂unitIccMeasure,
      (periodicDerivOp f : ℝ → ℝ) (1 - θ) = -ε * (periodicDerivOp f : ℝ → ℝ) θ := by
  have hεsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have href_mem : MemLp (fun θ ↦ (periodicDerivOp f : ℝ → ℝ) (1 - θ)) 2 unitIccMeasure :=
    (Lp.memLp (periodicDerivOp f)).comp_measurePreserving measurePreserving_one_sub_unitIcc
  set h_ref : Lp ℝ 2 unitIccMeasure :=
    href_mem.toLp (fun θ ↦ (periodicDerivOp f : ℝ → ℝ) (1 - θ)) with href_def
  have hweak_ref : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ 0 = φ 1 →
      (∫ θ in (0 : ℝ)..1, (f : ℝ → ℝ) θ * deriv φ θ) =
        -∫ θ in (0 : ℝ)..1, ((-ε • h_ref : Lp ℝ 2 unitIccMeasure) : ℝ → ℝ) θ * φ θ := by
    intro φ hφ hper
    set ψ : ℝ → ℝ := fun θ ↦ φ (1 - θ)
    have hψ : ContDiff ℝ 1 ψ := hφ.comp (contDiff_const.sub contDiff_id)
    have hψd : ∀ θ, deriv ψ θ = -deriv φ (1 - θ) := fun θ ↦ by
      have hd : HasDerivAt ψ (deriv φ (1 - θ) * (0 - 1)) θ :=
        (hφ.differentiable one_ne_zero (1 - θ)).hasDerivAt.comp θ
          ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ))
      simpa using hd.deriv
    have hwf := integral_mul_deriv_of_mem_periodicDerivOp f.2 hψ (by simp [ψ, hper])
    have hL : (∫ θ in (0 : ℝ)..1, (f : ℝ → ℝ) θ * deriv ψ θ) =
        -ε * ∫ θ in (0 : ℝ)..1, (f : ℝ → ℝ) θ * deriv φ θ := by
      have hsub : (∫ θ in (0 : ℝ)..1, (f : ℝ → ℝ) θ * deriv ψ θ) =
          -(∫ θ in (0 : ℝ)..1, (f : ℝ → ℝ) θ * deriv φ (1 - θ)) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun θ _ ↦ by rw [hψd θ]; ring
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun θ ↦ (f : ℝ → ℝ) (1 - θ) * deriv φ θ) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
      simp only [sub_zero, sub_self, sub_sub_cancel] at hcomp
      have hpar_int : (∫ θ in (0 : ℝ)..1, (f : ℝ → ℝ) (1 - θ) * deriv φ θ) =
          ε * ∫ θ in (0 : ℝ)..1, (f : ℝ → ℝ) θ * deriv φ θ := by
        rw [← intervalIntegral.integral_const_mul]
        refine integral_zero_one_congr_ae_unitIcc ?_
        filter_upwards [hpar] with θ hθ; rw [hθ]; ring
      rw [hsub, hcomp, hpar_int]; ring
    have hR : (∫ θ in (0 : ℝ)..1, (periodicDerivOp f : ℝ → ℝ) θ * ψ θ) =
        ∫ θ in (0 : ℝ)..1, (h_ref : ℝ → ℝ) θ * φ θ := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun θ ↦ (periodicDerivOp f : ℝ → ℝ) (1 - θ) * φ θ) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
      simp only [sub_zero, sub_self, sub_sub_cancel] at hcomp
      change (∫ θ in (0 : ℝ)..1, (periodicDerivOp f : ℝ → ℝ) θ * φ (1 - θ)) = _
      rw [hcomp]
      refine integral_zero_one_congr_ae_unitIcc ?_
      filter_upwards [href_mem.coeFn_toLp.symm] with θ hθ; rw [hθ]
    have hR2 : (∫ θ in (0 : ℝ)..1, ((-ε • h_ref : Lp ℝ 2 unitIccMeasure) : ℝ → ℝ) θ * φ θ) =
        -ε * ∫ θ in (0 : ℝ)..1, (h_ref : ℝ → ℝ) θ * φ θ := by
      rw [← intervalIntegral.integral_const_mul]
      refine integral_zero_one_congr_ae_unitIcc ?_
      filter_upwards [Lp.coeFn_smul (-ε) h_ref] with θ hθ
      simp only [hθ, Pi.smul_apply, smul_eq_mul]; ring
    rw [hL, hR] at hwf; rw [hR2]; rcases hε with rfl | rfl <;> linarith
  obtain ⟨hf', heq⟩ := mem_periodicDerivOp_domain_and_apply_iff.2 hweak_ref
  have hh_eq : periodicDerivOp f = -ε • h_ref :=
    (congrArg periodicDerivOp (Subtype.ext rfl : f = ⟨f.1, hf'⟩)).trans heq
  have href_eq : h_ref = -ε • periodicDerivOp f := by rw [hh_eq, smul_smul]; simp [hεsq]
  filter_upwards [href_mem.coeFn_toLp.symm, Lp.coeFn_smul (-ε) (periodicDerivOp f)] with θ h1 h2
  rw [h1, ← href_def, href_eq, h2, Pi.smul_apply, smul_eq_mul]

/-- Concrete witness: the constant class `1` belongs to `ker periodicDerivOp` and does not lie in
`meanZeroL2Submodule`. -/
theorem const_one_mem_ker_periodicDerivOp_and_notMem_meanZero :
    Lp.const 2 unitIccMeasure (1 : ℝ) ∈ periodicDerivOp.ker ∧
      Lp.const 2 unitIccMeasure (1 : ℝ) ∉ meanZeroL2Submodule := by
  refine ⟨ker_periodicDerivOp ▸ Submodule.mem_span_singleton_self _, ?_⟩
  rw [mem_meanZeroL2Submodule_iff, ← inner_const_one_unitIcc, real_inner_self_eq_norm_sq,
    norm_const_one_unitIcc]
  norm_num

/-- Concrete witness: `θ ↦ sin (2πθ)` belongs to `periodicDerivOp.domain ∩ meanZeroL2Submodule`
with nonzero weak periodic derivative `θ ↦ 2π cos (2πθ)`. -/
theorem exists_sin_two_pi_periodicDerivOp_witness :
    ∃ (s : Lp ℝ 2 unitIccMeasure) (hs : s ∈ periodicDerivOp.domain),
      (s : ℝ → ℝ) =ᵐ[unitIccMeasure] (fun θ ↦ Real.sin (2 * Real.pi * θ)) ∧
      s ∈ meanZeroL2Submodule ∧
      ((periodicDerivOp ⟨s, hs⟩ : Lp ℝ 2 unitIccMeasure) : ℝ → ℝ) =ᵐ[unitIccMeasure]
        (fun θ ↦ 2 * Real.pi * Real.cos (2 * Real.pi * θ)) ∧
      periodicDerivOp ⟨s, hs⟩ ≠ 0 := by
  set φ : ℝ → ℝ := fun θ ↦ Real.sin (2 * Real.pi * θ)
  have hφ : ContDiff ℝ 1 φ := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hper : φ 0 = φ 1 := by simp [φ, Real.sin_two_pi]
  have hin : ∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) θ := fun θ ↦ by
    simpa using (hasDerivAt_id θ).const_mul (2 * Real.pi)
  have hderiv : deriv φ = fun θ ↦ 2 * Real.pi * Real.cos (2 * Real.pi * θ) := funext fun θ ↦ by
    have hd : HasDerivAt φ (Real.cos (2 * Real.pi * θ) * (2 * Real.pi)) θ :=
      (Real.hasDerivAt_sin (2 * Real.pi * θ)).comp θ (hin θ)
    rw [hd.deriv]; ring
  have hφ_lp : MemLp φ 2 unitIccMeasure := memLp_unitIcc_of_continuous hφ.continuous
  have hφ'_lp : MemLp (deriv φ) 2 unitIccMeasure :=
    memLp_unitIcc_of_continuous (hφ.continuous_deriv le_rfl)
  obtain ⟨hs, hval⟩ := mem_periodicDerivOp_domain_of_contDiff_periodic hφ hper
  refine ⟨hφ_lp.toLp φ, hs, hφ_lp.coeFn_toLp, ?_, hval ▸ hderiv ▸ hφ'_lp.coeFn_toLp, ?_⟩
  · rw [mem_meanZeroL2Submodule_iff, integral_zero_one_congr_ae_unitIcc hφ_lp.coeFn_toLp]
    have hdF : ∀ θ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ -(Real.cos (2 * Real.pi * t)) / (2 * Real.pi)) (φ θ) θ := fun θ _ ↦ by
      have hcos : HasDerivAt (fun t ↦ Real.cos (2 * Real.pi * t))
          (-Real.sin (2 * Real.pi * θ) * (2 * Real.pi)) θ :=
        (Real.hasDerivAt_cos (2 * Real.pi * θ)).comp θ (hin θ)
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      exact (hcos.neg.div_const (2 * Real.pi)).congr_deriv (by dsimp [φ]; field_simp [hpi])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF (hφ.continuous.intervalIntegrable 0 1)]
    simp [Real.cos_two_pi]
  · intro hzero
    have hae : (fun θ ↦ deriv φ θ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
      have h1 : (fun θ ↦ deriv φ θ) =ᵐ[unitIccMeasure] 0 := by
        filter_upwards [hφ'_lp.coeFn_toLp.symm, Lp.coeFn_zero ℝ 2 unitIccMeasure] with θ ha hb
        rw [ha, ← hval, hzero, hb]
      have hEq : volume.restrict (Icc (0 : ℝ) 1) = volume.restrict (Ioo (0 : ℝ) 1) :=
        Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1)).symm
      exact hEq ▸ h1
    have hhalf := Measure.eqOn_open_of_ae_eq hae isOpen_Ioo
      (hφ.continuous_deriv le_rfl).continuousOn continuousOn_const
      (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
    simp only [hderiv, Pi.zero_apply, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
      Real.cos_pi] at hhalf
    linarith [Real.pi_pos]

end PeriodicDerivOp

end MeasureTheory
