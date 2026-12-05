module

public import PaperLib.Analysis.SchauderFrame.PFrame
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Continuous Approximate Schauder Frames

Weak/Pettis continuous approximate Schauder frames on normed spaces over general measure spaces
`(Ω, μ)`, Hahn--Banach uniqueness of the frame operator, canonical dual frames, the counting-measure
bridge to unconditional discrete approximate frames, and separating positive and negative witnesses.

## Main declarations

* Continuous approximate Schauder frames (`MeasureTheory`):
  `IsContApproxSchauderFrameWith`, `IsContApproxSchauderFrame`,
  `isContApproxSchauderFrameWith_def`, `isContApproxSchauderFrameWith_iff`,
  `IsContApproxSchauderFrameWith.integrable`, `IsContApproxSchauderFrameWith.integral_eq`,
  `IsContApproxSchauderFrameWith.isContApproxSchauderFrame`, `isContApproxSchauderFrame_def`,
  `isContApproxSchauderFrame_iff`, `IsContApproxSchauderFrameWith.unique`,
  `IsContApproxSchauderFrame.frameEquiv`, `IsContApproxSchauderFrame.frameEquiv_spec`,
  `IsContApproxSchauderFrame.frameEquiv_eq`, `IsContApproxSchauderFrameWith.symm_left`,
  `IsContApproxSchauderFrameWith.dual_symm_right`, `IsContApproxSchauderFrameWith.map_equiv`.
* Counting-measure bridge & witnesses (`MeasureTheory`):
  `NormedSpace.IsUnconditionalApproxFrameWith.isContApproxSchauderFrameWith_count`,
  `NormedSpace.IsUnconditionalApproxFrame.isContApproxSchauderFrame_count`,
  `IsContApproxSchauderFrameWith.hasSum_of_count`,
  `isContApproxSchauderFrameWith_count_lp_two_smul`,
  `isContApproxSchauderFrameWith_restrict_Icc`, `not_isContApproxSchauderFrame_zero`,
  `not_isContApproxSchauderFrame_zero_measure`.
-/

public section

open Filter Set Topology TopologicalSpace
open scoped ENNReal

namespace MeasureTheory

section ContinuousApproxSchauderFrame

variable (𝕜 : Type*) {E Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [MeasurableSpace Ω] (μ : Measure Ω)

/-- A family `(a, bDual)` over `(Ω, μ)` is a *continuous approximate Schauder frame* of `E` *with
frame operator* `S : E ≃L[𝕜] E` if `ω ↦ bDual ω x * φ (a ω)` is `μ`-integrable with integral
`φ (S x)` for all `x : E` and `φ : StrongDual 𝕜 E`. -/
def IsContApproxSchauderFrameWith (a : Ω → E) (bDual : Ω → StrongDual 𝕜 E) (S : E ≃L[𝕜] E) :
    Prop := ∀ (x : E) (φ : StrongDual 𝕜 E),
  Integrable (fun ω ↦ bDual ω x * φ (a ω)) μ ∧ ∫ ω, bDual ω x * φ (a ω) ∂μ = φ (S x)

/-- A family `(a, bDual)` is a *continuous approximate Schauder frame* of `E` over `(Ω, μ)` if
`IsContApproxSchauderFrameWith 𝕜 μ a bDual S` holds for some `S : E ≃L[𝕜] E`. -/
def IsContApproxSchauderFrame (a : Ω → E) (bDual : Ω → StrongDual 𝕜 E) : Prop :=
  ∃ S : E ≃L[𝕜] E, IsContApproxSchauderFrameWith 𝕜 μ a bDual S

variable {𝕜 μ} {a : Ω → E} {bDual : Ω → StrongDual 𝕜 E} {S : E ≃L[𝕜] E}

lemma isContApproxSchauderFrameWith_def : IsContApproxSchauderFrameWith 𝕜 μ a bDual S ↔
    ∀ (x : E) (φ : StrongDual 𝕜 E), Integrable (fun ω ↦ bDual ω x * φ (a ω)) μ ∧
      ∫ ω, bDual ω x * φ (a ω) ∂μ = φ (S x) := Iff.rfl

@[simp, grind =] lemma isContApproxSchauderFrameWith_iff :
    IsContApproxSchauderFrameWith 𝕜 μ a bDual S ↔ ∀ (x : E) (φ : StrongDual 𝕜 E),
      Integrable (fun ω ↦ bDual ω x * φ (a ω)) μ ∧ ∫ ω, bDual ω x * φ (a ω) ∂μ = φ (S x) := Iff.rfl

lemma IsContApproxSchauderFrameWith.integrable
    (hf : IsContApproxSchauderFrameWith 𝕜 μ a bDual S) (x : E) (φ : StrongDual 𝕜 E) :
    Integrable (fun ω ↦ bDual ω x * φ (a ω)) μ := (hf x φ).1

lemma IsContApproxSchauderFrameWith.integral_eq
    (hf : IsContApproxSchauderFrameWith 𝕜 μ a bDual S) (x : E) (φ : StrongDual 𝕜 E) :
    ∫ ω, bDual ω x * φ (a ω) ∂μ = φ (S x) := (hf x φ).2

lemma IsContApproxSchauderFrameWith.isContApproxSchauderFrame
    (hf : IsContApproxSchauderFrameWith 𝕜 μ a bDual S) :
    IsContApproxSchauderFrame 𝕜 μ a bDual := ⟨S, hf⟩

lemma isContApproxSchauderFrame_def : IsContApproxSchauderFrame 𝕜 μ a bDual ↔
    ∃ S : E ≃L[𝕜] E, IsContApproxSchauderFrameWith 𝕜 μ a bDual S := Iff.rfl

@[simp, grind =] lemma isContApproxSchauderFrame_iff : IsContApproxSchauderFrame 𝕜 μ a bDual ↔
    ∃ S : E ≃L[𝕜] E, IsContApproxSchauderFrameWith 𝕜 μ a bDual S := Iff.rfl

/-- **Hahn--Banach uniqueness**: the frame operator of a continuous approximate frame is unique. -/
theorem IsContApproxSchauderFrameWith.unique {S₁ S₂ : E ≃L[𝕜] E}
    (h₁ : IsContApproxSchauderFrameWith 𝕜 μ a bDual S₁)
    (h₂ : IsContApproxSchauderFrameWith 𝕜 μ a bDual S₂) : S₁ = S₂ := by
  ext x; exact (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr fun φ ↦
    (h₁.integral_eq x φ).symm.trans (h₂.integral_eq x φ)

/-- The canonical frame operator `E ≃L[𝕜] E` of a continuous approximate Schauder frame. -/
noncomputable def IsContApproxSchauderFrame.frameEquiv
    (hf : IsContApproxSchauderFrame 𝕜 μ a bDual) : E ≃L[𝕜] E := hf.choose

/-- `frameEquiv` witnesses `IsContApproxSchauderFrameWith`. -/
theorem IsContApproxSchauderFrame.frameEquiv_spec (hf : IsContApproxSchauderFrame 𝕜 μ a bDual) :
    IsContApproxSchauderFrameWith 𝕜 μ a bDual hf.frameEquiv := hf.choose_spec

/-- Uniqueness characterization of `IsContApproxSchauderFrame.frameEquiv`. -/
theorem IsContApproxSchauderFrame.frameEquiv_eq (hf : IsContApproxSchauderFrame 𝕜 μ a bDual)
    {S : E ≃L[𝕜] E} (hS : IsContApproxSchauderFrameWith 𝕜 μ a bDual S) :
    hf.frameEquiv = S := hf.frameEquiv_spec.unique hS

/-- Canonical left dual continuous frame `(S⁻¹ ∘ a, bDual)` with identity frame operator. -/
theorem IsContApproxSchauderFrameWith.symm_left
    (hf : IsContApproxSchauderFrameWith 𝕜 μ a bDual S) :
    IsContApproxSchauderFrameWith 𝕜 μ (fun ω ↦ S.symm (a ω)) bDual (.refl 𝕜 E) := fun x φ ↦ by
  simpa only [NormedSpace.dualPrecompCLE_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.refl_apply] using hf x (NormedSpace.dualPrecompCLE S.symm φ)

/-- Canonical right dual continuous frame `(a, dualPrecompCLE S⁻¹ ∘ bDual)` with `.refl 𝕜 E`. -/
theorem IsContApproxSchauderFrameWith.dual_symm_right
    (hf : IsContApproxSchauderFrameWith 𝕜 μ a bDual S) :
    IsContApproxSchauderFrameWith 𝕜 μ a (fun ω ↦ NormedSpace.dualPrecompCLE S.symm (bDual ω))
      (.refl 𝕜 E) := fun x φ ↦ by
  simpa only [NormedSpace.dualPrecompCLE_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.refl_apply] using hf (S.symm x) φ

/-- Transporting `IsContApproxSchauderFrameWith` along `T : E ≃L[𝕜] F`. -/
theorem IsContApproxSchauderFrameWith.map_equiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (hf : IsContApproxSchauderFrameWith 𝕜 μ a bDual S) (T : E ≃L[𝕜] F) :
    IsContApproxSchauderFrameWith 𝕜 μ (fun ω ↦ T (a ω))
      (fun ω ↦ NormedSpace.dualPrecompCLE T.symm (bDual ω)) ((T.symm.trans S).trans T) :=
  fun y ψ ↦ by
    simpa only [NormedSpace.dualPrecompCLE_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply] using
      hf (T.symm y) (NormedSpace.dualPrecompCLE T ψ)

end ContinuousApproxSchauderFrame

section CountingMeasureBridge

private lemma summable_norm_of_summable_rcLike {𝕜 ι : Type*} [RCLike 𝕜] {f : ι → 𝕜}
    (hf : Summable f) : Summable (fun i ↦ ‖f i‖) := by
  refine (((RCLike.reCLM.summable hf).abs).add ((RCLike.imCLM.summable hf).abs)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun i ↦ ?_
  have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split_ifs <;> norm_num
  calc ‖f i‖ = ‖(RCLike.re (f i) : 𝕜) + (RCLike.im (f i) : 𝕜) * RCLike.I‖ := by
        rw [RCLike.re_add_im]
    _ ≤ |RCLike.re (f i)| + |RCLike.im (f i)| * ‖(RCLike.I : 𝕜)‖ := by
        simpa only [RCLike.norm_ofReal, norm_mul] using
          norm_add_le (RCLike.re (f i) : 𝕜) ((RCLike.im (f i) : 𝕜) * RCLike.I)
    _ ≤ |RCLike.re (f i)| + |RCLike.im (f i)| := by
        linarith [mul_le_of_le_one_right (abs_nonneg (RCLike.im (f i))) hI]

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] {a : ι → E} {bDual : ι → StrongDual 𝕜 E}
  {S : E ≃L[𝕜] E}

/-- **Counting-measure bridge**: over `ℝ` or `ℂ`, every unconditional approximate frame over a
measurable-singleton space `ι` is automatically a continuous approximate Schauder frame over
`Measure.count` with the same frame operator `S`. -/
theorem _root_.NormedSpace.IsUnconditionalApproxFrameWith.isContApproxSchauderFrameWith_count
    (hf : NormedSpace.IsUnconditionalApproxFrameWith 𝕜 a bDual S) :
    IsContApproxSchauderFrameWith 𝕜 Measure.count a bDual S := fun x φ ↦ by
  have hhas : HasSum (fun i : ι ↦ bDual i x * φ (a i)) (φ (S x)) := by
    simpa only [Function.comp_def, map_smul, smul_eq_mul] using φ.hasSum (hf.hasSum x)
  have hint : Integrable (fun i : ι ↦ bDual i x * φ (a i)) Measure.count :=
    integrable_count_iff.mpr (summable_norm_of_summable_rcLike hhas.summable)
  refine ⟨hint, ?_⟩
  have hint' : Integrable (fun i : ι ↦ bDual i x * φ (a i)) (Measure.sum Measure.dirac) := by
    rwa [← Measure.count]
  have hhas_int : HasSum (fun i : ι ↦ bDual i x * φ (a i))
      (∫ i, bDual i x * φ (a i) ∂Measure.count) := by
    rw [Measure.count]; simpa only [integral_dirac] using hasSum_integral_measure hint'
  exact hhas_int.unique hhas

/-- Existential form of `isContApproxSchauderFrameWith_count`. -/
theorem _root_.NormedSpace.IsUnconditionalApproxFrame.isContApproxSchauderFrame_count
    (hf : NormedSpace.IsUnconditionalApproxFrame 𝕜 a bDual) :
    IsContApproxSchauderFrame 𝕜 Measure.count a bDual :=
  let ⟨S, hS⟩ := NormedSpace.isUnconditionalApproxFrame_iff.mp hf
  ⟨S, hS.isContApproxSchauderFrameWith_count⟩

/-- Conversely, a continuous approximate Schauder frame over `Measure.count` yields unconditional
weak expansions `HasSum (fun i ↦ bDual i x * φ (a i)) (φ (S x))` for every `x` and `φ`. -/
theorem IsContApproxSchauderFrameWith.hasSum_of_count
    (hf : IsContApproxSchauderFrameWith 𝕜 Measure.count a bDual S) (x : E)
    (φ : StrongDual 𝕜 E) : HasSum (fun i : ι ↦ bDual i x * φ (a i)) (φ (S x)) := by
  have hint' : Integrable (fun i : ι ↦ bDual i x * φ (a i)) (Measure.sum Measure.dirac) := by
    rw [← Measure.count]; exact hf.integrable x φ
  have hraw := hasSum_integral_measure hint'
  rw [← Measure.count, hf.integral_eq x φ] at hraw; simpa only [integral_dirac] using hraw

end CountingMeasureBridge

section ContinuousWitnesses

/-- Infinite-dimensional discrete witness: the `2`-scaled coordinate pair on `lp (fun _ : ℕ ↦ 𝕜) p`
(`1 ≤ p < ∞`) is a continuous approximate Schauder frame over `Measure.count` with `S = 2 • id`. -/
theorem isContApproxSchauderFrameWith_count_lp_two_smul (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    IsContApproxSchauderFrameWith 𝕜 Measure.count (fun n : ℕ ↦ lp.single p n (2 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p n)
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : 𝕜) two_ne_zero)) :=
  (NormedSpace.isUnconditionalApproxFrameWith_lp_two_smul 𝕜 hp
    ).isContApproxSchauderFrameWith_count

/-- Non-discrete Lebesgue witness on `[0, 1]`: `(fun _ ↦ 2, fun _ ↦ id)` on `𝕜` is a continuous
approximate Schauder frame over `volume.restrict (Set.Icc (0 : ℝ) 1)` with `S = 2 • id`. -/
theorem isContApproxSchauderFrameWith_restrict_Icc (𝕜 : Type*) [RCLike 𝕜] :
    IsContApproxSchauderFrameWith 𝕜 (volume.restrict (Set.Icc (0 : ℝ) 1))
      (fun _ : ℝ ↦ (2 : 𝕜)) (fun _ : ℝ ↦ ContinuousLinearMap.id 𝕜 𝕜)
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : 𝕜) two_ne_zero)) := by
  have hvol : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, hvol]; exact ENNReal.one_lt_top⟩
  refine fun x φ ↦ ⟨integrable_const _, ?_⟩
  rw [integral_const, Measure.real, Measure.restrict_apply_univ, hvol, ENNReal.toReal_one,
    one_smul]
  change x * φ (2 : 𝕜) = φ ((2 : 𝕜) * x); rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_comm]

/-- Negative witness: on any nontrivial normed space over `ℝ` or `ℂ`, `(0, 0)` is never a
continuous approximate Schauder frame for any measure `μ`. -/
theorem not_isContApproxSchauderFrame_zero (𝕜 : Type*) {E Ω : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E] [MeasurableSpace Ω] (μ : Measure Ω) :
    ¬ IsContApproxSchauderFrame 𝕜 μ (0 : Ω → E) (0 : Ω → StrongDual 𝕜 E) := by
  rintro ⟨S, hS⟩; obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hSx0 : S x = 0 := (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := 𝕜) (S x)).mpr
    fun φ ↦ by simpa using (hS.integral_eq x φ).symm
  exact hx (S.injective (hSx0.trans S.map_zero.symm))

/-- Negative witness: on any nontrivial normed space over `ℝ` or `ℂ`, no family can form a
continuous approximate Schauder frame with respect to `0 : Measure Ω`. -/
theorem not_isContApproxSchauderFrame_zero_measure (𝕜 : Type*) {E Ω : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E] [MeasurableSpace Ω]
    (a : Ω → E) (bDual : Ω → StrongDual 𝕜 E) :
    ¬ IsContApproxSchauderFrame 𝕜 (0 : Measure Ω) a bDual := by
  rintro ⟨S, hS⟩; obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hSx0 : S x = 0 := (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := 𝕜) (S x)).mpr
    fun φ ↦ by simpa using (hS.integral_eq x φ).symm
  exact hx (S.injective (hSx0.trans S.map_zero.symm))

end ContinuousWitnesses

end MeasureTheory
