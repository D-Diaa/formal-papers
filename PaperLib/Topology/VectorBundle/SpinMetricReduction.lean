/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.FiberBundle.GroupCocycle.Basic
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Four
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.Two
public import TauCeti.Topology.VectorBundle.Riemannian.MetricChange.Between
public import TauCeti.Topology.VectorBundle.SpinStructure

import PaperLib.Topology.FiberBundle.GroupCocycle.Mobius
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Discrete
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.InnerProductSpace.Positive.MetricChange.Orientation
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Topology
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Polar
import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Four
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Kernel
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Basic
import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Compact
import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Covering
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.Algebra.Module.GeneralLinearGroup
import TauCeti.Topology.Algebra.QuadraticForm.RealSpecialOrthogonal
import TauCeti.Topology.FiberBundle.Principal.Basic
import TauCeti.Topology.VectorBundle.OrthonormalFrame.Isometry
import TauCeti.Topology.VectorBundle.OrthonormalFrame.Principal

/-!
# Oriented Frame Double Cover, Polar Reduction, and Topological-Metric Spin Equivalence

This module develops the topological and metric theory of Spin structures on oriented real vector
bundles under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): the central
extension `Spin(m) → SO(m)`, the polar decomposition of `GL_+(E)` and metric-change equivalence of
Spin structures, the Čech `w₂` obstruction class and `H¹(U; ℤ/2)` torsor action on Spin cocycle
lifts, and explicit 2D/4D chiral spinor models.

## Main definitions

* `PaperLib.Topology.VectorBundle.SpinMetricReduction.spinNegOne`: the central sign element
  `-1 ∈ Spin(m)`.
* `PaperLib.Topology.VectorBundle.SpinMetricReduction.PositiveGL`,
  `PaperLib.Topology.VectorBundle.SpinMetricReduction.PosSymmOp`,
  `PaperLib.Topology.VectorBundle.SpinMetricReduction.polarDecompHomeomorph`,
  `PaperLib.Topology.VectorBundle.SpinMetricReduction.SpinGL`: polar decomposition
  `GL_+(E) ≃ₜ SO(E) × Sym^+(E)` and double cover `SpinGL m → GL_+(ℝ^m)`.
* `PaperLib.Topology.VectorBundle.SpinMetricReduction.MetricBundleFiber`,
  `PaperLib.Topology.VectorBundle.SpinMetricReduction.transportSpinStructure`,
  `PaperLib.Topology.VectorBundle.SpinMetricReduction.metricChangeSpinStructureEquiv`:
  Bourguignon–Gauduchon isometric transport of Spin structures across continuous Riemannian metrics.
* `PaperLib.Topology.VectorBundle.SpinMetricReduction.TopologicalCechH2`,
  `PaperLib.Topology.VectorBundle.SpinMetricReduction.w2Class`,
  `PaperLib.Topology.VectorBundle.SpinMetricReduction.SpinLiftClass`: topological Čech `H²`,
  second Stiefel–Whitney obstruction `w₂`, and `H¹(U; ℤ/2)`-torsor on Spin cocycle lifts.
* `PaperLib.Topology.VectorBundle.SpinMetricReduction.chiralClifford2`,
  `PaperLib.Topology.VectorBundle.SpinMetricReduction.spinTwoChiralRep`,
  `PaperLib.Topology.VectorBundle.SpinMetricReduction.chiralClifford4`,
  `PaperLib.Topology.VectorBundle.SpinMetricReduction.spinFourChiralRep`: explicit chiral spinor
  models in dimensions 2 and 4.

## Main results

* `PaperLib.Topology.VectorBundle.SpinMetricReduction.spinToSO_doubleCover_kernelSign_exact`:
  exactness and centrality of `1 → ℤ/2 → Spin(m) → SO(m) → 1`.
* `PaperLib.Topology.VectorBundle.SpinMetricReduction.polarDecomp_metricSpinReduction_equiv`:
  homeomorphic polar decomposition, contractibility of `Sym^+(ℝ^m)`, and metric-change bijection on
  Spin structures.
* `PaperLib.Topology.VectorBundle.SpinMetricReduction.spinStructureCocycle_w2Obstruction_h1Torsor`:
  vanishing of `[w₂]` characterizes Spin cocycle lifts and `H¹(U; ℤ/2)` acts freely and transitively
  on lift classes.
* `PaperLib.Topology.VectorBundle.SpinMetricReduction.dimTwoFourSpinor_chiralQuaternionic_model`:
  Clifford identities and `Spin(2)`/`Spin(4)` equivariance for 2D/4D chiral spinors.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989.
  ISBN 0-691-08542-0.
* J.-P. Bourguignon and P. Gauduchon, *Spineurs, opérateurs de Dirac et variations de métriques*,
  Comm. Math. Phys. 144 (1992), 581–599. DOI: 10.1007/bf02099184.
* T. Friedrich, *Dirac Operators in Riemannian Geometry*, American Mathematical Society, 2000.
  DOI: 10.1090/gsm/025.
-/
public section
noncomputable section
open Bundle CliffordAlgebra InnerProductSpace MulOpposite Topology
open TauCeti (realCliffordForm OrthonormalFrameBundle TopologicalCechH1 specialOrthogonalGroup
  realCliffordFourZeroQuaternionEquiv realSpinFourEquivQuaternionUnitaryProd
  realSpinFourEquivSpecialUnitaryProd IsContinuousGroupCocycle IsContinuousCohomologous
  SpinStructure)
open TauCeti.QuadraticMap (matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm
  matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm_symm_coe)
open scoped InnerProductSpace Quaternion
namespace PaperLib.Topology.VectorBundle.SpinMetricReduction

/-! ## Section 1: Spin-to-SO Central Extension -/
/-- Canonical central sign element `-1` in `Spin(m)`. -/
def spinNegOne (m : ℕ) [NeZero m] : realCliffordSpinGroupZero m :=
  spinGroup.negOne (realCliffordForm m 0) (TauCeti.nondegenerate_realCliffordForm m 0).ne_zero
theorem spinNegOne_def (m : ℕ) [NeZero m] : spinNegOne m = spinGroup.negOne (realCliffordForm m 0)
    (TauCeti.nondegenerate_realCliffordForm m 0).ne_zero := by rfl
theorem spinNegOne_mem_ker_spinToSO (m : ℕ) [NeZero m] :
    spinNegOne m ∈ MonoidHom.ker (spinToSpecialOrthogonal (realCliffordForm m 0)) :=
  spinGroup.negOne_mem_ker_spinToSpecialOrthogonal _ _
@[simp] theorem spinNegOne_ne_one (m : ℕ) [NeZero m] : spinNegOne m ≠ 1 :=
  spinGroup.negOne_ne_one _ _
@[simp] theorem spinNegOne_mul_self (m : ℕ) [NeZero m] : spinNegOne m * spinNegOne m = 1 :=
  spinGroup.negOne_mul_self _ _
/-- The canonical sign element `-1 ∈ Spin(m)` is central in `Spin(m)`. -/
theorem spinNegOne_comm (m : ℕ) [NeZero m] (y : realCliffordSpinGroupZero m) :
    spinNegOne m * y = y * spinNegOne m := Subtype.ext <| by
  change (spinNegOne m : CliffordAlgebra (realCliffordForm m 0)) * y = (y : _) * spinNegOne m
  rw [spinNegOne_def, spinGroup.coe_negOne]; simp
theorem mem_center_of_mem_ker_spinToSO {m : ℕ} [NeZero m] {x : realCliffordSpinGroupZero m}
    (hx : x ∈ MonoidHom.ker (spinToSpecialOrthogonal (realCliffordForm m 0))) :
    x ∈ Subgroup.center (realCliffordSpinGroupZero m) := by
  rcases (mem_ker_spinToSpecialOrthogonal_iff _
    (TauCeti.nondegenerate_realCliffordForm m 0) x).mp hx with rfl | rfl
  exacts [Subgroup.one_mem _, Subgroup.mem_center_iff.mpr fun y ↦ (spinNegOne_comm m y).symm]
/-- Exactness, centrality, kernel, fiber cardinality, and continuity of `Spin(m) → SO(m)`. -/
theorem spinToSO_doubleCover_kernelSign_exact (m : ℕ) [NeZero m] :
    Function.Surjective (spinToSpecialOrthogonal (realCliffordForm m 0)) ∧
    (∀ x : realCliffordSpinGroupZero m,
      x ∈ MonoidHom.ker (spinToSpecialOrthogonal (realCliffordForm m 0)) ↔
        x = 1 ∨ x = spinNegOne m) ∧
    spinNegOne m ≠ 1 ∧ spinNegOne m * spinNegOne m = 1 ∧
    (∀ y : realCliffordSpinGroupZero m, spinNegOne m * y = y * spinNegOne m) ∧
    (realCliffordSpinDoubleCoverZero m).inl (Multiplicative.ofAdd 1) = spinNegOne m ∧
    Function.Injective (realCliffordSpinDoubleCoverZero m).inl ∧
    (realCliffordSpinDoubleCoverZero m).inl.range =
      (realCliffordSpinDoubleCoverZero m).rightHom.ker ∧
    (zmodTwoMulEquivKerSpinToSpecialOrthogonal (realCliffordForm m 0)
      (TauCeti.nondegenerate_realCliffordForm m 0)) (Multiplicative.ofAdd 1) =
      ⟨spinNegOne m, spinNegOne_mem_ker_spinToSO m⟩ ∧
    (∀ g : TauCeti.QuadraticMap.specialOrthogonalGroup (realCliffordForm m 0),
      Nat.card ((realCliffordSpinDoubleCoverZero m).rightHom ⁻¹' {g}) = 2) ∧
    Continuous (realCliffordSpinDoubleCoverZero m).rightHom :=
  ⟨spinToSpecialOrthogonal_surjective_of_posDef _ (TauCeti.posDef_realCliffordForm_zero m),
    mem_ker_spinToSpecialOrthogonal_iff _ (TauCeti.nondegenerate_realCliffordForm m 0),
    spinNegOne_ne_one m, spinNegOne_mul_self m, spinNegOne_comm m,
    realCliffordSpinDoubleCoverZero_inl_ofAdd_one m,
      (realCliffordSpinDoubleCoverZero m).inl_injective,
    (realCliffordSpinDoubleCoverZero m).range_inl_eq_ker_rightHom,
    zmodTwoMulEquivKerSpinToSpecialOrthogonal_apply_ofAdd_one _ _,
    card_fiber_realCliffordSpinDoubleCoverZero_rightHom m,
    continuous_realCliffordSpinDoubleCoverZero_rightHom m⟩

/-! ## Section 2: Polar Decomposition & Metric Spin Reduction -/
private abbrev ESp (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev SOm (m : ℕ) := TauCeti.QuadraticMap.specialOrthogonalGroup (realCliffordForm m 0)
private abbrev Spinm (m : ℕ) := realCliffordSpinGroupZero m
/-- Orientation-preserving linear automorphisms `GL_+(E)`. -/
@[ext] structure PositiveGL (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  /-- Underlying continuous linear equivalence. -/
  toCLE : E ≃L[ℝ] E
  det_pos : 0 < (toCLE : E →L[ℝ] E).det
/-- Strictly positive self-adjoint continuous linear operators `Sym⁺(E)`. -/
@[ext] structure PosSymmOp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  /-- Underlying continuous linear operator. -/
  toCLM : E →L[ℝ] E
  strictPos : IsStrictlyPositive toCLM
section PolarFactorAPI
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
namespace PositiveGL
/-- Underlying continuous linear map of `T`. -/
@[expose] def toCLM (T : PositiveGL E) : E →L[ℝ] E := (T.toCLE : E →L[ℝ] E)
theorem toCLM_def (T : PositiveGL E) : T.toCLM = (T.toCLE : E →L[ℝ] E) := by rfl
theorem toCLM_injective : Function.Injective (toCLM (E := E)) :=
  fun _ _ h ↦ by ext x; exact DFunLike.congr_fun h x
private def toUnit (T : PositiveGL E) : (E →L[ℝ] E)ˣ :=
  ⟨T.toCLE, T.toCLE.symm, by ext; simp, by ext; simp⟩
instance : TopologicalSpace (PositiveGL E) := TopologicalSpace.induced toCLM inferInstance
theorem isEmbedding_toCLM : Topology.IsEmbedding (toCLM (E := E)) := ⟨⟨rfl⟩, toCLM_injective⟩
instance : T2Space (PositiveGL E) := isEmbedding_toCLM.t2Space
end PositiveGL
namespace PosSymmOp
theorem toCLM_injective : Function.Injective (toCLM (E := E)) := fun _ _ h ↦ PosSymmOp.ext h
instance : TopologicalSpace (PosSymmOp E) := TopologicalSpace.induced toCLM inferInstance
theorem isEmbedding_toCLM : Topology.IsEmbedding (toCLM (E := E)) := ⟨⟨rfl⟩, toCLM_injective⟩
instance : T2Space (PosSymmOp E) := isEmbedding_toCLM.t2Space
instance : One (PosSymmOp E) := ⟨⟨1, isStrictlyPositive_one⟩⟩
@[simp] theorem one_toCLM : (1 : PosSymmOp E).toCLM = 1 := by rfl
/-- Straight-line contraction of `PosSymmOp E` onto `1`. -/
def straightLine (t : Set.Icc (0 : ℝ) 1) (P : PosSymmOp E) : PosSymmOp E :=
  ⟨(1 - (t : ℝ)) • P.toCLM + (t : ℝ) • 1, ContinuousLinearMap.convex_setOf_isStrictlyPositive
    P.strictPos isStrictlyPositive_one (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))⟩
@[simp] theorem straightLine_zero (P : PosSymmOp E) {t : Set.Icc (0 : ℝ) 1} (ht : (t : ℝ) = 0) :
    straightLine t P = P := by ext x; simp [straightLine, ht]
@[simp] theorem straightLine_one (P : PosSymmOp E) {t : Set.Icc (0 : ℝ) 1} (ht : (t : ℝ) = 1) :
    straightLine t P = 1 := by ext x; simp [straightLine, ht]
theorem continuous_straightLine :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × PosSymmOp E ↦ straightLine p.1 p.2) :=
  isEmbedding_toCLM.isInducing.continuous_iff.mpr <|
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      ((continuous_induced_dom (f := toCLM)).comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
end PosSymmOp
private def pullbackForm (T : PositiveGL E) := (innerSL ℝ).bilinearComp T.toCLM T.toCLM
private theorem clmOfBilin_pullbackForm (T : PositiveGL E) :
    continuousLinearMapOfBilin (𝕜 := ℝ) (pullbackForm T) = star T.toCLM * T.toCLM := by
  ext u; apply ext_inner_right ℝ; intro v
  simp [pullbackForm, continuousLinearMapOfBilin_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
private theorem pullbackForm_pos (T : PositiveGL E) :
    IsStrictlyPositive (continuousLinearMapOfBilin (𝕜 := ℝ) (pullbackForm T)) :=
  (clmOfBilin_pullbackForm T).symm ▸ Units.isStrictlyPositive_star_mul T.toUnit
/-- The positive symmetric factor `P = CFC.sqrt ((innerSL ℝ).bilinearComp T T)♯`. -/
def positiveFactor (T : PositiveGL E) : PosSymmOp E :=
  ⟨CFC.sqrt (continuousLinearMapOfBilin (𝕜 := ℝ) (pullbackForm T)),
    (clmOfBilin_pullbackForm T).symm ▸ Units.isStrictlyPositive_sqrt_star_mul T.toUnit⟩
theorem positiveFactor_eq_sqrt_star_mul (T : PositiveGL E) :
    (positiveFactor T).toCLM = CFC.sqrt (star T.toCLM * T.toCLM) :=
  congrArg CFC.sqrt (clmOfBilin_pullbackForm T)
private theorem orthogonalFactor_val_eq_polarUnitary (T : PositiveGL E) :
    T.toCLM * (pullbackForm T).metricChangeTransport = (T.toUnit.polarUnitary : E →L[ℝ] E) := by
  rw [← mul_one (T.toUnit.polarUnitary : E →L[ℝ] E),
    ← ContinuousLinearMap.sqrt_mul_metricChangeTransport (pullbackForm_pos T), ← mul_assoc,
    clmOfBilin_pullbackForm]
  exact congrArg (· * _) (Units.polarUnitary_mul_sqrt_star_mul T.toUnit).symm
/-- The special orthogonal factor `Q = T ∘ P⁻¹` via `metricChangeTransport`. -/
def orthogonalFactor (T : PositiveGL E) : specialOrthogonalGroup E :=
  ⟨⟨T.toCLM * (pullbackForm T).metricChangeTransport,
    (orthogonalFactor_val_eq_polarUnitary T).symm ▸ T.toUnit.polarUnitary.2⟩, by
    rw [TauCeti.mem_specialOrthogonalGroup_iff_det_pos]
    change 0 < (T.toCLM * (pullbackForm T).metricChangeTransport).det
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_mul, map_mul]
    exact mul_pos T.det_pos
      (ContinuousLinearMap.det_metricChangeTransport_pos (pullbackForm_pos T))⟩
theorem orthogonalFactor_mul_positiveFactor (T : PositiveGL E) :
    ((orthogonalFactor T : specialOrthogonalGroup E) : E →L[ℝ] E) *
      (positiveFactor T).toCLM = T.toCLM := by
  change (T.toCLM * (pullbackForm T).metricChangeTransport) * _ = _
  rw [orthogonalFactor_val_eq_polarUnitary, positiveFactor_eq_sqrt_star_mul]
  exact Units.polarUnitary_mul_sqrt_star_mul T.toUnit
/-- Assemble a `PositiveGL E` element from `SO(E) × Sym⁺(E)` by multiplication `Q ∘ P`. -/
def polarReconstruct (p : specialOrthogonalGroup E × PosSymmOp E) : PositiveGL E :=
  ⟨ContinuousLinearEquiv.ofUnit (Unitary.toUnits p.1.1 * p.2.strictPos.isUnit.unit), by
    simpa [show ((ContinuousLinearEquiv.ofUnit (Unitary.toUnits p.1.1 *
        p.2.strictPos.isUnit.unit) : E ≃L[ℝ] E) : E →L[ℝ] E) = (p.1 : E →L[ℝ] E) * p.2.toCLM from
      ContinuousLinearMap.ext fun _ ↦ rfl, ContinuousLinearMap.det,
      ContinuousLinearMap.toLinearMap_mul, map_mul,
      TauCeti.mem_specialOrthogonalGroup_iff.mp p.1.2] using p.2.strictPos.det_pos⟩
@[simp] theorem polarReconstruct_toCLM (p : specialOrthogonalGroup E × PosSymmOp E) :
    (polarReconstruct p).toCLM = (p.1 : E →L[ℝ] E) * p.2.toCLM := by ext x; rfl
variable (E) in
/-- Canonical polar decomposition homeomorphism `GL_+(E) ≃ₜ SO(E) × Sym⁺(E)`. -/
def polarDecompHomeomorph : PositiveGL E ≃ₜ specialOrthogonalGroup E × PosSymmOp E where
  toFun T := (orthogonalFactor T, positiveFactor T); invFun := polarReconstruct
  left_inv T := PositiveGL.toCLM_injective (by simp [orthogonalFactor_mul_positiveFactor])
  right_inv := fun ⟨Q, P⟩ ↦
    have hc := (Units.mul_eq_iff_polarUnitary_eq_and_sqrt_star_mul_eq (polarReconstruct
      (Q, P)).toUnit P.strictPos.nonneg (v := Q.1)).mp (polarReconstruct_toCLM (Q, P)).symm
    Prod.ext (Subtype.ext <| (Subtype.ext (orthogonalFactor_val_eq_polarUnitary _)).trans hc.1)
      (PosSymmOp.toCLM_injective ((positiveFactor_eq_sqrt_star_mul _).trans hc.2))
  continuous_toFun :=
    let hC : Continuous (PositiveGL.toCLM (E := E)) := continuous_induced_dom
    ((Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal :
        Topology.IsEmbedding (fun Q : specialOrthogonalGroup E ↦ (Q : E →L[ℝ] E))).isInducing
      |>.continuous_iff.mpr <| hC.mul
      (ContinuousLinearMap.continuousOn_metricChangeTransport.comp_continuous
        (continuous_clm_apply.2 fun u ↦ continuous_clm_apply.2 fun v ↦
          ((ContinuousLinearMap.apply ℝ E u).continuous.comp hC).inner
          ((ContinuousLinearMap.apply ℝ E v).continuous.comp hC)) pullbackForm_pos)).prodMk
    (PosSymmOp.isEmbedding_toCLM.isInducing.continuous_iff.mpr <|
      (CFC.continuousOn_sqrt.comp_continuous ((continuous_star.comp hC).mul hC) fun T ↦
        (Units.isStrictlyPositive_star_mul T.toUnit).nonneg).congr fun T ↦
          (positiveFactor_eq_sqrt_star_mul T).symm)
  continuous_invFun := PositiveGL.isEmbedding_toCLM.isInducing.continuous_iff.mpr <|
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_induced_dom (f := PosSymmOp.toCLM)).comp continuous_snd)
@[simp] theorem polarDecompHomeomorph_apply (T : PositiveGL E) :
    polarDecompHomeomorph E T = (orthogonalFactor T, positiveFactor T) := by rfl
@[simp] theorem polarDecompHomeomorph_symm_apply (p : specialOrthogonalGroup E × PosSymmOp E) :
    (polarDecompHomeomorph E).symm p = polarReconstruct p := by rfl
/-- Uniqueness of the polar decomposition `T = Q * P`. -/
theorem eq_polarDecomp_iff (T : PositiveGL E) (Q : specialOrthogonalGroup E) (P : PosSymmOp E) :
    T.toCLM = (Q : E →L[ℝ] E) * P.toCLM ↔ (Q, P) = polarDecompHomeomorph E T :=
  ⟨fun h ↦ ((polarDecompHomeomorph E).apply_symm_apply (Q, P)).symm.trans <|
    congrArg (polarDecompHomeomorph E) (PositiveGL.toCLM_injective (by simpa using h)).symm,
  fun h ↦ by
    simpa using congrArg PositiveGL.toCLM ((congrArg (polarDecompHomeomorph E).symm h).trans
      ((polarDecompHomeomorph E).symm_apply_apply T)).symm⟩
variable (E) in
/-- Canonical polar retraction `GL_+(E) → SO(E)`. -/
def polarRetract (T : PositiveGL E) : specialOrthogonalGroup E := (polarDecompHomeomorph E T).1
end PolarFactorAPI
private def matrixSOEquivEuclideanSO (m : ℕ) :
    Matrix.specialOrthogonalGroup (Fin m) ℝ ≃ₜ* specialOrthogonalGroup (ESp m) := by
  let L : unitary (ESp m →L[ℝ] ESp m) ≃* (ESp m ≃ₗᵢ[ℝ] ESp m) := Unitary.linearIsometryEquiv
  let toU (A : Matrix.specialOrthogonalGroup (Fin m) ℝ) : Matrix.unitaryGroup (Fin m) ℝ :=
    ⟨A.1, (Matrix.mem_specialOrthogonalGroup_iff.mp A.2).1⟩
  let uIso := Matrix.UnitaryGroup.toLinearIsometryEquiv (ι := Fin m) (𝕜 := ℝ)
  let hom : Matrix.specialOrthogonalGroup (Fin m) ℝ →* specialOrthogonalGroup (ESp m) :=
    ⟨⟨fun A ↦ ⟨L.symm (uIso (toU A)), (TauCeti.mem_specialOrthogonalGroup_iff ..).mpr <| by
        change LinearMap.det (uIso (toU A)).toLinearIsometry.toLinearMap = 1
        rw [Matrix.UnitaryGroup.det_toLinearIsometryEquiv]
        exact (Matrix.mem_specialOrthogonalGroup_iff.mp A.2).2⟩,
      Subtype.ext <| L.injective <| by
        simp only [Subgroup.coe_one, map_one, L.apply_symm_apply]; exact uIso.map_one⟩,
      fun A B ↦ Subtype.ext <| L.injective <| by
        simp only [Subgroup.coe_mul, map_mul,
          L.apply_symm_apply]; exact uIso.map_mul (toU A) (toU B)⟩
  have hbij : Function.Bijective hom := ⟨fun _ _ h ↦ Subtype.ext <|
    congrArg (Subtype.val : Matrix.unitaryGroup (Fin m) ℝ → _) <|
      Matrix.UnitaryGroup.toLinearIsometryEquiv_injective <| by
        simpa [hom, L] using congrArg (fun g : specialOrthogonalGroup _ ↦ L g.1) h, fun Q ↦ by
      obtain ⟨U, hU⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective (ι := Fin m) (L Q.1)
      exact ⟨⟨U.1, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨U.2, by
        simpa [ContinuousLinearMap.det, hU] using (Matrix.UnitaryGroup.det_toLinearIsometryEquiv
          U).symm.trans (hU ▸ TauCeti.mem_specialOrthogonalGroup_iff.mp Q.2)⟩⟩,
        Subtype.ext <| L.injective <| by simpa [hom, L] using hU⟩⟩
  have hemb : Topology.IsEmbedding
      (fun Q : specialOrthogonalGroup (ESp m) ↦ (Q : ESp m →L[ℝ] ESp m)) :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have hcont : Continuous hom := hemb.isInducing.continuous_iff.mpr <|
    (Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv (ι := Fin m) (𝕜 := ℝ)).comp
      (continuous_subtype_val.subtype_mk _)
  have _ : T2Space (specialOrthogonalGroup (ESp m)) := hemb.t2Space
  exact ⟨MulEquiv.ofBijective hom hbij, hcont, Continuous.continuous_symm_of_equiv_compact_to_t2
    (f := (MulEquiv.ofBijective hom hbij).toEquiv) hcont⟩
/-- Canonical topological group isomorphism `SO(ℝᵐ) ≃ₜ* SO(m)`. -/
def soEuclideanEquivRealClifford (m : ℕ) : specialOrthogonalGroup (EuclideanSpace ℝ (Fin m)) ≃ₜ*
    TauCeti.QuadraticMap.specialOrthogonalGroup (realCliffordForm m 0) :=
  (matrixSOEquivEuclideanSO m).symm.trans
    (matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm m)
theorem soEuclideanEquivRealClifford_symm_spinToSO_apply (m : ℕ)
    (γ : realCliffordSpinGroupZero m) (v : Fin m → ℝ) :
    ((soEuclideanEquivRealClifford m).symm (spinToSpecialOrthogonal (realCliffordForm m 0) γ) :
        EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) (WithLp.toLp 2 v) =
      WithLp.toLp 2 (spinVectorAction (realCliffordForm m 0) γ v) := by
  let g := spinToSpecialOrthogonal (realCliffordForm m 0) γ
  let A := (matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm m).symm g
  let uA : Matrix.unitaryGroup (Fin m) ℝ := ⟨A.1, (Matrix.mem_specialOrthogonalGroup_iff.mp A.2).1⟩
  have hL : ((soEuclideanEquivRealClifford m).symm g : _ →L[ℝ] _) (WithLp.toLp 2 v) =
      Matrix.UnitaryGroup.toLinearIsometryEquiv uA (WithLp.toLp 2 v) := by
    change (Unitary.linearIsometryEquiv (𝕜 := ℝ) (Unitary.linearIsometryEquiv.symm _)) _ = _
    rw [MulEquiv.apply_symm_apply]; rfl
  rw [hL, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
    matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm_symm_coe m g]
  apply congrArg (WithLp.toLp 2)
  change Matrix.mulVec (LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin m))
    ((g : (Fin (m + 0) → ℝ) ≃ₗ[ℝ] (Fin (m + 0) → ℝ)) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)))
    ((Pi.basisFun ℝ (Fin m)).repr v) = _
  rw [LinearMap.toMatrix_mulVec_repr]; ext i
  exact (coe_spinToSpecialOrthogonal_apply _ γ v).symm ▸ rfl
/-- The topological double cover `GL̃_+(m, ℝ) ≃ₜ Spin(m) × Sym⁺(m)` over `GL_+(m, ℝ)`. -/
@[ext] structure SpinGL (m : ℕ) [NeZero m] where
  /-- Spin factor in `Spin(m)`. -/
  spin : realCliffordSpinGroupZero m
  /-- Positive symmetric factor in `Sym⁺(ℝᵐ)`. -/
  symm : PosSymmOp (EuclideanSpace ℝ (Fin m))
namespace SpinGL
instance (m : ℕ) [NeZero m] : TopologicalSpace (SpinGL m) :=
  TopologicalSpace.induced (fun x : SpinGL m ↦ (x.spin, x.symm)) inferInstance
/-- Product homeomorphism `GL̃_+(m, ℝ) ≃ₜ Spin(m) × Sym⁺(ℝᵐ)`. -/
def prodHomeomorph (m : ℕ) [NeZero m] :
    SpinGL m ≃ₜ realCliffordSpinGroupZero m × PosSymmOp (EuclideanSpace ℝ (Fin m)) :=
  ⟨⟨fun x ↦ (x.spin, x.symm), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    continuous_induced_dom, continuous_induced_rng.2 continuous_id⟩
instance (m : ℕ) [NeZero m] : T2Space (SpinGL m) := (prodHomeomorph m).isEmbedding.t2Space
/-- Canonical double-cover projection `SpinGL m → PositiveGL (EuclideanSpace ℝ (Fin m))`. -/
def toPositiveGL {m : ℕ} [NeZero m] (x : SpinGL m) : PositiveGL (EuclideanSpace ℝ (Fin m)) :=
  (polarDecompHomeomorph _).symm ((soEuclideanEquivRealClifford m).symm
    ((realCliffordSpinDoubleCoverZero m).rightHom x.spin), x.symm)
theorem continuous_toPositiveGL (m : ℕ) [NeZero m] : Continuous (toPositiveGL (m := m)) :=
  (polarDecompHomeomorph _).continuous_symm.comp <|
    (((soEuclideanEquivRealClifford m).symm.continuous.comp
      ((continuous_realCliffordSpinDoubleCoverZero_rightHom m).comp
        (continuous_fst.comp (prodHomeomorph m).continuous))).prodMk
      (continuous_snd.comp (prodHomeomorph m).continuous))
theorem surjective_toPositiveGL (m : ℕ) [NeZero m] :
    Function.Surjective (toPositiveGL (m := m)) := fun T ↦ by
  obtain ⟨s, hs⟩ := spinToSpecialOrthogonal_surjective_of_posDef (realCliffordForm m 0)
    (TauCeti.posDef_realCliffordForm_zero m) (soEuclideanEquivRealClifford m (polarRetract _ T))
  exact ⟨⟨s, positiveFactor T⟩, by
    rw [toPositiveGL, realCliffordSpinDoubleCoverZero_rightHom, hs,
      ContinuousMulEquiv.symm_apply_apply]; exact (polarDecompHomeomorph _).symm_apply_apply T⟩
theorem card_fiber_toPositiveGL {m : ℕ} [NeZero m] (T : PositiveGL (EuclideanSpace ℝ (Fin m))) :
    Nat.card ((toPositiveGL (m := m)) ⁻¹' {T}) = 2 := by
  let p := (realCliffordSpinDoubleCoverZero m).rightHom
  let eSO := soEuclideanEquivRealClifford m; let φ := polarDecompHomeomorph (ESp m)
  refine (Nat.card_congr (α := (toPositiveGL (m := m)) ⁻¹' {T})
    (β := p ⁻¹' {eSO (polarRetract _ T)}) ⟨fun x ↦ ⟨x.1.spin, by
      rw [Set.mem_preimage, Set.mem_singleton_iff, ← show eSO (polarRetract _ x.1.toPositiveGL) =
        p x.1.spin by rw [polarRetract, toPositiveGL, φ.apply_symm_apply, eSO.apply_symm_apply],
        x.2]⟩, fun s ↦ ⟨⟨s.1, positiveFactor T⟩, by
      rw [Set.mem_preimage, Set.mem_singleton_iff, toPositiveGL, show p s.1 = _ from s.2,
        eSO.symm_apply_apply]; exact φ.symm_apply_apply T⟩, fun ⟨⟨_, _⟩, hx⟩ ↦ by
      have hP := congrArg (fun S ↦ (φ S).2) hx; rw [toPositiveGL, φ.apply_symm_apply] at hP
      subst hP; rfl, fun _ ↦ by ext; rfl⟩).trans
    (card_fiber_realCliffordSpinDoubleCoverZero_rightHom m _)
end SpinGL
/-- A continuous `Spin(m)`-valued local lift of a continuous `SO(m)`-cocycle `g` on `U`. -/
structure ContinuousSpinLocalLift {ι B : Type*} [TopologicalSpace B] (U : ι → Set B) {m : ℕ}
    [NeZero m] (g : ι → ι → B → TauCeti.QuadraticMap.specialOrthogonalGroup
      (realCliffordForm m 0)) where
  /-- Local `Spin(m)`-valued transition family on pairwise overlaps. -/
  val : ι → ι → B → realCliffordSpinGroupZero m
  lift : ∀ i j b, b ∈ U i ∩ U j →
    spinToSpecialOrthogonal (realCliffordForm m 0) (val i j b) = g i j b
  continuousOn : ∀ i j, ContinuousOn (val i j) (U i ∩ U j)
/-- A continuous `Spin(m)`-cocycle lift of a continuous `SO(m)`-cocycle `g` on `U`. -/
@[ext] structure ContinuousSpinCocycleLift {ι B : Type*} [TopologicalSpace B] (U : ι → Set B)
    {m : ℕ} [NeZero m] (g : ι → ι → B → TauCeti.QuadraticMap.specialOrthogonalGroup
      (realCliffordForm m 0)) extends ContinuousSpinLocalLift U g where
  cocycle : IsContinuousGroupCocycle U val
/-- Fiberwise copy of `E` equipped with a continuous Riemannian metric `g`. -/
@[ext] structure MetricBundleFiber {B : Type*} [TopologicalSpace B] (F : Type*) (E : B → Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace (TotalSpace F E)]
    [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] (g : ContinuousRiemannianMetric F E) (b : B) where
  /-- Underlying vector in the fiber `E b`. -/
  toFiber : E b
section MetricFiberAPI
variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
  [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
namespace MetricBundleFiber
variable (g : ContinuousRiemannianMetric F E)
instance (b : B) : AddCommGroup (MetricBundleFiber F E g b) where
  zero := ⟨0⟩; add u v := ⟨u.toFiber + v.toFiber⟩; neg u := ⟨-u.toFiber⟩
  sub u v := ⟨u.toFiber - v.toFiber⟩; nsmul n u := ⟨n • u.toFiber⟩; zsmul z u := ⟨z • u.toFiber⟩
  add_assoc _ _ _ := congrArg mk (add_assoc _ _ _); zero_add _ := congrArg mk (zero_add _)
  add_zero _ := congrArg mk (add_zero _); neg_add_cancel _ := congrArg mk (neg_add_cancel _)
  add_comm _ _ := congrArg mk (add_comm _ _); sub_eq_add_neg _ _ := congrArg mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg mk (zero_nsmul _); nsmul_succ _ _ := congrArg mk (succ_nsmul _ _)
  zsmul_zero' _ := congrArg mk (zero_zsmul _)
  zsmul_succ' n x := congrArg mk (SubNegMonoid.zsmul_succ' n x.toFiber)
  zsmul_neg' n x := congrArg mk (SubNegMonoid.zsmul_neg' n x.toFiber)
instance (b : B) : Module ℝ (MetricBundleFiber F E g b) where
  smul r u := ⟨r • u.toFiber⟩; one_smul _ := congrArg mk (one_smul _ _)
  mul_smul _ _ _ := congrArg mk (mul_smul _ _ _); smul_zero _ := congrArg mk (smul_zero _)
  smul_add _ _ _ := congrArg mk (smul_add _ _ _); add_smul _ _ _ := congrArg mk (add_smul _ _ _)
  zero_smul x := congrArg mk (zero_smul ℝ x.toFiber)
@[simp] theorem toFiber_add (b : B) (u v : MetricBundleFiber F E g b) :
    (u + v).toFiber = u.toFiber + v.toFiber := by rfl
@[simp] theorem toFiber_smul (b : B) (r : ℝ) (u : MetricBundleFiber F E g b) :
    (r • u).toFiber = r • u.toFiber := by rfl
instance (b : B) : TopologicalSpace (MetricBundleFiber F E g b) :=
  TopologicalSpace.induced toFiber inferInstance
instance (b : B) : IsTopologicalAddGroup (MetricBundleFiber F E g b) where
  continuous_add := continuous_induced_rng.2 ((continuous_induced_dom.comp continuous_fst).add
    (continuous_induced_dom.comp continuous_snd))
  continuous_neg := continuous_induced_rng.2
    (continuous_induced_dom (f := toFiber (g := g) (b := b))).neg
instance (b : B) : ContinuousConstSMul ℝ (MetricBundleFiber F E g b) :=
  ⟨fun r ↦ continuous_induced_rng.2 ((continuous_induced_dom (f := toFiber (g := g))).const_smul r)⟩
/-- Inner product core on `MetricBundleFiber F E g b` induced by `g.inner b`. -/
@[expose, instance_reducible]
def metricCore (b : B) : InnerProductSpace.Core ℝ (MetricBundleFiber F E g b) where
  inner u v := g.inner b u.toFiber v.toFiber; conj_inner_symm u v := g.symm b v.toFiber u.toFiber
  re_inner_nonneg u := by rcases eq_or_ne u.toFiber 0 with h0 | hne <;>
    [simp [h0]; exact (g.pos b u.toFiber hne).le]
  add_left _ _ _ := (by simp); smul_left _ _ _ := (by simp)
  definite _ hu := by ext; by_contra hne; exact (g.pos b _ hne).ne' hu
theorem metricCore_cont (b : B) :
    ContinuousAt (fun v : MetricBundleFiber F E g b ↦ (metricCore g b).inner v v) 0 :=
  ContinuousAt.comp (f := toFiber (g := g)) (g.toRiemannianMetric.continuousAt b)
    continuous_induced_dom.continuousAt
theorem metricCore_bnd (b : B) : Bornology.IsVonNBounded ℝ
    {v : MetricBundleFiber F E g b | RCLike.re ((metricCore g b).inner v v) < 1} := by
  let e : E b ≃L[ℝ] MetricBundleFiber F E g b :=
    ⟨⟨⟨⟨mk, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, toFiber, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      continuous_induced_rng.2 continuous_id, continuous_induced_dom⟩
  rw [show {v : MetricBundleFiber F E g b | RCLike.re ((metricCore g b).inner v v) < 1} =
      e '' {w : E b | g.inner b w w < 1} from
    Set.ext fun v ↦ ⟨fun hv ↦ ⟨v.toFiber, hv, rfl⟩, fun ⟨_, hw, h⟩ ↦ h ▸ hw⟩]
  exact (g.isVonNBounded b).image e.toContinuousLinearMap
instance (b : B) : NormedAddCommGroup (MetricBundleFiber F E g b) :=
  (metricCore g b).toNormedAddCommGroupOfTopology (metricCore_cont g b) (metricCore_bnd g b)
instance (b : B) : InnerProductSpace ℝ (MetricBundleFiber F E g b) :=
  InnerProductSpace.ofCoreOfTopology (metricCore g b) (metricCore_cont g b) (metricCore_bnd g b)
@[simp] theorem inner_apply (b : B) (u v : MetricBundleFiber F E g b) :
    ⟪u, v⟫_ℝ = g.inner b u.toFiber v.toFiber := by rfl
instance : TopologicalSpace (TotalSpace F (MetricBundleFiber F E g)) := TopologicalSpace.induced
  (fun p : TotalSpace F (MetricBundleFiber F E g) ↦ (⟨p.proj, p.2.toFiber⟩ : TotalSpace F E))
  inferInstance
/-- Total-space homeomorphism `TotalSpace F (MetricBundleFiber F E g) ≃ₜ TotalSpace F E`. -/
@[expose] def totalSpaceHomeomorph : TotalSpace F (MetricBundleFiber F E g) ≃ₜ TotalSpace F E :=
  ⟨⟨fun p ↦ ⟨p.proj, p.2.toFiber⟩, fun p ↦ ⟨p.proj, ⟨p.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    continuous_induced_dom, continuous_induced_rng.2 continuous_id⟩
end MetricBundleFiber
variable [∀ b, FiniteDimensional ℝ (E b)]
/-- Fiberwise linear isometry `(E_g b) ≃ₗᵢ[ℝ] (E_h b)` induced by metric change. -/
def metricChangeLinearIsometryEquiv (g h : ContinuousRiemannianMetric F E) (b : B) :
    MetricBundleFiber F E g b ≃ₗᵢ[ℝ] MetricBundleFiber F E h b where
  toFun v := ⟨(g.inner b).metricChangeBetween (h.inner b) v.toFiber⟩
  invFun w := ⟨(h.inner b).metricChangeBetween (g.inner b) w.toFiber⟩
  left_inv v := congrArg _ <| ContinuousLinearMap.metricChangeBetween_apply_metricChangeBetween _ _
    (g.isStrictlyPositive_continuousLinearMapOfBilin_inner b)
    (h.isStrictlyPositive_continuousLinearMapOfBilin_inner b) v.toFiber
  right_inv w := congrArg _ <| ContinuousLinearMap.metricChangeBetween_apply_metricChangeBetween _ _
    (h.isStrictlyPositive_continuousLinearMapOfBilin_inner b)
    (g.isStrictlyPositive_continuousLinearMapOfBilin_inner b) w.toFiber
  map_add' _ _ := congrArg _ (map_add _ _ _); map_smul' _ _ := congrArg _ (map_smul _ _ _)
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, MetricBundleFiber.inner_apply, MetricBundleFiber.inner_apply]
    exact g.inner_metricChangeBetween_metricChangeBetween h b v.toFiber v.toFiber
@[simp] theorem metricChangeLinearIsometryEquiv_symm (g h : ContinuousRiemannianMetric F E)
    (b : B) : (metricChangeLinearIsometryEquiv g h b).symm =
      metricChangeLinearIsometryEquiv h g b := by ext v; rfl
private theorem continuous_metricChangeLinearIsometryEquiv (g h : ContinuousRiemannianMetric F E) :
    Continuous (fun p : TotalSpace F (MetricBundleFiber F E g) ↦
      (⟨p.proj, metricChangeLinearIsometryEquiv g h p.proj p.2⟩ :
        TotalSpace F (MetricBundleFiber F E h))) :=
  ((MetricBundleFiber.totalSpaceHomeomorph h).continuous_symm.comp
    ((h.metricChangeBetweenHomeomorph g).continuous_symm.comp
      (MetricBundleFiber.totalSpaceHomeomorph g).continuous)).congr fun p ↦ by
    change (MetricBundleFiber.totalSpaceHomeomorph h).symm
      ((h.metricChangeBetweenHomeomorph g).symm ⟨p.proj, p.2.toFiber⟩) = _
    rw [ContinuousRiemannianMetric.metricChangeBetweenHomeomorph_symm,
      ContinuousRiemannianMetric.metricChangeBetweenHomeomorph_apply]; rfl
/-- Canonical homeomorphism of orthonormal frame bundles induced by metric change. -/
def metricChangeFrameHomeomorph (g h : ContinuousRiemannianMetric F E) (n : ℕ) :
    OrthonormalFrameBundle ℝ F (MetricBundleFiber F E g) (EuclideanSpace ℝ (Fin n)) ≃ₜ
      OrthonormalFrameBundle ℝ F (MetricBundleFiber F E h) (EuclideanSpace ℝ (Fin n)) :=
  OrthonormalFrameBundle.mapHomeomorph (metricChangeLinearIsometryEquiv g h)
    (continuous_metricChangeLinearIsometryEquiv g h)
    (by simpa only [metricChangeLinearIsometryEquiv_symm] using
      continuous_metricChangeLinearIsometryEquiv h g)
/-- Transport a `g`-adapted `TauCeti.SpinStructure` to an `h`-adapted one. -/
@[expose] def transportSpinStructure (g h : ContinuousRiemannianMetric F E) (n : ℕ) [NeZero n]
    (s : SpinStructure F (MetricBundleFiber F E g) n) :
    SpinStructure F (MetricBundleFiber F E h) n where
  P := s.P; topTotal := s.topTotal; topFiber := s.topFiber; act := s.act
  fiberBundle := s.fiberBundle; principal := s.principal
  toFrame p := metricChangeFrameHomeomorph g h n (s.toFrame p)
  continuous_toFrame := (metricChangeFrameHomeomorph g h n).continuous.comp s.continuous_toFrame
  proj_toFrame p := by simp [metricChangeFrameHomeomorph]
  toFrame_smul x p γ v := by
    have hmk (q : OrthonormalFrameBundle ℝ F (MetricBundleFiber F E g) (ESp n)) (w : ESp n) :
        TotalSpace.mk' F (metricChangeFrameHomeomorph g h n q).proj
          ((metricChangeFrameHomeomorph g h n q).frame w) =
          ⟨q.proj, metricChangeLinearIsometryEquiv g h q.proj (q.frame w)⟩ :=
      (congrArg (fun r : OrthonormalFrameBundle ℝ F (MetricBundleFiber F E h) _ ↦
        (⟨r.proj, r.frame w⟩ : TotalSpace F _))
        (OrthonormalFrameBundle.mapHomeomorph_apply ..)).trans
        (OrthonormalFrameBundle.totalSpaceMk_map_frame _ q w)
    dsimp only; rw [hmk, hmk]
    exact congrArg (fun q : TotalSpace F (MetricBundleFiber F E g) ↦
      (⟨q.proj, metricChangeLinearIsometryEquiv g h q.proj q.2⟩ : TotalSpace F _))
      (s.toFrame_smul x p γ v)
theorem transportSpinStructure_transportSpinStructure (g h : ContinuousRiemannianMetric F E)
    (n : ℕ) [NeZero n] (s : SpinStructure F (MetricBundleFiber F E g) n) :
    transportSpinStructure h g n (transportSpinStructure g h n s) = s := by
  cases s with | mk P f c p sm =>
  simp only [transportSpinStructure]; congr 1; funext q
  simp only [metricChangeFrameHomeomorph, OrthonormalFrameBundle.mapHomeomorph_apply,
    OrthonormalFrameBundle.map_map, show (fun b ↦ (metricChangeLinearIsometryEquiv g h b).trans
      (metricChangeLinearIsometryEquiv h g b)) = fun _ ↦ LinearIsometryEquiv.refl ℝ _ from
      funext fun b ↦ LinearIsometryEquiv.ext fun v ↦
        (metricChangeLinearIsometryEquiv g h b).symm_apply_apply v, OrthonormalFrameBundle.map_refl]
/-- Canonical bijection between `g`-adapted and `h`-adapted `TauCeti.SpinStructure`s. -/
@[expose] def metricChangeSpinStructureEquiv (g h : ContinuousRiemannianMetric F E) (n : ℕ)
    [NeZero n] : SpinStructure F (MetricBundleFiber F E g) n ≃
      SpinStructure F (MetricBundleFiber F E h) n :=
  ⟨transportSpinStructure g h n, transportSpinStructure h g n,
    transportSpinStructure_transportSpinStructure g h n,
    transportSpinStructure_transportSpinStructure h g n⟩
@[simp] theorem metricChangeSpinStructureEquiv_apply (g h : ContinuousRiemannianMetric F E)
    (n : ℕ) [NeZero n] (s : SpinStructure F (MetricBundleFiber F E g) n) :
    metricChangeSpinStructureEquiv g h n s = transportSpinStructure g h n s := by rfl
@[simp] theorem metricChangeSpinStructureEquiv_symm_apply (g h : ContinuousRiemannianMetric F E)
    (n : ℕ) [NeZero n] (t : SpinStructure F (MetricBundleFiber F E h) n) :
    (metricChangeSpinStructureEquiv g h n).symm t = transportSpinStructure h g n t := by rfl
/-- Bundled polar-decomposition, `SpinGL` cocycle reduction, and metric-change Spin reduction. -/
theorem polarDecomp_metricSpinReduction_equiv (m : ℕ) [NeZero m]
    (g h : ContinuousRiemannianMetric F E) :
    Nonempty (PositiveGL (EuclideanSpace ℝ (Fin m)) ≃ₜ
      specialOrthogonalGroup (EuclideanSpace ℝ (Fin m)) ×
        PosSymmOp (EuclideanSpace ℝ (Fin m))) ∧
    (∀ (T : PositiveGL (EuclideanSpace ℝ (Fin m)))
      (Q : specialOrthogonalGroup (EuclideanSpace ℝ (Fin m)))
      (P : PosSymmOp (EuclideanSpace ℝ (Fin m))),
      T.toCLM = (Q : _ →L[ℝ] _) * P.toCLM ↔
        (Q, P) = polarDecompHomeomorph (EuclideanSpace ℝ (Fin m)) T) ∧
    (∃ H : Set.Icc (0 : ℝ) 1 × PosSymmOp (EuclideanSpace ℝ (Fin m)) →
        PosSymmOp (EuclideanSpace ℝ (Fin m)),
      Continuous H ∧ (∀ P, H (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, P) = P) ∧
      (∀ P, H (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩, P) = 1)) ∧
    (Continuous (SpinGL.toPositiveGL (m := m)) ∧ Function.Surjective (SpinGL.toPositiveGL (m := m))
      ∧ ∀ T, Nat.card ((SpinGL.toPositiveGL (m := m)) ⁻¹' {T}) = 2) ∧
    Nonempty (SpinStructure F (MetricBundleFiber F E g) m ≃
      SpinStructure F (MetricBundleFiber F E h) m) :=
  ⟨⟨polarDecompHomeomorph _⟩, eq_polarDecomp_iff, ⟨fun p ↦ PosSymmOp.straightLine p.1 p.2,
      PosSymmOp.continuous_straightLine, fun P ↦ PosSymmOp.straightLine_zero P rfl,
      fun P ↦ PosSymmOp.straightLine_one P rfl⟩, ⟨SpinGL.continuous_toPositiveGL m,
      SpinGL.surjective_toPositiveGL m, SpinGL.card_fiber_toPositiveGL⟩,
    ⟨metricChangeSpinStructureEquiv g h m⟩⟩
end MetricFiberAPI

/-! ## Section 3: Čech `w₂` Obstruction & `H¹(M; ℤ/2)` Torsor -/
section CechH2
variable {ι B A : Type*} [CommGroup A]
/-- Čech `2`-coboundary `(δ ε)(i, j, k, b) = ε(j, k, b) * ε(i, k, b)⁻¹ * ε(i, j, b)`. -/
def cechCoboundary2 (ε : ι → ι → B → A) (i j k : ι) (b : B) : A := ε j k b * (ε i k b)⁻¹ * ε i j b
private theorem cechCoboundary2_inv (ε : ι → ι → B → A) (i j k : ι) (b : B) :
    cechCoboundary2 (fun i j b ↦ (ε i j b)⁻¹) i j k b = (cechCoboundary2 ε i j k b)⁻¹ := by
  simp only [cechCoboundary2, mul_inv_rev, inv_inv]; ac_rfl
variable [TopologicalSpace B] [TopologicalSpace A]
/-- Predicate characterizing a continuous Čech `2`-cocycle on `U` with values in `A`. -/
def IsContinuousCechTwoCocycle (U : ι → Set B) (ω : ι → ι → ι → B → A) : Prop :=
  (∀ i j k l b, b ∈ U i ∩ U j ∩ U k ∩ U l →
    ω j k l b * (ω i k l b)⁻¹ * ω i j l b * (ω i j k b)⁻¹ = 1) ∧
  ∀ i j k, ContinuousOn (ω i j k) (U i ∩ U j ∩ U k)
/-- Equivalence relation of differing by a continuous Čech `2`-coboundary on `U`. -/
def IsContinuousCechTwoCohomologous (U : ι → Set B) (ω ω' : ι → ι → ι → B → A) : Prop :=
  ∃ ε : ι → ι → B → A, (∀ i j, ContinuousOn (ε i j) (U i ∩ U j)) ∧
    ∀ i j k b, b ∈ U i ∩ U j ∩ U k → ω' i j k b = ω i j k b * cechCoboundary2 ε i j k b
variable (A) in
/-- Setoid on continuous Čech `2`-cocycles induced by continuous Čech `2`-coboundaries. -/
def continuousCechTwoSetoid [IsTopologicalGroup A] (U : ι → Set B) :
    Setoid {ω : ι → ι → ι → B → A // IsContinuousCechTwoCocycle U ω} :=
  ⟨fun ω ω' ↦ IsContinuousCechTwoCohomologous U ω.1 ω'.1,
    ⟨fun _ ↦ ⟨fun _ _ _ ↦ 1, fun _ _ ↦ continuousOn_const,
      fun _ _ _ _ _ ↦ by simp [cechCoboundary2]⟩,
    fun ⟨ε, hε, h⟩ ↦ ⟨fun i j b ↦ (ε i j b)⁻¹, fun i j ↦ (hε i j).inv, fun i j k b hb ↦ by
      rw [h i j k b hb, cechCoboundary2_inv, mul_inv_cancel_right]⟩,
    fun ⟨ε₁, hε₁, h₁⟩ ⟨ε₂, hε₂, h₂⟩ ↦ ⟨fun i j b ↦ ε₁ i j b * ε₂ i j b,
      fun i j ↦ (hε₁ i j).mul (hε₂ i j), fun i j k b hb ↦ by
      rw [h₂ i j k b hb, h₁ i j k b hb]; simp only [cechCoboundary2, mul_inv_rev]; ac_rfl⟩⟩⟩
variable (A) in
/-- Topological Čech second cohomology group `ČH²(U, A)`. -/
def TopologicalCechH2 [IsTopologicalGroup A] (U : ι → Set B) : Type _ :=
  Quotient (continuousCechTwoSetoid A U)
namespace TopologicalCechH2
theorem one_isContinuousCechTwoCocycle (U : ι → Set B) :
    IsContinuousCechTwoCocycle U (fun _ _ _ _ ↦ (1 : A)) :=
  ⟨fun _ _ _ _ _ ↦ by simp, fun _ _ _ ↦ continuousOn_const⟩
variable [IsTopologicalGroup A] {U : ι → Set B}
/-- Quotient class in `TopologicalCechH2 A U` of a continuous Čech `2`-cocycle. -/
def mk (ω : ι → ι → ι → B → A) (hω : IsContinuousCechTwoCocycle U ω) : TopologicalCechH2 A U :=
  Quotient.mk (continuousCechTwoSetoid A U) ⟨ω, hω⟩
theorem mk_eq_mk_iff {ω ω' : ι → ι → ι → B → A} {hω : IsContinuousCechTwoCocycle U ω}
    {hω' : IsContinuousCechTwoCocycle U ω'} :
    mk ω hω = mk ω' hω' ↔ IsContinuousCechTwoCohomologous U ω ω' := Quotient.eq
instance : One (TopologicalCechH2 A U) := ⟨mk (fun _ _ _ _ ↦ 1) (one_isContinuousCechTwoCocycle U)⟩
theorem one_def : (1 : TopologicalCechH2 A U) =
    mk (fun _ _ _ _ ↦ 1) (one_isContinuousCechTwoCocycle U) := by rfl
theorem mk_eq_one_iff {ω : ι → ι → ι → B → A} {hω : IsContinuousCechTwoCocycle U ω} :
    mk ω hω = 1 ↔ ∃ ε : ι → ι → B → A, (∀ i j, ContinuousOn (ε i j) (U i ∩ U j)) ∧
      ∀ i j k b, b ∈ U i ∩ U j ∩ U k → ω i j k b = cechCoboundary2 ε i j k b := by
  rw [one_def, mk_eq_mk_iff]
  exact ⟨fun ⟨ε, hε, h⟩ ↦ ⟨fun i j b ↦ (ε i j b)⁻¹, fun i j ↦ (hε i j).inv, fun i j k b hb ↦ by
      rw [cechCoboundary2_inv]; exact eq_inv_of_mul_eq_one_left (h i j k b hb).symm⟩,
    fun ⟨ε, hε, h⟩ ↦ ⟨fun i j b ↦ (ε i j b)⁻¹, fun i j ↦ (hε i j).inv, fun i j k b hb ↦ by
      rw [h i j k b hb, cechCoboundary2_inv, mul_inv_cancel]⟩⟩
end TopologicalCechH2
end CechH2
private abbrev MZ2 := Multiplicative (ZMod 2)
private abbrev spinKer (m : ℕ) :=
  MonoidHom.ker (spinToSpecialOrthogonal (realCliffordForm m 0))
private abbrev eZ2 (m : ℕ) [NeZero m] := zmodTwoMulEquivKerSpinToSpecialOrthogonal
  (realCliffordForm m 0) (TauCeti.nondegenerate_realCliffordForm m 0)
private theorem zmodTwo_eq_one_or (z : MZ2) : z = 1 ∨ z = Multiplicative.ofAdd 1 := by
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) z.toAdd with h | h <;>
    [left; right] <;> exact Multiplicative.toAdd.injective h
private theorem zmodTwo_mul_self (z : MZ2) : z * z = 1 := by
  rcases zmodTwo_eq_one_or z with rfl | rfl <;> decide
private theorem zmodTwo_inv (z : MZ2) : z⁻¹ = z := mul_eq_one_iff_inv_eq.mp (zmodTwo_mul_self z)
/-- Canonical embedding `Multiplicative (ZMod 2) →* Spin(m)` onto `{1, spinNegOne m}`. -/
def zmodTwoToSpin (m : ℕ) [NeZero m] : Multiplicative (ZMod 2) →* realCliffordSpinGroupZero m :=
  (realCliffordSpinDoubleCoverZero m).inl
private theorem zmodTwoToSpin_apply (m : ℕ) [NeZero m] (z : MZ2) :
    zmodTwoToSpin m z = (eZ2 m z : Spinm m) := by
  rcases zmodTwo_eq_one_or z with rfl | rfl <;> simp [zmodTwoToSpin, eZ2]
private theorem spinToSO_zmodTwoToSpin (m : ℕ) [NeZero m] (z : MZ2) :
    spinToSpecialOrthogonal (realCliffordForm m 0) (zmodTwoToSpin m z) = 1 :=
  (zmodTwoToSpin_apply m z).symm ▸ (eZ2 m z).2
private theorem zmodTwoToSpin_mul_comm (m : ℕ) [NeZero m] (z : MZ2) (y : Spinm m) :
    zmodTwoToSpin m z * y = y * zmodTwoToSpin m z := (Subgroup.mem_center_iff.mp
  (mem_center_of_mem_ker_spinToSO (MonoidHom.mem_ker.mpr (spinToSO_zmodTwoToSpin m z))) y).symm
private theorem zmodTwoToSpin_inv (m : ℕ) [NeZero m] (z : MZ2) :
    (zmodTwoToSpin m z)⁻¹ = zmodTwoToSpin m z := by rw [← map_inv, zmodTwo_inv]
private def spinKerToZModTwo (m : ℕ) [NeZero m] (x : Spinm m) : MZ2 :=
  let _ := Classical.propDecidable (x ∈ spinKer m)
  if h : x ∈ spinKer m then (eZ2 m).symm ⟨x, h⟩ else 1
private theorem zmodTwoToSpin_spinKerToZModTwo {m : ℕ} [NeZero m] {x : Spinm m}
    (hx : x ∈ spinKer m) : zmodTwoToSpin m (spinKerToZModTwo m x) = x := by
  rw [spinKerToZModTwo]; split_ifs; rw [zmodTwoToSpin_apply, MulEquiv.apply_symm_apply]
private theorem continuousOn_spinKerToZModTwo {X : Type*} [TopologicalSpace X] {S : Set X} {m : ℕ}
    [NeZero m] {f : X → Spinm m} (hf : ContinuousOn f S) (hmem : ∀ b ∈ S, f b ∈ spinKer m) :
    ContinuousOn (fun b ↦ spinKerToZModTwo m (f b)) S := by
  classical
  have _ : Finite (spinKer m) := Finite.of_equiv _ (eZ2 m).toEquiv
  rw [continuousOn_iff_continuous_domRestrict, show S.domRestrict (fun b ↦ spinKerToZModTwo m (f b))
    = fun b : S ↦ (eZ2 m).symm ⟨f b.1, hmem b.1 b.2⟩ from funext fun b ↦ by
      dsimp only [Set.domRestrict_apply, spinKerToZModTwo]
      split_ifs with h <;> [rfl; exact absurd (hmem b.1 b.2) h]]
  exact continuous_of_discreteTopology.comp
    ((continuousOn_iff_continuous_domRestrict.mp hf).subtype_mk _)
section W2AndTorsor
variable {ι B : Type*} [TopologicalSpace B] {U : ι → Set B} {m : ℕ} [NeZero m]
  {g : ι → ι → B → TauCeti.QuadraticMap.specialOrthogonalGroup (realCliffordForm m 0)}
/-- The Čech `2`-cocycle `w₂(gl)` on triple overlaps `U i ∩ U j ∩ U k`. -/
def w2Cocycle (gl : ContinuousSpinLocalLift U g) (i j k : ι) (b : B) : Multiplicative (ZMod 2) :=
  spinKerToZModTwo m (gl.val j k b * gl.val i j b * (gl.val i k b)⁻¹)
private theorem gl_triple_mem_ker (hg : IsContinuousGroupCocycle U g)
    (gl : ContinuousSpinLocalLift U g) {i j k : ι} {b : B} (hb : b ∈ U i ∩ U j ∩ U k) :
    gl.val j k b * gl.val i j b * (gl.val i k b)⁻¹ ∈ spinKer m := by
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, gl.lift j k b ⟨hb.1.2, hb.2⟩,
    gl.lift i j b hb.1, gl.lift i k b ⟨hb.1.1, hb.2⟩, hg.mul_eq i j k b hb, mul_inv_cancel]
theorem w2Cocycle_eq_of_mem (hg : IsContinuousGroupCocycle U g) (gl : ContinuousSpinLocalLift U g)
    {i j k : ι} {b : B} (hb : b ∈ U i ∩ U j ∩ U k) :
    zmodTwoToSpin m (w2Cocycle gl i j k b) = gl.val j k b * gl.val i j b * (gl.val i k b)⁻¹ :=
  zmodTwoToSpin_spinKerToZModTwo (gl_triple_mem_ker hg gl hb)
theorem w2Cocycle_isContinuousCechTwoCocycle (hg : IsContinuousGroupCocycle U g)
    (gl : ContinuousSpinLocalLift U g) : IsContinuousCechTwoCocycle U (w2Cocycle gl) := by
  refine ⟨fun i j k l b hb ↦ ?_, fun i j k ↦ continuousOn_spinKerToZModTwo
    ((((gl.continuousOn j k).mono (Set.inter_subset_inter_left _ Set.inter_subset_right)).mul
      ((gl.continuousOn i j).mono Set.inter_subset_left)).mul
      ((gl.continuousOn i k).mono (Set.inter_subset_inter_left _ Set.inter_subset_left)).inv)
    (fun _ ↦ gl_triple_mem_ker hg gl)⟩
  have hsq (z : MZ2) : zmodTwoToSpin m z * zmodTwoToSpin m z = 1 := by
    rw [← map_mul, zmodTwo_mul_self, map_one]
  apply (realCliffordSpinDoubleCoverZero m).inl_injective
  simp only [show (realCliffordSpinDoubleCoverZero m).inl = zmodTwoToSpin m from rfl, map_mul,
    zmodTwo_inv, map_one, w2Cocycle_eq_of_mem hg gl ⟨⟨hb.1.1.2, hb.1.2⟩, hb.2⟩,
    w2Cocycle_eq_of_mem hg gl ⟨⟨hb.1.1.1, hb.1.2⟩, hb.2⟩,
    w2Cocycle_eq_of_mem hg gl ⟨⟨hb.1.1.1, hb.1.1.2⟩, hb.2⟩, w2Cocycle_eq_of_mem hg gl hb.1]
  have h1 (y) := w2Cocycle_eq_of_mem hg gl hb.1 ▸ zmodTwoToSpin_mul_comm m (w2Cocycle gl i j k b) y
  have h2 (y) := w2Cocycle_eq_of_mem hg gl ⟨⟨hb.1.1.1, hb.1.1.2⟩, hb.2⟩ ▸
    zmodTwoToSpin_mul_comm m (w2Cocycle gl i j l b) y
  have h3 := w2Cocycle_eq_of_mem hg gl ⟨⟨hb.1.1.1, hb.1.2⟩, hb.2⟩ ▸ hsq (w2Cocycle gl i k l b)
  have h4 := w2Cocycle_eq_of_mem hg gl hb.1 ▸ hsq (w2Cocycle gl i j k b)
  set a := gl.val i j b; set b' := gl.val j k b; set c := gl.val k l b
  set d := gl.val i k b; set e := gl.val j l b; set f := gl.val i l b
  have hrel : (b' * a * d⁻¹) * (c * d * f⁻¹) = (c * b' * e⁻¹) * (e * a * f⁻¹) :=
    mul_right_cancel (b := f) <| by
      rw [show (b' * a * d⁻¹) * (c * d * f⁻¹) * f = (b' * a * d⁻¹) * c * d by simp [mul_assoc],
        h1 c]; simp [mul_assoc]
  rw [show (c * b' * e⁻¹) * (c * d * f⁻¹) * (e * a * f⁻¹) * (b' * a * d⁻¹) =
      ((c * b' * e⁻¹) * (e * a * f⁻¹)) * ((c * d * f⁻¹) * (b' * a * d⁻¹)) by
        rw [mul_assoc (c * b' * e⁻¹), ← h2 (c * d * f⁻¹)]; simp only [mul_assoc],
    ← hrel, mul_assoc (b' * a * d⁻¹), ← mul_assoc (c * d * f⁻¹), h3, one_mul, h4]
/-- The Čech second cohomology class `[w₂(g)] ∈ H²(U; ℤ/2)` of a local `Spin(m)`-lift `gl`. -/
def w2Class (hg : IsContinuousGroupCocycle U g) (gl : ContinuousSpinLocalLift U g) :
    TopologicalCechH2 (Multiplicative (ZMod 2)) U :=
  TopologicalCechH2.mk (w2Cocycle gl) (w2Cocycle_isContinuousCechTwoCocycle hg gl)
/-- Relifting `gl i j ↦ ε i j * gl i j` changes `w₂(gl)` by the Čech coboundary `δ ε`. -/
theorem w2Cocycle_relift_eq (hg : IsContinuousGroupCocycle U g)
    (gl gl' : ContinuousSpinLocalLift U g) (ε : ι → ι → B → Multiplicative (ZMod 2))
    (hrel : ∀ i j b, b ∈ U i ∩ U j → gl'.val i j b = zmodTwoToSpin m (ε i j b) * gl.val i j b)
    {i j k : ι} {b : B} (hb : b ∈ U i ∩ U j ∩ U k) :
    w2Cocycle gl' i j k b = w2Cocycle gl i j k b * cechCoboundary2 ε i j k b := by
  apply (realCliffordSpinDoubleCoverZero m).inl_injective
  simp only [show (realCliffordSpinDoubleCoverZero m).inl = zmodTwoToSpin m from rfl, map_mul,
    w2Cocycle_eq_of_mem hg gl' hb, w2Cocycle_eq_of_mem hg gl hb, hrel j k b ⟨hb.1.2, hb.2⟩,
    hrel i j b hb.1, hrel i k b ⟨hb.1.1, hb.2⟩, cechCoboundary2, mul_inv_rev, zmodTwoToSpin_inv,
    zmodTwo_inv]
  have hP := Subgroup.mem_center_iff.mp
    (mem_center_of_mem_ker_spinToSO (gl_triple_mem_ker hg gl hb))
  have hc (z : MZ2) (y : Spinm m) := zmodTwoToSpin_mul_comm m z y
  set zjk := zmodTwoToSpin m (ε j k b); set zij := zmodTwoToSpin m (ε i j b)
  set zik := zmodTwoToSpin m (ε i k b)
  set a := gl.val j k b; set b' := gl.val i j b; set c := gl.val i k b
  calc zjk * a * (zij * b') * (c⁻¹ * zik)
      = zjk * (a * zij) * b' * (c⁻¹ * zik) := by simp only [mul_assoc]
    _ = zjk * zij * ((a * b' * c⁻¹) * zik) := by rw [← hc (ε i j b) a]; simp only [mul_assoc]; rfl
    _ = (zjk * zik * zij) * (a * b' * c⁻¹) := by
        rw [← hc (ε i k b) (a * b' * c⁻¹), ← mul_assoc (zjk * zij), mul_assoc zjk,
          ← hc (ε i k b) zij]; simp only [mul_assoc]; rfl
    _ = _ := hP _
/-- The cohomology class `w2Class hg gl` is independent of the choice of local lifts `gl`. -/
theorem w2Class_eq_of_localLifts (hg : IsContinuousGroupCocycle U g)
    (gl gl' : ContinuousSpinLocalLift U g) : w2Class hg gl' = w2Class hg gl := by
  have hmem (i j b) (hb : b ∈ U i ∩ U j) : gl.val i j b * (gl'.val i j b)⁻¹ ∈ spinKer m := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, gl.lift i j b hb, gl'.lift i j b hb, mul_inv_cancel]
  exact TopologicalCechH2.mk_eq_mk_iff.mpr
    ⟨fun i j b ↦ spinKerToZModTwo m (gl.val i j b * (gl'.val i j b)⁻¹), fun i j ↦
      continuousOn_spinKerToZModTwo ((gl.continuousOn i j).mul (gl'.continuousOn i j).inv)
        (hmem i j), fun i j k b hb ↦ w2Cocycle_relift_eq hg gl' gl _ (fun i j b hb ↦ by
        rw [zmodTwoToSpin_spinKerToZModTwo (hmem i j b hb), inv_mul_cancel_right]) hb⟩
/-- **Exact Čech `w₂` obstruction theorem**. -/
theorem nonempty_spinCocycleLift_iff_w2Class_eq_one (hg : IsContinuousGroupCocycle U g)
    (gl : ContinuousSpinLocalLift U g) :
    Nonempty (ContinuousSpinCocycleLift U g) ↔ w2Class hg gl = 1 :=
  ⟨fun ⟨S⟩ ↦ by
    rw [w2Class_eq_of_localLifts hg S.toContinuousSpinLocalLift gl, w2Class,
      TopologicalCechH2.mk_eq_one_iff]
    exact ⟨fun _ _ _ ↦ 1, fun _ _ ↦ continuousOn_const, fun i j k b hb ↦
      (realCliffordSpinDoubleCoverZero m).inl_injective <| by
        simp only [show (realCliffordSpinDoubleCoverZero m).inl = zmodTwoToSpin m from rfl,
          w2Cocycle_eq_of_mem hg S.toContinuousSpinLocalLift hb, S.cocycle.mul_eq i j k b hb,
          mul_inv_cancel, cechCoboundary2, inv_one, mul_one, map_one]⟩,
  fun hw1 ↦ by
    obtain ⟨ε, hε_c, hε_eq⟩ := TopologicalCechH2.mk_eq_one_iff.mp hw1
    let gl' : ContinuousSpinLocalLift U g :=
      ⟨fun i j b ↦ (zmodTwoToSpin m (ε i j b))⁻¹ * gl.val i j b, fun i j b hb ↦ by
        rw [map_mul, map_inv, spinToSO_zmodTwoToSpin, inv_one, one_mul, gl.lift i j b hb],
        fun i j ↦ (continuous_of_discreteTopology.comp_continuousOn (hε_c i j)).inv.mul
          (gl.continuousOn i j)⟩
    refine ⟨⟨gl', TauCeti.isContinuousGroupCocycle_iff.mpr ⟨fun i j k b hb ↦ mul_inv_eq_one.mp ?_,
      gl'.continuousOn⟩⟩⟩
    rw [← w2Cocycle_eq_of_mem hg gl' hb, w2Cocycle_relift_eq hg gl gl' (fun i j b ↦ (ε i j b)⁻¹)
      (fun _ _ _ _ ↦ by simp [gl', map_inv]) hb, hε_eq i j k b hb, cechCoboundary2_inv,
      mul_inv_cancel, map_one]⟩
/-- Gauge-equivalence of `Spin(m)`-cocycle lifts of `g` via a continuous `0`-cochain over `1`. -/
def IsSpinLiftCohomologous (U : ι → Set B) (s₁ s₂ : ContinuousSpinCocycleLift U g) : Prop :=
  ∃ h : ι → B → realCliffordSpinGroupZero m, (∀ i, ContinuousOn (h i) (U i)) ∧
    (∀ i b, b ∈ U i → spinToSpecialOrthogonal (realCliffordForm m 0) (h i b) = 1) ∧
    ∀ i j b, b ∈ U i ∩ U j → s₂.val i j b = (h j b)⁻¹ * s₁.val i j b * h i b
private theorem isSpinLiftCohomologous_of_eqOn {s₁ s₂ : ContinuousSpinCocycleLift U g}
    (h : ∀ i j b, b ∈ U i ∩ U j → s₂.val i j b = s₁.val i j b) : IsSpinLiftCohomologous U s₁ s₂ :=
  ⟨fun _ _ ↦ 1, fun _ ↦ continuousOn_const, fun _ _ _ ↦ map_one _,
    fun i j b hb ↦ by simpa using h i j b hb⟩
variable (U g) in
/-- Setoid on continuous `Spin(m)`-cocycle lifts induced by gauge equivalence. -/
def spinLiftSetoid : Setoid (ContinuousSpinCocycleLift U g) :=
  ⟨IsSpinLiftCohomologous U, ⟨fun _ ↦ isSpinLiftCohomologous_of_eqOn fun _ _ _ _ ↦ rfl,
    fun ⟨h, hc, hl, heq⟩ ↦ ⟨fun i b ↦ (h i b)⁻¹, fun i ↦ (hc i).inv, fun i b hb ↦ by
      rw [map_inv, hl i b hb, inv_one], fun i j b hb ↦ by simp [heq i j b hb, mul_assoc]⟩,
    fun ⟨h₁, hc₁, hl₁, heq₁⟩ ⟨h₂, hc₂, hl₂, heq₂⟩ ↦ ⟨fun i b ↦ h₁ i b * h₂ i b,
      fun i ↦ (hc₁ i).mul (hc₂ i), fun i b hb ↦ by rw [map_mul, hl₁ i b hb, hl₂ i b hb, mul_one],
      fun i j b hb ↦ by simp [heq₂ i j b hb, heq₁ i j b hb, mul_assoc]⟩⟩⟩
variable (U g) in
/-- Equivalence classes of `Spin(m)`-cocycle lifts of `g`. -/
def SpinLiftClass : Type _ := Quotient (spinLiftSetoid U g)
namespace SpinLiftClass
/-- Gauge equivalence class of a continuous `Spin(m)`-cocycle lift. -/
def mk (s : ContinuousSpinCocycleLift U g) : SpinLiftClass U g := Quotient.mk (spinLiftSetoid U g) s
theorem mk_eq_mk_iff {s₁ s₂ : ContinuousSpinCocycleLift U g} :
    mk s₁ = mk s₂ ↔ IsSpinLiftCohomologous U s₁ s₂ := Quotient.eq
theorem ind {motive : SpinLiftClass U g → Prop} (h : ∀ s, motive (mk s)) (x : SpinLiftClass U g) :
    motive x := Quotient.ind h x
/-- Descend a gauge-invariant function on `Spin(m)`-cocycle lifts to `SpinLiftClass U g`. -/
def lift {α : Sort*} (f : ContinuousSpinCocycleLift U g → α)
    (hf : ∀ s₁ s₂, IsSpinLiftCohomologous U s₁ s₂ → f s₁ = f s₂) : SpinLiftClass U g → α :=
  Quotient.lift f hf
end SpinLiftClass
private theorem zmodTwoCohomologous_mul {c₁ c₁' c₂ c₂' : ι → ι → B → MZ2}
    (h1 : IsContinuousCohomologous U c₁ c₁') (h2 : IsContinuousCohomologous U c₂ c₂') :
    IsContinuousCohomologous U (fun i j b ↦ c₁ i j b * c₂ i j b)
      (fun i j b ↦ c₁' i j b * c₂' i j b) := by
  obtain ⟨η₁, hη₁, hc1⟩ := TauCeti.isContinuousCohomologous_iff.mp h1
  obtain ⟨η₂, hη₂, hc2⟩ := TauCeti.isContinuousCohomologous_iff.mp h2
  exact TauCeti.isContinuousCohomologous_iff.mpr ⟨fun i b ↦ η₁ i b * η₂ i b,
    fun i ↦ (hη₁ i).mul (hη₂ i), fun i j b hb ↦ by
      rw [hc1 i j b hb, hc2 i j b hb, mul_inv_rev]; dsimp only; ac_rfl⟩
/-- Pointwise group multiplication on `TopologicalCechH1 (Multiplicative (ZMod 2)) U`. -/
def zmodTwoH1Mul (U : ι → Set B) (x y : TopologicalCechH1 (Multiplicative (ZMod 2)) U) :
    TopologicalCechH1 (Multiplicative (ZMod 2)) U :=
  TopologicalCechH1.lift (fun c₁ hc₁ ↦ TopologicalCechH1.lift
    (fun c₂ hc₂ ↦ TopologicalCechH1.mk (fun i j b ↦ c₁ i j b * c₂ i j b) <|
      TauCeti.isContinuousGroupCocycle_iff.mpr
        ⟨fun i j k b hb ↦ by rw [mul_mul_mul_comm, hc₁.mul_eq i j k b hb, hc₂.mul_eq i j k b hb],
          fun i j ↦ (hc₁.continuousOn i j).mul (hc₂.continuousOn i j)⟩)
    fun _ _ _ _ h2 ↦ TopologicalCechH1.mk_eq_mk_iff.mpr
      (zmodTwoCohomologous_mul (IsContinuousCohomologous.refl c₁) h2))
    (fun c₁ _ _ _ h1 ↦ funext <| TopologicalCechH1.ind fun c₂ _ ↦ by
      simp only [TopologicalCechH1.lift_mk]; exact TopologicalCechH1.mk_eq_mk_iff.mpr
        (zmodTwoCohomologous_mul h1 (IsContinuousCohomologous.refl c₂))) x y
private theorem h1Mul_mk_eq {c₁ c₂ c₃ : ι → ι → B → MZ2} {h₁ : IsContinuousGroupCocycle U c₁}
    {h₂ : IsContinuousGroupCocycle U c₂} {h₃ : IsContinuousGroupCocycle U c₃}
    (h : ∀ i j b, b ∈ U i ∩ U j → c₁ i j b * c₂ i j b = c₃ i j b) :
    zmodTwoH1Mul U (TopologicalCechH1.mk c₁ h₁) (TopologicalCechH1.mk c₂ h₂) =
      TopologicalCechH1.mk c₃ h₃ := by
  simp only [zmodTwoH1Mul, TopologicalCechH1.lift_mk, TopologicalCechH1.mk_eq_mk_iff]
  exact IsContinuousCohomologous.of_eqOn h
/-- Scoped abelian group structure on `TopologicalCechH1 (Multiplicative (ZMod 2)) U`. -/
scoped instance instCommGroupTopologicalCechH1ZModTwo (U : ι → Set B) :
    CommGroup (TopologicalCechH1 (Multiplicative (ZMod 2)) U) where
  mul := zmodTwoH1Mul U; inv := id; one := 1
  mul_assoc x y z := by
    induction x using TopologicalCechH1.ind; induction y using TopologicalCechH1.ind
    induction z using TopologicalCechH1.ind
    change zmodTwoH1Mul U (zmodTwoH1Mul U _ _) _ = zmodTwoH1Mul U _ (zmodTwoH1Mul U _ _)
    simp only [zmodTwoH1Mul, TopologicalCechH1.lift_mk, TopologicalCechH1.mk_eq_mk_iff]
    exact IsContinuousCohomologous.of_eqOn fun _ _ _ _ ↦ mul_assoc _ _ _
  one_mul x := by
    induction x using TopologicalCechH1.ind; change zmodTwoH1Mul U 1 _ = _
    rw [TopologicalCechH1.one_def]; exact h1Mul_mk_eq fun _ _ _ _ ↦ one_mul _
  mul_one x := by
    induction x using TopologicalCechH1.ind; change zmodTwoH1Mul U _ 1 = _
    rw [TopologicalCechH1.one_def]; exact h1Mul_mk_eq fun _ _ _ _ ↦ mul_one _
  inv_mul_cancel x := by
    induction x using TopologicalCechH1.ind
    change zmodTwoH1Mul U (TopologicalCechH1.mk _ _) (TopologicalCechH1.mk _ _) = 1
    rw [TopologicalCechH1.one_def]; exact h1Mul_mk_eq fun _ _ _ _ ↦ zmodTwo_mul_self _
  mul_comm x y := by
    induction x using TopologicalCechH1.ind; induction y using TopologicalCechH1.ind
    change zmodTwoH1Mul U _ _ = zmodTwoH1Mul U _ _
    simp only [zmodTwoH1Mul, TopologicalCechH1.lift_mk, TopologicalCechH1.mk_eq_mk_iff]
    exact IsContinuousCohomologous.of_eqOn fun _ _ _ _ ↦ mul_comm _ _
/-- Twist a continuous `Spin(m)`-cocycle lift by a continuous `ℤ/2`-cocycle. -/
def twistSpinCocycle (c : ι → ι → B → Multiplicative (ZMod 2)) (hc : IsContinuousGroupCocycle U c)
    (s : ContinuousSpinCocycleLift U g) : ContinuousSpinCocycleLift U g :=
  have hcont (i j) : ContinuousOn (fun b ↦ zmodTwoToSpin m (c i j b) * s.val i j b) (U i ∩ U j) :=
    (continuous_of_discreteTopology.comp_continuousOn (hc.continuousOn i j)).mul
      (s.continuousOn i j)
  ⟨⟨fun i j b ↦ zmodTwoToSpin m (c i j b) * s.val i j b,
    fun i j b hb ↦ by rw [map_mul, spinToSO_zmodTwoToSpin, one_mul, s.lift i j b hb], hcont⟩,
    TauCeti.isContinuousGroupCocycle_iff.mpr ⟨fun i j k b hb ↦ by
      rw [mul_assoc, ← mul_assoc (s.val j k b), ← zmodTwoToSpin_mul_comm m (c i j b), mul_assoc,
        ← mul_assoc (zmodTwoToSpin m (c j k b)), ← map_mul, hc.mul_eq i j k b hb,
        s.cocycle.mul_eq i j k b hb], hcont⟩⟩
private theorem twistSpinCocycle_cohomologous {c c' : ι → ι → B → MZ2}
    {hc : IsContinuousGroupCocycle U c} {hc' : IsContinuousGroupCocycle U c'}
    (hc_coh : IsContinuousCohomologous U c c') {s s' : ContinuousSpinCocycleLift U g}
    (hs_coh : IsSpinLiftCohomologous U s s') :
    IsSpinLiftCohomologous U (twistSpinCocycle c hc s) (twistSpinCocycle c' hc' s') := by
  obtain ⟨η, hη, hη_eq⟩ := TauCeti.isContinuousCohomologous_iff.mp hc_coh
  obtain ⟨h, hh, hl, hh_eq⟩ := hs_coh
  refine ⟨fun i b ↦ zmodTwoToSpin m (η i b) * h i b,
    fun i ↦ (continuous_of_discreteTopology.comp_continuousOn (hη i)).mul (hh i),
    fun i b hb ↦ by rw [map_mul, spinToSO_zmodTwoToSpin, hl i b hb, mul_one], fun i j b hb ↦ ?_⟩
  change zmodTwoToSpin m (c' i j b) * s'.val i j b = (zmodTwoToSpin m (η j b) * h j b)⁻¹ *
    (zmodTwoToSpin m (c i j b) * s.val i j b) * (zmodTwoToSpin m (η i b) * h i b)
  rw [hη_eq i j b hb, hh_eq i j b hb, mul_inv_rev, map_mul, map_mul, zmodTwoToSpin_inv, zmodTwo_inv]
  have hc (z : MZ2) (y : Spinm m) := zmodTwoToSpin_mul_comm m z y
  set z₁ := zmodTwoToSpin m (η j b); set z₂ := zmodTwoToSpin m (c i j b)
  set z₃ := zmodTwoToSpin m (η i b)
  calc _ = z₁ * (z₂ * (h j b)⁻¹) * s.val i j b * (z₃ * h i b) := by
        rw [mul_assoc (z₁ * z₂), ← mul_assoc z₃, hc (η i b)]; simp only [mul_assoc]; rfl
    _ = _ := by rw [hc (c i j b), ← mul_assoc z₁, hc (η j b)]; simp only [mul_assoc]; rfl
/-- Action of `TopologicalCechH1 (Multiplicative (ZMod 2)) U` on `SpinLiftClass U g`. -/
def h1SpinLiftAct : TopologicalCechH1 (Multiplicative (ZMod 2)) U → SpinLiftClass U g →
    SpinLiftClass U g :=
  TopologicalCechH1.lift (fun c hc ↦ SpinLiftClass.lift
      (fun s ↦ SpinLiftClass.mk (twistSpinCocycle c hc s))
      fun _ _ hs ↦ SpinLiftClass.mk_eq_mk_iff.mpr
        (twistSpinCocycle_cohomologous (IsContinuousCohomologous.refl c) hs))
    fun _ _ _ _ hc_coh ↦ funext <| SpinLiftClass.ind fun _ ↦ SpinLiftClass.mk_eq_mk_iff.mpr
      (twistSpinCocycle_cohomologous hc_coh (isSpinLiftCohomologous_of_eqOn fun _ _ _ _ ↦ rfl))
/-- Scoped torsor action of `H¹(U; ℤ/2)` on `SpinLiftClass U g`. -/
scoped instance instMulActionH1SpinLiftClass
    (g : ι → ι → B → TauCeti.QuadraticMap.specialOrthogonalGroup (realCliffordForm m 0)) :
    MulAction (TopologicalCechH1 (Multiplicative (ZMod 2)) U) (SpinLiftClass U g) where
  smul := h1SpinLiftAct
  one_smul x := by
    induction x using SpinLiftClass.ind; change h1SpinLiftAct _ _ = _
    rw [TopologicalCechH1.one_def, h1SpinLiftAct, TopologicalCechH1.lift_mk]
    exact SpinLiftClass.mk_eq_mk_iff.mpr
      (isSpinLiftCohomologous_of_eqOn fun _ _ _ _ ↦ by simp [twistSpinCocycle])
  mul_smul x y z := by
    induction x using TopologicalCechH1.ind; induction y using TopologicalCechH1.ind
    induction z using SpinLiftClass.ind
    change h1SpinLiftAct (zmodTwoH1Mul U _ _) _ = h1SpinLiftAct _ (h1SpinLiftAct _ _)
    simp only [zmodTwoH1Mul, h1SpinLiftAct, TopologicalCechH1.lift_mk]
    exact SpinLiftClass.mk_eq_mk_iff.mpr
      (isSpinLiftCohomologous_of_eqOn fun _ _ _ _ ↦ by simp [twistSpinCocycle, map_mul, mul_assoc])
/-- The `H¹(U; ℤ/2)` action on `SpinLiftClass U g` is free and transitive (`∃! x, x • s₁ = s₂`). -/
theorem spinLiftClass_torsor_existsUnique (s₁ s₂ : SpinLiftClass U g) :
    ∃! x : TopologicalCechH1 (Multiplicative (ZMod 2)) U, x • s₁ = s₂ := by
  induction s₁ using SpinLiftClass.ind with | h s₁ =>
  induction s₂ using SpinLiftClass.ind with | h s₂ =>
  have hmem (i j b) (hb : b ∈ U i ∩ U j) : s₂.val i j b * (s₁.val i j b)⁻¹ ∈ spinKer m := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, s₂.lift i j b hb, s₁.lift i j b hb, mul_inv_cancel]
  let c i j b := spinKerToZModTwo m (s₂.val i j b * (s₁.val i j b)⁻¹)
  have hc_eq (i j b) (hb : b ∈ U i ∩ U j) : zmodTwoToSpin m (c i j b) =
      s₂.val i j b * (s₁.val i j b)⁻¹ := zmodTwoToSpin_spinKerToZModTwo (hmem i j b hb)
  have hc_coc : IsContinuousGroupCocycle U c := TauCeti.isContinuousGroupCocycle_iff.mpr
    ⟨fun i j k b hb ↦ (realCliffordSpinDoubleCoverZero m).inl_injective <| by
      change zmodTwoToSpin m (c j k b * c i j b) = zmodTwoToSpin m (c i k b)
      rw [map_mul, hc_eq j k b ⟨hb.1.2, hb.2⟩, hc_eq i j b hb.1, hc_eq i k b ⟨hb.1.1, hb.2⟩]
      have hcent (y) := (hc_eq i j b hb.1) ▸ zmodTwoToSpin_mul_comm m (c i j b) y
      exact eq_mul_inv_of_mul_eq <| calc
        (s₂.val j k b * (s₁.val j k b)⁻¹) * (s₂.val i j b * (s₁.val i j b)⁻¹) * s₁.val i k b
            = (s₂.val j k b * s₂.val i j b) * (s₁.val j k b * s₁.val i j b)⁻¹ * s₁.val i k b := by
            rw [mul_assoc (s₂.val j k b), ← hcent (s₁.val j k b)⁻¹, mul_inv_rev]; simp [mul_assoc]
        _ = s₂.val i k b := by
            rw [s₂.cocycle.mul_eq i j k b hb, s₁.cocycle.mul_eq i j k b hb, inv_mul_cancel_right],
    fun i j ↦ continuousOn_spinKerToZModTwo ((s₂.continuousOn i j).mul (s₁.continuousOn i j).inv)
      (hmem i j)⟩
  have hact : TopologicalCechH1.mk c hc_coc • SpinLiftClass.mk s₁ = SpinLiftClass.mk s₂ := by
    change h1SpinLiftAct _ _ = _; rw [h1SpinLiftAct, TopologicalCechH1.lift_mk]
    exact SpinLiftClass.mk_eq_mk_iff.mpr (isSpinLiftCohomologous_of_eqOn fun i j b hb ↦ by
      change s₂.val i j b = zmodTwoToSpin m (c i j b) * s₁.val i j b
      rw [hc_eq i j b hb, inv_mul_cancel_right])
  refine ⟨TopologicalCechH1.mk c hc_coc, hact, fun y hy ↦ eq_of_mul_inv_eq_one ?_⟩
  have hf : (y * (TopologicalCechH1.mk c hc_coc)⁻¹) • SpinLiftClass.mk s₁ = SpinLiftClass.mk s₁ :=
    by rw [mul_comm y, mul_smul, hy, ← hact, ← mul_smul, inv_mul_cancel, one_smul]
  set z := y * (TopologicalCechH1.mk c hc_coc)⁻¹; revert hf
  induction z using TopologicalCechH1.ind with | mk d hd =>
  intro h; change h1SpinLiftAct _ _ = _ at h; rw [h1SpinLiftAct, TopologicalCechH1.lift_mk] at h
  obtain ⟨h, hh, hl, h_eq⟩ := SpinLiftClass.mk_eq_mk_iff.mp h
  rw [TopologicalCechH1.one_def, TopologicalCechH1.mk_eq_mk_iff]
  refine TauCeti.isContinuousCohomologous_iff.mpr ⟨fun i b ↦ spinKerToZModTwo m (h i b),
    fun i ↦ continuousOn_spinKerToZModTwo (hh i) (fun b hb ↦ MonoidHom.mem_ker.mpr (hl i b hb)),
    fun i j b hb ↦ ((realCliffordSpinDoubleCoverZero m).inl_injective <|
      (mul_right_cancel (b := s₁.val i j b) <| by
        simp only [show (realCliffordSpinDoubleCoverZero m).inl = zmodTwoToSpin m from rfl,
          one_mul, map_mul, map_inv]
        rw [mul_assoc ((zmodTwoToSpin m _)⁻¹ * _), zmodTwoToSpin_mul_comm m _ (s₁.val i j b),
          zmodTwoToSpin_spinKerToZModTwo (MonoidHom.mem_ker.mpr (hl i b hb.1)),
          zmodTwoToSpin_spinKerToZModTwo (MonoidHom.mem_ker.mpr (hl j b hb.2))]
        symm; simpa only [twistSpinCocycle, mul_assoc] using h_eq i j b hb).trans
        (map_one _).symm).symm⟩
/-- Bundled Čech `w₂` obstruction and `H¹(U; ℤ/2)` torsor theorem. -/
theorem spinStructureCocycle_w2Obstruction_h1Torsor (hg : IsContinuousGroupCocycle U g)
    (gl : ContinuousSpinLocalLift U g) :
    IsContinuousCechTwoCocycle U (w2Cocycle gl) ∧
    (∀ (gl' : ContinuousSpinLocalLift U g) (ε : ι → ι → B → Multiplicative (ZMod 2)),
      (∀ i j b, b ∈ U i ∩ U j → gl'.val i j b = zmodTwoToSpin m (ε i j b) * gl.val i j b) →
      ∀ i j k b, b ∈ U i ∩ U j ∩ U k →
        w2Cocycle gl' i j k b = w2Cocycle gl i j k b * cechCoboundary2 ε i j k b) ∧
    (Nonempty (ContinuousSpinCocycleLift U g) ↔ w2Class hg gl = 1) ∧
    (∀ s₁ s₂ : SpinLiftClass U g,
      ∃! x : TopologicalCechH1 (Multiplicative (ZMod 2)) U, x • s₁ = s₂) :=
  ⟨w2Cocycle_isContinuousCechTwoCocycle hg gl,
    fun gl' ε hrel _ _ _ _ hb ↦ w2Cocycle_relift_eq hg gl gl' ε hrel hb,
    nonempty_spinCocycleLift_iff_w2Class_eq_one hg gl, spinLiftClass_torsor_existsUnique⟩
end W2AndTorsor

/-! ## Section 4: Chiral Spinor Models in Dimensions 2 and 4 -/
private abbrev eSO2 := realCliffordSpecialOrthogonalTwoContinuousMulEquivCircle
private abbrev eSp2 := realCliffordSpinTwoContinuousMulEquivCircle
/-- Explicit chiral Clifford multiplication `c₂(v)` on `ℂ × ℂ = Σ₂⁺ ⊕ Σ₂⁻` for `v : Fin 2 → ℝ`. -/
def chiralClifford2 (v : Fin 2 → ℝ) : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ :=
  ⟨⟨fun z ↦ (-((v 0 : ℂ) - v 1 * Complex.I) * z.2, ((v 0 : ℂ) + v 1 * Complex.I) * z.1),
    fun _ _ ↦ by ext <;> simp [mul_add]⟩, fun _ _ ↦ by ext <;> (simp; ring)⟩
@[simp] theorem chiralClifford2_apply (v : Fin 2 → ℝ) (z : ℂ × ℂ) : chiralClifford2 v z =
    (-((v 0 : ℂ) - v 1 * Complex.I) * z.2, ((v 0 : ℂ) + v 1 * Complex.I) * z.1) := by rfl
/-- Chiral grading operator `(z₁, z₂) ↦ (z₁, -z₂)` on `ℂ × ℂ`. -/
def chirality2 : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ := LinearMap.prodMap LinearMap.id (-LinearMap.id)
@[simp] theorem chirality2_apply (z : ℂ × ℂ) : chirality2 z = (z.1, -z.2) := by rfl
theorem chiralClifford2_sq (v : Fin 2 → ℝ) (z : ℂ × ℂ) :
    chiralClifford2 v (chiralClifford2 v z) = -(realCliffordForm 2 0 v) • z := by
  rw [TauCeti.realCliffordForm_zero_eq_weightedSumSquares_one,
    QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two]
  apply Prod.ext <;> (simp; ring_nf; simp [Complex.I_sq, sub_eq_add_neg])
theorem chiralClifford2_chirality2_anticomm (v : Fin 2 → ℝ) (z : ℂ × ℂ) :
    chiralClifford2 v (chirality2 z) + chirality2 (chiralClifford2 v z) = 0 := by ext <;> simp
/-- Explicit `Spin(2) ≃ₜ* Circle` representation on `ℂ × ℂ` with chiral weights `(-1, +1)`. -/
def spinTwoChiralRep : realCliffordSpinGroupZero 2 →* (ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) where
  toFun x := ⟨⟨fun z ↦ ((eSp2 x : ℂ)⁻¹ * z.1, (eSp2 x : ℂ) * z.2),
    fun _ _ ↦ by ext <;> simp [mul_add]⟩, fun _ _ ↦ by ext <;> (simp; ring)⟩
  map_one' := by ext z <;> simp
  map_mul' _ _ := by apply LinearMap.ext; intro z; apply Prod.ext <;> (simp [map_mul]; ring)
@[simp] theorem spinTwoChiralRep_apply (x : realCliffordSpinGroupZero 2) (z : ℂ × ℂ) :
    spinTwoChiralRep x z = (((realCliffordSpinTwoContinuousMulEquivCircle x : ℂ)⁻¹) * z.1,
      (realCliffordSpinTwoContinuousMulEquivCircle x : ℂ) * z.2) := by rfl
private theorem circle_spinNegOne_two : eSp2 (spinNegOne 2) = -1 := by
  rw [← show eSp2.symm (-1 : Circle) = spinNegOne 2 from Subtype.ext ((by
    simp [coe_realCliffordSpinTwoContinuousMulEquivCircle_symm_apply (-1),
      Algebra.algebraMap_eq_smul_one] :
      (eSp2.symm (-1 : Circle) : CliffordAlgebra (realCliffordForm 2 0)) = -1).trans
    (spinGroup.coe_negOne _ _).symm), ContinuousMulEquiv.apply_symm_apply]
theorem spinTwoChiralRep_intertwines_clifford (x : realCliffordSpinGroupZero 2) (v : Fin 2 → ℝ)
    (z : ℂ × ℂ) : spinTwoChiralRep x (chiralClifford2 v z) =
      chiralClifford2 (spinVectorAction (realCliffordForm 2 0) x v) (spinTwoChiralRep x z) := by
  let u : Circle := eSp2 x
  let w : Fin 2 → ℝ := (eSO2.symm (u ^ 2) : (Fin (2 + 0) → ℝ) ≃ₗ[ℝ] (Fin (2 + 0) → ℝ)) v
  have hv' : spinVectorAction (realCliffordForm 2 0) x v = w := by
    have hso := (ContinuousMulEquiv.eq_symm_apply _).mpr
      (realCliffordSpecialOrthogonalTwoContinuousMulEquivCircle_spinToSpecialOrthogonal x)
    dsimp only [w]; rw [← hso]; ext i; exact (coe_spinToSpecialOrthogonal_apply _ x v).symm ▸ rfl
  have hre : (w 0 : ℂ) + (w 1 : ℂ) * Complex.I = (u : ℂ) ^ 2 * ((v 0 : ℂ) + v 1 * Complex.I) := by
    dsimp only [w]; rw [realCliffordSpecialOrthogonalTwoContinuousMulEquivCircle_symm_apply]; simp
  have huc : (starRingEnd ℂ) (u : ℂ) = (u : ℂ)⁻¹ := eq_inv_of_mul_eq_one_right (by
    rw [Complex.mul_conj]; norm_cast; rw [Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num)
  have hconj : (w 0 : ℂ) - (w 1 : ℂ) * Complex.I =
      ((u : ℂ)⁻¹) ^ 2 * ((v 0 : ℂ) - v 1 * Complex.I) := by
    simpa only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, map_pow, huc,
      ← sub_eq_add_neg] using congrArg (starRingEnd ℂ) hre
  rw [hv']; refine Prod.ext ?_ ?_ <;> simp only [chiralClifford2_apply, spinTwoChiralRep_apply]
  · rw [hconj]; change (u : ℂ)⁻¹ * _ = _ * ((u : ℂ) * _); field_simp [Circle.coe_ne_zero u]
  · rw [hre]; change (u : ℂ) * _ = _ * ((u : ℂ)⁻¹ * _); field_simp [Circle.coe_ne_zero u]
/-- Explicit chiral Clifford multiplication `c₄(v)` on `ℍ[ℝ] × ℍ[ℝ] = Σ₄⁺ ⊕ Σ₄⁻`. -/
def chiralClifford4 (v : Fin 4 → ℝ) : ℍ[ℝ] × ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] × ℍ[ℝ] :=
  ⟨⟨fun ψ ↦ (-(realCliffordFourZeroQuaternionEquiv v) * ψ.2,
      star (realCliffordFourZeroQuaternionEquiv v) * ψ.1),
    fun _ _ ↦ by ext <;> simp [mul_add]⟩, fun _ _ ↦ by ext <;> simp⟩
@[simp] theorem chiralClifford4_apply (v : Fin 4 → ℝ) (ψ : ℍ[ℝ] × ℍ[ℝ]) : chiralClifford4 v ψ =
    (-(realCliffordFourZeroQuaternionEquiv v) * ψ.2,
      star (realCliffordFourZeroQuaternionEquiv v) * ψ.1) := by rfl
/-- Chiral grading operator `(ψ₁, ψ₂) ↦ (ψ₁, -ψ₂)` on `ℍ[ℝ] × ℍ[ℝ]`. -/
def chirality4 : ℍ[ℝ] × ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] × ℍ[ℝ] := LinearMap.prodMap LinearMap.id (-LinearMap.id)
@[simp] theorem chirality4_apply (ψ : ℍ[ℝ] × ℍ[ℝ]) : chirality4 ψ = (ψ.1, -ψ.2) := by rfl
theorem chiralClifford4_sq (v : Fin 4 → ℝ) (ψ : ℍ[ℝ] × ℍ[ℝ]) :
    chiralClifford4 v (chiralClifford4 v ψ) = -(realCliffordForm 4 0 v) • ψ := by
  let q := realCliffordFourZeroQuaternionEquiv v
  have hnorm : Quaternion.normSq q = realCliffordForm 4 0 v := by
    rw [Quaternion.normSq_def', ← realCliffordFourZeroQuaternionEquiv.map_app v,
      QuaternionAlgebra.normForm_apply_coordinates]; ring
  refine Prod.ext (by change -q * (star q * ψ.1) = _; rw [neg_mul, ← mul_assoc,
      (Quaternion.self_mul_star _).trans (congrArg _ hnorm), Quaternion.coe_mul_eq_smul]; simp)
    (by change star q * (-q * ψ.2) = _; rw [neg_mul, mul_neg, ← mul_assoc,
      (Quaternion.star_mul_self _).trans (congrArg _ hnorm), Quaternion.coe_mul_eq_smul]; simp)
theorem chiralClifford4_chirality4_anticomm (v : Fin 4 → ℝ) (ψ : ℍ[ℝ] × ℍ[ℝ]) :
    chiralClifford4 v (chirality4 ψ) + chirality4 (chiralClifford4 v ψ) = 0 := by ext <;> simp
/-- Explicit `Spin(4) ≃* unitary ℍ[ℝ] × unitary ℍ[ℝ]` representation on `ℍ[ℝ] × ℍ[ℝ]`. -/
def spinFourChiralRep : realCliffordSpinGroupZero 4 →* (ℍ[ℝ] × ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] × ℍ[ℝ]) where
  toFun s := ⟨⟨fun ψ ↦ (((realSpinFourEquivQuaternionUnitaryProd s).1 : ℍ[ℝ]) * ψ.1,
      ((realSpinFourEquivQuaternionUnitaryProd s).2 : ℍ[ℝ]) * ψ.2),
    fun _ _ ↦ by ext <;> simp [mul_add]⟩, fun _ _ ↦ by ext <;> simp⟩
  map_one' := by ext ψ <;> simp
  map_mul' _ _ := by apply LinearMap.ext; intro ψ; apply Prod.ext <;> simp [map_mul, mul_assoc]
@[simp] theorem spinFourChiralRep_apply (s : realCliffordSpinGroupZero 4) (ψ : ℍ[ℝ] × ℍ[ℝ]) :
    spinFourChiralRep s ψ = (((realSpinFourEquivQuaternionUnitaryProd s).1 : ℍ[ℝ]) * ψ.1,
      ((realSpinFourEquivQuaternionUnitaryProd s).2 : ℍ[ℝ]) * ψ.2) := by rfl
theorem spinFourChiralRep_intertwines_clifford (s : realCliffordSpinGroupZero 4) (v : Fin 4 → ℝ)
    (ψ : ℍ[ℝ] × ℍ[ℝ]) : spinFourChiralRep s (chiralClifford4 v ψ) =
      chiralClifford4 (spinVectorAction (realCliffordForm 4 0) s v) (spinFourChiralRep s ψ) := by
  let e := realSpinFourEquivQuaternionUnitaryProd s; let q := realCliffordFourZeroQuaternionEquiv v
  have hact := TauCeti.realSpinFourEquivQuaternionUnitaryProd_action s v
  rw [← spinGroup_smul_apply (realCliffordForm 4 0) s v]
  refine Prod.ext (by
    simp only [spinFourChiralRep_apply, chiralClifford4_apply, hact]
    rw [show (e.1 : ℍ[ℝ]) * (-q * ψ.2) = -(e.1 : ℍ[ℝ]) * q * 1 * ψ.2 by noncomm_ring,
      ← Unitary.star_mul_self_of_mem e.2.2]; noncomm_ring) (by
    simp only [spinFourChiralRep_apply, chiralClifford4_apply, hact, star_mul, Unitary.coe_star,
      star_star]
    rw [show (e.2 : ℍ[ℝ]) * (star q * ψ.1) = (e.2 : ℍ[ℝ]) * star q * 1 * ψ.1 by noncomm_ring,
      ← Unitary.star_mul_self_of_mem e.1.2]; noncomm_ring)
/-- `SU(2) × SU(2)` chiral spinor action on `M₂(ℂ) × M₂(ℂ)`. -/
def spinFourSU2Action :
    Matrix.specialUnitaryGroup (Fin 2) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ →*
      (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ]
        Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) where
  toFun M := ⟨⟨fun X ↦ ((M.1 : Matrix (Fin 2) (Fin 2) ℂ) * X.1, (M.2 : _) * X.2),
    fun _ _ ↦ by ext <;> simp [mul_add]⟩, fun _ _ ↦ by ext <;> simp⟩
  map_one' := by ext X <;> simp
  map_mul' _ _ := by ext X <;> simp [mul_assoc]
theorem spinFourSU2Action_intertwines_toComplexMatrix (s : realCliffordSpinGroupZero 4)
    (ψ : ℍ[ℝ] × ℍ[ℝ]) : spinFourSU2Action (realSpinFourEquivSpecialUnitaryProd s)
      (Quaternion.toComplexMatrix ψ.1, Quaternion.toComplexMatrix ψ.2) =
      (Quaternion.toComplexMatrix (spinFourChiralRep s ψ).1,
        Quaternion.toComplexMatrix (spinFourChiralRep s ψ).2) :=
  let h := TauCeti.coe_realSpinFourEquivSpecialUnitaryProd_apply s
  Prod.ext ((congrArg (· * _) (congrArg Prod.fst h)).trans (map_mul _ _ _).symm)
    ((congrArg (· * _) (congrArg Prod.snd h)).trans (map_mul _ _ _).symm)
/-- Bundled chiral spinor model theorem in dimensions 2 and 4. -/
theorem dimTwoFourSpinor_chiralQuaternionic_model :
    (∀ (v : Fin 2 → ℝ) (z : ℂ × ℂ),
      chiralClifford2 v (chiralClifford2 v z) = -(realCliffordForm 2 0 v) • z ∧
      chiralClifford2 v (chirality2 z) + chirality2 (chiralClifford2 v z) = 0) ∧
    (∀ (x : realCliffordSpinGroupZero 2) (v : Fin 2 → ℝ) (z : ℂ × ℂ),
      spinTwoChiralRep x (chiralClifford2 v z) =
        chiralClifford2 (spinVectorAction (realCliffordForm 2 0) x v) (spinTwoChiralRep x z) ∧
      realCliffordSpecialOrthogonalTwoContinuousMulEquivCircle
          (spinToSpecialOrthogonal (realCliffordForm 2 0) x) =
        realCliffordSpinTwoContinuousMulEquivCircle x ^ 2) ∧
    (∀ (v : Fin 4 → ℝ) (ψ : ℍ[ℝ] × ℍ[ℝ]),
      chiralClifford4 v (chiralClifford4 v ψ) = -(realCliffordForm 4 0 v) • ψ ∧
      chiralClifford4 v (chirality4 ψ) + chirality4 (chiralClifford4 v ψ) = 0) ∧
    (∀ (s : realCliffordSpinGroupZero 4) (v : Fin 4 → ℝ) (ψ : ℍ[ℝ] × ℍ[ℝ]),
      spinFourChiralRep s (chiralClifford4 v ψ) =
        chiralClifford4 (spinVectorAction (realCliffordForm 4 0) s v) (spinFourChiralRep s ψ) ∧
      spinFourSU2Action (realSpinFourEquivSpecialUnitaryProd s)
          (Quaternion.toComplexMatrix ψ.1, Quaternion.toComplexMatrix ψ.2) =
        (Quaternion.toComplexMatrix (spinFourChiralRep s ψ).1,
          Quaternion.toComplexMatrix (spinFourChiralRep s ψ).2)) :=
  ⟨fun v z ↦ ⟨chiralClifford2_sq v z, chiralClifford2_chirality2_anticomm v z⟩,
    fun x v z ↦ ⟨spinTwoChiralRep_intertwines_clifford x v z,
      realCliffordSpecialOrthogonalTwoContinuousMulEquivCircle_spinToSpecialOrthogonal x⟩,
    fun v ψ ↦ ⟨chiralClifford4_sq v ψ, chiralClifford4_chirality4_anticomm v ψ⟩,
    fun s v ψ ↦ ⟨spinFourChiralRep_intertwines_clifford s v ψ,
      spinFourSU2Action_intertwines_toComplexMatrix s ψ⟩⟩
/-! ## Section 5: Non-Vacuity & Sharpness Witnesses -/
private def witnessShear : PositiveGL (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Matrix.toEuclideanCLE !![(1 : ℝ), 1; 0, 1] (by norm_num [Matrix.det_fin_two_of]), by
    change 0 < LinearMap.det (Matrix.toEuclideanCLE !![(1 : ℝ), 1; 0, 1] _ : ESp 2 →ₗ[ℝ] ESp 2)
    rw [Matrix.det_toEuclideanCLE]; norm_num [Matrix.det_fin_two_of]⟩
private theorem witnessShear_polar :
    polarRetract (EuclideanSpace ℝ (Fin 2)) witnessShear ≠ 1 ∧ positiveFactor witnessShear ≠ 1 := by
  let e₀ : ESp 2 := EuclideanSpace.single 0 1; let e₁ : ESp 2 := EuclideanSpace.single 1 1
  have he₀ : witnessShear.toCLM e₀ = e₀ := by
    ext i; fin_cases i <;> simp [witnessShear, PositiveGL.toCLM_def, Matrix.coe_toEuclideanCLE, e₀]
  have he₁ : witnessShear.toCLM e₁ = e₀ + e₁ := by
    ext i; fin_cases i <;>
      simp [witnessShear, PositiveGL.toCLM_def, Matrix.coe_toEuclideanCLE, e₀, e₁]
  have hfac := (orthogonalFactor_mul_positiveFactor witnessShear).symm
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · have hsym : ⟪witnessShear.toCLM e₀, e₁⟫_ℝ = ⟪e₀, witnessShear.toCLM e₁⟫_ℝ :=
      (show witnessShear.toCLM = (positiveFactor witnessShear).toCLM by
        simpa [show orthogonalFactor witnessShear = 1 from h1] using hfac) ▸
        (positiveFactor witnessShear).strictPos.isSelfAdjoint.isSymmetric e₀ e₁
    rw [he₀, he₁, inner_add_right] at hsym; simp [e₀, e₁, PiLp.inner_apply] at hsym
  · have hsq := congrArg (· ^ 2) ((show witnessShear.toCLM = ((orthogonalFactor witnessShear :
      specialOrthogonalGroup (ESp 2)) : _ →L[ℝ] _) by simpa [h1] using hfac) ▸
      (Unitary.linearIsometryEquiv (orthogonalFactor witnessShear).1).norm_map e₁ :
        ‖witnessShear.toCLM e₁‖ = ‖e₁‖)
    rw [he₁, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_add_left,
      inner_add_right, inner_add_right] at hsq; simp [e₀, e₁, PiLp.inner_apply] at hsq
private def constEuclideanMetric (c : ℝ) (hc : 1 ≤ c) :
    ContinuousRiemannianMetric (ESp 2) (Bundle.Trivial Unit (ESp 2)) where
  inner _ := c • innerSL ℝ; continuous := continuous_of_discreteTopology
  symm _ u v := congrArg (c * ·) (real_inner_comm v u)
  pos _ _ hv := mul_pos (by linarith) (real_inner_self_pos.mpr hv)
  isVonNBounded _ := (NormedSpace.isVonNBounded_ball (𝕜 := ℝ) (E := ESp 2) 2).subset fun v hv ↦ by
    have hlt : c * ‖v‖ ^ 2 < 1 := by rw [← real_inner_self_eq_norm_sq]; exact hv
    rw [Metric.mem_ball, dist_zero_right]; nlinarith [sq_nonneg ‖v‖]
private def witnessStdMetric : ContinuousRiemannianMetric (EuclideanSpace ℝ (Fin 2))
    (Bundle.Trivial Unit (EuclideanSpace ℝ (Fin 2))) := constEuclideanMetric 1 le_rfl
private def witnessScaledMetric : ContinuousRiemannianMetric (EuclideanSpace ℝ (Fin 2))
    (Bundle.Trivial Unit (EuclideanSpace ℝ (Fin 2))) := constEuclideanMetric 4 (by norm_num)
private def witnessStdIso (x : Unit) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] MetricBundleFiber
    (EuclideanSpace ℝ (Fin 2)) (Bundle.Trivial Unit (EuclideanSpace ℝ (Fin 2)))
    witnessStdMetric x where
  toFun v := ⟨v⟩; invFun w := w.toFiber; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]; change witnessStdMetric.inner x v v = ⟪v, v⟫_ℝ
    simp only [witnessStdMetric, constEuclideanMetric, one_smul]; rfl
private def witnessTrivialSpin : SpinStructure (EuclideanSpace ℝ (Fin 2))
    (MetricBundleFiber (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial Unit (EuclideanSpace ℝ (Fin 2))) witnessStdMetric) 2 where
  P := Bundle.Trivial Unit (realCliffordSpinGroupZero 2)
  toFrame p := ⟨p.proj, (Unitary.linearIsometryEquiv ((soEuclideanEquivRealClifford 2).symm
    ((realCliffordSpinDoubleCoverZero 2).rightHom p.2)).1).trans (witnessStdIso p.proj)⟩
  continuous_toFrame := by
    refine OrthonormalFrameBundle.continuous_iff.mpr fun v ↦ ?_
    let hp := (Bundle.Trivial.homeomorphProd Unit (Spinm 2)).continuous
    exact (MetricBundleFiber.totalSpaceHomeomorph witnessStdMetric).continuous_symm.comp <|
      (Bundle.Trivial.homeomorphProd Unit (ESp 2)).continuous_symm.comp <|
        (continuous_fst.comp hp).prodMk ((ContinuousLinearMap.apply ℝ _ v).continuous.comp <|
          continuous_subtype_val.comp <| continuous_subtype_val.comp <|
            (soEuclideanEquivRealClifford 2).symm.continuous.comp <|
              (continuous_realCliffordSpinDoubleCoverZero_rightHom 2).comp (continuous_snd.comp hp))
  proj_toFrame _ := rfl
  toFrame_smul _ p γ v := by
    refine TotalSpace.ext rfl (heq_of_eq (MetricBundleFiber.ext ?_))
    change ((soEuclideanEquivRealClifford 2).symm ((realCliffordSpinDoubleCoverZero 2).rightHom
      (op γ • p)) : ESp 2 →L[ℝ] ESp 2) (WithLp.toLp 2 v) = ((soEuclideanEquivRealClifford 2).symm
        ((realCliffordSpinDoubleCoverZero 2).rightHom p) : ESp 2 →L[ℝ] ESp 2)
        (WithLp.toLp 2 (spinVectorAction (realCliffordForm 2 0) γ v))
    rw [realCliffordSpinDoubleCoverZero_rightHom, op_smul_eq_mul, map_mul, map_mul,
      ← soEuclideanEquivRealClifford_symm_spinToSO_apply 2 γ v]; rfl
private theorem witness_metricTransportedSpin_nontrivial :
    let e₀ := EuclideanSpace.single 0 (1 : ℝ)
    let p₀ : TotalSpace (realCliffordSpinGroupZero 2) witnessTrivialSpin.P :=
      ⟨(), (1 : realCliffordSpinGroupZero 2)⟩
    let s₁ := metricChangeSpinStructureEquiv witnessStdMetric witnessScaledMetric 2
      witnessTrivialSpin
    ‖((s₁.toFrame p₀).frame e₀).toFiber‖ ≠
      ‖((witnessTrivialSpin.toFrame p₀).frame e₀).toFiber‖ := by
  intro e₀ p₀ s₁ hnorm; have he : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hn1 : ‖(witnessTrivialSpin.toFrame p₀).frame e₀‖ ^ 2 = 1 := by simp [he]
  have hn2 : ‖(s₁.toFrame p₀).frame e₀‖ ^ 2 = 1 := by simp [he]
  rw [← real_inner_self_eq_norm_sq, MetricBundleFiber.inner_apply] at hn1 hn2
  change 1 * ⟪((witnessTrivialSpin.toFrame p₀).frame e₀).toFiber, _⟫_ℝ = 1 at hn1
  change 4 * ⟪((s₁.toFrame p₀).frame e₀).toFiber, _⟫_ℝ = 1 at hn2
  rw [real_inner_self_eq_norm_sq] at hn1 hn2; rw [hnorm] at hn2; linarith
private def intUnitsEquivZModTwo : ℤˣ ≃* MZ2 :=
  ⟨⟨fun u ↦ if u = 1 then 1 else Multiplicative.ofAdd 1, fun z ↦ if z = 1 then 1 else -1,
    fun u ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> decide,
    fun z ↦ by rcases zmodTwo_eq_one_or z with rfl | rfl <;> decide⟩,
    fun u v ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> decide⟩
private def witnessMobiusSpinTwistClass :
    TopologicalCechH1 (Multiplicative (ZMod 2)) TauCeti.twoArcCircleCover :=
  TopologicalCechH1.map intUnitsEquivZModTwo.toMonoidHom continuous_of_discreteTopology
    TauCeti.mobiusCircleClass
private theorem witness_h1SpinTorsor_nontrivial (m : ℕ) [NeZero m] :
    witnessMobiusSpinTwistClass ≠ 1 ∧
    let s₀ : SpinLiftClass TauCeti.twoArcCircleCover (fun _ _ _ ↦
        (1 : TauCeti.QuadraticMap.specialOrthogonalGroup (realCliffordForm m 0))) :=
      SpinLiftClass.mk ⟨⟨fun _ _ _ ↦ 1, fun _ _ _ _ ↦ map_one _, fun _ _ ↦ continuousOn_const⟩,
        IsContinuousGroupCocycle.one⟩
    witnessMobiusSpinTwistClass • s₀ ≠ s₀ := by
  have hne : witnessMobiusSpinTwistClass ≠ 1 := fun h1 ↦ TauCeti.mobiusCircleClass_ne_one <| by
    have h2 := congrArg (TopologicalCechH1.map intUnitsEquivZModTwo.symm.toMonoidHom
      continuous_of_discreteTopology) h1
    rw [witnessMobiusSpinTwistClass, TopologicalCechH1.map_comp, TopologicalCechH1.map_one] at h2
    rw [← TopologicalCechH1.map_id (x := TauCeti.mobiusCircleClass)]; convert h2 using 2
    exact MonoidHom.ext fun u ↦ (intUnitsEquivZModTwo.symm_apply_apply u).symm
  exact ⟨hne, fun hact ↦ hne ((spinLiftClass_torsor_existsUnique _ _).unique hact (one_smul _ _))⟩
private def witnessW2ThreeSetCover : Fin 3 → Set ℂ
  | 0 => {z : ℂ | -1 < z.re} | 1 => {z : ℂ | z.re < 1} | 2 => {z : ℂ | 1 < |z.re| ∨ 1 < |z.im|}
private abbrev W2C := witnessW2ThreeSetCover
private def circleUnitProj (z : ℂ) : Circle :=
  if hz : z = 0 then 1 else ⟨z / ‖z‖, by
    change z / ↑‖z‖ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)]⟩
private theorem circleExp_arg_eq_proj {z : ℂ} (hz : z ≠ 0) : Circle.exp z.arg = circleUnitProj z :=
  Subtype.ext <| by
    rw [Circle.coe_exp, show (circleUnitProj z : ℂ) = z / ‖z‖ by simp [circleUnitProj, hz],
      eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)), mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I z
private theorem circleExp_neg_pi : Circle.exp (-Real.pi) = -1 := by
  ext; simp [Circle.coe_exp, Complex.exp_pi_mul_I]
private theorem mem_U02_slit {z : ℂ} (hz : z ∈ W2C 0 ∩ W2C 2) : z ∈ Complex.slitPlane := by
  by_cases him : z.im = 0
  · left; rcases hz.2 with h | h
    · rcases lt_abs.mp h with _ | _ <;> linarith [show -1 < z.re from hz.1]
    · simp [him] at h; norm_num at h
  · exact .inr him
private theorem mem_U2_ne_zero {z : ℂ} (hz : z ∈ W2C 2) : z ≠ 0 := fun h0 ↦ by
  simp [W2C, witnessW2ThreeSetCover, h0] at hz; norm_num at hz
private def witnessSpinTwoChartFactor (i : Fin 3) (z : ℂ) : SOm 2 :=
  match i.1 with | 2 => eSO2.symm (circleUnitProj z) | _ => 1
private def witnessW2ThreeSetCocycle : Fin 3 → Fin 3 → ℂ →
    TauCeti.QuadraticMap.specialOrthogonalGroup (realCliffordForm 2 0) :=
  fun i j z ↦ (witnessSpinTwoChartFactor j z)⁻¹ * witnessSpinTwoChartFactor i z
private theorem witnessW2ThreeSetCocycle_isCocycle :
    IsContinuousGroupCocycle witnessW2ThreeSetCover witnessW2ThreeSetCocycle := by
  have hcU2 : ContinuousOn circleUnitProj (W2C 2) := continuousOn_iff_continuous_domRestrict.mpr <|
    Continuous.subtype_mk ((continuousOn_iff_continuous_domRestrict.mp <| continuousOn_id.div
      (Complex.continuous_ofReal.comp continuous_norm).continuousOn fun z hz ↦
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (mem_U2_ne_zero hz))).congr fun z ↦
      (by simp [circleUnitProj, mem_U2_ne_zero z.2] : (circleUnitProj z.1 : ℂ) = _).symm) _
  have hf (k : Fin 3) : ContinuousOn (witnessSpinTwoChartFactor k) (W2C k) := by
    fin_cases k <;>
      first | exact continuousOn_const | exact eSO2.symm.continuous.comp_continuousOn hcU2
  exact TauCeti.isContinuousGroupCocycle_iff.mpr
    ⟨fun _ _ _ _ _ ↦ by simp [witnessW2ThreeSetCocycle, mul_assoc],
     fun i j ↦ ((hf j).mono Set.inter_subset_right).inv.mul ((hf i).mono Set.inter_subset_left)⟩
private def witnessHalf (θ : ℝ) : Spinm 2 := eSp2.symm (Circle.exp (θ / 2))
private def witnessW2ThreeSetLocalLift :
    ContinuousSpinLocalLift witnessW2ThreeSetCover witnessW2ThreeSetCocycle where
  val i j z := match i.1, j.1 with
    | 0, 2 => (witnessHalf z.arg)⁻¹ | 2, 0 => witnessHalf z.arg
    | 1, 2 => (witnessHalf ((-z).arg - Real.pi))⁻¹ | 2, 1 => witnessHalf ((-z).arg - Real.pi)
    | _, _ => 1
  lift i j z hb := by
    have hsq (θ : ℝ) : spinToSpecialOrthogonal (realCliffordForm 2 0) (witnessHalf θ) =
        eSO2.symm (Circle.exp θ) := eSO2.injective <| by
      rw [witnessHalf,
        realCliffordSpecialOrthogonalTwoContinuousMulEquivCircle_spinToSpecialOrthogonal,
        eSO2.apply_symm_apply, eSp2.apply_symm_apply, sq, ← Circle.exp_add, add_halves]
    have hs1 (hz : z ∈ W2C 2) : spinToSpecialOrthogonal (realCliffordForm 2 0)
        (witnessHalf ((-z).arg - Real.pi)) = eSO2.symm (circleUnitProj z) := by
      rw [hsq]; congr 1; apply Subtype.ext
      rw [sub_eq_add_neg, Circle.exp_add, circleExp_neg_pi, Circle.coe_mul, Circle.coe_neg,
        Circle.coe_one, mul_neg_one, circleExp_arg_eq_proj (neg_ne_zero.mpr (mem_U2_ne_zero hz))]
      simp [circleUnitProj, mem_U2_ne_zero hz, neg_div]
    fin_cases i <;> fin_cases j <;> dsimp only [witnessW2ThreeSetCocycle, witnessSpinTwoChartFactor]
      <;> simp only [map_one, map_inv, inv_one, one_mul, mul_one, inv_mul_cancel]
      <;> first | rw [hsq, circleExp_arg_eq_proj (mem_U2_ne_zero hb.2)] | rw [hs1 hb.2] |
        rw [hsq, circleExp_arg_eq_proj (mem_U2_ne_zero hb.1)] | rw [hs1 hb.1]
  continuousOn i j := by
    have hH {S} {f : ℂ → ℝ} (hf : ContinuousOn f S) : ContinuousOn (fun z ↦ witnessHalf (f z)) S :=
      eSp2.symm.continuous.comp_continuousOn <|
        Circle.exp.continuous.comp_continuousOn (hf.div_const 2)
    have hc0 : ContinuousOn (fun z : ℂ ↦ witnessHalf z.arg) (W2C 0 ∩ W2C 2) :=
      hH (Complex.continuousOn_arg.mono fun _ h ↦ mem_U02_slit h)
    have hc1 : ContinuousOn (fun z : ℂ ↦ witnessHalf ((-z).arg - Real.pi)) (W2C 1 ∩ W2C 2) :=
      hH ((Complex.continuousOn_arg.comp continuous_neg.continuousOn fun _ hz ↦
        mem_U02_slit ⟨by simpa [W2C, witnessW2ThreeSetCover] using hz.1,
          by simpa [W2C, witnessW2ThreeSetCover] using hz.2⟩).sub continuousOn_const)
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      first | exact continuousOn_const | exact hc0.inv | exact hc1.inv |
        exact hc0.mono fun _ hz ↦ ⟨hz.2, hz.1⟩ | exact hc1.mono fun _ hz ↦ ⟨hz.2, hz.1⟩
private theorem const_on_seg {f : ℂ → MZ2} {S : Set ℂ} (hf : ContinuousOn f S) {x y : ℂ}
    (hsub : segment ℝ x y ⊆ S) : f x = f y := by
  by_contra hne
  obtain ⟨_, _, h1, h2⟩ := ((convex_segment x y).isPreconnected.image f (hf.mono hsub)) {f x}
    {f x}ᶜ (isOpen_discrete _) (isOpen_discrete _) (fun _ _ ↦ by simp)
    ⟨f x, ⟨x, left_mem_segment ℝ x y, rfl⟩, rfl⟩
    ⟨f y, ⟨y, right_mem_segment ℝ x y, rfl⟩, Ne.symm hne⟩; exact h2 h1
private theorem const_on_U02_endpoints {f : ℂ → MZ2} (hf : ContinuousOn f (W2C 0 ∩ W2C 2)) :
    f (2 * Complex.I) = f (-2 * Complex.I) := by
  refine (const_on_seg hf (x := 2 * Complex.I) (y := 2 + 2 * Complex.I) ?_).trans <|
    (const_on_seg hf (x := 2 + 2 * Complex.I) (y := 2 - 2 * Complex.I) ?_).trans
      (const_on_seg hf (x := 2 - 2 * Complex.I) (y := -2 * Complex.I) ?_)
  all_goals rintro _ ⟨_, _, _, _, _, rfl⟩; refine ⟨by simp [witnessW2ThreeSetCover]; linarith, ?_⟩
  · exact .inr (lt_abs.mpr (.inl (by simp; linarith)))
  · exact .inl (lt_abs.mpr (.inl (by simp; linarith)))
  · exact .inr (lt_abs.mpr (.inr (by simp; linarith)))
private theorem witness_w2ThreeSet_nontrivial :
    w2Cocycle witnessW2ThreeSetLocalLift 0 1 2 (2 * Complex.I) = Multiplicative.ofAdd 1 ∧
    w2Cocycle witnessW2ThreeSetLocalLift 0 1 2 (-2 * Complex.I) = 1 ∧
    w2Class witnessW2ThreeSetCocycle_isCocycle witnessW2ThreeSetLocalLift ≠ 1 ∧
    ¬ Nonempty (ContinuousSpinCocycleLift witnessW2ThreeSetCover witnessW2ThreeSetCocycle) := by
  have hp : (2 * Complex.I) ∈ W2C 0 ∩ W2C 1 ∩ W2C 2 := by simp [W2C, witnessW2ThreeSetCover]
  have hq : (-2 * Complex.I) ∈ W2C 0 ∩ W2C 1 ∩ W2C 2 := by simp [W2C, witnessW2ThreeSetCover]
  have ha1 : (2 * Complex.I).arg = Real.pi / 2 := by
    simpa using Complex.arg_real_mul Complex.I two_pos
  have ha2 : (-(2 * Complex.I)).arg = -(Real.pi / 2) := by
    rw [show -(2 * Complex.I : ℂ) = ((2 : ℝ) : ℂ) * (-Complex.I) by push_cast; ring,
      Complex.arg_real_mul (-Complex.I) two_pos, Complex.arg_neg_I]
  have heq := @w2Cocycle_eq_of_mem _ _ _ _ 2 _ _ witnessW2ThreeSetCocycle_isCocycle
    witnessW2ThreeSetLocalLift 0 1 2
  have hval_pos : w2Cocycle witnessW2ThreeSetLocalLift 0 1 2 (2 * Complex.I) =
      Multiplicative.ofAdd 1 := (realCliffordSpinDoubleCoverZero 2).inl_injective <| by
    change zmodTwoToSpin 2 _ = zmodTwoToSpin 2 _
    rw [heq hp, zmodTwoToSpin_apply, zmodTwoMulEquivKerSpinToSpecialOrthogonal_apply_ofAdd_one]
    change (witnessHalf ((-(2 * Complex.I)).arg - Real.pi))⁻¹ * 1 *
      ((witnessHalf (2 * Complex.I).arg)⁻¹)⁻¹ = spinNegOne 2
    apply eSp2.injective; simp only [witnessHalf, mul_one, inv_inv, map_mul, map_inv,
      eSp2.apply_symm_apply, ha1, ha2, circle_spinNegOne_two]
    rw [show ((-(Real.pi / 2) - Real.pi) / 2 : ℝ) = Real.pi / 2 / 2 - Real.pi by ring,
      sub_eq_add_neg, Circle.exp_add, circleExp_neg_pi]; simp
  have hval_neg : w2Cocycle witnessW2ThreeSetLocalLift 0 1 2 (-2 * Complex.I) = 1 :=
    (realCliffordSpinDoubleCoverZero 2).inl_injective <| by
      change zmodTwoToSpin 2 _ = zmodTwoToSpin 2 1; rw [heq hq, map_one]
      change (witnessHalf ((-(-2 * Complex.I)).arg - Real.pi))⁻¹ * 1 *
        ((witnessHalf (-2 * Complex.I).arg)⁻¹)⁻¹ = 1
      have hneg : (-2 * Complex.I : ℂ) = -(2 * Complex.I) := by ring
      simp only [witnessHalf, mul_one, inv_inv, hneg, neg_neg, ha1, ha2,
        show ((Real.pi / 2 - Real.pi) / 2 : ℝ) = -(Real.pi / 2) / 2 by ring, inv_mul_cancel]
  have hw2_ne : w2Class witnessW2ThreeSetCocycle_isCocycle witnessW2ThreeSetLocalLift ≠ 1 := by
    intro hw1; obtain ⟨ε, hε, hδ⟩ := TopologicalCechH2.mk_eq_one_iff.mp hw1
    have h01 := const_on_seg (hε 0 1) (x := 2 * Complex.I) (y := -2 * Complex.I)
      fun _ ⟨_, _, _, _, _, h⟩ ↦ by subst h; simp [witnessW2ThreeSetCover]
    have h12 : ε 1 2 (2 * Complex.I) = ε 1 2 (-2 * Complex.I) := by
      simpa using (const_on_U02_endpoints ((hε 1 2).comp continuous_neg.continuousOn fun z hz ↦
        ⟨show (-z).re < 1 by simp only [Complex.neg_re]; linarith [show -1 < z.re from hz.1],
         by simpa [W2C, witnessW2ThreeSetCover] using hz.2⟩)).symm
    have hcb : cechCoboundary2 ε 0 1 2 (2 * Complex.I) = cechCoboundary2 ε 0 1 2 (-2 * Complex.I) :=
      by simp only [cechCoboundary2, h12, const_on_U02_endpoints (hε 0 2), h01]
    rw [← hδ 0 1 2 _ hp, ← hδ 0 1 2 _ hq, hval_pos, hval_neg] at hcb; exact absurd hcb (by decide)
  exact ⟨hval_pos, hval_neg, hw2_ne, (nonempty_spinCocycleLift_iff_w2Class_eq_one
    witnessW2ThreeSetCocycle_isCocycle witnessW2ThreeSetLocalLift).not.mpr hw2_ne⟩
private theorem witness_dimTwoFourChiralSpinor_nontrivial :
    chiralClifford2 ![1, 0] (1, Complex.I) = (-(Complex.I), 1) ∧
    chiralClifford4 ![0, 0, 0, 1] (1, 1) =
      (-(_root_.QuaternionAlgebra.Basis.self ℝ).k, -(_root_.QuaternionAlgebra.Basis.self ℝ).k) := by
  constructor <;> ext <;> simp [TauCeti.realCliffordFourZeroQuaternionEquiv_apply]
end PaperLib.Topology.VectorBundle.SpinMetricReduction
end
