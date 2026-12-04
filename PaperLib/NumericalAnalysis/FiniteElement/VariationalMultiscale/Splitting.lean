module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import TauCeti.Analysis.Normed.Operator.Coercive

/-!
# Variational Multiscale Subspace Splitting and Fine-Scale Green's Operators

This module develops the continuous Hilbert-space Variational Multiscale (VMS) subspace splitting of
Hughes and Sangalli, unconditional Lax–Milgram invertibility of the Schur-complement operator
`P ∘ G ∘ P^T`, and the fine-scale Green's operator
`G' = G - G ∘ P^T ∘ (P ∘ G ∘ P^T)⁻¹ ∘ P ∘ G` together with its saddle-point, residual-recovery,
fine-scale, and coarse-scale variational characterizations:

1. **Continuous dual transpose**: `ContinuousLinearMap.dualTranspose` sending `P : E →L[ℝ] F` to
   `P^T : StrongDual ℝ F →L[ℝ] StrongDual ℝ E` (`μ ↦ μ ∘ P`), with functoriality and linearity
   lemmas.
2. **Coarse/fine subspace splitting**: for a continuous linear operator `P : V →L[ℝ] V`,
   `NumericalAnalysis.coarseSubspace P = range P`, `NumericalAnalysis.fineSubspace P = ker P`, and
   the codomain restriction `NumericalAnalysis.coarseProj P : V →L[ℝ] coarseSubspace P`. When `P`
   is idempotent (`P.comp P = P`), both subspaces are closed (hence complete when `V` is complete),
   `V = coarseSubspace P ⊕ fineSubspace P`, and `(coarseProj P).dualTranspose` injects
   `StrongDual ℝ (coarseSubspace P)` onto the annihilator of `fineSubspace P`.
3. **Schur-complement coercivity and fine-scale Green's operator**: for a coercive continuous
   bilinear form `B : V →L[ℝ] V →L[ℝ] ℝ` on a real Hilbert space `V`,
   `NumericalAnalysis.coerciveOperator` and `NumericalAnalysis.coerciveGreen` give the Lax–Milgram
   operator `L : V ≃L[ℝ] StrongDual ℝ V` and full Green's operator `G = L⁻¹`, the Schur form
   `NumericalAnalysis.vmsSchurForm` is unconditionally coercive with constant
   `α / max (‖B‖ ^ 2) 1`, inducing `NumericalAnalysis.vmsSchurEquiv`, and
   `NumericalAnalysis.fineScaleGreen` satisfies the saddle-point, residual-recovery, fine-scale,
   and coarse-scale variational equivalences.
4. **Non-vacuity witness**: `NumericalAnalysis.exists_subspaceSplitting_fineScaleGreen_witness` on
   `EuclideanSpace ℝ (Fin 2)` with a non-symmetric coercive bilinear form and a non-orthogonal
   idempotent projector.

## Main declarations

* Continuous dual transpose (`ContinuousLinearMap`):
  `ContinuousLinearMap.dualTranspose`, `ContinuousLinearMap.dualTranspose_def`,
  `ContinuousLinearMap.dualTranspose_apply`, `ContinuousLinearMap.dualTranspose_eq_comp`,
  `ContinuousLinearMap.dualTranspose_id`, `ContinuousLinearMap.dualTranspose_comp`,
  `ContinuousLinearMap.dualTranspose_zero`, `ContinuousLinearMap.dualTranspose_neg`,
  `ContinuousLinearMap.dualTranspose_add`, `ContinuousLinearMap.dualTranspose_sub`,
  `ContinuousLinearMap.dualTranspose_smul`.
* Continuous VMS splitting (`NumericalAnalysis`):
  `NumericalAnalysis.coarseSubspace`, `NumericalAnalysis.fineSubspace`,
  `NumericalAnalysis.coarseSubspace_eq_ker`, `NumericalAnalysis.isClosed_coarseSubspace`,
  `NumericalAnalysis.isClosed_fineSubspace`, `NumericalAnalysis.completeSpace_coarseSubspace`,
  `NumericalAnalysis.completeSpace_fineSubspace`,
  `NumericalAnalysis.isCompl_coarseSubspace_fineSubspace`, `NumericalAnalysis.coarseProj`,
  `NumericalAnalysis.coarseProj_dualTranspose_apply_eq_zero_of_mem_fineSubspace`,
  `NumericalAnalysis.eq_coarseProj_dualTranspose_of_mem_fineSubspace_ker`,
  `NumericalAnalysis.mem_range_coarseProj_dualTranspose_iff`,
  `NumericalAnalysis.injective_coarseProj_dualTranspose`.
* Coercive operator, Schur invertibility, and fine-scale Green's operator (`NumericalAnalysis`):
  `NumericalAnalysis.coerciveOperator`, `NumericalAnalysis.coerciveGreen`,
  `NumericalAnalysis.coerciveGreen_eq_solutionOfFunctional`, `NumericalAnalysis.vmsSchurForm`,
  `NumericalAnalysis.vmsSchurForm_apply_toDual`, `NumericalAnalysis.isCoercive_vmsSchurForm`,
  `NumericalAnalysis.vmsSchurEquiv`, `NumericalAnalysis.fineScaleGreen`,
  `NumericalAnalysis.proj_fineScaleGreen_eq_zero`,
  `NumericalAnalysis.fineScaleGreen_dualTranspose_eq_zero`,
  `NumericalAnalysis.vms_saddle_point_iff`,
  `NumericalAnalysis.fineScaleGreen_coerciveOperator_eq_self`,
  `NumericalAnalysis.fineScaleGreen_residual_recovery`,
  `NumericalAnalysis.vms_fine_variational_iff`,
  `NumericalAnalysis.vms_coarse_form_eq_schur_inv`,
  `NumericalAnalysis.vms_coarse_rhs_eq_schur_inv`,
  `NumericalAnalysis.vms_coarse_variational_iff`,
  `NumericalAnalysis.vms_coarse_variational_unique`,
  `NumericalAnalysis.exists_subspaceSplitting_fineScaleGreen_witness`.
-/

public section

noncomputable section

open scoped InnerProductSpace

/-! ### 1. Continuous Dual Transpose -/

namespace ContinuousLinearMap

section DualTranspose

variable {E F G : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]
  [SeminormedAddCommGroup G] [NormedSpace ℝ G]

/-- The continuous dual transpose `P^T : StrongDual ℝ F →L[ℝ] StrongDual ℝ E` of a continuous
linear map `P : E →L[ℝ] F`, sending `μ ↦ μ ∘ P`. -/
def dualTranspose (P : E →L[ℝ] F) : StrongDual ℝ F →L[ℝ] StrongDual ℝ E :=
  (compL ℝ E F ℝ).flip P

/-- Definitional unfolding of `ContinuousLinearMap.dualTranspose`. -/
theorem dualTranspose_def (P : E →L[ℝ] F) :
    P.dualTranspose = (compL ℝ E F ℝ).flip P := by rfl

/-- Pointwise evaluation `(P.dualTranspose μ) v = μ (P v)`. -/
@[simp, grind =]
theorem dualTranspose_apply (P : E →L[ℝ] F) (μ : StrongDual ℝ F) (v : E) :
    P.dualTranspose μ v = μ (P v) := by rfl

/-- `P.dualTranspose μ` coincides with `μ.comp P`. -/
theorem dualTranspose_eq_comp (P : E →L[ℝ] F) (μ : StrongDual ℝ F) :
    P.dualTranspose μ = μ.comp P := by rfl

/-- The continuous dual transpose of the identity map is the identity on `StrongDual ℝ E`. -/
@[simp, grind =]
theorem dualTranspose_id :
    (ContinuousLinearMap.id ℝ E).dualTranspose =
      ContinuousLinearMap.id ℝ (StrongDual ℝ E) := by
  ext μ v; simp

/-- Contravariant functoriality
`(Q.comp P).dualTranspose = P.dualTranspose.comp Q.dualTranspose`. -/
@[simp, grind =]
theorem dualTranspose_comp (Q : F →L[ℝ] G) (P : E →L[ℝ] F) :
    (Q.comp P).dualTranspose = P.dualTranspose.comp Q.dualTranspose := by
  ext μ v; simp

/-- The continuous dual transpose of `0` is `0`. -/
@[simp, grind =]
theorem dualTranspose_zero : (0 : E →L[ℝ] F).dualTranspose = 0 := by
  ext μ v; simp

/-- Negation compatibility of `ContinuousLinearMap.dualTranspose`. -/
@[simp, grind =]
theorem dualTranspose_neg (P : E →L[ℝ] F) : (-P).dualTranspose = -P.dualTranspose := by
  ext μ v; simp

/-- Additivity of `ContinuousLinearMap.dualTranspose`. -/
@[simp, grind =]
theorem dualTranspose_add (P Q : E →L[ℝ] F) :
    (P + Q).dualTranspose = P.dualTranspose + Q.dualTranspose := by
  ext μ v; simp

/-- Subtraction compatibility of `ContinuousLinearMap.dualTranspose`. -/
@[simp, grind =]
theorem dualTranspose_sub (P Q : E →L[ℝ] F) :
    (P - Q).dualTranspose = P.dualTranspose - Q.dualTranspose := by
  ext μ v; simp

/-- Scalar multiplication compatibility of `ContinuousLinearMap.dualTranspose`. -/
@[simp, grind =]
theorem dualTranspose_smul (c : ℝ) (P : E →L[ℝ] F) :
    (c • P).dualTranspose = c • P.dualTranspose := by
  ext μ v; simp

end DualTranspose

end ContinuousLinearMap

namespace NumericalAnalysis

open ContinuousLinearMap

/-! ### 2. Continuous VMS Subspace Splitting -/

section SubspaceSplitting

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The resolved coarse-scale subspace `coarseSubspace P = range P` of an ambient normed space
`V` induced by a continuous linear map `P : V →L[ℝ] V`. -/
@[expose] def coarseSubspace (P : V →L[ℝ] V) : Submodule ℝ V := LinearMap.range P.toLinearMap

/-- Definitional unfolding of `NumericalAnalysis.coarseSubspace`. -/
theorem coarseSubspace_def (P : V →L[ℝ] V) :
    coarseSubspace P = LinearMap.range P.toLinearMap := rfl

/-- The unresolved fine-scale subspace `fineSubspace P = ker P` of an ambient normed space `V`
induced by a continuous linear map `P : V →L[ℝ] V`. -/
@[expose] def fineSubspace (P : V →L[ℝ] V) : Submodule ℝ V := LinearMap.ker P.toLinearMap

/-- Definitional unfolding of `NumericalAnalysis.fineSubspace`. -/
theorem fineSubspace_def (P : V →L[ℝ] V) :
    fineSubspace P = LinearMap.ker P.toLinearMap := rfl

/-- Membership characterization `v ∈ coarseSubspace P ↔ ∃ x, P x = v`. -/
@[simp, grind =]
theorem mem_coarseSubspace_iff (P : V →L[ℝ] V) (v : V) :
    v ∈ coarseSubspace P ↔ ∃ x : V, P x = v := Iff.rfl

/-- Membership characterization `v ∈ fineSubspace P ↔ P v = 0`. -/
@[simp, grind =]
theorem mem_fineSubspace_iff (P : V →L[ℝ] V) (v : V) :
    v ∈ fineSubspace P ↔ P v = 0 := Iff.rfl

private theorem isIdempotentElem_of_comp_eq {P : V →L[ℝ] V} (hP : P.comp P = P) :
    IsIdempotentElem P := hP

/-- Fixed-point characterization `v ∈ coarseSubspace P ↔ P v = v` for an idempotent projector. -/
theorem mem_coarseSubspace_iff_apply_eq {P : V →L[ℝ] V} (hP : P.comp P = P) {v : V} :
    v ∈ coarseSubspace P ↔ P v = v :=
  LinearMap.IsIdempotentElem.mem_range_iff
    (ContinuousLinearMap.IsIdempotentElem.toLinearMap (isIdempotentElem_of_comp_eq hP))

/-- For an idempotent projector `P`, `coarseSubspace P` coincides with `ker (id - P)`. -/
theorem coarseSubspace_eq_ker {P : V →L[ℝ] V} (hP : P.comp P = P) :
    coarseSubspace P = LinearMap.ker (ContinuousLinearMap.id ℝ V - P).toLinearMap := by
  ext v
  simp only [mem_coarseSubspace_iff_apply_eq hP, LinearMap.mem_ker, toLinearMap_sub,
    coe_id, LinearMap.sub_apply, LinearMap.id_apply, coe_coe, sub_eq_zero]
  exact eq_comm

/-- The coarse-scale subspace of a continuous linear idempotent projector is closed. -/
theorem isClosed_coarseSubspace {P : V →L[ℝ] V} (hP : P.comp P = P) :
    IsClosed (coarseSubspace P : Set V) := by
  rw [coarseSubspace_eq_ker hP]
  exact (ContinuousLinearMap.id ℝ V - P).isClosed_ker

/-- The fine-scale subspace `ker P` of a continuous linear map is closed. -/
theorem isClosed_fineSubspace (P : V →L[ℝ] V) : IsClosed (fineSubspace P : Set V) :=
  P.isClosed_ker

/-- When `V` is complete, `coarseSubspace P` is a complete subspace for any idempotent
continuous projector `P`. -/
theorem completeSpace_coarseSubspace [CompleteSpace V] {P : V →L[ℝ] V} (hP : P.comp P = P) :
    CompleteSpace (coarseSubspace P) :=
  (isClosed_coarseSubspace hP).completeSpace_coe

/-- When `V` is complete, `fineSubspace P` is a complete subspace for any continuous linear map. -/
theorem completeSpace_fineSubspace [CompleteSpace V] (P : V →L[ℝ] V) :
    CompleteSpace (fineSubspace P) :=
  (isClosed_fineSubspace P).completeSpace_coe

/-- Direct-sum splitting `V = coarseSubspace P ⊕ fineSubspace P` for a continuous idempotent
projector `P`. -/
theorem isCompl_coarseSubspace_fineSubspace {P : V →L[ℝ] V} (hP : P.comp P = P) :
    IsCompl (coarseSubspace P) (fineSubspace P) :=
  LinearMap.IsIdempotentElem.isCompl
    (ContinuousLinearMap.IsIdempotentElem.toLinearMap (isIdempotentElem_of_comp_eq hP))

/-- The codomain-restricted coarse map `coarseProj P : V →L[ℝ] coarseSubspace P`. -/
def coarseProj (P : V →L[ℝ] V) : V →L[ℝ] coarseSubspace P :=
  P.codRestrict (coarseSubspace P) (LinearMap.mem_range_self P.toLinearMap)

/-- Definitional unfolding of `NumericalAnalysis.coarseProj`. -/
theorem coarseProj_def (P : V →L[ℝ] V) :
    coarseProj P =
      P.codRestrict (coarseSubspace P) (LinearMap.mem_range_self P.toLinearMap) := by rfl

/-- Ambient coercion `(coarseProj P v : V) = P v`. -/
@[simp, grind =]
theorem coe_coarseProj_apply (P : V →L[ℝ] V) (v : V) :
    (coarseProj P v : V) = P v := by rfl

/-- Composing `coarseProj P` with `(coarseSubspace P).subtypeL` recovers `P`. -/
@[simp, grind =]
theorem subtypeL_comp_coarseProj (P : V →L[ℝ] V) :
    (coarseSubspace P).subtypeL.comp (coarseProj P) = P := by rfl

/-- Retraction identity `coarseProj P (x : V) = x` on `coarseSubspace P` when `P` is idempotent. -/
@[simp, grind =]
theorem coarseProj_subtypeL_apply {P : V →L[ℝ] V} (hP : P.comp P = P)
    (x : coarseSubspace P) :
    coarseProj P (x : V) = x := by
  ext; exact (mem_coarseSubspace_iff_apply_eq hP).mp x.2

/-- Composing `coarseProj P` on the right with `(coarseSubspace P).subtypeL` gives `id` when
`P` is idempotent. -/
theorem coarseProj_comp_subtypeL {P : V →L[ℝ] V} (hP : P.comp P = P) :
    (coarseProj P).comp (coarseSubspace P).subtypeL =
      ContinuousLinearMap.id ℝ (coarseSubspace P) := by
  ext x; simp [coarseProj_subtypeL_apply hP]

/-- The fluctuation `v - P v` of any vector `v : V` belongs to `fineSubspace P`. -/
theorem sub_proj_mem_fineSubspace {P : V →L[ℝ] V} (hP : P.comp P = P) (v : V) :
    v - P v ∈ fineSubspace P := by
  rw [mem_fineSubspace_iff, map_sub]
  have hPv : P (P v) = P v := DFunLike.congr_fun hP v
  rw [hPv, sub_self]

/-- Every functional in the image of `(coarseProj P).dualTranspose` annihilates
`fineSubspace P`. -/
theorem coarseProj_dualTranspose_apply_eq_zero_of_mem_fineSubspace (P : V →L[ℝ] V)
    (μ : StrongDual ℝ (coarseSubspace P)) {v' : V} (hv' : v' ∈ fineSubspace P) :
    (coarseProj P).dualTranspose μ v' = 0 := by
  rw [dualTranspose_apply]
  have hzero : coarseProj P v' = 0 := by
    ext; simpa [mem_fineSubspace_iff] using hv'
  rw [hzero, map_zero]

/-- Exact annihilator representation: any continuous linear functional `r : StrongDual ℝ V`
vanishing on `fineSubspace P` equals `(coarseProj P).dualTranspose` applied to its restriction
to `coarseSubspace P`. -/
theorem eq_coarseProj_dualTranspose_of_mem_fineSubspace_ker {P : V →L[ℝ] V}
    (hP : P.comp P = P) {r : StrongDual ℝ V} (hr : ∀ v' ∈ fineSubspace P, r v' = 0) :
    r = (coarseProj P).dualTranspose (r.comp (coarseSubspace P).subtypeL) := by
  ext v
  have hsub : r (v - P v) = 0 := hr (v - P v) (sub_proj_mem_fineSubspace hP v)
  rw [map_sub, sub_eq_zero] at hsub
  simpa only [dualTranspose_apply, comp_apply, Submodule.subtypeL_apply,
    coe_coarseProj_apply] using hsub

/-- A functional `r : StrongDual ℝ V` lies in the range of `(coarseProj P).dualTranspose`
if and only if `r` vanishes on `fineSubspace P`. -/
theorem mem_range_coarseProj_dualTranspose_iff {P : V →L[ℝ] V} (hP : P.comp P = P)
    (r : StrongDual ℝ V) :
    (∃ μ : StrongDual ℝ (coarseSubspace P), (coarseProj P).dualTranspose μ = r) ↔
      ∀ v' ∈ fineSubspace P, r v' = 0 := by
  refine ⟨?_, fun hr ↦ ⟨r.comp (coarseSubspace P).subtypeL,
    (eq_coarseProj_dualTranspose_of_mem_fineSubspace_ker hP hr).symm⟩⟩
  rintro ⟨μ, rfl⟩ v' hv'
  exact coarseProj_dualTranspose_apply_eq_zero_of_mem_fineSubspace P μ hv'

/-- The continuous dual transpose `(coarseProj P).dualTranspose` is injective when `P` is
idempotent. -/
theorem injective_coarseProj_dualTranspose {P : V →L[ℝ] V} (hP : P.comp P = P) :
    Function.Injective (coarseProj P).dualTranspose := by
  intro μ₁ μ₂ hμ
  ext x
  have h := DFunLike.congr_fun hμ (x : V)
  simpa only [dualTranspose_apply, coarseProj_subtypeL_apply hP] using h

end SubspaceSplitting

/-! ### 3. Coercive Operators, Schur Invertibility, and Fine-Scale Green's Operator -/

section FineScaleGreen

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The continuous linear equivalence `V ≃L[ℝ] StrongDual ℝ V` induced by a coercive continuous
bilinear form `B : V →L[ℝ] V →L[ℝ] ℝ`, sending `u ↦ B u`. -/
def coerciveOperator (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B) :
    V ≃L[ℝ] StrongDual ℝ V :=
  hB.continuousLinearEquivOfBilin.trans (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv

/-- Definitional unfolding of `NumericalAnalysis.coerciveOperator`. -/
theorem coerciveOperator_def (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B) :
    coerciveOperator B hB =
      hB.continuousLinearEquivOfBilin.trans
        (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv := by rfl

/-- Evaluation formula `coerciveOperator B hB u v = B u v`. -/
@[simp, grind =]
theorem coerciveOperator_apply (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B) (u v : V) :
    coerciveOperator B hB u v = B u v := by
  simp [coerciveOperator_def, hB.continuousLinearEquivOfBilin_apply]

/-- As a continuous linear map, `coerciveOperator B hB` coincides with `B`. -/
theorem coerciveOperator_toContinuousLinearMap (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B) :
    (coerciveOperator B hB : V →L[ℝ] StrongDual ℝ V) = B := by
  ext u v; simp

/-- The full Green's operator `coerciveGreen hB : StrongDual ℝ V ≃L[ℝ] V` inverse to
`coerciveOperator B hB`. -/
def coerciveGreen {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) : StrongDual ℝ V ≃L[ℝ] V :=
  (coerciveOperator B hB).symm

/-- Definitional unfolding of `NumericalAnalysis.coerciveGreen`. -/
theorem coerciveGreen_def {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) :
    coerciveGreen hB = (coerciveOperator B hB).symm := by rfl

/-- Right inverse identity `coerciveOperator B hB (coerciveGreen hB f) = f`. -/
@[simp, grind =]
theorem coerciveOperator_coerciveGreen {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (f : StrongDual ℝ V) : coerciveOperator B hB (coerciveGreen hB f) = f :=
  (coerciveOperator B hB).apply_symm_apply f

/-- Left inverse identity `coerciveGreen hB (coerciveOperator B hB u) = u`. -/
@[simp, grind =]
theorem coerciveGreen_coerciveOperator {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) (u : V) :
    coerciveGreen hB (coerciveOperator B hB u) = u :=
  (coerciveOperator B hB).symm_apply_apply u

/-- Variational identity `B (coerciveGreen hB f) v = f v`. -/
@[simp, grind =]
theorem apply_coerciveGreen_eq {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (f : StrongDual ℝ V) (v : V) : B (coerciveGreen hB f) v = f v := by
  rw [← coerciveOperator_apply B hB, coerciveOperator_coerciveGreen]

/-- Uniqueness characterization of `coerciveGreen hB`: any `u : V` solving `∀ v, B u v = f v`
equals `coerciveGreen hB f`. -/
theorem eq_coerciveGreen {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    {f : StrongDual ℝ V} {u : V} (hu : ∀ v : V, B u v = f v) :
    u = coerciveGreen hB f := by
  rw [coerciveGreen_def, ContinuousLinearEquiv.eq_symm_apply]
  ext v; simp [hu v]

/-- Agreement of `coerciveGreen hB` with `IsCoercive.solutionOfFunctional`. -/
theorem coerciveGreen_eq_solutionOfFunctional {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (f : StrongDual ℝ V) :
    coerciveGreen hB f = hB.solutionOfFunctional f :=
  hB.eq_solutionOfFunctional (apply_coerciveGreen_eq hB f)

/-- Continuous bilinear form on `coarseSubspace P` associated with the VMS Schur operator
`P ∘ G ∘ P^T`. -/
def vmsSchurForm {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) (P : V →L[ℝ] V) :
    coarseSubspace P →L[ℝ] coarseSubspace P →L[ℝ] ℝ :=
  (innerSL ℝ : coarseSubspace P →L[ℝ] coarseSubspace P →L[ℝ] ℝ).comp
    ((coarseProj P).comp
      ((coerciveGreen hB : StrongDual ℝ V →L[ℝ] V).comp
        ((coarseProj P).dualTranspose.comp
          (innerSL ℝ : coarseSubspace P →L[ℝ] StrongDual ℝ (coarseSubspace P)))))

/-- Definitional unfolding of `NumericalAnalysis.vmsSchurForm`. -/
theorem vmsSchurForm_def {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) (P : V →L[ℝ] V) :
    vmsSchurForm hB P =
      (innerSL ℝ : coarseSubspace P →L[ℝ] coarseSubspace P →L[ℝ] ℝ).comp
        ((coarseProj P).comp
          ((coerciveGreen hB : StrongDual ℝ V →L[ℝ] V).comp
            ((coarseProj P).dualTranspose.comp
              (innerSL ℝ : coarseSubspace P →L[ℝ] StrongDual ℝ (coarseSubspace P))))) := by rfl

/-- Pointwise evaluation formula for `NumericalAnalysis.vmsSchurForm`. -/
@[simp, grind =]
theorem vmsSchurForm_apply {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) (P : V →L[ℝ] V)
    (x y : coarseSubspace P) :
    vmsSchurForm hB P x y =
      ⟪y, coarseProj P (coerciveGreen hB
        ((coarseProj P).dualTranspose (innerSL ℝ x)))⟫_ℝ := by
  change ⟪coarseProj P (coerciveGreen hB
    ((coarseProj P).dualTranspose (innerSL ℝ x))), y⟫_ℝ = _
  exact real_inner_comm _ _

/-- Diagonal energy identity `vmsSchurForm hB P x x = B v v` for
`v = coerciveGreen hB ((coarseProj P).dualTranspose (innerSL ℝ x))`. -/
theorem vmsSchurForm_self_eq {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) (P : V →L[ℝ] V)
    (x : coarseSubspace P) :
    vmsSchurForm hB P x x =
      B (coerciveGreen hB ((coarseProj P).dualTranspose (innerSL ℝ x)))
        (coerciveGreen hB ((coarseProj P).dualTranspose (innerSL ℝ x))) := by
  rw [vmsSchurForm_apply, apply_coerciveGreen_eq, dualTranspose_apply]
  rfl

/-- Evaluation of `vmsSchurForm hB P` expressed via `InnerProductSpace.toDual`. -/
theorem vmsSchurForm_apply_toDual {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V}
    (hB : IsCoercive B) (hP : P.comp P = P) (x y : coarseSubspace P) :
    let _ : CompleteSpace (coarseSubspace P) := completeSpace_coarseSubspace hP
    vmsSchurForm hB P x y =
      InnerProductSpace.toDual ℝ (coarseSubspace P) y
        (coarseProj P (coerciveGreen hB ((coarseProj P).dualTranspose
          (InnerProductSpace.toDual ℝ (coarseSubspace P) x)))) := by
  intro _
  rw [vmsSchurForm_apply, InnerProductSpace.toDual_apply_apply]
  rfl

/-- **Unconditional Lax–Milgram coercivity of the VMS Schur form `P ∘ G ∘ P^T`**. -/
theorem isCoercive_vmsSchurForm {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V}
    (hB : IsCoercive B) (hP : P.comp P = P) :
    IsCoercive (vmsSchurForm hB P) := by
  have ⟨α, hα, hcoer⟩ := hB
  have hmax_pos : 0 < max (‖B‖ ^ 2) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨α / max (‖B‖ ^ 2) 1, div_pos hα hmax_pos, fun x ↦ ?_⟩
  let v : V := coerciveGreen hB ((coarseProj P).dualTranspose (innerSL ℝ x))
  have hv_norm : ‖x‖ ≤ ‖B‖ * ‖v‖ := by
    by_cases hx : x = 0
    · simp only [hx, norm_zero]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · have hsq : ‖x‖ * ‖x‖ ≤ ‖B‖ * ‖v‖ * ‖x‖ := by
        calc
          ‖x‖ * ‖x‖ = ⟪x, x⟫_ℝ := (real_inner_self_eq_norm_mul_norm x).symm
          _ = (coarseProj P).dualTranspose (innerSL ℝ x) (x : V) := by
                simp only [dualTranspose_apply, coarseProj_subtypeL_apply hP, innerSL_apply_apply]
          _ = B v (x : V) := (apply_coerciveGreen_eq hB _ _).symm
          _ ≤ ‖B v (x : V)‖ := Real.le_norm_self _
          _ ≤ ‖B‖ * ‖v‖ * ‖x‖ := B.le_opNorm₂ v (x : V)
      exact le_of_mul_le_mul_right hsq (norm_pos_iff.mpr hx)
  have hsq_bound : ‖x‖ ^ 2 ≤ max (‖B‖ ^ 2) 1 * ‖v‖ ^ 2 := by
    calc
      ‖x‖ ^ 2 ≤ (‖B‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_norm 2
      _ = ‖B‖ ^ 2 * ‖v‖ ^ 2 := by ring
      _ ≤ max (‖B‖ ^ 2) 1 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  calc
    α / max (‖B‖ ^ 2) 1 * ‖x‖ * ‖x‖ = α * (‖x‖ ^ 2 / max (‖B‖ ^ 2) 1) := by ring
    _ ≤ α * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hmax_pos).mpr (by linarith)) hα.le
    _ = α * ‖v‖ * ‖v‖ := by ring
    _ ≤ B v v := hcoer v
    _ = vmsSchurForm hB P x x := (vmsSchurForm_self_eq hB P x).symm

/-- The continuous linear equivalence `vmsSchurEquiv hB hP : StrongDual ℝ (coarseSubspace P) ≃L[ℝ]
coarseSubspace P` realizing the invertible VMS Schur operator `P ∘ G ∘ P^T`. -/
def vmsSchurEquiv {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V}
    (hB : IsCoercive B) (hP : P.comp P = P) :
    StrongDual ℝ (coarseSubspace P) ≃L[ℝ] coarseSubspace P :=
  have : CompleteSpace (coarseSubspace P) := completeSpace_coarseSubspace hP
  (InnerProductSpace.toDual ℝ (coarseSubspace P)).symm.toContinuousLinearEquiv.trans
    (isCoercive_vmsSchurForm hB hP).continuousLinearEquivOfBilin

/-- Definitional unfolding of `NumericalAnalysis.vmsSchurEquiv`. -/
theorem vmsSchurEquiv_def {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V}
    (hB : IsCoercive B) (hP : P.comp P = P) :
    let _ : CompleteSpace (coarseSubspace P) := completeSpace_coarseSubspace hP
    vmsSchurEquiv hB hP =
      (InnerProductSpace.toDual ℝ (coarseSubspace P)).symm.toContinuousLinearEquiv.trans
        (isCoercive_vmsSchurForm hB hP).continuousLinearEquivOfBilin := by rfl

/-- Evaluation formula `vmsSchurEquiv hB hP μ = coarseProj P (coerciveGreen hB (P^T μ))`. -/
@[simp, grind =]
theorem vmsSchurEquiv_apply {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V}
    (hB : IsCoercive B) (hP : P.comp P = P) (μ : StrongDual ℝ (coarseSubspace P)) :
    vmsSchurEquiv hB hP μ =
      coarseProj P (coerciveGreen hB ((coarseProj P).dualTranspose μ)) := by
  have : CompleteSpace (coarseSubspace P) := completeSpace_coarseSubspace hP
  have hx : (innerSL ℝ : coarseSubspace P →L[ℝ] StrongDual ℝ (coarseSubspace P))
      ((InnerProductSpace.toDual ℝ (coarseSubspace P)).symm μ) = μ := by
    ext y; simp only [innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]
  refine ext_inner_right ℝ fun y ↦ ?_
  calc
    ⟪vmsSchurEquiv hB hP μ, y⟫_ℝ =
        vmsSchurForm hB P ((InnerProductSpace.toDual ℝ (coarseSubspace P)).symm μ) y := by
          rw [vmsSchurEquiv, ContinuousLinearEquiv.trans_apply]
          simpa only [ContinuousLinearEquiv.coe_coe,
            LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
            (isCoercive_vmsSchurForm hB hP).continuousLinearEquivOfBilin_apply _ y
    _ = ⟪y, coarseProj P (coerciveGreen hB ((coarseProj P).dualTranspose μ))⟫_ℝ := by
          rw [vmsSchurForm_apply, hx]
    _ = ⟪coarseProj P (coerciveGreen hB ((coarseProj P).dualTranspose μ)), y⟫_ℝ :=
          real_inner_comm _ _

/-- Right inverse action `(P ∘ G ∘ P^T) ((vmsSchurEquiv hB hP).symm x) = x`. -/
@[simp]
theorem coarseProj_coerciveGreen_dualTranspose_vmsSchurEquiv_symm
    {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V} (hB : IsCoercive B) (hP : P.comp P = P)
    (x : coarseSubspace P) :
    coarseProj P (coerciveGreen hB ((coarseProj P).dualTranspose
      ((vmsSchurEquiv hB hP).symm x))) = x := by
  rw [← vmsSchurEquiv_apply hB hP, ContinuousLinearEquiv.apply_symm_apply]

/-- Left inverse action `(vmsSchurEquiv hB hP).symm ((P ∘ G ∘ P^T) μ) = μ`. -/
@[simp]
theorem vmsSchurEquiv_symm_coarseProj_coerciveGreen_dualTranspose
    {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V} (hB : IsCoercive B) (hP : P.comp P = P)
    (μ : StrongDual ℝ (coarseSubspace P)) :
    (vmsSchurEquiv hB hP).symm
      (coarseProj P (coerciveGreen hB ((coarseProj P).dualTranspose μ))) = μ := by
  rw [← vmsSchurEquiv_apply hB hP, ContinuousLinearEquiv.symm_apply_apply]

/-- The **Hughes–Sangalli Fine-Scale Green's operator**
`G' = G - G ∘ P^T ∘ (P ∘ G ∘ P^T)⁻¹ ∘ P ∘ G : StrongDual ℝ V →L[ℝ] V`. -/
def fineScaleGreen {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V}
    (hB : IsCoercive B) (hP : P.comp P = P) : StrongDual ℝ V →L[ℝ] V :=
  (coerciveGreen hB : StrongDual ℝ V →L[ℝ] V) -
    (coerciveGreen hB : StrongDual ℝ V →L[ℝ] V).comp
      ((coarseProj P).dualTranspose.comp
        (((vmsSchurEquiv hB hP).symm :
            coarseSubspace P →L[ℝ] StrongDual ℝ (coarseSubspace P)).comp
          ((coarseProj P).comp (coerciveGreen hB : StrongDual ℝ V →L[ℝ] V))))

/-- Definitional unfolding of `NumericalAnalysis.fineScaleGreen`. -/
theorem fineScaleGreen_def {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V}
    (hB : IsCoercive B) (hP : P.comp P = P) :
    fineScaleGreen hB hP =
      (coerciveGreen hB : StrongDual ℝ V →L[ℝ] V) -
        (coerciveGreen hB : StrongDual ℝ V →L[ℝ] V).comp
          ((coarseProj P).dualTranspose.comp
            (((vmsSchurEquiv hB hP).symm :
                coarseSubspace P →L[ℝ] StrongDual ℝ (coarseSubspace P)).comp
              ((coarseProj P).comp (coerciveGreen hB : StrongDual ℝ V →L[ℝ] V)))) := by rfl

/-- Pointwise evaluation formula for `NumericalAnalysis.fineScaleGreen`. -/
@[grind =]
theorem fineScaleGreen_apply {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V}
    (hB : IsCoercive B) (hP : P.comp P = P) (f : StrongDual ℝ V) :
    fineScaleGreen hB hP f =
      coerciveGreen hB f - coerciveGreen hB ((coarseProj P).dualTranspose
        ((vmsSchurEquiv hB hP).symm (coarseProj P (coerciveGreen hB f)))) := by rfl

/-- The fine-scale Green's operator satisfies `P (G' f) = 0`. -/
@[simp]
theorem proj_fineScaleGreen_eq_zero {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V}
    (hB : IsCoercive B) (hP : P.comp P = P) (f : StrongDual ℝ V) :
    P (fineScaleGreen hB hP f) = 0 := by
  have hsub : coarseProj P (fineScaleGreen hB hP f) = 0 := by
    rw [fineScaleGreen_apply, map_sub,
      coarseProj_coerciveGreen_dualTranspose_vmsSchurEquiv_symm, sub_self]
  simpa only [coe_coarseProj_apply, ZeroMemClass.coe_zero] using congrArg Subtype.val hsub

/-- Every output of `fineScaleGreen hB hP` lies in `fineSubspace P`. -/
theorem fineScaleGreen_mem_fineSubspace {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V}
    (hB : IsCoercive B) (hP : P.comp P = P) (f : StrongDual ℝ V) :
    fineScaleGreen hB hP f ∈ fineSubspace P :=
  (mem_fineSubspace_iff P _).mpr (proj_fineScaleGreen_eq_zero hB hP f)

/-- The fine-scale Green's operator annihilates `P^T μ` for every `μ`. -/
@[simp]
theorem fineScaleGreen_dualTranspose_eq_zero {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V}
    (hB : IsCoercive B) (hP : P.comp P = P) (μ : StrongDual ℝ (coarseSubspace P)) :
    fineScaleGreen hB hP ((coarseProj P).dualTranspose μ) = 0 := by
  rw [fineScaleGreen_apply, vmsSchurEquiv_symm_coarseProj_coerciveGreen_dualTranspose, sub_self]

/-- **Hughes–Sangalli saddle-point equivalence**: `(u', lamBar)` solves the constrained system
`coerciveOperator B hB u' + P^T lamBar = R ∧ P u' = 0` if and only if
`lamBar = (P G P^T)⁻¹ (P G R)` and `u' = fineScaleGreen hB hP R`. -/
theorem vms_saddle_point_iff {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V}
    (hB : IsCoercive B) (hP : P.comp P = P) (R : StrongDual ℝ V)
    (u' : V) (lamBar : StrongDual ℝ (coarseSubspace P)) :
    (coerciveOperator B hB u' + (coarseProj P).dualTranspose lamBar = R ∧ P u' = 0) ↔
      (lamBar = (vmsSchurEquiv hB hP).symm (coarseProj P (coerciveGreen hB R)) ∧
        u' = fineScaleGreen hB hP R) := by
  constructor
  · rintro ⟨heq, hPu'⟩
    have hu'_eq : u' = coerciveGreen hB R -
        coerciveGreen hB ((coarseProj P).dualTranspose lamBar) := by
      have h1 := congrArg (coerciveGreen hB) (eq_sub_of_add_eq heq)
      simpa only [coerciveGreen_coerciveOperator, map_sub] using h1
    have hproj_u' : coarseProj P u' = 0 := by
      ext; simpa only [coe_coarseProj_apply, ZeroMemClass.coe_zero] using hPu'
    have hlam : lamBar = (vmsSchurEquiv hB hP).symm (coarseProj P (coerciveGreen hB R)) := by
      have h3 := congrArg (coarseProj P) hu'_eq
      rw [hproj_u', map_sub] at h3
      have h4 : coarseProj P (coerciveGreen hB ((coarseProj P).dualTranspose lamBar)) =
          coarseProj P (coerciveGreen hB R) := (sub_eq_zero.mp h3.symm).symm
      rw [← vmsSchurEquiv_apply hB hP] at h4
      exact (ContinuousLinearEquiv.eq_symm_apply _).mpr h4
    exact ⟨hlam, by rw [hu'_eq, hlam, fineScaleGreen_apply]⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, proj_fineScaleGreen_eq_zero hB hP R⟩
    rw [fineScaleGreen_apply, map_sub, coerciveOperator_coerciveGreen,
      coerciveOperator_coerciveGreen, sub_add_cancel]

/-- On vectors in `fineSubspace P`, `fineScaleGreen hB hP` inverts `coerciveOperator B hB`. -/
theorem fineScaleGreen_coerciveOperator_eq_self {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V}
    (hB : IsCoercive B) (hP : P.comp P = P) {w : V} (hw : w ∈ fineSubspace P) :
    fineScaleGreen hB hP (coerciveOperator B hB w) = w := by
  have hproj : coarseProj P (coerciveGreen hB (coerciveOperator B hB w)) = 0 := by
    rw [coerciveGreen_coerciveOperator]
    ext
    simpa only [coe_coarseProj_apply, ZeroMemClass.coe_zero] using (mem_fineSubspace_iff P w).mp hw
  rw [fineScaleGreen_apply, hproj, map_zero, map_zero, map_zero, sub_zero,
    coerciveGreen_coerciveOperator]

/-- **Residual recovery identity**: for `u = G f` and `u_bar = P u`, the unresolved fine-scale
component `u - u_bar` satisfies `u - u_bar = G'(f - L u_bar)`. -/
theorem fineScaleGreen_residual_recovery {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V}
    (hB : IsCoercive B) (hP : P.comp P = P) (f : StrongDual ℝ V) :
    coerciveGreen hB f - P (coerciveGreen hB f) =
      fineScaleGreen hB hP (f - coerciveOperator B hB (P (coerciveGreen hB f))) := by
  have hf : f - coerciveOperator B hB (P (coerciveGreen hB f)) =
      coerciveOperator B hB (coerciveGreen hB f - P (coerciveGreen hB f)) := by
    rw [map_sub, coerciveOperator_coerciveGreen]
  rw [hf]
  exact (fineScaleGreen_coerciveOperator_eq_self hB hP
    (sub_proj_mem_fineSubspace hP (coerciveGreen hB f))).symm

/-- **Fine-scale variational characterization**: `u'` solves the fine-scale problem
`u' ∈ fineSubspace P` and `∀ v' ∈ fineSubspace P, B u' v' = R v'` if and only if
`u' = fineScaleGreen hB hP R`. -/
theorem vms_fine_variational_iff {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V}
    (hB : IsCoercive B) (hP : P.comp P = P) (R : StrongDual ℝ V) (u' : V) :
    (u' ∈ fineSubspace P ∧ ∀ v' ∈ fineSubspace P, B u' v' = R v') ↔
      u' = fineScaleGreen hB hP R := by
  constructor
  · rintro ⟨hu', hvar⟩
    let r : StrongDual ℝ V := R - coerciveOperator B hB u'
    have hr_ker : ∀ v' ∈ fineSubspace P, r v' = 0 := fun v' hv' ↦ by
      simp only [r, sub_apply, coerciveOperator_apply, hvar v' hv', sub_self]
    let lamBar : StrongDual ℝ (coarseSubspace P) := r.comp (coarseSubspace P).subtypeL
    have hsaddle : coerciveOperator B hB u' + (coarseProj P).dualTranspose lamBar = R := by
      rw [← eq_coarseProj_dualTranspose_of_mem_fineSubspace_ker hP hr_ker]
      simp only [r, add_sub_cancel]
    exact ((vms_saddle_point_iff hB hP R u' lamBar).mp
      ⟨hsaddle, (mem_fineSubspace_iff P u').mp hu'⟩).2
  · rintro rfl
    refine ⟨fineScaleGreen_mem_fineSubspace hB hP R, fun v' hv' ↦ ?_⟩
    let lamBar : StrongDual ℝ (coarseSubspace P) :=
      (vmsSchurEquiv hB hP).symm (coarseProj P (coerciveGreen hB R))
    have hsaddle := ((vms_saddle_point_iff hB hP R (fineScaleGreen hB hP R) lamBar).mpr
      ⟨rfl, rfl⟩).1
    have hzero : (coarseProj P).dualTranspose lamBar v' = 0 :=
      coarseProj_dualTranspose_apply_eq_zero_of_mem_fineSubspace P lamBar hv'
    simpa only [add_apply, coerciveOperator_apply, hzero, add_zero] using
      DFunLike.congr_fun hsaddle v'

/-- Exact Schur-complement equivalence for the VMS coarse-scale bilinear operator: for
`x y : coarseSubspace P`, `⟨L x - L G' L x, y⟩ = ⟨(P G P^T)⁻¹ x, y⟩`. -/
theorem vms_coarse_form_eq_schur_inv {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V}
    (hB : IsCoercive B) (hP : P.comp P = P) (x y : coarseSubspace P) :
    coerciveOperator B hB (x : V) (y : V) -
        coerciveOperator B hB (fineScaleGreen hB hP (coerciveOperator B hB (x : V))) (y : V) =
      (vmsSchurEquiv hB hP).symm x y := by
  rw [fineScaleGreen_apply, coerciveGreen_coerciveOperator, coarseProj_subtypeL_apply hP,
    map_sub, coerciveOperator_coerciveGreen, sub_apply, sub_sub_cancel, dualTranspose_apply,
    coarseProj_subtypeL_apply hP]

/-- Exact Schur-complement equivalence for the VMS coarse-scale right-hand side:
`⟨f - L G' f, y⟩ = ⟨(P G P^T)⁻¹ (P G f), y⟩` for all `y : coarseSubspace P`. -/
theorem vms_coarse_rhs_eq_schur_inv {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V}
    (hB : IsCoercive B) (hP : P.comp P = P) (f : StrongDual ℝ V) (y : coarseSubspace P) :
    f (y : V) - coerciveOperator B hB (fineScaleGreen hB hP f) (y : V) =
      (vmsSchurEquiv hB hP).symm (coarseProj P (coerciveGreen hB f)) y := by
  rw [fineScaleGreen_apply, map_sub, coerciveOperator_coerciveGreen,
    coerciveOperator_coerciveGreen, sub_apply, sub_sub_cancel, dualTranspose_apply,
    coarseProj_subtypeL_apply hP]

/-- Characterization of solutions to the coarse-scale VMS variational equation in
`coarseSubspace P`. -/
theorem vms_coarse_variational_iff {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V}
    (hB : IsCoercive B) (hP : P.comp P = P) (f : StrongDual ℝ V) (u_bar : V) :
    (u_bar ∈ coarseSubspace P ∧ ∀ v_bar ∈ coarseSubspace P,
        coerciveOperator B hB u_bar v_bar -
            coerciveOperator B hB (fineScaleGreen hB hP (coerciveOperator B hB u_bar)) v_bar =
          f v_bar - coerciveOperator B hB (fineScaleGreen hB hP f) v_bar) ↔
      u_bar = P (coerciveGreen hB f) := by
  constructor
  · rintro ⟨hu, hvar⟩
    let x : coarseSubspace P := ⟨u_bar, hu⟩
    have hxy : ∀ y : coarseSubspace P,
        (vmsSchurEquiv hB hP).symm x y =
          (vmsSchurEquiv hB hP).symm (coarseProj P (coerciveGreen hB f)) y := fun y ↦ by
      rw [← vms_coarse_form_eq_schur_inv hB hP x y, ← vms_coarse_rhs_eq_schur_inv hB hP f y]
      exact hvar (y : V) y.2
    exact congrArg Subtype.val ((vmsSchurEquiv hB hP).symm.injective (ContinuousLinearMap.ext hxy))
  · rintro rfl
    refine ⟨(mem_coarseSubspace_iff P _).mpr ⟨coerciveGreen hB f, rfl⟩, fun v_bar hv_bar ↦ ?_⟩
    let y : coarseSubspace P := ⟨v_bar, hv_bar⟩
    let x : coarseSubspace P := coarseProj P (coerciveGreen hB f)
    change coerciveOperator B hB (x : V) (y : V) -
        coerciveOperator B hB (fineScaleGreen hB hP (coerciveOperator B hB (x : V))) (y : V) =
      f (y : V) - coerciveOperator B hB (fineScaleGreen hB hP f) (y : V)
    rw [vms_coarse_form_eq_schur_inv hB hP x y, vms_coarse_rhs_eq_schur_inv hB hP f y]

/-- **Uniqueness and existence of the VMS coarse-scale variational solution**:
`u_bar = P (coerciveGreen hB f)` is the unique element of `coarseSubspace P` solving the VMS
coarse-scale variational problem. -/
theorem vms_coarse_variational_unique {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V →L[ℝ] V}
    (hB : IsCoercive B) (hP : P.comp P = P) (f : StrongDual ℝ V) :
    ∃! u_bar : V, u_bar ∈ coarseSubspace P ∧ ∀ v_bar ∈ coarseSubspace P,
      coerciveOperator B hB u_bar v_bar -
          coerciveOperator B hB (fineScaleGreen hB hP (coerciveOperator B hB u_bar)) v_bar =
        f v_bar - coerciveOperator B hB (fineScaleGreen hB hP f) v_bar :=
  ⟨P (coerciveGreen hB f),
    (vms_coarse_variational_iff hB hP f _).mpr rfl,
    fun _ hu ↦ (vms_coarse_variational_iff hB hP f _).mp hu⟩

end FineScaleGreen

/-! ### 4. Concrete Non-Symmetric 2D Witness -/

section Witness

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` exhibiting a non-symmetric coercive
bilinear form `B`, a non-orthogonal idempotent projector `P`, and a forcing functional `g` for
which `coerciveGreen hB g = (1/2, -1/2)` and `fineScaleGreen hB hP g = (1/2, 1/2)`. -/
theorem exists_subspaceSplitting_fineScaleGreen_witness :
    ∃ (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (g : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (hB : IsCoercive B) (hP : P.comp P = P),
      (∃ u v : EuclideanSpace ℝ (Fin 2), B u v ≠ B v u) ∧
      (∃ x y : EuclideanSpace ℝ (Fin 2), ⟪P x, y⟫_ℝ ≠ ⟪x, P y⟫_ℝ) ∧
      IsCompl (coarseSubspace P) (fineSubspace P) ∧
      P (coerciveGreen hB g) ≠ 0 ∧
      fineScaleGreen hB hP g = WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2] ∧
      fineScaleGreen hB hP g ≠ 0 ∧
      fineScaleGreen hB hP g ≠ coerciveGreen hB g ∧
      P (fineScaleGreen hB hP g) = 0 := by
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      { toFun := fun u ↦
          { toFun := fun v ↦ u 0 * v 0 + u 1 * v 1 + u 0 * v 1 - u 1 * v 0
            map_add' := fun v w ↦ by simp only [PiLp.add_apply]; ring
            map_smul' := fun c v ↦ by
              simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
        map_add' := fun u w ↦ by
          ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, LinearMap.add_apply]
          ring
        map_smul' := fun c u ↦ by
          ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, smul_eq_mul,
            LinearMap.smul_apply, RingHom.id_apply]; ring }
      4
      (fun u v ↦ by
        have hu : ∀ i : Fin 2, |u i| ≤ ‖u‖ := fun i ↦ PiLp.norm_apply_le u i
        have hv : ∀ i : Fin 2, |v i| ≤ ‖v‖ := fun i ↦ PiLp.norm_apply_le v i
        have hmul : ∀ i j : Fin 2, |u i * v j| ≤ ‖u‖ * ‖v‖ := fun i j ↦ by
          rw [abs_mul]; exact mul_le_mul (hu i) (hv j) (abs_nonneg _) (norm_nonneg _)
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
        calc
          |u 0 * v 0 + u 1 * v 1 + u 0 * v 1 - u 1 * v 0|
              ≤ |u 0 * v 0 + u 1 * v 1 + u 0 * v 1| + |u 1 * v 0| := abs_sub _ _
          _ ≤ |u 0 * v 0 + u 1 * v 1| + |u 0 * v 1| + |u 1 * v 0| := by
                linarith [abs_add_le (u 0 * v 0 + u 1 * v 1) (u 0 * v 1)]
          _ ≤ |u 0 * v 0| + |u 1 * v 1| + |u 0 * v 1| + |u 1 * v 0| := by
                linarith [abs_add_le (u 0 * v 0) (u 1 * v 1)]
          _ ≤ 4 * ‖u‖ * ‖v‖ := by linarith [hmul 0 0, hmul 1 1, hmul 0 1, hmul 1 0])
  have hB : IsCoercive B := by
    refine ⟨1, one_pos, fun u ↦ ?_⟩
    rw [one_mul, ← sq, EuclideanSpace.real_norm_sq_eq]
    simp only [B, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two]
    linarith
  let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x 0 - x 1 else 0
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_sub_add_comm]
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_sub] }
      2
      (fun x ↦ by
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
          EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two, Fin.isValue,
          WithLp.ofLp_toLp, Fin.reduceEq, ↓reduceIte]
        nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)])
  have hP : P.comp P = P := by
    ext x i; fin_cases i <;> simp [P]
  let g : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ v 0
        map_add' := fun u v ↦ by simp
        map_smul' := fun c v ↦ by simp }
      1
      (fun v ↦ by
        simp only [Real.norm_eq_abs, one_mul]
        exact PiLp.norm_apply_le v 0)
  have hg_apply : ∀ v : EuclideanSpace ℝ (Fin 2), g v = v 0 := fun _ ↦ rfl
  have hnonsym : ∃ u v : EuclideanSpace ℝ (Fin 2), B u v ≠ B v u :=
    ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, by
      simp [B, EuclideanSpace.single]; norm_num⟩
  have hnonorth : ∃ x y : EuclideanSpace ℝ (Fin 2), ⟪P x, y⟫_ℝ ≠ ⟪x, P y⟫_ℝ :=
    ⟨EuclideanSpace.single 1 1, EuclideanSpace.single 0 1, by
      simp [P, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.single,
        PiLp.single_apply]⟩
  have hGg : coerciveGreen hB g = WithLp.toLp 2 ![(1 / 2 : ℝ), -1 / 2] := by
    symm
    refine eq_coerciveGreen hB fun v ↦ ?_
    rw [hg_apply]
    simp only [B, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hPGg_ne : P (coerciveGreen hB g) ≠ 0 := by
    rw [hGg]
    intro h0
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [P] at h00
    norm_num at h00
  have hG'g : fineScaleGreen hB hP g = WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2] := by
    symm
    refine (vms_fine_variational_iff hB hP g _).mp ⟨?_, fun v' hv' ↦ ?_⟩
    · rw [mem_fineSubspace_iff]
      ext i; fin_cases i <;> simp [P]
    · rw [mem_fineSubspace_iff] at hv'
      have hv'0 : (P v') 0 = 0 := by rw [hv']; rfl
      have hv_eq : v' 0 = v' 1 := sub_eq_zero.mp (by simpa [P] using hv'0)
      rw [hg_apply]
      simp only [B, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, hv_eq]
      ring
  have hG'g_ne_zero : fineScaleGreen hB hP g ≠ 0 := by
    rw [hG'g]
    intro h0
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp at h00
  have hG'g_ne_Gg : fineScaleGreen hB hP g ≠ coerciveGreen hB g := by
    rw [hG'g, hGg]
    intro heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    simp at h1; norm_num at h1
  exact ⟨B, P, g, hB, hP, hnonsym, hnonorth, isCompl_coarseSubspace_fineSubspace hP,
    hPGg_ne, hG'g, hG'g_ne_zero, hG'g_ne_Gg, proj_fineScaleGreen_eq_zero hB hP g⟩

end Witness

end NumericalAnalysis
