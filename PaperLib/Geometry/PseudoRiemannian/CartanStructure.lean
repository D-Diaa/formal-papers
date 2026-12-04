module

public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import PaperLib.Geometry.PseudoRiemannian.ParametricSubmanifold
public import PaperLib.Geometry.PseudoRiemannian.InducedSubmanifold
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.DifferentialForm.Basic

/-!
# Cartan Coframes, Connection 1-Forms, Structure Equations, and Cartan's Lemma

Exterior-calculus formulation of Cartan's moving-frame formalism for maps
`Ψ : (Fin p → ℝ) → E_ε^m` equipped with an `(ε, η)`-orthonormal moving frame
`e : (Fin p → ℝ) → Fin m → Fin m → ℝ`, built on `Mathlib`'s `extDeriv` and `TauCeti`'s
`RoughForm`, `SmoothForm`, `mextDeriv`, and `wedge` carriers.

## Main declarations

- `PseudoEuclidean.signedInnerCLM`, `PseudoEuclidean.pairedPullbackOneForm`,
  `PseudoEuclidean.dualPullbackOneForm`, `PseudoEuclidean.connOneForm`
- `PseudoEuclidean.signedInner_fderiv_eq_sum_pairedPullbackOneForm`,
  `PseudoEuclidean.signedInner_fderiv_eq_sum_dualPullbackOneForm`,
  `PseudoEuclidean.fderiv_frame_eq_sum_connOneForm`,
  `PseudoEuclidean.connOneForm_add_swap`
- `PseudoEuclidean.mextDeriv_pairedPullbackOneForm`,
  `PseudoEuclidean.mextDeriv_dualPullbackOneForm`,
  `PseudoEuclidean.mextDeriv_connOneForm`
- `PseudoEuclidean.pairedPullbackSmoothForm`,
  `PseudoEuclidean.dualPullbackSmoothForm`, `PseudoEuclidean.connSmoothForm`,
  `PseudoEuclidean.mextDeriv_pairedPullbackSmoothForm`,
  `PseudoEuclidean.mextDeriv_connSmoothForm`
- `PseudoEuclidean.cartanLemma_of_sum_wedge_eq_zero`,
  `PseudoEuclidean.cartanLemma_signed_of_sum_wedge_eq_zero`,
  `PseudoEuclidean.connOneForm_tangent_normal_eq_sum_pairedPullback`,
  `PseudoEuclidean.connOneForm_tangent_normal_eq_sum_dualPullback`,
  `PseudoEuclidean.cartan_secondFF_symm_of_extDeriv_normal_eq_zero`
- `PseudoEuclidean.exists_cartan_structure_curved_e42Sign`,
  `PseudoEuclidean.exists_dependent_oneForms_fail_cartanLemma`
-/

public section

open scoped BigOperators ContDiff Manifold
open TauCeti PaperLib.PseudoEuclidean

namespace PseudoEuclidean

section CoframeAndConnectionForms

/-- Continuous bilinear pairing `signedInnerCLM ε v u = signedInner ε v u` on `Fin m → ℝ`. -/
noncomputable def signedInnerCLM {m : ℕ} (ε : Fin m → ℝ) :
    (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) →L[ℝ] ℝ :=
  ∑ a : Fin m, ε a •
    ((((ContinuousLinearMap.mul ℝ ℝ).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) a)).flip).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) a))

@[simp, grind =] theorem signedInnerCLM_apply {m : ℕ} (ε : Fin m → ℝ) (v u : Fin m → ℝ) :
    signedInnerCLM ε v u = signedInner ε v u := by
  simp only [signedInnerCLM, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.proj_apply, smul_eq_mul, signedInner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- Metric-paired coframe 1-form `w_A(X) = ⟨dΨ(X), e_A⟩_ε` on `Fin p → ℝ`. -/
noncomputable def pairedPullbackOneForm {p m : ℕ} (ε : Fin m → ℝ)
    (Ψ : (Fin p → ℝ) → Fin m → ℝ) (e : (Fin p → ℝ) → Fin m → Fin m → ℝ) (A : Fin m) :
    (Fin p → ℝ) → (Fin p → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (Fin p → ℝ) ℝ (0 : Fin 1)
    ((signedInnerCLM ε (e y A)).comp (fderiv ℝ Ψ y))

/-- Definitional unfolding of `PseudoEuclidean.pairedPullbackOneForm`. -/
theorem pairedPullbackOneForm_def {p m : ℕ} (ε : Fin m → ℝ)
    (Ψ : (Fin p → ℝ) → Fin m → ℝ) (e : (Fin p → ℝ) → Fin m → Fin m → ℝ) (A : Fin m)
    (y : Fin p → ℝ) :
    pairedPullbackOneForm ε Ψ e A y =
      ContinuousAlternatingMap.ofSubsingleton ℝ (Fin p → ℝ) ℝ (0 : Fin 1)
        ((signedInnerCLM ε (e y A)).comp (fderiv ℝ Ψ y)) := by rfl

/-- Pointwise evaluation `pairedPullbackOneForm ε Ψ e A y v = ⟨dΨ_y(v 0), e_A(y)⟩_ε`. -/
@[simp, grind =] theorem pairedPullbackOneForm_apply {p m : ℕ} (ε : Fin m → ℝ)
    (Ψ : (Fin p → ℝ) → Fin m → ℝ) (e : (Fin p → ℝ) → Fin m → Fin m → ℝ) (A : Fin m)
    (y : Fin p → ℝ) (v : Fin 1 → Fin p → ℝ) :
    pairedPullbackOneForm ε Ψ e A y v = signedInner ε (fderiv ℝ Ψ y (v 0)) (e y A) := by
  rw [pairedPullbackOneForm_def]
  change ((signedInnerCLM ε (e y A)).comp (fderiv ℝ Ψ y)) (v 0) = _
  rw [ContinuousLinearMap.comp_apply, signedInnerCLM_apply]
  exact signedInner_comm ε (e y A) (fderiv ℝ Ψ y (v 0))

/-- Dual coframe 1-form `θ_A(X) = η_A ⟨dΨ(X), e_A⟩_ε` satisfying `θ_A(E_B) = δ_{AB}`. -/
noncomputable def dualPullbackOneForm {p m : ℕ} (ε η : Fin m → ℝ)
    (Ψ : (Fin p → ℝ) → Fin m → ℝ) (e : (Fin p → ℝ) → Fin m → Fin m → ℝ) (A : Fin m) :
    (Fin p → ℝ) → (Fin p → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  fun y ↦ η A • pairedPullbackOneForm ε Ψ e A y

/-- Definitional unfolding of `PseudoEuclidean.dualPullbackOneForm`. -/
theorem dualPullbackOneForm_def {p m : ℕ} (ε η : Fin m → ℝ)
    (Ψ : (Fin p → ℝ) → Fin m → ℝ) (e : (Fin p → ℝ) → Fin m → Fin m → ℝ) (A : Fin m)
    (y : Fin p → ℝ) :
    dualPullbackOneForm ε η Ψ e A y = η A • pairedPullbackOneForm ε Ψ e A y := by rfl

/-- Pointwise evaluation `dualPullbackOneForm ε η Ψ e A y v = η_A ⟨dΨ_y(v 0), e_A(y)⟩_ε`. -/
@[simp, grind =] theorem dualPullbackOneForm_apply {p m : ℕ} (ε η : Fin m → ℝ)
    (Ψ : (Fin p → ℝ) → Fin m → ℝ) (e : (Fin p → ℝ) → Fin m → Fin m → ℝ) (A : Fin m)
    (y : Fin p → ℝ) (v : Fin 1 → Fin p → ℝ) :
    dualPullbackOneForm ε η Ψ e A y v =
      η A * signedInner ε (fderiv ℝ Ψ y (v 0)) (e y A) := by
  rw [dualPullbackOneForm_def, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    pairedPullbackOneForm_apply]

/-- Cartan connection 1-form `ω_{AB}(X) = ⟨de_A(X), e_B⟩_ε` on `Fin p → ℝ`. -/
noncomputable def connOneForm {p m : ℕ} (ε : Fin m → ℝ)
    (e : (Fin p → ℝ) → Fin m → Fin m → ℝ) (A B : Fin m) :
    (Fin p → ℝ) → (Fin p → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (Fin p → ℝ) ℝ (0 : Fin 1)
    ((signedInnerCLM ε (e y B)).comp (fderiv ℝ (fun z ↦ e z A) y))

/-- Definitional unfolding of `PseudoEuclidean.connOneForm`. -/
theorem connOneForm_def {p m : ℕ} (ε : Fin m → ℝ)
    (e : (Fin p → ℝ) → Fin m → Fin m → ℝ) (A B : Fin m) (y : Fin p → ℝ) :
    connOneForm ε e A B y =
      ContinuousAlternatingMap.ofSubsingleton ℝ (Fin p → ℝ) ℝ (0 : Fin 1)
        ((signedInnerCLM ε (e y B)).comp (fderiv ℝ (fun z ↦ e z A) y)) := by rfl

/-- Pointwise evaluation `connOneForm ε e A B y v = ⟨D(e_A)_y(v 0), e_B(y)⟩_ε`. -/
@[simp, grind =] theorem connOneForm_apply {p m : ℕ} (ε : Fin m → ℝ)
    (e : (Fin p → ℝ) → Fin m → Fin m → ℝ) (A B : Fin m) (y : Fin p → ℝ)
    (v : Fin 1 → Fin p → ℝ) :
    connOneForm ε e A B y v =
      signedInner ε (fderiv ℝ (fun z ↦ e z A) y (v 0)) (e y B) := by
  rw [connOneForm_def]
  change ((signedInnerCLM ε (e y B)).comp (fderiv ℝ (fun z ↦ e z A) y)) (v 0) = _
  rw [ContinuousLinearMap.comp_apply, signedInnerCLM_apply]
  exact signedInner_comm ε (e y B) (fderiv ℝ (fun z ↦ e z A) y (v 0))

end CoframeAndConnectionForms

section MetricAndConnectionIdentities

private lemma fderiv_comp_coordFrameVec {p m : ℕ} {F : (Fin p → ℝ) → Fin m → ℝ}
    {D : (Fin p → ℝ) → Fin p → ℝ} {y : Fin p → ℝ} (hF : DifferentiableAt ℝ F y)
    (i : Fin p) :
    fderiv ℝ F y (coordFrameVec D i y) = frameDirDeriv D i F y := by
  rw [coordFrameVec_apply, ContinuousLinearMap.map_smul, frameDirDeriv_def]
  congr 1
  have hupd : HasDerivAt (fun t : ℝ ↦ Function.update y i t) (Pi.single i 1) (y i) := by
    refine hasDerivAt_pi.mpr fun j ↦ ?_
    by_cases hji : j = i
    · subst hji
      have hid : HasDerivAt (fun t : ℝ ↦ t) (1 : ℝ) (y j) :=
        ((hasFDerivAt_id (y j)).hasDerivAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl))
      simpa [Function.update_self, Pi.single_eq_same] using hid
    · simpa [Function.update_of_ne hji, Pi.single_eq_of_ne hji] using hasDerivAt_const (y i) (y j)
  have hF' : HasFDerivAt F (fderiv ℝ F y) (Function.update y i (y i)) := by
    simpa [Function.update_eq_self] using hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (y i) hupd).coordPartial_eq.symm

/-- Pairing coframe evaluation on normalized coordinate fields:
`w_A(E_i) = η_i` when `A = i`, and `0` otherwise. -/
theorem pairedPullbackOneForm_coordFrameVec {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {D : (Fin n → ℝ) → Fin n → ℝ}
    {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ} {y : Fin n → ℝ}
    (hframe : IsOrthogonalAdaptedFrameAt ε η Ψ D e y) (hΨ : DifferentiableAt ℝ Ψ y)
    (A : Fin (n + k)) (i : Fin n) :
    pairedPullbackOneForm ε Ψ e A y (fun _ ↦ coordFrameVec D i y) =
      if A = Fin.castAdd k i then η (Fin.castAdd k i) else 0 := by
  rw [pairedPullbackOneForm_apply, ← paramTangentVec_apply Ψ (coordFrameVec D i) y,
    paramTangentVec_coordFrameVec hframe hΨ i, hframe.isPseudoOrthonormalFrame.signedInner_eq]
  simp only [@eq_comm _ (Fin.castAdd k i) A]

/-- Dual coframe Kronecker duality on normalized coordinate fields: `θ_A(E_i) = δ_{A,i}`. -/
theorem dualPullbackOneForm_coordFrameVec {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {D : (Fin n → ℝ) → Fin n → ℝ}
    {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ} {y : Fin n → ℝ}
    (hframe : IsOrthogonalAdaptedFrameAt ε η Ψ D e y) (hΨ : DifferentiableAt ℝ Ψ y)
    (A : Fin (n + k)) (i : Fin n) :
    dualPullbackOneForm ε η Ψ e A y (fun _ ↦ coordFrameVec D i y) =
      if A = Fin.castAdd k i then 1 else 0 := by
  rw [dualPullbackOneForm_apply, ← paramTangentVec_apply Ψ (coordFrameVec D i) y,
    paramTangentVec_coordFrameVec hframe hΨ i, hframe.isPseudoOrthonormalFrame.signedInner_eq]
  simp only [@eq_comm _ (Fin.castAdd k i) A]
  split_ifs with h
  · subst h
    exact hframe.isPseudoOrthonormalFrame.isCausalSignVec.mul_self _
  · exact mul_zero _

/-- Vanishing of the normal coframe 1-forms `w_{n+r} = 0` for any adapted frame
whose tangent image lies in the span of the first `n` frame vectors. -/
theorem pairedPullbackOneForm_normal_eq_zero_of_tangent_span {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ}
    {y : Fin n → ℝ} (he : IsPseudoOrthonormalFrame ε η (e y))
    (hadapt : ∀ X : Fin n → ℝ, ∃ c : Fin n → ℝ,
      fderiv ℝ Ψ y X = ∑ i : Fin n, c i • e y (Fin.castAdd k i))
    (r : Fin k) :
    pairedPullbackOneForm ε Ψ e (Fin.natAdd n r) y = 0 := by
  ext v
  obtain ⟨c, hc⟩ := hadapt (v 0)
  rw [pairedPullbackOneForm_apply, hc, signedInner_sum_left]
  simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [signedInner_smul_left, he.signedInner_of_ne, mul_zero]
  exact Fin.ne_of_lt (Fin.lt_def.mpr (by rw [Fin.val_castAdd, Fin.val_natAdd]; omega))

/-- Vanishing of the dual normal coframe 1-forms `θ_{n+r} = 0` for any adapted frame
whose tangent image lies in the span of the first `n` frame vectors. -/
theorem dualPullbackOneForm_normal_eq_zero_of_tangent_span {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ}
    {y : Fin n → ℝ} (he : IsPseudoOrthonormalFrame ε η (e y))
    (hadapt : ∀ X : Fin n → ℝ, ∃ c : Fin n → ℝ,
      fderiv ℝ Ψ y X = ∑ i : Fin n, c i • e y (Fin.castAdd k i))
    (r : Fin k) :
    dualPullbackOneForm ε η Ψ e (Fin.natAdd n r) y = 0 := by
  simp [dualPullbackOneForm_def, pairedPullbackOneForm_normal_eq_zero_of_tangent_span he hadapt r]

/-- Vanishing of the normal coframe 1-forms `w_{n+r} = 0` restricted to the submanifold. -/
theorem pairedPullbackOneForm_normal_eq_zero {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {D : (Fin n → ℝ) → Fin n → ℝ}
    {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ} {y : Fin n → ℝ}
    (hframe : IsOrthogonalAdaptedFrameAt ε η Ψ D e y) (hΨ : DifferentiableAt ℝ Ψ y)
    (r : Fin k) :
    pairedPullbackOneForm ε Ψ e (Fin.natAdd n r) y = 0 := by
  ext v
  rw [pairedPullbackOneForm_apply, ← paramTangentVec_apply Ψ (fun _ ↦ v 0) y,
    paramTangentVec_eq_sum_coordPartial hΨ, signedInner_sum_left]
  simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [hframe.coordPartial_eq j, smul_smul, signedInner_smul_left,
    hframe.isPseudoOrthonormalFrame.signedInner_of_ne, mul_zero]
  exact Fin.ne_of_lt (Fin.lt_def.mpr (by rw [Fin.val_castAdd, Fin.val_natAdd]; omega))

/-- Vanishing of the dual normal coframe 1-forms `θ_{n+r} = 0` restricted to the submanifold. -/
theorem dualPullbackOneForm_normal_eq_zero {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {D : (Fin n → ℝ) → Fin n → ℝ}
    {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ} {y : Fin n → ℝ}
    (hframe : IsOrthogonalAdaptedFrameAt ε η Ψ D e y) (hΨ : DifferentiableAt ℝ Ψ y)
    (r : Fin k) :
    dualPullbackOneForm ε η Ψ e (Fin.natAdd n r) y = 0 := by
  simp [dualPullbackOneForm_def, pairedPullbackOneForm_normal_eq_zero hframe hΨ r]

/-- Connection 1-form evaluation on normalized coordinate fields recovers `paramConnMatrix`. -/
theorem connOneForm_coordFrameVec {n k : ℕ} (ε : Fin (n + k) → ℝ)
    {D : (Fin n → ℝ) → Fin n → ℝ} {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ}
    {y : Fin n → ℝ} (he : DifferentiableAt ℝ e y) (i : Fin n) (A B : Fin (n + k)) :
    connOneForm ε e A B y (fun _ ↦ coordFrameVec D i y) =
      paramConnMatrix ε D e i y A B := by
  rw [connOneForm_apply, fderiv_comp_coordFrameVec ((differentiableAt_pi.mp he) A) i,
    paramConnMatrix_apply]

/-- Tangent-normal connection 1-form evaluation recovers `paramSecondFFCoeff`. -/
theorem connOneForm_tangent_normal_coordFrameVec {n k : ℕ} (ε : Fin (n + k) → ℝ)
    {D : (Fin n → ℝ) → Fin n → ℝ} {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ}
    {y : Fin n → ℝ} (he : DifferentiableAt ℝ e y) (i j : Fin n) (r : Fin k) :
    connOneForm ε e (Fin.castAdd k j) (Fin.natAdd n r) y (fun _ ↦ coordFrameVec D i y) =
      paramSecondFFCoeff ε D e y i j r := by
  rw [connOneForm_coordFrameVec ε he i, paramSecondFFCoeff_def]

/-- **Metric expansion** via `pairedPullbackOneForm`:
`⟨dΨ_y(X), dΨ_y(Y)⟩_ε = ∑ A, η_A w_A(X) w_A(Y)`. -/
theorem signedInner_fderiv_eq_sum_pairedPullbackOneForm {p m : ℕ} {ε η : Fin m → ℝ}
    {Ψ : (Fin p → ℝ) → Fin m → ℝ} {e : (Fin p → ℝ) → Fin m → Fin m → ℝ} {y : Fin p → ℝ}
    (hε : IsCausalSignVec ε) (he : IsPseudoOrthonormalFrame ε η (e y)) (X Y : Fin p → ℝ) :
    signedInner ε (fderiv ℝ Ψ y X) (fderiv ℝ Ψ y Y) =
      ∑ A : Fin m, η A *
        (pairedPullbackOneForm ε Ψ e A y (fun _ ↦ X) *
          pairedPullbackOneForm ε Ψ e A y (fun _ ↦ Y)) := by
  conv_lhs => rw [eq_sum_dualOneForm_smul hε he (fderiv ℝ Ψ y X)]
  rw [signedInner_sum_left]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [dualOneForm_apply, signedInner_smul_left, signedInner_comm ε (e y A)]
  simp only [pairedPullbackOneForm_apply]
  ring

/-- **Metric expansion** via `dualPullbackOneForm`:
`⟨dΨ_y(X), dΨ_y(Y)⟩_ε = ∑ A, η_A θ_A(X) θ_A(Y)`. -/
theorem signedInner_fderiv_eq_sum_dualPullbackOneForm {p m : ℕ} {ε η : Fin m → ℝ}
    {Ψ : (Fin p → ℝ) → Fin m → ℝ} {e : (Fin p → ℝ) → Fin m → Fin m → ℝ} {y : Fin p → ℝ}
    (hε : IsCausalSignVec ε) (he : IsPseudoOrthonormalFrame ε η (e y)) (X Y : Fin p → ℝ) :
    signedInner ε (fderiv ℝ Ψ y X) (fderiv ℝ Ψ y Y) =
      ∑ A : Fin m, η A *
        (dualPullbackOneForm ε η Ψ e A y (fun _ ↦ X) *
          dualPullbackOneForm ε η Ψ e A y (fun _ ↦ Y)) := by
  rw [signedInner_fderiv_eq_sum_pairedPullbackOneForm hε he X Y]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  simp only [dualPullbackOneForm_apply, pairedPullbackOneForm_apply]
  rw [show η A * (η A * signedInner ε (fderiv ℝ Ψ y X) (e y A) *
        (η A * signedInner ε (fderiv ℝ Ψ y Y) (e y A))) =
      (η A * η A) * (η A * (signedInner ε (fderiv ℝ Ψ y X) (e y A) *
        signedInner ε (fderiv ℝ Ψ y Y) (e y A))) by ring,
    he.isCausalSignVec.mul_self, one_mul]

/-- **Restricted submanifold metric**: for any adapted moving frame whose tangent image lies in
the span of the first `n` frame vectors,
`⟨dΨ_y(X), dΨ_y(Y)⟩_ε = ∑ i : Fin n, η_i w_i(X) w_i(Y)`. -/
theorem signedInner_fderiv_submanifold_eq_sum_paired_of_tangent_span {n k : ℕ}
    {ε η : Fin (n + k) → ℝ} {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ}
    {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ} {y : Fin n → ℝ}
    (hε : IsCausalSignVec ε) (he : IsPseudoOrthonormalFrame ε η (e y))
    (hadapt : ∀ X : Fin n → ℝ, ∃ c : Fin n → ℝ,
      fderiv ℝ Ψ y X = ∑ i : Fin n, c i • e y (Fin.castAdd k i))
    (X Y : Fin n → ℝ) :
    signedInner ε (fderiv ℝ Ψ y X) (fderiv ℝ Ψ y Y) =
      ∑ i : Fin n, η (Fin.castAdd k i) *
        (pairedPullbackOneForm ε Ψ e (Fin.castAdd k i) y (fun _ ↦ X) *
          pairedPullbackOneForm ε Ψ e (Fin.castAdd k i) y (fun _ ↦ Y)) := by
  rw [signedInner_fderiv_eq_sum_pairedPullbackOneForm hε he X Y, Fin.sum_univ_add]
  have hnorm : ∑ r : Fin k, η (Fin.natAdd n r) *
      (pairedPullbackOneForm ε Ψ e (Fin.natAdd n r) y (fun _ ↦ X) *
        pairedPullbackOneForm ε Ψ e (Fin.natAdd n r) y (fun _ ↦ Y)) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [pairedPullbackOneForm_normal_eq_zero_of_tangent_span he hadapt r]
    simp
  rw [hnorm, add_zero]

/-- **Restricted submanifold metric** using `dualPullbackOneForm`, for any adapted moving frame
whose tangent image lies in the span of the first `n` frame vectors:
`⟨dΨ_y(X), dΨ_y(Y)⟩_ε = ∑ i : Fin n, η_i θ_i(X) θ_i(Y)`. -/
theorem signedInner_fderiv_submanifold_eq_sum_dual_of_tangent_span {n k : ℕ}
    {ε η : Fin (n + k) → ℝ} {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ}
    {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ} {y : Fin n → ℝ}
    (hε : IsCausalSignVec ε) (he : IsPseudoOrthonormalFrame ε η (e y))
    (hadapt : ∀ X : Fin n → ℝ, ∃ c : Fin n → ℝ,
      fderiv ℝ Ψ y X = ∑ i : Fin n, c i • e y (Fin.castAdd k i))
    (X Y : Fin n → ℝ) :
    signedInner ε (fderiv ℝ Ψ y X) (fderiv ℝ Ψ y Y) =
      ∑ i : Fin n, η (Fin.castAdd k i) *
        (dualPullbackOneForm ε η Ψ e (Fin.castAdd k i) y (fun _ ↦ X) *
          dualPullbackOneForm ε η Ψ e (Fin.castAdd k i) y (fun _ ↦ Y)) := by
  rw [signedInner_fderiv_submanifold_eq_sum_paired_of_tangent_span hε he hadapt X Y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [dualPullbackOneForm_apply, pairedPullbackOneForm_apply]
  rw [show η (Fin.castAdd k i) * (η (Fin.castAdd k i) *
        signedInner ε (fderiv ℝ Ψ y X) (e y (Fin.castAdd k i)) *
        (η (Fin.castAdd k i) * signedInner ε (fderiv ℝ Ψ y Y) (e y (Fin.castAdd k i)))) =
      (η (Fin.castAdd k i) * η (Fin.castAdd k i)) * (η (Fin.castAdd k i) *
        (signedInner ε (fderiv ℝ Ψ y X) (e y (Fin.castAdd k i)) *
          signedInner ε (fderiv ℝ Ψ y Y) (e y (Fin.castAdd k i)))) by ring,
    he.isCausalSignVec.mul_self, one_mul]

/-- **Restricted submanifold metric**: on an adapted submanifold,
`⟨dΨ_y(X), dΨ_y(Y)⟩_ε = ∑ i : Fin n, η_i w_i(X) w_i(Y)`. -/
theorem signedInner_fderiv_submanifold_eq_sum_paired {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {D : (Fin n → ℝ) → Fin n → ℝ}
    {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ} {y : Fin n → ℝ}
    (hε : IsCausalSignVec ε) (hframe : IsOrthogonalAdaptedFrameAt ε η Ψ D e y)
    (hΨ : DifferentiableAt ℝ Ψ y) (X Y : Fin n → ℝ) :
    signedInner ε (fderiv ℝ Ψ y X) (fderiv ℝ Ψ y Y) =
      ∑ i : Fin n, η (Fin.castAdd k i) *
        (pairedPullbackOneForm ε Ψ e (Fin.castAdd k i) y (fun _ ↦ X) *
          pairedPullbackOneForm ε Ψ e (Fin.castAdd k i) y (fun _ ↦ Y)) := by
  rw [signedInner_fderiv_eq_sum_pairedPullbackOneForm hε hframe.isPseudoOrthonormalFrame X Y,
    Fin.sum_univ_add]
  have hnorm : ∑ r : Fin k, η (Fin.natAdd n r) *
      (pairedPullbackOneForm ε Ψ e (Fin.natAdd n r) y (fun _ ↦ X) *
        pairedPullbackOneForm ε Ψ e (Fin.natAdd n r) y (fun _ ↦ Y)) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [pairedPullbackOneForm_normal_eq_zero hframe hΨ r]
    simp
  rw [hnorm, add_zero]

/-- **Restricted submanifold metric** using `dualPullbackOneForm`:
`⟨dΨ_y(X), dΨ_y(Y)⟩_ε = ∑ i : Fin n, η_i θ_i(X) θ_i(Y)`. -/
theorem signedInner_fderiv_submanifold_eq_sum_dual {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {D : (Fin n → ℝ) → Fin n → ℝ}
    {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ} {y : Fin n → ℝ}
    (hε : IsCausalSignVec ε) (hframe : IsOrthogonalAdaptedFrameAt ε η Ψ D e y)
    (hΨ : DifferentiableAt ℝ Ψ y) (X Y : Fin n → ℝ) :
    signedInner ε (fderiv ℝ Ψ y X) (fderiv ℝ Ψ y Y) =
      ∑ i : Fin n, η (Fin.castAdd k i) *
        (dualPullbackOneForm ε η Ψ e (Fin.castAdd k i) y (fun _ ↦ X) *
          dualPullbackOneForm ε η Ψ e (Fin.castAdd k i) y (fun _ ↦ Y)) := by
  rw [signedInner_fderiv_submanifold_eq_sum_paired hε hframe hΨ X Y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [dualPullbackOneForm_apply, pairedPullbackOneForm_apply]
  rw [show η (Fin.castAdd k i) * (η (Fin.castAdd k i) *
        signedInner ε (fderiv ℝ Ψ y X) (e y (Fin.castAdd k i)) *
        (η (Fin.castAdd k i) * signedInner ε (fderiv ℝ Ψ y Y) (e y (Fin.castAdd k i)))) =
      (η (Fin.castAdd k i) * η (Fin.castAdd k i)) * (η (Fin.castAdd k i) *
        (signedInner ε (fderiv ℝ Ψ y X) (e y (Fin.castAdd k i)) *
          signedInner ε (fderiv ℝ Ψ y Y) (e y (Fin.castAdd k i)))) by ring,
    hframe.isPseudoOrthonormalFrame.isCausalSignVec.mul_self, one_mul]

/-- **Connection frame differential**:
`de_A(X) = ∑ B, η_B ω_{AB}(X) e_B`. -/
theorem fderiv_frame_eq_sum_connOneForm {p m : ℕ} {ε η : Fin m → ℝ}
    {e : (Fin p → ℝ) → Fin m → Fin m → ℝ} {y : Fin p → ℝ}
    (hε : IsCausalSignVec ε) (he : IsPseudoOrthonormalFrame ε η (e y))
    (A : Fin m) (X : Fin p → ℝ) :
    fderiv ℝ (fun z ↦ e z A) y X =
      ∑ B : Fin m, (η B * connOneForm ε e A B y (fun _ ↦ X)) • e y B := by
  conv_lhs => rw [eq_sum_dualOneForm_smul hε he (fderiv ℝ (fun z ↦ e z A) y X)]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [dualOneForm_apply]
  simp only [connOneForm_apply]

/-- **Skew-symmetry of connection 1-forms**:
`ω_{AB}(X) + ω_{BA}(X) = 0` when `e` is locally pseudo-orthonormal near `y`. -/
theorem connOneForm_add_swap_apply {p m : ℕ} {ε η : Fin m → ℝ}
    {e : (Fin p → ℝ) → Fin m → Fin m → ℝ} {y : Fin p → ℝ}
    (he_nhd : ∀ᶠ z in nhds y, IsPseudoOrthonormalFrame ε η (e z))
    (he_diff : DifferentiableAt ℝ e y) (A B : Fin m) (X : Fin p → ℝ) :
    connOneForm ε e A B y (fun _ ↦ X) + connOneForm ε e B A y (fun _ ↦ X) = 0 := by
  have heA : DifferentiableAt ℝ (fun z ↦ e z A) y := (differentiableAt_pi.mp he_diff) A
  have heB : DifferentiableAt ℝ (fun z ↦ e z B) y := (differentiableAt_pi.mp he_diff) B
  have hconst : (fun z ↦ signedInner ε (e z A) (e z B)) =ᶠ[nhds y]
      fun _ ↦ if A = B then η A else 0 :=
    he_nhd.mono fun z hz ↦ hz.signedInner_eq A B
  have hzero : HasFDerivAt (fun z ↦ signedInner ε (e z A) (e z B)) 0 y :=
    (hasFDerivAt_const (𝕜 := ℝ) (E := Fin p → ℝ)
      (if A = B then η A else 0) y).congr_of_eventuallyEq hconst
  have hc : DifferentiableAt ℝ (fun z ↦ signedInnerCLM ε (e z B)) y :=
    (signedInnerCLM ε).differentiableAt.comp y heB
  have hprod := hc.hasFDerivAt.clm_apply heA.hasFDerivAt
  have heq : (fun z ↦ (signedInnerCLM ε (e z B)) (e z A)) =
      fun z ↦ signedInner ε (e z A) (e z B) :=
    funext fun z ↦ (signedInnerCLM_apply ε (e z B) (e z A)).trans (signedInner_comm ε _ _)
  rw [heq] at hprod
  have huniq := congr_arg (fun L : (Fin p → ℝ) →L[ℝ] ℝ ↦ L X) (hprod.unique hzero)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply] at huniq
  have hd_clm : fderiv ℝ (fun z ↦ signedInnerCLM ε (e z B)) y X =
      signedInnerCLM ε (fderiv ℝ (fun z ↦ e z B) y X) := by
    have hcomp := (signedInnerCLM ε).hasFDerivAt.comp y heB.hasFDerivAt
    change HasFDerivAt (fun z ↦ signedInnerCLM ε (e z B)) _ y at hcomp
    rw [hcomp.fderiv]
    rfl
  rw [hd_clm, signedInnerCLM_apply, signedInnerCLM_apply, signedInner_comm ε (e y B)] at huniq
  simp only [connOneForm_apply]
  linarith [signedInner_comm ε (e y A) (fderiv ℝ (fun z ↦ e z B) y X)]

/-- 1-form form of skew-symmetry `ω_{AB}(y) + ω_{BA}(y) = 0`. -/
theorem connOneForm_add_swap {p m : ℕ} {ε η : Fin m → ℝ}
    {e : (Fin p → ℝ) → Fin m → Fin m → ℝ} {y : Fin p → ℝ}
    (he_nhd : ∀ᶠ z in nhds y, IsPseudoOrthonormalFrame ε η (e z))
    (he_diff : DifferentiableAt ℝ e y) (A B : Fin m) :
    connOneForm ε e A B y + connOneForm ε e B A y = 0 := by
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  exact connOneForm_add_swap_apply he_nhd he_diff A B (v 0)

end MetricAndConnectionIdentities

section CartanStructureEquations

private lemma pairedPullbackOneForm_differentiableAt {p m : ℕ} (ε : Fin m → ℝ)
    {Ψ : (Fin p → ℝ) → Fin m → ℝ} {e : (Fin p → ℝ) → Fin m → Fin m → ℝ} {y : Fin p → ℝ}
    (hΨ : ContDiffAt ℝ 2 Ψ y) (he : DifferentiableAt ℝ e y) (A : Fin m) :
    DifferentiableAt ℝ (pairedPullbackOneForm ε Ψ e A) y := by
  have hc : DifferentiableAt ℝ (fun z ↦ signedInnerCLM ε (e z A)) y :=
    (signedInnerCLM ε).differentiableAt.comp y ((differentiableAt_pi.mp he) A)
  have hu : DifferentiableAt ℝ (fderiv ℝ Ψ) y :=
    (hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hclm : DifferentiableAt ℝ (fun z ↦ (signedInnerCLM ε (e z A)).comp (fderiv ℝ Ψ z)) y :=
    hc.clm_comp hu
  let iso := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Fin p → ℝ) (F := ℝ)
    (0 : Fin 1)
  exact iso.toContinuousLinearMap.differentiableAt.comp y hclm

private lemma connOneForm_differentiableAt {p m : ℕ} (ε : Fin m → ℝ)
    {e : (Fin p → ℝ) → Fin m → Fin m → ℝ} {y : Fin p → ℝ}
    (he : ContDiffAt ℝ 2 e y) (A B : Fin m) :
    DifferentiableAt ℝ (connOneForm ε e A B) y := by
  have heA : ContDiffAt ℝ 2 (fun z ↦ e z A) y :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ Fin m → ℝ) A).contDiff
      |>.contDiffAt).comp y he
  have hc : DifferentiableAt ℝ (fun z ↦ signedInnerCLM ε (e z B)) y :=
    (signedInnerCLM ε).differentiableAt.comp y ((he.differentiableAt (by decide)) |>
      fun hd ↦ (differentiableAt_pi.mp hd) B)
  have hu : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ e z A)) y :=
    (heA.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hclm : DifferentiableAt ℝ
      (fun z ↦ (signedInnerCLM ε (e z B)).comp (fderiv ℝ (fun w ↦ e w A) z)) y :=
    hc.clm_comp hu
  let iso := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Fin p → ℝ) (F := ℝ)
    (0 : Fin 1)
  exact iso.toContinuousLinearMap.differentiableAt.comp y hclm

private lemma fderiv_pairedPullback_eval {p m : ℕ} (ε : Fin m → ℝ)
    {Ψ : (Fin p → ℝ) → Fin m → ℝ} {e : (Fin p → ℝ) → Fin m → Fin m → ℝ} {y : Fin p → ℝ}
    (hΨ : ContDiffAt ℝ 2 Ψ y) (he : DifferentiableAt ℝ e y) (A : Fin m) (v w : Fin p → ℝ) :
    fderiv ℝ (fun z ↦ pairedPullbackOneForm ε Ψ e A z (fun _ ↦ w)) y v =
      signedInner ε (fderiv ℝ (fderiv ℝ Ψ) y v w) (e y A) +
        signedInner ε (fderiv ℝ Ψ y w) (fderiv ℝ (fun z ↦ e z A) y v) := by
  have heq : (fun z ↦ pairedPullbackOneForm ε Ψ e A z (fun _ ↦ w)) =
      fun z ↦ (signedInnerCLM ε (e z A)) (fderiv ℝ Ψ z w) :=
    funext fun z ↦ by
      rw [pairedPullbackOneForm_apply, signedInner_comm, signedInnerCLM_apply]
  rw [heq]
  have hc : DifferentiableAt ℝ (fun z ↦ signedInnerCLM ε (e z A)) y :=
    (signedInnerCLM ε).differentiableAt.comp y ((differentiableAt_pi.mp he) A)
  have hfd : DifferentiableAt ℝ (fderiv ℝ Ψ) y :=
    (hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hu : DifferentiableAt ℝ (fun z ↦ fderiv ℝ Ψ z w) y :=
    hfd.clm_apply (differentiableAt_const w)
  have hclm := hc.hasFDerivAt.clm_apply hu.hasFDerivAt
  rw [hclm.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  have hdu : fderiv ℝ (fun z ↦ fderiv ℝ Ψ z w) y v = fderiv ℝ (fderiv ℝ Ψ) y v w := by
    have h1 := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const w y)
    rw [h1.fderiv]
    simp
  have hdc : fderiv ℝ (fun z ↦ signedInnerCLM ε (e z A)) y v =
      signedInnerCLM ε (fderiv ℝ (fun z ↦ e z A) y v) := by
    have hcomp := (signedInnerCLM ε).hasFDerivAt.comp y ((differentiableAt_pi.mp he) A).hasFDerivAt
    change HasFDerivAt (fun z ↦ signedInnerCLM ε (e z A)) _ y at hcomp
    rw [hcomp.fderiv]
    rfl
  rw [hdu, hdc, signedInnerCLM_apply, signedInnerCLM_apply, signedInner_comm ε (e y A),
    signedInner_comm ε (fderiv ℝ Ψ y w)]

private lemma fderiv_connOneForm_eval {p m : ℕ} (ε : Fin m → ℝ)
    {e : (Fin p → ℝ) → Fin m → Fin m → ℝ} {y : Fin p → ℝ}
    (he : ContDiffAt ℝ 2 e y) (A B : Fin m) (v w : Fin p → ℝ) :
    fderiv ℝ (fun z ↦ connOneForm ε e A B z (fun _ ↦ w)) y v =
      signedInner ε (fderiv ℝ (fderiv ℝ (fun z ↦ e z A)) y v w) (e y B) +
        signedInner ε (fderiv ℝ (fun z ↦ e z A) y w) (fderiv ℝ (fun z ↦ e z B) y v) := by
  have heq : (fun z ↦ connOneForm ε e A B z (fun _ ↦ w)) =
      fun z ↦ (signedInnerCLM ε (e z B)) (fderiv ℝ (fun z ↦ e z A) z w) :=
    funext fun z ↦ by
      rw [connOneForm_apply, signedInner_comm, signedInnerCLM_apply]
  rw [heq]
  have he_diff := he.differentiableAt (by decide)
  have heA : ContDiffAt ℝ 2 (fun z ↦ e z A) y :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ Fin m → ℝ) A).contDiff
      |>.contDiffAt).comp y he
  have hc : DifferentiableAt ℝ (fun z ↦ signedInnerCLM ε (e z B)) y :=
    (signedInnerCLM ε).differentiableAt.comp y ((differentiableAt_pi.mp he_diff) B)
  have hfd : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ e z A)) y :=
    (heA.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hu : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (fun z ↦ e z A) z w) y :=
    hfd.clm_apply (differentiableAt_const w)
  have hclm := hc.hasFDerivAt.clm_apply hu.hasFDerivAt
  rw [hclm.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  have hdu : fderiv ℝ (fun z ↦ fderiv ℝ (fun z ↦ e z A) z w) y v =
      fderiv ℝ (fderiv ℝ (fun z ↦ e z A)) y v w := by
    have h1 := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const w y)
    rw [h1.fderiv]
    simp
  have hdc : fderiv ℝ (fun z ↦ signedInnerCLM ε (e z B)) y v =
      signedInnerCLM ε (fderiv ℝ (fun z ↦ e z B) y v) := by
    have hcomp :=
      (signedInnerCLM ε).hasFDerivAt.comp y ((differentiableAt_pi.mp he_diff) B).hasFDerivAt
    change HasFDerivAt (fun z ↦ signedInnerCLM ε (e z B)) _ y at hcomp
    rw [hcomp.fderiv]
    rfl
  rw [hdu, hdc, signedInnerCLM_apply, signedInnerCLM_apply, signedInner_comm ε (e y B),
    signedInner_comm ε (fderiv ℝ (fun z ↦ e z A) y w)]

/-- **First Cartan structure equation** via Mathlib `extDeriv`:
`dw_A = ∑ B, η_B (ω_{AB} ∧ w_B)`. -/
theorem extDeriv_pairedPullbackOneForm {p m : ℕ} {ε η : Fin m → ℝ}
    {Ψ : (Fin p → ℝ) → Fin m → ℝ} {e : (Fin p → ℝ) → Fin m → Fin m → ℝ} {y : Fin p → ℝ}
    (hε : IsCausalSignVec ε) (he : IsPseudoOrthonormalFrame ε η (e y))
    (hΨ : ContDiffAt ℝ 2 Ψ y) (he_diff : DifferentiableAt ℝ e y) (A : Fin m)
    (v w : Fin p → ℝ) :
    extDeriv (pairedPullbackOneForm ε Ψ e A) y ![v, w] =
      ∑ B : Fin m, η B *
        ((RoughForm.wedge (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ)
          (connOneForm ε e A B) (pairedPullbackOneForm ε Ψ e B)) y ![v, w]) := by
  have hω := pairedPullbackOneForm_differentiableAt ε hΨ he_diff A
  rw [extDeriv_apply_pair_of_differentiableAt hω v w,
    fderiv_pairedPullback_eval ε hΨ he_diff A v w,
    fderiv_pairedPullback_eval ε hΨ he_diff A w v,
    (hΨ.isSymmSndFDerivAt (by simp)).eq v w]
  have hsub : signedInner ε (fderiv ℝ Ψ y w) (fderiv ℝ (fun z ↦ e z A) y v) -
      signedInner ε (fderiv ℝ Ψ y v) (fderiv ℝ (fun z ↦ e z A) y w) =
      ∑ B : Fin m, η B *
        (connOneForm ε e A B y (fun _ ↦ v) * pairedPullbackOneForm ε Ψ e B y (fun _ ↦ w) -
          connOneForm ε e A B y (fun _ ↦ w) * pairedPullbackOneForm ε Ψ e B y (fun _ ↦ v)) := by
    rw [fderiv_frame_eq_sum_connOneForm hε he A v, fderiv_frame_eq_sum_connOneForm hε he A w,
      signedInner_sum_right, signedInner_sum_right, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [signedInner_smul_right, signedInner_smul_right]
    simp only [pairedPullbackOneForm_apply]
    ring
  calc
    _ = signedInner ε (fderiv ℝ Ψ y w) (fderiv ℝ (fun z ↦ e z A) y v) -
          signedInner ε (fderiv ℝ Ψ y v) (fderiv ℝ (fun z ↦ e z A) y w) := by ring
    _ = ∑ B : Fin m, η B *
          (connOneForm ε e A B y (fun _ ↦ v) * pairedPullbackOneForm ε Ψ e B y (fun _ ↦ w) -
            connOneForm ε e A B y (fun _ ↦ w) * pairedPullbackOneForm ε Ψ e B y (fun _ ↦ v)) := hsub
    _ = _ := by
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        have hw := RoughForm.wedge_apply_one_one (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ)
          (connOneForm ε e A B) (pairedPullbackOneForm ε Ψ e B) y v w
        exact congrArg (η B * ·) hw.symm

/-- **First Cartan structure equation** as a `RoughForm` equality with `mextDeriv`. -/
theorem mextDeriv_pairedPullbackOneForm {p m : ℕ} {ε η : Fin m → ℝ}
    {Ψ : (Fin p → ℝ) → Fin m → ℝ} {e : (Fin p → ℝ) → Fin m → Fin m → ℝ} {y : Fin p → ℝ}
    (hε : IsCausalSignVec ε) (he : IsPseudoOrthonormalFrame ε η (e y))
    (hΨ : ContDiffAt ℝ 2 Ψ y) (he_diff : DifferentiableAt ℝ e y) (A : Fin m) :
    mextDeriv (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ) (F := ℝ)
        (pairedPullbackOneForm ε Ψ e A) y =
      ∑ B : Fin m, η B •
        ((RoughForm.wedge (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ)
          (connOneForm ε e A B) (pairedPullbackOneForm ε Ψ e B)) y) := by
  ext u
  have hu : (u : Fin 2 → Fin p → ℝ) = ![u 0, u 1] := (FinVec.etaExpand_eq _).symm
  have hL : mextDeriv (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ) (F := ℝ)
      (pairedPullbackOneForm ε Ψ e A) y u =
      extDeriv (pairedPullbackOneForm ε Ψ e A) y ![u 0, u 1] := by
    rw [mextDeriv_eq_extDeriv (E := Fin p → ℝ) (F := ℝ) (pairedPullbackOneForm ε Ψ e A) y]
    exact congrArg (extDeriv (pairedPullbackOneForm ε Ψ e A) y) hu
  have hR : (∑ B : Fin m, η B •
      ((RoughForm.wedge (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ)
        (connOneForm ε e A B) (pairedPullbackOneForm ε Ψ e B)) y)) u =
      ∑ B : Fin m, η B *
        ((RoughForm.wedge (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ)
          (connOneForm ε e A B) (pairedPullbackOneForm ε Ψ e B)) y ![u 0, u 1]) := by
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun B _ ↦ congrArg (η B * ·) ?_
    exact congrArg ((RoughForm.wedge (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ)
      (connOneForm ε e A B) (pairedPullbackOneForm ε Ψ e B)) y) hu
  rw [hL, hR, extDeriv_pairedPullbackOneForm hε he hΨ he_diff A (u 0) (u 1)]

/-- **First Cartan structure equation** for the dual coframe `θ_A = η_A w_A`:
`dθ_A = ∑ B, η_A (ω_{AB} ∧ θ_B)`. -/
theorem mextDeriv_dualPullbackOneForm {p m : ℕ} {ε η : Fin m → ℝ}
    {Ψ : (Fin p → ℝ) → Fin m → ℝ} {e : (Fin p → ℝ) → Fin m → Fin m → ℝ} {y : Fin p → ℝ}
    (hε : IsCausalSignVec ε) (he : IsPseudoOrthonormalFrame ε η (e y))
    (hΨ : ContDiffAt ℝ 2 Ψ y) (he_diff : DifferentiableAt ℝ e y) (A : Fin m) :
    mextDeriv (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ) (F := ℝ)
        (dualPullbackOneForm ε η Ψ e A) y =
      ∑ B : Fin m, η A •
        ((RoughForm.wedge (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ)
          (connOneForm ε e A B) (dualPullbackOneForm ε η Ψ e B)) y) := by
  ext u
  let u0 : Fin p → ℝ := u 0
  let u1 : Fin p → ℝ := u 1
  have hu : (u : Fin 2 → Fin p → ℝ) = ![u0, u1] := (FinVec.etaExpand_eq _).symm
  let φ : RoughForm 𝓘(ℝ, Fin p → ℝ) (Fin p → ℝ) ℝ 1 := pairedPullbackOneForm ε Ψ e A
  have hL : mextDeriv (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ) (F := ℝ)
      (dualPullbackOneForm ε η Ψ e A) y u =
      η A * (mextDeriv (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ) (F := ℝ) φ y u) := by
    change mextDeriv (η A • φ) y u = _
    rw [mextDeriv_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [hL, mextDeriv_pairedPullbackOneForm hε he hΨ he_diff A]
  have hR1 : (∑ B : Fin m, η B • ((RoughForm.wedge (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ)
      (connOneForm ε e A B) (pairedPullbackOneForm ε Ψ e B)) y)) u =
      ∑ B : Fin m, η B * ((RoughForm.wedge (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ)
        (connOneForm ε e A B) (pairedPullbackOneForm ε Ψ e B)) y ![u0, u1]) := by
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun B _ ↦ congrArg (η B * ·) ?_
    exact congrArg ((RoughForm.wedge (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ)
      (connOneForm ε e A B) (pairedPullbackOneForm ε Ψ e B)) y) hu
  have hR2 : (∑ B : Fin m, η A • ((RoughForm.wedge (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ)
      (connOneForm ε e A B) (dualPullbackOneForm ε η Ψ e B)) y)) u =
      ∑ B : Fin m, η A * ((RoughForm.wedge (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ)
        (connOneForm ε e A B) (dualPullbackOneForm ε η Ψ e B)) y ![u0, u1]) := by
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun B _ ↦ congrArg (η A * ·) ?_
    exact congrArg ((RoughForm.wedge (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ)
      (connOneForm ε e A B) (dualPullbackOneForm ε η Ψ e B)) y) hu
  rw [hR1, hR2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  have hw1 := RoughForm.wedge_apply_one_one (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ)
    (connOneForm ε e A B) (pairedPullbackOneForm ε Ψ e B) y u0 u1
  have hw2 := RoughForm.wedge_apply_one_one (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ)
    (connOneForm ε e A B) (dualPullbackOneForm ε η Ψ e B) y u0 u1
  rw [hw1, hw2]
  change η A * (η B * (connOneForm ε e A B y (fun _ ↦ u0) *
      pairedPullbackOneForm ε Ψ e B y (fun _ ↦ u1) -
    connOneForm ε e A B y (fun _ ↦ u1) *
      pairedPullbackOneForm ε Ψ e B y (fun _ ↦ u0))) =
    η A * (connOneForm ε e A B y (fun _ ↦ u0) *
      dualPullbackOneForm ε η Ψ e B y (fun _ ↦ u1) -
    connOneForm ε e A B y (fun _ ↦ u1) *
      dualPullbackOneForm ε η Ψ e B y (fun _ ↦ u0))
  simp only [dualPullbackOneForm_apply, pairedPullbackOneForm_apply]
  ring

/-- **Second Cartan structure equation** via Mathlib `extDeriv`:
`dω_{AB} = ∑ C, η_C (ω_{AC} ∧ ω_{CB})`. -/
theorem extDeriv_connOneForm {p m : ℕ} {ε η : Fin m → ℝ}
    {e : (Fin p → ℝ) → Fin m → Fin m → ℝ} {y : Fin p → ℝ}
    (hε : IsCausalSignVec ε) (he_nhd : ∀ᶠ z in nhds y, IsPseudoOrthonormalFrame ε η (e z))
    (he2 : ContDiffAt ℝ 2 e y) (A B : Fin m) (v w : Fin p → ℝ) :
    extDeriv (connOneForm ε e A B) y ![v, w] =
      ∑ C : Fin m, η C * ((RoughForm.wedge (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ)
        (connOneForm ε e A C) (connOneForm ε e C B)) y ![v, w]) := by
  have he := he_nhd.self_of_nhds
  have he_diff := he2.differentiableAt (by decide)
  have hω := connOneForm_differentiableAt ε he2 A B
  have heA : ContDiffAt ℝ 2 (fun z ↦ e z A) y :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ Fin m → ℝ) A).contDiff
      |>.contDiffAt).comp y he2
  rw [extDeriv_apply_pair_of_differentiableAt hω v w,
    fderiv_connOneForm_eval ε he2 A B v w,
    fderiv_connOneForm_eval ε he2 A B w v,
    (heA.isSymmSndFDerivAt (by simp)).eq v w]
  have hskew_w := connOneForm_add_swap_apply he_nhd he_diff B
  have hsub :
      signedInner ε (fderiv ℝ (fun z ↦ e z A) y w) (fderiv ℝ (fun z ↦ e z B) y v) -
        signedInner ε (fderiv ℝ (fun z ↦ e z A) y v) (fderiv ℝ (fun z ↦ e z B) y w) =
      ∑ C : Fin m, η C *
        (connOneForm ε e A C y (fun _ ↦ v) * connOneForm ε e C B y (fun _ ↦ w) -
          connOneForm ε e A C y (fun _ ↦ w) * connOneForm ε e C B y (fun _ ↦ v)) := by
    rw [fderiv_frame_eq_sum_connOneForm hε he A v, fderiv_frame_eq_sum_connOneForm hε he A w,
      signedInner_sum_left, signedInner_sum_left, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [signedInner_smul_left, signedInner_smul_left]
    simp only [connOneForm_apply]
    have hCv : connOneForm ε e B C y (fun _ ↦ v) = -connOneForm ε e C B y (fun _ ↦ v) :=
      eq_neg_of_add_eq_zero_left (hskew_w C v)
    have hCw : connOneForm ε e B C y (fun _ ↦ w) = -connOneForm ε e C B y (fun _ ↦ w) :=
      eq_neg_of_add_eq_zero_left (hskew_w C w)
    simp only [connOneForm_apply] at hCv hCw
    rw [signedInner_comm ε (e y C), hCv, signedInner_comm ε (e y C), hCw]
    ring
  calc
    _ = signedInner ε (fderiv ℝ (fun z ↦ e z A) y w) (fderiv ℝ (fun z ↦ e z B) y v) -
          signedInner ε (fderiv ℝ (fun z ↦ e z A) y v) (fderiv ℝ (fun z ↦ e z B) y w) := by ring
    _ = ∑ C : Fin m, η C *
          (connOneForm ε e A C y (fun _ ↦ v) * connOneForm ε e C B y (fun _ ↦ w) -
            connOneForm ε e A C y (fun _ ↦ w) * connOneForm ε e C B y (fun _ ↦ v)) := hsub
    _ = _ := by
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        have hw := RoughForm.wedge_apply_one_one (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ)
          (connOneForm ε e A C) (connOneForm ε e C B) y v w
        exact congrArg (η C * ·) hw.symm

/-- **Second Cartan structure equation** as a `RoughForm` equality with `mextDeriv`. -/
theorem mextDeriv_connOneForm {p m : ℕ} {ε η : Fin m → ℝ}
    {e : (Fin p → ℝ) → Fin m → Fin m → ℝ} {y : Fin p → ℝ}
    (hε : IsCausalSignVec ε) (he_nhd : ∀ᶠ z in nhds y, IsPseudoOrthonormalFrame ε η (e z))
    (he2 : ContDiffAt ℝ 2 e y) (A B : Fin m) :
    mextDeriv (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ) (F := ℝ)
        (connOneForm ε e A B) y =
      ∑ C : Fin m, η C • ((RoughForm.wedge (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ)
        (connOneForm ε e A C) (connOneForm ε e C B)) y) := by
  ext u
  have hu : (u : Fin 2 → Fin p → ℝ) = ![u 0, u 1] := (FinVec.etaExpand_eq _).symm
  have hL : mextDeriv (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ) (F := ℝ)
      (connOneForm ε e A B) y u =
      extDeriv (connOneForm ε e A B) y ![u 0, u 1] := by
    rw [mextDeriv_eq_extDeriv (E := Fin p → ℝ) (F := ℝ) (connOneForm ε e A B) y]
    exact congrArg (extDeriv (connOneForm ε e A B) y) hu
  have hR : (∑ C : Fin m, η C • ((RoughForm.wedge (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ)
      (connOneForm ε e A C) (connOneForm ε e C B)) y)) u =
      ∑ C : Fin m, η C * ((RoughForm.wedge (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ)
        (connOneForm ε e A C) (connOneForm ε e C B)) y ![u 0, u 1]) := by
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun C _ ↦ congrArg (η C * ·) ?_
    exact congrArg ((RoughForm.wedge (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ)
      (connOneForm ε e A C) (connOneForm ε e C B)) y) hu
  rw [hL, hR, extDeriv_connOneForm hε he_nhd he2 A B (u 0) (u 1)]

end CartanStructureEquations

section SmoothFormPackaging

private def toModelRoughForm {p : ℕ}
    (φ : (Fin p → ℝ) → (Fin p → ℝ) [⋀^Fin 1]→L[ℝ] ℝ) :
    RoughForm 𝓘(ℝ, Fin p → ℝ) (Fin p → ℝ) ℝ 1 :=
  φ

private lemma isSmoothForm_of_modelSpace_one {p : ℕ}
    {φ : (Fin p → ℝ) → (Fin p → ℝ) [⋀^Fin 1]→L[ℝ] ℝ}
    (hφ : ∀ v : Fin p → ℝ, ContDiff ℝ ∞ fun y ↦ φ y (fun _ ↦ v)) :
    IsSmoothForm 𝓘(ℝ, Fin p → ℝ) ∞ (toModelRoughForm φ) := by
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x v
  have hfun : (fun y : Fin p → ℝ ↦
      (toModelRoughForm φ) y
        ((trivializationAt (Fin p → ℝ) (TangentSpace 𝓘(ℝ, Fin p → ℝ)) x).symmL ℝ y ∘ v)) =
      fun y ↦ φ y (fun _ ↦ v 0) := by
    funext y
    change φ y _ = φ y _
    congr 1
    funext i
    fin_cases i
    rw [TangentBundle.symmL_model_space]
    rfl
  rw [hfun]
  exact (hφ (v 0)).contMDiff.contMDiffAt

/-- Smooth bundle-form packaging of `pairedPullbackOneForm` on `Fin p → ℝ`. -/
noncomputable def pairedPullbackSmoothForm {p m : ℕ} (ε : Fin m → ℝ)
    (Ψ : (Fin p → ℝ) → Fin m → ℝ) (hΨ : ContDiff ℝ ∞ Ψ)
    (e : (Fin p → ℝ) → Fin m → Fin m → ℝ) (he : ContDiff ℝ ∞ e) (A : Fin m) :
    SmoothForm 𝓘(ℝ, Fin p → ℝ) (Fin p → ℝ) ℝ 1 :=
  ⟨toModelRoughForm (pairedPullbackOneForm ε Ψ e A), by
    apply IsSmoothForm.mem_smoothBundleForms
    refine isSmoothForm_of_modelSpace_one fun v ↦ ?_
    have heq : (fun y ↦ pairedPullbackOneForm ε Ψ e A y (fun _ ↦ v)) =
        fun y ↦ (signedInnerCLM ε (e y A)) (fderiv ℝ Ψ y v) :=
      funext fun y ↦ by
        rw [pairedPullbackOneForm_apply, signedInner_comm, signedInnerCLM_apply]
    rw [heq]
    have heA : ContDiff ℝ ∞ fun y ↦ e y A :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ Fin m → ℝ) A).contDiff.comp he
    have hc : ContDiff ℝ ∞ fun y ↦ signedInnerCLM ε (e y A) :=
      (signedInnerCLM ε).contDiff.comp heA
    have hu : ContDiff ℝ ∞ fun y ↦ fderiv ℝ Ψ y v :=
      (hΨ.fderiv_right (by simp)).clm_apply contDiff_const
    exact hc.clm_apply hu⟩

/-- Evaluation of `pairedPullbackSmoothForm` recovers `pairedPullbackOneForm`. -/
@[simp] theorem pairedPullbackSmoothForm_apply {p m : ℕ} (ε : Fin m → ℝ)
    (Ψ : (Fin p → ℝ) → Fin m → ℝ) (hΨ : ContDiff ℝ ∞ Ψ)
    (e : (Fin p → ℝ) → Fin m → Fin m → ℝ) (he : ContDiff ℝ ∞ e) (A : Fin m)
    (y : Fin p → ℝ) (v : Fin 1 → Fin p → ℝ) :
    (pairedPullbackSmoothForm ε Ψ hΨ e he A).1 y v =
      pairedPullbackOneForm ε Ψ e A y v := by rfl

/-- Smooth bundle-form packaging of `dualPullbackOneForm` on `Fin p → ℝ`. -/
noncomputable def dualPullbackSmoothForm {p m : ℕ} (ε η : Fin m → ℝ)
    (Ψ : (Fin p → ℝ) → Fin m → ℝ) (hΨ : ContDiff ℝ ∞ Ψ)
    (e : (Fin p → ℝ) → Fin m → Fin m → ℝ) (he : ContDiff ℝ ∞ e) (A : Fin m) :
    SmoothForm 𝓘(ℝ, Fin p → ℝ) (Fin p → ℝ) ℝ 1 :=
  η A • pairedPullbackSmoothForm ε Ψ hΨ e he A

/-- Evaluation of `dualPullbackSmoothForm` recovers `dualPullbackOneForm`. -/
@[simp] theorem dualPullbackSmoothForm_apply {p m : ℕ} (ε η : Fin m → ℝ)
    (Ψ : (Fin p → ℝ) → Fin m → ℝ) (hΨ : ContDiff ℝ ∞ Ψ)
    (e : (Fin p → ℝ) → Fin m → Fin m → ℝ) (he : ContDiff ℝ ∞ e) (A : Fin m)
    (y : Fin p → ℝ) (v : Fin 1 → Fin p → ℝ) :
    (dualPullbackSmoothForm ε η Ψ hΨ e he A).1 y v =
      dualPullbackOneForm ε η Ψ e A y v := by rfl

/-- Smooth bundle-form packaging of `connOneForm` on `Fin p → ℝ`. -/
noncomputable def connSmoothForm {p m : ℕ} (ε : Fin m → ℝ)
    (e : (Fin p → ℝ) → Fin m → Fin m → ℝ) (he : ContDiff ℝ ∞ e) (A B : Fin m) :
    SmoothForm 𝓘(ℝ, Fin p → ℝ) (Fin p → ℝ) ℝ 1 :=
  ⟨toModelRoughForm (connOneForm ε e A B), by
    apply IsSmoothForm.mem_smoothBundleForms
    refine isSmoothForm_of_modelSpace_one fun v ↦ ?_
    have heq : (fun y ↦ connOneForm ε e A B y (fun _ ↦ v)) =
        fun y ↦ (signedInnerCLM ε (e y B)) (fderiv ℝ (fun z ↦ e z A) y v) :=
      funext fun y ↦ by
        rw [connOneForm_apply, signedInner_comm, signedInnerCLM_apply]
    rw [heq]
    have heA : ContDiff ℝ ∞ fun y ↦ e y A :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ Fin m → ℝ) A).contDiff.comp he
    have heB : ContDiff ℝ ∞ fun y ↦ e y B :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ Fin m → ℝ) B).contDiff.comp he
    have hc : ContDiff ℝ ∞ fun y ↦ signedInnerCLM ε (e y B) :=
      (signedInnerCLM ε).contDiff.comp heB
    have hu : ContDiff ℝ ∞ fun y ↦ fderiv ℝ (fun z ↦ e z A) y v :=
      (heA.fderiv_right (by simp)).clm_apply contDiff_const
    exact hc.clm_apply hu⟩

/-- Evaluation of `connSmoothForm` recovers `connOneForm`. -/
@[simp] theorem connSmoothForm_apply {p m : ℕ} (ε : Fin m → ℝ)
    (e : (Fin p → ℝ) → Fin m → Fin m → ℝ) (he : ContDiff ℝ ∞ e) (A B : Fin m)
    (y : Fin p → ℝ) (v : Fin 1 → Fin p → ℝ) :
    (connSmoothForm ε e he A B).1 y v = connOneForm ε e A B y v := by rfl

/-- Global **first Cartan structure equation** in `TauCeti.SmoothForm` via
`TauCeti.mextDeriv` and `TauCeti.SmoothForm.wedge`. -/
theorem mextDeriv_pairedPullbackSmoothForm {p m : ℕ} {ε η : Fin m → ℝ}
    {Ψ : (Fin p → ℝ) → Fin m → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    {e : (Fin p → ℝ) → Fin m → Fin m → ℝ} (he : ContDiff ℝ ∞ e)
    (hε : IsCausalSignVec ε) (horth : ∀ y : Fin p → ℝ, IsPseudoOrthonormalFrame ε η (e y))
    (A : Fin m) :
    mextDeriv (pairedPullbackSmoothForm ε Ψ hΨ e he A).1 =
      (∑ B : Fin m, η B • (connSmoothForm ε e he A B).wedge
        (pairedPullbackSmoothForm ε Ψ hΨ e he B)).1 := by
  funext y
  have hΨ2 : ContDiffAt ℝ 2 Ψ y := hΨ.contDiffAt.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have he1 : DifferentiableAt ℝ e y := he.differentiable (by decide) y
  have hmeq : mextDeriv (pairedPullbackSmoothForm ε Ψ hΨ e he A).1 y =
      mextDeriv (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ) (F := ℝ)
        (pairedPullbackOneForm ε Ψ e A) y := rfl
  rw [hmeq, mextDeriv_pairedPullbackOneForm hε (horth y) hΨ2 he1 A]
  ext u
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    SmoothForm.coe_wedge, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply]
  rfl

/-- Global **second Cartan structure equation** in `TauCeti.SmoothForm` via
`TauCeti.mextDeriv` and `TauCeti.SmoothForm.wedge`. -/
theorem mextDeriv_connSmoothForm {p m : ℕ} {ε η : Fin m → ℝ}
    {e : (Fin p → ℝ) → Fin m → Fin m → ℝ} (he : ContDiff ℝ ∞ e)
    (hε : IsCausalSignVec ε) (horth : ∀ y : Fin p → ℝ, IsPseudoOrthonormalFrame ε η (e y))
    (A B : Fin m) :
    mextDeriv (connSmoothForm ε e he A B).1 =
      (∑ C : Fin m, η C • (connSmoothForm ε e he A C).wedge (connSmoothForm ε e he C B)).1 := by
  funext y
  have he2 : ContDiffAt ℝ 2 e y := he.contDiffAt.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have hmeq : mextDeriv (connSmoothForm ε e he A B).1 y =
      mextDeriv (I := 𝓘(ℝ, Fin p → ℝ)) (M := Fin p → ℝ) (F := ℝ)
        (connOneForm ε e A B) y := rfl
  rw [hmeq, mextDeriv_connOneForm hε (Filter.Eventually.of_forall horth) he2 A B]
  ext u
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    SmoothForm.coe_wedge, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply]
  rfl

end SmoothFormPackaging

section CartanLemma

private lemma exists_dualVecs_of_linearIndependent {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} {θ : Fin n → V →ₗ[ℝ] ℝ} (hθ : LinearIndependent ℝ θ) :
    ∃ u : Fin n → V, ∀ i j : Fin n, θ i (u j) = if i = j then 1 else 0 := by
  let Φ : V →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi θ
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨f, hf_ne, hf_map⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
    have hcoeff : ∑ i : Fin n, f (Pi.single i 1) • θ i = 0 := by
      ext x
      have hfx : f (Φ x) = 0 := by
        have hxmem : f (Φ x) ∈ (LinearMap.range Φ).map f := ⟨Φ x, ⟨x, rfl⟩, rfl⟩
        rw [hf_map] at hxmem
        exact hxmem
      have hdecomp : Φ x = ∑ i : Fin n, θ i x • Pi.single i (1 : ℝ) := by
        ext j
        simp [Φ, Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum] at hfx
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul]
      simpa [smul_eq_mul, mul_comm] using hfx
    have hzero : ∀ i : Fin n, f (Pi.single i 1) = 0 := fun i ↦
      linearIndependent_iff'.mp hθ Finset.univ (fun k ↦ f (Pi.single k 1)) hcoeff i
        (Finset.mem_univ i)
    apply hf_ne
    refine LinearMap.ext fun v ↦ ?_
    have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp [hzero]
  choose u hu using fun j : Fin n ↦ hsurj (Pi.single j 1)
  refine ⟨u, fun i j ↦ ?_⟩
  have hpi := congr_fun (hu j) i
  simpa [Φ, Pi.single_apply, eq_comm] using hpi

/-- **Cartan's Lemma (algebraic, unweighted)**: on any real vector space `V`, if linearly
independent 1-forms `θ_0, ..., θ_{n-1}` and 1-forms `α_0, ..., α_{n-1}` satisfy
`∑ i, (α_i ∧ θ_i) = 0`, then `α_i = ∑ j, h_{ij} θ_j` with symmetric `h_{ij} = h_{ji}`. -/
theorem cartanLemma_of_sum_wedge_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {α θ : Fin n → V →ₗ[ℝ] ℝ} (hθ : LinearIndependent ℝ θ)
    (hsum : ∀ v w : V, ∑ i : Fin n, (α i v * θ i w - α i w * θ i v) = 0) :
    ∃ h : Fin n → Fin n → ℝ,
      (∀ i j : Fin n, h i j = h j i) ∧
      ∀ (i : Fin n) (v : V), α i v = ∑ j : Fin n, h i j * θ j v := by
  obtain ⟨u, hu⟩ := exists_dualVecs_of_linearIndependent hθ
  refine ⟨fun i j ↦ α i (u j), fun i j ↦ ?_, fun i v ↦ ?_⟩
  · have h := hsum (u j) (u i)
    have h1 : ∑ k : Fin n, α k (u j) * θ k (u i) = α i (u j) := by
      rw [Finset.sum_eq_single i]
      · simp [hu i i]
      · intro k _ hki
        simp [hu k i, hki]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have h2 : ∑ k : Fin n, α k (u i) * θ k (u j) = α j (u i) := by
      rw [Finset.sum_eq_single j]
      · simp [hu j j]
      · intro k _ hkj
        simp [hu k j, hkj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [Finset.sum_sub_distrib, h1, h2] at h
    linarith
  · let r : V := v - ∑ j : Fin n, θ j v • u j
    have hr : ∀ k : Fin n, θ k r = 0 := fun k ↦ by
      simp only [r, map_sub, map_sum, LinearMap.map_smul, smul_eq_mul, hu k]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [Ne.symm hjk]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    have h0 := hsum r (u i)
    have hL : ∑ k : Fin n, α k r * θ k (u i) = α i r := by
      rw [Finset.sum_eq_single i]
      · simp [hu i i]
      · intro k _ hki
        simp [hu k i, hki]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hR : ∑ k : Fin n, α k (u i) * θ k r = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hr k, mul_zero]
    rw [Finset.sum_sub_distrib, hL, hR, sub_zero] at h0
    have hlin : α i v - ∑ j : Fin n, θ j v * α i (u j) = α i r := by
      simp only [r, map_sub, map_sum, LinearMap.map_smul, smul_eq_mul]
    rw [h0] at hlin
    linarith [show ∑ j : Fin n, θ j v * α i (u j) = ∑ j : Fin n, α i (u j) * θ j v from
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _]

/-- **Cartan's Lemma (signed coframe form)**: if `η` is causal, `w_0, ..., w_{n-1}` are linearly
independent, and `∑ i, η_i (α_i ∧ w_i) = 0`, then `α_i = ∑ j, η_j h_{ij} w_j` with symmetric
`h_{ij} = h_{ji}`. -/
theorem cartanLemma_signed_of_sum_wedge_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {η : Fin n → ℝ} (hη : IsCausalSignVec η) {α w : Fin n → V →ₗ[ℝ] ℝ}
    (hw : LinearIndependent ℝ w)
    (hsum : ∀ u v : V, ∑ i : Fin n, η i * (α i u * w i v - α i v * w i u) = 0) :
    ∃ h : Fin n → Fin n → ℝ,
      (∀ i j : Fin n, h i j = h j i) ∧
      ∀ (i : Fin n) (v : V), α i v = ∑ j : Fin n, η j * h i j * w j v := by
  let θ : Fin n → V →ₗ[ℝ] ℝ := fun i ↦ η i • w i
  have hθ : LinearIndependent ℝ θ := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have hsum' : ∑ j ∈ s, (c j * η j) • w j = 0 := by
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hc
      rw [smul_smul]
    have hcη : c i * η i = 0 := linearIndependent_iff'.mp hw s (fun j ↦ c j * η j) hsum' i hi
    exact (mul_eq_zero.mp hcη).resolve_right (hη.ne_zero i)
  have hsumθ : ∀ u v : V, ∑ i : Fin n, (α i u * θ i v - α i v * θ i u) = 0 := fun u v ↦ by
    have h := hsum u v
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [θ, LinearMap.smul_apply, smul_eq_mul]
    ring
  obtain ⟨h, hsym, hexp⟩ := cartanLemma_of_sum_wedge_eq_zero hθ hsumθ
  refine ⟨h, hsym, fun i v ↦ ?_⟩
  rw [hexp i v]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [θ, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Symmetry of `paramSecondFFCoeff` derived directly from Cartan's structure equation
`dw_{n+r} = 0` without differentiating the scale functions `D`. -/
theorem cartan_secondFF_symm_of_extDeriv_normal_eq_zero {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {D : (Fin n → ℝ) → Fin n → ℝ}
    {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ} {y : Fin n → ℝ}
    (hε : IsCausalSignVec ε)
    (hframe_nhd : ∀ᶠ z in nhds y, IsOrthogonalAdaptedFrameAt ε η Ψ D e z)
    (hΨ : ContDiffAt ℝ 2 Ψ y) (he : DifferentiableAt ℝ e y) (i j : Fin n) (r : Fin k) :
    paramSecondFFCoeff ε D e y i j r = paramSecondFFCoeff ε D e y j i r := by
  have hΨ_nhd : ∀ᶠ z in nhds y, DifferentiableAt ℝ Ψ z :=
    (hΨ.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by decide)
  have hev_zero : pairedPullbackOneForm ε Ψ e (Fin.natAdd n r) =ᶠ[nhds y] 0 := by
    filter_upwards [hframe_nhd, hΨ_nhd] with z hfz hΨz
    exact pairedPullbackOneForm_normal_eq_zero hfz hΨz r
  have hex_zero : extDeriv (pairedPullbackOneForm ε Ψ e (Fin.natAdd n r)) y = 0 := by
    have h0 : (0 : (Fin n → ℝ) → (Fin n → ℝ) [⋀^Fin 1]→L[ℝ] ℝ) = fun _ ↦ 0 := rfl
    rw [hev_zero.extDeriv_eq, h0]
    ext v
    rw [extDeriv_apply (differentiableAt_const (0 : (Fin n → ℝ) [⋀^Fin 1]→L[ℝ] ℝ))]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    simp
  have hframe := hframe_nhd.self_of_nhds
  have he_nhd := hframe_nhd.mono fun z hfz ↦ hfz.isPseudoOrthonormalFrame
  have hstruct := extDeriv_pairedPullbackOneForm hε hframe.isPseudoOrthonormalFrame hΨ he
    (Fin.natAdd n r) (coordFrameVec D i y) (coordFrameVec D j y)
  rw [hex_zero, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, Fin.sum_univ_add] at hstruct
  have hnorm_sum :
      ∑ s : Fin k, η (Fin.natAdd n s) *
        ((RoughForm.wedge (I := 𝓘(ℝ, Fin n → ℝ)) (M := Fin n → ℝ)
          (connOneForm ε e (Fin.natAdd n r) (Fin.natAdd n s))
          (pairedPullbackOneForm ε Ψ e (Fin.natAdd n s))) y
            ![coordFrameVec D i y, coordFrameVec D j y]) = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hw := RoughForm.wedge_apply_one_one (I := 𝓘(ℝ, Fin n → ℝ)) (M := Fin n → ℝ)
      (connOneForm ε e (Fin.natAdd n r) (Fin.natAdd n s))
      (pairedPullbackOneForm ε Ψ e (Fin.natAdd n s)) y (coordFrameVec D i y) (coordFrameVec D j y)
    rw [hw]
    change η (Fin.natAdd n s) *
        (connOneForm ε e (Fin.natAdd n r) (Fin.natAdd n s) y (fun _ ↦ coordFrameVec D i y) *
          pairedPullbackOneForm ε Ψ e (Fin.natAdd n s) y (fun _ ↦ coordFrameVec D j y) -
        connOneForm ε e (Fin.natAdd n r) (Fin.natAdd n s) y (fun _ ↦ coordFrameVec D j y) *
          pairedPullbackOneForm ε Ψ e (Fin.natAdd n s) y (fun _ ↦ coordFrameVec D i y)) = 0
    rw [pairedPullbackOneForm_normal_eq_zero hframe (hΨ.differentiableAt (by decide)) s]
    simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply, mul_zero, sub_self]
  rw [hnorm_sum, add_zero] at hstruct
  have htan_sum :
      ∑ p : Fin n, η (Fin.castAdd k p) *
        ((RoughForm.wedge (I := 𝓘(ℝ, Fin n → ℝ)) (M := Fin n → ℝ)
          (connOneForm ε e (Fin.natAdd n r) (Fin.castAdd k p))
          (pairedPullbackOneForm ε Ψ e (Fin.castAdd k p))) y
            ![coordFrameVec D i y, coordFrameVec D j y]) =
        paramSecondFFCoeff ε D e y j i r - paramSecondFFCoeff ε D e y i j r := by
    have hterm : ∀ p : Fin n,
        η (Fin.castAdd k p) *
          ((RoughForm.wedge (I := 𝓘(ℝ, Fin n → ℝ)) (M := Fin n → ℝ)
            (connOneForm ε e (Fin.natAdd n r) (Fin.castAdd k p))
            (pairedPullbackOneForm ε Ψ e (Fin.castAdd k p))) y
              ![coordFrameVec D i y, coordFrameVec D j y]) =
          (if p = j then connOneForm ε e (Fin.natAdd n r) (Fin.castAdd k j) y
              (fun _ ↦ coordFrameVec D i y) else 0) +
            (if p = i then -(connOneForm ε e (Fin.natAdd n r) (Fin.castAdd k i) y
              (fun _ ↦ coordFrameVec D j y)) else 0) := by
      intro p
      have hw := RoughForm.wedge_apply_one_one (I := 𝓘(ℝ, Fin n → ℝ)) (M := Fin n → ℝ)
        (connOneForm ε e (Fin.natAdd n r) (Fin.castAdd k p))
        (pairedPullbackOneForm ε Ψ e (Fin.castAdd k p)) y
        (coordFrameVec D i y) (coordFrameVec D j y)
      rw [hw]
      change η (Fin.castAdd k p) *
          (connOneForm ε e (Fin.natAdd n r) (Fin.castAdd k p) y (fun _ ↦ coordFrameVec D i y) *
            pairedPullbackOneForm ε Ψ e (Fin.castAdd k p) y (fun _ ↦ coordFrameVec D j y) -
          connOneForm ε e (Fin.natAdd n r) (Fin.castAdd k p) y (fun _ ↦ coordFrameVec D j y) *
            pairedPullbackOneForm ε Ψ e (Fin.castAdd k p) y (fun _ ↦ coordFrameVec D i y)) = _
      rw [pairedPullbackOneForm_coordFrameVec hframe (hΨ.differentiableAt (by decide))
          (Fin.castAdd k p) i,
        pairedPullbackOneForm_coordFrameVec hframe (hΨ.differentiableAt (by decide))
          (Fin.castAdd k p) j]
      simp only [Fin.castAdd_inj]
      have hsq : η (Fin.castAdd k p) * η (Fin.castAdd k p) = 1 :=
        hframe.isPseudoOrthonormalFrame.isCausalSignVec.mul_self _
      by_cases hpi : p = i <;> by_cases hpj : p = j
      · subst hpi; subst hpj; simp only [ite_true]; ring
      · subst hpi; simp only [hpj, ite_true, ite_false]
        linear_combination
          -(connOneForm ε e (Fin.natAdd n r) (Fin.castAdd k p) y
            (fun _ ↦ coordFrameVec D j y)) * hsq
      · subst hpj; simp only [hpi, ite_true, ite_false]
        linear_combination
          (connOneForm ε e (Fin.natAdd n r) (Fin.castAdd k p) y
            (fun _ ↦ coordFrameVec D i y)) * hsq
      · simp only [hpi, hpj, ite_false]; ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hskew_i := connOneForm_add_swap_apply he_nhd he (Fin.castAdd k i) (Fin.natAdd n r)
      (coordFrameVec D j y)
    have hskew_j := connOneForm_add_swap_apply he_nhd he (Fin.castAdd k j) (Fin.natAdd n r)
      (coordFrameVec D i y)
    have hi_eq := connOneForm_tangent_normal_coordFrameVec (D := D) ε he j i r
    have hj_eq := connOneForm_tangent_normal_coordFrameVec (D := D) ε he i j r
    linarith
  linarith

/-- **Submanifold Cartan's Lemma (Eq. 2.11, pairing coframe)**:
for an orthogonally parameterized submanifold `Ψ : (Fin n → ℝ) → E_ε^{n+k}`,
`ω_{i, n+r} = ∑ j, η_j h_{ij}^{n+r} w_j` with `h_{ij}^{n+r} = paramSecondFFCoeff`. -/
theorem connOneForm_tangent_normal_eq_sum_pairedPullback {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {D : (Fin n → ℝ) → Fin n → ℝ}
    {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ} {y : Fin n → ℝ}
    (hε : IsCausalSignVec ε)
    (hframe_nhd : ∀ᶠ z in nhds y, IsOrthogonalAdaptedFrameAt ε η Ψ D e z)
    (hΨ : ContDiffAt ℝ 2 Ψ y) (he : DifferentiableAt ℝ e y) (i : Fin n) (r : Fin k)
    (X : Fin n → ℝ) :
    connOneForm ε e (Fin.castAdd k i) (Fin.natAdd n r) y (fun _ ↦ X) =
      ∑ j : Fin n, η (Fin.castAdd k j) * paramSecondFFCoeff ε D e y i j r *
        pairedPullbackOneForm ε Ψ e (Fin.castAdd k j) y (fun _ ↦ X) := by
  have hframe := hframe_nhd.self_of_nhds
  have hΨ1 : DifferentiableAt ℝ Ψ y := hΨ.differentiableAt (by decide)
  have hX : X = ∑ j : Fin n, (X j * D y j) • coordFrameVec D j y := by
    ext p
    rw [Finset.sum_apply, Finset.sum_eq_single p]
    · rw [Pi.smul_apply, coordFrameVec_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        smul_eq_mul, mul_one, mul_assoc, mul_inv_cancel₀ (hframe.scale_ne_zero p), mul_one]
    · intro j _ hjp
      simp [coordFrameVec_apply, Pi.single_eq_of_ne hjp.symm]
    · intro hp
      exact absurd (Finset.mem_univ p) hp
  have hLHS : connOneForm ε e (Fin.castAdd k i) (Fin.natAdd n r) y (fun _ ↦ X) =
      ∑ j : Fin n, (X j * D y j) * paramSecondFFCoeff ε D e y j i r := by
    let clm : (Fin n → ℝ) →L[ℝ] ℝ :=
      (signedInnerCLM ε (e y (Fin.natAdd n r))).comp (fderiv ℝ (fun z ↦ e z (Fin.castAdd k i)) y)
    have hlin : ∀ v : Fin n → ℝ,
        connOneForm ε e (Fin.castAdd k i) (Fin.natAdd n r) y (fun _ ↦ v) = clm v := fun v ↦ by
      rw [connOneForm_apply, ContinuousLinearMap.comp_apply, signedInnerCLM_apply,
        signedInner_comm]
    rw [hlin X]
    conv_lhs => rw [hX, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContinuousLinearMap.map_smul, smul_eq_mul, ← hlin (coordFrameVec D j y),
      connOneForm_tangent_normal_coordFrameVec ε he j i r]
  have hRHS_j : ∀ j : Fin n,
      pairedPullbackOneForm ε Ψ e (Fin.castAdd k j) y (fun _ ↦ X) =
        η (Fin.castAdd k j) * (X j * D y j) := fun j ↦ by
    let clm : (Fin n → ℝ) →L[ℝ] ℝ :=
      (signedInnerCLM ε (e y (Fin.castAdd k j))).comp (fderiv ℝ Ψ y)
    have hlin : ∀ v : Fin n → ℝ,
        pairedPullbackOneForm ε Ψ e (Fin.castAdd k j) y (fun _ ↦ v) = clm v := fun v ↦ by
      rw [pairedPullbackOneForm_apply, ContinuousLinearMap.comp_apply, signedInnerCLM_apply,
        signedInner_comm]
    rw [hlin X]
    conv_lhs => rw [hX, map_sum]
    rw [Finset.sum_eq_single j]
    · rw [ContinuousLinearMap.map_smul, smul_eq_mul, ← hlin (coordFrameVec D j y),
        pairedPullbackOneForm_coordFrameVec hframe hΨ1 (Fin.castAdd k j) j]
      simp [mul_comm]
    · intro p _ hpj
      rw [ContinuousLinearMap.map_smul, smul_eq_mul, ← hlin (coordFrameVec D p y),
        pairedPullbackOneForm_coordFrameVec hframe hΨ1 (Fin.castAdd k j) p]
      simp [Ne.symm hpj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hLHS]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hRHS_j j, cartan_secondFF_symm_of_extDeriv_normal_eq_zero hε hframe_nhd hΨ he j i r]
  have hsq : η (Fin.castAdd k j) * η (Fin.castAdd k j) = 1 :=
    hframe.isPseudoOrthonormalFrame.isCausalSignVec.mul_self _
  calc
    X j * D y j * paramSecondFFCoeff ε D e y i j r
      = (η (Fin.castAdd k j) * η (Fin.castAdd k j)) *
          (X j * D y j * paramSecondFFCoeff ε D e y i j r) := by rw [hsq, one_mul]
    _ = η (Fin.castAdd k j) * paramSecondFFCoeff ε D e y i j r *
          (η (Fin.castAdd k j) * (X j * D y j)) := by ring

/-- **Submanifold Cartan's Lemma (Eq. 2.11, dual coframe)**:
`ω_{i, n+r} = ∑ j, h_{ij}^{n+r} θ_j`. -/
theorem connOneForm_tangent_normal_eq_sum_dualPullback {n k : ℕ} {ε η : Fin (n + k) → ℝ}
    {Ψ : (Fin n → ℝ) → Fin (n + k) → ℝ} {D : (Fin n → ℝ) → Fin n → ℝ}
    {e : (Fin n → ℝ) → Fin (n + k) → Fin (n + k) → ℝ} {y : Fin n → ℝ}
    (hε : IsCausalSignVec ε)
    (hframe_nhd : ∀ᶠ z in nhds y, IsOrthogonalAdaptedFrameAt ε η Ψ D e z)
    (hΨ : ContDiffAt ℝ 2 Ψ y) (he : DifferentiableAt ℝ e y) (i : Fin n) (r : Fin k)
    (X : Fin n → ℝ) :
    connOneForm ε e (Fin.castAdd k i) (Fin.natAdd n r) y (fun _ ↦ X) =
      ∑ j : Fin n, paramSecondFFCoeff ε D e y i j r *
        dualPullbackOneForm ε η Ψ e (Fin.castAdd k j) y (fun _ ↦ X) := by
  rw [connOneForm_tangent_normal_eq_sum_pairedPullback hε hframe_nhd hΨ he i r X]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dualPullbackOneForm_apply, pairedPullbackOneForm_apply]
  ring

end CartanLemma

section NonVacuity

private noncomputable def csSurface (x : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![Real.cosh (x 1) * Real.cos (x 0), Real.cosh (x 1) * Real.sin (x 0), Real.sinh (x 1), 0]

private def csSign : Fin 4 → ℝ := ![1, -1, 1, -1]

private noncomputable def csScale (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![Real.cosh (x 1), 1]

private noncomputable def csFrame (x : Fin 2 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![-Real.sin (x 0), Real.cos (x 0), 0, 0],
    ![Real.sinh (x 1) * Real.cos (x 0), Real.sinh (x 1) * Real.sin (x 0), Real.cosh (x 1), 0],
    ![Real.cosh (x 1) * Real.cos (x 0), Real.cosh (x 1) * Real.sin (x 0), Real.sinh (x 1), 0],
    ![0, 0, 0, 1]]

private lemma cs_ortho (x : Fin 2 → ℝ) :
    IsPseudoOrthonormalFrame e42Sign csSign (csFrame x) := by
  refine ⟨fun a ↦ by fin_cases a <;> norm_num [csSign], fun a b ↦ ?_⟩
  have htrig : Real.sin (x 0) ^ 2 + Real.cos (x 0) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 0)
  have hhyp : Real.cosh (x 1) ^ 2 - Real.sinh (x 1) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (x 1)
  have h11 : Real.sinh (x 1) ^ 2 * (Real.cos (x 0) ^ 2 + Real.sin (x 0) ^ 2) -
      Real.cosh (x 1) ^ 2 = -1 := by
    rw [add_comm, htrig, mul_one]; linarith [hhyp]
  have h22 : Real.cosh (x 1) ^ 2 * (Real.cos (x 0) ^ 2 + Real.sin (x 0) ^ 2) -
      Real.sinh (x 1) ^ 2 = 1 := by
    rw [add_comm, htrig, mul_one]; exact hhyp
  have hsc : Real.sinh (x 1) * Real.cosh (x 1) *
      (Real.sin (x 0) ^ 2 + Real.cos (x 0) ^ 2) = Real.sinh (x 1) * Real.cosh (x 1) := by
    rw [htrig, mul_one]
  fin_cases a <;> fin_cases b <;>
    simp [csFrame, csSign, signedInner_apply, Fin.sum_univ_four] <;>
    linarith [htrig, h11, h22, hsc]

private lemma cs_adapted (x : Fin 2 → ℝ) :
    IsOrthogonalAdaptedFrameAt (n := 2) (k := 2) e42Sign csSign csSurface csScale csFrame x := by
  rw [isOrthogonalAdaptedFrameAt_iff]
  refine ⟨cs_ortho x, fun i ↦ by fin_cases i <;> [exact Real.cosh_pos (x 1); exact zero_lt_one],
    fun i ↦ ?_⟩
  fin_cases i
  · refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
    fin_cases a
    · simpa [csSurface, csScale, csFrame, mul_neg] using
        (Real.hasDerivAt_cos (x 0)).const_mul (Real.cosh (x 1))
    · simpa [csSurface, csScale, csFrame] using
        (Real.hasDerivAt_sin (x 0)).const_mul (Real.cosh (x 1))
    · simpa [csSurface, csScale, csFrame] using hasDerivAt_const (x 0) (Real.sinh (x 1))
    · simpa [csSurface, csScale, csFrame] using hasDerivAt_const (x 0) (0 : ℝ)
  · refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
    fin_cases a
    · simpa [csSurface, csScale, csFrame] using
        (Real.hasDerivAt_cosh (x 1)).mul_const (Real.cos (x 0))
    · simpa [csSurface, csScale, csFrame] using
        (Real.hasDerivAt_cosh (x 1)).mul_const (Real.sin (x 0))
    · simpa [csSurface, csScale, csFrame] using Real.hasDerivAt_sinh (x 1)
    · simpa [csSurface, csScale, csFrame] using hasDerivAt_const (x 1) (0 : ℝ)

private lemma cs_contDiff_surface : ContDiff ℝ ∞ csSurface := by
  refine contDiff_pi.mpr fun a ↦ ?_
  have hc0 : ContDiff ℝ ∞ fun x : Fin 2 → ℝ ↦ x 0 := contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : ContDiff ℝ ∞ fun x : Fin 2 → ℝ ↦ x 1 := contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1
  fin_cases a
  · exact (Real.contDiff_cosh.comp hc1).mul (Real.contDiff_cos.comp hc0)
  · exact (Real.contDiff_cosh.comp hc1).mul (Real.contDiff_sin.comp hc0)
  · exact Real.contDiff_sinh.comp hc1
  · exact contDiff_const

private lemma cs_contDiff_frame : ContDiff ℝ ∞ csFrame := by
  have hc0 : ContDiff ℝ ∞ fun x : Fin 2 → ℝ ↦ x 0 := contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : ContDiff ℝ ∞ fun x : Fin 2 → ℝ ↦ x 1 := contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1
  refine contDiff_pi.mpr fun a ↦ contDiff_pi.mpr fun b ↦ ?_
  fin_cases a <;> fin_cases b <;> dsimp [csFrame]
  · exact (Real.contDiff_sin.comp hc0).neg
  · exact Real.contDiff_cos.comp hc0
  · exact contDiff_const
  · exact contDiff_const
  · exact (Real.contDiff_sinh.comp hc1).mul (Real.contDiff_cos.comp hc0)
  · exact (Real.contDiff_sinh.comp hc1).mul (Real.contDiff_sin.comp hc0)
  · exact Real.contDiff_cosh.comp hc1
  · exact contDiff_const
  · exact (Real.contDiff_cosh.comp hc1).mul (Real.contDiff_cos.comp hc0)
  · exact (Real.contDiff_cosh.comp hc1).mul (Real.contDiff_sin.comp hc0)
  · exact Real.contDiff_sinh.comp hc1
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

private lemma cs_conn02 (y : Fin 2 → ℝ) :
    connOneForm e42Sign csFrame 0 2 y (fun _ ↦ coordFrameVec csScale 0 y) = -1 := by
  rw [connOneForm_apply, coordFrameVec_apply, ContinuousLinearMap.map_smul, signedInner_smul_left]
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  have hp0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0) p0 y := p0.hasFDerivAt
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    ContinuousLinearMap.pi ![-Real.cos (y 0) • p0, -Real.sin (y 0) • p0, 0, 0]
  have hfd : HasFDerivAt (fun z ↦ csFrame z 0) L y := by
    refine hasFDerivAt_pi.mpr fun a ↦ ?_
    fin_cases a
    · have h := (Real.hasDerivAt_sin (y 0)).neg.hasFDerivAt.comp y hp0
      have h' : HasFDerivAt (fun z : Fin 2 → ℝ ↦ -Real.sin (z 0))
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).comp L) y := by
        convert h using 1
        · rfl
        · ext v; simp [L, mul_comm]
      exact h'
    · have h := (Real.hasDerivAt_cos (y 0)).hasFDerivAt.comp y hp0
      have h' : HasFDerivAt (fun z : Fin 2 → ℝ ↦ Real.cos (z 0))
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).comp L) y := by
        convert h using 1
        · rfl
        · ext v; simp [L, mul_comm]
      exact h'
    · simpa [csFrame, L] using hasFDerivAt_const (𝕜 := ℝ) (E := Fin 2 → ℝ) (0 : ℝ) y
    · simpa [csFrame, L] using hasFDerivAt_const (𝕜 := ℝ) (E := Fin 2 → ℝ) (0 : ℝ) y
  have heval : fderiv ℝ (fun z ↦ csFrame z 0) y (Pi.single 0 1) =
      ![-Real.cos (y 0), -Real.sin (y 0), 0, 0] := by
    rw [hfd.fderiv]
    ext a
    fin_cases a <;> simp [L, p0]
  have hs : signedInner e42Sign ![-Real.cos (y 0), -Real.sin (y 0), 0, 0] (csFrame y 2) =
      -(Real.cos (y 0) * (Real.cosh (y 1) * Real.cos (y 0)) +
        Real.sin (y 0) * (Real.cosh (y 1) * Real.sin (y 0))) := by
    simp [csFrame, signedInner_apply, Fin.sum_univ_four]
    ring
  rw [heval, hs]
  have hsc : csScale y 0 = Real.cosh (y 1) := rfl
  have hcosh_ne : Real.cosh (y 1) ≠ 0 := (Real.cosh_pos (y 1)).ne'
  have htrig : Real.sin (y 0) ^ 2 + Real.cos (y 0) ^ 2 = 1 := Real.sin_sq_add_cos_sq (y 0)
  rw [hsc]
  field_simp [hcosh_ne]
  nlinarith [htrig]

/-- Concrete non-flat smooth witness in `E_2^4` (`e42Sign`) verifying both Cartan structure
equations globally as `TauCeti.SmoothForm` equalities, nonvanishing connection 1-form
`ω_{02}(E_0) = -1 ≠ 0`, and Cartan's Lemma expansion. -/
theorem exists_cartan_structure_curved_e42Sign :
    ∃ (η : Fin 4 → ℝ) (Ψ : (Fin 2 → ℝ) → Fin 4 → ℝ)
      (D : (Fin 2 → ℝ) → Fin 2 → ℝ) (e : (Fin 2 → ℝ) → Fin 4 → Fin 4 → ℝ)
      (hΨ : ContDiff ℝ ∞ Ψ) (he : ContDiff ℝ ∞ e),
      (∀ y : Fin 2 → ℝ, IsOrthogonalAdaptedFrameAt (n := 2) (k := 2) e42Sign η Ψ D e y) ∧
      (∀ A : Fin 4,
        mextDeriv (pairedPullbackSmoothForm e42Sign Ψ hΨ e he A).1 =
          (∑ B : Fin 4, η B • (connSmoothForm e42Sign e he A B).wedge
            (pairedPullbackSmoothForm e42Sign Ψ hΨ e he B)).1) ∧
      (∀ A B : Fin 4,
        mextDeriv (connSmoothForm e42Sign e he A B).1 =
          (∑ C : Fin 4, η C • (connSmoothForm e42Sign e he A C).wedge
            (connSmoothForm e42Sign e he C B)).1) ∧
      (∀ (y : Fin 2 → ℝ) (i : Fin 2) (r : Fin 2) (X : Fin 2 → ℝ),
        connOneForm e42Sign e (Fin.castAdd 2 i) (Fin.natAdd 2 r) y (fun _ ↦ X) =
          ∑ j : Fin 2, η (Fin.castAdd 2 j) *
            paramSecondFFCoeff (n := 2) (k := 2) e42Sign D e y i j r *
              pairedPullbackOneForm e42Sign Ψ e (Fin.castAdd 2 j) y (fun _ ↦ X)) ∧
      (∀ y : Fin 2 → ℝ, connOneForm e42Sign e 0 2 y (fun _ ↦ coordFrameVec D 0 y) = -1) :=
  ⟨csSign, csSurface, csScale, csFrame, cs_contDiff_surface, cs_contDiff_frame, cs_adapted,
    fun A ↦ mextDeriv_pairedPullbackSmoothForm cs_contDiff_surface cs_contDiff_frame
      isCausalSignVec_e42Sign cs_ortho A,
    fun A B ↦ mextDeriv_connSmoothForm cs_contDiff_frame isCausalSignVec_e42Sign cs_ortho A B,
    fun y i r X ↦ connOneForm_tangent_normal_eq_sum_pairedPullback (n := 2) (k := 2)
      isCausalSignVec_e42Sign (Filter.Eventually.of_forall cs_adapted)
      (cs_contDiff_surface.contDiffAt.of_le (by simp : (2 : ℕ∞ω) ≤ ∞))
      (cs_contDiff_frame.differentiable (by decide) y) i r X,
    cs_conn02⟩

/-- Negative non-tautology witness for Cartan's Lemma: without linear independence of
`θ_0, θ_1`, the condition `∑ i, (α_i ∧ θ_i) = 0` holds for `θ_0 = θ_1 = dx_0`,
`α_0 = dx_1`, `α_1 = -dx_1`, yet no coefficient matrix `h` satisfies `α_0 = ∑ j, h_{0j} θ_j`. -/
theorem exists_dependent_oneForms_fail_cartanLemma :
    ∃ α θ : Fin 2 → (Fin 2 → ℝ) →ₗ[ℝ] ℝ,
      (∀ v w : Fin 2 → ℝ, ∑ i : Fin 2, (α i v * θ i w - α i w * θ i v) = 0) ∧
      ¬ ∃ h : Fin 2 → Fin 2 → ℝ,
        ∀ (i : Fin 2) (v : Fin 2 → ℝ), α i v = ∑ j : Fin 2, h i j * θ j v := by
  let dx0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  let dx1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
  refine ⟨![dx1, -dx1], ![dx0, dx0], fun v w ↦ ?_, ?_⟩
  · simp [dx0, dx1, Fin.sum_univ_two]
  · rintro ⟨h, hh⟩
    have hval := hh 0 ![0, 1]
    simp [dx0, dx1, Fin.sum_univ_two] at hval

end NonVacuity

end PseudoEuclidean

