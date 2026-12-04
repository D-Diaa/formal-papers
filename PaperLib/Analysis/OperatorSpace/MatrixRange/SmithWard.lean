module

public import PaperLib.Analysis.CStarAlgebra.Calkin
public import PaperLib.Analysis.CStarAlgebra.DiagonalCalkin
public import PaperLib.Analysis.CStarAlgebra.Stinespring
public import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.ArvesonExtension
public import PaperLib.Analysis.OperatorSpace.BilateralShift
public import PaperLib.Analysis.OperatorSpace.MatrixRange.Basic
public import PaperLib.Analysis.OperatorSpace.MatrixRange.Convexity
public import PaperLib.Analysis.OperatorSpace.MatrixRange.Essential
public import PaperLib.Analysis.OperatorSpace.OperatorSystemLifting
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.CStarAlgebra.Quotient
import TauCeti.Analysis.CStarAlgebra.State.Space

/-!
# Matrix Ranges, Matrix Amplification, and Smith–Ward Lifting Witnesses

This module establishes matrix-algebra Stinespring amplification and Smith–Ward lifting
witnesses over the matrix-range, essential-matrix-range, and matrix-convexity APIs under standard
Lean axioms:

1. **Matrix-Algebra Stinespring Amplification**:
   `CStarAlgebra.matrixAmplifyOp` and `CStarAlgebra.exists_matrix_amplification_dilation`,
   decomposing any UCP map `Φ : M_n(ℂ) → B(H)` into an isometric compression of the amplification
   `A ↦ A ⊗ 1_K` on `PiLp 2 (fun _ : Fin n ↦ K)`.
2. **Operator-System Smith–Ward Property and Witnesses**:
   `Submodule.HasSmithWardProperty`, `Submodule.hasSmithWardProperty_opSysOfTuple_empty`,
   `Submodule.not_hasSmithWardProperty_diagSubalgebraEll2`,
   `Submodule.exists_hasSmithWardProperty_and_not`,
   `CStarAlgebra.exists_isMatrixConvex_and_not`, and `CStarAlgebra.tupleHasSmithWardProperty_zero`.

## Main declarations

- `CStarAlgebra.matrixAmplifyOp`, `CStarAlgebra.exists_matrix_amplification_dilation`.
- `Submodule.HasSmithWardProperty`, `Submodule.hasSmithWardProperty_opSysOfTuple_empty`,
  `Submodule.not_hasSmithWardProperty_diagSubalgebraEll2`,
  `Submodule.exists_hasSmithWardProperty_and_not`.
- `CStarAlgebra.exists_isMatrixConvex_and_not`, `CStarAlgebra.tupleHasSmithWardProperty_zero`.

## Source correspondence

- Matrix-algebra Stinespring amplification (`exists_matrix_amplification_dilation`).
- Operator-system Smith–Ward property and Phillips non-lifting witness
  (`Submodule.HasSmithWardProperty`, `Submodule.not_hasSmithWardProperty_diagSubalgebraEll2`).
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix

private def cstarMatrixMapHomMR {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (k : ℕ) (f : A →⋆ₙₐ[ℂ] B) :
    CStarMatrix (Fin k) (Fin k) A →⋆ₙₐ[ℂ] CStarMatrix (Fin k) (Fin k) B where
  toFun M := M.map f
  map_zero' := by ext i j; simp
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp
  map_mul' _ _ := by ext i j; simp [CStarMatrix.mul_apply, map_sum, map_mul]
  map_star' _ := by ext i j; simp [CStarMatrix.star_apply, map_star]


namespace CStarAlgebra

/-! ### Section 4: Matrix-Algebra Stinespring Amplification -/

section MatrixAmplification

/-- Matrix amplification `A ↦ A ⊗ 1_K` acting on `PiLp 2 (fun _ : Fin n ↦ K)` by
`(matrixAmplifyOp K A f) i = ∑ j, A i j • f j`. -/
def matrixAmplifyOp {n : ℕ} (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (A : CStarMatrix (Fin n) (Fin n) ℂ) :
    PiLp 2 (fun _ : Fin n ↦ K) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ K) :=
  PaperLib.CStarMatrix.blockCLMStarAlgEquiv (H := K) (Fin n)
    (CStarMatrix.ofMatrix (Matrix.of fun i j ↦ A i j • (1 : K →L[ℂ] K)))

/-- Definitional unfolding of `CStarAlgebra.matrixAmplifyOp`. -/
theorem matrixAmplifyOp_def {n : ℕ} (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (A : CStarMatrix (Fin n) (Fin n) ℂ) :
    matrixAmplifyOp K A =
      PaperLib.CStarMatrix.blockCLMStarAlgEquiv (H := K) (Fin n)
        (CStarMatrix.ofMatrix (Matrix.of fun i j ↦ A i j • (1 : K →L[ℂ] K))) := rfl

/-- Coordinatewise action of `CStarAlgebra.matrixAmplifyOp`:
`(matrixAmplifyOp K A f) i = ∑ j, A i j • f j`. -/
@[simp, grind =] theorem matrixAmplifyOp_apply {n : ℕ} (K : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (A : CStarMatrix (Fin n) (Fin n) ℂ)
    (f : PiLp 2 (fun _ : Fin n ↦ K)) (i : Fin n) :
    matrixAmplifyOp K A f i = ∑ j : Fin n, A i j • f j := by
  rw [matrixAmplifyOp_def, PaperLib.CStarMatrix.blockCLMStarAlgEquiv_apply,
    ContinuousLinearMap.blockCLM_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (A i j • (1 : K →L[ℂ] K)) (f j) = A i j • f j
  simp

/-- **Matrix-algebra Stinespring amplification**: for `n ≥ 1`, any complex Hilbert space `H`, and
any UCP map `Φ : CStarMatrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (H →L[ℂ] H)`, there exist a complex Hilbert
space `K` and a linear isometry `V : H →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin n ↦ K)` such that
`Φ A = V† ∘ matrixAmplifyOp K A ∘ V` (and `⟪ξ, Φ A η⟫_ℂ = ⟪V ξ, matrixAmplifyOp K A (V η)⟫_ℂ`)
for all `A : CStarMatrix (Fin n) (Fin n) ℂ` and `ξ η : H`. -/
theorem exists_matrix_amplification_dilation.{u} {n : ℕ} (hn : n ≥ 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Φ : CStarMatrix (Fin n) (Fin n) ℂ →CP (H →L[ℂ] H)) (hΦ1 : Φ 1 = 1) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (V : H →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin n ↦ K)),
      (∀ (A : CStarMatrix (Fin n) (Fin n) ℂ),
        Φ A = V.toContinuousLinearMap.adjoint.comp
          ((matrixAmplifyOp K A).comp V.toContinuousLinearMap)) ∧
      (∀ (A : CStarMatrix (Fin n) (Fin n) ℂ) (ξ η : H),
        ⟪ξ, Φ A η⟫_ℂ = ⟪V ξ, matrixAmplifyOp K A (V η)⟫_ℂ) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let D := Φ.stinespringDilation
  let Hπ := D.Space
  let π : CStarMatrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] (Hπ →L[ℂ] Hπ) := D.rep
  let V₀ : H →L[ℂ] Hπ := D.op
  have hV₀_iso : Isometry V₀ := (D.isometry_op_iff).mpr hΦ1
  let e0 : CStarMatrix (Fin n) (Fin n) ℂ := CStarMatrix.stdBasis i₀ i₀
  let P0 : Hπ →L[ℂ] Hπ := π e0
  have hP0_idem : P0 * P0 = P0 := by
    change π e0 * π e0 = π e0; rw [← map_mul]; simp [e0]
  have hP0_star : star P0 = P0 := by
    change star (π e0) = π e0; rw [← map_star]; simp [e0]
  let Ksub : Submodule ℂ Hπ := LinearMap.range (P0 : Hπ →ₗ[ℂ] Hπ)
  have hKsub_closed : IsClosed (Ksub : Set Hπ) := by
    have hker : (Ksub : Set Hπ) = ((1 : Hπ →L[ℂ] Hπ) - P0) ⁻¹' {0} := by
      ext y; simp only [SetLike.mem_coe, Ksub, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
        Set.mem_preimage, Set.mem_singleton_iff, sub_apply, one_apply_eq_self, sub_eq_zero]
      constructor
      · rintro ⟨x, rfl⟩
        exact (DFunLike.congr_fun hP0_idem x).symm
      · intro hy; exact ⟨y, hy.symm⟩
    rw [hker]
    exact isClosed_singleton.preimage ((1 : Hπ →L[ℂ] Hπ) - P0).continuous
  have : CompleteSpace Ksub := hKsub_closed.completeSpace_coe
  have hP0_fix (x : Ksub) : P0 (x : Hπ) = (x : Hπ) := by
    obtain ⟨y, hy⟩ := x.2
    rw [← hy]; exact DFunLike.congr_fun hP0_idem y
  -- Build the unitary equivalence `U : PiLp 2 (fun _ : Fin n ↦ Ksub) ≃ₗᵢ[ℂ] Hπ` via
  -- `U f = ∑ i, π (stdBasis i i₀) (f i)` and `(U⁻¹ w) i = ⟨π (stdBasis i₀ i) w, ...⟩`.
  let Ufun (f : PiLp 2 (fun _ : Fin n ↦ Ksub)) : Hπ :=
    ∑ i : Fin n, π (CStarMatrix.stdBasis i i₀) (f i : Hπ)
  let UinvFun (w : Hπ) : PiLp 2 (fun _ : Fin n ↦ Ksub) :=
    WithLp.toLp 2 fun i : Fin n ↦
      ⟨π (CStarMatrix.stdBasis i₀ i) w, ⟨π (CStarMatrix.stdBasis i₀ i) w, by
        change (P0 * π (CStarMatrix.stdBasis i₀ i)) w = π (CStarMatrix.stdBasis i₀ i) w
        rw [show P0 * π (CStarMatrix.stdBasis i₀ i) = π (e0 * CStarMatrix.stdBasis i₀ i) from
          (map_mul π _ _).symm]
        simp [e0]⟩⟩
  have hU_left (f : PiLp 2 (fun _ : Fin n ↦ Ksub)) : UinvFun (Ufun f) = f := by
    ext i
    change π (CStarMatrix.stdBasis i₀ i) (∑ j : Fin n, π (CStarMatrix.stdBasis j i₀) (f j : Hπ)) =
      (f i : Hπ)
    rw [map_sum, Finset.sum_eq_single i]
    · have hmul : π (CStarMatrix.stdBasis i₀ i) (π (CStarMatrix.stdBasis i i₀) (f i : Hπ)) =
          (π (CStarMatrix.stdBasis i₀ i * CStarMatrix.stdBasis i i₀)) (f i : Hπ) := by
        rw [map_mul]; rfl
      rw [hmul, CStarMatrix.stdBasis_mul, ite_eq_left rfl]
      exact hP0_fix (f i)
    · intro j _ hji
      have hmul : π (CStarMatrix.stdBasis i₀ i) (π (CStarMatrix.stdBasis j i₀) (f j : Hπ)) =
          (π (CStarMatrix.stdBasis i₀ i * CStarMatrix.stdBasis j i₀)) (f j : Hπ) := by
        rw [map_mul]; rfl
      rw [hmul, CStarMatrix.stdBasis_mul, ite_eq_right (Ne.symm hji), map_zero]; rfl
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  have hU_right (w : Hπ) : Ufun (UinvFun w) = w := by
    change ∑ i : Fin n, π (CStarMatrix.stdBasis i i₀) (π (CStarMatrix.stdBasis i₀ i) w) = w
    have hterm (i : Fin n) :
        π (CStarMatrix.stdBasis i i₀) (π (CStarMatrix.stdBasis i₀ i) w) =
          π (CStarMatrix.stdBasis i i) w := by
      have hmul : π (CStarMatrix.stdBasis i i₀) (π (CStarMatrix.stdBasis i₀ i) w) =
          (π (CStarMatrix.stdBasis i i₀ * CStarMatrix.stdBasis i₀ i)) w := by
        rw [map_mul]; rfl
      rw [hmul, CStarMatrix.stdBasis_mul, ite_eq_left rfl]
    simp_rw [hterm]
    have hsum : (∑ i : Fin n, π (CStarMatrix.stdBasis i i) w) =
        (∑ i : Fin n, π (CStarMatrix.stdBasis i i)) w := by
      simp [sum_apply]
    rw [hsum, ← map_sum, ← CStarMatrix.one_eq_sum_stdBasis, map_one]
    rfl
  have hU_inner (f g : PiLp 2 (fun _ : Fin n ↦ Ksub)) :
      ⟪Ufun f, Ufun g⟫_ℂ = ⟪f, g⟫_ℂ := by
    rw [PiLp.inner_apply]
    dsimp only [Ufun]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · have h1 : ⟪π (CStarMatrix.stdBasis i i₀) (f i : Hπ),
          π (CStarMatrix.stdBasis i i₀) (g i : Hπ)⟫_ℂ =
          ⟪(f i : Hπ), (π (CStarMatrix.stdBasis i i₀)).adjoint
            (π (CStarMatrix.stdBasis i i₀) (g i : Hπ))⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      rw [h1, ← ContinuousLinearMap.star_eq_adjoint, ← map_star, CStarMatrix.star_stdBasis]
      have hmul : π (CStarMatrix.stdBasis i₀ i) (π (CStarMatrix.stdBasis i i₀) (g i : Hπ)) =
          P0 (g i : Hπ) := by
        have h : π (CStarMatrix.stdBasis i₀ i) (π (CStarMatrix.stdBasis i i₀) (g i : Hπ)) =
            (π (CStarMatrix.stdBasis i₀ i * CStarMatrix.stdBasis i i₀)) (g i : Hπ) := by
          rw [map_mul]; rfl
        rw [h, CStarMatrix.stdBasis_mul, ite_eq_left rfl]
      rw [hmul, hP0_fix (g i)]; rfl
    · intro j _ hji
      have h1 : ⟪π (CStarMatrix.stdBasis i i₀) (f i : Hπ),
          π (CStarMatrix.stdBasis j i₀) (g j : Hπ)⟫_ℂ =
          ⟪(f i : Hπ), (π (CStarMatrix.stdBasis i i₀)).adjoint
            (π (CStarMatrix.stdBasis j i₀) (g j : Hπ))⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      rw [h1, ← ContinuousLinearMap.star_eq_adjoint, ← map_star, CStarMatrix.star_stdBasis]
      have hmul : π (CStarMatrix.stdBasis i₀ i) (π (CStarMatrix.stdBasis j i₀) (g j : Hπ)) = 0 := by
        have h : π (CStarMatrix.stdBasis i₀ i) (π (CStarMatrix.stdBasis j i₀) (g j : Hπ)) =
            (π (CStarMatrix.stdBasis i₀ i * CStarMatrix.stdBasis j i₀)) (g j : Hπ) := by
          rw [map_mul]; rfl
        rw [h, CStarMatrix.stdBasis_mul, ite_eq_right (Ne.symm hji), map_zero]; rfl
      rw [hmul, inner_zero_right]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  let U : PiLp 2 (fun _ : Fin n ↦ Ksub) ≃ₗᵢ[ℂ] Hπ :=
    LinearEquiv.isometryOfInner
      { toFun := Ufun
        invFun := UinvFun
        left_inv := hU_left
        right_inv := hU_right
        map_add' := fun f g ↦ by simp [Ufun, Finset.sum_add_distrib]
        map_smul' := fun c f ↦ by simp [Ufun, Finset.smul_sum] }
      hU_inner
  let V : H →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin n ↦ Ksub) :=
    U.symm.toLinearIsometry.comp
      { toLinearMap := V₀.toLinearMap
        norm_map' := fun ξ ↦ by
          simpa [dist_zero_right] using hV₀_iso.dist_eq ξ 0 }
  have hU_intertwine (A : CStarMatrix (Fin n) (Fin n) ℂ) (f : PiLp 2 (fun _ : Fin n ↦ Ksub)) :
      π A (U f) = U (matrixAmplifyOp Ksub A f) := by
    have hA : A = ∑ p : Fin n, ∑ q : Fin n, A p q • CStarMatrix.stdBasis p q :=
      CStarMatrix.matrix_eq_sum_stdBasis A
    have hlhs : π A (U f) =
        ∑ p : Fin n, ∑ q : Fin n, A p q • π (CStarMatrix.stdBasis p i₀) (f q : Hπ) := by
      have hUf : U f = Ufun f := by dsimp only [U]; rw [LinearEquiv.coe_isometryOfInner]; rfl
      rw [hUf]
      conv_lhs => rw [hA]
      simp only [map_sum, map_smul, sum_apply, smul_apply]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [Ufun]
      rw [map_sum, Finset.sum_eq_single q]
      · have hmul : π (CStarMatrix.stdBasis p q) (π (CStarMatrix.stdBasis q i₀) (f q : Hπ)) =
            π (CStarMatrix.stdBasis p i₀) (f q : Hπ) := by
          have h : π (CStarMatrix.stdBasis p q) (π (CStarMatrix.stdBasis q i₀) (f q : Hπ)) =
              (π (CStarMatrix.stdBasis p q * CStarMatrix.stdBasis q i₀)) (f q : Hπ) := by
            rw [map_mul]; rfl
          rw [h, CStarMatrix.stdBasis_mul, ite_eq_left rfl]
        rw [hmul]
      · intro r _ hrq
        have hmul : π (CStarMatrix.stdBasis p q) (π (CStarMatrix.stdBasis r i₀) (f r : Hπ)) =
            0 := by
          have h : π (CStarMatrix.stdBasis p q) (π (CStarMatrix.stdBasis r i₀) (f r : Hπ)) =
              (π (CStarMatrix.stdBasis p q * CStarMatrix.stdBasis r i₀)) (f r : Hπ) := by
            rw [map_mul]; rfl
          rw [h, CStarMatrix.stdBasis_mul, ite_eq_right (Ne.symm hrq), map_zero]; rfl
        rw [hmul]
      · exact fun hq ↦ absurd (Finset.mem_univ q) hq
    rw [hlhs]
    dsimp only [U]
    rw [LinearEquiv.coe_isometryOfInner]
    change _ = ∑ p : Fin n, π (CStarMatrix.stdBasis p i₀) ((matrixAmplifyOp Ksub A f p : Ksub) : Hπ)
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [matrixAmplifyOp_apply Ksub A f p, Submodule.coe_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [SetLike.val_smul, map_smul]
  have hinner (A : CStarMatrix (Fin n) (Fin n) ℂ) (ξ η : H) :
      ⟪ξ, Φ A η⟫_ℂ = ⟪V ξ, matrixAmplifyOp Ksub A (V η)⟫_ℂ := by
    have hD : Φ A η = V₀.adjoint (π A (V₀ η)) := (D.op_adjoint_apply_rep_op A η).symm
    rw [hD, ContinuousLinearMap.adjoint_inner_right]
    have hVξ : U (V ξ) = V₀ ξ := U.apply_symm_apply (V₀ ξ)
    have hVη : U (V η) = V₀ η := U.apply_symm_apply (V₀ η)
    rw [← hVξ, ← hVη, hU_intertwine A (V η), U.inner_map_map]
  refine ⟨Ksub, inferInstance, inferInstance, inferInstance, V, fun A ↦ ?_, hinner⟩
  ext η; refine ext_inner_left ℂ fun ξ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  exact hinner A ξ η

end MatrixAmplification

end CStarAlgebra

/-! ### Section 5: Operator-System Smith–Ward Property and `[Nontrivial]` Witnesses -/

namespace Submodule

/-- An operator system `R ≤ B(Ell2)` has the **Smith–Ward property** if the canonical identity
inclusion of its Calkin image `R.map (calkinStarAlgHom Ell2).toLinearMap` into
`CalkinAlgebra ℂ Ell2` admits a unital completely positive lift into `Ell2 →L[ℂ] Ell2`. -/
def HasSmithWardProperty (R : Submodule ℂ (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2))
    (hR : PaperLib.Submodule.IsOperatorSystem R) : Prop :=
  let π := ContinuousLinearMap.calkinStarAlgHom CStarAlgebra.Ell2
  let Rdot : Submodule ℂ (ContinuousLinearMap.CalkinAlgebra ℂ CStarAlgebra.Ell2) :=
    R.map π.toLinearMap
  have hRdot : PaperLib.Submodule.IsOperatorSystem Rdot :=
    ⟨⟨1, hR.one_mem, map_one π⟩, by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨star a, hR.star_mem ha, map_star π a⟩⟩
  ∃ ψ : Rdot →ₗ[ℂ] (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2),
    Rdot.IsUCPOn hRdot ψ ∧ ∀ q : Rdot, π (ψ q) = (q : ContinuousLinearMap.CalkinAlgebra ℂ _)

/-- Definitional unfolding of `Submodule.HasSmithWardProperty`. -/
theorem hasSmithWardProperty_def (R : Submodule ℂ (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2))
    (hR : PaperLib.Submodule.IsOperatorSystem R) :
    R.HasSmithWardProperty hR ↔
      ∃ ψ : (R.map (ContinuousLinearMap.calkinStarAlgHom CStarAlgebra.Ell2).toLinearMap) →ₗ[ℂ]
          (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2),
        (R.map (ContinuousLinearMap.calkinStarAlgHom CStarAlgebra.Ell2).toLinearMap).IsUCPOn
          ⟨⟨1, hR.one_mem, map_one (ContinuousLinearMap.calkinStarAlgHom CStarAlgebra.Ell2)⟩, by
            rintro _ ⟨a, ha, rfl⟩
            exact ⟨star a, hR.star_mem ha,
              map_star (ContinuousLinearMap.calkinStarAlgHom CStarAlgebra.Ell2) a⟩⟩ ψ ∧
        ∀ q, ContinuousLinearMap.calkinStarAlgHom CStarAlgebra.Ell2 (ψ q) = q.1 := Iff.rfl

/-- Characterization of `Submodule.HasSmithWardProperty`. -/
@[simp, grind =] theorem hasSmithWardProperty_iff
    (R : Submodule ℂ (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2))
      (hR : PaperLib.Submodule.IsOperatorSystem R) :
    R.HasSmithWardProperty hR ↔
      ∃ ψ : (R.map (ContinuousLinearMap.calkinStarAlgHom CStarAlgebra.Ell2).toLinearMap) →ₗ[ℂ]
          (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2),
        (R.map (ContinuousLinearMap.calkinStarAlgHom CStarAlgebra.Ell2).toLinearMap).IsUCPOn
          ⟨⟨1, hR.one_mem, map_one (ContinuousLinearMap.calkinStarAlgHom CStarAlgebra.Ell2)⟩, by
            rintro _ ⟨a, ha, rfl⟩
            exact ⟨star a, hR.star_mem ha,
              map_star (ContinuousLinearMap.calkinStarAlgHom CStarAlgebra.Ell2) a⟩⟩ ψ ∧
        ∀ q, ContinuousLinearMap.calkinStarAlgHom CStarAlgebra.Ell2 (ψ q) = q.1 := Iff.rfl

/-- Positive witness for `Submodule.HasSmithWardProperty`: the scalar operator system
`opSysOfTuple (fun _ : Fin 0 ↦ _)` (i.e. `ℂ · 1`) satisfies the Smith–Ward property. -/
theorem hasSmithWardProperty_opSysOfTuple_empty :
    (opSysOfTuple
      (Fin.elim0 : Fin 0 → (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2))).HasSmithWardProperty
      (isOperatorSystem_opSysOfTuple _) := by
  let π := ContinuousLinearMap.calkinStarAlgHom CStarAlgebra.Ell2
  let R := opSysOfTuple (Fin.elim0 : Fin 0 → (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2))
  let hR := isOperatorSystem_opSysOfTuple
    (Fin.elim0 : Fin 0 → (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2))
  let Rdot : Submodule ℂ (ContinuousLinearMap.CalkinAlgebra ℂ CStarAlgebra.Ell2) :=
    R.map π.toLinearMap
  have hex (q : Rdot) :
      ∃ z : ℂ, (q : ContinuousLinearMap.CalkinAlgebra ℂ CStarAlgebra.Ell2) = algebraMap ℂ _ z := by
    obtain ⟨a, ha, hqa⟩ := q.2
    obtain ⟨c₀, _, _, rfl⟩ := Submodule.mem_opSysOfTuple_iff_exists_comb.mp ha
    refine ⟨c₀, ?_⟩
    rw [← hqa]
    change π (c₀ • 1 + ∑ i : Fin 0, _ + ∑ i : Fin 0, _) = _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [← Algebra.algebraMap_eq_smul_one, AlgHomClass.commutes]
  let coord (q : Rdot) : ℂ := Classical.choose (hex q)
  have halg_inj : Function.Injective
      (algebraMap ℂ (ContinuousLinearMap.CalkinAlgebra ℂ CStarAlgebra.Ell2)) :=
    RingHom.injective _
  have hcoord_eq (q : Rdot) (z : ℂ)
      (hz : (q : ContinuousLinearMap.CalkinAlgebra ℂ CStarAlgebra.Ell2) = algebraMap ℂ _ z) :
      coord q = z :=
    halg_inj ((Classical.choose_spec (hex q)).symm.trans hz)
  let alg : ℂ →⋆ₐ[ℂ] (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2) :=
    { toFun := fun z ↦ z • 1
      map_one' := one_smul ℂ 1
      map_mul' := fun z w ↦ by simp [smul_smul, mul_comm]
      map_zero' := zero_smul ℂ 1
      map_add' := fun z w ↦ add_smul z w 1
      commutes' := fun z ↦ (Algebra.algebraMap_eq_smul_one z).symm
      map_star' := fun z ↦ by simp }
  let ψ : Rdot →ₗ[ℂ] (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2) :=
    { toFun := fun q ↦ alg (coord q)
      map_add' := fun q₁ q₂ ↦ by
        have h1 := Classical.choose_spec (hex q₁)
        have h2 := Classical.choose_spec (hex q₂)
        have h12 : coord (q₁ + q₂) = coord q₁ + coord q₂ :=
          hcoord_eq (q₁ + q₂) (coord q₁ + coord q₂) (by
            rw [Submodule.coe_add, h1, h2, map_add])
        rw [h12, map_add]
      map_smul' := fun c q ↦ by
        have h1 := Classical.choose_spec (hex q)
        have hc : coord (c • q) = c * coord q :=
          hcoord_eq (c • q) (c * coord q) (by
            rw [SetLike.val_smul, h1, map_mul]
            exact Algebra.smul_def c _)
        rw [hc, RingHom.id_apply, show alg (c * coord q) = c • alg (coord q) from by
          simp [alg, smul_smul]] }
  have hRdot_one : (1 : ContinuousLinearMap.CalkinAlgebra ℂ CStarAlgebra.Ell2) ∈ Rdot :=
    ⟨1, hR.one_mem, map_one π⟩
  refine ⟨ψ, ⟨?_, ?_⟩, fun q ↦ ?_⟩
  · change alg (coord ⟨1, hRdot_one⟩) = 1
    rw [hcoord_eq ⟨1, hRdot_one⟩ 1 (map_one _).symm, map_one]
  · intro k M hM
    let MC : CStarMatrix (Fin k) (Fin k) ℂ :=
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦ coord (M i j))
    have hMC_nn : 0 ≤ MC := by
      let f : ℂ →⋆ₐ[ℂ] ContinuousLinearMap.CalkinAlgebra ℂ CStarAlgebra.Ell2 :=
        { Algebra.ofId ℂ (ContinuousLinearMap.CalkinAlgebra ℂ CStarAlgebra.Ell2) with
          map_star' := fun z ↦ by
            change algebraMap ℂ (ContinuousLinearMap.CalkinAlgebra ℂ CStarAlgebra.Ell2) (star z) =
              star (algebraMap ℂ (ContinuousLinearMap.CalkinAlgebra ℂ CStarAlgebra.Ell2) z)
            rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
              star_smul, star_one] }
      let fk := cstarMatrixMapHomMR k f.toNonUnitalStarAlgHom
      have hfk_inj : Function.Injective fk := fun M₁ M₂ h ↦ by
        ext i j
        have hij : algebraMap ℂ (ContinuousLinearMap.CalkinAlgebra ℂ CStarAlgebra.Ell2) (M₁ i j) =
            algebraMap ℂ (ContinuousLinearMap.CalkinAlgebra ℂ CStarAlgebra.Ell2) (M₂ i j) :=
          congrArg (fun Z : CStarMatrix (Fin k) (Fin k) _ ↦ Z i j) h
        exact halg_inj hij
      have hle := (NonUnitalStarAlgHom.map_le_map_iff fk hfk_inj (x := 0) (y := MC)).symm
      rw [map_zero] at hle
      refine hle.mpr ?_
      have hfk_eq : fk MC = M.map Rdot.subtype := by
        ext i j
        exact (Classical.choose_spec (hex (M i j))).symm
      exact hfk_eq.symm ▸ hM
    have heq : M.map ψ = cstarMatrixMapHomMR k alg.toNonUnitalStarAlgHom MC := by ext i j; rfl
    exact heq ▸ map_nonneg (cstarMatrixMapHomMR k alg.toNonUnitalStarAlgHom) hMC_nn
  · have h1 := Classical.choose_spec (hex q)
    change π (coord q • 1) = (q : ContinuousLinearMap.CalkinAlgebra ℂ CStarAlgebra.Ell2)
    rw [map_smul, map_one, ← Algebra.algebraMap_eq_smul_one, ← h1]

/-- Negative witness for `Submodule.HasSmithWardProperty`: the diagonal operator system
`CStarAlgebra.diagSubalgebraEll2.toSubmodule` fails the Smith–Ward property (via Phillips's
non-complementability theorem `CStarAlgebra.not_exists_ucp_lift_diagSubalgebraEll2`). -/
theorem not_hasSmithWardProperty_diagSubalgebraEll2 :
    ¬ CStarAlgebra.diagSubalgebraEll2.toSubmodule.HasSmithWardProperty
      ⟨CStarAlgebra.diagSubalgebraEll2.one_mem,
        fun _ h ↦ CStarAlgebra.diagSubalgebraEll2.star_mem' h⟩ := by
  intro hSW
  let π := ContinuousLinearMap.calkinStarAlgHom CStarAlgebra.Ell2
  let R := CStarAlgebra.diagSubalgebraEll2.toSubmodule
  have hRdot_eq : R.map π.toLinearMap = CStarAlgebra.diagCalkinSubalgebra.toSubmodule := by
    ext q
    constructor
    · rintro ⟨_, hx, rfl⟩
      obtain ⟨f, rfl⟩ := (CStarAlgebra.mem_diagSubalgebraEll2_iff _).mp hx
      exact (CStarAlgebra.mem_diagCalkinSubalgebra_iff _).mpr ⟨f, rfl⟩
    · intro hq
      obtain ⟨f, rfl⟩ := (CStarAlgebra.mem_diagCalkinSubalgebra_iff q).mp hq
      exact ⟨CStarAlgebra.diagEll2Hom f,
        (CStarAlgebra.mem_diagSubalgebraEll2_iff _).mpr ⟨f, rfl⟩, rfl⟩
  obtain ⟨ψ, hψ, hlift⟩ := hSW
  let e : CStarAlgebra.diagCalkinSubalgebra.toSubmodule ≃ₗ[ℂ] R.map π.toLinearMap :=
    LinearEquiv.ofEq _ _ hRdot_eq.symm
  refine CStarAlgebra.not_exists_ucp_lift_diagSubalgebraEll2
    ⟨ψ.comp e.toLinearMap, fun k M hM ↦ hψ.2 k (M.map e) ?_, ?_, fun q ↦ hlift (e q)⟩
  · have heq : (M.map e).map (Submodule.subtype _) =
        M.map CStarAlgebra.diagCalkinSubalgebra.toSubmodule.subtype := by ext i j; rfl
    exact heq ▸ hM
  · have h1 : e ⟨1, CStarAlgebra.diagCalkinSubalgebra.one_mem⟩ =
        ⟨1, ⟨1, CStarAlgebra.diagSubalgebraEll2.one_mem, map_one π⟩⟩ := Subtype.ext rfl
    change ψ (e ⟨1, CStarAlgebra.diagCalkinSubalgebra.one_mem⟩) = 1
    rw [h1]; exact hψ.1

/-- Positive and negative witnesses for `Submodule.HasSmithWardProperty` on `Ell2`. -/
theorem exists_hasSmithWardProperty_and_not :
    (∃ (R : Submodule ℂ (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2))
      (hR : PaperLib.Submodule.IsOperatorSystem R),
      R.HasSmithWardProperty hR) ∧
    (∃ (R : Submodule ℂ (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2))
      (hR : PaperLib.Submodule.IsOperatorSystem R),
      ¬ R.HasSmithWardProperty hR) :=
  ⟨⟨_, _, hasSmithWardProperty_opSysOfTuple_empty⟩,
    ⟨_, _, not_hasSmithWardProperty_diagSubalgebraEll2⟩⟩

end Submodule

namespace CStarAlgebra

section Witnesses

/-- Positive and negative witnesses for `CStarAlgebra.IsMatrixConvex`: the matrix range of a
constant tuple is matrix convex, whereas the singleton `{(0 : Fin 1 → M_n(ℂ))}` at level `1` and
empty at level `2` is not matrix convex. -/
theorem exists_isMatrixConvex_and_not :
    (∃ K : (n : ℕ) → Set (Fin 1 → CStarMatrix (Fin n) (Fin n) ℂ), IsCompactMatrixConvex K) ∧
    (∃ K : (n : ℕ) → Set (Fin 1 → CStarMatrix (Fin n) (Fin n) ℂ), ¬ IsMatrixConvex K) := by
  refine ⟨⟨matrixRange (fun _ : Fin 1 ↦ (0 : ℂ)), isCompactMatrixConvex_matrixRange _⟩, ?_⟩
  let K : (n : ℕ) → Set (Fin 1 → CStarMatrix (Fin n) (Fin n) ℂ) :=
    fun n ↦ if n = 1 then {0} else ∅
  refine ⟨K, fun hMC ↦ ?_⟩
  rw [isMatrixConvex_iff] at hMC
  have h0 : (0 : Fin 1 → CStarMatrix (Fin 1) (Fin 1) ℂ) ∈ K 1 := by simp [K]
  let γ : Fin 2 → Matrix (Fin 1) (Fin 2) ℂ :=
    fun j _ r ↦ if j = r then 1 else 0
  have hγ : (∑ j : Fin 2, (γ j)ᴴ * γ j) = 1 := by
    ext p q
    rw [Matrix.sum_apply, Fin.sum_univ_two]
    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
    fin_cases p <;> fin_cases q <;> simp [γ]
  have hmem := hMC 2 (by omega) 2 (fun _ ↦ 1) (fun _ ↦ le_rfl) (fun _ ↦ 0) (fun _ ↦ h0) γ hγ
  simp [K] at hmem

/-- Positive witness for `CStarAlgebra.TupleHasSmithWardProperty`: the zero tuple on `Ell2` has
the Smith–Ward property (with `k = 0`). -/
theorem tupleHasSmithWardProperty_zero {d : ℕ} :
    TupleHasSmithWardProperty (0 : Fin d → (Ell2 →L[ℂ] Ell2)) := by
  rw [tupleHasSmithWardProperty_iff]
  refine ⟨0, fun _ ↦ isCompactOperator_zero, fun n _ ↦ ?_⟩
  rw [essentialMatrixRange_eq_matrixRange_calkin, add_zero]
  ext a
  simp only [mem_matrixRange_iff_exists_ucp_ambient, Pi.zero_apply, map_zero]
  constructor
  · rintro ⟨_, _, hval⟩
    have h0 : a = 0 := funext fun i ↦ (hval i).symm
    have : Nontrivial (Ell2 →L[ℂ] Ell2) :=
      ⟨⟨1, 0, fun h ↦ (one_ne_zero (α := ℂ)) (by
        simpa using congrArg (fun T : Ell2 →L[ℂ] Ell2 ↦ T (lp.single 2 (0 : ℕ) (1 : ℂ)) 0) h)⟩⟩
    obtain ⟨ω, hω⟩ := TauCeti.stateSpace_nonempty (A := Ell2 →L[ℂ] Ell2)
    let ωL : (Ell2 →L[ℂ] Ell2) →ₗ[ℂ] ℂ := (WeakDual.toStrongDual ω).toLinearMap
    let Φ : (Ell2 →L[ℂ] Ell2) →CP CStarMatrix (Fin n) (Fin n) ℂ :=
      { toLinearMap :=
          { toFun := fun T ↦ ωL T • (1 : CStarMatrix (Fin n) (Fin n) ℂ)
            map_add' := fun S T ↦ by simp [map_add, add_smul]
            map_smul' := fun c T ↦ by simp [map_smul, smul_smul] }
        map_cstarMatrix_nonneg' := fun k M hM ↦ by
          have hMω : 0 ≤ M.map ωL := by
            rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro v
            have hsum : (∑ p, ∑ q, star (v p) * (M.map ωL) p q * v q) =
                ωL (∑ p, ∑ q, star (v p • (1 : Ell2 →L[ℂ] Ell2)) * M p q *
                  (v q • (1 : Ell2 →L[ℂ] Ell2))) := by
              simp only [map_sum, CStarMatrix.map_apply, star_smul, star_one, smul_mul_assoc,
                mul_smul_comm, one_mul, mul_one, map_smul, smul_eq_mul]
              exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
            rw [hsum]
            exact TauCeti.map_nonneg_of_mem_stateSpace hω
              (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM fun p ↦ v p • 1)
          have heq : M.map (fun T ↦ ωL T • (1 : CStarMatrix (Fin n) (Fin n) ℂ)) =
              (M.map ωL).map
                (fun z : ℂ ↦ z • (1 : CStarMatrix (Fin n) (Fin n) ℂ)) := by ext p q; rfl
          exact heq ▸ Submodule.cstarMatrix_smul_nonneg hMω zero_le_one }
    refine ⟨Φ, ?_, fun i ↦ by rw [h0]; simp⟩
    change ωL 1 • (1 : CStarMatrix (Fin n) (Fin n) ℂ) = 1
    rw [show ωL 1 = ω 1 from rfl, TauCeti.map_one_of_mem_stateSpace hω, one_smul]
  · rintro ⟨_, _, hval⟩
    have h0 : a = 0 := funext fun i ↦ (hval i).symm
    have : Nontrivial (ContinuousLinearMap.CalkinAlgebra ℂ Ell2) := inferInstance
    obtain ⟨ω, hω⟩ := TauCeti.stateSpace_nonempty (A := ContinuousLinearMap.CalkinAlgebra ℂ Ell2)
    let ωL : ContinuousLinearMap.CalkinAlgebra ℂ Ell2 →ₗ[ℂ] ℂ :=
      (WeakDual.toStrongDual ω).toLinearMap
    have hωL_smul (c : ℂ) (T : ContinuousLinearMap.CalkinAlgebra ℂ Ell2) :
        ωL (c • T) = c * ωL T := by
      obtain ⟨S, rfl⟩ := ContinuousLinearMap.calkinMk_surjective T
      first
      | (rw [ContinuousLinearMap.calkinMk_eq_quotientMk,
            ← TwoSidedIdeal.Quotient.mk_smul_complex,
            ← ContinuousLinearMap.calkinMk_eq_quotientMk,
            ← ContinuousLinearMap.calkinStarAlgHom_apply,
            map_smul, map_smul, smul_eq_mul,
            ContinuousLinearMap.calkinStarAlgHom_apply,
            ContinuousLinearMap.calkinMk_eq_quotientMk])
      | (rw [← ContinuousLinearMap.calkinStarAlgHom_apply, ← map_smul,
            ContinuousLinearMap.calkinStarAlgHom_apply,
            ContinuousLinearMap.calkinMk_eq_quotientMk,
            TwoSidedIdeal.Quotient.mk_smul_complex, map_smul, smul_eq_mul,
            ContinuousLinearMap.calkinStarAlgHom_apply,
            ContinuousLinearMap.calkinMk_eq_quotientMk])
    have hωL_mul (c : ℂ) (T : ContinuousLinearMap.CalkinAlgebra ℂ Ell2) :
        ωL (algebraMap ℂ (ContinuousLinearMap.CalkinAlgebra ℂ Ell2) c * T) = c * ωL T := by
      obtain ⟨S, rfl⟩ := ContinuousLinearMap.calkinMk_surjective T
      rw [← ContinuousLinearMap.calkinStarAlgHom_apply, ← Algebra.smul_def, ← map_smul]
      first
      | (rw [map_smul, smul_eq_mul, ContinuousLinearMap.calkinStarAlgHom_apply,
            ContinuousLinearMap.calkinMk_eq_quotientMk])
      | (rw [ContinuousLinearMap.calkinStarAlgHom_apply,
            ContinuousLinearMap.calkinMk_eq_quotientMk,
            TwoSidedIdeal.Quotient.mk_smul_complex, map_smul, smul_eq_mul,
            ContinuousLinearMap.calkinStarAlgHom_apply,
            ContinuousLinearMap.calkinMk_eq_quotientMk])
    have hstar_alg (z : ℂ) :
        star (algebraMap ℂ (ContinuousLinearMap.CalkinAlgebra ℂ Ell2) z) =
          algebraMap ℂ (ContinuousLinearMap.CalkinAlgebra ℂ Ell2) (star z) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, star_smul, star_one]
    let Φ : ContinuousLinearMap.CalkinAlgebra ℂ Ell2 →CP CStarMatrix (Fin n) (Fin n) ℂ :=
      { toLinearMap :=
          { toFun := fun T ↦ ωL T • (1 : CStarMatrix (Fin n) (Fin n) ℂ)
            map_add' := fun S T ↦ by simp [map_add, add_smul]
            map_smul' := fun c T ↦ by
              change ωL (c • T) • (1 : CStarMatrix (Fin n) (Fin n) ℂ) =
                (RingHom.id ℂ c) • (ωL T • (1 : CStarMatrix (Fin n) (Fin n) ℂ))
              rw [hωL_smul, RingHom.id_apply, smul_smul] }
        map_cstarMatrix_nonneg' := fun k M hM ↦ by
          have hMω : 0 ≤ M.map ωL := by
            rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro v
            have hsum : (∑ p, ∑ q, star (v p) * (M.map ωL) p q * v q) =
                ωL (∑ p, ∑ q, star (v p • (1 : ContinuousLinearMap.CalkinAlgebra ℂ Ell2)) *
                  M p q * (v q • (1 : ContinuousLinearMap.CalkinAlgebra ℂ Ell2))) := by
              simp only [map_sum, CStarMatrix.map_apply, ← Algebra.algebraMap_eq_smul_one,
                hstar_alg]
              refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
              let m : ContinuousLinearMap.CalkinAlgebra ℂ Ell2 := M p q
              change star (v p) * ωL m * v q =
                ωL (algebraMap ℂ (ContinuousLinearMap.CalkinAlgebra ℂ Ell2) (star (v p)) * m *
                  algebraMap ℂ (ContinuousLinearMap.CalkinAlgebra ℂ Ell2) (v q))
              conv_rhs => rw [mul_assoc, hωL_mul, ← Algebra.commutes, hωL_mul]
              ring
            rw [hsum]
            exact TauCeti.map_nonneg_of_mem_stateSpace hω
              (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM fun p ↦ v p • 1)
          have heq : M.map (fun T ↦ ωL T • (1 : CStarMatrix (Fin n) (Fin n) ℂ)) =
              (M.map ωL).map
                (fun z : ℂ ↦ z • (1 : CStarMatrix (Fin n) (Fin n) ℂ)) := by ext p q; rfl
          exact heq ▸ Submodule.cstarMatrix_smul_nonneg hMω zero_le_one }
    refine ⟨Φ, ?_, fun i ↦ by rw [h0]; simp⟩
    change ωL 1 • (1 : CStarMatrix (Fin n) (Fin n) ℂ) = 1
    rw [show ωL 1 = ω 1 from rfl, TauCeti.map_one_of_mem_stateSpace hω, one_smul]

end Witnesses

end CStarAlgebra

end
