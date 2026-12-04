/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.ChernConnection
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.AlgebraicTopology.LocalCoefficient.Representation
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.AlmostComplexType

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MaximalCompact

/-!
# Flat Holomorphic Connections, Unitary Representations, and Parallel Transport

Local holomorphicity of flat `(1,0)` connection forms, the maximal-compact characterization of
unitary finite-dimensional complex representations, path propagation of monodromy-invariant
Hermitian inner products on local systems, and constancy of inner products of horizontal sections
for Hermitian-compatible connections.

## Main declarations

- `TauCeti.SmoothForm.matrixWedge`, `TauCeti.SmoothForm.isOfType_matrixWedge`,
  `TauCeti.SmoothAlmostComplexStructure.delBar_eq_zero_of_flat_one_zero`,
  `TauCeti.SmoothAlmostComplexStructure.del_add_matrixWedge_eq_zero_of_flat_one_zero`,
  `TauCeti.SmoothAlmostComplexStructure.delBar_ofComplexManifold_eq_zero_of_flat_one_zero`
- `Representation.toMatrixGL`, `Representation.isCompact_closure_range_toMatrixGL_iff`,
  `Representation.isCompact_closure_range_toMatrixGL_iff_of_basis`
- `TauCeti.LocalCoefficientSystem.propagatedInner`,
  `TauCeti.LocalCoefficientSystem.propagatedInner_eq_of_arrow`,
  `TauCeti.LocalCoefficientSystem.propagatedInner_map`,
  `TauCeti.LocalCoefficientSystem.propagatedInner_transport`
- `CovariantDerivative.IsHermitianCompatible.mvfderiv_inner_eq_zero_of_horizontal`,
  `CovariantDerivative.IsHermitianCompatible.isLocallyConstant_inner_of_horizontal`,
  `CovariantDerivative.IsHermitianCompatible.inner_eq_of_horizontal`,
  `CovariantDerivative.IsHermitianCompatible.norm_eq_of_horizontal`,
  `CovariantDerivative.isHermitianCompatible_trivial`
- `TauCeti.scalingRepTwo`, `TauCeti.flatHolomorphicConnection_witnesses`
-/

@[expose] public section

noncomputable section

open Bundle CategoryTheory ContinuousLinearMap ENat Matrix
open scoped ContDiff InnerProductSpace Manifold Pointwise TauCeti.ComplexManifold Topology

/-! ### Part 1: Matrix-valued smooth forms and flatness of `(1,0)` connection forms -/

namespace TauCeti

section MatrixWedge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

namespace SmoothForm

/-- Entrywise matrix wedge product `(Ω₁ ∧ Ω₂) i j = ∑ m, Ω₁ i m ∧ Ω₂ m j` of matrix-valued
complex smooth differential forms, using complex multiplication as coefficient pairing. -/
def matrixWedge {ι κ ν : Type*} [Fintype κ] {k l : ℕ}
    (Ω₁ : Matrix ι κ (SmoothForm I M ℂ k)) (Ω₂ : Matrix κ ν (SmoothForm I M ℂ l)) :
    Matrix ι ν (SmoothForm I M ℂ (k + l)) :=
  Matrix.of fun i j ↦
    ∑ m, SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) (Ω₁ i m) (Ω₂ m j)

/-- Definitional formula for `SmoothForm.matrixWedge`. -/
theorem matrixWedge_def {ι κ ν : Type*} [Fintype κ] {k l : ℕ}
    (Ω₁ : Matrix ι κ (SmoothForm I M ℂ k)) (Ω₂ : Matrix κ ν (SmoothForm I M ℂ l)) :
    matrixWedge Ω₁ Ω₂ = Matrix.of fun i j ↦
      ∑ m, SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) (Ω₁ i m) (Ω₂ m j) :=
  (rfl)

/-- Entrywise evaluation of `SmoothForm.matrixWedge`. -/
@[simp, grind =]
theorem matrixWedge_apply {ι κ ν : Type*} [Fintype κ] {k l : ℕ}
    (Ω₁ : Matrix ι κ (SmoothForm I M ℂ k)) (Ω₂ : Matrix κ ν (SmoothForm I M ℂ l))
    (i : ι) (j : ν) :
    matrixWedge Ω₁ Ω₂ i j =
      ∑ m, SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) (Ω₁ i m) (Ω₂ m j) :=
  (rfl)

@[simp]
theorem matrixWedge_zero_left {ι κ ν : Type*} [Fintype κ] {k l : ℕ}
    (Ω₂ : Matrix κ ν (SmoothForm I M ℂ l)) :
    matrixWedge (0 : Matrix ι κ (SmoothForm I M ℂ k)) Ω₂ = 0 := by
  ext i j x v
  simp

@[simp]
theorem matrixWedge_zero_right {ι κ ν : Type*} [Fintype κ] {k l : ℕ}
    (Ω₁ : Matrix ι κ (SmoothForm I M ℂ k)) :
    matrixWedge Ω₁ (0 : Matrix κ ν (SmoothForm I M ℂ l)) = 0 := by
  ext i j x v
  simp

end SmoothForm

end MatrixWedge

section FlatConnectionForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace SmoothForm

/-- A complex-valued smooth `1`-form has type `(1,0)` for `J` if and only if its `(0,1)`-part
vanishes. -/
theorem isOfType_one_zero_iff_typeProjection_zero_one_eq_zero {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {J : SmoothAlmostComplexStructure I M}
    {α : SmoothForm I M F 1} :
    α.IsOfType J 1 0 ↔ J.typeProjection 0 1 α = 0 := by
  refine ⟨fun h ↦ h.typeProjection_of_ne (by decide), fun h ↦ ?_⟩
  have h10 : J.typeProjection 1 0 α = α := by
    have hsum := J.typeProjection_one_zero_add_zero_one α
    rwa [h, add_zero] at hsum
  exact isOfType_iff_typeProjection_eq.mpr ⟨rfl, h10⟩

/-- The matrix wedge product of a matrix of `(p,q)`-forms with a matrix of `(p',q')`-forms has
entries of type `(p + p', q + q')`. -/
theorem isOfType_matrixWedge {ι κ ν : Type*} [Fintype κ] {k l p q p' q' : ℕ}
    {J : SmoothAlmostComplexStructure I M}
    (hpq : p + q = k) (hpq' : p' + q' = l)
    {Ω₁ : Matrix ι κ (SmoothForm I M ℂ k)} {Ω₂ : Matrix κ ν (SmoothForm I M ℂ l)}
    (h₁ : ∀ i m, (Ω₁ i m).IsOfType J p q) (h₂ : ∀ m j, (Ω₂ m j).IsOfType J p' q')
    (i : ι) (j : ν) :
    (matrixWedge Ω₁ Ω₂ i j).IsOfType J (p + p') (q + q') := by
  rw [matrixWedge_apply]
  refine Finset.sum_induction _ (fun φ : SmoothForm I M ℂ (k + l) ↦ φ.IsOfType J (p + p') (q + q'))
    (fun _ _ ha hb ↦ ha.add hb) (isOfType_zero_iff.mpr (by omega)) fun m _ ↦ ?_
  exact (h₁ i m).wedgeWith
    (fun c a b ↦ by simp [ContinuousLinearMap.mul_apply', smul_eq_mul, mul_assoc])
    (fun c a b ↦ by simp [ContinuousLinearMap.mul_apply', smul_eq_mul, mul_left_comm])
    (h₂ m j)

end SmoothForm

namespace SmoothAlmostComplexStructure

/-- **Flatness of a `(1,0)` connection form forces `∂bar Ω = 0`.** If a matrix-valued smooth
`1`-form `Ω` on an almost complex manifold `(M, J)` has vanishing `(0,1)`-part and satisfies the
Maurer–Cartan flatness equation `dΩ + Ω ∧ Ω = 0` entrywise, then `Ω ∧ Ω` has pure type `(2,0)`
and projecting onto bidegree `(1,1)` yields `J.delBar (Ω i j) = 0` for all `i, j`. -/
theorem delBar_eq_zero_of_flat_one_zero {ι : Type*} [Fintype ι]
    (J : SmoothAlmostComplexStructure I M) (Ω : Matrix ι ι (SmoothForm I M ℂ 1))
    (h01 : ∀ i j, J.typeProjection 0 1 (Ω i j) = 0)
    (hflat : ∀ i j, mextDerivₗ I 1 (Ω i j) + SmoothForm.matrixWedge Ω Ω i j = 0)
    (i j : ι) :
    J.delBar (Ω i j) = 0 := by
  have h10 : ∀ a b, (Ω a b).IsOfType J 1 0 := fun a b ↦
    SmoothForm.isOfType_one_zero_iff_typeProjection_zero_one_eq_zero.mpr (h01 a b)
  have h20 : (SmoothForm.matrixWedge Ω Ω i j).IsOfType J 2 0 :=
    SmoothForm.isOfType_matrixWedge (p := 1) (q := 0) (p' := 1) (q' := 0) rfl rfl h10 h10 i j
  have hproj := congrArg (J.typeProjection 1 1) (hflat i j)
  rw [map_add, map_zero, ← (h10 i j).delBar_eq, h20.typeProjection_of_ne (by decide),
    add_zero] at hproj
  exact hproj

/-- **The `(2,0)`-part of a flat `(1,0)` connection form equation**: under the hypotheses of
`delBar_eq_zero_of_flat_one_zero`, `∂Ω + Ω ∧ Ω = 0` entrywise. -/
theorem del_add_matrixWedge_eq_zero_of_flat_one_zero {ι : Type*} [Fintype ι]
    (J : SmoothAlmostComplexStructure I M) (Ω : Matrix ι ι (SmoothForm I M ℂ 1))
    (h01 : ∀ i j, J.typeProjection 0 1 (Ω i j) = 0)
    (hflat : ∀ i j, mextDerivₗ I 1 (Ω i j) + SmoothForm.matrixWedge Ω Ω i j = 0)
    (i j : ι) :
    J.del (Ω i j) + SmoothForm.matrixWedge Ω Ω i j = 0 := by
  have h10 : ∀ a b, (Ω a b).IsOfType J 1 0 := fun a b ↦
    SmoothForm.isOfType_one_zero_iff_typeProjection_zero_one_eq_zero.mpr (h01 a b)
  have h20 : (SmoothForm.matrixWedge Ω Ω i j).IsOfType J 2 0 :=
    SmoothForm.isOfType_matrixWedge (p := 1) (q := 0) (p' := 1) (q' := 0) rfl rfl h10 h10 i j
  have hproj := congrArg (J.typeProjection 2 0) (hflat i j)
  rwa [map_add, map_zero, ← (h10 i j).del_eq, h20.typeProjection_self] at hproj

/-- **Holomorphicity of a flat `(1,0)` connection matrix on a complex manifold**: if every entry of
`Ω` has vanishing `(0,1)`-part for `ofComplexManifold E M` and `dΩ + Ω ∧ Ω = 0` entrywise, then
each entry satisfies `∂bar (Ω i j) = 0`. -/
theorem delBar_ofComplexManifold_eq_zero_of_flat_one_zero
    {Ec : Type*} [NormedAddCommGroup Ec] [NormedSpace ℂ Ec]
    {Mc : Type*} [TopologicalSpace Mc] [ChartedSpace Ec Mc] [IsManifold 𝓘(ℂ, Ec) ∞ Mc]
    {ι : Type*} [Fintype ι] (Ω : Matrix ι ι (SmoothForm 𝓘(ℝ, Ec) Mc ℂ 1))
    (h01 : ∀ i j, (ofComplexManifold Ec Mc).typeProjection 0 1 (Ω i j) = 0)
    (hflat : ∀ i j, mextDerivₗ 𝓘(ℝ, Ec) 1 (Ω i j) + SmoothForm.matrixWedge Ω Ω i j = 0)
    (i j : ι) :
    (ofComplexManifold Ec Mc).delBar (Ω i j) = 0 :=
  delBar_eq_zero_of_flat_one_zero (ofComplexManifold Ec Mc) Ω h01 hflat i j

end SmoothAlmostComplexStructure

end FlatConnectionForm

end TauCeti

/-! ### Part 2: Compact matrix closure and invariant Hermitian inner products -/

namespace Representation

section UnitaryCharacterization

variable {G V ι : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [Fintype ι] [DecidableEq ι]

/-- The `GL ι ℂ`-valued matrix representation associated to a complex group representation `ρ`
and a finite `ℂ`-basis `b`. -/
def toMatrixGL (ρ : Representation ℂ G V) (b : Module.Basis ι ℂ V) : G →* GL ι ℂ :=
  (Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom).comp (MonoidHom.toHomUnits ρ)

/-- Definitional formula for `Representation.toMatrixGL`. -/
theorem toMatrixGL_def (ρ : Representation ℂ G V) (b : Module.Basis ι ℂ V) :
    ρ.toMatrixGL b =
      (Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom).comp (MonoidHom.toHomUnits ρ) :=
  (rfl)

/-- The underlying matrix of `ρ.toMatrixGL b g` is `LinearMap.toMatrix b b (ρ g)`. -/
@[simp, grind =]
theorem coe_toMatrixGL (ρ : Representation ℂ G V) (b : Module.Basis ι ℂ V) (g : G) :
    ((ρ.toMatrixGL b g : GL ι ℂ) : Matrix ι ι ℂ) = LinearMap.toMatrix b b (ρ g) :=
  (rfl)

/-- Coordinate identification `V ≃ₗ[ℂ] EuclideanSpace ℂ ι` induced by a finite basis `b`. -/
private def basisEuclideanEquiv (b : Module.Basis ι ℂ V) : V ≃ₗ[ℂ] EuclideanSpace ℂ ι :=
  b.equivFun.trans (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm

private theorem basisEuclideanEquiv_rho (ρ : Representation ℂ G V) (b : Module.Basis ι ℂ V)
    (g : G) (v : V) :
    basisEuclideanEquiv b (ρ g v) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (ρ.toMatrixGL b g : Matrix ι ι ℂ)
        (basisEuclideanEquiv b v) := by
  apply PiLp.ext
  intro i
  simp only [basisEuclideanEquiv, LinearEquiv.trans_apply, coe_toMatrixGL,
    Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    WithLp.linearEquiv_symm_apply, PiLp.toLp_apply]
  have hmv := LinearMap.toMatrix_mulVec_repr b b (ρ g) v
  exact (congrFun hmv i).symm

/-- **Unitary representation characterization via compact matrix closures.** For a group
representation `ρ : Representation ℂ G V` with a finite `ℂ`-basis `b : Module.Basis ι ℂ V`, the
closure of the matrix image `Set.range (ρ.toMatrixGL b)` in `GL ι ℂ` is compact if and only if
there exists a `ℂ`-linear equivalence `e : V ≃ₗ[ℂ] EuclideanSpace ℂ ι` whose induced Hermitian
inner product `(v, w) ↦ ⟪e v, e w⟫_ℂ` is `ρ`-invariant. -/
theorem isCompact_closure_range_toMatrixGL_iff (ρ : Representation ℂ G V)
    (b : Module.Basis ι ℂ V) :
    IsCompact (closure (Set.range (ρ.toMatrixGL b))) ↔
      ∃ e : V ≃ₗ[ℂ] EuclideanSpace ℂ ι,
        ∀ (g : G) (v w : V), ⟪e (ρ g v), e (ρ g w)⟫_ℂ = ⟪e v, e w⟫_ℂ := by
  let e₀ := basisEuclideanEquiv b
  constructor
  · intro hcomp
    let K : Subgroup (GL ι ℂ) := (ρ.toMatrixGL b).range.topologicalClosure
    have hK : IsCompact (K : Set (GL ι ℂ)) := by
      simpa [K, Subgroup.topologicalClosure_coe, MonoidHom.coe_range] using hcomp
    obtain ⟨C, hC⟩ := Matrix.GeneralLinearGroup.exists_conj_smul_le_unitarySubgroup hK
    let eC : EuclideanSpace ℂ ι ≃ₗ[ℂ] EuclideanSpace ℂ ι :=
      ((C : Matrix ι ι ℂ).toEuclideanCLE C.det_ne_zero).toLinearEquiv
    refine ⟨e₀.trans eC, fun g v w ↦ ?_⟩
    have hgK : ρ.toMatrixGL b g ∈ K :=
      subset_closure (Set.mem_range_self g)
    have hconj : MulAut.conj C • ρ.toMatrixGL b g ∈ unitarySubgroup (GL ι ℂ) :=
      hC ((Subgroup.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨ρ.toMatrixGL b g, hgK, rfl⟩)
    have hunit : ((MulAut.conj C • ρ.toMatrixGL b g : GL ι ℂ) : Matrix ι ι ℂ) ∈
        Matrix.unitaryGroup ι ℂ :=
      TauCeti.mem_unitary_units_iff.mp (mem_unitarySubgroup_iff.mp hconj)
    have hact (u : V) :
        (e₀.trans eC) (ρ g u) =
          Matrix.toEuclideanCLM (𝕜 := ℂ)
            ((MulAut.conj C • ρ.toMatrixGL b g : GL ι ℂ) : Matrix ι ι ℂ)
            ((e₀.trans eC) u) := by
      have heC (z : EuclideanSpace ℂ ι) :
          eC z = Matrix.toEuclideanCLM (𝕜 := ℂ) (C : Matrix ι ι ℂ) z := by
        simp [eC]
      have hCin : Matrix.toEuclideanCLM (𝕜 := ℂ) ((C⁻¹ : GL ι ℂ) : Matrix ι ι ℂ)
          (eC (e₀ u)) = e₀ u := by
        rw [heC, ← mul_apply_eq_comp, ← map_mul, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, map_one, one_apply_eq_self]
      calc (e₀.trans eC) (ρ g u)
          = Matrix.toEuclideanCLM (𝕜 := ℂ) (C : Matrix ι ι ℂ)
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (ρ.toMatrixGL b g : Matrix ι ι ℂ) (e₀ u)) := by
            rw [LinearEquiv.trans_apply, heC, basisEuclideanEquiv_rho]
        _ = Matrix.toEuclideanCLM (𝕜 := ℂ) (C : Matrix ι ι ℂ)
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (ρ.toMatrixGL b g : Matrix ι ι ℂ)
                (Matrix.toEuclideanCLM (𝕜 := ℂ) ((C⁻¹ : GL ι ℂ) : Matrix ι ι ℂ)
                  (eC (e₀ u)))) := by
            rw [hCin]
        _ = Matrix.toEuclideanCLM (𝕜 := ℂ)
              ((MulAut.conj C • ρ.toMatrixGL b g : GL ι ℂ) : Matrix ι ι ℂ)
              ((e₀.trans eC) u) := by
            simp only [MulAut.smul_def, MulAut.conj_apply, Units.val_mul, map_mul,
              mul_apply_eq_comp, LinearEquiv.trans_apply]
    rw [hact v, hact w]
    exact (Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM.mp hunit) _ _
  · rintro ⟨e, he⟩
    let T : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι :=
      (e₀.symm.trans e).toContinuousLinearEquiv
    let C : GL ι ℂ := Matrix.GeneralLinearGroup.ofEuclideanCLE T
    let Uconj : Subgroup (GL ι ℂ) := MulAut.conj C⁻¹ • unitarySubgroup (GL ι ℂ)
    have hUcomp : IsCompact (Uconj : Set (GL ι ℂ)) :=
      Subgroup.isCompact_conj_smul C⁻¹ Matrix.GeneralLinearGroup.isCompact_unitarySubgroup
    have hrange : Set.range (ρ.toMatrixGL b) ⊆ (Uconj : Set (GL ι ℂ)) := by
      rintro _ ⟨g, rfl⟩
      have hunit : ((C * ρ.toMatrixGL b g * C⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) ∈
          Matrix.unitaryGroup ι ℂ := by
        refine Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM.mpr fun x y ↦ ?_
        have hact (z : EuclideanSpace ℂ ι) :
            Matrix.toEuclideanCLM (𝕜 := ℂ)
              ((C * ρ.toMatrixGL b g * C⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) z =
              e (ρ g (e.symm z)) := by
          have hCeq : Matrix.toEuclideanCLM (𝕜 := ℂ) (C : Matrix ι ι ℂ) = (T : _ →L[ℂ] _) :=
            Matrix.GeneralLinearGroup.toEuclideanCLM_ofEuclideanCLE T
          have hCinv : Matrix.toEuclideanCLM (𝕜 := ℂ) ((C⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) z =
              T.symm z := by
            apply T.injective
            rw [T.apply_symm_apply]
            change (T : _ →L[ℂ] _)
              (Matrix.toEuclideanCLM (𝕜 := ℂ) ((C⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) z) = z
            rw [← hCeq, ← mul_apply_eq_comp, ← map_mul, ← Units.val_mul,
              mul_inv_cancel, Units.val_one, map_one, one_apply_eq_self]
          have hTapply (u : EuclideanSpace ℂ ι) : T u = e (e₀.symm u) := rfl
          have hTsymm (u : EuclideanSpace ℂ ι) : T.symm u = e₀ (e.symm u) := rfl
          simp only [Units.val_mul, map_mul, mul_apply_eq_comp, hCinv, hCeq,
            ContinuousLinearEquiv.coe_coe, hTsymm]
          rw [← basisEuclideanEquiv_rho ρ b g (e.symm z), hTapply, e₀.symm_apply_apply]
        rw [hact x, hact y, he g (e.symm x) (e.symm y), e.apply_symm_apply, e.apply_symm_apply]
      have hmemU : C * ρ.toMatrixGL b g * C⁻¹ ∈ unitarySubgroup (GL ι ℂ) :=
        mem_unitarySubgroup_iff.mpr (TauCeti.mem_unitary_units_iff.mpr hunit)
      exact (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨C * ρ.toMatrixGL b g * C⁻¹, hmemU, by simp [MulAut.smul_def, mul_assoc]⟩
    exact hUcomp.of_isClosed_subset isClosed_closure
      (closure_minimal hrange hUcomp.isClosed)

/-- **Basis independence of compact matrix closure**: for any two finite `ℂ`-bases of `V`, the
closure of the image of `ρ` in `GL` is compact in one basis if and only if it is compact in the
other. -/
theorem isCompact_closure_range_toMatrixGL_iff_of_basis {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : Representation ℂ G V) (b₁ : Module.Basis ι ℂ V) (b₂ : Module.Basis κ ℂ V) :
    IsCompact (closure (Set.range (ρ.toMatrixGL b₁))) ↔
      IsCompact (closure (Set.range (ρ.toMatrixGL b₂))) := by
  have hcard : Fintype.card ι = Fintype.card κ := by
    rw [← Module.finrank_eq_card_basis b₁, Module.finrank_eq_card_basis b₂]
  let σ : ι ≃ κ := Fintype.equivOfCardEq hcard
  let Φ : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ
  rw [isCompact_closure_range_toMatrixGL_iff ρ b₁, isCompact_closure_range_toMatrixGL_iff ρ b₂]
  refine ⟨fun ⟨e, he⟩ ↦ ⟨e.trans Φ.toLinearEquiv, fun g v w ↦ ?_⟩,
    fun ⟨e, he⟩ ↦ ⟨e.trans Φ.symm.toLinearEquiv, fun g v w ↦ ?_⟩⟩
  · simp [he g v w]
  · simp [he g v w]

end UnitaryCharacterization

end Representation

/-! ### Part 3: Path propagation on local systems and horizontal constancy -/

namespace TauCeti.LocalCoefficientSystem

section PathPropagation

universe v w

variable {X : TopCat.{v}} [PathConnectedSpace X] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (L : LocalCoefficientSystem.{0, v, w} ℂ X) (x₀ : X)
  (e : L.obj (FundamentalGroupoid.mk x₀) ≃ₗ[ℂ] H)

/-- The Hermitian inner product on every fiber `L.obj x` obtained by transporting the inner product
`(v, w) ↦ ⟪e v, e w⟫_ℂ` from the basepoint fiber `L.obj (.mk x₀)` along `pathFromBase x₀ x`. -/
def propagatedInner (x : FundamentalGroupoid X) (u v : L.obj x) : ℂ :=
  ⟪e (L.map (inv (pathFromBase x₀ x)) u), e (L.map (inv (pathFromBase x₀ x)) v)⟫_ℂ

/-- Definitional formula for `LocalCoefficientSystem.propagatedInner`. -/
theorem propagatedInner_def (x : FundamentalGroupoid X) (u v : L.obj x) :
    L.propagatedInner x₀ e x u v =
      ⟪e (L.map (inv (pathFromBase x₀ x)) u), e (L.map (inv (pathFromBase x₀ x)) v)⟫_ℂ :=
  (rfl)

/-- At the basepoint `x₀`, `propagatedInner` recovers the given inner product `⟪e ·, e ·⟫_ℂ`. -/
@[simp, grind =]
theorem propagatedInner_base (u v : L.obj (FundamentalGroupoid.mk x₀)) :
    L.propagatedInner x₀ e (FundamentalGroupoid.mk x₀) u v = ⟪e u, e v⟫_ℂ := by
  simp [propagatedInner_def, pathFromBase_mk]

/-- Conjugate symmetry of the propagated fiberwise Hermitian form. -/
theorem propagatedInner_conj_symm (x : FundamentalGroupoid X) (u v : L.obj x) :
    starRingEnd ℂ (L.propagatedInner x₀ e x u v) = L.propagatedInner x₀ e x v u :=
  inner_conj_symm _ _

/-- Additivity in the first slot of the propagated fiberwise Hermitian form. -/
theorem propagatedInner_add_left (x : FundamentalGroupoid X) (u₁ u₂ v : L.obj x) :
    L.propagatedInner x₀ e x (u₁ + u₂) v =
      L.propagatedInner x₀ e x u₁ v + L.propagatedInner x₀ e x u₂ v := by
  simp only [propagatedInner_def, map_add, inner_add_left]

/-- Additivity in the second slot of the propagated fiberwise Hermitian form. -/
theorem propagatedInner_add_right (x : FundamentalGroupoid X) (u v₁ v₂ : L.obj x) :
    L.propagatedInner x₀ e x u (v₁ + v₂) =
      L.propagatedInner x₀ e x u v₁ + L.propagatedInner x₀ e x u v₂ := by
  simp only [propagatedInner_def, map_add, inner_add_right]

/-- Conjugate-linearity in the first slot of the propagated fiberwise Hermitian form. -/
theorem propagatedInner_smul_left (x : FundamentalGroupoid X) (c : ℂ) (u v : L.obj x) :
    L.propagatedInner x₀ e x (c • u) v = starRingEnd ℂ c * L.propagatedInner x₀ e x u v := by
  simp only [propagatedInner_def, map_smul, inner_smul_left]

/-- Linearity in the second slot of the propagated fiberwise Hermitian form. -/
theorem propagatedInner_smul_right (x : FundamentalGroupoid X) (c : ℂ) (u v : L.obj x) :
    L.propagatedInner x₀ e x u (c • v) = c * L.propagatedInner x₀ e x u v := by
  simp only [propagatedInner_def, map_smul, inner_smul_right]

/-- Nonnegativity of the propagated fiberwise Hermitian form on the diagonal. -/
theorem propagatedInner_self_re_nonneg (x : FundamentalGroupoid X) (u : L.obj x) :
    0 ≤ (L.propagatedInner x₀ e x u u).re := by
  simpa only [propagatedInner_def, RCLike.re_to_complex] using
    (inner_self_nonneg (𝕜 := ℂ) (x := e (L.map (inv (pathFromBase x₀ x)) u)))

/-- Positive definiteness of the propagated fiberwise Hermitian form. -/
theorem propagatedInner_self_eq_zero (x : FundamentalGroupoid X) (u : L.obj x) :
    L.propagatedInner x₀ e x u u = 0 ↔ u = 0 := by
  rw [propagatedInner_def, inner_self_eq_zero, map_eq_zero_iff e e.injective]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have h1 := congrArg (L.map (pathFromBase x₀ x)) h
  rw [← L.map_comp_apply, IsIso.inv_hom_id, L.map_id_apply, map_zero] at h1
  exact h1

/-- **Path independence of propagated Hermitian inner products.** If the monodromy at `x₀`
preserves `⟪e ·, e ·⟫_ℂ`, then `propagatedInner` on `L.obj x` agrees with the inner product
transported along any path arrow `p : .mk x₀ ⟶ x`. -/
theorem propagatedInner_eq_of_arrow
    (hunit : ∀ (g : FundamentalGroup X x₀) (v w : L.obj (FundamentalGroupoid.mk x₀)),
      ⟪e (L.monodromyRepresentation x₀ g v), e (L.monodromyRepresentation x₀ g w)⟫_ℂ = ⟪e v, e w⟫_ℂ)
    {x : FundamentalGroupoid X} (p : FundamentalGroupoid.mk x₀ ⟶ x) (u v : L.obj x) :
    L.propagatedInner x₀ e x u v = ⟪e (L.map (inv p) u), e (L.map (inv p) v)⟫_ℂ := by
  let g : FundamentalGroup X x₀ := FundamentalGroup.fromArrow (p ≫ inv (pathFromBase x₀ x))
  have hfac (z : L.obj x) :
      L.map (inv (pathFromBase x₀ x)) z =
        L.monodromyRepresentation x₀ g (L.map (inv p) z) := by
    rw [monodromyRepresentation_apply, ← L.map_comp_apply]
    change L.map (inv (pathFromBase x₀ x)) z =
      L.map (inv p ≫ (p ≫ inv (pathFromBase x₀ x))) z
    rw [IsIso.inv_hom_id_assoc]
  rw [propagatedInner_def, hfac u, hfac v, hunit g]

/-- **Invariance under parallel transport along arbitrary arrows.** Under monodromy unitarity at
`x₀`, parallel transport `L.map q` along any path arrow `q : x ⟶ y` preserves `propagatedInner`. -/
theorem propagatedInner_map
    (hunit : ∀ (g : FundamentalGroup X x₀) (v w : L.obj (FundamentalGroupoid.mk x₀)),
      ⟪e (L.monodromyRepresentation x₀ g v), e (L.monodromyRepresentation x₀ g w)⟫_ℂ = ⟪e v, e w⟫_ℂ)
    {x y : FundamentalGroupoid X} (q : x ⟶ y) (u v : L.obj x) :
    L.propagatedInner x₀ e y (L.map q u) (L.map q v) = L.propagatedInner x₀ e x u v := by
  rw [propagatedInner_eq_of_arrow L x₀ e hunit (pathFromBase x₀ x ≫ q), propagatedInner_def]
  have hcancel (z : L.obj x) :
      L.map (inv (pathFromBase x₀ x ≫ q)) (L.map q z) = L.map (inv (pathFromBase x₀ x)) z := by
    rw [← L.map_comp_apply, IsIso.inv_comp, IsIso.hom_inv_id_assoc]
  rw [hcancel u, hcancel v]

/-- **Invariance under parallel transport along path classes**: `L.transport q` preserves
`propagatedInner` for every homotopy class of paths `q : Path.Homotopic.Quotient x y`. -/
theorem propagatedInner_transport
    (hunit : ∀ (g : FundamentalGroup X x₀) (v w : L.obj (FundamentalGroupoid.mk x₀)),
      ⟪e (L.monodromyRepresentation x₀ g v), e (L.monodromyRepresentation x₀ g w)⟫_ℂ = ⟪e v, e w⟫_ℂ)
    {x y : X} (q : Path.Homotopic.Quotient x y)
    (u v : L.obj (FundamentalGroupoid.mk x)) :
    L.propagatedInner x₀ e (FundamentalGroupoid.mk y) (L.transport q u) (L.transport q v) =
      L.propagatedInner x₀ e (FundamentalGroupoid.mk x) u v := by
  simpa only [transport_apply] using
    propagatedInner_map L x₀ e hunit (q : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) u v

end PathPropagation

end TauCeti.LocalCoefficientSystem

namespace CovariantDerivative

section HorizontalConstancy

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle F V]

/-- The Hermitian inner product of two sections that are horizontal at `x` has vanishing
`mvfderiv` at `x` for any Hermitian-compatible connection. -/
theorem IsHermitianCompatible.mvfderiv_inner_eq_zero_of_horizontal
    {cov : CovariantDerivative I F V} (hcov : cov.IsHermitianCompatible)
    {σ τ : Π x : M, V x} {x : M} (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x)
    (hσ₀ : ∀ v : TangentSpace I x, cov σ x v = 0)
    (hτ₀ : ∀ v : TangentSpace I x, cov τ x v = 0) :
    mvfderiv I (fun y ↦ inner ℂ (σ y) (τ y)) x = 0 := by
  ext v
  rw [hcov.mvfderiv_inner_eq hσ hτ v, hσ₀ v, hτ₀ v, inner_zero_left, inner_zero_right, add_zero]
  rfl

/-- The Hermitian inner product of two sections that are horizontal at `x` has vanishing manifold
differential `mfderiv` at `x` for any Hermitian-compatible connection. -/
theorem IsHermitianCompatible.mfderiv_inner_eq_zero_of_horizontal
    {cov : CovariantDerivative I F V} (hcov : cov.IsHermitianCompatible)
    {σ τ : Π x : M, V x} {x : M} (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x)
    (hσ₀ : ∀ v : TangentSpace I x, cov σ x v = 0)
    (hτ₀ : ∀ v : TangentSpace I x, cov τ x v = 0) :
    mfderiv I 𝓘(ℝ, ℂ) (fun y ↦ inner ℂ (σ y) (τ y)) x = 0 := by
  ext v
  apply (NormedSpace.fromTangentSpace (inner ℂ (σ x) (τ x))).injective
  have hmv := congrArg (fun L ↦ L v) (hcov.mvfderiv_inner_eq_zero_of_horizontal hσ hτ hσ₀ hτ₀)
  simpa only [mvfderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    zero_apply, map_zero] using hmv

/-- **Local horizontal constancy.** On a `C^1` Hermitian vector bundle with a Hermitian-compatible
connection, the pointwise inner product of two differentiable horizontal sections is locally
constant. -/
theorem IsHermitianCompatible.isLocallyConstant_inner_of_horizontal
    [VectorBundle ℝ F V] [IsManifold I 1 M] [IsContMDiffHermitianBundle I 1 F V]
    {cov : CovariantDerivative I F V} (hcov : cov.IsHermitianCompatible)
    {σ τ : Π x : M, V x} (hσ : MDiff (T% σ)) (hτ : MDiff (T% τ))
    (hσ₀ : ∀ x v, cov σ x v = 0) (hτ₀ : ∀ x v, cov τ x v = 0) :
    IsLocallyConstant (fun y ↦ inner ℂ (σ y) (τ y)) :=
  (hσ.inner_hermitian_bundle hτ).isLocallyConstant_of_mfderiv_eq_zero fun x ↦
    hcov.mfderiv_inner_eq_zero_of_horizontal (hσ x) (hτ x) (hσ₀ x) (hτ₀ x)

/-- **Global horizontal constancy.** On a preconnected `C^1` Hermitian vector bundle with a
Hermitian-compatible connection, the pointwise inner product of two differentiable horizontal
sections is constant on `M`. -/
theorem IsHermitianCompatible.inner_eq_of_horizontal
    [VectorBundle ℝ F V] [IsManifold I 1 M] [IsContMDiffHermitianBundle I 1 F V]
    [PreconnectedSpace M]
    {cov : CovariantDerivative I F V} (hcov : cov.IsHermitianCompatible)
    {σ τ : Π x : M, V x} (hσ : MDiff (T% σ)) (hτ : MDiff (T% τ))
    (hσ₀ : ∀ x v, cov σ x v = 0) (hτ₀ : ∀ x v, cov τ x v = 0) (x y : M) :
    inner ℂ (σ x) (τ x) = inner ℂ (σ y) (τ y) :=
  (hcov.isLocallyConstant_inner_of_horizontal hσ hτ hσ₀ hτ₀).apply_eq_of_preconnectedSpace x y

/-- **Norm constancy of horizontal sections.** On a preconnected `C^1` Hermitian vector bundle with
a Hermitian-compatible connection, every differentiable horizontal section has constant fiberwise
norm. -/
theorem IsHermitianCompatible.norm_eq_of_horizontal
    [VectorBundle ℝ F V] [IsManifold I 1 M] [IsContMDiffHermitianBundle I 1 F V]
    [PreconnectedSpace M]
    {cov : CovariantDerivative I F V} (hcov : cov.IsHermitianCompatible)
    {σ : Π x : M, V x} (hσ : MDiff (T% σ)) (hσ₀ : ∀ x v, cov σ x v = 0) (x y : M) :
    ‖σ x‖ = ‖σ y‖ := by
  have hsq : ‖σ x‖ ^ 2 = ‖σ y‖ ^ 2 := by
    have hin := hcov.inner_eq_of_horizontal hσ hσ hσ₀ hσ₀ x y
    simp only [inner_self_eq_norm_sq_to_K] at hin
    exact_mod_cast hin
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The canonical flat connection on the trivial Hermitian bundle `E × F` over a real normed
space `E` is Hermitian-compatible. -/
theorem isHermitianCompatible_trivial {E₀ F₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀] :
    (CovariantDerivative.trivial (I := 𝓘(ℝ, E₀)) (M := E₀) F₀).IsHermitianCompatible := by
  rw [isHermitianCompatible_iff]
  intro x σ τ hσ hτ v
  have htriv {s : E₀ → F₀}
      (hs : MDifferentiableAt 𝓘(ℝ, E₀) (𝓘(ℝ, E₀).prod 𝓘(ℝ, F₀))
        (fun w ↦ TotalSpace.mk' F₀ (E := Bundle.Trivial E₀ F₀) w (s w)) x) :
      MDifferentiableAt 𝓘(ℝ, E₀) 𝓘(ℝ, F₀) s x := by
    simpa only [mdifferentiableAt_section, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_apply] using hs
  rw [CovariantDerivative.trivial_apply, CovariantDerivative.trivial_apply,
    TauCeti.mvfderiv_eq_fderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply,
    TauCeti.mvfderiv_eq_fderiv_apply]
  exact (fderiv_inner_apply (𝕜 := ℂ) (htriv hσ).differentiableAt
    (htriv hτ).differentiableAt (v : E₀)).trans (add_comm _ _)

end HorizontalConstancy

end CovariantDerivative

/-! ### Part 4: Non-vacuity and sharpness witnesses -/

namespace TauCeti

/-- The non-unitary scaling representation of `Multiplicative ℤ` on `ℂ` acting by
`n ↦ (2 : ℂ)^n • id`. -/
def scalingRepTwo : Representation ℂ (Multiplicative ℤ) ℂ where
  toFun n := ((2 : ℂ) ^ (Multiplicative.toAdd n)) • (1 : Module.End ℂ ℂ)
  map_one' := by simp
  map_mul' m n := by
    ext
    simp [zpow_add₀ (two_ne_zero : (2 : ℂ) ≠ 0), mul_comm]

/-- Definitional evaluation of `TauCeti.scalingRepTwo`. -/
theorem scalingRepTwo_def (n : Multiplicative ℤ) :
    scalingRepTwo n = ((2 : ℂ) ^ (Multiplicative.toAdd n)) • (1 : Module.End ℂ ℂ) :=
  (rfl)

/-- Pointwise evaluation of `TauCeti.scalingRepTwo`. -/
@[simp, grind =]
theorem scalingRepTwo_apply (n : Multiplicative ℤ) (z : ℂ) :
    scalingRepTwo n z = (2 : ℂ) ^ (Multiplicative.toAdd n) * z :=
  (rfl)

/-- Positive and negative witnesses on nontrivial carriers:
1. The trivial representation of `Multiplicative ℤ` on `ℂ` admits an invariant Hermitian inner
   product and has compact matrix-image closure in `GL (Fin 1) ℂ`.
2. `scalingRepTwo` admits no invariant Hermitian inner product and has non-compact matrix-image
   closure in `GL (Fin 1) ℂ`.
3. On `Bundle.Trivial ℂ ℂ` with the canonical flat Hermitian connection, the constant unit section
   is horizontal with constant inner product `1`, whereas `z ↦ z` is not horizontal. -/
theorem flatHolomorphicConnection_witnesses :
    let b₁ : Module.Basis (Fin 1) ℂ ℂ := Module.Basis.singleton (Fin 1) ℂ
    let trivRep : Representation ℂ (Multiplicative ℤ) ℂ :=
      Representation.trivial ℂ (Multiplicative ℤ) ℂ
    let cov₀ := CovariantDerivative.trivial (I := 𝓘(ℝ, ℂ)) (M := ℂ) ℂ
    Nontrivial ℂ ∧ Nontrivial (Multiplicative ℤ) ∧
    (IsCompact (closure (Set.range (trivRep.toMatrixGL b₁))) ∧
      ∃ e : ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 1),
        ∀ (g : Multiplicative ℤ) (v w : ℂ),
          ⟪e (trivRep g v), e (trivRep g w)⟫_ℂ = ⟪e v, e w⟫_ℂ) ∧
    (¬ IsCompact (closure (Set.range (scalingRepTwo.toMatrixGL b₁))) ∧
      ∀ e : ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 1),
        ¬ ∀ (g : Multiplicative ℤ) (v w : ℂ),
          ⟪e (scalingRepTwo g v), e (scalingRepTwo g w)⟫_ℂ = ⟪e v, e w⟫_ℂ) ∧
    (cov₀.IsHermitianCompatible ∧
      (∃ σ : Π _ : ℂ, Bundle.Trivial ℂ ℂ 0,
        MDifferentiable 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
          (fun z ↦ TotalSpace.mk' ℂ (E := Bundle.Trivial ℂ ℂ) z (σ z)) ∧
        (∀ z v, cov₀ σ z v = 0) ∧ ∀ z₁ z₂, inner ℂ (σ z₁) (σ z₂) = 1) ∧
      ∃ τ : Π _ : ℂ, Bundle.Trivial ℂ ℂ 0,
        MDifferentiable 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
          (fun z ↦ TotalSpace.mk' ℂ (E := Bundle.Trivial ℂ ℂ) z (τ z)) ∧
        ∃ z v, cov₀ τ z v ≠ 0) := by
  intro b₁ trivRep cov₀
  have htriv_inner : ∃ e : ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 1),
      ∀ (g : Multiplicative ℤ) (v w : ℂ),
        ⟪e (trivRep g v), e (trivRep g w)⟫_ℂ = ⟪e v, e w⟫_ℂ :=
    ⟨b₁.equivFun.trans (WithLp.linearEquiv 2 ℂ (Fin 1 → ℂ)).symm, fun _ _ _ ↦ rfl⟩
  have htriv_comp : IsCompact (closure (Set.range (trivRep.toMatrixGL b₁))) :=
    (Representation.isCompact_closure_range_toMatrixGL_iff trivRep b₁).mpr htriv_inner
  have hno_inner : ∀ e : ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 1),
      ¬ ∀ (g : Multiplicative ℤ) (v w : ℂ),
        ⟪e (scalingRepTwo g v), e (scalingRepTwo g w)⟫_ℂ = ⟪e v, e w⟫_ℂ := by
    intro e h
    have h1 := h (Multiplicative.ofAdd (1 : ℤ)) 1 1
    have hact : e (scalingRepTwo (Multiplicative.ofAdd (1 : ℤ)) 1) = (2 : ℂ) • e 1 := by
      have : scalingRepTwo (Multiplicative.ofAdd (1 : ℤ)) 1 = (2 : ℂ) • (1 : ℂ) := by
        rw [scalingRepTwo_apply, toAdd_ofAdd, zpow_one, smul_eq_mul]
      rw [this, map_smul]
    rw [hact, inner_smul_left, inner_smul_right, _root_.map_ofNat] at h1
    have hzero : ⟪e 1, e 1⟫_ℂ = 0 := by
      have h3 : (3 : ℂ) * ⟪e 1, e 1⟫_ℂ = 0 := by linear_combination h1
      exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
    have he1 : e 1 = 0 := inner_self_eq_zero.mp hzero
    exact one_ne_zero (e.injective (he1.trans (map_zero e).symm))
  have hno_comp : ¬ IsCompact (closure (Set.range (scalingRepTwo.toMatrixGL b₁))) := by
    rw [Representation.isCompact_closure_range_toMatrixGL_iff]
    rintro ⟨e, he⟩
    exact hno_inner e he
  refine ⟨inferInstance, inferInstance, ⟨htriv_comp, htriv_inner⟩, ⟨hno_comp, hno_inner⟩,
    CovariantDerivative.isHermitianCompatible_trivial, ?_, ?_⟩
  · refine ⟨fun _ ↦ (1 : ℂ), fun z ↦ ?_, fun z v ↦ ?_, fun _ _ ↦ by simp⟩
    · simpa only [mdifferentiableAt_section, Trivial.fiberBundle_trivializationAt',
        Trivial.trivialization_apply] using mdifferentiableAt_const
    · simp [cov₀, CovariantDerivative.trivial_apply, mvfderiv_const]
  · let v₀ : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) := (1 : ℂ)
    refine ⟨id, fun z ↦ ?_, (0 : ℂ), v₀, ?_⟩
    · simpa only [mdifferentiableAt_section, Trivial.fiberBundle_trivializationAt',
        Trivial.trivialization_apply] using mdifferentiableAt_id (I := 𝓘(ℝ, ℂ))
    · have hmv : mvfderiv 𝓘(ℝ, ℂ) (id : ℂ → ℂ) (0 : ℂ) v₀ = (1 : ℂ) := by
        rw [TauCeti.mvfderiv_eq_fderiv_apply, fderiv_id]
        rfl
      rw [CovariantDerivative.trivial_apply, hmv]
      exact one_ne_zero

end TauCeti
