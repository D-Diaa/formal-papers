module

public import TauCeti.LinearAlgebra.IntegralLattice.Scaling
public import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular
public import TauCeti.LowDimTopology.Plumbing.NegativeDefinite

import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Integral Lattice Models, Boundary First Homology, and Unimodularity of Plumbings

For a finite plumbing graph `P : PlumbingGraph V`, the symmetric integer intersection matrix
`P.intersectionMatrix` equips `V → ℤ` with the intersection bilinear form `P.intersectionForm`.
This module bridges `TauCeti.PlumbingGraph` with `TauCeti.IntegralLattice`, defines the algebraic
boundary first homology module `P.BoundaryH1`, identifies it with the discriminant group of
`P.negatedIntegralLattice`, and establishes a seven-way characterization of unimodularity:

1. **Integral lattice models:** constructs `P.integralLattice` and `P.negatedIntegralLattice` on
   `V → ℚ` via `IntegralLattice.ofGramMatrix (Pi.basisFun ℚ V)`, identifies their Gram matrices,
   restricted integral forms, determinants, and discriminants, and proves exact equivalences for
   `P.IsNegativeDefinite` and `P.intersectionMatrix.det ≠ 0`.
2. **Boundary first homology, discriminant groups, and unimodularity:** defines
   `P.intersectionRange` and `P.BoundaryH1 = (V → ℤ) ⧸ P.intersectionRange`, builds explicit
   isomorphisms `P.BoundaryH1 ≃ₗ[ℤ] P.negatedIntegralLattice.DiscriminantGroup` and
   `P.BoundaryH1 ≃+ P.negatedIntegralLattice.DiscriminantGroup` when
   `P.intersectionMatrix.det ≠ 0`, proves `Nat.card P.BoundaryH1 = P.intersectionMatrix.det.natAbs`,
   and establishes a seven-way `List.TFAE` equivalence for `P.IsUnimodular`.

## Main declarations

* `TauCeti.PlumbingGraph.integralLattice`, `TauCeti.PlumbingGraph.negatedIntegralLattice`,
  `TauCeti.PlumbingGraph.integralLatticeBasis`, `TauCeti.PlumbingGraph.negatedIntegralLatticeBasis`,
  `TauCeti.PlumbingGraph.integralLatticeEquiv`, `TauCeti.PlumbingGraph.negatedIntegralLatticeEquiv`.
* `TauCeti.PlumbingGraph.isNegativeDefinite_iff_isPosDef_negatedIntegralLattice`,
  `TauCeti.PlumbingGraph.isNegativeDefinite_iff_isNegDef_integralLattice`,
  `TauCeti.PlumbingGraph.det_intersectionMatrix_ne_zero_iff_nondegenerate_negatedIntegralLattice`.
* `TauCeti.PlumbingGraph.intersectionRange`, `TauCeti.PlumbingGraph.BoundaryH1`,
  `TauCeti.PlumbingGraph.mkBoundaryH1`.
* `TauCeti.PlumbingGraph.boundaryH1LinearEquivDiscriminantGroup`,
  `TauCeti.PlumbingGraph.boundaryH1AddEquivDiscriminantGroup`,
  `TauCeti.PlumbingGraph.IsNegativeDefinite.boundaryH1AddEquivDiscriminantGroup`,
  `TauCeti.PlumbingGraph.natCard_boundaryH1_of_det_ne_zero`,
  `TauCeti.PlumbingGraph.IsNegativeDefinite.natCard_boundaryH1`.
* `TauCeti.PlumbingGraph.IsUnimodular`, `TauCeti.PlumbingGraph.isUnimodular_tfae`.
-/

open scoped Matrix

public section

namespace TauCeti

namespace PlumbingGraph

/-! ### 1. Integral Lattice Models of a Plumbing Graph -/

section IntegralLatticeModels

variable {V : Type*} [DecidableEq V] [Fintype V] (P : PlumbingGraph V)

/-- The standard-coordinate integral lattice on `V → ℚ` whose Gram matrix in the standard basis
`Pi.basisFun ℚ V` is the plumbing intersection matrix `P.intersectionMatrix`. -/
noncomputable def integralLattice : IntegralLattice (V → ℚ) :=
  IntegralLattice.ofGramMatrix (Pi.basisFun ℚ V) P.intersectionMatrix P.intersectionMatrix_isSymm

/-- The standard-coordinate integral lattice on `V → ℚ` whose Gram matrix in the standard basis
`Pi.basisFun ℚ V` is `-P.intersectionMatrix`. When `P` is negative definite, this is a
positive-definite integral lattice whose discriminant group computes `P.BoundaryH1`. -/
noncomputable def negatedIntegralLattice : IntegralLattice (V → ℚ) :=
  IntegralLattice.ofGramMatrix (Pi.basisFun ℚ V) (-P.intersectionMatrix)
    P.intersectionMatrix_isSymm.neg

/-- Defining formula for `P.integralLattice` via `IntegralLattice.ofGramMatrix`. -/
theorem integralLattice_def :
    P.integralLattice =
      IntegralLattice.ofGramMatrix (Pi.basisFun ℚ V) P.intersectionMatrix
        P.intersectionMatrix_isSymm :=
  (rfl)

/-- Defining formula for `P.negatedIntegralLattice` via `IntegralLattice.ofGramMatrix`. -/
theorem negatedIntegralLattice_def :
    P.negatedIntegralLattice =
      IntegralLattice.ofGramMatrix (Pi.basisFun ℚ V) (-P.intersectionMatrix)
        P.intersectionMatrix_isSymm.neg :=
  (rfl)

/-- Negating the form of `P.integralLattice` produces `P.negatedIntegralLattice`. -/
@[simp]
theorem neg_integralLattice : -P.integralLattice = P.negatedIntegralLattice := by
  rw [integralLattice_def, negatedIntegralLattice_def, IntegralLattice.neg_ofGramMatrix]

/-- Negating the form of `P.negatedIntegralLattice` recovers `P.integralLattice`. -/
@[simp]
theorem neg_negatedIntegralLattice : -P.negatedIntegralLattice = P.integralLattice := by
  rw [← neg_integralLattice, neg_neg]

/-- The canonical `ℤ`-basis of `P.integralLattice` induced by `Pi.basisFun ℚ V`. -/
noncomputable def integralLatticeBasis : Module.Basis V ℤ P.integralLattice :=
  IntegralLattice.ofGramMatrix.basis (Pi.basisFun ℚ V) P.intersectionMatrix
    P.intersectionMatrix_isSymm

/-- The canonical `ℤ`-basis of `P.negatedIntegralLattice` induced by `Pi.basisFun ℚ V`. -/
noncomputable def negatedIntegralLatticeBasis : Module.Basis V ℤ P.negatedIntegralLattice :=
  IntegralLattice.ofGramMatrix.basis (Pi.basisFun ℚ V) (-P.intersectionMatrix)
    P.intersectionMatrix_isSymm.neg

/-- The `ℤ`-linear equivalence identifying integer sphere-coordinate vectors `V → ℤ` with the
carrier of `P.integralLattice`. -/
noncomputable def integralLatticeEquiv : (V → ℤ) ≃ₗ[ℤ] P.integralLattice :=
  IntegralLattice.ofGramMatrixBasisFunEquiv P.intersectionMatrix P.intersectionMatrix_isSymm

/-- The `ℤ`-linear equivalence identifying integer sphere-coordinate vectors `V → ℤ` with the
carrier of `P.negatedIntegralLattice`. -/
noncomputable def negatedIntegralLatticeEquiv : (V → ℤ) ≃ₗ[ℤ] P.negatedIntegralLattice :=
  IntegralLattice.ofGramMatrixBasisFunEquiv (-P.intersectionMatrix)
    P.intersectionMatrix_isSymm.neg

/-- Coercion of a canonical basis vector of `P.integralLattice` to `V → ℚ` is the standard basis
vector `Pi.basisFun ℚ V v`. -/
@[simp, grind =]
theorem coe_integralLatticeBasis (v : V) :
    (P.integralLatticeBasis v : V → ℚ) = Pi.basisFun ℚ V v :=
  IntegralLattice.ofGramMatrix.coe_basis _ _ _ v

/-- Coercion of a canonical basis vector of `P.negatedIntegralLattice` to `V → ℚ` is the standard
basis vector `Pi.basisFun ℚ V v`. -/
@[simp, grind =]
theorem coe_negatedIntegralLatticeBasis (v : V) :
    (P.negatedIntegralLatticeBasis v : V → ℚ) = Pi.basisFun ℚ V v :=
  IntegralLattice.ofGramMatrix.coe_basis _ _ _ v

/-- Coercing `P.integralLatticeEquiv x` to `V → ℚ` casts each integer coordinate to `ℚ`. -/
@[simp, grind =]
theorem coe_integralLatticeEquiv_apply (x : V → ℤ) :
    (P.integralLatticeEquiv x : V → ℚ) = fun v ↦ (x v : ℚ) :=
  IntegralLattice.coe_ofGramMatrixBasisFunEquiv_apply _ _ x

/-- Coercing `P.negatedIntegralLatticeEquiv x` to `V → ℚ` casts each integer coordinate to `ℚ`. -/
@[simp, grind =]
theorem coe_negatedIntegralLatticeEquiv_apply (x : V → ℤ) :
    (P.negatedIntegralLatticeEquiv x : V → ℚ) = fun v ↦ (x v : ℚ) :=
  IntegralLattice.coe_ofGramMatrixBasisFunEquiv_apply _ _ x

/-- The inverse coordinate equivalence `P.integralLatticeEquiv.symm` sends the canonical basis
vector `P.integralLatticeBasis v` to the standard unit vector `Pi.single v 1`. -/
@[simp]
theorem integralLatticeEquiv_symm_basis (v : V) :
    P.integralLatticeEquiv.symm (P.integralLatticeBasis v) = Pi.single v 1 := by
  ext w
  have h := congrFun (P.coe_integralLatticeEquiv_apply
    (P.integralLatticeEquiv.symm (P.integralLatticeBasis v))) w
  rw [LinearEquiv.apply_symm_apply, coe_integralLatticeBasis, Pi.basisFun_apply] at h
  rcases eq_or_ne w v with rfl | hw
  · simp only [Pi.single_eq_same] at h ⊢
    exact_mod_cast h.symm
  · simp only [Pi.single_eq_of_ne hw] at h ⊢
    exact_mod_cast h.symm

/-- The inverse coordinate equivalence `P.negatedIntegralLatticeEquiv.symm` sends the canonical
basis vector `P.negatedIntegralLatticeBasis v` to the standard unit vector `Pi.single v 1`. -/
@[simp]
theorem negatedIntegralLatticeEquiv_symm_basis (v : V) :
    P.negatedIntegralLatticeEquiv.symm (P.negatedIntegralLatticeBasis v) = Pi.single v 1 := by
  ext w
  have h := congrFun (P.coe_negatedIntegralLatticeEquiv_apply
    (P.negatedIntegralLatticeEquiv.symm (P.negatedIntegralLatticeBasis v))) w
  rw [LinearEquiv.apply_symm_apply, coe_negatedIntegralLatticeBasis, Pi.basisFun_apply] at h
  rcases eq_or_ne w v with rfl | hw
  · simp only [Pi.single_eq_same] at h ⊢
    exact_mod_cast h.symm
  · simp only [Pi.single_eq_of_ne hw] at h ⊢
    exact_mod_cast h.symm

/-- The Gram matrix of `P.integralLattice` in its canonical basis is `P.intersectionMatrix`. -/
@[simp, grind =]
theorem gramMatrix_integralLatticeBasis :
    P.integralLattice.gramMatrix P.integralLatticeBasis = P.intersectionMatrix :=
  IntegralLattice.gramMatrix_ofGramMatrix _ _ _

/-- The Gram matrix of `P.negatedIntegralLattice` in its canonical basis is
`-P.intersectionMatrix`. -/
@[simp, grind =]
theorem gramMatrix_negatedIntegralLatticeBasis :
    P.negatedIntegralLattice.gramMatrix P.negatedIntegralLatticeBasis = -P.intersectionMatrix :=
  IntegralLattice.gramMatrix_ofGramMatrix _ _ _

/-- On canonical basis elements, `P.integralLattice.integralForm` evaluates to entries of
`P.intersectionMatrix`. -/
@[simp, grind =]
theorem integralForm_integralLatticeBasis (u v : V) :
    P.integralLattice.integralForm (P.integralLatticeBasis u) (P.integralLatticeBasis v) =
      P.intersectionMatrix u v := by
  rw [← P.integralLattice.gramMatrix_apply, gramMatrix_integralLatticeBasis]

/-- On canonical basis elements, `P.negatedIntegralLattice.integralForm` evaluates to negated
entries of `P.intersectionMatrix`. -/
@[simp, grind =]
theorem integralForm_negatedIntegralLatticeBasis (u v : V) :
    P.negatedIntegralLattice.integralForm (P.negatedIntegralLatticeBasis u)
        (P.negatedIntegralLatticeBasis v) = -P.intersectionMatrix u v := by
  rw [← P.negatedIntegralLattice.gramMatrix_apply, gramMatrix_negatedIntegralLatticeBasis,
    Matrix.neg_apply]

/-- The ambient rational form of `P.integralLattice` on integer coordinate vectors agrees with
`P.intersectionForm`. -/
@[simp]
theorem form_integralLattice_intCast (x y : V → ℤ) :
    P.integralLattice.form (fun v ↦ (x v : ℚ)) (fun v ↦ (y v : ℚ)) =
      (P.intersectionForm x y : ℚ) := by
  rw [integralLattice_def, IntegralLattice.form_ofGramMatrix_basisFun_intCast]
  apply congrArg (Int.cast (R := ℚ))
  rw [P.intersectionForm_apply]
  simp only [Matrix.vecMul, dotProduct]
  simp_rw [Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- The ambient rational form of `P.negatedIntegralLattice` on integer coordinate vectors agrees
with `-P.intersectionForm`. -/
@[simp]
theorem form_negatedIntegralLattice_intCast (x y : V → ℤ) :
    P.negatedIntegralLattice.form (fun v ↦ (x v : ℚ)) (fun v ↦ (y v : ℚ)) =
      -(P.intersectionForm x y : ℚ) := by
  rw [← P.neg_integralLattice, IntegralLattice.neg_form, LinearMap.neg_apply, LinearMap.neg_apply,
    P.form_integralLattice_intCast]

/-- Under `P.integralLatticeEquiv`, the restricted integral bilinear form on `P.integralLattice`
is `P.intersectionForm`. -/
@[simp, grind =]
theorem integralForm_integralLatticeEquiv (x y : V → ℤ) :
    P.integralLattice.integralForm (P.integralLatticeEquiv x) (P.integralLatticeEquiv y) =
      P.intersectionForm x y := by
  apply Int.cast_injective (α := ℚ)
  rw [P.integralLattice.integralForm_cast, coe_integralLatticeEquiv_apply,
    coe_integralLatticeEquiv_apply, P.form_integralLattice_intCast]

/-- Under `P.negatedIntegralLatticeEquiv`, the restricted integral bilinear form on
`P.negatedIntegralLattice` is `-P.intersectionForm`. -/
@[simp, grind =]
theorem integralForm_negatedIntegralLatticeEquiv (x y : V → ℤ) :
    P.negatedIntegralLattice.integralForm (P.negatedIntegralLatticeEquiv x)
        (P.negatedIntegralLatticeEquiv y) = -P.intersectionForm x y := by
  apply Int.cast_injective (α := ℚ)
  rw [P.negatedIntegralLattice.integralForm_cast, coe_negatedIntegralLatticeEquiv_apply,
    coe_negatedIntegralLatticeEquiv_apply, P.form_negatedIntegralLattice_intCast, Int.cast_neg]

/-- The signed determinant of `P.integralLattice` equals `P.intersectionMatrix.det`. -/
@[simp, grind =]
theorem determinant_integralLattice :
    P.integralLattice.determinant = P.intersectionMatrix.det := by
  rw [integralLattice_def, IntegralLattice.determinant_ofGramMatrix]

/-- The signed determinant of `P.negatedIntegralLattice` equals `(-P.intersectionMatrix).det`. -/
@[simp, grind =]
theorem determinant_negatedIntegralLattice :
    P.negatedIntegralLattice.determinant = (-P.intersectionMatrix).det := by
  rw [negatedIntegralLattice_def, IntegralLattice.determinant_ofGramMatrix]

/-- The discriminant of `P.integralLattice` is `P.intersectionMatrix.det.natAbs`. -/
@[simp, grind =]
theorem discriminant_integralLattice :
    P.integralLattice.discriminant = P.intersectionMatrix.det.natAbs := by
  rw [integralLattice_def, IntegralLattice.discriminant_ofGramMatrix]

/-- The discriminant of `P.negatedIntegralLattice` is `P.intersectionMatrix.det.natAbs`. -/
@[simp, grind =]
theorem discriminant_negatedIntegralLattice :
    P.negatedIntegralLattice.discriminant = P.intersectionMatrix.det.natAbs := by
  rw [← P.neg_integralLattice, IntegralLattice.discriminant_neg, P.discriminant_integralLattice]

/-- A finite plumbing graph is negative definite if and only if its negated integral lattice is
positive definite. -/
theorem isNegativeDefinite_iff_isPosDef_negatedIntegralLattice :
    P.IsNegativeDefinite ↔ P.negatedIntegralLattice.IsPosDef := by
  rw [P.isNegativeDefinite_iff, negatedIntegralLattice_def,
    IntegralLattice.isPosDef_ofGramMatrix_iff, TauCeti.Matrix.posDef_map_intCast_iff]

/-- A finite plumbing graph is negative definite if and only if its intersection integral lattice
is negative definite. -/
theorem isNegativeDefinite_iff_isNegDef_integralLattice :
    P.IsNegativeDefinite ↔ P.integralLattice.IsNegDef := by
  rw [P.isNegativeDefinite_iff_isPosDef_negatedIntegralLattice, ← P.neg_integralLattice,
    IntegralLattice.isPosDef_neg_iff]

/-- The intersection matrix of `P` is nonsingular over `ℚ` if and only if the ambient bilinear
form of `P.negatedIntegralLattice` is nondegenerate. -/
theorem det_intersectionMatrix_ne_zero_iff_nondegenerate_negatedIntegralLattice :
    P.intersectionMatrix.det ≠ 0 ↔ P.negatedIntegralLattice.form.Nondegenerate := by
  rw [← P.negatedIntegralLattice.discriminant_pos_iff, P.discriminant_negatedIntegralLattice,
    Int.natAbs_pos]

/-- The intersection matrix of `P` is nonsingular over `ℚ` if and only if the ambient bilinear
form of `P.integralLattice` is nondegenerate. -/
theorem det_intersectionMatrix_ne_zero_iff_nondegenerate_integralLattice :
    P.intersectionMatrix.det ≠ 0 ↔ P.integralLattice.form.Nondegenerate := by
  rw [← P.integralLattice.determinant_ne_zero_iff, P.determinant_integralLattice]

/-- When `P.intersectionMatrix.det ≠ 0`, `P.negatedIntegralLattice` satisfies
`IntegralLattice.IsNondegenerate`. -/
theorem isNondegenerate_negatedIntegralLattice_of_det_ne_zero
    (hdet : P.intersectionMatrix.det ≠ 0) :
    P.negatedIntegralLattice.IsNondegenerate :=
  ⟨P.det_intersectionMatrix_ne_zero_iff_nondegenerate_negatedIntegralLattice.mp hdet⟩

/-- For a negative-definite plumbing `P`, `P.negatedIntegralLattice` is nondegenerate. -/
theorem IsNegativeDefinite.isNondegenerate_negatedIntegralLattice {P : PlumbingGraph V}
    (hP : P.IsNegativeDefinite) :
    P.negatedIntegralLattice.IsNondegenerate :=
  P.isNondegenerate_negatedIntegralLattice_of_det_ne_zero hP.det_intersectionMatrix_ne_zero

end IntegralLatticeModels

/-! ### 2. Boundary First Homology $H_1(P)$, Discriminant Group Bridge, and Unimodularity -/

section BoundaryH1AndUnimodularity

variable {V : Type*} [DecidableEq V] [Fintype V] (P : PlumbingGraph V)

/-- The image of the plumbing intersection matrix `P.intersectionMatrix.mulVecLin` inside
`V → ℤ`. -/
def intersectionRange : Submodule ℤ (V → ℤ) :=
  LinearMap.range P.intersectionMatrix.mulVecLin

/-- Defining formula for `P.intersectionRange` as the range of `P.intersectionMatrix.mulVecLin`. -/
theorem intersectionRange_def :
    P.intersectionRange = LinearMap.range P.intersectionMatrix.mulVecLin :=
  (rfl)

/-- A vector `y : V → ℤ` belongs to `P.intersectionRange` iff `y = P.intersectionMatrix *ᵥ x` for
some `x : V → ℤ`. -/
@[simp, grind =]
theorem mem_intersectionRange_iff {y : V → ℤ} :
    y ∈ P.intersectionRange ↔ ∃ x : V → ℤ, P.intersectionMatrix *ᵥ x = y :=
  Iff.rfl

/-- The algebraic boundary first homology module `(V → ℤ) ⧸ P.intersectionRange`, namely the
cokernel of `P.intersectionMatrix.mulVecLin`. -/
abbrev BoundaryH1 : Type _ :=
  (V → ℤ) ⧸ P.intersectionRange

/-- The canonical `ℤ`-linear quotient projection `(V → ℤ) →ₗ[ℤ] P.BoundaryH1`. -/
def mkBoundaryH1 : (V → ℤ) →ₗ[ℤ] P.BoundaryH1 :=
  P.intersectionRange.mkQ

/-- Defining formula for `P.mkBoundaryH1` as the quotient map `P.intersectionRange.mkQ`. -/
theorem mkBoundaryH1_def : P.mkBoundaryH1 = P.intersectionRange.mkQ :=
  (rfl)

/-- Two vectors have the same image under `P.mkBoundaryH1` iff their difference lies in
`P.intersectionRange`. -/
@[simp, grind =]
theorem mkBoundaryH1_eq_iff {x y : V → ℤ} :
    P.mkBoundaryH1 x = P.mkBoundaryH1 y ↔ x - y ∈ P.intersectionRange := by
  rw [mkBoundaryH1_def, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]

/-- A vector maps to `0` under `P.mkBoundaryH1` iff it belongs to `P.intersectionRange`. -/
@[simp, grind =]
theorem mkBoundaryH1_eq_zero_iff {x : V → ℤ} :
    P.mkBoundaryH1 x = 0 ↔ x ∈ P.intersectionRange := by
  rw [mkBoundaryH1_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- The quotient map `P.mkBoundaryH1` onto `P.BoundaryH1` is surjective. -/
theorem mkBoundaryH1_surjective : Function.Surjective P.mkBoundaryH1 :=
  Submodule.mkQ_surjective P.intersectionRange

/-- Every vector in the image of `P.intersectionMatrix` vanishes under `P.mkBoundaryH1`. -/
@[simp]
theorem mkBoundaryH1_mulVec (x : V → ℤ) :
    P.mkBoundaryH1 (P.intersectionMatrix *ᵥ x) = 0 :=
  P.mkBoundaryH1_eq_zero_iff.mpr ⟨x, rfl⟩

private theorem equivFun_dualCarrierBasis_coe_carrierInDualBasis
    (hdet : P.intersectionMatrix.det ≠ 0) (c : P.negatedIntegralLattice.carrierInDual) :
    let _ : P.negatedIntegralLattice.IsNondegenerate :=
      P.isNondegenerate_negatedIntegralLattice_of_det_ne_zero hdet
    (P.negatedIntegralLattice.dualCarrierBasis P.negatedIntegralLatticeBasis).equivFun
        (c : P.negatedIntegralLattice.dualCarrier) =
      (-P.intersectionMatrix) *ᵥ
        (P.negatedIntegralLattice.carrierInDualBasis P.negatedIntegralLatticeBasis).equivFun c := by
  let _ : P.negatedIntegralLattice.IsNondegenerate :=
    P.isNondegenerate_negatedIntegralLattice_of_det_ne_zero hdet
  have hmat :
      LinearMap.toMatrix
          (P.negatedIntegralLattice.carrierInDualBasis P.negatedIntegralLatticeBasis)
          (P.negatedIntegralLattice.dualCarrierBasis P.negatedIntegralLatticeBasis)
          P.negatedIntegralLattice.carrierInDual.subtype =
        -P.intersectionMatrix := by
    rw [LinearMap.toMatrix_eq_basisToMatrix, Submodule.coe_subtype,
      P.negatedIntegralLattice.dualCarrierBasis_toMatrix_carrierInDualBasis
        P.negatedIntegralLatticeBasis,
      P.gramMatrix_negatedIntegralLatticeBasis]
  have hmv := LinearMap.toMatrix_mulVec_repr
    (P.negatedIntegralLattice.carrierInDualBasis P.negatedIntegralLatticeBasis)
    (P.negatedIntegralLattice.dualCarrierBasis P.negatedIntegralLatticeBasis)
    P.negatedIntegralLattice.carrierInDual.subtype c
  rw [hmat] at hmv
  exact hmv.symm

private theorem map_intersectionRange_dualCarrierBasis (hdet : P.intersectionMatrix.det ≠ 0) :
    let _ : P.negatedIntegralLattice.IsNondegenerate :=
      P.isNondegenerate_negatedIntegralLattice_of_det_ne_zero hdet
    P.intersectionRange.map
      (P.negatedIntegralLattice.dualCarrierBasis
        P.negatedIntegralLatticeBasis).equivFun.symm.toLinearMap =
      P.negatedIntegralLattice.carrierInDual := by
  let _ : P.negatedIntegralLattice.IsNondegenerate :=
    P.isNondegenerate_negatedIntegralLattice_of_det_ne_zero hdet
  ext z
  rw [Submodule.mem_map_equiv]
  simp only [LinearEquiv.symm_symm, P.mem_intersectionRange_iff]
  constructor
  · rintro ⟨x, hx⟩
    let c : P.negatedIntegralLattice.carrierInDual :=
      (P.negatedIntegralLattice.carrierInDualBasis P.negatedIntegralLatticeBasis).equivFun.symm (-x)
    have hc : z = (c : P.negatedIntegralLattice.dualCarrier) := by
      apply (P.negatedIntegralLattice.dualCarrierBasis
        P.negatedIntegralLatticeBasis).equivFun.injective
      rw [P.equivFun_dualCarrierBasis_coe_carrierInDualBasis hdet c]
      simp only [c, LinearEquiv.apply_symm_apply, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]
      exact hx.symm
    rw [hc]
    exact c.property
  · intro hz
    refine ⟨-(P.negatedIntegralLattice.carrierInDualBasis P.negatedIntegralLatticeBasis).equivFun
      ⟨z, hz⟩, ?_⟩
    have hc := P.equivFun_dualCarrierBasis_coe_carrierInDualBasis hdet ⟨z, hz⟩
    simp only [Matrix.neg_mulVec] at hc
    rw [Matrix.mulVec_neg, ← hc]

/-- When `P.intersectionMatrix.det ≠ 0`, expanding dual vectors in the dual basis of
`P.negatedIntegralLatticeBasis` identifies `P.BoundaryH1` `ℤ`-linearly with the discriminant group
`P.negatedIntegralLattice.DiscriminantGroup`. -/
noncomputable def boundaryH1LinearEquivDiscriminantGroup (hdet : P.intersectionMatrix.det ≠ 0) :
    P.BoundaryH1 ≃ₗ[ℤ] P.negatedIntegralLattice.DiscriminantGroup :=
  let _ : P.negatedIntegralLattice.IsNondegenerate :=
    P.isNondegenerate_negatedIntegralLattice_of_det_ne_zero hdet
  Submodule.Quotient.equiv P.intersectionRange P.negatedIntegralLattice.carrierInDual
    (P.negatedIntegralLattice.dualCarrierBasis P.negatedIntegralLatticeBasis).equivFun.symm
    (P.map_intersectionRange_dualCarrierBasis hdet)

/-- Explicit additive isomorphism `P.BoundaryH1 ≃+ P.negatedIntegralLattice.DiscriminantGroup`
for any plumbing graph with `P.intersectionMatrix.det ≠ 0`. -/
noncomputable def boundaryH1AddEquivDiscriminantGroup (hdet : P.intersectionMatrix.det ≠ 0) :
    P.BoundaryH1 ≃+ P.negatedIntegralLattice.DiscriminantGroup :=
  (P.boundaryH1LinearEquivDiscriminantGroup hdet).toAddEquiv

/-- Defining formula for `P.boundaryH1AddEquivDiscriminantGroup` as the underlying additive
equivalence of `P.boundaryH1LinearEquivDiscriminantGroup`. -/
theorem boundaryH1AddEquivDiscriminantGroup_def (hdet : P.intersectionMatrix.det ≠ 0) :
    P.boundaryH1AddEquivDiscriminantGroup hdet =
      (P.boundaryH1LinearEquivDiscriminantGroup hdet).toAddEquiv :=
  (rfl)

/-- Action of `P.boundaryH1LinearEquivDiscriminantGroup hdet` on a coset `P.mkBoundaryH1 x`. -/
@[simp]
theorem boundaryH1LinearEquivDiscriminantGroup_mkBoundaryH1 (hdet : P.intersectionMatrix.det ≠ 0)
    (x : V → ℤ) :
    let _ : P.negatedIntegralLattice.IsNondegenerate :=
      P.isNondegenerate_negatedIntegralLattice_of_det_ne_zero hdet
    P.boundaryH1LinearEquivDiscriminantGroup hdet (P.mkBoundaryH1 x) =
      Submodule.Quotient.mk
        ((P.negatedIntegralLattice.dualCarrierBasis
          P.negatedIntegralLatticeBasis).equivFun.symm x) := by
  let _ : P.negatedIntegralLattice.IsNondegenerate :=
    P.isNondegenerate_negatedIntegralLattice_of_det_ne_zero hdet
  change Submodule.Quotient.equiv P.intersectionRange P.negatedIntegralLattice.carrierInDual
    (P.negatedIntegralLattice.dualCarrierBasis P.negatedIntegralLatticeBasis).equivFun.symm
    (P.map_intersectionRange_dualCarrierBasis hdet) (Submodule.Quotient.mk x) = _
  rw [Submodule.Quotient.equiv_apply]
  rfl

/-- Action of `P.boundaryH1AddEquivDiscriminantGroup hdet` on a coset `P.mkBoundaryH1 x`. -/
@[simp]
theorem boundaryH1AddEquivDiscriminantGroup_mkBoundaryH1 (hdet : P.intersectionMatrix.det ≠ 0)
    (x : V → ℤ) :
    let _ : P.negatedIntegralLattice.IsNondegenerate :=
      P.isNondegenerate_negatedIntegralLattice_of_det_ne_zero hdet
    P.boundaryH1AddEquivDiscriminantGroup hdet (P.mkBoundaryH1 x) =
      Submodule.Quotient.mk
        ((P.negatedIntegralLattice.dualCarrierBasis
          P.negatedIntegralLatticeBasis).equivFun.symm x) :=
  P.boundaryH1LinearEquivDiscriminantGroup_mkBoundaryH1 hdet x

/-- Action of `(P.boundaryH1LinearEquivDiscriminantGroup hdet).symm` on a discriminant class
`Submodule.Quotient.mk z`. -/
@[simp]
theorem boundaryH1LinearEquivDiscriminantGroup_symm_mk (hdet : P.intersectionMatrix.det ≠ 0)
    (z : P.negatedIntegralLattice.dualCarrier) :
    let _ : P.negatedIntegralLattice.IsNondegenerate :=
      P.isNondegenerate_negatedIntegralLattice_of_det_ne_zero hdet
    (P.boundaryH1LinearEquivDiscriminantGroup hdet).symm (Submodule.Quotient.mk z) =
      P.mkBoundaryH1
        ((P.negatedIntegralLattice.dualCarrierBasis P.negatedIntegralLatticeBasis).equivFun z) := by
  let _ : P.negatedIntegralLattice.IsNondegenerate :=
    P.isNondegenerate_negatedIntegralLattice_of_det_ne_zero hdet
  apply (P.boundaryH1LinearEquivDiscriminantGroup hdet).injective
  rw [LinearEquiv.apply_symm_apply, boundaryH1LinearEquivDiscriminantGroup_mkBoundaryH1,
    LinearEquiv.symm_apply_apply]

/-- Action of `(P.boundaryH1AddEquivDiscriminantGroup hdet).symm` on a discriminant class
`Submodule.Quotient.mk z`. -/
@[simp]
theorem boundaryH1AddEquivDiscriminantGroup_symm_mk (hdet : P.intersectionMatrix.det ≠ 0)
    (z : P.negatedIntegralLattice.dualCarrier) :
    let _ : P.negatedIntegralLattice.IsNondegenerate :=
      P.isNondegenerate_negatedIntegralLattice_of_det_ne_zero hdet
    (P.boundaryH1AddEquivDiscriminantGroup hdet).symm (Submodule.Quotient.mk z) =
      P.mkBoundaryH1
        ((P.negatedIntegralLattice.dualCarrierBasis P.negatedIntegralLatticeBasis).equivFun z) :=
  P.boundaryH1LinearEquivDiscriminantGroup_symm_mk hdet z

/-- For a negative-definite plumbing `P`, `P.BoundaryH1` is canonically additively isomorphic to
the discriminant group of the positive-definite lattice `P.negatedIntegralLattice`. -/
noncomputable def IsNegativeDefinite.boundaryH1AddEquivDiscriminantGroup {P : PlumbingGraph V}
    (hP : P.IsNegativeDefinite) :
    P.BoundaryH1 ≃+ P.negatedIntegralLattice.DiscriminantGroup :=
  P.boundaryH1AddEquivDiscriminantGroup hP.det_intersectionMatrix_ne_zero

/-- Whenever `P.intersectionMatrix.det ≠ 0`, `P.BoundaryH1` is finite. -/
theorem finite_boundaryH1_of_det_ne_zero (hdet : P.intersectionMatrix.det ≠ 0) :
    Finite P.BoundaryH1 := by
  let _ : P.negatedIntegralLattice.IsNondegenerate :=
    P.isNondegenerate_negatedIntegralLattice_of_det_ne_zero hdet
  exact Finite.of_equiv P.negatedIntegralLattice.DiscriminantGroup
    (P.boundaryH1AddEquivDiscriminantGroup hdet).toEquiv.symm

/-- For a negative-definite plumbing `P`, `P.BoundaryH1` is finite. -/
theorem IsNegativeDefinite.finite_boundaryH1 {P : PlumbingGraph V} (hP : P.IsNegativeDefinite) :
    Finite P.BoundaryH1 :=
  P.finite_boundaryH1_of_det_ne_zero hP.det_intersectionMatrix_ne_zero

/-- When `P.intersectionMatrix.det ≠ 0`, the order of `P.BoundaryH1` equals
`P.intersectionMatrix.det.natAbs`. -/
theorem natCard_boundaryH1_of_det_ne_zero (hdet : P.intersectionMatrix.det ≠ 0) :
    Nat.card P.BoundaryH1 = P.intersectionMatrix.det.natAbs := by
  rw [Nat.card_congr (P.boundaryH1AddEquivDiscriminantGroup hdet).toEquiv,
    P.negatedIntegralLattice.natCard_discriminantGroup, P.discriminant_negatedIntegralLattice]

/-- For a negative-definite plumbing `P`, `Nat.card P.BoundaryH1 = P.intersectionMatrix.det.natAbs`.
-/
theorem IsNegativeDefinite.natCard_boundaryH1 {P : PlumbingGraph V} (hP : P.IsNegativeDefinite) :
    Nat.card P.BoundaryH1 = P.intersectionMatrix.det.natAbs :=
  P.natCard_boundaryH1_of_det_ne_zero hP.det_intersectionMatrix_ne_zero

/-- A plumbing graph `P` is **unimodular** when `P.intersectionMatrix.det` is a unit in `ℤ`
(equivalently `±1`). -/
def IsUnimodular : Prop :=
  IsUnit P.intersectionMatrix.det

/-- Unfolding characterization of `P.IsUnimodular` as `IsUnit P.intersectionMatrix.det`. -/
@[simp, grind =]
theorem isUnimodular_iff : P.IsUnimodular ↔ IsUnit P.intersectionMatrix.det :=
  Iff.rfl

/-- A unimodular plumbing graph has nonzero intersection determinant. -/
theorem IsUnimodular.det_intersectionMatrix_ne_zero {P : PlumbingGraph V} (hP : P.IsUnimodular) :
    P.intersectionMatrix.det ≠ 0 :=
  hP.ne_zero

/-- `P` is unimodular if and only if `P.intersectionMatrix.det.natAbs = 1`. -/
theorem isUnimodular_iff_natAbs_det_eq_one :
    P.IsUnimodular ↔ P.intersectionMatrix.det.natAbs = 1 :=
  Int.isUnit_iff_natAbs_eq

/-- `P` is unimodular if and only if `P.intersectionMatrix.mulVecLin` is bijective on `V → ℤ`. -/
theorem isUnimodular_iff_bijective_mulVecLin :
    P.IsUnimodular ↔ Function.Bijective P.intersectionMatrix.mulVecLin := by
  rw [isUnimodular_iff, ← Matrix.isUnit_iff_isUnit_det]
  have hcoe : (P.intersectionMatrix.mulVecLin : (V → ℤ) → (V → ℤ)) = P.intersectionMatrix.mulVec :=
    funext (Matrix.mulVecLin_apply P.intersectionMatrix)
  rw [hcoe]
  exact ⟨fun h ↦ ⟨Matrix.mulVec_injective_of_isUnit h,
    Matrix.mulVec_surjective_iff_isUnit.mpr h⟩,
    fun h ↦ Matrix.mulVec_surjective_iff_isUnit.mp h.2⟩

/-- `P` is unimodular if and only if `P.intersectionRange = ⊤`. -/
theorem isUnimodular_iff_intersectionRange_eq_top :
    P.IsUnimodular ↔ P.intersectionRange = ⊤ := by
  rw [isUnimodular_iff, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_surjective_iff_isUnit, intersectionRange_def, LinearMap.range_eq_top]
  have hcoe : (P.intersectionMatrix.mulVecLin : (V → ℤ) → (V → ℤ)) = P.intersectionMatrix.mulVec :=
    funext (Matrix.mulVecLin_apply P.intersectionMatrix)
  rw [hcoe]

/-- `P` is unimodular if and only if `P.BoundaryH1` is a subsingleton. -/
theorem isUnimodular_iff_subsingleton_boundaryH1 :
    P.IsUnimodular ↔ Subsingleton P.BoundaryH1 := by
  rw [P.isUnimodular_iff_intersectionRange_eq_top, Submodule.Quotient.subsingleton_iff]

/-- `P` is unimodular if and only if `Nat.card P.BoundaryH1 = 1`. -/
theorem isUnimodular_iff_natCard_boundaryH1_eq_one :
    P.IsUnimodular ↔ Nat.card P.BoundaryH1 = 1 := by
  rw [P.isUnimodular_iff_subsingleton_boundaryH1, Nat.card_eq_one_iff_unique]
  exact ⟨fun h ↦ ⟨h, ⟨0⟩⟩, fun h ↦ h.1⟩

/-- `P` is unimodular if and only if `P.negatedIntegralLattice` is unimodular. -/
theorem isUnimodular_iff_isUnimodular_negatedIntegralLattice :
    P.IsUnimodular ↔ P.negatedIntegralLattice.IsUnimodular := by
  rw [P.isUnimodular_iff_natAbs_det_eq_one,
    P.negatedIntegralLattice.isUnimodular_iff_discriminant_eq_one,
    P.discriminant_negatedIntegralLattice]

/-- `P` is unimodular if and only if `P.integralLattice` is unimodular. -/
theorem isUnimodular_iff_isUnimodular_integralLattice :
    P.IsUnimodular ↔ P.integralLattice.IsUnimodular := by
  rw [P.isUnimodular_iff_natAbs_det_eq_one,
    P.integralLattice.isUnimodular_iff_discriminant_eq_one,
    P.discriminant_integralLattice]

/-- Seven-way characterization of unimodularity for a finite plumbing graph `P`:
1. `P.IsUnimodular` (`IsUnit P.intersectionMatrix.det`);
2. `P.intersectionMatrix.det.natAbs = 1`;
3. `Function.Bijective P.intersectionMatrix.mulVecLin`;
4. `P.intersectionRange = ⊤`;
5. `Subsingleton P.BoundaryH1`;
6. `Nat.card P.BoundaryH1 = 1`;
7. `P.negatedIntegralLattice.IsUnimodular`. -/
theorem isUnimodular_tfae :
    [P.IsUnimodular,
     P.intersectionMatrix.det.natAbs = 1,
     Function.Bijective P.intersectionMatrix.mulVecLin,
     P.intersectionRange = ⊤,
     Subsingleton P.BoundaryH1,
     Nat.card P.BoundaryH1 = 1,
     P.negatedIntegralLattice.IsUnimodular].TFAE := by
  tfae_have 1 ↔ 2 := P.isUnimodular_iff_natAbs_det_eq_one
  tfae_have 1 ↔ 3 := P.isUnimodular_iff_bijective_mulVecLin
  tfae_have 1 ↔ 4 := P.isUnimodular_iff_intersectionRange_eq_top
  tfae_have 1 ↔ 5 := P.isUnimodular_iff_subsingleton_boundaryH1
  tfae_have 1 ↔ 6 := P.isUnimodular_iff_natCard_boundaryH1_eq_one
  tfae_have 1 ↔ 7 := P.isUnimodular_iff_isUnimodular_negatedIntegralLattice
  tfae_finish

end BoundaryH1AndUnimodularity

end PlumbingGraph

end TauCeti
