module

public import PaperLib.LinearAlgebra.Matrix.BlockBorder
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Complex Quadric Hypersurfaces, Polarity, and Confocal Families

This module develops the affine and projective algebra of complex quadric hypersurfaces, polarity
and nonsingularity criteria, orthogonal equivariance, confocal and dual confocal families, Darboux–
Chasles tangent orthogonality, and Ivory's theorem:

1. **Complex quadrics and projective homogenization (`Geometry.ComplexQuadric`)**: symmetric
   quadratic-form, linear, and constant data (`quadPart`, `linPart`, `constPart`), affine
   evaluation (`ComplexQuadric.eval`), block-bordered homogenization (`ComplexQuadric.homogMatrix`),
   degree-2 homogeneous polynomial (`ComplexQuadric.homogPoly`), projective and affine loci
   (`ComplexQuadric.projLocus`, `ComplexQuadric.affineLocus`), chart compatibility via
   `TauCeti.dehomogenize` and `TauCeti.complexProjectiveZeroLocus`, and the complex unit sphere
   `ComplexQuadric.unitSphere`.
2. **Tangent hyperplanes and polarity**: symmetric polar pairing (`ComplexQuadric.polarEval`),
   polar normal (`ComplexQuadric.polarLinear`) and constant (`ComplexQuadric.polarConst`), affine
   tangent hyperplane (`ComplexQuadric.tangentHyperplane`), quadratic Taylor expansion, and the
   nonsingularity criterion (`ComplexQuadric.polarLinear_ne_zero_of_det_ne_zero`).
3. **Complex orthogonal action, confocal family, and Ivory's theorem**: action of
   `Matrix.orthogonalGroup (Fin n) ℂ` on quadrics (`ComplexQuadric.orthAct`), confocal and dual
   confocal pencils (`ComplexQuadric.confocal`, `ComplexQuadric.diagConfocal`,
   `ComplexQuadric.dualConfocal`), resolvent identity (`Geometry.confocal_resolvent`), confocal
   tangent orthogonality (`Geometry.confocal_orthogonal_of_mem_inter`), tangential polarity
   (`Geometry.polarLinear_confocal_mem_dualConfocal_iff`), and Ivory's theorem both in general
   commuting-square-root matrix form (`Geometry.ivory_theorem`) and diagonal complex form
   (`Geometry.diagIvory_theorem`, `Geometry.exists_diagIvory_isometry`).

## Main declarations

* `Geometry.ComplexQuadric`, `Geometry.ComplexQuadric.eval`, `Geometry.ComplexQuadric.homogMatrix`,
  `Geometry.ComplexQuadric.homogPoly`, `Geometry.ComplexQuadric.projLocus`,
  `Geometry.ComplexQuadric.affineLocus`, `Geometry.ComplexQuadric.unitSphere`
* `Geometry.ComplexQuadric.polarEval`, `Geometry.ComplexQuadric.polarLinear`,
  `Geometry.ComplexQuadric.polarConst`, `Geometry.ComplexQuadric.tangentHyperplane`,
  `Geometry.ComplexQuadric.polarLinear_ne_zero_of_det_ne_zero`
* `Geometry.ComplexQuadric.orthAct`, `Geometry.ComplexQuadric.confocal`,
  `Geometry.ComplexQuadric.diagConfocal`, `Geometry.ComplexQuadric.dualConfocal`,
  `Geometry.ivoryMatrix`, `Geometry.ivoryMap`, `Geometry.diagIvoryMap`,
  `Geometry.confocal_resolvent`, `Geometry.confocal_orthogonal_of_mem_inter`,
  `Geometry.ivory_theorem`, `Geometry.diagIvory_theorem`, `Geometry.exists_diagIvory_isometry`
-/

@[expose] public section

open scoped Matrix LinearAlgebra.Projectivization

namespace Geometry

/-! ### 1. Complex quadric hypersurfaces and projective homogenization -/

section ComplexQuadrics

/-- A complex affine quadric hypersurface on `ℂ^n`, given by
`x ⬝ᵥ quadPart *ᵥ x + 2 * (linPart ⬝ᵥ x) + constPart = 0` with `quadPart` symmetric. -/
@[ext]
structure ComplexQuadric (n : ℕ) where
  /-- The symmetric quadratic-form matrix `A` of the quadric. -/
  quadPart : Matrix (Fin n) (Fin n) ℂ
  /-- The linear-form coefficient vector `b` of the quadric. -/
  linPart : Fin n → ℂ
  /-- The constant term `c` of the quadric. -/
  constPart : ℂ
  /-- Symmetry `Aᵀ = A` of the quadratic-form matrix. -/
  symm : quadPart.IsSymm

namespace ComplexQuadric

/-- Affine evaluation of a complex quadric `Q` at `x : Fin n → ℂ`. -/
def eval {n : ℕ} (Q : ComplexQuadric n) (x : Fin n → ℂ) : ℂ :=
  x ⬝ᵥ Q.quadPart *ᵥ x + 2 * (Q.linPart ⬝ᵥ x) + Q.constPart

/-- Definitional equation for `ComplexQuadric.eval`. -/
theorem eval_def {n : ℕ} (Q : ComplexQuadric n) (x : Fin n → ℂ) :
    Q.eval x = x ⬝ᵥ Q.quadPart *ᵥ x + 2 * (Q.linPart ⬝ᵥ x) + Q.constPart := rfl

/-- Evaluating a complex quadric at `0` yields `Q.constPart`. -/
@[simp]
theorem eval_zero {n : ℕ} (Q : ComplexQuadric n) : Q.eval 0 = Q.constPart := by
  simp [eval_def]

/-- The `(Fin n ⊕ Unit) × (Fin n ⊕ Unit)` symmetric block-bordered matrix homogenizing `Q`. -/
def homogMatrix {n : ℕ} (Q : ComplexQuadric n) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ :=
  Matrix.blockBorder Q.quadPart Q.linPart Q.constPart

/-- Definitional equation for `ComplexQuadric.homogMatrix`. -/
theorem homogMatrix_def {n : ℕ} (Q : ComplexQuadric n) :
    Q.homogMatrix = Matrix.blockBorder Q.quadPart Q.linPart Q.constPart := rfl

/-- The homogenized matrix of a complex quadric is symmetric. -/
@[simp]
theorem homogMatrix_isSymm {n : ℕ} (Q : ComplexQuadric n) : Q.homogMatrix.IsSymm :=
  (Matrix.isSymm_blockBorder_iff Q.quadPart Q.linPart Q.constPart).mpr Q.symm

/-- Matrix-vector action of `Q.homogMatrix` on a block vector `Sum.elim x (fun _ ↦ c)`. -/
@[simp]
theorem homogMatrix_mulVec {n : ℕ} (Q : ComplexQuadric n) (x : Fin n → ℂ) (c : ℂ) :
    Q.homogMatrix *ᵥ Sum.elim x (fun _ ↦ c) =
      Sum.elim (Q.quadPart *ᵥ x + c • Q.linPart) (fun _ ↦ Q.linPart ⬝ᵥ x + c * Q.constPart) :=
  Matrix.blockBorder_mulVec Q.quadPart Q.linPart Q.constPart x c

/-- Quadratic form of `Q.homogMatrix` evaluated on `Sum.elim x (fun _ ↦ c)`. -/
theorem dotProduct_homogMatrix_mulVec {n : ℕ} (Q : ComplexQuadric n) (x : Fin n → ℂ) (c : ℂ) :
    Sum.elim x (fun _ ↦ c) ⬝ᵥ Q.homogMatrix *ᵥ Sum.elim x (fun _ ↦ c) =
      x ⬝ᵥ Q.quadPart *ᵥ x + 2 * c * (Q.linPart ⬝ᵥ x) + c ^ 2 * Q.constPart :=
  Matrix.dotProduct_blockBorder_mulVec Q.quadPart Q.linPart Q.constPart x c

/-- Evaluating the homogenized quadratic form at `c = 1` recovers `Q.eval x`. -/
theorem homog_eval_eq_one {n : ℕ} (Q : ComplexQuadric n) (x : Fin n → ℂ) :
    Sum.elim x (fun _ ↦ (1 : ℂ)) ⬝ᵥ Q.homogMatrix *ᵥ Sum.elim x (fun _ ↦ (1 : ℂ)) =
      Q.eval x := by
  rw [dotProduct_homogMatrix_mulVec, eval_def]
  ring

/-- Determinant of `Q.homogMatrix` when `Q.linPart = 0` and `Q.quadPart` is invertible. -/
theorem homogMatrix_det_of_linPart_zero {n : ℕ} (Q : ComplexQuadric n) (hlin : Q.linPart = 0)
    (hdet : IsUnit Q.quadPart.det) : Q.homogMatrix.det = Q.quadPart.det * Q.constPart := by
  rw [homogMatrix_def, hlin, Matrix.det_blockBorder hdet, Matrix.schurComplementScalar_zero]

/-- The homogeneous degree-2 polynomial in `Fin (n + 1)` variables associated to `Q`. -/
noncomputable def homogPoly {n : ℕ} (Q : ComplexQuadric n) : MvPolynomial (Fin (n + 1)) ℂ :=
  (∑ i : Fin n, ∑ j : Fin n,
    MvPolynomial.C (Q.quadPart i j) *
      MvPolynomial.X i.castSucc * MvPolynomial.X j.castSucc) +
  (∑ i : Fin n,
    MvPolynomial.C (2 * Q.linPart i) *
      MvPolynomial.X i.castSucc * MvPolynomial.X (Fin.last n)) +
  MvPolynomial.C Q.constPart * MvPolynomial.X (Fin.last n) ^ 2

/-- Definitional equation for `ComplexQuadric.homogPoly`. -/
theorem homogPoly_def {n : ℕ} (Q : ComplexQuadric n) :
    Q.homogPoly =
      (∑ i : Fin n, ∑ j : Fin n,
        MvPolynomial.C (Q.quadPart i j) *
          MvPolynomial.X i.castSucc * MvPolynomial.X j.castSucc) +
      (∑ i : Fin n,
        MvPolynomial.C (2 * Q.linPart i) *
          MvPolynomial.X i.castSucc * MvPolynomial.X (Fin.last n)) +
      MvPolynomial.C Q.constPart * MvPolynomial.X (Fin.last n) ^ 2 := rfl

/-- `Q.homogPoly` is homogeneous of degree `2`. -/
theorem homogPoly_isHomogeneous {n : ℕ} (Q : ComplexQuadric n) :
    Q.homogPoly.IsHomogeneous 2 := by
  rw [homogPoly_def]
  refine ((MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ ?_).add
      (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ ?_)).add ?_
  · exact (((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ _)).mul
      (MvPolynomial.isHomogeneous_X _ _))
  · exact (((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ _)).mul
      (MvPolynomial.isHomogeneous_X _ _))
  · simpa only [zero_add, one_mul] using
      (MvPolynomial.isHomogeneous_C _ _).mul ((MvPolynomial.isHomogeneous_X _ _).pow 2)

/-- Evaluation of `Q.homogPoly` at any homogeneous vector `v : Fin (n + 1) → ℂ`. -/
@[simp]
theorem eval_homogPoly {n : ℕ} (Q : ComplexQuadric n) (v : Fin (n + 1) → ℂ) :
    MvPolynomial.eval v Q.homogPoly =
      (v ∘ Fin.castSucc) ⬝ᵥ Q.quadPart *ᵥ (v ∘ Fin.castSucc) +
        2 * v (Fin.last n) * (Q.linPart ⬝ᵥ (v ∘ Fin.castSucc)) +
        v (Fin.last n) ^ 2 * Q.constPart := by
  rw [homogPoly_def]
  simp only [map_add, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    dotProduct, Matrix.mulVec, Function.comp_apply, Finset.mul_sum]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
  · ring

/-- Evaluating `Q.homogPoly` at `Fin.snoc x c` agrees with the homogenized matrix quadratic form. -/
theorem eval_snoc_homogPoly {n : ℕ} (Q : ComplexQuadric n) (x : Fin n → ℂ) (c : ℂ) :
    MvPolynomial.eval (Fin.snoc x c) Q.homogPoly =
      Sum.elim x (fun _ ↦ c) ⬝ᵥ Q.homogMatrix *ᵥ Sum.elim x (fun _ ↦ c) := by
  rw [eval_homogPoly, dotProduct_homogMatrix_mulVec]
  have hcomp : ((Fin.snoc x c : Fin (n + 1) → ℂ) ∘ Fin.castSucc) = x := by ext i; simp
  simp [hcomp]

/-- Explicit formula for the dehomogenization of `Q.homogPoly` in the last affine chart. -/
theorem dehomogenize_last_homogPoly {n : ℕ} (Q : ComplexQuadric n) :
    TauCeti.dehomogenize (Fin.last n) Q.homogPoly =
      (∑ i : Fin n, ∑ j : Fin n,
        MvPolynomial.C (Q.quadPart i j) * MvPolynomial.X i * MvPolynomial.X j) +
      (∑ i : Fin n, MvPolynomial.C (2 * Q.linPart i) * MvPolynomial.X i) +
      MvPolynomial.C Q.constPart := by
  rw [homogPoly_def]
  simp only [map_add, map_sum, map_mul, map_pow, TauCeti.dehomogenize_X,
    Fin.insertNth_apply_same, one_pow, mul_one]
  have hcast (i : Fin n) :
      Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin n) ℂ) (Fin.last n) 1 MvPolynomial.X
        i.castSucc = MvPolynomial.X i := by
    rw [Fin.insertNth_last', Fin.snoc_castSucc]
  simp [hcast]

/-- Evaluating the dehomogenized polynomial in the last chart at `x` gives `Q.eval x`. -/
theorem eval_dehomogenize_last_homogPoly {n : ℕ} (Q : ComplexQuadric n) (x : Fin n → ℂ) :
    MvPolynomial.eval x (TauCeti.dehomogenize (Fin.last n) Q.homogPoly) = Q.eval x := by
  rw [TauCeti.eval_dehomogenize, Fin.insertNth_last', eval_snoc_homogPoly, homog_eval_eq_one]

/-- Projective zero locus of `Q` in `ℙ ℂ (Fin (n + 1) → ℂ)`. -/
noncomputable def projLocus {n : ℕ} (Q : ComplexQuadric n) : Set (ℙ ℂ (Fin (n + 1) → ℂ)) :=
  TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ Q.homogPoly)

/-- Definitional unfolding of `ComplexQuadric.projLocus`. -/
theorem projLocus_def {n : ℕ} (Q : ComplexQuadric n) :
    Q.projLocus = TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ Q.homogPoly) := rfl

/-- Membership in `Q.projLocus` for a projective point `[v]`. -/
@[simp]
theorem mem_projLocus_mk_iff {n : ℕ} (Q : ComplexQuadric n) (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ Q.projLocus ↔ MvPolynomial.eval v Q.homogPoly = 0 := by
  rw [projLocus_def, TauCeti.complexProjectiveZeroLocus_mk_iff (d := fun _ ↦ 2)
    (fun _ ↦ Q.homogPoly_isHomogeneous)]
  simp

/-- Affine zero locus of `Q` in `Fin n → ℂ`. -/
def affineLocus {n : ℕ} (Q : ComplexQuadric n) : Set (Fin n → ℂ) :=
  {x | Q.eval x = 0}

/-- Membership in `Q.affineLocus`. -/
@[simp]
theorem mem_affineLocus_iff {n : ℕ} (Q : ComplexQuadric n) (x : Fin n → ℂ) :
    x ∈ Q.affineLocus ↔ Q.eval x = 0 := Iff.rfl

/-- Compatibility between `Q.projLocus` in the last standard affine chart and `Q.affineLocus`. -/
theorem mk_snoc_one_mem_projLocus_iff {n : ℕ} (Q : ComplexQuadric n) (x : Fin n → ℂ)
    (hx : (Fin.snoc x (1 : ℂ) : Fin (n + 1) → ℂ) ≠ 0) :
    Projectivization.mk ℂ (Fin.snoc x (1 : ℂ) : Fin (n + 1) → ℂ) hx ∈ Q.projLocus ↔
      x ∈ Q.affineLocus := by
  rw [mem_projLocus_mk_iff, eval_snoc_homogPoly, homog_eval_eq_one, mem_affineLocus_iff]

/-- A point in the last standard affine open belongs to `Q.projLocus` iff its affine chart
coordinates belong to `Q.affineLocus`. -/
theorem affineChart_last_mem_projLocus_iff {n : ℕ} (Q : ComplexQuadric n)
    {L : ℙ ℂ (Fin (n + 1) → ℂ)} (hL : L ∈ Projectivization.affineOpen (Fin.last n)) :
    L ∈ Q.projLocus ↔ Projectivization.affineChart (Fin.last n) L ∈ Q.affineLocus := by
  rw [projLocus_def, TauCeti.mem_complexProjectiveZeroLocus_iff_eval_affineChart (d := fun _ ↦ 2)
    (fun _ ↦ Q.homogPoly_isHomogeneous) hL]
  simp only [forall_const, eval_dehomogenize_last_homogPoly, mem_affineLocus_iff]

/-- The complex unit sphere `x ⬝ᵥ x = 1` as a `ComplexQuadric n`. -/
def unitSphere (n : ℕ) : ComplexQuadric n where
  quadPart := 1
  linPart := 0
  constPart := -1
  symm := Matrix.isSymm_one

@[simp]
theorem unitSphere_quadPart (n : ℕ) : (unitSphere n).quadPart = 1 := rfl

@[simp]
theorem unitSphere_linPart (n : ℕ) : (unitSphere n).linPart = 0 := rfl

@[simp]
theorem unitSphere_constPart (n : ℕ) : (unitSphere n).constPart = -1 := rfl

/-- Evaluation of the complex unit sphere quadric at `x`. -/
@[simp]
theorem eval_unitSphere (n : ℕ) (x : Fin n → ℂ) :
    (unitSphere n).eval x = x ⬝ᵥ x - 1 := by
  simp [eval_def, sub_eq_add_neg]

private theorem homogMatrix_unitSphere_eq_diagonal (n : ℕ) :
    (unitSphere n).homogMatrix =
      Matrix.diagonal (Sum.elim (fun _ : Fin n ↦ (1 : ℂ)) (fun _ : Unit ↦ (-1 : ℂ))) := by
  ext (i | i) (j | j)
  · simp [homogMatrix_def, Matrix.one_apply, Matrix.diagonal_apply]
  · simp [homogMatrix_def]
  · simp [homogMatrix_def]
  · simp [homogMatrix_def]

/-- The homogenized matrix of the complex unit sphere squares to the identity. -/
theorem homogMatrix_unitSphere_mul_self (n : ℕ) :
    (unitSphere n).homogMatrix * (unitSphere n).homogMatrix = 1 := by
  rw [homogMatrix_unitSphere_eq_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext (i | _) <;> simp

/-- The homogenized matrix of the complex unit sphere is self-inverse. -/
@[simp]
theorem homogMatrix_unitSphere_inv (n : ℕ) :
    (unitSphere n).homogMatrix⁻¹ = (unitSphere n).homogMatrix :=
  Matrix.inv_eq_right_inv (homogMatrix_unitSphere_mul_self n)

/-- The homogenized matrix of the complex unit sphere has determinant `-1`. -/
@[simp]
theorem homogMatrix_unitSphere_det (n : ℕ) :
    (unitSphere n).homogMatrix.det = -1 := by
  rw [homogMatrix_unitSphere_eq_diagonal, Matrix.det_diagonal, Fintype.prod_sum_type]
  simp

end ComplexQuadric

end ComplexQuadrics

/-! ### 2. Tangent hyperplanes and polarity -/

section Polarity

namespace ComplexQuadric

/-- Polar bilinear evaluation `xᵀ A y + bᵀ (x + y) + c` of a complex quadric `Q`. -/
def polarEval {n : ℕ} (Q : ComplexQuadric n) (x y : Fin n → ℂ) : ℂ :=
  x ⬝ᵥ Q.quadPart *ᵥ y + Q.linPart ⬝ᵥ (x + y) + Q.constPart

/-- Definitional equation for `ComplexQuadric.polarEval`. -/
theorem polarEval_def {n : ℕ} (Q : ComplexQuadric n) (x y : Fin n → ℂ) :
    Q.polarEval x y = x ⬝ᵥ Q.quadPart *ᵥ y + Q.linPart ⬝ᵥ (x + y) + Q.constPart := rfl

/-- The polar evaluation `Q.polarEval` is symmetric in its arguments. -/
theorem polarEval_symm {n : ℕ} (Q : ComplexQuadric n) (x y : Fin n → ℂ) :
    Q.polarEval x y = Q.polarEval y x := by
  rw [polarEval_def, polarEval_def, Q.symm.dotProduct_mulVec_comm (x := x) (y := y), add_comm x y]

/-- Evaluating the polar form on the diagonal recovers `Q.eval`. -/
@[simp]
theorem polarEval_self {n : ℕ} (Q : ComplexQuadric n) (x : Fin n → ℂ) :
    Q.polarEval x x = Q.eval x := by
  rw [polarEval_def, eval_def, dotProduct_add]
  ring

/-- The homogenized matrix pairing on `Sum.elim x 1` and `Sum.elim y 1` equals `Q.polarEval x y`. -/
theorem dotProduct_homogMatrix_mulVec_elim {n : ℕ} (Q : ComplexQuadric n) (x y : Fin n → ℂ) :
    Sum.elim x (fun _ ↦ (1 : ℂ)) ⬝ᵥ Q.homogMatrix *ᵥ Sum.elim y (fun _ ↦ (1 : ℂ)) =
      Q.polarEval x y := by
  rw [homogMatrix_mulVec, one_smul, one_mul, Matrix.dotProduct_block]
  have h1 : ((Sum.elim x fun _ : Unit ↦ (1 : ℂ)) ∘ Sum.inl) ⬝ᵥ (Q.quadPart *ᵥ y + Q.linPart) =
      x ⬝ᵥ Q.quadPart *ᵥ y + Q.linPart ⬝ᵥ x := by
    change x ⬝ᵥ (Q.quadPart *ᵥ y + Q.linPart) = _
    rw [dotProduct_add, dotProduct_comm x Q.linPart]
  have h2 : ((Sum.elim x fun _ : Unit ↦ (1 : ℂ)) ∘ Sum.inr) ⬝ᵥ
      (fun _ : Unit ↦ Q.linPart ⬝ᵥ y + Q.constPart) = Q.linPart ⬝ᵥ y + Q.constPart := by
    simp [dotProduct]
  change ((Sum.elim x fun _ : Unit ↦ (1 : ℂ)) ∘ Sum.inl) ⬝ᵥ (Q.quadPart *ᵥ y + Q.linPart) +
    ((Sum.elim x fun _ : Unit ↦ (1 : ℂ)) ∘ Sum.inr) ⬝ᵥ
      (fun _ : Unit ↦ Q.linPart ⬝ᵥ y + Q.constPart) = _
  rw [h1, h2, polarEval_def, dotProduct_add]
  ring

/-- The polar normal vector `A *ᵥ p + b` at `p : Fin n → ℂ`. -/
def polarLinear {n : ℕ} (Q : ComplexQuadric n) (p : Fin n → ℂ) : Fin n → ℂ :=
  Q.quadPart *ᵥ p + Q.linPart

/-- Definitional equation for `ComplexQuadric.polarLinear`. -/
theorem polarLinear_def {n : ℕ} (Q : ComplexQuadric n) (p : Fin n → ℂ) :
    Q.polarLinear p = Q.quadPart *ᵥ p + Q.linPart := rfl

@[simp]
theorem polarLinear_zero {n : ℕ} (Q : ComplexQuadric n) : Q.polarLinear 0 = Q.linPart := by
  simp [polarLinear_def]

/-- The polar constant `b ⬝ᵥ p + c` at `p : Fin n → ℂ`. -/
def polarConst {n : ℕ} (Q : ComplexQuadric n) (p : Fin n → ℂ) : ℂ :=
  Q.linPart ⬝ᵥ p + Q.constPart

/-- Definitional equation for `ComplexQuadric.polarConst`. -/
theorem polarConst_def {n : ℕ} (Q : ComplexQuadric n) (p : Fin n → ℂ) :
    Q.polarConst p = Q.linPart ⬝ᵥ p + Q.constPart := rfl

/-- Action of `Q.homogMatrix` on `Sum.elim p 1` splits into `Q.polarLinear p` and
`Q.polarConst p`. -/
theorem homogMatrix_mulVec_elim_one {n : ℕ} (Q : ComplexQuadric n) (p : Fin n → ℂ) :
    Q.homogMatrix *ᵥ Sum.elim p (fun _ ↦ (1 : ℂ)) =
      Sum.elim (Q.polarLinear p) (fun _ ↦ Q.polarConst p) := by
  rw [homogMatrix_mulVec, one_smul, one_mul, polarLinear_def, polarConst_def]

/-- Expression of the polar pairing as an affine linear function
`polarLinear p ⬝ᵥ x + polarConst p`. -/
theorem polarEval_eq_dotProduct_add {n : ℕ} (Q : ComplexQuadric n) (p x : Fin n → ℂ) :
    Q.polarEval p x = Q.polarLinear p ⬝ᵥ x + Q.polarConst p := by
  rw [polarEval_def, polarLinear_def, polarConst_def, add_dotProduct, dotProduct_add,
    dotProduct_comm (Q.quadPart *ᵥ p) x, Q.symm.dotProduct_mulVec_comm (x := x) (y := p),
    dotProduct_comm Q.linPart x]
  ring

/-- Quadratic Taylor expansion of `Q.eval` around `p`. -/
theorem eval_add_taylor {n : ℕ} (Q : ComplexQuadric n) (p h : Fin n → ℂ) :
    Q.eval (p + h) = Q.eval p + 2 * (Q.polarLinear p ⬝ᵥ h) + h ⬝ᵥ Q.quadPart *ᵥ h := by
  rw [eval_def, eval_def, polarLinear_def]
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  rw [Q.symm.dotProduct_mulVec_comm (x := p) (y := h), dotProduct_comm (Q.quadPart *ᵥ p) h]
  ring

/-- Pairing the polar normal at `p` with `x - p` measures `Q.polarEval p x - Q.eval p`. -/
theorem polarLinear_dotProduct_sub {n : ℕ} (Q : ComplexQuadric n) (p x : Fin n → ℂ) :
    Q.polarLinear p ⬝ᵥ (x - p) = Q.polarEval p x - Q.eval p := by
  rw [dotProduct_sub, polarEval_eq_dotProduct_add, ← polarEval_self, polarEval_eq_dotProduct_add]
  ring

/-- The tangent (polar) hyperplane `{x | Q.polarEval p x = 0}` at `p`. -/
def tangentHyperplane {n : ℕ} (Q : ComplexQuadric n) (p : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {x | Q.polarEval p x = 0}

/-- Membership in `Q.tangentHyperplane p`. -/
@[simp]
theorem mem_tangentHyperplane_iff {n : ℕ} (Q : ComplexQuadric n) (p x : Fin n → ℂ) :
    x ∈ Q.tangentHyperplane p ↔ Q.polarEval p x = 0 := Iff.rfl

/-- Affine-linear characterization of `Q.tangentHyperplane p`. -/
theorem mem_tangentHyperplane_iff_dotProduct {n : ℕ} (Q : ComplexQuadric n) (p x : Fin n → ℂ) :
    x ∈ Q.tangentHyperplane p ↔ Q.polarLinear p ⬝ᵥ x + Q.polarConst p = 0 := by
  rw [mem_tangentHyperplane_iff, polarEval_eq_dotProduct_add]

/-- A point `p` lies in its own polar hyperplane iff `p` lies on the quadric `Q`. -/
theorem mem_tangentHyperplane_self_iff {n : ℕ} (Q : ComplexQuadric n) (p : Fin n → ℂ) :
    p ∈ Q.tangentHyperplane p ↔ Q.eval p = 0 := by
  rw [mem_tangentHyperplane_iff, polarEval_self]

/-- **Nonsingularity criterion**: if the homogenized matrix `Q.homogMatrix` is nonsingular
(`det ≠ 0`) and `p` lies on `Q`, then the polar normal `Q.polarLinear p` is nonzero. -/
theorem polarLinear_ne_zero_of_det_ne_zero {n : ℕ} (Q : ComplexQuadric n)
    (hdet : Q.homogMatrix.det ≠ 0) {p : Fin n → ℂ} (hp : Q.eval p = 0) :
    Q.polarLinear p ≠ 0 := by
  intro hzero
  have hconst : Q.polarConst p = 0 := by
    have he := Q.homog_eval_eq_one p
    rw [hp, homogMatrix_mulVec_elim_one, hzero, Matrix.dotProduct_block] at he
    simpa [dotProduct] using he
  have hmv : Q.homogMatrix *ᵥ Sum.elim p (fun _ ↦ (1 : ℂ)) = 0 := by
    rw [homogMatrix_mulVec_elim_one, hzero, hconst]
    ext (i | _) <;> rfl
  have hinj := Matrix.mulVec_injective_of_det_ne_zero hdet
  have hvec : Sum.elim p (fun _ ↦ (1 : ℂ)) = 0 := hinj (by simpa using hmv)
  exact one_ne_zero (congrFun hvec (Sum.inr ()))

end ComplexQuadric

end Polarity

/-! ### 3. Complex orthogonal action, confocal quadrics, and Ivory's theorem -/

section ConfocalFamily

private theorem inv_conj_orthogonalGroup {n : ℕ} {U M : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℂ) :
    (U * M * Uᵀ)⁻¹ = U * M⁻¹ * Uᵀ := by
  have hUT : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hU
  have hUU : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).1 hU
  by_cases hM : M.det = 0
  · have huM : ¬IsUnit M.det := by simpa [isUnit_iff_ne_zero] using hM
    have huC : ¬IsUnit (U * M * Uᵀ).det := by
      rw [Matrix.det_mul, Matrix.det_mul, hM, mul_zero, zero_mul]
      exact not_isUnit_zero
    rw [Matrix.nonsing_inv_apply_not_isUnit _ huM, Matrix.nonsing_inv_apply_not_isUnit _ huC,
      Matrix.mul_zero, Matrix.zero_mul]
  · have huM : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
    refine Matrix.inv_eq_right_inv ?_
    calc
      (U * M * Uᵀ) * (U * M⁻¹ * Uᵀ) = U * M * (Uᵀ * U) * M⁻¹ * Uᵀ := by
        simp only [Matrix.mul_assoc]
      _ = U * (M * M⁻¹) * Uᵀ := by rw [hUT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Uᵀ := by rw [Matrix.mul_nonsing_inv _ huM, Matrix.mul_one]
      _ = 1 := hUU

namespace ComplexQuadric

/-- Left action of a matrix `U` on a complex quadric `Q`, sending `(A, b, c)` to
`(U * A * Uᵀ, U *ᵥ b, c)`. -/
def orthAct {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (Q : ComplexQuadric n) : ComplexQuadric n where
  quadPart := U * Q.quadPart * Uᵀ
  linPart := U *ᵥ Q.linPart
  constPart := Q.constPart
  symm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Q.symm.eq, Matrix.mul_assoc]

@[simp]
theorem orthAct_quadPart {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (Q : ComplexQuadric n) :
    (Q.orthAct U).quadPart = U * Q.quadPart * Uᵀ := rfl

@[simp]
theorem orthAct_linPart {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (Q : ComplexQuadric n) :
    (Q.orthAct U).linPart = U *ᵥ Q.linPart := rfl

@[simp]
theorem orthAct_constPart {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (Q : ComplexQuadric n) :
    (Q.orthAct U).constPart = Q.constPart := rfl

@[simp]
theorem orthAct_one {n : ℕ} (Q : ComplexQuadric n) : Q.orthAct 1 = Q := by
  ext i j <;> simp

theorem orthAct_mul {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ) (Q : ComplexQuadric n) :
    Q.orthAct (U * V) = (Q.orthAct V).orthAct U := by
  ext i j
  · simp [Matrix.transpose_mul, Matrix.mul_assoc]
  · simp [Matrix.mulVec_mulVec]
  · rfl

private theorem mulVec_conj_dotProduct {n : ℕ} {U M : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℂ) (x y : Fin n → ℂ) :
    (U *ᵥ x) ⬝ᵥ (U * M * Uᵀ) *ᵥ (U *ᵥ y) = x ⬝ᵥ M *ᵥ y := by
  have hdot := Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp hU
  have hUT : Uᵀ *ᵥ (U *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' _ _).1 hU, Matrix.one_mulVec]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUT]
  exact hdot x (M *ᵥ y)

/-- Complex orthogonal matrices act equivariantly on `Q.eval`. -/
theorem eval_orthAct {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℂ) (Q : ComplexQuadric n) (x : Fin n → ℂ) :
    (Q.orthAct U).eval (U *ᵥ x) = Q.eval x := by
  have hdot := Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp hU
  rw [eval_def, eval_def, orthAct_quadPart, orthAct_linPart, orthAct_constPart,
    mulVec_conj_dotProduct hU x x, hdot Q.linPart x]

/-- Complex orthogonal matrices preserve the polar pairing. -/
theorem polarEval_orthAct {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℂ) (Q : ComplexQuadric n) (x y : Fin n → ℂ) :
    (Q.orthAct U).polarEval (U *ᵥ x) (U *ᵥ y) = Q.polarEval x y := by
  have hdot := Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp hU
  rw [polarEval_def, polarEval_def, orthAct_quadPart, orthAct_linPart, orthAct_constPart,
    mulVec_conj_dotProduct hU x y, ← Matrix.mulVec_add, hdot Q.linPart (x + y)]

/-- Complex orthogonal matrices stabilize the complex unit sphere. -/
@[simp]
theorem orthAct_unitSphere {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℂ) :
    (unitSphere n).orthAct U = unitSphere n := by
  ext i j
  · simp [(Matrix.mem_orthogonalGroup_iff _ _).1 hU]
  · simp
  · rfl

/-- Confocal quadric `x ⬝ᵥ (A - t • 1)⁻¹ *ᵥ x = 1` attached to a symmetric matrix `A`. -/
noncomputable def confocal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsSymm) (t : ℂ) :
    ComplexQuadric n where
  quadPart := (A - t • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹
  linPart := 0
  constPart := -1
  symm := (hA.sub (Matrix.isSymm_one.smul t)).inv

@[simp]
theorem confocal_quadPart {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsSymm) (t : ℂ) :
    (confocal A hA t).quadPart = (A - t • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ := rfl

@[simp]
theorem confocal_linPart {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsSymm) (t : ℂ) :
    (confocal A hA t).linPart = 0 := rfl

@[simp]
theorem confocal_constPart {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsSymm) (t : ℂ) :
    (confocal A hA t).constPart = -1 := rfl

/-- Conjugation by a complex orthogonal matrix sends `confocal A t` to `confocal (U * A * Uᵀ) t`. -/
theorem orthAct_confocal {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℂ) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm)
    (hUA : (U * A * Uᵀ).IsSymm) (t : ℂ) :
    (confocal A hA t).orthAct U = confocal (U * A * Uᵀ) hUA t := by
  ext i j
  · simp only [orthAct_quadPart, confocal_quadPart, ← inv_conj_orthogonalGroup hU]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      (Matrix.mem_orthogonalGroup_iff _ _).1 hU]
  · simp
  · rfl

/-- Diagonal confocal quadric `∑ i, x i ^ 2 / (a i - t) = 1`. -/
noncomputable def diagConfocal {n : ℕ} (a : Fin n → ℂ) (t : ℂ) : ComplexQuadric n :=
  confocal (Matrix.diagonal a) (Matrix.isSymm_diagonal a) t

/-- Definitional unfolding of `ComplexQuadric.diagConfocal`. -/
theorem diagConfocal_def {n : ℕ} (a : Fin n → ℂ) (t : ℂ) :
    diagConfocal a t = confocal (Matrix.diagonal a) (Matrix.isSymm_diagonal a) t := rfl

/-- Affine evaluation of a diagonal confocal quadric when `a i - t ≠ 0` for all `i`. -/
theorem eval_diagConfocal {n : ℕ} (a : Fin n → ℂ) (t : ℂ) (ht : ∀ i, a i - t ≠ 0)
    (x : Fin n → ℂ) :
    (diagConfocal a t).eval x = (∑ i : Fin n, x i ^ 2 / (a i - t)) - 1 := by
  have hdiag : Matrix.diagonal a - t • (1 : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal (fun i ↦ a i - t) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
    ext i j
    simp [Matrix.diagonal_apply]
  have hinv : (Matrix.diagonal a - t • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
      Matrix.diagonal (fun i ↦ (a i - t)⁻¹) := by
    rw [hdiag]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    exact mul_inv_cancel₀ (ht i)
  rw [diagConfocal_def, eval_def, confocal_quadPart, confocal_linPart, confocal_constPart, hinv,
    zero_dotProduct, mul_zero, add_zero, ← sub_eq_add_neg]
  congr 1
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Dual confocal quadric `z ⬝ᵥ (A - t • 1) *ᵥ z = 1`, linear in the parameter `t`. -/
def dualConfocal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsSymm) (t : ℂ) :
    ComplexQuadric n where
  quadPart := A - t • (1 : Matrix (Fin n) (Fin n) ℂ)
  linPart := 0
  constPart := -1
  symm := hA.sub (Matrix.isSymm_one.smul t)

@[simp]
theorem dualConfocal_quadPart {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsSymm) (t : ℂ) :
    (dualConfocal A hA t).quadPart = A - t • (1 : Matrix (Fin n) (Fin n) ℂ) := rfl

@[simp]
theorem dualConfocal_linPart {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsSymm) (t : ℂ) :
    (dualConfocal A hA t).linPart = 0 := rfl

@[simp]
theorem dualConfocal_constPart {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsSymm) (t : ℂ) :
    (dualConfocal A hA t).constPart = -1 := rfl

/-- Evaluation of the dual confocal quadric `z ⬝ᵥ A *ᵥ z - t * (z ⬝ᵥ z) - 1`. -/
@[simp]
theorem eval_dualConfocal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsSymm) (t : ℂ)
    (z : Fin n → ℂ) :
    (dualConfocal A hA t).eval z = z ⬝ᵥ A *ᵥ z - t * (z ⬝ᵥ z) - 1 := by
  rw [eval_def, dualConfocal_quadPart, dualConfocal_linPart, dualConfocal_constPart,
    Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, zero_dotProduct, smul_eq_mul]
  ring

/-- The homogenized matrix of `confocal A hA t` is nonsingular whenever `(A - t • 1).det ≠ 0`. -/
theorem homogMatrix_confocal_det {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm) {t : ℂ}
    (ht : (A - t • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0) :
    (confocal A hA t).homogMatrix.det = -((A - t • (1 : Matrix (Fin n) (Fin n) ℂ)).det)⁻¹ := by
  have hu_inv : IsUnit (A - t • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero ht)
  rw [homogMatrix_det_of_linPart_zero _ (confocal_linPart A hA t) hu_inv, confocal_quadPart,
    confocal_constPart, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  ring

end ComplexQuadric

/-- **Confocal resolvent identity**:
`(A - t₁ • 1)⁻¹ - (A - t₂ • 1)⁻¹ = (t₁ - t₂) • ((A - t₁ • 1)⁻¹ * (A - t₂ • 1)⁻¹)`. -/
theorem confocal_resolvent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {t₁ t₂ : ℂ}
    (h₁ : (A - t₁ • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0)
    (h₂ : (A - t₂ • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0) :
    (A - t₁ • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ -
        (A - t₂ • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
      (t₁ - t₂) • ((A - t₁ • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ *
        (A - t₂ • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) := by
  set M₁ := A - t₁ • (1 : Matrix (Fin n) (Fin n) ℂ)
  set M₂ := A - t₂ • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hu₁ : IsUnit M₁.det := isUnit_iff_ne_zero.mpr h₁
  have hu₂ : IsUnit M₂.det := isUnit_iff_ne_zero.mpr h₂
  have hdiff : M₂ - M₁ = (t₁ - t₂) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    simp only [M₁, M₂]
    rw [sub_smul]
    abel
  calc
    M₁⁻¹ - M₂⁻¹ = M₁⁻¹ * (M₂ * M₂⁻¹) - (M₁⁻¹ * M₁) * M₂⁻¹ := by
      rw [Matrix.mul_nonsing_inv _ hu₂, Matrix.nonsing_inv_mul _ hu₁, Matrix.mul_one,
        Matrix.one_mul]
    _ = M₁⁻¹ * (M₂ - M₁) * M₂⁻¹ := by
      rw [Matrix.mul_sub M₁⁻¹ M₂ M₁, Matrix.sub_mul (M₁⁻¹ * M₂) (M₁⁻¹ * M₁) M₂⁻¹,
        ← Matrix.mul_assoc M₁⁻¹ M₂ M₂⁻¹]
    _ = (t₁ - t₂) • (M₁⁻¹ * M₂⁻¹) := by rw [hdiff, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- The parameter difference times the inner product of confocal polar normals equals the
difference of the quadric evaluations. -/
theorem confocal_polarLinear_dotProduct {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm)
    {t₁ t₂ : ℂ} (h₁ : (A - t₁ • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0)
    (h₂ : (A - t₂ • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0) (x : Fin n → ℂ) :
    (t₁ - t₂) * ((ComplexQuadric.confocal A hA t₁).polarLinear x ⬝ᵥ
        (ComplexQuadric.confocal A hA t₂).polarLinear x) =
      (ComplexQuadric.confocal A hA t₁).eval x - (ComplexQuadric.confocal A hA t₂).eval x := by
  set M₁ := A - t₁ • (1 : Matrix (Fin n) (Fin n) ℂ)
  set M₂ := A - t₂ • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hsymm₁ : M₁⁻¹.IsSymm := (hA.sub (Matrix.isSymm_one.smul t₁)).inv
  have hdot : (M₁⁻¹ *ᵥ x) ⬝ᵥ (M₂⁻¹ *ᵥ x) = x ⬝ᵥ (M₁⁻¹ * M₂⁻¹) *ᵥ x := by
    conv_lhs => rw [← hsymm₁.eq, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec]
  rw [ComplexQuadric.polarLinear_def, ComplexQuadric.polarLinear_def,
    ComplexQuadric.confocal_quadPart, ComplexQuadric.confocal_linPart,
    ComplexQuadric.confocal_quadPart, ComplexQuadric.confocal_linPart,
    add_zero, add_zero, hdot, ← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec,
    ← confocal_resolvent A h₁ h₂, Matrix.sub_mulVec, dotProduct_sub,
    ComplexQuadric.eval_def, ComplexQuadric.eval_def]
  simp

/-- **Darboux–Chasles orthogonality of confocal quadrics**: at any common point of two distinct
confocal quadrics (`t₁ ≠ t₂`), their tangent hyperplanes are orthogonal with respect to the
complex dot product. -/
theorem confocal_orthogonal_of_mem_inter {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm)
    {t₁ t₂ : ℂ} (ht : t₁ ≠ t₂) (h₁ : (A - t₁ • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0)
    (h₂ : (A - t₂ • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0) {x : Fin n → ℂ}
    (hx₁ : x ∈ (ComplexQuadric.confocal A hA t₁).affineLocus)
    (hx₂ : x ∈ (ComplexQuadric.confocal A hA t₂).affineLocus) :
    (ComplexQuadric.confocal A hA t₁).polarLinear x ⬝ᵥ
      (ComplexQuadric.confocal A hA t₂).polarLinear x = 0 := by
  have h := confocal_polarLinear_dotProduct hA h₁ h₂ x
  rw [ComplexQuadric.mem_affineLocus_iff] at hx₁ hx₂
  rw [hx₁, hx₂, sub_self, mul_eq_zero] at h
  exact h.resolve_left (sub_ne_zero.mpr ht)

/-- **Tangential duality**: when `(A - t • 1).det ≠ 0`, a point `x` lies on `confocal A hA t` if
and only if its polar normal `z = (A - t • 1)⁻¹ *ᵥ x` lies on `dualConfocal A hA t`. -/
theorem polarLinear_confocal_mem_dualConfocal_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsSymm) {t : ℂ} (ht : (A - t • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0)
    (x : Fin n → ℂ) :
    (ComplexQuadric.confocal A hA t).polarLinear x ∈
        (ComplexQuadric.dualConfocal A hA t).affineLocus ↔
      x ∈ (ComplexQuadric.confocal A hA t).affineLocus := by
  set M := A - t • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr ht
  rw [ComplexQuadric.mem_affineLocus_iff, ComplexQuadric.mem_affineLocus_iff,
    ComplexQuadric.eval_def, ComplexQuadric.eval_def, ComplexQuadric.polarLinear_def]
  simp only [ComplexQuadric.dualConfocal_quadPart, ComplexQuadric.dualConfocal_linPart,
    ComplexQuadric.dualConfocal_constPart, ComplexQuadric.confocal_quadPart,
    ComplexQuadric.confocal_linPart, ComplexQuadric.confocal_constPart,
    add_zero, zero_dotProduct, mul_zero]
  have hcancel : M *ᵥ (M⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  rw [hcancel, dotProduct_comm (M⁻¹ *ᵥ x) x]

/-- The tangent hyperplane to `confocal A hA t` at `x` is cut out by the polar normal pairing
`z ⬝ᵥ y = 1`. -/
theorem mem_tangentHyperplane_confocal_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm)
    (t : ℂ) (x y : Fin n → ℂ) :
    y ∈ (ComplexQuadric.confocal A hA t).tangentHyperplane x ↔
      (ComplexQuadric.confocal A hA t).polarLinear x ⬝ᵥ y = 1 := by
  rw [ComplexQuadric.mem_tangentHyperplane_iff_dotProduct, ComplexQuadric.polarConst_def,
    ComplexQuadric.confocal_linPart, ComplexQuadric.confocal_constPart, zero_dotProduct,
    zero_add, add_neg_eq_zero]

/-- The Ivory transformation matrix `B₂ * B₁⁻¹` between commuting matrix square roots `B₁, B₂`. -/
noncomputable def ivoryMatrix {n : ℕ} (B₁ B₂ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  B₂ * B₁⁻¹

/-- Definitional equation for `Geometry.ivoryMatrix`. -/
theorem ivoryMatrix_def {n : ℕ} (B₁ B₂ : Matrix (Fin n) (Fin n) ℂ) :
    ivoryMatrix B₁ B₂ = B₂ * B₁⁻¹ := rfl

/-- The Ivory linear map `x ↦ (B₂ * B₁⁻¹) *ᵥ x`. -/
noncomputable def ivoryMap {n : ℕ} (B₁ B₂ : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    Fin n → ℂ :=
  ivoryMatrix B₁ B₂ *ᵥ x

/-- Definitional equation for `Geometry.ivoryMap`. -/
theorem ivoryMap_def {n : ℕ} (B₁ B₂ : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    ivoryMap B₁ B₂ x = ivoryMatrix B₁ B₂ *ᵥ x := rfl

private theorem inv_sq_eq_inv_mul_inv {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.det ≠ 0) :
    (B ^ 2)⁻¹ = B⁻¹ * B⁻¹ := by
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  refine Matrix.inv_eq_right_inv ?_
  rw [pow_two, Matrix.mul_assoc B B (B⁻¹ * B⁻¹), ← Matrix.mul_assoc B B⁻¹ B⁻¹,
    Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, Matrix.mul_nonsing_inv _ hu]

private theorem mulVec_ivory_dotProduct {n : ℕ} {B₁ B₂ M : Matrix (Fin n) (Fin n) ℂ}
    (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm) (u v : Fin n → ℂ) :
    ((B₂ * B₁⁻¹) *ᵥ u) ⬝ᵥ M *ᵥ ((B₁ * B₂⁻¹) *ᵥ v) =
      u ⬝ᵥ (B₁⁻¹ * B₂ * M * B₁ * B₂⁻¹) *ᵥ v := by
  have hT : (B₂ * B₁⁻¹)ᵀ = B₁⁻¹ * B₂ := by
    rw [Matrix.transpose_mul, hB₁.inv.eq, hB₂.eq]
  rw [← Matrix.transpose_transpose (B₂ * B₁⁻¹), Matrix.mulVec_transpose,
    ← Matrix.dotProduct_mulVec u ((B₂ * B₁⁻¹)ᵀ) _, hT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp only [Matrix.mul_assoc]

private theorem mulVec_ivory_self_dotProduct {n : ℕ} {B₁ B₂ M : Matrix (Fin n) (Fin n) ℂ}
    (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm) (u : Fin n → ℂ) :
    ((B₂ * B₁⁻¹) *ᵥ u) ⬝ᵥ M *ᵥ ((B₂ * B₁⁻¹) *ᵥ u) =
      u ⬝ᵥ (B₁⁻¹ * B₂ * M * B₂ * B₁⁻¹) *ᵥ u := by
  have hT : (B₂ * B₁⁻¹)ᵀ = B₁⁻¹ * B₂ := by
    rw [Matrix.transpose_mul, hB₁.inv.eq, hB₂.eq]
  calc
    ((B₂ * B₁⁻¹) *ᵥ u) ⬝ᵥ M *ᵥ ((B₂ * B₁⁻¹) *ᵥ u)
      = (u ᵥ* (B₁⁻¹ * B₂)) ⬝ᵥ (M *ᵥ ((B₂ * B₁⁻¹) *ᵥ u)) := by
        rw [← hT, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    _ = u ⬝ᵥ ((B₁⁻¹ * B₂) *ᵥ (M *ᵥ ((B₂ * B₁⁻¹) *ᵥ u))) := by
        rw [← Matrix.dotProduct_mulVec u (B₁⁻¹ * B₂) _]
    _ = u ⬝ᵥ (B₁⁻¹ * B₂ * M * B₂ * B₁⁻¹) *ᵥ u := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        simp only [Matrix.mul_assoc]

/-- The Ivory map sends the confocal quadric at `t₁` into the confocal quadric at `t₂`. -/
theorem ivoryMap_mem_confocal_iff {n : ℕ} {A B₁ B₂ : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm)
    (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm) {t₁ t₂ : ℂ}
    (hsq₁ : B₁ ^ 2 = A - t₁ • (1 : Matrix (Fin n) (Fin n) ℂ))
    (hsq₂ : B₂ ^ 2 = A - t₂ • (1 : Matrix (Fin n) (Fin n) ℂ))
    (hdet₁ : B₁.det ≠ 0) (hdet₂ : B₂.det ≠ 0) (u : Fin n → ℂ) :
    ivoryMap B₁ B₂ u ∈ (ComplexQuadric.confocal A hA t₂).affineLocus ↔
      u ∈ (ComplexQuadric.confocal A hA t₁).affineLocus := by
  have hu₂ : IsUnit B₂.det := isUnit_iff_ne_zero.mpr hdet₂
  rw [ComplexQuadric.mem_affineLocus_iff, ComplexQuadric.mem_affineLocus_iff,
    ComplexQuadric.eval_def, ComplexQuadric.eval_def, ivoryMap_def, ivoryMatrix_def]
  simp only [ComplexQuadric.confocal_quadPart, ComplexQuadric.confocal_linPart,
    ComplexQuadric.confocal_constPart, zero_dotProduct, mul_zero, add_zero, ← hsq₁, ← hsq₂,
    inv_sq_eq_inv_mul_inv hdet₁, inv_sq_eq_inv_mul_inv hdet₂]
  rw [mulVec_ivory_self_dotProduct hB₁ hB₂]
  have hmid : B₁⁻¹ * B₂ * (B₂⁻¹ * B₂⁻¹) * B₂ * B₁⁻¹ = B₁⁻¹ * B₁⁻¹ := by
    calc
      B₁⁻¹ * B₂ * (B₂⁻¹ * B₂⁻¹) * B₂ * B₁⁻¹ =
          B₁⁻¹ * (B₂ * B₂⁻¹) * (B₂⁻¹ * B₂) * B₁⁻¹ := by simp only [Matrix.mul_assoc]
      _ = B₁⁻¹ * B₁⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ hu₂, Matrix.nonsing_inv_mul _ hu₂, Matrix.mul_one,
          Matrix.mul_one]
  rw [hmid]

/-- Inverse pair identity for the Ivory maps `ivoryMap B₁ B₂` and `ivoryMap B₂ B₁`. -/
theorem ivoryMap_comp_symm {n : ℕ} {B₁ B₂ : Matrix (Fin n) (Fin n) ℂ}
    (hdet₁ : B₁.det ≠ 0) (hdet₂ : B₂.det ≠ 0) (u : Fin n → ℂ) :
    ivoryMap B₂ B₁ (ivoryMap B₁ B₂ u) = u := by
  have hu₁ : IsUnit B₁.det := isUnit_iff_ne_zero.mpr hdet₁
  have hu₂ : IsUnit B₂.det := isUnit_iff_ne_zero.mpr hdet₂
  rw [ivoryMap_def, ivoryMap_def, ivoryMatrix_def, ivoryMatrix_def, Matrix.mulVec_mulVec]
  calc
    ((B₁ * B₂⁻¹) * (B₂ * B₁⁻¹)) *ᵥ u = (B₁ * (B₂⁻¹ * B₂) * B₁⁻¹) *ᵥ u := by
      simp only [Matrix.mul_assoc]
    _ = (B₁ * B₁⁻¹) *ᵥ u := by rw [Matrix.nonsing_inv_mul _ hu₂, Matrix.mul_one]
    _ = u := by rw [Matrix.mul_nonsing_inv _ hu₁, Matrix.one_mulVec]

/-- Under commuting symmetric square roots, the Ivory correspondence preserves cross dot products:
`ivoryMap B₁ B₂ u ⬝ᵥ ivoryMap B₂ B₁ v = u ⬝ᵥ v`. -/
theorem ivory_dotProduct_eq {n : ℕ} {B₁ B₂ : Matrix (Fin n) (Fin n) ℂ}
    (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm) (hcomm : B₁ * B₂ = B₂ * B₁)
    (hdet₁ : B₁.det ≠ 0) (hdet₂ : B₂.det ≠ 0) (u v : Fin n → ℂ) :
    ivoryMap B₁ B₂ u ⬝ᵥ ivoryMap B₂ B₁ v = u ⬝ᵥ v := by
  have hu₁ : IsUnit B₁.det := isUnit_iff_ne_zero.mpr hdet₁
  have hu₂ : IsUnit B₂.det := isUnit_iff_ne_zero.mpr hdet₂
  have h := mulVec_ivory_dotProduct (M := (1 : Matrix (Fin n) (Fin n) ℂ)) hB₁ hB₂ u v
  simp only [Matrix.one_mulVec, Matrix.mul_one] at h
  rw [ivoryMap_def, ivoryMap_def, ivoryMatrix_def, ivoryMatrix_def, h]
  calc
    u ⬝ᵥ (B₁⁻¹ * B₂ * B₁ * B₂⁻¹) *ᵥ v = u ⬝ᵥ (B₁⁻¹ * (B₂ * B₁) * B₂⁻¹) *ᵥ v := by
      simp only [Matrix.mul_assoc]
    _ = u ⬝ᵥ ((B₁⁻¹ * B₁) * (B₂ * B₂⁻¹)) *ᵥ v := by
      rw [← hcomm]; simp only [Matrix.mul_assoc]
    _ = u ⬝ᵥ v := by
      rw [Matrix.nonsing_inv_mul _ hu₁, Matrix.mul_nonsing_inv _ hu₂, Matrix.one_mul,
        Matrix.one_mulVec]

private theorem ivory_norm_sq {n : ℕ} {A B₁ B₂ : Matrix (Fin n) (Fin n) ℂ}
    (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm) {t₁ t₂ : ℂ}
    (hsq₁ : B₁ ^ 2 = A - t₁ • (1 : Matrix (Fin n) (Fin n) ℂ))
    (hsq₂ : B₂ ^ 2 = A - t₂ • (1 : Matrix (Fin n) (Fin n) ℂ))
    (hdet₁ : B₁.det ≠ 0) (u : Fin n → ℂ) :
    ivoryMap B₁ B₂ u ⬝ᵥ ivoryMap B₁ B₂ u =
      u ⬝ᵥ u + (t₁ - t₂) * (u ⬝ᵥ (A - t₁ • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ *ᵥ u) := by
  have hu₁ : IsUnit B₁.det := isUnit_iff_ne_zero.mpr hdet₁
  have hdiff : B₂ * B₂ = B₁ * B₁ + (t₁ - t₂) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← pow_two, ← pow_two, hsq₁, hsq₂, sub_smul]
    abel
  have h := mulVec_ivory_self_dotProduct (M := (1 : Matrix (Fin n) (Fin n) ℂ)) hB₁ hB₂ u
  simp only [Matrix.one_mulVec, Matrix.mul_one] at h
  rw [ivoryMap_def, ivoryMatrix_def, h]
  have hmat : B₁⁻¹ * B₂ * B₂ * B₁⁻¹ =
      1 + (t₁ - t₂) • (A - t₁ • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ := by
    calc
      B₁⁻¹ * B₂ * B₂ * B₁⁻¹ = B₁⁻¹ * (B₂ * B₂) * B₁⁻¹ := by simp only [Matrix.mul_assoc]
      _ = B₁⁻¹ * (B₁ * B₁ + (t₁ - t₂) • 1) * B₁⁻¹ := by rw [hdiff]
      _ = (B₁⁻¹ * B₁) * (B₁ * B₁⁻¹) + (t₁ - t₂) • (B₁⁻¹ * B₁⁻¹) := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = 1 + (t₁ - t₂) • (A - t₁ • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hu₁, Matrix.mul_nonsing_inv _ hu₁, Matrix.one_mul,
          ← hsq₁, inv_sq_eq_inv_mul_inv hdet₁]
  rw [hmat, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]

/-- Off-shell squared-distance defect identity for Ivory's correspondence. -/
theorem ivory_sqDist_diff {n : ℕ} {A B₁ B₂ : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm)
    (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm) (hcomm : B₁ * B₂ = B₂ * B₁) {t₁ t₂ : ℂ}
    (hsq₁ : B₁ ^ 2 = A - t₁ • (1 : Matrix (Fin n) (Fin n) ℂ))
    (hsq₂ : B₂ ^ 2 = A - t₂ • (1 : Matrix (Fin n) (Fin n) ℂ))
    (hdet₁ : B₁.det ≠ 0) (hdet₂ : B₂.det ≠ 0) (u v : Fin n → ℂ) :
    (u - v) ⬝ᵥ (u - v) - (ivoryMap B₁ B₂ u - ivoryMap B₂ B₁ v) ⬝ᵥ
        (ivoryMap B₁ B₂ u - ivoryMap B₂ B₁ v) =
      (t₂ - t₁) * ((ComplexQuadric.confocal A hA t₁).eval u -
        (ComplexQuadric.confocal A hA t₂).eval v) := by
  have hnorm_u := ivory_norm_sq hB₁ hB₂ hsq₁ hsq₂ hdet₁ u
  have hnorm_v := ivory_norm_sq hB₂ hB₁ hsq₂ hsq₁ hdet₂ v
  have hcross := ivory_dotProduct_eq hB₁ hB₂ hcomm hdet₁ hdet₂ u v
  have hexp (p q : Fin n → ℂ) : (p - q) ⬝ᵥ (p - q) = p ⬝ᵥ p + q ⬝ᵥ q - 2 * (p ⬝ᵥ q) := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm q p]
    ring
  rw [hexp u v, hexp (ivoryMap B₁ B₂ u) (ivoryMap B₂ B₁ v), hnorm_u, hnorm_v, hcross,
    ComplexQuadric.eval_def, ComplexQuadric.eval_def]
  simp only [ComplexQuadric.confocal_quadPart, ComplexQuadric.confocal_linPart,
    ComplexQuadric.confocal_constPart, zero_dotProduct, mul_zero, add_zero]
  ring

/-- **Ivory's theorem (matrix form)**: for corresponding points `u ∈ Q(t₁)` and `v ∈ Q(t₂)`
and their Ivory images `u' = ivoryMap B₁ B₂ u ∈ Q(t₂)` and `v' = ivoryMap B₂ B₁ v ∈ Q(t₁)`, the
complex squared distances `(u - v) ⬝ᵥ (u - v)` and `(u' - v') ⬝ᵥ (u' - v')` are equal. -/
theorem ivory_theorem {n : ℕ} {A B₁ B₂ : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm)
    (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm) (hcomm : B₁ * B₂ = B₂ * B₁) {t₁ t₂ : ℂ}
    (hsq₁ : B₁ ^ 2 = A - t₁ • (1 : Matrix (Fin n) (Fin n) ℂ))
    (hsq₂ : B₂ ^ 2 = A - t₂ • (1 : Matrix (Fin n) (Fin n) ℂ))
    (hdet₁ : B₁.det ≠ 0) (hdet₂ : B₂.det ≠ 0) {u v : Fin n → ℂ}
    (hu : u ∈ (ComplexQuadric.confocal A hA t₁).affineLocus)
    (hv : v ∈ (ComplexQuadric.confocal A hA t₂).affineLocus) :
    (u - v) ⬝ᵥ (u - v) =
      (ivoryMap B₁ B₂ u - ivoryMap B₂ B₁ v) ⬝ᵥ (ivoryMap B₁ B₂ u - ivoryMap B₂ B₁ v) := by
  have h := ivory_sqDist_diff hA hB₁ hB₂ hcomm hsq₁ hsq₂ hdet₁ hdet₂ u v
  rw [ComplexQuadric.mem_affineLocus_iff] at hu hv
  rw [hu, hv, sub_self, mul_zero, sub_eq_zero] at h
  exact h

/-- Explicit coordinate-wise Ivory map `u ↦ fun i ↦ (d₂ i / d₁ i) * u i` for diagonal confocal
quadrics. -/
noncomputable def diagIvoryMap {n : ℕ} (d₁ d₂ u : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ (d₂ i / d₁ i) * u i

/-- Definitional equation for `Geometry.diagIvoryMap`. -/
theorem diagIvoryMap_def {n : ℕ} (d₁ d₂ u : Fin n → ℂ) :
    diagIvoryMap d₁ d₂ u = fun i ↦ (d₂ i / d₁ i) * u i := rfl

private theorem ivoryMap_diagonal {n : ℕ} (d₁ d₂ : Fin n → ℂ) (hd₁ : ∀ i, d₁ i ≠ 0)
    (u : Fin n → ℂ) :
    ivoryMap (Matrix.diagonal d₁) (Matrix.diagonal d₂) u = diagIvoryMap d₁ d₂ u := by
  have hinv : (Matrix.diagonal d₁)⁻¹ = Matrix.diagonal (fun i ↦ (d₁ i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    exact mul_inv_cancel₀ (hd₁ i)
  rw [ivoryMap_def, ivoryMatrix_def, hinv, Matrix.diagonal_mul_diagonal, diagIvoryMap_def]
  ext i
  rw [Matrix.mulVec_diagonal]
  ring

private theorem diagonal_sq_eq {n : ℕ} {a d : Fin n → ℂ} {t : ℂ} (h : ∀ i, d i ^ 2 = a i - t) :
    Matrix.diagonal d ^ 2 = Matrix.diagonal a - t • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [pow_two, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one, ← Matrix.diagonal_smul,
    Matrix.diagonal_sub]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [← pow_two, h i]
  · simp [hij]

/-- `diagIvoryMap d₁ d₂` sends `diagConfocal a t₁` onto `diagConfocal a t₂`. -/
theorem diagIvoryMap_mem_iff {n : ℕ} {a d₁ d₂ : Fin n → ℂ} {t₁ t₂ : ℂ}
    (h₁ : ∀ i, d₁ i ^ 2 = a i - t₁) (h₂ : ∀ i, d₂ i ^ 2 = a i - t₂)
    (hd₁ : ∀ i, d₁ i ≠ 0) (hd₂ : ∀ i, d₂ i ≠ 0) (u : Fin n → ℂ) :
    diagIvoryMap d₁ d₂ u ∈ (ComplexQuadric.diagConfocal a t₂).affineLocus ↔
      u ∈ (ComplexQuadric.diagConfocal a t₁).affineLocus := by
  rw [← ivoryMap_diagonal d₁ d₂ hd₁ u, ComplexQuadric.diagConfocal_def,
    ComplexQuadric.diagConfocal_def]
  exact ivoryMap_mem_confocal_iff (Matrix.isSymm_diagonal a) (Matrix.isSymm_diagonal d₁)
    (Matrix.isSymm_diagonal d₂) (diagonal_sq_eq h₁) (diagonal_sq_eq h₂)
    (by simpa [Matrix.det_diagonal, Finset.prod_ne_zero_iff] using hd₁)
    (by simpa [Matrix.det_diagonal, Finset.prod_ne_zero_iff] using hd₂) u

/-- **Ivory's theorem (diagonal form)** for complex diagonal confocal quadrics. -/
theorem diagIvory_theorem {n : ℕ} {a d₁ d₂ : Fin n → ℂ} {t₁ t₂ : ℂ}
    (h₁ : ∀ i, d₁ i ^ 2 = a i - t₁) (h₂ : ∀ i, d₂ i ^ 2 = a i - t₂)
    (hd₁ : ∀ i, d₁ i ≠ 0) (hd₂ : ∀ i, d₂ i ≠ 0) {u v : Fin n → ℂ}
    (hu : u ∈ (ComplexQuadric.diagConfocal a t₁).affineLocus)
    (hv : v ∈ (ComplexQuadric.diagConfocal a t₂).affineLocus) :
    (u - v) ⬝ᵥ (u - v) =
      (diagIvoryMap d₁ d₂ u - diagIvoryMap d₂ d₁ v) ⬝ᵥ
        (diagIvoryMap d₁ d₂ u - diagIvoryMap d₂ d₁ v) := by
  have hcomm : Matrix.diagonal d₁ * Matrix.diagonal d₂ =
      Matrix.diagonal d₂ * Matrix.diagonal d₁ := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    ring
  rw [← ivoryMap_diagonal d₁ d₂ hd₁ u, ← ivoryMap_diagonal d₂ d₁ hd₂ v]
  exact ivory_theorem (Matrix.isSymm_diagonal a) (Matrix.isSymm_diagonal d₁)
    (Matrix.isSymm_diagonal d₂) hcomm (diagonal_sq_eq h₁) (diagonal_sq_eq h₂)
    (by simpa [Matrix.det_diagonal, Finset.prod_ne_zero_iff] using hd₁)
    (by simpa [Matrix.det_diagonal, Finset.prod_ne_zero_iff] using hd₂) hu hv

/-- Existence of a linear Ivory isomorphism between any two nondegenerate diagonal confocal
quadrics over `ℂ`, preserving squared distances between corresponding pairs. -/
theorem exists_diagIvory_isometry {n : ℕ} (a : Fin n → ℂ) {t₁ t₂ : ℂ}
    (ht₁ : ∀ i, a i - t₁ ≠ 0) (ht₂ : ∀ i, a i - t₂ ≠ 0) :
    ∃ T : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ),
      (∀ u, T u ∈ (ComplexQuadric.diagConfocal a t₂).affineLocus ↔
        u ∈ (ComplexQuadric.diagConfocal a t₁).affineLocus) ∧
      (∀ u v, u ∈ (ComplexQuadric.diagConfocal a t₁).affineLocus →
        v ∈ (ComplexQuadric.diagConfocal a t₂).affineLocus →
        (u - v) ⬝ᵥ (u - v) = (T u - T.symm v) ⬝ᵥ (T u - T.symm v)) := by
  have hsq₁ : ∀ i : Fin n, ∃ w : ℂ, w ^ 2 = a i - t₁ := fun i ↦ by
    obtain ⟨w, hw⟩ := Complex.isSquare (a i - t₁)
    exact ⟨w, by rw [pow_two, hw]⟩
  have hsq₂ : ∀ i : Fin n, ∃ w : ℂ, w ^ 2 = a i - t₂ := fun i ↦ by
    obtain ⟨w, hw⟩ := Complex.isSquare (a i - t₂)
    exact ⟨w, by rw [pow_two, hw]⟩
  choose d₁ hd₁ using hsq₁
  choose d₂ hd₂ using hsq₂
  have hnz₁ : ∀ i, d₁ i ≠ 0 := fun i h ↦ ht₁ i (by rw [← hd₁ i, h]; ring)
  have hnz₂ : ∀ i, d₂ i ≠ 0 := fun i h ↦ ht₂ i (by rw [← hd₂ i, h]; ring)
  refine ⟨{
    toFun := diagIvoryMap d₁ d₂
    map_add' := fun x y ↦ by ext i; simp [diagIvoryMap_def, mul_add]
    map_smul' := fun c x ↦ by ext i; simp [diagIvoryMap_def]; ring
    invFun := diagIvoryMap d₂ d₁
    left_inv := fun x ↦ by ext i; simp only [diagIvoryMap_def]; field_simp [hnz₁ i, hnz₂ i]
    right_inv := fun x ↦ by ext i; simp only [diagIvoryMap_def]; field_simp [hnz₁ i, hnz₂ i]
  }, fun u ↦ diagIvoryMap_mem_iff hd₁ hd₂ hnz₁ hnz₂ u,
    fun u v hu hv ↦ diagIvory_theorem hd₁ hd₂ hnz₁ hnz₂ hu hv⟩

end ConfocalFamily

end Geometry
