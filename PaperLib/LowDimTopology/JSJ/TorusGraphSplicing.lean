module

public import PaperLib.LowDimTopology.DehnSurgery.SlopeDistance
public import TauCeti.GroupTheory.GraphOfGroups.OneEdge
public import Mathlib.GroupTheory.Abelianization.Defs

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

/-!
# JSJ Torus Graph-of-Groups, Slope Gluing, and Mayer-Vietoris Homology

Combinatorial and algebraic framework of Jaco-Shalen-Johannson (JSJ) torus decompositions of
compact orientable irreducible $3$-manifolds via graphs of groups, boundary-torus slope
transport, minimality criteria, and exact Mayer-Vietoris homology, under standard Lean axioms.

## Main declarations
1. **Gluing matrices & slope transport**: `flipGluingMatrix`, `twistGluingMatrix`,
   `plumbingGluingMatrix`, `torusGluingSlopeTransport`, `torusGluingRationalTransport`, and
   `torusGluingSL2Z_slopeTransport_intersection`.
2. **JSJ graph-of-groups & minimality**: `JSJTorusGraph`, `toGraphOfGroups`, `piOne`,
   `jsjSegmentAmalgamEquiv`, `jsjLoopHNNEquiv`, `IsFiberMatchingEdge`, and `IsMinimalJSJGraph`.
3. **Mayer-Vietoris homology & witnesses**: `jsjAbelianizationEquiv`,
   `jsjGraphManifold_mayerVietoris_firstBetti`, `jsjTreeSpliced_torsionCard_eq_natAbs_det`,
   `jsjTreeSpliced_subsingleton_abelianization_of_det_unit`, `KnotExteriorModelGroup`,
   `minimalHomologySphereSpliceDatum`, `nonMinimalFiberMatchingSpliceDatum`, and
   `torsionFiveSpliceDatum`.

## References

* W. H. Jaco and P. B. Shalen, *Seifert fibered spaces in 3-manifolds*, Mem. Amer. Math. Soc. 21
  (1979), no. 220, doi:10.1090/memo/0220.
* K. Johannson, *Homotopy Equivalences of 3-Manifolds with Boundaries*, Lecture Notes in
  Mathematics 761, Springer, Berlin–Heidelberg, 1979, doi:10.1007/bfb0085406.
* J.-P. Serre, *Trees*, Springer, Berlin–Heidelberg, 1980, doi:10.1007/978-3-642-61856-7.
* D. Eisenbud and W. D. Neumann, *Three-Dimensional Link Theory and Invariants of Plane Curve
  Singularities*, Annals of Mathematics Studies 110, Princeton University Press, 1985,
  doi:10.1515/9781400881925.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN 0-521-79540-0.
-/

public section

universe u v w

namespace PaperLib.LowDimTopology.JSJ.TorusGraphSplicing

open TauCeti

/-! ### Section 1: Piece Classification and Torus Gluing Matrices -/

/-- Geometric classification of a piece in a JSJ torus decomposition of a $3$-manifold. -/
inductive JSJPieceKind : Type
  | seifert | atoroidal
  deriving DecidableEq, Repr

/-- Group automorphism of `Multiplicative (ℤ × ℤ)` induced by `A : GL (Fin 2) ℤ`. -/
@[expose] def gluingMulEquiv (A : GL (Fin 2) ℤ) :
    Multiplicative (ℤ × ℤ) ≃* Multiplicative (ℤ × ℤ) :=
  AddEquiv.toMultiplicative (glProdEquiv A).toAddEquiv

/-- Definitional expansion of `gluingMulEquiv`. -/
theorem gluingMulEquiv_def (A : GL (Fin 2) ℤ) :
    gluingMulEquiv A = AddEquiv.toMultiplicative (glProdEquiv A).toAddEquiv := rfl

/-- Action of `gluingMulEquiv A` on `Multiplicative.ofAdd v`. -/
@[simp, grind =] theorem gluingMulEquiv_ofAdd (A : GL (Fin 2) ℤ) (v : ℤ × ℤ) :
    gluingMulEquiv A (Multiplicative.ofAdd v) = Multiplicative.ofAdd (glProdEquiv A v) := rfl

/-- Identity matrix induces the trivial torus automorphism. -/
@[simp, grind =] theorem gluingMulEquiv_one : gluingMulEquiv (1 : GL (Fin 2) ℤ) = .refl _ := by
  ext v <;> simp [gluingMulEquiv_def, glProdEquiv_one]

/-- Multiplicativity of induced torus lattice automorphisms `Φ_{AB} = Φ_A ∘ Φ_B`. -/
@[simp, grind =] theorem gluingMulEquiv_mul (A B : GL (Fin 2) ℤ) :
    gluingMulEquiv (A * B) = (gluingMulEquiv B).trans (gluingMulEquiv A) := by
  ext v <;> simp [gluingMulEquiv_def, glProdEquiv_mul]

/-- Inversion law `(gluingMulEquiv A).symm = gluingMulEquiv A⁻¹`. -/
@[simp, grind =] theorem gluingMulEquiv_symm (A : GL (Fin 2) ℤ) :
    (gluingMulEquiv A).symm = gluingMulEquiv A⁻¹ := by
  ext v <;> simp [gluingMulEquiv_def, glProdEquiv_symm]

/-- The orientation-reversing meridian-longitude flip matrix `!![0, 1; 1, 0]` in `GL₂(ℤ)`. -/
@[expose] def flipGluingMatrix : GL (Fin 2) ℤ where
  val := !![0, 1; 1, 0]; inv := !![0, 1; 1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> decide
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Underlying matrix of `flipGluingMatrix`. -/
@[simp, grind =] theorem flipGluingMatrix_val :
    (flipGluingMatrix : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; 1, 0] := rfl

/-- Flip gluing matrix is an involution (`F * F = 1`). -/
@[simp, grind =] theorem flipGluingMatrix_mul_self :
    flipGluingMatrix * flipGluingMatrix = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Inverse of `flipGluingMatrix` equals itself. -/
@[simp, grind =] theorem flipGluingMatrix_inv :
    flipGluingMatrix⁻¹ = flipGluingMatrix := inv_eq_of_mul_eq_one_right flipGluingMatrix_mul_self

/-- Determinant of `flipGluingMatrix` is `-1`. -/
@[grind =] theorem det_flipGluingMatrix : (flipGluingMatrix.det : ℤ) = -1 := by
  change Matrix.det !![(0 : ℤ), 1; 1, 0] = -1; simp [Matrix.det_fin_two]

/-- Unit determinant of `flipGluingMatrix` is `-1`. -/
@[simp] theorem det_flipGluingMatrix_units :
    flipGluingMatrix.det = -1 := Units.ext det_flipGluingMatrix

/-- Coordinate swap action of `flipGluingMatrix` on `ℤ × ℤ`. -/
@[grind =] theorem glProdEquiv_flipGluingMatrix (v : ℤ × ℤ) :
    glProdEquiv flipGluingMatrix v = (v.2, v.1) := by simp [glProdEquiv_apply, flipGluingMatrix_val]

/-- The orientation-preserving Dehn twist matrix `!![1, n; 0, 1]` in `GL₂(ℤ)`. -/
@[expose] def twistGluingMatrix (n : ℤ) : GL (Fin 2) ℤ where
  val := !![1, n; 0, 1]; inv := !![1, -n; 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Underlying matrix of `twistGluingMatrix n`. -/
@[simp, grind =] theorem twistGluingMatrix_val (n : ℤ) :
    (twistGluingMatrix n : Matrix (Fin 2) (Fin 2) ℤ) = !![1, n; 0, 1] := rfl

/-- Zero Dehn twist equals the identity matrix. -/
@[simp, grind =] theorem twistGluingMatrix_zero : twistGluingMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [twistGluingMatrix_val]

/-- Additivity of Dehn twist matrices: `T_{m+n} = T_m * T_n`. -/
@[simp, grind =] theorem twistGluingMatrix_add (m n : ℤ) :
    twistGluingMatrix (m + n) = twistGluingMatrix m * twistGluingMatrix n := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [twistGluingMatrix_val, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Inverse of `twistGluingMatrix n` is `twistGluingMatrix (-n)`. -/
@[simp, grind =] theorem twistGluingMatrix_inv (n : ℤ) :
    (twistGluingMatrix n)⁻¹ = twistGluingMatrix (-n) := inv_eq_of_mul_eq_one_right <| by
  rw [← twistGluingMatrix_add, add_neg_cancel, twistGluingMatrix_zero]

/-- Determinant of `twistGluingMatrix n` is `1`. -/
@[grind =] theorem det_twistGluingMatrix (n : ℤ) : ((twistGluingMatrix n).det : ℤ) = 1 := by
  change Matrix.det !![(1 : ℤ), n; 0, 1] = 1; simp [Matrix.det_fin_two]

/-- Unit determinant of `twistGluingMatrix n` is `1`. -/
@[simp] theorem det_twistGluingMatrix_units (n : ℤ) :
    (twistGluingMatrix n).det = 1 := Units.ext (det_twistGluingMatrix n)

/-- Linear action of `twistGluingMatrix n` on `ℤ × ℤ`. -/
@[grind =] theorem glProdEquiv_twistGluingMatrix (n : ℤ) (v : ℤ × ℤ) :
    glProdEquiv (twistGluingMatrix n) v = (v.1 + n * v.2, v.2) := by
  simp [glProdEquiv_apply, twistGluingMatrix_val]

/-- The orientation-reversing plumbing matrix `!![0, 1; 1, -e]` in `GL₂(ℤ)` of Euler weight `e`. -/
@[expose] def plumbingGluingMatrix (e : ℤ) : GL (Fin 2) ℤ where
  val := !![0, 1; 1, -e]; inv := !![e, 1; 1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Underlying matrix of `plumbingGluingMatrix e`. -/
@[simp, grind =] theorem plumbingGluingMatrix_val (e : ℤ) :
    (plumbingGluingMatrix e : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; 1, -e] := rfl

/-- Zero-weight plumbing reduces to `flipGluingMatrix`. -/
@[simp, grind =] theorem plumbingGluingMatrix_zero : plumbingGluingMatrix 0 = flipGluingMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [plumbingGluingMatrix_val, flipGluingMatrix_val]

/-- Determinant of `plumbingGluingMatrix e` is `-1`. -/
@[grind =] theorem det_plumbingGluingMatrix (e : ℤ) : ((plumbingGluingMatrix e).det : ℤ) = -1 := by
  change Matrix.det !![(0 : ℤ), 1; 1, -e] = -1; simp [Matrix.det_fin_two]

/-- Unit determinant of `plumbingGluingMatrix e` is `-1`. -/
@[simp] theorem det_plumbingGluingMatrix_units (e : ℤ) :
    (plumbingGluingMatrix e).det = -1 := Units.ext (det_plumbingGluingMatrix e)

/-- Factorization of a plumbing matrix into the flip and a Dehn twist. -/
theorem plumbingGluingMatrix_eq_flip_mul_twist (e : ℤ) :
    plumbingGluingMatrix e = flipGluingMatrix * twistGluingMatrix (-e) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [plumbingGluingMatrix_val, flipGluingMatrix_val,
    twistGluingMatrix_val, Matrix.mul_apply, Fin.sum_univ_two]

/-- Factorization of the inverse of a plumbing matrix as a Dehn twist times the flip. -/
theorem plumbingGluingMatrix_inv_eq_twist_mul_flip (e : ℤ) :
    (plumbingGluingMatrix e)⁻¹ = twistGluingMatrix e * flipGluingMatrix := by
  rw [plumbingGluingMatrix_eq_flip_mul_twist, mul_inv_rev, twistGluingMatrix_inv,
    neg_neg, flipGluingMatrix_inv]

/-- Composing two orientation-reversing plumbing gluings has determinant `1`. -/
theorem det_plumbingGluingMatrix_mul (e₁ e₂ : ℤ) :
    ((plumbingGluingMatrix e₁ * plumbingGluingMatrix e₂).det : ℤ) = 1 := by simp

/-- Explicit matrix entries for the composition of two consecutive plumbing gluings. -/
theorem plumbingGluingMatrix_mul_val (e₁ e₂ : ℤ) :
    ((plumbingGluingMatrix e₁ * plumbingGluingMatrix e₂ : GL (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = !![1, -e₂; -e₁, 1 + e₁ * e₂] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [plumbingGluingMatrix_val, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Section 2: Slope Transport and Intersection Form Equivariance -/

/-- The bijection on primitive slopes `Slope (ℤ × ℤ)` induced by `A : GL (Fin 2) ℤ`. -/
@[expose] def torusGluingSlopeTransport (A : GL (Fin 2) ℤ) : Slope (ℤ × ℤ) ≃ Slope (ℤ × ℤ) :=
  Slope.congr (glProdEquiv A)

theorem torusGluingSlopeTransport_def (A : GL (Fin 2) ℤ) :
    torusGluingSlopeTransport A = Slope.congr (glProdEquiv A) := rfl

@[simp, grind =] theorem torusGluingSlopeTransport_apply (A : GL (Fin 2) ℤ) (s : Slope (ℤ × ℤ)) :
    torusGluingSlopeTransport A s = A • s := (Slope.smul_def A s).symm

@[grind =] theorem torusGluingSlopeTransport_one (s : Slope (ℤ × ℤ)) :
    torusGluingSlopeTransport 1 s = s := by simp

@[grind =] theorem torusGluingSlopeTransport_comp (B A : GL (Fin 2) ℤ) (s : Slope (ℤ × ℤ)) :
    torusGluingSlopeTransport (B * A) s =
      torusGluingSlopeTransport B (torusGluingSlopeTransport A s) := by simp [mul_smul]

@[simp, grind =] theorem torusGluingSlopeTransport_symm (A : GL (Fin 2) ℤ) :
    (torusGluingSlopeTransport A).symm = torusGluingSlopeTransport A⁻¹ := by
  ext s; simp [torusGluingSlopeTransport_def, Slope.congr_symm, glProdEquiv_symm]

/-- The Möbius bijection on extended rationals `OnePoint ℚ` induced by `A : GL (Fin 2) ℤ`. -/
@[expose] def torusGluingRationalTransport (A : GL (Fin 2) ℤ) : OnePoint ℚ ≃ OnePoint ℚ where
  toFun := glMobius A; invFun := glMobius A⁻¹
  left_inv _ := by rw [← glMobius_mul, inv_mul_cancel, glMobius_one]
  right_inv _ := by rw [← glMobius_mul, mul_inv_cancel, glMobius_one]

theorem torusGluingRationalTransport_def (A : GL (Fin 2) ℤ) :
    (torusGluingRationalTransport A : OnePoint ℚ → OnePoint ℚ) = glMobius A := rfl

@[simp, grind =] theorem torusGluingRationalTransport_apply (A : GL (Fin 2) ℤ) (x : OnePoint ℚ) :
    torusGluingRationalTransport A x = glMobius A x := rfl

@[grind =] theorem torusGluingRationalTransport_one (x : OnePoint ℚ) :
    torusGluingRationalTransport 1 x = x := glMobius_one x

@[grind =] theorem torusGluingRationalTransport_comp (B A : GL (Fin 2) ℤ) (x : OnePoint ℚ) :
    torusGluingRationalTransport (B * A) x =
      torusGluingRationalTransport B (torusGluingRationalTransport A x) := glMobius_mul B A x

@[simp, grind =] theorem torusGluingRationalTransport_symm (A : GL (Fin 2) ℤ) :
    (torusGluingRationalTransport A).symm = torusGluingRationalTransport A⁻¹ := rfl

/-- Intertwining of slope transport and Möbius transport under `TauCeti.slopeEquivStd`. -/
@[grind =] theorem slopeEquivStd_torusGluingSlopeTransport (A : GL (Fin 2) ℤ)
    (s : Slope (ℤ × ℤ)) : slopeEquivStd (torusGluingSlopeTransport A s) =
      torusGluingRationalTransport A (slopeEquivStd s) := by
  simpa only [torusGluingSlopeTransport_apply, torusGluingRationalTransport_apply] using
    slopeEquivStd_smul A s

/-- Any orientation-preserving `A : GL₂(ℤ)` (`det = 1`) lifts to `SL₂(ℤ)`. -/
theorem exists_SL2Z_of_det_one (A : GL (Fin 2) ℤ) (hdet : A.det = 1) :
    ∃ S : Matrix.SpecialLinearGroup (Fin 2) ℤ, S.toGL = A :=
  ⟨⟨(A : Matrix (Fin 2) (Fin 2) ℤ), by
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using congrArg Units.val hdet⟩, by ext; rfl⟩

/-- Any orientation-reversing `A : GL₂(ℤ)` (`det = -1`) factors as `S.toGL * flipGluingMatrix`. -/
theorem exists_SL2Z_mul_flip_of_det_neg_one (A : GL (Fin 2) ℤ) (hdet : A.det = -1) :
    ∃ S : Matrix.SpecialLinearGroup (Fin 2) ℤ, A = S.toGL * flipGluingMatrix := by
  obtain ⟨S, hS⟩ := exists_SL2Z_of_det_one (A * flipGluingMatrix)
    (by rw [map_mul, hdet, det_flipGluingMatrix_units]; norm_num)
  exact ⟨S, by rw [hS, mul_assoc, flipGluingMatrix_mul_self, mul_one]⟩

/-- Every `S : SL₂(ℤ)` preserves the signed symplectic intersection pairing on `ℤ × ℤ`. -/
theorem symplecticProd_glProdEquiv_of_SL2Z (S : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (v w : ℤ × ℤ) : symplecticProd (glProdEquiv S.toGL v) (glProdEquiv S.toGL w) =
      symplecticProd v w := by
  rw [symplecticProd_glProdEquiv, show (S.toGL.det : ℤ) = 1 from S.prop, one_mul]

/-- Every orientation-reversing gluing matrix (`det = -1`) negates the signed symplectic pairing. -/
theorem symplecticProd_glProdEquiv_of_det_neg_one (A : GL (Fin 2) ℤ) (hdet : A.det = -1)
    (v w : ℤ × ℤ) : symplecticProd (glProdEquiv A v) (glProdEquiv A w) = -symplecticProd v w := by
  rw [symplecticProd_glProdEquiv, (by simpa using congrArg Units.val hdet : (A.det : ℤ) = -1),
    neg_one_mul]

/-- Slope distance invariance, symplectic scaling by `det(A)`, Möbius intertwining, `SL₂(ℤ)` lift
(`det = 1`), and `SL₂(ℤ) * flipGluingMatrix` factorization (`det = -1`) for torus gluings. -/
theorem torusGluingSL2Z_slopeTransport_intersection (A : GL (Fin 2) ℤ) : (∀ s₁ s₂ : Slope (ℤ × ℤ),
      Slope.distance (torusGluingSlopeTransport A s₁) (torusGluingSlopeTransport A s₂) =
        Slope.distance s₁ s₂) ∧
    (∀ v w : ℤ × ℤ,
      symplecticProd (glProdEquiv A v) (glProdEquiv A w) = (A.det : ℤ) * symplecticProd v w) ∧
    (∀ s : Slope (ℤ × ℤ),
      slopeEquivStd (torusGluingSlopeTransport A s) = glMobius A (slopeEquivStd s)) ∧
    ((A.det = 1 → ∃ S : Matrix.SpecialLinearGroup (Fin 2) ℤ, S.toGL = A ∧ ∀ v w : ℤ × ℤ,
        symplecticProd (glProdEquiv A v) (glProdEquiv A w) = symplecticProd v w) ∧
     (A.det = -1 → ∃ S : Matrix.SpecialLinearGroup (Fin 2) ℤ, A = S.toGL * flipGluingMatrix ∧
        ∀ v w : ℤ × ℤ,
          symplecticProd (glProdEquiv A v) (glProdEquiv A w) = -symplecticProd v w)) :=
  ⟨fun s₁ s₂ ↦ by simpa only [torusGluingSlopeTransport_apply] using Slope.distance_smul A s₁ s₂,
    symplecticProd_glProdEquiv A, slopeEquivStd_torusGluingSlopeTransport A,
    fun hdet ↦ let ⟨S, hS⟩ := exists_SL2Z_of_det_one A hdet
      ⟨S, hS, fun v w ↦ by rw [← hS]; exact symplecticProd_glProdEquiv_of_SL2Z S v w⟩,
    fun hdet ↦ let ⟨S, hS⟩ := exists_SL2Z_mul_flip_of_det_neg_one A hdet
      ⟨S, hS, symplecticProd_glProdEquiv_of_det_neg_one A hdet⟩⟩

/-! ### Section 3: Combinatorial JSJ Torus Graph-of-Groups Data -/

/-- Combinatorial and group-theoretic structure of a JSJ torus decomposition of an orientable
$3$-manifold: Serre graph, orientation, piece types, vertex groups, injective $\mathbb{Z}^2$
boundary homomorphisms, orientation-reversing gluing matrices, and Seifert regular fiber slopes. -/
structure JSJTorusGraph where
  /-- Underlying Serre graph. -/ graph : SerreGraph.{u, v}
  /-- Dart orientation subset. -/ dartOrientation : Set graph.E
  /-- Orientation condition choosing one dart per geometric edge. -/
  isOrientation : graph.IsOrientation dartOrientation
  /-- Seifert or atoroidal classification per vertex. -/ pieceKind : graph.V → JSJPieceKind
  /-- Vertex piece fundamental groups. -/ vertexGroup : graph.V → Type w
  [instGroupVertexGroup : ∀ a, Group (vertexGroup a)]
  /-- Peripheral `ℤ²` boundary homomorphisms. -/
  boundaryHom : ∀ e : graph.E, Multiplicative (ℤ × ℤ) →* vertexGroup (graph.src e)
  /-- Injectivity of every peripheral boundary homomorphism. -/
  boundaryHom_injective : ∀ e, Function.Injective (boundaryHom e)
  /-- `GL₂(ℤ)` torus gluing matrices. -/ gluingMatrix : graph.E → GL (Fin 2) ℤ
  /-- Orientation-reversing determinant condition `det M_e = -1`. -/
  det_gluingMatrix : ∀ e, (gluingMatrix e).det = -1
  /-- Reversal compatibility `M_{rev e} = M_e⁻¹`. -/
  gluingMatrix_rev : ∀ e, gluingMatrix (graph.rev e) = (gluingMatrix e)⁻¹
  /-- Regular fiber slope on `ℤ²` at Seifert-fibered pieces. -/
  fiberSlope : ∀ e : graph.E, pieceKind (graph.src e) = .seifert → Slope (ℤ × ℤ)

namespace JSJTorusGraph

attribute [instance] instGroupVertexGroup
variable (D : JSJTorusGraph.{u, v, w})

/-- The Bass-Serre graph of groups associated to a JSJ torus graph `D`. -/
@[expose] noncomputable def toGraphOfGroups : GraphOfGroups.{u, v, w, 0} D.graph where
  vertexGroup := D.vertexGroup; edgeGroup _ := Multiplicative (ℤ × ℤ)
  ω e := let _ := Classical.propDecidable (e ∈ D.dartOrientation)
    let ω₀ : Multiplicative (ℤ × ℤ) →* D.vertexGroup (D.graph.tgt e) :=
      (MulEquiv.cast (M := D.vertexGroup) (D.graph.src_rev e)).toMonoidHom.comp
        (D.boundaryHom (D.graph.rev e))
    if e ∈ D.dartOrientation then ω₀.comp (gluingMulEquiv (D.gluingMatrix e)).toMonoidHom else ω₀
  ω_injective e := by
    have hinj := (MulEquiv.cast (M := D.vertexGroup) (D.graph.src_rev e)).injective.comp
      (D.boundaryHom_injective (D.graph.rev e))
    dsimp only; split_ifs <;> [exact hinj.comp (gluingMulEquiv _).injective; exact hinj]

@[simp] theorem toGraphOfGroups_vertexGroup : D.toGraphOfGroups.vertexGroup = D.vertexGroup := rfl

@[simp] theorem toGraphOfGroups_edgeGroup (y : D.graph.GeomEdge) :
    D.toGraphOfGroups.edgeGroup y = Multiplicative (ℤ × ℤ) := rfl

private theorem cast_boundaryHom_src_rev (e : D.graph.E) (c : Multiplicative (ℤ × ℤ)) :
    MulEquiv.cast (M := D.vertexGroup) (D.graph.src_rev e) (D.boundaryHom (D.graph.rev e) c) =
      D.boundaryHom (D.graph.rev e) c := by rw [MulEquiv.cast_apply]; exact eq_of_heq (cast_heq _ _)

/-- Target edge map `ω_e` on oriented darts `e ∈ D.dartOrientation`. -/
theorem toGraphOfGroups_ω_of_mem {e : D.graph.E} (he : e ∈ D.dartOrientation)
    (c : Multiplicative (ℤ × ℤ)) : D.toGraphOfGroups.ω e c =
      D.boundaryHom (D.graph.rev e) (gluingMulEquiv (D.gluingMatrix e) c) := by
  dsimp only [toGraphOfGroups]; simp only [he, ↓reduceIte]; exact D.cast_boundaryHom_src_rev e _

/-- Target edge map `ω_e` on reverse darts `e ∉ D.dartOrientation`. -/
theorem toGraphOfGroups_ω_of_notMem {e : D.graph.E} (he : e ∉ D.dartOrientation)
    (c : Multiplicative (ℤ × ℤ)) : D.toGraphOfGroups.ω e c = D.boundaryHom (D.graph.rev e) c := by
  dsimp only [toGraphOfGroups]; simp only [he, ↓reduceIte]; exact D.cast_boundaryHom_src_rev e c

private theorem cast_boundaryHom_rev_rev (e : D.graph.E) (c : Multiplicative (ℤ × ℤ)) :
    MulEquiv.cast (M := D.vertexGroup) (D.graph.tgt_rev e)
        (D.boundaryHom (D.graph.rev (D.graph.rev e)) c) = D.boundaryHom e c := by
  have key : ∀ (f : D.graph.E) (hf : f = e),
      MulEquiv.cast (M := D.vertexGroup) (congrArg D.graph.src hf) (D.boundaryHom f c) =
        D.boundaryHom e c := by rintro _ rfl; rfl
  exact key (D.graph.rev (D.graph.rev e)) (D.graph.rev_rev e)

/-- Source edge map `α_e` on oriented darts `e ∈ D.dartOrientation`. -/
theorem toGraphOfGroups_α_of_mem {e : D.graph.E} (he : e ∈ D.dartOrientation)
    (c : Multiplicative (ℤ × ℤ)) : D.toGraphOfGroups.α e c = D.boundaryHom e c := by
  rw [GraphOfGroups.α_apply D.toGraphOfGroups e c]
  change MulEquiv.cast (M := D.vertexGroup) (D.graph.tgt_rev e)
      (D.toGraphOfGroups.ω (D.graph.rev e) c) = D.boundaryHom e c
  rw [D.toGraphOfGroups_ω_of_notMem (D.isOrientation.rev_notMem_of_mem D.graph e he) c]
  exact D.cast_boundaryHom_rev_rev e c

/-- Source edge map `α_e` on reverse darts `e ∉ D.dartOrientation`. -/
theorem toGraphOfGroups_α_of_notMem {e : D.graph.E} (he : e ∉ D.dartOrientation)
    (c : Multiplicative (ℤ × ℤ)) :
    D.toGraphOfGroups.α e c = D.boundaryHom e (gluingMulEquiv (D.gluingMatrix e)⁻¹ c) := by
  rw [GraphOfGroups.α_apply D.toGraphOfGroups e c]
  change MulEquiv.cast (M := D.vertexGroup) (D.graph.tgt_rev e)
      (D.toGraphOfGroups.ω (D.graph.rev e) c) = _
  rw [D.toGraphOfGroups_ω_of_mem ((D.isOrientation.mem_rev_iff D.graph e).mpr he) c,
    D.gluingMatrix_rev e]; exact D.cast_boundaryHom_rev_rev e _

/-- The Bass-Serre fundamental group `π₁(D, T)` of a JSJ torus graph of groups relative to `T`. -/
abbrev piOne (T : Set D.graph.E) : Type (max u v w) := GraphOfGroups.π₁Tree D.toGraphOfGroups T

/-- Canonical inclusion of the vertex piece group `D.vertexGroup v` into `D.piOne T`. -/
noncomputable def vertexIncl (T : Set D.graph.E) (v : D.graph.V) : D.vertexGroup v →* D.piOne T :=
  GraphOfGroups.π₁Tree.of (𝔸 := D.toGraphOfGroups) T v

theorem vertexIncl_def (T : Set D.graph.E) (v : D.graph.V) :
    D.vertexIncl T v = GraphOfGroups.π₁Tree.of (𝔸 := D.toGraphOfGroups) T v := by rfl

/-- The Bass-Serre stable letter associated to a dart `e` in `D.piOne T`. -/
noncomputable def stableLetter (T : Set D.graph.E) (e : D.graph.E) : D.piOne T :=
  GraphOfGroups.π₁Tree.edge (𝔸 := D.toGraphOfGroups) T e

theorem stableLetter_def (T : Set D.graph.E) (e : D.graph.E) :
    D.stableLetter T e = GraphOfGroups.π₁Tree.edge (𝔸 := D.toGraphOfGroups) T e := by rfl

@[simp, grind =] theorem stableLetter_rev (T : Set D.graph.E) (e : D.graph.E) :
    D.stableLetter T (D.graph.rev e) = (D.stableLetter T e)⁻¹ := by
  simpa only [stableLetter_def] using
    GraphOfGroups.π₁Tree.edge_rev (𝔸 := D.toGraphOfGroups) (T := T) e

@[simp, grind =] theorem stableLetter_eq_one {T : Set D.graph.E} {e : D.graph.E} (he : e ∈ T) :
    D.stableLetter T e = 1 := by
  simpa only [stableLetter_def] using GraphOfGroups.π₁Tree.edge_eq_one (𝔸 := D.toGraphOfGroups) he

/-- The Bass-Serre HNN-type torus gluing relation holds for every dart `e : D.graph.E`. -/
theorem piOne_hnn_gluing_rel (T : Set D.graph.E) (e : D.graph.E) (v : Multiplicative (ℤ × ℤ)) :
    D.stableLetter T e *
        D.vertexIncl T (D.graph.tgt e)
          (D.boundaryHom (D.graph.rev e) (gluingMulEquiv (D.gluingMatrix e) v)) *
        (D.stableLetter T e)⁻¹ = D.vertexIncl T (D.graph.src e) (D.boundaryHom e v) := by
  simp only [stableLetter_def, vertexIncl_def]
  by_cases he : e ∈ D.dartOrientation
  · have hrel := GraphOfGroups.π₁Tree.edge_mul_of_ω_mul_edge_inv
      (𝔸 := D.toGraphOfGroups) (T := T) e v
    rwa [D.toGraphOfGroups_ω_of_mem he v, D.toGraphOfGroups_α_of_mem he v] at hrel
  · have hrel := GraphOfGroups.π₁Tree.edge_mul_of_ω_mul_edge_inv
      (𝔸 := D.toGraphOfGroups) (T := T) e (gluingMulEquiv (D.gluingMatrix e) v)
    rwa [D.toGraphOfGroups_ω_of_notMem he, D.toGraphOfGroups_α_of_notMem he, ← gluingMulEquiv_symm,
      MulEquiv.symm_apply_apply] at hrel

/-- Along any tree dart `e ∈ T`, `boundaryHom e v` matches `boundaryHom (rev e) (M_e • v)`. -/
theorem piOne_tree_gluing_rel (T : Set D.graph.E) {e : D.graph.E} (he : e ∈ T)
    (v : Multiplicative (ℤ × ℤ)) : D.vertexIncl T (D.graph.tgt e)
        (D.boundaryHom (D.graph.rev e) (gluingMulEquiv (D.gluingMatrix e) v)) =
      D.vertexIncl T (D.graph.src e) (D.boundaryHom e v) := by
  have hrel := D.piOne_hnn_gluing_rel T e v
  rwa [D.stableLetter_eq_one he, one_mul, inv_one, mul_one] at hrel

end JSJTorusGraph

/-! ### Section 4: One-Edge JSJ Amalgamated Product and HNN Extension Equivalences -/

section Segment
open GraphOfGroups (π₁Tree)

variable {A B : Type w} [instA : Group A] [instB : Group B]
  (kA kB : JSJPieceKind) (f : Multiplicative (ℤ × ℤ) →* A) (g : Multiplicative (ℤ × ℤ) →* B)
  (hf : Function.Injective f) (hg : Function.Injective g) (M : GL (Fin 2) ℤ) (hM : M.det = -1)
  (sA : kA = .seifert → Slope (ℤ × ℤ)) (sB : kB = .seifert → Slope (ℤ × ℤ))

/-- Local `Group` instance on segment vertex groups `cond b B A`. -/
local instance instGroupBoolCond : ∀ b : SerreGraph.segment.V, Group (cond b B A) :=
  Bool.rec (motive := fun b ↦ Group (cond b B A)) instA instB

/-- Construct a one-edge segment JSJ torus graph gluing `A` and `B` along `f`, `g` via `M`. -/
abbrev jsjSegmentGraph : JSJTorusGraph.{0, 0, w} where
  graph := SerreGraph.segment; dartOrientation := {false}
  isOrientation := by
    rw [SerreGraph.isOrientation_iff]
    rintro (_ | _) <;> simp only [SerreGraph.segment_rev, Bool.not_false, Bool.not_true]
    · exact ⟨fun _ h ↦ Bool.noConfusion (Set.mem_singleton_iff.mp h), fun _ ↦ Set.mem_singleton _⟩
    · exact ⟨fun h ↦ Bool.noConfusion (Set.mem_singleton_iff.mp h),
        fun h ↦ absurd (Set.mem_singleton false) h⟩
  pieceKind b := cond b kB kA; vertexGroup b := cond b B A
  instGroupVertexGroup b := instGroupBoolCond b
  boundaryHom | false => f | true => g; boundaryHom_injective | false => hf | true => hg
  gluingMatrix | false => M | true => M⁻¹
  det_gluingMatrix | false => hM | true => by simp [hM]
  gluingMatrix_rev | false => rfl | true => by simp [SerreGraph.segment_rev]
  fiberSlope | false => sA | true => sB

/-- The Bass-Serre fundamental group of a one-edge segment JSJ graph is canonically isomorphic to
Mathlib's amalgamated free product `Monoid.PushoutI`. -/
noncomputable def jsjSegmentAmalgamEquiv {T : Set SerreGraph.segment.E} (hT : T.Nonempty) :
    (jsjSegmentGraph kA kB f g hf hg M hM sA sB).piOne T ≃*
      Monoid.PushoutI (GraphOfGroups.segmentMaps f (g.comp (gluingMulEquiv M).toMonoidHom)
        hf (hg.comp (gluingMulEquiv M).injective)) := by
  let D := jsjSegmentGraph kA kB f g hf hg M hM sA sB
  let g' := g.comp (gluingMulEquiv M).toMonoidHom
  have hg' : Function.Injective g' := hg.comp (gluingMulEquiv M).injective
  let 𝔸 := GraphOfGroups.segment f g' hf hg'
  have hω : ∀ e c, D.toGraphOfGroups.ω e c = 𝔸.ω e c := fun e c ↦ match e with
    | false => D.toGraphOfGroups_ω_of_mem (e := false) (Set.mem_singleton false) c
    | true => D.toGraphOfGroups_ω_of_notMem (e := true)
        (fun h ↦ Bool.noConfusion (Set.mem_singleton_iff.mp h)) c
  have hα : ∀ e c, D.toGraphOfGroups.α e c = 𝔸.α e c := by
    rintro (_ | _) c
    · rw [D.toGraphOfGroups_α_of_mem (e := false) (Set.mem_singleton false) c,
        GraphOfGroups.segment_α_false]; rfl
    · rw [D.toGraphOfGroups_α_of_notMem (e := true)
        (fun h ↦ Bool.noConfusion (Set.mem_singleton_iff.mp h)) c]
      dsimp only [D]; rw [inv_inv, GraphOfGroups.segment_α_true]; rfl
  let toSeg : D.piOne T →* π₁Tree 𝔸 T := π₁Tree.lift (π₁Tree.of (𝔸 := 𝔸) T)
    (π₁Tree.edge (𝔸 := 𝔸) T) (fun _ he ↦ π₁Tree.edge_eq_one he) (π₁Tree.edge_rev (𝔸 := 𝔸))
    fun e c ↦ by
      let c' : Multiplicative (ℤ × ℤ) := c
      change _ * π₁Tree.of (𝔸 := 𝔸) T _ (D.toGraphOfGroups.ω e c') * _ =
        π₁Tree.of (𝔸 := 𝔸) T _ (D.toGraphOfGroups.α e c')
      rw [hω e c', hα e c']; exact π₁Tree.edge_mul_of_ω_mul_edge_inv (𝔸 := 𝔸) e c'
  let ofSeg : π₁Tree 𝔸 T →* D.piOne T := π₁Tree.lift (π₁Tree.of (𝔸 := D.toGraphOfGroups) T)
    (π₁Tree.edge (𝔸 := D.toGraphOfGroups) T) (fun _ he ↦ π₁Tree.edge_eq_one he)
    (π₁Tree.edge_rev (𝔸 := D.toGraphOfGroups)) fun e c ↦ by
      let c' : Multiplicative (ℤ × ℤ) := c
      change _ * D.vertexIncl T _ (𝔸.ω e c') * _ = D.vertexIncl T _ (𝔸.α e c')
      rw [← hω e c', ← hα e c']
      exact π₁Tree.edge_mul_of_ω_mul_edge_inv (𝔸 := D.toGraphOfGroups) e c'
  refine (MonoidHom.toMulEquiv toSeg ofSeg
    (π₁Tree.hom_ext
      (fun _ ↦ by ext; dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply, toSeg, ofSeg]
                  erw [π₁Tree.lift_of, π₁Tree.lift_of]; rfl)
      (fun _ ↦ by dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply, toSeg, ofSeg]
                  erw [π₁Tree.lift_edge, π₁Tree.lift_edge]))
    (π₁Tree.hom_ext
      (fun _ ↦ by ext; dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply, toSeg, ofSeg]
                  erw [π₁Tree.lift_of, π₁Tree.lift_of]; rfl)
      (fun _ ↦ by dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply, toSeg, ofSeg]
                  erw [π₁Tree.lift_edge, π₁Tree.lift_edge]))).trans
    (π₁Tree.equivPushoutI f g' hf hg' hT)

/-- Image of `vertexIncl` under `jsjSegmentAmalgamEquiv`. -/
theorem jsjSegmentAmalgamEquiv_vertexIncl {T : Set SerreGraph.segment.E} (hT : T.Nonempty)
    (b : SerreGraph.segment.V) (a : (jsjSegmentGraph kA kB f g hf hg M hM sA sB).vertexGroup b) :
    jsjSegmentAmalgamEquiv kA kB f g hf hg M hM sA sB hT
        ((jsjSegmentGraph kA kB f g hf hg M hM sA sB).vertexIncl T b a) =
      Monoid.PushoutI.of b a := by
  dsimp only [jsjSegmentAmalgamEquiv, MulEquiv.trans_apply, JSJTorusGraph.vertexIncl]
  rw [MonoidHom.toMulEquiv_apply]
  exact (congrArg _ (π₁Tree.lift_of (𝔸 := (jsjSegmentGraph kA kB f g hf hg M hM sA
    sB).toGraphOfGroups) _ _ _ _ _ b a)).trans (π₁Tree.equivPushoutI_of hT b a)

/-- Image of `stableLetter` under `jsjSegmentAmalgamEquiv`. -/
theorem jsjSegmentAmalgamEquiv_stableLetter {T : Set SerreGraph.segment.E}
    (hT : T.Nonempty) (e : SerreGraph.segment.E) :
    jsjSegmentAmalgamEquiv kA kB f g hf hg M hM sA sB hT
        ((jsjSegmentGraph kA kB f g hf hg M hM sA sB).stableLetter T e) = 1 := by
  dsimp only [jsjSegmentAmalgamEquiv, MulEquiv.trans_apply, JSJTorusGraph.stableLetter]
  rw [MonoidHom.toMulEquiv_apply]
  exact (congrArg _ (π₁Tree.lift_edge (𝔸 := (jsjSegmentGraph kA kB f g hf hg M hM sA
    sB).toGraphOfGroups) _ _ _ _ _ e)).trans (π₁Tree.equivPushoutI_edge hT e)

/-- Both piece fundamental groups embed injectively into the fundamental group of a segment. -/
theorem jsjSegment_vertexIncl_injective {T : Set SerreGraph.segment.E} (hT : T.Nonempty)
    (b : SerreGraph.segment.V) :
    Function.Injective ((jsjSegmentGraph kA kB f g hf hg M hM sA sB).vertexIncl T b) := by
  intro x y hxy
  have hpush := congrArg (jsjSegmentAmalgamEquiv kA kB f g hf hg M hM sA sB hT) hxy
  rw [jsjSegmentAmalgamEquiv_vertexIncl, jsjSegmentAmalgamEquiv_vertexIncl] at hpush
  let g' := g.comp (gluingMulEquiv M).toMonoidHom
  have hg' := hg.comp (gluingMulEquiv M).injective
  apply π₁Tree.of_injective_segment (f := f) (g := g') (hf := hf) (hg := hg') hT b
  apply (π₁Tree.equivPushoutI f g' hf hg' hT).injective
  erw [π₁Tree.equivPushoutI_of, π₁Tree.equivPushoutI_of]; exact hpush

end Segment

section Loop
open GraphOfGroups (π₁Tree)

variable {G : Type w} [Group G] (k : JSJPieceKind) (f g : Multiplicative (ℤ × ℤ) →* G)
  (hf : Function.Injective f) (hg : Function.Injective g) (M : GL (Fin 2) ℤ) (hM : M.det = -1)
  (s₀ s₁ : k = .seifert → Slope (ℤ × ℤ))

/-- Construct a one-edge loop JSJ torus graph gluing two boundary tori of `G` via `M`. -/
abbrev jsjLoopGraph : JSJTorusGraph.{0, 0, w} where
  graph := SerreGraph.rose Unit; dartOrientation := {e | e.2 = true}
  isOrientation := SerreGraph.rose_isOrientation Unit; pieceKind _ := k; vertexGroup _ := G
  boundaryHom | (_, true) => f | (_, false) => g
  boundaryHom_injective | (_, true) => hf | (_, false) => hg
  gluingMatrix | (_, true) => M | (_, false) => M⁻¹
  det_gluingMatrix | (_, true) => hM | (_, false) => by simp [hM]
  gluingMatrix_rev | (_, true) => rfl | (_, false) => by simp [SerreGraph.rose_rev]
  fiberSlope | (_, true) => s₀ | (_, false) => s₁

/-- The Bass-Serre fundamental group of a one-edge loop JSJ graph is canonically isomorphic to
Mathlib's HNN extension `HNNExtension`. -/
noncomputable def jsjLoopHNNEquiv : (jsjLoopGraph k f g hf hg M hM s₀ s₁).piOne ∅ ≃*
      HNNExtension G f.range (g.comp (gluingMulEquiv M).toMonoidHom).range
        (GraphOfGroups.loopEquiv f (g.comp (gluingMulEquiv M).toMonoidHom)
          hf (hg.comp (gluingMulEquiv M).injective)) := by
  let D := jsjLoopGraph k f g hf hg M hM s₀ s₁; let g' := g.comp (gluingMulEquiv M).toMonoidHom
  have hg' : Function.Injective g' := hg.comp (gluingMulEquiv M).injective
  let 𝔸 := GraphOfGroups.loop f g' hf hg'
  have hω : ∀ e c, D.toGraphOfGroups.ω e c = 𝔸.ω e c := by
    rintro ⟨⟨⟩, _ | _⟩ c
    · exact D.toGraphOfGroups_ω_of_notMem (e := ((), false)) (fun h ↦ Bool.noConfusion h) c
    · exact D.toGraphOfGroups_ω_of_mem (e := ((), true)) rfl c
  have hα : ∀ e c, D.toGraphOfGroups.α e c = 𝔸.α e c := by
    rintro ⟨⟨⟩, _ | _⟩ c
    · rw [D.toGraphOfGroups_α_of_notMem (e := ((), false)) (fun h ↦ Bool.noConfusion h) c]
      dsimp only [D]; rw [inv_inv, GraphOfGroups.loop_α_false]; rfl
    · rw [D.toGraphOfGroups_α_of_mem (e := ((), true)) rfl c, GraphOfGroups.loop_α_true]; rfl
  let toLoop : D.piOne ∅ →* π₁Tree 𝔸 ∅ := π₁Tree.lift (π₁Tree.of (𝔸 := 𝔸) ∅)
    (π₁Tree.edge (𝔸 := 𝔸) ∅) (fun _ he ↦ he.elim) (π₁Tree.edge_rev (𝔸 := 𝔸) (T := ∅))
    fun e c ↦ by
      let c' : Multiplicative (ℤ × ℤ) := c
      change _ * π₁Tree.of (𝔸 := 𝔸) ∅ _ (D.toGraphOfGroups.ω e c') * _ =
        π₁Tree.of (𝔸 := 𝔸) ∅ _ (D.toGraphOfGroups.α e c')
      rw [hω e c', hα e c']; exact π₁Tree.edge_mul_of_ω_mul_edge_inv (𝔸 := 𝔸) e c'
  let ofLoop : π₁Tree 𝔸 ∅ →* D.piOne ∅ := π₁Tree.lift (π₁Tree.of (𝔸 := D.toGraphOfGroups) ∅)
    (π₁Tree.edge (𝔸 := D.toGraphOfGroups) ∅) (fun _ he ↦ he.elim)
    (π₁Tree.edge_rev (𝔸 := D.toGraphOfGroups)) fun e c ↦ by
      let c' : Multiplicative (ℤ × ℤ) := c
      change _ * D.vertexIncl ∅ _ (𝔸.ω e c') * _ = D.vertexIncl ∅ _ (𝔸.α e c')
      rw [← hω e c', ← hα e c']
      exact π₁Tree.edge_mul_of_ω_mul_edge_inv (𝔸 := D.toGraphOfGroups) e c'
  refine (MonoidHom.toMulEquiv toLoop ofLoop
    (π₁Tree.hom_ext
      (fun _ ↦ by ext; dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply, toLoop, ofLoop]
                  erw [π₁Tree.lift_of, π₁Tree.lift_of]; rfl)
      (fun _ ↦ by dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply, toLoop, ofLoop]
                  erw [π₁Tree.lift_edge, π₁Tree.lift_edge]))
    (π₁Tree.hom_ext
      (fun _ ↦ by ext; dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply, toLoop, ofLoop]
                  erw [π₁Tree.lift_of, π₁Tree.lift_of]; rfl)
      (fun _ ↦ by dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply, toLoop, ofLoop]
                  erw [π₁Tree.lift_edge, π₁Tree.lift_edge]))).trans
    (π₁Tree.equivHNNExtension f g' hf hg')

/-- Image of `vertexIncl` under `jsjLoopHNNEquiv`. -/
theorem jsjLoopHNNEquiv_vertexIncl (a : G) : jsjLoopHNNEquiv k f g hf hg M hM s₀ s₁
        ((jsjLoopGraph k f g hf hg M hM s₀ s₁).vertexIncl ∅ () a) = HNNExtension.of a := by
  dsimp only [jsjLoopHNNEquiv, MulEquiv.trans_apply, JSJTorusGraph.vertexIncl]
  rw [MonoidHom.toMulEquiv_apply]
  exact (congrArg _ (π₁Tree.lift_of (𝔸 := (jsjLoopGraph k f g hf hg M hM s₀
    s₁).toGraphOfGroups) _ _ _ _ _ () a)).trans (π₁Tree.equivHNNExtension_of _ _ _ _ a)

/-- Image of the forward stable letter `((), false)` under `jsjLoopHNNEquiv`. -/
theorem jsjLoopHNNEquiv_stableLetter_false : jsjLoopHNNEquiv k f g hf hg M hM s₀ s₁
        ((jsjLoopGraph k f g hf hg M hM s₀ s₁).stableLetter ∅ ((), false)) = HNNExtension.t := by
  dsimp only [jsjLoopHNNEquiv, MulEquiv.trans_apply, JSJTorusGraph.stableLetter]
  rw [MonoidHom.toMulEquiv_apply]
  exact (congrArg _ (π₁Tree.lift_edge (𝔸 := (jsjLoopGraph k f g hf hg M hM s₀
    s₁).toGraphOfGroups) _ _ _ _ _ ((), false))).trans (π₁Tree.equivHNNExtension_edge_false _ _ _ _)

/-- Image of the reverse stable letter `((), true)` under `jsjLoopHNNEquiv`. -/
theorem jsjLoopHNNEquiv_stableLetter_true : jsjLoopHNNEquiv k f g hf hg M hM s₀ s₁
        ((jsjLoopGraph k f g hf hg M hM s₀ s₁).stableLetter ∅ ((), true)) = HNNExtension.t⁻¹ := by
  dsimp only [jsjLoopHNNEquiv, MulEquiv.trans_apply, JSJTorusGraph.stableLetter]
  rw [MonoidHom.toMulEquiv_apply]
  exact (congrArg _ (π₁Tree.lift_edge (𝔸 := (jsjLoopGraph k f g hf hg M hM s₀
    s₁).toGraphOfGroups) _ _ _ _ _ ((), true))).trans (π₁Tree.equivHNNExtension_edge_true _ _ _ _)

/-- The vertex piece group embeds injectively into the HNN fundamental group of a loop graph. -/
theorem jsjLoop_vertexIncl_injective :
    Function.Injective ((jsjLoopGraph k f g hf hg M hM s₀ s₁).vertexIncl ∅ ()) := by
  intro x y hxy; have hhnn := congrArg (jsjLoopHNNEquiv k f g hf hg M hM s₀ s₁) hxy
  rw [jsjLoopHNNEquiv_vertexIncl, jsjLoopHNNEquiv_vertexIncl] at hhnn
  apply π₁Tree.of_injective_loop f (g.comp (gluingMulEquiv M).toMonoidHom)
    hf (hg.comp (gluingMulEquiv M).injective)
  apply (π₁Tree.equivHNNExtension f (g.comp (gluingMulEquiv M).toMonoidHom)
    hf (hg.comp (gluingMulEquiv M).injective)).injective
  simpa only [π₁Tree.equivHNNExtension_of] using hhnn

end Loop

/-! ### Section 5: JSJ Minimality Criteria -/

namespace JSJTorusGraph
variable (D : JSJTorusGraph.{u, v, w})

/-- A dart `e` is fiber-matching if both incident pieces are Seifert-fibered and `D.gluingMatrix e`
identifies the regular fiber slope at `e` with that at `rev e`. -/
def IsFiberMatchingEdge (e : D.graph.E) : Prop := ∃ (hsrc : D.pieceKind (D.graph.src e) = .seifert)
    (htgt : D.pieceKind (D.graph.tgt e) = .seifert),
    D.gluingMatrix e • D.fiberSlope e hsrc = D.fiberSlope (D.graph.rev e) htgt

theorem isFiberMatchingEdge_iff (e : D.graph.E) : D.IsFiberMatchingEdge e ↔
    ∃ (hsrc : D.pieceKind (D.graph.src e) = .seifert)
      (htgt : D.pieceKind (D.graph.tgt e) = .seifert),
      D.gluingMatrix e • D.fiberSlope e hsrc = D.fiberSlope (D.graph.rev e) htgt := Iff.rfl

private theorem fiberSlope_rev_rev (e : D.graph.E)
    (h : D.pieceKind (D.graph.src (D.graph.rev (D.graph.rev e))) = .seifert)
    (h' : D.pieceKind (D.graph.src e) = .seifert) :
    D.fiberSlope (D.graph.rev (D.graph.rev e)) h = D.fiberSlope e h' := by
  have key : ∀ (f : D.graph.E), f = e → ∀ (h1 : D.pieceKind (D.graph.src f) = .seifert),
      D.fiberSlope f h1 = D.fiberSlope e h' := by rintro _ rfl _; rfl
  exact key _ (D.graph.rev_rev e) h

/-- Being a fiber-matching edge is symmetric under dart reversal. -/
@[simp, grind =] theorem isFiberMatchingEdge_rev_iff (e : D.graph.E) :
    D.IsFiberMatchingEdge (D.graph.rev e) ↔ D.IsFiberMatchingEdge e := by
  constructor
  · rintro ⟨hsrc, htgt, hmatch⟩
    have hsrc' : D.pieceKind (D.graph.src e) = .seifert := by simpa [SerreGraph.tgt_rev] using htgt
    rw [D.gluingMatrix_rev e, D.fiberSlope_rev_rev e htgt hsrc'] at hmatch
    exact ⟨hsrc', hsrc, (inv_smul_eq_iff.mp hmatch).symm⟩
  · rintro ⟨hsrc, htgt, hmatch⟩
    have htgt' : D.pieceKind (D.graph.tgt (D.graph.rev e)) = .seifert := by
      simpa [SerreGraph.tgt_rev] using hsrc
    refine ⟨htgt, htgt', ?_⟩
    rw [D.gluingMatrix_rev e, D.fiberSlope_rev_rev e htgt' hsrc]
    exact inv_smul_eq_iff.mpr hmatch.symm

/-- A dart is fiber-matching iff both incident pieces are Seifert-fibered and the fiber-slope
intersection distance vanishes. -/
theorem isFiberMatchingEdge_iff_distance_eq_zero (e : D.graph.E) : D.IsFiberMatchingEdge e ↔
      ∃ (hsrc : D.pieceKind (D.graph.src e) = .seifert)
        (htgt : D.pieceKind (D.graph.tgt e) = .seifert),
        Slope.distance (D.gluingMatrix e • D.fiberSlope e hsrc)
          (D.fiberSlope (D.graph.rev e) htgt) = 0 := by
  simp only [isFiberMatchingEdge_iff, Slope.distance_eq_zero_iff]

/-- A JSJ torus decomposition graph is minimal when no edge matches regular fibers of adjacent
Seifert-fibered pieces. -/
def IsMinimalJSJGraph : Prop := ∀ e : D.graph.E, ¬ D.IsFiberMatchingEdge e

theorem isMinimalJSJGraph_iff :
    D.IsMinimalJSJGraph ↔ ∀ e : D.graph.E, ¬ D.IsFiberMatchingEdge e := Iff.rfl

/-- Minimality is equivalent to strict positivity of fiber-slope intersection distance across
every Seifert-to-Seifert gluing torus. -/
theorem isMinimalJSJGraph_iff_forall_distance_pos : D.IsMinimalJSJGraph ↔
      ∀ (e : D.graph.E) (hsrc : D.pieceKind (D.graph.src e) = .seifert)
        (htgt : D.pieceKind (D.graph.tgt e) = .seifert),
        0 < Slope.distance (D.gluingMatrix e • D.fiberSlope e hsrc)
          (D.fiberSlope (D.graph.rev e) htgt) := by
  simp only [isMinimalJSJGraph_iff, isFiberMatchingEdge_iff_distance_eq_zero, not_exists,
    Nat.pos_iff_ne_zero]

/-- By reversal symmetry, minimality need only be checked on darts in `D.dartOrientation`. -/
theorem isMinimalJSJGraph_iff_forall_orientation :
    D.IsMinimalJSJGraph ↔ ∀ e ∈ D.dartOrientation, ¬ D.IsFiberMatchingEdge e := by
  refine ⟨fun h e _ ↦ h e, fun h e ↦ ?_⟩
  rcases D.isOrientation.mem_or_rev_mem e with he | hrev
  · exact h e he
  · rw [← D.isFiberMatchingEdge_rev_iff e]; exact h (D.graph.rev e) hrev

/-! ### Section 6: Exact Mayer-Vietoris Abelianization -/

section Homology

/-- The Mayer-Vietoris boundary `ℤ`-linear map `⨁_{e ∈ O} (ℤ × ℤ) →ₗ[ℤ] ⨁_{v ∈ V} H₁(M_v)`. -/
noncomputable def mayerVietorisBoundary :
    DirectSum (↥D.dartOrientation) (fun _ ↦ ℤ × ℤ) →ₗ[ℤ]
      DirectSum D.graph.V (fun v ↦ Additive (Group.Abelianization (D.vertexGroup v))) :=
  let _ := Classical.decEq D.graph.V; let _ := Classical.decEq ↥D.dartOrientation
  DirectSum.toModule ℤ (↥D.dartOrientation) _ fun e ↦
    let αHom := MonoidHom.toAdditiveRight (Group.Abelianization.of.comp (D.boundaryHom e.1))
    let ωHom := MonoidHom.toAdditiveRight (Group.Abelianization.of.comp
      (((MulEquiv.cast (M := D.vertexGroup) (D.graph.src_rev e.1)).toMonoidHom.comp
          (D.boundaryHom (D.graph.rev e.1))).comp
        (gluingMulEquiv (D.gluingMatrix e.1)).toMonoidHom))
    (DirectSum.lof ℤ D.graph.V _ (D.graph.tgt e.1) ∘ₗ ωHom.toIntLinearMap) -
      (DirectSum.lof ℤ D.graph.V _ (D.graph.src e.1) ∘ₗ αHom.toIntLinearMap)

/-- Action of `mayerVietorisBoundary` on a single oriented-edge summand. -/
@[simp] theorem mayerVietorisBoundary_lof [DecidableEq D.graph.V]
    [DecidableEq ↥D.dartOrientation] (e : ↥D.dartOrientation) (v : ℤ × ℤ) :
    D.mayerVietorisBoundary (DirectSum.lof ℤ (↥D.dartOrientation) (fun _ ↦ ℤ × ℤ) e v) =
      DirectSum.lof ℤ D.graph.V
        (fun a ↦ Additive (Group.Abelianization (D.vertexGroup a))) (D.graph.tgt e.1)
        (Additive.ofMul (Group.Abelianization.of (D.boundaryHom (D.graph.rev e.1)
          (Multiplicative.ofAdd (glProdEquiv (D.gluingMatrix e.1) v))))) -
      DirectSum.lof ℤ D.graph.V
        (fun a ↦ Additive (Group.Abelianization (D.vertexGroup a))) (D.graph.src e.1)
        (Additive.ofMul (Group.Abelianization.of
          (D.boundaryHom e.1 (Multiplicative.ofAdd v)))) := by
  obtain rfl := Subsingleton.elim ‹DecidableEq D.graph.V› (Classical.decEq _)
  obtain rfl := Subsingleton.elim ‹DecidableEq ↥D.dartOrientation› (Classical.decEq _)
  dsimp only [mayerVietorisBoundary]; rw [DirectSum.toModule_lof]
  refine congrArg₂ (HSub.hSub
    (α := DirectSum D.graph.V (fun v ↦ Additive (Group.Abelianization (D.vertexGroup v))))) ?_ rfl
  rw [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap]; congr 1

private noncomputable def edgeAbelianCoord (T : Set D.graph.E) (e : D.graph.E) :
    FreeAbelianGroup ↥(D.dartOrientation \ T) := by
  classical
  exact if he : e ∈ D.dartOrientation \ T then FreeAbelianGroup.of ⟨e, he⟩ else
    if hrev : D.graph.rev e ∈ D.dartOrientation \ T then -FreeAbelianGroup.of ⟨_, hrev⟩ else 0

private theorem edgeAbelianCoord_of_mem {T : Set D.graph.E} {e : D.graph.E}
    (he : e ∈ D.dartOrientation \ T) : D.edgeAbelianCoord T e = FreeAbelianGroup.of ⟨e, he⟩ := by
  classical
  simp [edgeAbelianCoord, he]

private theorem edgeAbelianCoord_of_mem_tree {T : Set D.graph.E}
    (hT : ∀ e ∈ T, D.graph.rev e ∈ T) {e : D.graph.E} (he : e ∈ T) :
    D.edgeAbelianCoord T e = 0 := by
  classical
  have h1 : e ∉ D.dartOrientation \ T := fun h ↦ h.2 he
  simp [edgeAbelianCoord, h1, show D.graph.rev e ∉ D.dartOrientation \ T from fun h ↦ h.2 (hT e he)]

private theorem edgeAbelianCoord_rev (T : Set D.graph.E) (e : D.graph.E) :
    D.edgeAbelianCoord T (D.graph.rev e) = -D.edgeAbelianCoord T e := by
  classical
  by_cases h1 : e ∈ D.dartOrientation \ T
  · have hrev : D.graph.rev e ∉ D.dartOrientation \ T :=
      fun h ↦ D.isOrientation.rev_notMem_of_mem D.graph e h1.1 h.1
    have hrr : D.graph.rev (D.graph.rev e) ∈ D.dartOrientation \ T := by rwa [D.graph.rev_rev]
    simp only [edgeAbelianCoord, h1, hrev, hrr, ↓reduceDIte]
    exact congrArg (-FreeAbelianGroup.of ·) (Subtype.ext (D.graph.rev_rev e))
  · by_cases h2 : D.graph.rev e ∈ D.dartOrientation \ T <;> simp [edgeAbelianCoord, h1, h2]

private theorem lof_boundaryHom_rev_rev [DecidableEq D.graph.V]
    (e : D.graph.E) (c : Multiplicative (ℤ × ℤ)) :
    DirectSum.lof ℤ D.graph.V (fun a ↦ Additive (Group.Abelianization (D.vertexGroup a)))
        (D.graph.tgt (D.graph.rev e)) (Additive.ofMul (Group.Abelianization.of
          (D.boundaryHom (D.graph.rev (D.graph.rev e)) c))) =
      DirectSum.lof ℤ D.graph.V (fun a ↦ Additive (Group.Abelianization (D.vertexGroup a)))
        (D.graph.src e) (Additive.ofMul (Group.Abelianization.of (D.boundaryHom e c))) :=
  congrArg (fun f : D.graph.E ↦ DirectSum.lof ℤ D.graph.V
    (fun a ↦ Additive (Group.Abelianization (D.vertexGroup a))) (D.graph.src f)
    (Additive.ofMul (Group.Abelianization.of (D.boundaryHom f c)))) (D.graph.rev_rev e)

private abbrev mvQuot : Type (max u w) :=
  DirectSum D.graph.V (fun v ↦ Additive (Group.Abelianization (D.vertexGroup v))) ⧸
    LinearMap.range D.mayerVietorisBoundary

private noncomputable def abelFwdV (T : Set D.graph.E) (v : D.graph.V) :
    D.vertexGroup v →* Multiplicative (D.mvQuot × FreeAbelianGroup ↥(D.dartOrientation \ T)) :=
  let _ := Classical.decEq D.graph.V
  (AddMonoidHom.toMultiplicativeRight
    ((AddMonoidHom.inl D.mvQuot _).comp ((Submodule.mkQ _).toAddMonoidHom.comp
      (DirectSum.lof ℤ D.graph.V
        (fun a ↦ Additive (Group.Abelianization (D.vertexGroup a))) v).toAddMonoidHom))).comp
    Group.Abelianization.of

private theorem abelFwdV_apply [DecidableEq D.graph.V] (T : Set D.graph.E) (v : D.graph.V)
    (a : D.vertexGroup v) :
    D.abelFwdV T v a = Multiplicative.ofAdd (Submodule.Quotient.mk (DirectSum.lof ℤ D.graph.V
      (fun a ↦ Additive (Group.Abelianization (D.vertexGroup a))) v
      (Additive.ofMul (Group.Abelianization.of a))), 0) := by
  obtain rfl := Subsingleton.elim ‹DecidableEq D.graph.V› (Classical.decEq _); rfl

private noncomputable def abelFwdE (T : Set D.graph.E) (e : D.graph.E) :
    Multiplicative (D.mvQuot × FreeAbelianGroup ↥(D.dartOrientation \ T)) :=
  Multiplicative.ofAdd (0, D.edgeAbelianCoord T e)

private theorem abelFwd_rel (T : Set D.graph.E) (e : D.graph.E)
    (c : D.toGraphOfGroups.edgeGroup (D.graph.toGeomEdge e)) :
    D.abelFwdE T e * D.abelFwdV T (D.graph.tgt e) (D.toGraphOfGroups.ω e c) * (D.abelFwdE T e)⁻¹ =
      D.abelFwdV T (D.graph.src e) (D.toGraphOfGroups.α e c) := by
  classical
  let c' : Multiplicative (ℤ × ℤ) := c
  rw [mul_comm (D.abelFwdE T e), mul_assoc, mul_inv_cancel, mul_one,
    D.abelFwdV_apply T (D.graph.tgt e) (D.toGraphOfGroups.ω e c'),
    D.abelFwdV_apply T (D.graph.src e) (D.toGraphOfGroups.α e c')]
  refine congrArg Multiplicative.ofAdd (Prod.ext ?_ rfl)
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
  by_cases he : e ∈ D.dartOrientation
  · refine ⟨DirectSum.lof ℤ (↥D.dartOrientation) (fun _ ↦ ℤ × ℤ) ⟨e, he⟩
      (Multiplicative.toAdd c'), ?_⟩
    rw [D.mayerVietorisBoundary_lof ⟨e, he⟩ _,
      D.toGraphOfGroups_ω_of_mem he c', D.toGraphOfGroups_α_of_mem he c']; rfl
  · have hrev := (D.isOrientation.mem_rev_iff D.graph e).mpr he
    refine ⟨-DirectSum.lof ℤ (↥D.dartOrientation) (fun _ ↦ ℤ × ℤ) ⟨D.graph.rev e, hrev⟩
      (Multiplicative.toAdd c'), ?_⟩
    rw [map_neg, D.mayerVietorisBoundary_lof ⟨D.graph.rev e, hrev⟩ _, neg_sub,
      D.toGraphOfGroups_ω_of_notMem he c', D.toGraphOfGroups_α_of_notMem he c',
      D.gluingMatrix_rev e]
    exact congrArg₂ (· - ·) rfl (by
      rw [← gluingMulEquiv_ofAdd, ofAdd_toAdd]; exact D.lof_boundaryHom_rev_rev e _)

private theorem abelFwd_tree {T : Set D.graph.E} (hT : ∀ e ∈ T, D.graph.rev e ∈ T)
    (e : D.graph.E) (he : e ∈ T) : D.abelFwdE T e = 1 := by
  simp [abelFwdE, D.edgeAbelianCoord_of_mem_tree hT he]

private theorem abelFwd_rev (T : Set D.graph.E) (e : D.graph.E) :
    D.abelFwdE T (D.graph.rev e) = (D.abelFwdE T e)⁻¹ := by
  simp [abelFwdE, D.edgeAbelianCoord_rev T e, ← ofAdd_neg]

private noncomputable def abelFwdMul {T : Set D.graph.E} (hT : ∀ e ∈ T, D.graph.rev e ∈ T) :
    D.piOne T →* Multiplicative (D.mvQuot × FreeAbelianGroup ↥(D.dartOrientation \ T)) :=
  GraphOfGroups.π₁Tree.lift (𝔸 := D.toGraphOfGroups) (T := T) (fun w ↦ D.abelFwdV T w)
    (D.abelFwdE T) (D.abelFwd_tree hT) (D.abelFwd_rev T) (D.abelFwd_rel T)

private noncomputable def abelFwd {T : Set D.graph.E} (hT : ∀ e ∈ T, D.graph.rev e ∈ T) :
    Additive (Group.Abelianization (D.piOne T)) →+
      D.mvQuot × FreeAbelianGroup ↥(D.dartOrientation \ T) :=
  MonoidHom.toAdditiveLeft (Group.Abelianization.lift (D.abelFwdMul hT))

private theorem abelFwd_vertexIncl [DecidableEq D.graph.V] {T : Set D.graph.E}
    (hT : ∀ e ∈ T, D.graph.rev e ∈ T) (v : D.graph.V) (a : D.vertexGroup v) :
    D.abelFwd hT (Additive.ofMul (Group.Abelianization.of (D.vertexIncl T v a))) =
      (Submodule.Quotient.mk (DirectSum.lof ℤ D.graph.V
        (fun a ↦ Additive (Group.Abelianization (D.vertexGroup a))) v
        (Additive.ofMul (Group.Abelianization.of a))), 0) := by
  change (Additive.ofMul (Group.Abelianization.lift (D.abelFwdMul hT)
    (Group.Abelianization.of (D.vertexIncl T v a)))).toAdd = _
  rw [Group.Abelianization.lift_apply_of]; dsimp only [abelFwdMul, JSJTorusGraph.vertexIncl]
  erw [GraphOfGroups.π₁Tree.lift_of, D.abelFwdV_apply]; rfl

private theorem abelFwd_stableLetter {T : Set D.graph.E}
    (hT : ∀ e ∈ T, D.graph.rev e ∈ T) (e : D.graph.E) :
    D.abelFwd hT (Additive.ofMul (Group.Abelianization.of (D.stableLetter T e))) =
      (0, D.edgeAbelianCoord T e) := by
  change (Additive.ofMul (Group.Abelianization.lift (D.abelFwdMul hT)
    (Group.Abelianization.of (D.stableLetter T e)))).toAdd = _
  rw [Group.Abelianization.lift_apply_of]; dsimp only [abelFwdMul, JSJTorusGraph.stableLetter]
  erw [GraphOfGroups.π₁Tree.lift_edge]; rfl

private noncomputable def abelBwdSum (T : Set D.graph.E) :
    DirectSum D.graph.V (fun v ↦ Additive (Group.Abelianization (D.vertexGroup v))) →ₗ[ℤ]
      Additive (Group.Abelianization (D.piOne T)) :=
  let _ := Classical.decEq D.graph.V
  DirectSum.toModule ℤ D.graph.V _ fun v ↦ (MonoidHom.toAdditive
    (Group.Abelianization.lift (Group.Abelianization.of.comp (D.vertexIncl T v)))).toIntLinearMap

private theorem abelBwdSum_lof [DecidableEq D.graph.V] (T : Set D.graph.E) (v : D.graph.V)
    (a : Additive (Group.Abelianization (D.vertexGroup v))) :
    D.abelBwdSum T (DirectSum.lof ℤ D.graph.V
      (fun w ↦ Additive (Group.Abelianization (D.vertexGroup w))) v a) =
      Additive.ofMul (Group.Abelianization.lift
        (Group.Abelianization.of.comp (D.vertexIncl T v)) (Additive.toMul a)) := by
  obtain rfl := Subsingleton.elim ‹DecidableEq D.graph.V› (Classical.decEq _)
  dsimp only [abelBwdSum]; rw [DirectSum.toModule_lof]; rfl

private theorem abelBwdKer (T : Set D.graph.E) :
    LinearMap.range D.mayerVietorisBoundary ≤ LinearMap.ker (D.abelBwdSum T) := by
  classical
  rintro _ ⟨x, rfl⟩; induction x using DirectSum.induction_on with
  | zero => simp
  | of e v =>
    rw [LinearMap.mem_ker, ← DirectSum.lof_eq_of (R := ℤ), D.mayerVietorisBoundary_lof,
      map_sub, sub_eq_zero, D.abelBwdSum_lof, D.abelBwdSum_lof]
    simp only [toMul_ofMul, Group.Abelianization.lift_apply_of, MonoidHom.comp_apply]
    have hr := congrArg Group.Abelianization.of
      (D.piOne_hnn_gluing_rel T e.1 (Multiplicative.ofAdd v))
    simp only [map_mul, map_inv] at hr
    rw [mul_comm (Group.Abelianization.of (D.stableLetter T e.1)), mul_assoc, mul_inv_cancel,
      mul_one] at hr; exact congrArg Additive.ofMul hr
  | add _ _ hx hy => simp only [LinearMap.mem_ker, map_add] at hx hy ⊢; rw [hx, hy, add_zero]

private noncomputable def abelBwd (T : Set D.graph.E) :
    D.mvQuot × FreeAbelianGroup ↥(D.dartOrientation \ T) →+
      Additive (Group.Abelianization (D.piOne T)) :=
  (Submodule.liftQ (LinearMap.range D.mayerVietorisBoundary) (D.abelBwdSum T)
    (D.abelBwdKer T)).toAddMonoidHom.coprod
    (FreeAbelianGroup.lift fun e ↦ Additive.ofMul (Group.Abelianization.of (D.stableLetter T e.1)))

private theorem abelBwd_mk_lof [DecidableEq D.graph.V] (T : Set D.graph.E) (v : D.graph.V)
    (g : D.vertexGroup v) :
    D.abelBwd T (Submodule.Quotient.mk (DirectSum.lof ℤ D.graph.V
      (fun a ↦ Additive (Group.Abelianization (D.vertexGroup a))) v
      (Additive.ofMul (Group.Abelianization.of g))), 0) =
      Additive.ofMul (Group.Abelianization.of (D.vertexIncl T v g)) := by
  dsimp only [abelBwd]; rw [AddMonoidHom.coprod_apply, map_zero, add_zero,
    LinearMap.toAddMonoidHom_coe, Submodule.liftQ_apply, D.abelBwdSum_lof, toMul_ofMul,
    Group.Abelianization.lift_apply_of, MonoidHom.comp_apply]

private theorem abelBwd_inr_of (T : Set D.graph.E) (e : ↥(D.dartOrientation \ T)) :
    D.abelBwd T (0, FreeAbelianGroup.of e) =
      Additive.ofMul (Group.Abelianization.of (D.stableLetter T e.1)) := by simp [abelBwd]

/-- Exact Mayer-Vietoris decomposition of `H₁(π₁(D, T); ℤ)` as the Mayer-Vietoris cokernel
times the free abelian group on the non-tree oriented edges `D.dartOrientation \ T`. -/
noncomputable def jsjAbelianizationEquiv {T : Set D.graph.E} (hT : ∀ e ∈ T, D.graph.rev e ∈ T) :
    Additive (Group.Abelianization (D.piOne T)) ≃+
      (DirectSum D.graph.V (fun v ↦ Additive (Group.Abelianization (D.vertexGroup v))) ⧸
        LinearMap.range D.mayerVietorisBoundary) ×
      FreeAbelianGroup ↥(D.dartOrientation \ T) := by
  classical
  have hleft : Function.LeftInverse (D.abelBwd T) (D.abelFwd hT) := fun x ↦ by
    rcases Group.Abelianization.surjective_of _ (Additive.toMul x) with ⟨g, hg⟩
    obtain rfl : x = Additive.ofMul (Group.Abelianization.of g) := by
      simpa using congrArg Additive.ofMul hg.symm
    let L := (AddMonoidHom.toMultiplicativeRight
      ((D.abelBwd T).comp (D.abelFwd hT))).comp Group.Abelianization.of
    let R : D.piOne T →* Multiplicative (Additive (Group.Abelianization (D.piOne T))) :=
      (AddMonoidHom.toMultiplicativeRight (AddMonoidHom.id _)).comp Group.Abelianization.of
    have hLR : L = R := GraphOfGroups.π₁Tree.hom_ext
      (fun v ↦ MonoidHom.ext fun a ↦ Multiplicative.toAdd.injective <| by
        change D.abelBwd T (D.abelFwd hT (Additive.ofMul (Group.Abelianization.of
          (D.vertexIncl T v a)))) = Additive.ofMul (Group.Abelianization.of (D.vertexIncl T v a))
        rw [D.abelFwd_vertexIncl hT v a, D.abelBwd_mk_lof T v a])
      fun e ↦ Multiplicative.toAdd.injective <| by
        change D.abelBwd T (D.abelFwd hT (Additive.ofMul (Group.Abelianization.of
          (D.stableLetter T e)))) = Additive.ofMul (Group.Abelianization.of (D.stableLetter T e))
        rw [D.abelFwd_stableLetter hT]
        by_cases he : e ∈ D.dartOrientation \ T
        · rw [D.edgeAbelianCoord_of_mem he, D.abelBwd_inr_of]
        · by_cases hrev : D.graph.rev e ∈ D.dartOrientation \ T
          · have hcoord : D.edgeAbelianCoord T e = -FreeAbelianGroup.of ⟨D.graph.rev e, hrev⟩ :=
              by simp [edgeAbelianCoord, he, hrev]
            rw [hcoord, ← neg_zero (G := D.mvQuot), ← Prod.neg_mk, map_neg, D.abelBwd_inr_of,
              D.stableLetter_rev, map_inv, ofMul_inv, neg_neg]
          · have heT : e ∈ T := by_contra fun hn ↦ (D.isOrientation.mem_or_rev_mem e).elim
              (fun hO ↦ he ⟨hO, hn⟩) fun hOr ↦ hrev ⟨hOr, fun hr ↦ hn (D.graph.rev_rev e ▸ hT _ hr)⟩
            rw [D.edgeAbelianCoord_of_mem_tree hT heT, D.stableLetter_eq_one heT,
              Prod.mk_zero_zero, map_zero, map_one, ofMul_one]
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hLR g)
  have hright : Function.RightInverse (D.abelBwd T) (D.abelFwd hT) := fun ⟨q, f⟩ ↦ by
    have hq : D.abelFwd hT (D.abelBwd T (q, 0)) = (q, 0) := by
      rcases Submodule.Quotient.mk_surjective _ q with ⟨s, rfl⟩
      induction s using DirectSum.induction_on with
      | zero => rw [Submodule.Quotient.mk_zero, Prod.mk_zero_zero, map_zero, map_zero]
      | of v y =>
        rcases Group.Abelianization.surjective_of _ (Additive.toMul y) with ⟨g, hg⟩
        obtain rfl : y = Additive.ofMul (Group.Abelianization.of g) := by
          simpa using congrArg Additive.ofMul hg.symm
        rw [← DirectSum.lof_eq_of (R := ℤ), D.abelBwd_mk_lof, D.abelFwd_vertexIncl hT]
      | add s₁ s₂ h₁ h₂ =>
        rw [Submodule.Quotient.mk_add, ← zero_add (0 : FreeAbelianGroup _), ← Prod.mk_add_mk,
          map_add, map_add, h₁, h₂]
    have hf : D.abelFwd hT (D.abelBwd T (0, f)) = (0, f) := by
      induction f using FreeAbelianGroup.induction_on with
      | zero => rw [Prod.mk_zero_zero, map_zero, map_zero]
      | of e => rw [D.abelBwd_inr_of, D.abelFwd_stableLetter hT, D.edgeAbelianCoord_of_mem e.2]
      | neg e he => rw [← neg_zero (G := D.mvQuot), ← Prod.neg_mk, map_neg, map_neg, he]
      | add x y hx hy => rw [← zero_add (0 : D.mvQuot), ← Prod.mk_add_mk, map_add, map_add, hx, hy]
    change D.abelFwd hT (D.abelBwd T (q, f)) = (q, f)
    rw [← add_zero q, ← zero_add f, ← Prod.mk_add_mk, map_add, map_add, hq, hf]
  exact ⟨⟨D.abelFwd hT, D.abelBwd T, hleft, hright⟩, (D.abelFwd hT).map_add⟩

/-! ### Section 7: Rationalized Mayer-Vietoris First Betti Number -/

/-- The rationalized first homology `ℚ ⊗[ℤ] H₁(π₁(D, T); ℤ)` of a JSJ torus graph of groups. -/
abbrev rationalFirstHomology (T : Set D.graph.E) : Type (max u v w) :=
  TensorProduct ℤ ℚ (Additive (Group.Abelianization (D.piOne T)))

/-- The rationalized Mayer-Vietoris boundary `ℚ`-linear map obtained by base change. -/
noncomputable def mayerVietorisBoundaryQ :
    TensorProduct ℤ ℚ (DirectSum (↥D.dartOrientation) (fun _ ↦ ℤ × ℤ)) →ₗ[ℚ]
      TensorProduct ℤ ℚ (DirectSum D.graph.V
        (fun v ↦ Additive (Group.Abelianization (D.vertexGroup v)))) :=
  D.mayerVietorisBoundary.baseChange ℚ

theorem mayerVietorisBoundaryQ_def :
    D.mayerVietorisBoundaryQ = D.mayerVietorisBoundary.baseChange ℚ := by rfl

private noncomputable def baseChangeQuotRangeEquiv {M N : Type*} [AddCommGroup M]
    [AddCommGroup N] (f : M →ₗ[ℤ] N) :
    TensorProduct ℤ ℚ (N ⧸ LinearMap.range f) ≃ₗ[ℚ]
      TensorProduct ℤ ℚ N ⧸ LinearMap.range (f.baseChange ℚ) := by
  let qN := Submodule.mkQ (LinearMap.range f)
  let qQ := Submodule.mkQ (LinearMap.range (f.baseChange ℚ))
  let bil : ℚ →ₗ[ℚ] (N ⧸ LinearMap.range f) →ₗ[ℤ]
      (TensorProduct ℤ ℚ N ⧸ LinearMap.range (f.baseChange ℚ)) :=
    { toFun := fun c ↦ Submodule.liftQ (LinearMap.range f)
        { toFun := fun n ↦ qQ (c ⊗ₜ[ℤ] n)
          map_add' := fun _ _ ↦ by rw [TensorProduct.tmul_add, map_add]
          map_smul' := fun k x ↦ by
            change qQ (c ⊗ₜ[ℤ] (k • x)) = k • qQ (c ⊗ₜ[ℤ] x)
            rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul', map_zsmul] }
        fun _ ⟨m, hm⟩ ↦ by
          subst hm; change qQ (c ⊗ₜ[ℤ] f m) = 0; rw [Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]; exact ⟨c ⊗ₜ[ℤ] m, by simp⟩
      map_add' := fun _ _ ↦ Submodule.linearMap_qext _ <|
        LinearMap.ext fun _ ↦ by dsimp; rw [TensorProduct.add_tmul, map_add]
      map_smul' := fun r _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ by
        dsimp; rw [← smul_eq_mul (a := r), ← TensorProduct.smul_tmul', qQ.map_smul] }
  let fwd := TensorProduct.AlgebraTensorModule.lift bil
  let bwd := Submodule.liftQ (LinearMap.range (f.baseChange ℚ)) (qN.baseChange ℚ) fun _ ⟨t, ht⟩ ↦ by
    subst ht; rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      (by ext m; simp [qN] : qN.comp f = 0)]; simp
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · apply Submodule.linearMap_qext; apply TensorProduct.AlgebraTensorModule.ext; intro c n
    change fwd (bwd (Submodule.Quotient.mk (c ⊗ₜ[ℤ] n))) = Submodule.Quotient.mk (c ⊗ₜ[ℤ] n)
    dsimp only [fwd, bwd, qN, qQ]; rw [Submodule.liftQ_apply, LinearMap.baseChange_tmul,
      Submodule.mkQ_apply, TensorProduct.AlgebraTensorModule.lift_tmul]
    dsimp only [bil, LinearMap.coe_mk, AddHom.coe_mk]; rw [Submodule.liftQ_apply]; rfl
  · apply TensorProduct.AlgebraTensorModule.ext; intro c x
    rcases Quotient.exists_rep x with ⟨n, rfl⟩
    change bwd (fwd (c ⊗ₜ[ℤ] Submodule.Quotient.mk n)) = c ⊗ₜ[ℤ] Submodule.Quotient.mk n
    dsimp only [fwd, bwd, qN, qQ]; rw [TensorProduct.AlgebraTensorModule.lift_tmul]
    dsimp only [bil, LinearMap.coe_mk, AddHom.coe_mk]; rw [Submodule.liftQ_apply]
    dsimp only [qQ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.baseChange_tmul]; rfl

private noncomputable def rationalFreeAbelianEquiv (α : Type*) :
    TensorProduct ℤ ℚ (FreeAbelianGroup α) ≃ₗ[ℚ] (α →₀ ℚ) := by
  classical
  exact ((FreeAbelianGroup.equivFinsupp α).toIntLinearEquiv.baseChange ℤ ℚ _ _).trans
    ((TensorProduct.finsuppRight ℤ ℚ ℚ ℤ α).trans
      (Finsupp.mapRange.linearEquiv (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ)))

private noncomputable def rationalProdIntEquiv : TensorProduct ℤ ℚ (ℤ × ℤ) ≃ₗ[ℚ] ℚ × ℚ :=
  (TensorProduct.prodRight ℤ ℚ ℚ ℤ ℤ).trans
    ((TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).prodCongr
      (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ))

private theorem finite_rational_edgeLattice [Finite ↥D.dartOrientation] :
    Module.Finite ℚ (TensorProduct ℤ ℚ (DirectSum (↥D.dartOrientation) (fun _ ↦ ℤ × ℤ))) := by
  classical
  have := Fintype.ofFinite ↥D.dartOrientation
  have _ : ∀ _ : ↥D.dartOrientation, Module.Finite ℚ (TensorProduct ℤ ℚ (ℤ × ℤ)) :=
    fun _ ↦ rationalProdIntEquiv.symm.finiteDimensional
  exact ((TensorProduct.directSumRight ℤ ℚ ℚ (fun _ : ↥D.dartOrientation ↦ ℤ × ℤ)).trans
    (DirectSum.linearEquivFunOnFintype ℚ _ _)).symm.finiteDimensional

private theorem finrank_rational_edgeLattice [Fintype ↥D.dartOrientation] :
    Module.finrank ℚ (TensorProduct ℤ ℚ (DirectSum (↥D.dartOrientation) (fun _ ↦ ℤ × ℤ))) =
      2 * Fintype.card ↥D.dartOrientation := by
  classical
  have _ : ∀ _ : ↥D.dartOrientation, Module.Finite ℚ (TensorProduct ℤ ℚ (ℤ × ℤ)) :=
    fun _ ↦ rationalProdIntEquiv.symm.finiteDimensional
  rw [(TensorProduct.directSumRight ℤ ℚ ℚ (fun _ : ↥D.dartOrientation ↦ ℤ × ℤ)).finrank_eq,
    Module.finrank_directSum, (by rw [rationalProdIntEquiv.finrank_eq, Module.finrank_prod,
      Module.finrank_self] : Module.finrank ℚ (TensorProduct ℤ ℚ (ℤ × ℤ)) = 2)]; simp [mul_comm]
end Homology
end JSJTorusGraph

/-- Exact Mayer-Vietoris first Betti number formulas for a JSJ torus graph of groups:
1. `b₁(π₁(D, T)) + rank(im ∂_MV^ℚ) = ∑_v b₁(M_v) + |O \ T|`;
2. `rank(im ∂_MV^ℚ) + dim(ker ∂_MV^ℚ) = 2 |O|`;
3. `b₁(π₁(D, T)) + 2 |O| = ∑_v b₁(M_v) + |O \ T| + dim(ker ∂_MV^ℚ)`. -/
theorem jsjGraphManifold_mayerVietoris_firstBetti (D : JSJTorusGraph.{u, v, w})
    {T : Set D.graph.E} (hT : ∀ e ∈ T, D.graph.rev e ∈ T)
    [Fintype D.graph.V] [Fintype ↥D.dartOrientation] [Fintype ↥(D.dartOrientation \ T)]
    [∀ v : D.graph.V,
      Module.Finite ℚ (TensorProduct ℤ ℚ (Additive (Group.Abelianization (D.vertexGroup v))))] :
    (Module.finrank ℚ (D.rationalFirstHomology T) +
        Module.finrank ℚ (LinearMap.range D.mayerVietorisBoundaryQ) =
      (∑ v : D.graph.V,
        Module.finrank ℚ (TensorProduct ℤ ℚ (Additive (Group.Abelianization (D.vertexGroup v))))) +
        Fintype.card ↥(D.dartOrientation \ T)) ∧
    (Module.finrank ℚ (LinearMap.range D.mayerVietorisBoundaryQ) +
        Module.finrank ℚ (LinearMap.ker D.mayerVietorisBoundaryQ) =
      2 * Fintype.card ↥D.dartOrientation) ∧
    (Module.finrank ℚ (D.rationalFirstHomology T) + 2 * Fintype.card ↥D.dartOrientation =
      (∑ v : D.graph.V,
        Module.finrank ℚ (TensorProduct ℤ ℚ (Additive (Group.Abelianization (D.vertexGroup v))))) +
        Fintype.card ↥(D.dartOrientation \ T) +
        Module.finrank ℚ (LinearMap.ker D.mayerVietorisBoundaryQ)) := by
  classical
  let eTotal := ((D.jsjAbelianizationEquiv hT).toIntLinearEquiv.baseChange ℤ ℚ _ _).trans
    ((TensorProduct.prodRight ℤ ℚ ℚ _ _).trans
      ((JSJTorusGraph.baseChangeQuotRangeEquiv D.mayerVietorisBoundary).prodCongr
        (JSJTorusGraph.rationalFreeAbelianEquiv ↥(D.dartOrientation \ T))))
  let eVDS := TensorProduct.directSumRight ℤ ℚ ℚ
    (fun v : D.graph.V ↦ Additive (Group.Abelianization (D.vertexGroup v)))
  have _ : Module.Finite ℚ (TensorProduct ℤ ℚ (DirectSum D.graph.V _)) :=
    (eVDS.trans (DirectSum.linearEquivFunOnFintype ℚ _ _)).symm.finiteDimensional
  have _ := D.finite_rational_edgeLattice
  have hQrank := Submodule.finrank_quotient_add_finrank (LinearMap.range D.mayerVietorisBoundaryQ)
  rw [eVDS.finrank_eq, Module.finrank_directSum] at hQrank
  refine ⟨?_, ?_, ?_⟩
  · rw [eTotal.finrank_eq, Module.finrank_prod, Module.finrank_finsupp_self,
      ← D.mayerVietorisBoundaryQ_def]; linarith [hQrank]
  · rw [LinearMap.finrank_range_add_finrank_ker, D.finrank_rational_edgeLattice]
  · rw [eTotal.finrank_eq, Module.finrank_prod, Module.finrank_finsupp_self,
      ← D.mayerVietorisBoundaryQ_def, ← D.finrank_rational_edgeLattice,
      ← LinearMap.finrank_range_add_finrank_ker D.mayerVietorisBoundaryQ]; linarith [hQrank]

/-! ### Section 8: Exact Torsion Determinant for Tree-Spliced Graph Manifolds -/

/-- For nonsingular `L : Matrix ι ι ℤ` (`L.det ≠ 0`), `|(ι → ℤ) ⧸ im(L)| = |det L|`. -/
theorem card_quotient_range_mulVecLin_eq_natAbs_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℤ) (hL : L.det ≠ 0) :
    Nat.card ((ι → ℤ) ⧸ LinearMap.range L.mulVecLin) = L.det.natAbs := by
  have hinj : Function.Injective L.mulVecLin := fun x y hxy ↦ by
    have hsub : L.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, sub_eq_zero]; exact hxy
    have hdet : L.det • (x - y) = 0 := by
      have hadj := congrArg (fun M : Matrix ι ι ℤ ↦ M.mulVec (x - y)) (Matrix.adjugate_mul L)
      simpa only [← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_zero, Matrix.smul_mulVec,
        Matrix.one_mulVec] using hadj.symm
    ext i; exact sub_eq_zero.mp ((mul_eq_zero.mp (congrFun hdet i)).resolve_left hL)
  let e : (ι → ℤ) ≃ₗ[ℤ] LinearMap.range L.mulVecLin := LinearEquiv.ofInjective L.mulVecLin hinj
  have hcard := Submodule.natAbs_det_equiv (LinearMap.range L.mulVecLin) e.toAddEquiv
  have hcomp : (LinearMap.range L.mulVecLin).subtype ∘ₗ
      AddMonoidHom.toIntLinearMap (e.toAddEquiv : _ →+ _) = L.mulVecLin := by ext; rfl
  rw [hcomp, (by simpa only [Matrix.toLin'_apply'] using LinearMap.det_toLin' L :
    LinearMap.det L.mulVecLin = L.det)] at hcard; exact hcard.symm

/-- Torsion determinant theorem for a tree-spliced JSJ graph manifold: when `D.dartOrientation \ T`
is empty and `D.mayerVietorisBoundary` is represented by nonsingular `L`,
`|H₁(π₁(D, T))| = |det L|`. -/
theorem jsjTreeSpliced_torsionCard_eq_natAbs_det (D : JSJTorusGraph.{u, v, w})
    {T : Set D.graph.E} (hT : ∀ e ∈ T, D.graph.rev e ∈ T) [IsEmpty ↥(D.dartOrientation \ T)]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (eV : DirectSum D.graph.V
        (fun v ↦ Additive (Group.Abelianization (D.vertexGroup v))) ≃ₗ[ℤ] (ι → ℤ))
    (eE : DirectSum (↥D.dartOrientation) (fun _ ↦ ℤ × ℤ) ≃ₗ[ℤ] (ι → ℤ)) (L : Matrix ι ι ℤ)
    (hcomm : eV.toLinearMap ∘ₗ D.mayerVietorisBoundary = L.mulVecLin ∘ₗ eE.toLinearMap)
    (hL : L.det ≠ 0) : Nat.card (Group.Abelianization (D.piOne T)) = L.det.natAbs := by
  have hrange : Submodule.map eV.toLinearMap (LinearMap.range D.mayerVietorisBoundary) =
      LinearMap.range L.mulVecLin := by
    rw [← LinearMap.range_comp, hcomm, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  let F₀ := FreeAbelianGroup ↥(D.dartOrientation \ T)
  have _ : Subsingleton F₀ := (FreeAbelianGroup.equivFinsupp _).injective.subsingleton
  have : Unique F₀ := uniqueOfSubsingleton 0
  rw [Nat.card_congr (Additive.ofMul.trans ((D.jsjAbelianizationEquiv hT).toEquiv.trans
    ((Equiv.prodUnique _ F₀).trans (Submodule.Quotient.equiv
      (LinearMap.range D.mayerVietorisBoundary) (LinearMap.range L.mulVecLin) eV hrange).toEquiv)))]
  exact card_quotient_range_mulVecLin_eq_natAbs_det L hL

/-- A tree-spliced JSJ graph manifold with unimodular Mayer-Vietoris matrix (`|det L| = 1`)
is an integral homology sphere (`H₁ = 0`). -/
theorem jsjTreeSpliced_subsingleton_abelianization_of_det_unit (D : JSJTorusGraph.{u, v, w})
    {T : Set D.graph.E} (hT : ∀ e ∈ T, D.graph.rev e ∈ T) [IsEmpty ↥(D.dartOrientation \ T)]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (eV : DirectSum D.graph.V
        (fun v ↦ Additive (Group.Abelianization (D.vertexGroup v))) ≃ₗ[ℤ] (ι → ℤ))
    (eE : DirectSum (↥D.dartOrientation) (fun _ ↦ ℤ × ℤ) ≃ₗ[ℤ] (ι → ℤ)) (L : Matrix ι ι ℤ)
    (hcomm : eV.toLinearMap ∘ₗ D.mayerVietorisBoundary = L.mulVecLin ∘ₗ eE.toLinearMap)
    (hunit : L.det.natAbs = 1) : Subsingleton (Group.Abelianization (D.piOne T)) := by
  have hcard := jsjTreeSpliced_torsionCard_eq_natAbs_det D hT eV eE L hcomm
    (fun h0 ↦ by rw [h0] at hunit; norm_num at hunit)
  rw [hunit] at hcard; exact (Nat.card_eq_one_iff_unique.mp hcard).1

/-! ### Section 9: Concrete Non-Vacuity Witnesses (Homology Sphere, Torsion, Non-Minimal) -/

private def triInt (y : ℤ) : ℤ := (y * (y - 1)) / 2

private theorem two_mul_triInt (y : ℤ) : 2 * triInt y = y * (y - 1) := Int.mul_ediv_cancel' <| by
  rcases Int.even_or_odd y with ⟨k, hk⟩ | ⟨k, hk⟩ <;> [exact ⟨k * (y - 1), by rw [hk]; ring⟩;
    exact ⟨y * k, by rw [hk]; ring⟩]

private theorem triInt_add (y₁ y₂ : ℤ) : triInt (y₁ + y₂) = triInt y₁ + triInt y₂ + y₁ * y₂ := by
  linarith [two_mul_triInt (y₁ + y₂), two_mul_triInt y₁, two_mul_triInt y₂]

private def heisAut : MulAut (HeisenbergGroup ℤ) where
  toFun g := ⟨-g.y, g.x + g.y, g.z - g.x * g.y - triInt g.y⟩
  invFun g := ⟨g.x + g.y, -g.x, g.z - g.x * (g.x + g.y) + triInt (-g.x)⟩
  left_inv g := by ext <;> dsimp <;> ring
  right_inv g := by ext <;> dsimp <;> ring
  map_mul' a b := by ext <;> simp only [HeisenbergGroup.mul_x, HeisenbergGroup.mul_y,
    HeisenbergGroup.mul_z] <;> [ring; ring; (rw [triInt_add]; ring)]

private theorem heisAut_center (z : ℤ) : heisAut ⟨0, 0, z⟩ = ⟨0, 0, z⟩ := by
  ext <;> simp [heisAut, triInt]

private theorem heisAut_zpow_center (m z : ℤ) : (heisAut ^ m) ⟨0, 0, z⟩ = ⟨0, 0, z⟩ := by
  induction m using Int.induction_on with
  | zero => simp
  | succ _ ih => rw [zpow_add_one, MulAut.mul_apply, heisAut_center, ih]
  | pred _ ih =>
    rw [zpow_sub_one, MulAut.mul_apply, show heisAut⁻¹ ⟨0, 0, z⟩ = ⟨0, 0, z⟩ from
      heisAut.apply_eq_iff_eq.mp (by simpa using (heisAut_center z).symm), ih]

/-- Concrete knot-exterior-type group `Heis(ℤ) ⋊_φ ℤ`: abelianization `ℤ`, peripheral `ℤ²` with
longitude in `[G, G]`. -/
structure KnotExteriorModelGroup where
  /-- First Heisenberg coordinate. -/ x : ℤ
  /-- Second Heisenberg coordinate. -/ y : ℤ
  /-- Central Heisenberg coordinate (longitude). -/ z : ℤ
  /-- Semidirect `ℤ`-twist coordinate (meridian). -/ t : ℤ
  deriving DecidableEq

private abbrev KnotSD := SemidirectProduct (HeisenbergGroup ℤ) (Multiplicative ℤ)
  (zpowersHom (MulAut (HeisenbergGroup ℤ)) heisAut)

private def toKnotSD (g : KnotExteriorModelGroup) : KnotSD :=
  ⟨⟨g.x, g.y, g.z⟩, Multiplicative.ofAdd g.t⟩

private def ofKnotSD (g : KnotSD) : KnotExteriorModelGroup :=
  ⟨g.left.x, g.left.y, g.left.z, Multiplicative.toAdd g.right⟩

/-- Multiplication on `KnotExteriorModelGroup` via `Heis(ℤ) ⋊_φ ℤ`. -/
def knotExteriorMul (a b : KnotExteriorModelGroup) : KnotExteriorModelGroup :=
  ofKnotSD (toKnotSD a * toKnotSD b)

/-- Inversion on `KnotExteriorModelGroup` via `Heis(ℤ) ⋊_φ ℤ`. -/
def knotExteriorInv (a : KnotExteriorModelGroup) : KnotExteriorModelGroup :=
  ofKnotSD (toKnotSD a)⁻¹

/-- Group instance on `KnotExteriorModelGroup` transported from `Heis(ℤ) ⋊_φ ℤ`. -/
instance instGroupKnotExteriorModelGroup : Group KnotExteriorModelGroup where
  one := ⟨0, 0, 0, 0⟩; mul := knotExteriorMul; inv := knotExteriorInv
  mul_assoc a b c := by refine congrArg ofKnotSD (mul_assoc (toKnotSD a) (toKnotSD b) (toKnotSD c))
  one_mul a := by refine congrArg ofKnotSD (one_mul (toKnotSD a))
  mul_one a := by refine congrArg ofKnotSD (mul_one (toKnotSD a))
  inv_mul_cancel a := by refine congrArg ofKnotSD (inv_mul_cancel (toKnotSD a))

private def knotSDEquiv : KnotExteriorModelGroup ≃* KnotSD :=
  ⟨⟨toKnotSD, ofKnotSD, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Peripheral torus inclusion `Multiplicative (ℤ × ℤ) →* KnotExteriorModelGroup`. -/
def knotExteriorBoundaryHom : Multiplicative (ℤ × ℤ) →* KnotExteriorModelGroup where
  toFun v := ⟨0, 0, (Multiplicative.toAdd v).2, (Multiplicative.toAdd v).1⟩; map_one' := rfl
  map_mul' u v := by
    apply knotSDEquiv.injective; apply SemidirectProduct.ext
    · change (⟨0, 0, (Multiplicative.toAdd (u * v)).2⟩ : HeisenbergGroup ℤ) =
        ⟨0, 0, (Multiplicative.toAdd u).2⟩ *
          (heisAut ^ (Multiplicative.toAdd u).1) ⟨0, 0, (Multiplicative.toAdd v).2⟩
      rw [toAdd_mul, Prod.snd_add, heisAut_zpow_center]
      ext <;> simp [HeisenbergGroup.mul_x, HeisenbergGroup.mul_y, HeisenbergGroup.mul_z]
    · change Multiplicative.ofAdd (Multiplicative.toAdd (u * v)).1 = _
      rw [toAdd_mul, Prod.fst_add, ofAdd_add]; rfl

@[simp] theorem knotExteriorBoundaryHom_apply (v : Multiplicative (ℤ × ℤ)) :
    knotExteriorBoundaryHom v =
      ⟨0, 0, (Multiplicative.toAdd v).2, (Multiplicative.toAdd v).1⟩ := (by rfl)

/-- The peripheral torus homomorphism `knotExteriorBoundaryHom` is injective. -/
theorem knotExteriorBoundaryHom_injective : Function.Injective knotExteriorBoundaryHom := by
  intro u v huv; simp only [knotExteriorBoundaryHom_apply] at huv
  exact Multiplicative.toAdd.injective
    (Prod.ext (congrArg KnotExteriorModelGroup.t huv) (congrArg KnotExteriorModelGroup.z huv))

/-- The abelianization of `KnotExteriorModelGroup` is canonically isomorphic to `ℤ`. -/
noncomputable def knotExteriorAbelianizationEquiv :
    Additive (Group.Abelianization KnotExteriorModelGroup) ≃ₗ[ℤ] ℤ := by
  let proj := SemidirectProduct.rightHom.comp knotSDEquiv.toMonoidHom
  let toZ := Group.Abelianization.lift proj
  let ofZ := Group.Abelianization.of.comp (knotSDEquiv.symm.toMonoidHom.comp SemidirectProduct.inr)
  let inl (h : HeisenbergGroup ℤ) := knotSDEquiv.symm (SemidirectProduct.inl h)
  have hleft : ∀ g : KnotExteriorModelGroup, Group.Abelianization.of g =
      Group.Abelianization.of (knotSDEquiv.symm (SemidirectProduct.inr (knotSDEquiv g).right)) := by
    have hinl_center : ∀ z : ℤ, Group.Abelianization.of (inl ⟨0, 0, z⟩) = 1 := fun z ↦ by
      have hcomm : inl ⟨1, 0, 0⟩ * inl ⟨0, z, 0⟩ * (inl ⟨1, 0, 0⟩)⁻¹ * (inl ⟨0, z, 0⟩)⁻¹ =
          inl ⟨0, 0, z⟩ := by
        apply knotSDEquiv.injective; simp only [inl, map_mul, map_inv, MulEquiv.apply_symm_apply]
        refine SemidirectProduct.ext ?_ (by simp)
        have hh := HeisenbergGroup.commutatorElement_eq (⟨1, 0, 0⟩ : HeisenbergGroup ℤ) ⟨0, z, 0⟩
        rw [commutatorElement_def] at hh; simpa using hh
      rw [← hcomm]; simp [mul_comm]
    have hinl : ∀ h : HeisenbergGroup ℤ, Group.Abelianization.of (inl h) = 1 := fun h ↦ by
      let u : HeisenbergGroup ℤ := ⟨h.y, -(h.x + h.y), 0⟩
      let t := knotSDEquiv.symm (SemidirectProduct.inr (Multiplicative.ofAdd 1))
      have hcomm1 : Group.Abelianization.of (inl (heisAut u * u⁻¹)) = 1 := by
        have hconj : t * inl u * t⁻¹ * (inl u)⁻¹ = inl (heisAut u * u⁻¹) := by
          apply knotSDEquiv.injective; simp only [t, inl, map_mul, map_inv,
            MulEquiv.apply_symm_apply]; apply SemidirectProduct.ext <;> simp [zpowersHom_apply]
        rw [← hconj]; simp
      have hprod : heisAut u * u⁻¹ = ⟨h.x, h.y, (heisAut u * u⁻¹).z⟩ := by
        ext <;> simp [HeisenbergGroup.mul_x, HeisenbergGroup.inv_x,
          HeisenbergGroup.mul_y, HeisenbergGroup.inv_y, heisAut, u]
      have hdiff : h = (heisAut u * u⁻¹) * ⟨0, 0, h.z - (heisAut u * u⁻¹).z⟩ := by
        nth_rw 1 [hprod]; ext <;> simp [HeisenbergGroup.mul_x, HeisenbergGroup.mul_y,
          HeisenbergGroup.mul_z]
      rw [hdiff, (by rfl : inl ((heisAut u * u⁻¹) * ⟨0, 0, h.z - (heisAut u * u⁻¹).z⟩) =
        inl (heisAut u * u⁻¹) * inl ⟨0, 0, h.z - (heisAut u * u⁻¹).z⟩), map_mul, hcomm1,
        hinl_center, mul_one]
    intro g; have hsplit : g = inl (knotSDEquiv g).left *
        knotSDEquiv.symm (SemidirectProduct.inr (knotSDEquiv g).right) := by
      apply knotSDEquiv.injective; simp only [inl, map_mul, MulEquiv.apply_symm_apply]
      apply SemidirectProduct.ext <;> simp
    nth_rw 1 [hsplit]; rw [map_mul, hinl _, one_mul]
  exact (MulEquiv.toAdditiveLeft (MonoidHom.toMulEquiv toZ ofZ
    (by ext g; simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toZ, ofZ, proj,
      Group.Abelianization.lift_apply_of]; exact (hleft g).symm)
    (by ext; simp [toZ, ofZ, proj]))).toIntLinearEquiv

@[simp] theorem knotExteriorAbelianizationEquiv_of (g : KnotExteriorModelGroup) :
    knotExteriorAbelianizationEquiv (Additive.ofMul (Group.Abelianization.of g)) = g.t := by rfl

/-- Abelianized peripheral boundary `knotExteriorBoundaryHom v` projects to meridian `v.1`. -/
theorem knotExteriorAbelianizationEquiv_boundary (v : ℤ × ℤ) :
    knotExteriorAbelianizationEquiv (Additive.ofMul (Group.Abelianization.of
      (knotExteriorBoundaryHom (Multiplicative.ofAdd v)))) = v.1 := by simp

/-- `|H₁|` for splicing two `KnotExteriorModelGroup` pieces along `M` (`M 0 1 ≠ 0`). -/
theorem knotExteriorSplice_card_abelianization (M : GL (Fin 2) ℤ) (hM : M.det = -1)
    (hb : M 0 1 ≠ 0) (sA sB : Slope (ℤ × ℤ)) : Nat.card (Group.Abelianization
      ((jsjSegmentGraph .seifert .seifert knotExteriorBoundaryHom knotExteriorBoundaryHom
        knotExteriorBoundaryHom_injective knotExteriorBoundaryHom_injective M hM
        (fun _ ↦ sA) (fun _ ↦ sB)).piOne Set.univ)) = (M 0 1).natAbs := by
  classical
  let D := jsjSegmentGraph .seifert .seifert knotExteriorBoundaryHom knotExteriorBoundaryHom
    knotExteriorBoundaryHom_injective knotExteriorBoundaryHom_injective M hM
    (fun _ ↦ sA) (fun _ ↦ sB)
  let _ : ∀ b : D.graph.V, Group (D.vertexGroup b) := D.instGroupVertexGroup
  have hT : ∀ e ∈ (Set.univ : Set D.graph.E), D.graph.rev e ∈ (Set.univ : Set D.graph.E) :=
    fun _ _ ↦ trivial
  have _ : IsEmpty ↥(D.dartOrientation \ Set.univ) := ⟨fun x ↦ x.2.2 trivial⟩
  let eVTo : DirectSum D.graph.V
      (fun v ↦ Additive (Group.Abelianization (D.vertexGroup v))) →ₗ[ℤ] (Fin 2 → ℤ) :=
    DirectSum.toModule ℤ D.graph.V _ fun
      | false => (LinearMap.single ℤ _ 0).comp knotExteriorAbelianizationEquiv.toLinearMap
      | true => (LinearMap.single ℤ _ 1).comp knotExteriorAbelianizationEquiv.toLinearMap
  let eVInv : (Fin 2 → ℤ) →ₗ[ℤ]
      DirectSum D.graph.V (fun v ↦ Additive (Group.Abelianization (D.vertexGroup v))) :=
    (DirectSum.lof ℤ D.graph.V _ false ∘ₗ knotExteriorAbelianizationEquiv.symm.toLinearMap ∘ₗ
      LinearMap.proj (0 : Fin 2)) + (DirectSum.lof ℤ D.graph.V _ true ∘ₗ
      knotExteriorAbelianizationEquiv.symm.toLinearMap ∘ₗ LinearMap.proj (1 : Fin 2))
  let eV : DirectSum D.graph.V
      (fun v ↦ Additive (Group.Abelianization (D.vertexGroup v))) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    LinearEquiv.ofLinearMap eVTo eVInv (LinearMap.ext fun _ ↦ by ext i; fin_cases i <;>
        (dsimp [eVTo, eVInv]; erw [map_add, DirectSum.toModule_lof, DirectSum.toModule_lof]; simp))
      (DirectSum.linearMap_ext ℤ fun v ↦ LinearMap.ext fun _ ↦ by
        rcases v with _ | _ <;> (dsimp [eVTo, eVInv]; erw [DirectSum.toModule_lof]; simp))
  let e0 : ↥D.dartOrientation := ⟨false, Set.mem_singleton false⟩
  let eETo := DirectSum.toModule ℤ (↥D.dartOrientation) (Fin 2 → ℤ) fun _ ↦
    (LinearEquiv.finTwoArrow ℤ ℤ).symm.toLinearMap
  let eEInv := DirectSum.lof ℤ (↥D.dartOrientation) (fun _ ↦ ℤ × ℤ) e0 ∘ₗ
    (LinearEquiv.finTwoArrow ℤ ℤ).toLinearMap
  let eE : DirectSum (↥D.dartOrientation) (fun _ ↦ ℤ × ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    LinearEquiv.ofLinearMap eETo eEInv (LinearMap.ext fun _ ↦ by
      ext i; fin_cases i <;> (dsimp [eETo, eEInv]; rw [DirectSum.toModule_lof]; simp))
      (DirectSum.linearMap_ext ℤ fun e ↦ LinearMap.ext fun _ ↦ by
        obtain rfl : e = e0 := Subtype.ext e.2; dsimp [eETo, eEInv]
        rw [DirectSum.toModule_lof]; simp)
  let L : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; M 0 0, M 0 1]
  have hdet : L.det = -(M 0 1) := by simp [L, Matrix.det_fin_two]
  have hcomm : eV.toLinearMap ∘ₗ D.mayerVietorisBoundary = L.mulVecLin ∘ₗ eE.toLinearMap := by
    apply DirectSum.linearMap_ext; intro e; obtain rfl : e = e0 := Subtype.ext e.2
    apply LinearMap.ext; intro v
    have hLHS : eV (D.mayerVietorisBoundary (DirectSum.lof ℤ _ _ e0 v)) =
        ![-v.1, (glProdEquiv M v).1] := by
      change eVTo _ = _; erw [D.mayerVietorisBoundary_lof, map_sub,
        DirectSum.toModule_lof, DirectSum.toModule_lof]
      change LinearMap.single ℤ (fun _ : Fin 2 ↦ ℤ) 1 (knotExteriorAbelianizationEquiv
          (Additive.ofMul (Group.Abelianization.of (knotExteriorBoundaryHom
            (Multiplicative.ofAdd (glProdEquiv M v)))))) -
        LinearMap.single ℤ (fun _ : Fin 2 ↦ ℤ) 0 (knotExteriorAbelianizationEquiv
          (Additive.ofMul (Group.Abelianization.of (knotExteriorBoundaryHom
            (Multiplicative.ofAdd v))))) = _
      ext i; fin_cases i <;> simp [glProdEquiv_apply]
    have hRHS : L.mulVecLin (eE (DirectSum.lof ℤ _ _ e0 v)) = ![-v.1, (glProdEquiv M v).1] := by
      change L.mulVecLin (eETo _) = _; rw [DirectSum.toModule_lof]; ext i; fin_cases i <;>
        simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_two, glProdEquiv_apply]
    exact hLHS.trans hRHS.symm
  have hcard := jsjTreeSpliced_torsionCard_eq_natAbs_det D hT eV eE L hcomm
    (by rw [hdet]; exact neg_ne_zero.mpr hb); rwa [hdet, Int.natAbs_neg] at hcard

/-- Positive witness: minimal 2-piece knot-exterior splicing graph glued by `flipGluingMatrix`,
yielding an integral homology sphere (`|H₁| = 1`) with fiber-slope distance `1 > 0`. -/
noncomputable abbrev minimalHomologySphereSpliceDatum : JSJTorusGraph.{0, 0, 0} :=
  jsjSegmentGraph .seifert .seifert knotExteriorBoundaryHom knotExteriorBoundaryHom
    knotExteriorBoundaryHom_injective knotExteriorBoundaryHom_injective flipGluingMatrix
    det_flipGluingMatrix_units (fun _ ↦ Slope.mk (1, 0) isPrimitive_prod_one_zero)
    (fun _ ↦ Slope.mk (1, 0) isPrimitive_prod_one_zero)

/-- Minimality, distance `1`, and `|H₁| = 1` for `minimalHomologySphereSpliceDatum`. -/
theorem minimalHomologySphereSpliceDatum_isMinimal_and_homologySphere :
    minimalHomologySphereSpliceDatum.IsMinimalJSJGraph ∧
      (∀ (e : minimalHomologySphereSpliceDatum.graph.E)
        (hsrc : minimalHomologySphereSpliceDatum.pieceKind
          (minimalHomologySphereSpliceDatum.graph.src e) = .seifert)
        (htgt : minimalHomologySphereSpliceDatum.pieceKind
          (minimalHomologySphereSpliceDatum.graph.tgt e) = .seifert),
        Slope.distance (minimalHomologySphereSpliceDatum.gluingMatrix e •
          minimalHomologySphereSpliceDatum.fiberSlope e hsrc)
          (minimalHomologySphereSpliceDatum.fiberSlope
            (minimalHomologySphereSpliceDatum.graph.rev e) htgt) = 1) ∧
      Nat.card (Group.Abelianization (minimalHomologySphereSpliceDatum.piOne Set.univ)) = 1 := by
  have hdist : ∀ e hsrc htgt, Slope.distance (minimalHomologySphereSpliceDatum.gluingMatrix e •
      minimalHomologySphereSpliceDatum.fiberSlope e hsrc)
      (minimalHomologySphereSpliceDatum.fiberSlope (minimalHomologySphereSpliceDatum.graph.rev e)
        htgt) = 1 := fun e _ _ ↦ by
    rcases e with _ | _ <;> [change Slope.distance (flipGluingMatrix •
        Slope.mk (1, 0) isPrimitive_prod_one_zero) (Slope.mk (1, 0) isPrimitive_prod_one_zero) = 1;
      change Slope.distance (flipGluingMatrix⁻¹ • Slope.mk (1, 0) isPrimitive_prod_one_zero)
        (Slope.mk (1, 0) isPrimitive_prod_one_zero) = 1] <;>
      simp [Slope.smul_mk, Slope.distance_mk, symplecticProd_def]
  exact ⟨(JSJTorusGraph.isMinimalJSJGraph_iff_forall_distance_pos _).mpr
      (fun e hsrc htgt ↦ by rw [hdist e hsrc htgt]; exact Nat.zero_lt_one),
    hdist, knotExteriorSplice_card_abelianization flipGluingMatrix det_flipGluingMatrix_units
      (by simp [flipGluingMatrix_val]) _ _⟩

/-- Negative witness: non-minimal 2-piece Seifert-Seifert splicing graph matching fiber slopes. -/
noncomputable abbrev nonMinimalFiberMatchingSpliceDatum : JSJTorusGraph.{0, 0, 0} :=
  jsjSegmentGraph .seifert .seifert knotExteriorBoundaryHom knotExteriorBoundaryHom
    knotExteriorBoundaryHom_injective knotExteriorBoundaryHom_injective flipGluingMatrix
    det_flipGluingMatrix_units (fun _ ↦ Slope.mk (1, 0) isPrimitive_prod_one_zero)
    (fun _ ↦ Slope.mk (0, 1) isPrimitive_prod_zero_one)

/-- Verification that `nonMinimalFiberMatchingSpliceDatum` has a fiber-matching edge. -/
theorem nonMinimalFiberMatchingSpliceDatum_not_minimal :
    nonMinimalFiberMatchingSpliceDatum.IsFiberMatchingEdge false ∧
      ¬ nonMinimalFiberMatchingSpliceDatum.IsMinimalJSJGraph := by
  have hmatch : nonMinimalFiberMatchingSpliceDatum.IsFiberMatchingEdge false := ⟨rfl, rfl, by
    change flipGluingMatrix • Slope.mk (1, 0) isPrimitive_prod_one_zero =
      Slope.mk (0, 1) isPrimitive_prod_zero_one; simp [Slope.smul_mk]⟩
  exact ⟨hmatch, fun hmin ↦ hmin false hmatch⟩

/-- An orientation-reversing gluing matrix `!![2, 5; 1, 2]` with `det = -1` giving `|H₁| = 5`. -/
@[expose] def lensFiveGluingMatrix : GL (Fin 2) ℤ where
  val := !![2, 5; 1, 2]; inv := !![-2, 5; 1, -2]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> decide
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Unit determinant of `lensFiveGluingMatrix` is `-1`. -/
@[simp] theorem det_lensFiveGluingMatrix_units : lensFiveGluingMatrix.det = -1 := by
  ext; change Matrix.det !![(2 : ℤ), 5; 1, 2] = -1; simp [Matrix.det_fin_two]

/-- Positive torsion witness: minimal 2-piece tree-splicing graph with `|H₁| = 5`. -/
noncomputable abbrev torsionFiveSpliceDatum : JSJTorusGraph.{0, 0, 0} :=
  jsjSegmentGraph .seifert .seifert knotExteriorBoundaryHom knotExteriorBoundaryHom
    knotExteriorBoundaryHom_injective knotExteriorBoundaryHom_injective lensFiveGluingMatrix
    det_lensFiveGluingMatrix_units (fun _ ↦ Slope.mk (1, 0) isPrimitive_prod_one_zero)
    (fun _ ↦ Slope.mk (1, 0) isPrimitive_prod_one_zero)

/-- Verification of minimality and torsion order `|H₁| = 5` for `torsionFiveSpliceDatum`. -/
theorem torsionFiveSpliceDatum_isMinimal_and_card_five : torsionFiveSpliceDatum.IsMinimalJSJGraph ∧
      Nat.card (Group.Abelianization (torsionFiveSpliceDatum.piOne Set.univ)) = 5 := by
  refine ⟨(JSJTorusGraph.isMinimalJSJGraph_iff_forall_distance_pos _).mpr fun e _ _ ↦ ?_,
    knotExteriorSplice_card_abelianization lensFiveGluingMatrix det_lensFiveGluingMatrix_units
      (by change (5 : ℤ) ≠ 0; norm_num) _ _⟩
  rcases e with _ | _ <;> [change 0 < Slope.distance (lensFiveGluingMatrix •
      Slope.mk (1, 0) isPrimitive_prod_one_zero) (Slope.mk (1, 0) isPrimitive_prod_one_zero);
    change 0 < Slope.distance (lensFiveGluingMatrix⁻¹ • Slope.mk (1, 0) isPrimitive_prod_one_zero)
      (Slope.mk (1, 0) isPrimitive_prod_one_zero)] <;>
    simp [Slope.smul_mk, Slope.distance_mk, glProdEquiv_apply, lensFiveGluingMatrix,
      symplecticProd_def]

end PaperLib.LowDimTopology.JSJ.TorusGraphSplicing
