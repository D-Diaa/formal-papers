module

public import PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.DihedralStiffness
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Sym.Sym2

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Intrinsic Euclidean Tetrahedron Metrics, Dihedral Derivatives, and the 3D Schläfli Identity

Intrinsic edge-length parameterization of Euclidean tetrahedra on the 6-element undirected edge
carrier `PaperLib.PiecewiseFlat.TetEdge`: bordered `5 × 5` Cayley–Menger matrices, determinants,
face minors, and cofactors; explicit Heron and Wirth–Dreiding polynomial formulas; the open
Euclidean realizability cone `PaperLib.PiecewiseFlat.IsEuclideanTetMetric`; the intrinsic Jacobi
cofactor identity; intrinsic dihedral cosines and angles with bridge theorems to
`Affine.Simplex`; scaling homogeneity; exact Fréchet derivatives of dihedral angles with respect
to edge lengths; the 3-dimensional Euclidean Schläfli differential identity; and regular and
planar-degenerate benchmark witnesses.

## Main definitions

- `PaperLib.PiecewiseFlat.TetEdge`, `PaperLib.PiecewiseFlat.mkTetEdge`,
  `PaperLib.PiecewiseFlat.tetEdgeLenSq`, `PaperLib.PiecewiseFlat.tetCayleyMengerMatrix`,
  `PaperLib.PiecewiseFlat.tetCayleyMengerDet`, `PaperLib.PiecewiseFlat.tetCayleyMengerSubmatrix`,
  `PaperLib.PiecewiseFlat.tetCayleyMengerFaceMinor`,
  `PaperLib.PiecewiseFlat.tetCayleyMengerCofactor`, `PaperLib.PiecewiseFlat.tetVolume`,
  `PaperLib.PiecewiseFlat.IsEuclideanTetMetric`, `PaperLib.PiecewiseFlat.triCosSq`,
  `PaperLib.PiecewiseFlat.tetDihedralCosOpp`, `PaperLib.PiecewiseFlat.tetDihedralAngleOpp`,
  `PaperLib.PiecewiseFlat.tetOppositeFinset`, `PaperLib.PiecewiseFlat.tetOppositePair`,
  `PaperLib.PiecewiseFlat.tetDihedralCos`, `PaperLib.PiecewiseFlat.tetDihedralAngle`,
  `PaperLib.PiecewiseFlat.tetMetricOfSimplex`, `PaperLib.PiecewiseFlat.regularTetMetric`,
  `PaperLib.PiecewiseFlat.degenerateFlatTetMetric`.

## Main results

- `PaperLib.PiecewiseFlat.card_tetEdge`, `PaperLib.PiecewiseFlat.sum_tetEdge`,
  `PaperLib.PiecewiseFlat.tetCayleyMengerFaceMinor_eq_poly`,
  `PaperLib.PiecewiseFlat.tetCayleyMengerCofactor_eq_poly`,
  `PaperLib.PiecewiseFlat.tetCayleyMengerFaceMinor_mul_eq_cofactor_sq_add`,
  `PaperLib.PiecewiseFlat.isOpen_isEuclideanTetMetric`,
  `PaperLib.PiecewiseFlat.one_sub_triCosSq_eq`, `PaperLib.PiecewiseFlat.triCosSq_lt_one`,
  `PaperLib.PiecewiseFlat.abs_tetDihedralCosOpp_lt_one`,
  `PaperLib.PiecewiseFlat.cos_tetDihedralAngleOpp`, `PaperLib.PiecewiseFlat.cos_tetDihedralAngle`,
  `PaperLib.PiecewiseFlat.tetDihedralAngle_pos`, `PaperLib.PiecewiseFlat.tetDihedralAngle_lt_pi`,
  `PaperLib.PiecewiseFlat.sin_tetDihedralAngle_mkTetEdge`,
  `PaperLib.PiecewiseFlat.isEuclideanTetMetric_tetMetricOfSimplex`,
  `PaperLib.PiecewiseFlat.tetDihedralAngle_tetMetricOfSimplex`.
- `PaperLib.PiecewiseFlat.isEuclideanTetMetric_smul`,
  `PaperLib.PiecewiseFlat.tetCayleyMengerDet_smul`, `PaperLib.PiecewiseFlat.tetVolume_smul`,
  `PaperLib.PiecewiseFlat.tetDihedralCos_smul`, `PaperLib.PiecewiseFlat.tetDihedralAngle_smul`,
  `PaperLib.PiecewiseFlat.contDiffAt_tetVolume`,
  `PaperLib.PiecewiseFlat.contDiffAt_tetDihedralAngle`,
  `PaperLib.PiecewiseFlat.hasFDerivAt_tetDihedralAngleOpp`,
  `PaperLib.PiecewiseFlat.hasFDerivAt_tetDihedralAngle`,
  `PaperLib.PiecewiseFlat.fderiv_tetDihedralAngle_apply`,
  `PaperLib.PiecewiseFlat.sum_mul_fderiv_tetDihedralAngle_eq_zero`,
  `PaperLib.PiecewiseFlat.isEuclideanTetMetric_regularTetMetric`,
  `PaperLib.PiecewiseFlat.tetVolume_regularTetMetric`,
  `PaperLib.PiecewiseFlat.not_isEuclideanTetMetric_degenerateFlatTetMetric`.

## References

- M. Berger, *Geometry I*, Springer, 1987, ISBN `978-3-540-11658-5`,
  DOI `10.1007/978-3-540-93815-6`.
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  ISBN `978-3-540-64324-1`, DOI `10.1007/978-3-662-12494-9`.
- J. Cheeger, W. Müller, and R. Schrader, *On the curvature of piecewise flat spaces*, Comm. Math.
  Phys. **92** (1984), 405–454, DOI `10.1007/bf01210729`.
- T. Regge, *General relativity without coordinates*, Nuovo Cimento **19** (1961), 558–571,
  DOI `10.1007/bf02733251`.
- K. Wirth and A. S. Dreiding, *Edge lengths determining tetrahedrons*, Elem. Math. **64** (2009),
  160–170, DOI `10.4171/em/129`.
-/

public section

open scoped Matrix

namespace PaperLib.PiecewiseFlat

/-! ### 1. Undirected 6-edge carrier and squared edge-length lookup -/

section TetEdge

/-- The 6-element type of undirected edges of a 4-vertex tetrahedron, represented as non-diagonal
unordered vertex pairs in `Sym2 (Fin 4)`. -/
abbrev TetEdge : Type := { e : Sym2 (Fin 4) // ¬ e.IsDiag }

/-- Construct the undirected tetrahedron edge joining distinct vertices `i, j : Fin 4`. -/
@[expose] def mkTetEdge (i j : Fin 4) (h : i ≠ j) : TetEdge :=
  ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩

/-- Definitional unfolding of `PaperLib.PiecewiseFlat.mkTetEdge`. -/
theorem mkTetEdge_def (i j : Fin 4) (h : i ≠ j) :
    mkTetEdge i j h = ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩ := rfl

@[simp, grind =]
theorem coe_mkTetEdge (i j : Fin 4) (h : i ≠ j) :
    (mkTetEdge i j h : Sym2 (Fin 4)) = s(i, j) := rfl

/-- `PaperLib.PiecewiseFlat.mkTetEdge` is symmetric in its two distinct endpoint vertices. -/
@[grind =]
theorem mkTetEdge_comm (i j : Fin 4) (h : i ≠ j) :
    mkTetEdge i j h = mkTetEdge j i h.symm :=
  Subtype.ext Sym2.eq_swap

/-- A tetrahedron has exactly `6` undirected edges. -/
theorem card_tetEdge : Fintype.card TetEdge = 6 := by decide

private lemma univ_tetEdge_eq :
    (Finset.univ : Finset TetEdge) =
      {mkTetEdge 0 1 (by decide), mkTetEdge 0 2 (by decide), mkTetEdge 0 3 (by decide),
       mkTetEdge 1 2 (by decide), mkTetEdge 1 3 (by decide), mkTetEdge 2 3 (by decide)} := by
  decide

/-- Explicit expansion of a finite sum over `TetEdge` into the 6 ordered vertex pairs `(0, 1)`,
`(0, 2)`, `(0, 3)`, `(1, 2)`, `(1, 3)`, and `(2, 3)`. -/
theorem sum_tetEdge {M : Type*} [AddCommMonoid M] (f : TetEdge → M) :
    ∑ e : TetEdge, f e =
      f (mkTetEdge 0 1 (by decide)) + f (mkTetEdge 0 2 (by decide)) +
        f (mkTetEdge 0 3 (by decide)) + f (mkTetEdge 1 2 (by decide)) +
        f (mkTetEdge 1 3 (by decide)) + f (mkTetEdge 2 3 (by decide)) := by
  rw [univ_tetEdge_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ac_rfl

/-- Squared edge length between vertices `i, j : Fin 4` under an edge-length assignment
`L : TetEdge → ℝ`, vanishing on the diagonal `i = j`. -/
noncomputable def tetEdgeLenSq (L : TetEdge → ℝ) (i j : Fin 4) : ℝ :=
  if h : i = j then 0 else (L (mkTetEdge i j h)) ^ 2

/-- Definitional unfolding of `PaperLib.PiecewiseFlat.tetEdgeLenSq`. -/
theorem tetEdgeLenSq_def (L : TetEdge → ℝ) (i j : Fin 4) :
    tetEdgeLenSq L i j = if h : i = j then 0 else (L (mkTetEdge i j h)) ^ 2 := by
  unfold tetEdgeLenSq; rfl

@[simp, grind =]
theorem tetEdgeLenSq_self (L : TetEdge → ℝ) (i : Fin 4) : tetEdgeLenSq L i i = 0 := by
  simp [tetEdgeLenSq]

/-- Off-diagonal evaluation of `PaperLib.PiecewiseFlat.tetEdgeLenSq`. -/
@[grind =]
theorem tetEdgeLenSq_of_ne (L : TetEdge → ℝ) {i j : Fin 4} (h : i ≠ j) :
    tetEdgeLenSq L i j = (L (mkTetEdge i j h)) ^ 2 := by
  simp [tetEdgeLenSq, h]

/-- `PaperLib.PiecewiseFlat.tetEdgeLenSq` is symmetric in its vertex arguments. -/
theorem tetEdgeLenSq_comm (L : TetEdge → ℝ) (i j : Fin 4) :
    tetEdgeLenSq L i j = tetEdgeLenSq L j i := by
  by_cases h : i = j
  · subst h; rfl
  · rw [tetEdgeLenSq_of_ne L h, tetEdgeLenSq_of_ne L (Ne.symm h), mkTetEdge_comm]

/-- Squared edge lengths under `PaperLib.PiecewiseFlat.tetEdgeLenSq` are always nonnegative. -/
theorem tetEdgeLenSq_nonneg (L : TetEdge → ℝ) (i j : Fin 4) : 0 ≤ tetEdgeLenSq L i j := by
  by_cases h : i = j
  · subst h; simp
  · rw [tetEdgeLenSq_of_ne L h]; positivity

end TetEdge

/-! ### 2. Intrinsic Cayley–Menger invariants, polynomial formulas, and Euclidean cone -/

section CayleyMengerInvariants

/-- The bordered `5 × 5` Cayley–Menger matrix of an intrinsic edge-length assignment
`L : TetEdge → ℝ`, matching the `Fin.lastCases` bordering convention of
`Affine.Simplex.cayleyMengerMatrix`. -/
noncomputable def tetCayleyMengerMatrix (L : TetEdge → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases 0 (fun _ ↦ 1) j)
      (fun i' ↦ Fin.lastCases 1 (fun j' ↦ tetEdgeLenSq L i' j') j)
      i

/-- Definitional unfolding of `PaperLib.PiecewiseFlat.tetCayleyMengerMatrix`. -/
theorem tetCayleyMengerMatrix_def (L : TetEdge → ℝ) :
    tetCayleyMengerMatrix L =
      Matrix.of fun i j ↦
        Fin.lastCases
          (Fin.lastCases 0 (fun _ ↦ 1) j)
          (fun i' ↦ Fin.lastCases 1 (fun j' ↦ tetEdgeLenSq L i' j') j)
          i := by unfold tetCayleyMengerMatrix; rfl

@[simp, grind =]
theorem tetCayleyMengerMatrix_castSucc_castSucc (L : TetEdge → ℝ) (i j : Fin 4) :
    tetCayleyMengerMatrix L i.castSucc j.castSucc = tetEdgeLenSq L i j := by
  simp [tetCayleyMengerMatrix]

@[simp, grind =]
theorem tetCayleyMengerMatrix_castSucc_four (L : TetEdge → ℝ) (i : Fin 4) :
    tetCayleyMengerMatrix L i.castSucc 4 = 1 := by
  rw [tetCayleyMengerMatrix_def, Matrix.of_apply, Fin.lastCases_castSucc]
  exact Fin.lastCases_last

@[simp, grind =]
theorem tetCayleyMengerMatrix_four_castSucc (L : TetEdge → ℝ) (j : Fin 4) :
    tetCayleyMengerMatrix L 4 j.castSucc = 1 := by
  rw [tetCayleyMengerMatrix_def, Matrix.of_apply]
  exact (Fin.lastCases_last (motive := fun _ ↦ ℝ)).trans (Fin.lastCases_castSucc j)

@[simp, grind =]
theorem tetCayleyMengerMatrix_four_four (L : TetEdge → ℝ) :
    tetCayleyMengerMatrix L 4 4 = 0 := by
  rw [tetCayleyMengerMatrix_def, Matrix.of_apply]
  exact (Fin.lastCases_last (motive := fun _ ↦ ℝ)).trans Fin.lastCases_last

@[grind =]
theorem tetCayleyMengerMatrix_castSucc_self (L : TetEdge → ℝ) (i : Fin 4) :
    tetCayleyMengerMatrix L i.castSucc i.castSucc = 0 := by simp

/-- The intrinsic Cayley–Menger matrix is symmetric for every `L : TetEdge → ℝ`. -/
theorem isSymm_tetCayleyMengerMatrix (L : TetEdge → ℝ) : (tetCayleyMengerMatrix L).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    simp [tetEdgeLenSq_comm]

/-- The intrinsic `5 × 5` Cayley–Menger determinant `det C(L)`. -/
noncomputable def tetCayleyMengerDet (L : TetEdge → ℝ) : ℝ := (tetCayleyMengerMatrix L).det

/-- Definitional unfolding of `PaperLib.PiecewiseFlat.tetCayleyMengerDet`. -/
theorem tetCayleyMengerDet_def (L : TetEdge → ℝ) :
    tetCayleyMengerDet L = (tetCayleyMengerMatrix L).det := by unfold tetCayleyMengerDet; rfl

/-- The `4 × 4` submatrix of `tetCayleyMengerMatrix L` deleting vertex row `k` and column `l`. -/
noncomputable def tetCayleyMengerSubmatrix (L : TetEdge → ℝ) (k l : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (tetCayleyMengerMatrix L).submatrix k.castSucc.succAbove l.castSucc.succAbove

/-- Definitional unfolding of `PaperLib.PiecewiseFlat.tetCayleyMengerSubmatrix`. -/
theorem tetCayleyMengerSubmatrix_def (L : TetEdge → ℝ) (k l : Fin 4) :
    tetCayleyMengerSubmatrix L k l =
      (tetCayleyMengerMatrix L).submatrix k.castSucc.succAbove l.castSucc.succAbove := by
  unfold tetCayleyMengerSubmatrix; rfl

@[simp, grind =]
theorem tetCayleyMengerSubmatrix_apply (L : TetEdge → ℝ) (k l a b : Fin 4) :
    tetCayleyMengerSubmatrix L k l a b =
      tetCayleyMengerMatrix L (k.castSucc.succAbove a) (l.castSucc.succAbove b) := by
  unfold tetCayleyMengerSubmatrix; rfl

/-- The `4 × 4` principal Cayley–Menger face minor `D_l(L)` opposite vertex `l`. -/
noncomputable def tetCayleyMengerFaceMinor (L : TetEdge → ℝ) (l : Fin 4) : ℝ :=
  (tetCayleyMengerSubmatrix L l l).det

/-- Definitional unfolding of `PaperLib.PiecewiseFlat.tetCayleyMengerFaceMinor`. -/
theorem tetCayleyMengerFaceMinor_def (L : TetEdge → ℝ) (l : Fin 4) :
    tetCayleyMengerFaceMinor L l = (tetCayleyMengerSubmatrix L l l).det := by
  unfold tetCayleyMengerFaceMinor; rfl

/-- The `(k, l)` Cayley–Menger cofactor `(-1)^(k + l) det C_{[k, l]}(L)` of `L`. -/
noncomputable def tetCayleyMengerCofactor (L : TetEdge → ℝ) (k l : Fin 4) : ℝ :=
  (-1 : ℝ) ^ ((k : ℕ) + (l : ℕ)) * (tetCayleyMengerSubmatrix L k l).det

/-- Definitional unfolding of `PaperLib.PiecewiseFlat.tetCayleyMengerCofactor`. -/
theorem tetCayleyMengerCofactor_def (L : TetEdge → ℝ) (k l : Fin 4) :
    tetCayleyMengerCofactor L k l =
      (-1 : ℝ) ^ ((k : ℕ) + (l : ℕ)) * (tetCayleyMengerSubmatrix L k l).det := by
  unfold tetCayleyMengerCofactor; rfl

/-- `tetCayleyMengerCofactor L k l` equals `(tetCayleyMengerMatrix L).cofactor` at `(k, l)`. -/
theorem tetCayleyMengerCofactor_eq_cofactor (L : TetEdge → ℝ) (k l : Fin 4) :
    tetCayleyMengerCofactor L k l = (tetCayleyMengerMatrix L).cofactor k.castSucc l.castSucc := by
  rw [Matrix.cofactor_eq_sign_mul_minor_det, tetCayleyMengerCofactor_def,
    tetCayleyMengerSubmatrix_def]; simp

/-- Each diagonal Cayley–Menger cofactor equals the corresponding face minor. -/
@[simp, grind =]
theorem tetCayleyMengerCofactor_self (L : TetEdge → ℝ) (k : Fin 4) :
    tetCayleyMengerCofactor L k k = tetCayleyMengerFaceMinor L k := by
  rw [tetCayleyMengerCofactor_def, tetCayleyMengerFaceMinor_def, ← two_mul, pow_mul]; norm_num

/-- `tetCayleyMengerCofactor` is symmetric in its vertex indices. -/
theorem tetCayleyMengerCofactor_comm (L : TetEdge → ℝ) (k l : Fin 4) :
    tetCayleyMengerCofactor L k l = tetCayleyMengerCofactor L l k := by
  rw [tetCayleyMengerCofactor_eq_cofactor, tetCayleyMengerCofactor_eq_cofactor]
  exact (isSymm_tetCayleyMengerMatrix L).cofactor_apply l.castSucc k.castSucc

/-- For every `L : TetEdge → ℝ` and vertex `k : Fin 4`, the four vertex cofactors in row `k` sum to
zero (algebraic facet-normal closure identity from the bordering row of ones). -/
theorem sum_tetCayleyMengerCofactor_eq_zero (L : TetEdge → ℝ) (k : Fin 4) :
    ∑ l : Fin 4, tetCayleyMengerCofactor L k l = 0 := by
  have h := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ ↦ M 4 k.castSucc)
    (Matrix.mul_cofactor_transpose (tetCayleyMengerMatrix L))
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, show (Fin.last 4 : Fin 5) = 4 from rfl] at h
  have hne : (4 : Fin 5) ≠ k.castSucc := (Fin.castSucc_ne_last k).symm
  simp only [Matrix.transpose_apply, tetCayleyMengerMatrix_four_castSucc,
    tetCayleyMengerMatrix_four_four, one_mul, zero_mul, add_zero,
    ← tetCayleyMengerCofactor_eq_cofactor, Matrix.smul_apply, Matrix.one_apply_ne hne,
    smul_zero] at h
  exact h

private noncomputable def cmPermEquiv {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Fin 5 ≃ Fin 5 :=
  Affine.Simplex.cayleyMengerReindexEquiv <|
    Equiv.ofBijective ![a, b, c, d] <| Finite.injective_iff_bijective.mp fun p q hpq ↦ by
      fin_cases p <;> fin_cases q <;>
        simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm,
          hbc.symm, hbd.symm, hcd.symm] at hpq ⊢

/-- **Explicit Heron polynomial formula for `tetCayleyMengerFaceMinor`.** For distinct vertices
`a, b, c : Fin 4` avoiding `l`,
`D_l(L) = 2 * (x_{ab}^2 + x_{bc}^2 + x_{ca}^2) - (x_{ab} + x_{bc} + x_{ca})^2`. -/
theorem tetCayleyMengerFaceMinor_eq_poly (L : TetEdge → ℝ) {a b c l : Fin 4}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hal : a ≠ l) (hbl : b ≠ l) (hcl : c ≠ l) :
    tetCayleyMengerFaceMinor L l =
      2 * (tetEdgeLenSq L a b ^ 2 + tetEdgeLenSq L b c ^ 2 + tetEdgeLenSq L c a ^ 2) -
        (tetEdgeLenSq L a b + tetEdgeLenSq L b c + tetEdgeLenSq L c a) ^ 2 := by
  let e := cmPermEquiv hab hca.symm hal hbc hbl hcl
  let A := (tetCayleyMengerMatrix L).submatrix e e
  have he : e 0 = a.castSucc ∧ e 1 = b.castSucc ∧ e 2 = c.castSucc ∧ e 3 = l.castSucc ∧ e 4 = 4 :=
    ⟨Affine.Simplex.cayleyMengerReindexEquiv_castSucc _ 0,
     Affine.Simplex.cayleyMengerReindexEquiv_castSucc _ 1,
     Affine.Simplex.cayleyMengerReindexEquiv_castSucc _ 2,
     Affine.Simplex.cayleyMengerReindexEquiv_castSucc _ 3,
     Affine.Simplex.cayleyMengerReindexEquiv_last _⟩
  have hminor : tetCayleyMengerFaceMinor L l = A.cofactor 3 3 := by
    rw [← tetCayleyMengerCofactor_self, tetCayleyMengerCofactor_eq_cofactor, ← he.2.2.2.1,
      show A = (tetCayleyMengerMatrix L).submatrix e e from rfl,
      Matrix.cofactor_submatrix_equiv_self, Matrix.submatrix_apply]
  rw [hminor, Matrix.cofactor_eq_sign_mul_minor_det, Matrix.det_fin_four]
  simp only [A, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  norm_num [he.1, he.2.1, he.2.2.1, he.2.2.2.2]
  rw [tetEdgeLenSq_comm L b a, tetEdgeLenSq_comm L a c, tetEdgeLenSq_comm L c b]; ring

/-- **Explicit polynomial formula for `tetCayleyMengerCofactor`.** For pairwise distinct vertices
`i, j, k, l : Fin 4`, `D_{kl}(L)` equals
`2 x_{ij} (x_{ik} + x_{il} - x_{kl}) - (x_{ij} + x_{ik} - x_{jk})(x_{ij} + x_{il} - x_{jl})`. -/
theorem tetCayleyMengerCofactor_eq_poly (L : TetEdge → ℝ) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    tetCayleyMengerCofactor L k l =
      2 * tetEdgeLenSq L i j * (tetEdgeLenSq L i k + tetEdgeLenSq L i l - tetEdgeLenSq L k l) -
        (tetEdgeLenSq L i j + tetEdgeLenSq L i k - tetEdgeLenSq L j k) *
          (tetEdgeLenSq L i j + tetEdgeLenSq L i l - tetEdgeLenSq L j l) := by
  let e := cmPermEquiv hij hik hil hjk hjl hkl
  let A := (tetCayleyMengerMatrix L).submatrix e e
  have he : e 0 = i.castSucc ∧ e 1 = j.castSucc ∧ e 2 = k.castSucc ∧ e 3 = l.castSucc ∧ e 4 = 4 :=
    ⟨Affine.Simplex.cayleyMengerReindexEquiv_castSucc _ 0,
     Affine.Simplex.cayleyMengerReindexEquiv_castSucc _ 1,
     Affine.Simplex.cayleyMengerReindexEquiv_castSucc _ 2,
     Affine.Simplex.cayleyMengerReindexEquiv_castSucc _ 3,
     Affine.Simplex.cayleyMengerReindexEquiv_last _⟩
  have hcof : tetCayleyMengerCofactor L k l = A.cofactor 2 3 := by
    rw [tetCayleyMengerCofactor_eq_cofactor, ← he.2.2.1, ← he.2.2.2.1,
      show A = (tetCayleyMengerMatrix L).submatrix e e from rfl,
      Matrix.cofactor_submatrix_equiv_self, Matrix.submatrix_apply]
  rw [hcof, Matrix.cofactor_eq_sign_mul_minor_det, Matrix.det_fin_four]
  simp only [A, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  norm_num [he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2]
  rw [tetEdgeLenSq_comm L j i, tetEdgeLenSq_comm L l i, tetEdgeLenSq_comm L l j,
    tetEdgeLenSq_comm L l k]; ring

open Affine.Simplex in
/-- **Intrinsic Jacobi cofactor identity.** For every `L : TetEdge → ℝ` and pairwise distinct
vertices `i, j, k, l : Fin 4`,
`D_l(L) * D_k(L) = D_{kl}(L)^2 + 2 * L(e_{ij})^2 * det C(L)`. -/
theorem tetCayleyMengerFaceMinor_mul_eq_cofactor_sq_add (L : TetEdge → ℝ)
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    tetCayleyMengerFaceMinor L l * tetCayleyMengerFaceMinor L k =
      tetCayleyMengerCofactor L k l ^ 2 +
        2 * (L (mkTetEdge i j hij)) ^ 2 * tetCayleyMengerDet L := by
  let e := cmPermEquiv hkl hik.symm hjk.symm hil.symm hjl.symm hij
  let A := (tetCayleyMengerMatrix L).submatrix e e
  have hjac := Matrix.det_leadingCofactorSubmatrix_of_pos A (by decide : 1 ≤ 2) (by decide : 2 ≤ 5)
  have hA_det : A.det = tetCayleyMengerDet L := Matrix.det_submatrix_equiv_self e _
  have hA_cof (a b : Fin 5) : A.cofactor a b = (tetCayleyMengerMatrix L).cofactor (e a) (e b) := by
    rw [show A = (tetCayleyMengerMatrix L).submatrix e e from rfl,
      Matrix.cofactor_submatrix_equiv_self, Matrix.submatrix_apply]
  have he0 : e (Fin.castLE (by decide : 2 ≤ 5) 0) = k.castSucc :=
    cayleyMengerReindexEquiv_castSucc _ 0
  have he1 : e (Fin.castLE (by decide : 2 ≤ 5) 1) = l.castSucc :=
    cayleyMengerReindexEquiv_castSucc _ 1
  have hlead : (Matrix.leadingCofactorSubmatrix A (by decide : 2 ≤ 5)).det =
      tetCayleyMengerFaceMinor L k * tetCayleyMengerFaceMinor L l -
        tetCayleyMengerCofactor L k l ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.leadingCofactorSubmatrix_apply, hA_cof, he0, he1,
      ← tetCayleyMengerCofactor_eq_cofactor, tetCayleyMengerCofactor_self]
    rw [tetCayleyMengerCofactor_comm L l k, sq]
  have htrail : (Matrix.trailingSubmatrix A (by decide : 2 ≤ 5)).det =
      2 * (L (mkTetEdge i j hij)) ^ 2 := by
    rw [Matrix.det_fin_three]
    have h0 : e ⟨2 + (0 : Fin 3).1, by omega⟩ = i.castSucc := cayleyMengerReindexEquiv_castSucc _ 2
    have h1 : e ⟨2 + (1 : Fin 3).1, by omega⟩ = j.castSucc := cayleyMengerReindexEquiv_castSucc _ 3
    have h2 : e ⟨2 + (2 : Fin 3).1, by omega⟩ = 4 := cayleyMengerReindexEquiv_last _
    simp only [Matrix.trailingSubmatrix_apply, A, Matrix.submatrix_apply, h0, h1, h2,
      tetCayleyMengerMatrix_castSucc_self, tetCayleyMengerMatrix_castSucc_castSucc,
      tetCayleyMengerMatrix_castSucc_four, tetCayleyMengerMatrix_four_castSucc,
      tetCayleyMengerMatrix_four_four]
    rw [tetEdgeLenSq_comm L j i, tetEdgeLenSq_of_ne L hij]; ring
  rw [hlead, hA_det, htrail] at hjac; norm_num at hjac; linarith

/-- Intrinsic Euclidean volume `√(det C(L) / 288)` of an edge-length assignment `L`. -/
noncomputable def tetVolume (L : TetEdge → ℝ) : ℝ := Real.sqrt (tetCayleyMengerDet L / 288)

/-- Definitional unfolding of `PaperLib.PiecewiseFlat.tetVolume`. -/
theorem tetVolume_def (L : TetEdge → ℝ) :
    tetVolume L = Real.sqrt (tetCayleyMengerDet L / 288) := by unfold tetVolume; rfl

/-- `PaperLib.PiecewiseFlat.tetVolume` is always nonnegative. -/
theorem tetVolume_nonneg (L : TetEdge → ℝ) : 0 ≤ tetVolume L := Real.sqrt_nonneg _

/-- Euclidean realizability predicate on `L : TetEdge → ℝ`: positive edges, negative `4 × 4` face
minors, and positive `5 × 5` Cayley–Menger determinant. -/
@[expose] def IsEuclideanTetMetric (L : TetEdge → ℝ) : Prop :=
  (∀ e : TetEdge, 0 < L e) ∧
    (∀ k : Fin 4, tetCayleyMengerFaceMinor L k < 0) ∧ 0 < tetCayleyMengerDet L

/-- Definitional unfolding of `PaperLib.PiecewiseFlat.IsEuclideanTetMetric`. -/
theorem isEuclideanTetMetric_def (L : TetEdge → ℝ) :
    IsEuclideanTetMetric L = ((∀ e : TetEdge, 0 < L e) ∧
      (∀ k : Fin 4, tetCayleyMengerFaceMinor L k < 0) ∧ 0 < tetCayleyMengerDet L) := rfl

@[grind =]
theorem isEuclideanTetMetric_iff (L : TetEdge → ℝ) :
    IsEuclideanTetMetric L ↔ (∀ e : TetEdge, 0 < L e) ∧
      (∀ k : Fin 4, tetCayleyMengerFaceMinor L k < 0) ∧ 0 < tetCayleyMengerDet L := Iff.rfl

/-- The intrinsic volume of a Euclidean tetrahedron metric is strictly positive. -/
theorem IsEuclideanTetMetric.tetVolume_pos {L : TetEdge → ℝ} (hL : IsEuclideanTetMetric L) :
    0 < tetVolume L := Real.sqrt_pos.mpr (div_pos hL.2.2 (by norm_num))

/-- For a Euclidean tetrahedron metric `L`, `tetCayleyMengerDet L = 288 * tetVolume L ^ 2`. -/
theorem IsEuclideanTetMetric.tetCayleyMengerDet_eq_tetVolume_sq {L : TetEdge → ℝ}
    (hL : IsEuclideanTetMetric L) : tetCayleyMengerDet L = 288 * tetVolume L ^ 2 := by
  rw [tetVolume_def, Real.sq_sqrt (div_nonneg hL.2.2.le (by norm_num))]; ring

private lemma continuous_tetCayleyMengerMatrix_apply (i j : Fin 5) :
    Continuous (fun L : TetEdge → ℝ ↦ tetCayleyMengerMatrix L i j) := by
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp_rw [show (Fin.last 4 : Fin 5) = 4 from rfl, tetCayleyMengerMatrix_four_four]
    exact continuous_const
  · simp_rw [show (Fin.last 4 : Fin 5) = 4 from rfl, tetCayleyMengerMatrix_four_castSucc]
    exact continuous_const
  · simp_rw [show (Fin.last 4 : Fin 5) = 4 from rfl, tetCayleyMengerMatrix_castSucc_four]
    exact continuous_const
  · simp_rw [tetCayleyMengerMatrix_castSucc_castSucc]
    by_cases h : i' = j'
    · subst h; simp_rw [tetEdgeLenSq_self]; exact continuous_const
    · simp_rw [tetEdgeLenSq_of_ne _ h]; exact (continuous_apply (mkTetEdge i' j' h)).pow 2

/-- The set of Euclidean tetrahedron metrics is an open cone in `TetEdge → ℝ`. -/
theorem isOpen_isEuclideanTetMetric : IsOpen {L : TetEdge → ℝ | IsEuclideanTetMetric L} := by
  have hdet_cont : Continuous tetCayleyMengerDet :=
    Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_tetCayleyMengerMatrix_apply i j)
  have hmin_cont (k : Fin 4) : Continuous (fun L ↦ tetCayleyMengerFaceMinor L k) :=
    Continuous.matrix_det (continuous_pi fun a ↦ continuous_pi fun b ↦
      continuous_tetCayleyMengerMatrix_apply _ _)
  have hset : {L : TetEdge → ℝ | IsEuclideanTetMetric L} =
      (⋂ e : TetEdge, {L : TetEdge → ℝ | 0 < L e}) ∩
        ((⋂ k : Fin 4, {L : TetEdge → ℝ | tetCayleyMengerFaceMinor L k < 0}) ∩
          {L : TetEdge → ℝ | 0 < tetCayleyMengerDet L}) := by
    ext L; simp [IsEuclideanTetMetric]
  rw [hset]
  exact (isOpen_iInter_of_finite fun e ↦ isOpen_lt continuous_const (continuous_apply e)).inter
    ((isOpen_iInter_of_finite fun k ↦ isOpen_lt (hmin_cont k) continuous_const).inter
      (isOpen_lt continuous_const hdet_cont))

/-- Squared cosine `((a^2 + b^2 - c^2) / (2 a b))^2` of the planar angle opposite side `c` in a
triangle with side lengths `a, b, c`. -/
noncomputable def triCosSq (a b c : ℝ) : ℝ :=
  ((a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)) ^ 2

/-- Definitional unfolding of `PaperLib.PiecewiseFlat.triCosSq`. -/
theorem triCosSq_def (a b c : ℝ) :
    triCosSq a b c = ((a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)) ^ 2 := by unfold triCosSq; rfl

/-- `PaperLib.PiecewiseFlat.triCosSq` is symmetric in the two adjacent side lengths `a` and `b`. -/
theorem triCosSq_comm (a b c : ℝ) : triCosSq a b c = triCosSq b a c := by
  rw [triCosSq_def, triCosSq_def]; ring

/-- `PaperLib.PiecewiseFlat.triCosSq` is scale-invariant under nonzero rescaling `r ≠ 0`. -/
theorem triCosSq_mul (r a b c : ℝ) (hr : r ≠ 0) :
    triCosSq (r * a) (r * b) (r * c) = triCosSq a b c := by
  rw [triCosSq_def, triCosSq_def]
  have hnum : (r * a) ^ 2 + (r * b) ^ 2 - (r * c) ^ 2 = r ^ 2 * (a ^ 2 + b ^ 2 - c ^ 2) := by ring
  have hden : 2 * (r * a) * (r * b) = r ^ 2 * (2 * a * b) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hr)]

/-- Exact relation between `1 - triCosSq` at vertex `i` of the face opposite `l` and
`-tetCayleyMengerFaceMinor L l`. -/
theorem one_sub_triCosSq_eq (L : TetEdge → ℝ) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hLij : L (mkTetEdge i j hij) ≠ 0) (hLik : L (mkTetEdge i k hik) ≠ 0) :
    1 - triCosSq (L (mkTetEdge i j hij)) (L (mkTetEdge i k hik)) (L (mkTetEdge j k hjk)) =
      -tetCayleyMengerFaceMinor L l /
        (4 * L (mkTetEdge i j hij) ^ 2 * L (mkTetEdge i k hik) ^ 2) := by
  rw [tetCayleyMengerFaceMinor_eq_poly L hij hjk hik.symm hil hjl hkl, triCosSq_def,
    tetEdgeLenSq_of_ne L hij, tetEdgeLenSq_of_ne L hjk, tetEdgeLenSq_of_ne L hik.symm,
    mkTetEdge_comm k i hik.symm]
  field_simp; ring

/-- On any Euclidean tetrahedron metric `L`, every planar face angle has `triCosSq < 1`. -/
theorem triCosSq_lt_one {L : TetEdge → ℝ} (hL : IsEuclideanTetMetric L) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    triCosSq (L (mkTetEdge i j hij)) (L (mkTetEdge i k hik)) (L (mkTetEdge j k hjk)) < 1 := by
  have h := one_sub_triCosSq_eq L hij hik hil hjk hjl hkl (hL.1 _).ne' (hL.1 _).ne'
  have h1 : 0 < L (mkTetEdge i j hij) := hL.1 _
  have h2 : 0 < L (mkTetEdge i k hik) := hL.1 _
  have hpos : 0 < 1 -
      triCosSq (L (mkTetEdge i j hij)) (L (mkTetEdge i k hik)) (L (mkTetEdge j k hjk)) := by
    rw [h]; exact div_pos (neg_pos.mpr (hL.2.1 l)) (by positivity)
  linarith

end CayleyMengerInvariants

/-! ### 3. Intrinsic dihedral cosine, dihedral angle, and `Affine.Simplex` bridge -/

section DihedralAndSimplexBridge

/-- Intrinsic cosine `D_{kl}(L) / √(D_k(L) D_l(L))` of the interior dihedral angle between the
faces opposite vertices `k` and `l`. -/
noncomputable def tetDihedralCosOpp (L : TetEdge → ℝ) (k l : Fin 4) : ℝ :=
  tetCayleyMengerCofactor L k l /
    Real.sqrt (tetCayleyMengerFaceMinor L k * tetCayleyMengerFaceMinor L l)

/-- Definitional unfolding of `PaperLib.PiecewiseFlat.tetDihedralCosOpp`. -/
theorem tetDihedralCosOpp_def (L : TetEdge → ℝ) (k l : Fin 4) :
    tetDihedralCosOpp L k l =
      tetCayleyMengerCofactor L k l /
        Real.sqrt (tetCayleyMengerFaceMinor L k * tetCayleyMengerFaceMinor L l) := by
  unfold tetDihedralCosOpp; rfl

/-- `PaperLib.PiecewiseFlat.tetDihedralCosOpp` is symmetric in `k` and `l`. -/
theorem tetDihedralCosOpp_comm (L : TetEdge → ℝ) (k l : Fin 4) :
    tetDihedralCosOpp L k l = tetDihedralCosOpp L l k := by
  rw [tetDihedralCosOpp_def, tetDihedralCosOpp_def, tetCayleyMengerCofactor_comm,
    mul_comm (tetCayleyMengerFaceMinor L k)]

/-- Intrinsic interior dihedral angle `arccos (tetDihedralCosOpp L k l)` between faces `k, l`. -/
noncomputable def tetDihedralAngleOpp (L : TetEdge → ℝ) (k l : Fin 4) : ℝ :=
  Real.arccos (tetDihedralCosOpp L k l)

/-- Definitional unfolding of `PaperLib.PiecewiseFlat.tetDihedralAngleOpp`. -/
theorem tetDihedralAngleOpp_def (L : TetEdge → ℝ) (k l : Fin 4) :
    tetDihedralAngleOpp L k l = Real.arccos (tetDihedralCosOpp L k l) := by
  unfold tetDihedralAngleOpp; rfl

/-- `PaperLib.PiecewiseFlat.tetDihedralAngleOpp` is symmetric in `k` and `l`. -/
theorem tetDihedralAngleOpp_comm (L : TetEdge → ℝ) (k l : Fin 4) :
    tetDihedralAngleOpp L k l = tetDihedralAngleOpp L l k := by
  rw [tetDihedralAngleOpp_def, tetDihedralAngleOpp_def, tetDihedralCosOpp_comm]

/-- The `2`-element finset of vertices in `Fin 4` not incident to an undirected edge `e`. -/
def tetOppositeFinset (e : TetEdge) : Finset (Fin 4) := Finset.univ.filter (fun v : Fin 4 ↦ v ∉ e.1)

/-- Definitional unfolding of `PaperLib.PiecewiseFlat.tetOppositeFinset`. -/
theorem tetOppositeFinset_def (e : TetEdge) :
    tetOppositeFinset e = Finset.univ.filter (fun v : Fin 4 ↦ v ∉ e.1) := by
  unfold tetOppositeFinset; rfl

/-- For every edge `e : TetEdge`, `tetOppositeFinset e` is nonempty. -/
theorem tetOppositeFinset_nonempty (e : TetEdge) : (tetOppositeFinset e).Nonempty := by
  rcases e with ⟨x, hx⟩; revert hx; refine Sym2.ind (fun a b hx ↦ ?_) x
  change (Finset.univ.filter (fun v : Fin 4 ↦ v ∉ s(a, b))).Nonempty
  fin_cases a <;> fin_cases b <;> first | exact absurd (Sym2.mk_isDiag_iff.mpr rfl) hx | decide

/-- The canonically ordered pair `(k, l)` (`k < l`) of vertices in `Fin 4` opposite `e`. -/
def tetOppositePair (e : TetEdge) : Fin 4 × Fin 4 :=
  ((tetOppositeFinset e).min' (tetOppositeFinset_nonempty e),
   (tetOppositeFinset e).max' (tetOppositeFinset_nonempty e))

/-- Definitional unfolding of `PaperLib.PiecewiseFlat.tetOppositePair`. -/
theorem tetOppositePair_def (e : TetEdge) : tetOppositePair e =
    ((tetOppositeFinset e).min' (tetOppositeFinset_nonempty e),
     (tetOppositeFinset e).max' (tetOppositeFinset_nonempty e)) := by unfold tetOppositePair; rfl

/-- The two vertices in `tetOppositePair e` are strictly ordered (`fst < snd`). -/
theorem tetOppositePair_fst_lt_snd (e : TetEdge) :
    (tetOppositePair e).1 < (tetOppositePair e).2 := by
  rcases e with ⟨x, hx⟩; revert hx; refine Sym2.ind (fun a b hx ↦ ?_) x
  have hne : (Finset.univ.filter (fun v : Fin 4 ↦ v ∉ s(a, b))).Nonempty :=
    tetOppositeFinset_nonempty ⟨s(a, b), hx⟩
  change (Finset.univ.filter (fun v : Fin 4 ↦ v ∉ s(a, b))).min' hne <
    (Finset.univ.filter (fun v : Fin 4 ↦ v ∉ s(a, b))).max' hne
  revert hne
  fin_cases a <;> fin_cases b <;> first | exact absurd (Sym2.mk_isDiag_iff.mpr rfl) hx | decide

/-- The two vertices in `tetOppositePair e` are distinct. -/
theorem tetOppositePair_fst_ne_snd (e : TetEdge) :
    (tetOppositePair e).1 ≠ (tetOppositePair e).2 := (tetOppositePair_fst_lt_snd e).ne

private lemma tetOppositePair_mkTetEdge_eq_or {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    tetOppositePair (mkTetEdge i j hij) = (k, l) ∨
      tetOppositePair (mkTetEdge i j hij) = (l, k) := by
  let eg : Fin 4 ≃ Fin 4 := Equiv.ofBijective ![i, j, k, l] <|
    Finite.injective_iff_bijective.mp fun p q hpq ↦ by
      fin_cases p <;> fin_cases q <;>
        simp [hij, hik, hil, hjk, hjl, hkl, hij.symm, hik.symm, hil.symm,
          hjk.symm, hjl.symm, hkl.symm] at hpq ⊢
  have hmem_iff (v : Fin 4) (hv : v ∈ tetOppositeFinset (mkTetEdge i j hij)) : v = k ∨ v = l := by
    simp only [tetOppositeFinset, Finset.mem_filter, Finset.mem_univ, true_and, coe_mkTetEdge,
      Sym2.mem_iff, not_or] at hv
    obtain ⟨m, rfl⟩ := eg.surjective v; fin_cases m <;> simp_all [eg]
  have h1 : (tetOppositePair (mkTetEdge i j hij)).1 = k ∨
      (tetOppositePair (mkTetEdge i j hij)).1 = l :=
    hmem_iff _ (Finset.min'_mem _ (tetOppositeFinset_nonempty (mkTetEdge i j hij)))
  have h2 : (tetOppositePair (mkTetEdge i j hij)).2 = k ∨
      (tetOppositePair (mkTetEdge i j hij)).2 = l :=
    hmem_iff _ (Finset.max'_mem _ (tetOppositeFinset_nonempty (mkTetEdge i j hij)))
  have hne := tetOppositePair_fst_ne_snd (mkTetEdge i j hij)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp_all [Prod.ext_iff]

/-- Intrinsic dihedral cosine along edge `e`, evaluated on `tetOppositePair e`. -/
noncomputable def tetDihedralCos (L : TetEdge → ℝ) (e : TetEdge) : ℝ :=
  tetDihedralCosOpp L (tetOppositePair e).1 (tetOppositePair e).2

/-- Definitional unfolding of `PaperLib.PiecewiseFlat.tetDihedralCos`. -/
theorem tetDihedralCos_def (L : TetEdge → ℝ) (e : TetEdge) :
    tetDihedralCos L e = tetDihedralCosOpp L (tetOppositePair e).1 (tetOppositePair e).2 := by
  unfold tetDihedralCos; rfl

/-- Intrinsic interior dihedral angle `arccos (tetDihedralCos L e)` along edge `e : TetEdge`. -/
noncomputable def tetDihedralAngle (L : TetEdge → ℝ) (e : TetEdge) : ℝ :=
  Real.arccos (tetDihedralCos L e)

/-- Definitional unfolding of `PaperLib.PiecewiseFlat.tetDihedralAngle`. -/
theorem tetDihedralAngle_def (L : TetEdge → ℝ) (e : TetEdge) :
    tetDihedralAngle L e = Real.arccos (tetDihedralCos L e) := by unfold tetDihedralAngle; rfl

/-- Dihedral cosine along edge `(i, j)` equals `tetDihedralCosOpp L k l` on opposite `(k, l)`. -/
theorem tetDihedralCos_mkTetEdge (L : TetEdge → ℝ) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    tetDihedralCos L (mkTetEdge i j hij) = tetDihedralCosOpp L k l := by
  rw [tetDihedralCos_def]
  rcases tetOppositePair_mkTetEdge_eq_or hij hik hil hjk hjl hkl with hp | hp
  · rw [hp]
  · rw [hp, tetDihedralCosOpp_comm]

/-- Dihedral angle along edge `(i, j)` equals `tetDihedralAngleOpp L k l` on opposite `(k, l)`. -/
theorem tetDihedralAngle_mkTetEdge (L : TetEdge → ℝ) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    tetDihedralAngle L (mkTetEdge i j hij) = tetDihedralAngleOpp L k l := by
  rw [tetDihedralAngle_def, tetDihedralAngleOpp_def,
    tetDihedralCos_mkTetEdge L hij hik hil hjk hjl hkl]

private lemma exists_compl_pair_fin4 {k l : Fin 4} (hkl : k ≠ l) :
    ∃ i j : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l := by
  let e : TetEdge := mkTetEdge k l hkl
  refine ⟨(tetOppositePair e).1, (tetOppositePair e).2, tetOppositePair_fst_ne_snd e, ?_⟩
  have h1 : (tetOppositePair e).1 ∈ tetOppositeFinset e :=
    Finset.min'_mem (tetOppositeFinset e) (tetOppositeFinset_nonempty e)
  have h2 : (tetOppositePair e).2 ∈ tetOppositeFinset e :=
    Finset.max'_mem (tetOppositeFinset e) (tetOppositeFinset_nonempty e)
  simp only [tetOppositeFinset, Finset.mem_filter, Finset.mem_univ, true_and, e, coe_mkTetEdge,
    Sym2.mem_iff, not_or] at h1 h2
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- On any Euclidean tetrahedron metric `L` and distinct vertices `k ≠ l`,
`|tetDihedralCosOpp L k l| < 1`. -/
theorem abs_tetDihedralCosOpp_lt_one {L : TetEdge → ℝ} (hL : IsEuclideanTetMetric L)
    {k l : Fin 4} (hkl : k ≠ l) :
    |tetDihedralCosOpp L k l| < 1 := by
  obtain ⟨i, j, hij, hik, hil, hjk, hjl⟩ := exists_compl_pair_fin4 hkl
  have hprod_pos : 0 < tetCayleyMengerFaceMinor L k * tetCayleyMengerFaceMinor L l :=
    mul_pos_of_neg_of_neg (hL.2.1 k) (hL.2.1 l)
  have hjac := tetCayleyMengerFaceMinor_mul_eq_cofactor_sq_add L hij hik hil hjk hjl hkl
  have hsq_lt : (tetDihedralCosOpp L k l) ^ 2 < 1 := by
    rw [tetDihedralCosOpp_def, div_pow, Real.sq_sqrt hprod_pos.le, div_lt_one hprod_pos]
    nlinarith [sq_pos_of_pos (hL.1 (mkTetEdge i j hij)), hL.2.2]
  rw [abs_lt]
  constructor <;> nlinarith [hsq_lt]

/-- On any Euclidean tetrahedron metric `L`, `|tetDihedralCos L e| < 1`. -/
theorem abs_tetDihedralCos_lt_one {L : TetEdge → ℝ} (hL : IsEuclideanTetMetric L) (e : TetEdge) :
    |tetDihedralCos L e| < 1 :=
  abs_tetDihedralCosOpp_lt_one hL (tetOppositePair_fst_ne_snd e)

/-- On any Euclidean tetrahedron metric `L`, `-1 < tetDihedralCos L e`. -/
theorem neg_one_lt_tetDihedralCos {L : TetEdge → ℝ} (hL : IsEuclideanTetMetric L) (e : TetEdge) :
    -1 < tetDihedralCos L e := (abs_lt.mp (abs_tetDihedralCos_lt_one hL e)).1

/-- On any Euclidean tetrahedron metric `L`, `tetDihedralCos L e < 1`. -/
theorem tetDihedralCos_lt_one {L : TetEdge → ℝ} (hL : IsEuclideanTetMetric L) (e : TetEdge) :
    tetDihedralCos L e < 1 := (abs_lt.mp (abs_tetDihedralCos_lt_one hL e)).2

/-- On any Euclidean tetrahedron metric `L` and distinct `k ≠ l`,
`cos (tetDihedralAngleOpp L k l) = tetDihedralCosOpp L k l`. -/
theorem cos_tetDihedralAngleOpp {L : TetEdge → ℝ} (hL : IsEuclideanTetMetric L)
    {k l : Fin 4} (hkl : k ≠ l) :
    Real.cos (tetDihedralAngleOpp L k l) = tetDihedralCosOpp L k l := by
  have h := abs_lt.mp (abs_tetDihedralCosOpp_lt_one hL hkl)
  rw [tetDihedralAngleOpp_def]; exact Real.cos_arccos h.1.le h.2.le

/-- On any Euclidean tetrahedron metric `L`, `cos (tetDihedralAngle L e) = tetDihedralCos L e`. -/
theorem cos_tetDihedralAngle {L : TetEdge → ℝ} (hL : IsEuclideanTetMetric L) (e : TetEdge) :
    Real.cos (tetDihedralAngle L e) = tetDihedralCos L e := by
  rw [tetDihedralAngle_def]
  exact Real.cos_arccos (neg_one_lt_tetDihedralCos hL e).le (tetDihedralCos_lt_one hL e).le

/-- On any Euclidean tetrahedron metric `L`, every dihedral angle is strictly positive. -/
theorem tetDihedralAngle_pos {L : TetEdge → ℝ} (hL : IsEuclideanTetMetric L) (e : TetEdge) :
    0 < tetDihedralAngle L e := by
  rw [tetDihedralAngle_def, Real.arccos_pos]; exact tetDihedralCos_lt_one hL e

/-- On any Euclidean tetrahedron metric `L`, every dihedral angle is strictly less than `π`. -/
theorem tetDihedralAngle_lt_pi {L : TetEdge → ℝ} (hL : IsEuclideanTetMetric L) (e : TetEdge) :
    tetDihedralAngle L e < Real.pi := by
  rw [tetDihedralAngle_def, Real.arccos_lt_pi]; exact neg_one_lt_tetDihedralCos hL e

/-- **Intrinsic tetrahedral sine-volume formula.** For a Euclidean tetrahedron metric `L` and
pairwise distinct vertices `i, j, k, l : Fin 4`,
`sin (tetDihedralAngleOpp L k l) = 24 * L(e_{ij}) * tetVolume L / √(D_k(L) D_l(L))`. -/
theorem sin_tetDihedralAngleOpp {L : TetEdge → ℝ} (hL : IsEuclideanTetMetric L)
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    Real.sin (tetDihedralAngleOpp L k l) =
      24 * L (mkTetEdge i j hij) * tetVolume L /
        Real.sqrt (tetCayleyMengerFaceMinor L k * tetCayleyMengerFaceMinor L l) := by
  rw [tetDihedralAngleOpp_def, Real.sin_arccos]
  have hprod_pos : 0 < tetCayleyMengerFaceMinor L k * tetCayleyMengerFaceMinor L l :=
    mul_pos_of_neg_of_neg (hL.2.1 k) (hL.2.1 l)
  have hjac := tetCayleyMengerFaceMinor_mul_eq_cofactor_sq_add L hij hik hil hjk hjl hkl
  have hvol_sq := hL.tetCayleyMengerDet_eq_tetVolume_sq
  have hedge_pos : 0 < L (mkTetEdge i j hij) := hL.1 _
  have hvol_pos : 0 < tetVolume L := hL.tetVolume_pos
  have h1 : 1 - tetDihedralCosOpp L k l ^ 2 =
      (24 * L (mkTetEdge i j hij) * tetVolume L /
        Real.sqrt (tetCayleyMengerFaceMinor L k * tetCayleyMengerFaceMinor L l)) ^ 2 := by
    rw [tetDihedralCosOpp_def, div_pow, Real.sq_sqrt hprod_pos.le, one_sub_div hprod_pos.ne']
    have hnum : tetCayleyMengerFaceMinor L k * tetCayleyMengerFaceMinor L l -
        tetCayleyMengerCofactor L k l ^ 2 = (24 * L (mkTetEdge i j hij) * tetVolume L) ^ 2 := by
      nlinarith [hjac, hvol_sq]
    rw [hnum, div_pow, Real.sq_sqrt hprod_pos.le]
  rw [h1, Real.sqrt_sq (by positivity)]

/-- **Intrinsic edge dihedral sine formula.** For a Euclidean tetrahedron metric `L` and pairwise
distinct vertices `i, j, k, l : Fin 4`,
`sin (tetDihedralAngle L (mkTetEdge i j hij)) = 24 * L(e_{ij}) * tetVolume L / √(D_k(L) D_l(L))`. -/
theorem sin_tetDihedralAngle_mkTetEdge {L : TetEdge → ℝ} (hL : IsEuclideanTetMetric L)
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    Real.sin (tetDihedralAngle L (mkTetEdge i j hij)) =
      24 * L (mkTetEdge i j hij) * tetVolume L /
        Real.sqrt (tetCayleyMengerFaceMinor L k * tetCayleyMengerFaceMinor L l) := by
  rw [tetDihedralAngle_mkTetEdge L hij hik hil hjk hjl hkl]
  exact sin_tetDihedralAngleOpp hL hij hik hil hjk hjl hkl

section SimplexBridge

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- Extract the intrinsic edge-length metric `TetEdge → ℝ` of an embedded Euclidean `3`-simplex
`s : Affine.Simplex ℝ P 3` by sending each undirected edge `{i, j}` to
`dist (s.points i) (s.points j)`. -/
noncomputable def tetMetricOfSimplex (s : Affine.Simplex ℝ P 3) : TetEdge → ℝ :=
  fun e ↦ Sym2.lift ⟨fun i j ↦ dist (s.points i) (s.points j), fun _ _ ↦ dist_comm _ _⟩ e.1

/-- Definitional unfolding of `PaperLib.PiecewiseFlat.tetMetricOfSimplex`. -/
theorem tetMetricOfSimplex_def (s : Affine.Simplex ℝ P 3) :
    tetMetricOfSimplex s = fun e ↦
      Sym2.lift ⟨fun i j ↦ dist (s.points i) (s.points j), fun _ _ ↦ dist_comm _ _⟩ e.1 := by
  unfold tetMetricOfSimplex; rfl

@[simp, grind =]
theorem tetMetricOfSimplex_mkTetEdge (s : Affine.Simplex ℝ P 3) {i j : Fin 4} (hij : i ≠ j) :
    tetMetricOfSimplex s (mkTetEdge i j hij) = dist (s.points i) (s.points j) := by
  rw [tetMetricOfSimplex_def]; rfl

@[simp, grind =]
theorem tetEdgeLenSq_tetMetricOfSimplex (s : Affine.Simplex ℝ P 3) (i j : Fin 4) :
    tetEdgeLenSq (tetMetricOfSimplex s) i j = dist (s.points i) (s.points j) ^ 2 := by
  by_cases h : i = j
  · subst h; simp
  · rw [tetEdgeLenSq_of_ne _ h, tetMetricOfSimplex_mkTetEdge]

/-- The intrinsic Cayley–Menger matrix of `tetMetricOfSimplex s` equals `s.cayleyMengerMatrix`. -/
@[simp]
theorem tetCayleyMengerMatrix_tetMetricOfSimplex (s : Affine.Simplex ℝ P 3) :
    tetCayleyMengerMatrix (tetMetricOfSimplex s) = s.cayleyMengerMatrix := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · rw [Affine.Simplex.cayleyMengerMatrix_last_last]; simp
  · rw [Affine.Simplex.cayleyMengerMatrix_last_castSucc]; simp
  · rw [Affine.Simplex.cayleyMengerMatrix_castSucc_last]; simp
  · simp

/-- The intrinsic Cayley–Menger determinant of `tetMetricOfSimplex s` equals `s.cayleyMengerDet`. -/
@[simp]
theorem tetCayleyMengerDet_tetMetricOfSimplex (s : Affine.Simplex ℝ P 3) :
    tetCayleyMengerDet (tetMetricOfSimplex s) = s.cayleyMengerDet := by
  rw [tetCayleyMengerDet_def, Affine.Simplex.cayleyMengerDet_def,
    tetCayleyMengerMatrix_tetMetricOfSimplex]

/-- The intrinsic `(k, l)` submatrix of `tetMetricOfSimplex s` equals
`s.cayleyMengerSubmatrix k l`. -/
@[simp]
theorem tetCayleyMengerSubmatrix_tetMetricOfSimplex (s : Affine.Simplex ℝ P 3) (k l : Fin 4) :
    tetCayleyMengerSubmatrix (tetMetricOfSimplex s) k l = s.cayleyMengerSubmatrix k l := by
  rw [tetCayleyMengerSubmatrix_def, Affine.Simplex.cayleyMengerSubmatrix_def,
    tetCayleyMengerMatrix_tetMetricOfSimplex]

/-- The intrinsic face minor of `tetMetricOfSimplex s` equals `s.cayleyMengerFaceMinor l`. -/
@[simp]
theorem tetCayleyMengerFaceMinor_tetMetricOfSimplex (s : Affine.Simplex ℝ P 3) (l : Fin 4) :
    tetCayleyMengerFaceMinor (tetMetricOfSimplex s) l = s.cayleyMengerFaceMinor l := by
  rw [tetCayleyMengerFaceMinor_def, Affine.Simplex.cayleyMengerFaceMinor_def,
    tetCayleyMengerSubmatrix_tetMetricOfSimplex]

/-- The intrinsic cofactor of `tetMetricOfSimplex s` equals `s.cayleyMengerCofactor k l`. -/
@[simp]
theorem tetCayleyMengerCofactor_tetMetricOfSimplex (s : Affine.Simplex ℝ P 3) (k l : Fin 4) :
    tetCayleyMengerCofactor (tetMetricOfSimplex s) k l = s.cayleyMengerCofactor k l := by
  rw [tetCayleyMengerCofactor_def, Affine.Simplex.cayleyMengerCofactor_def,
    tetCayleyMengerSubmatrix_tetMetricOfSimplex]

/-- Every nondegenerate Euclidean `3`-simplex induces a metric in the open cone
`IsEuclideanTetMetric`. -/
theorem isEuclideanTetMetric_tetMetricOfSimplex (s : Affine.Simplex ℝ P 3) :
    IsEuclideanTetMetric (tetMetricOfSimplex s) := by
  refine ⟨fun e ↦ ?_, fun k ↦ ?_, ?_⟩
  · rcases e with ⟨x, hx⟩; revert hx; refine Sym2.ind (fun i j hx ↦ ?_) x
    exact dist_pos.mpr (s.independent.injective.ne (Sym2.mk_isDiag_iff.not.mp hx))
  · rw [tetCayleyMengerFaceMinor_tetMetricOfSimplex]; exact s.cayleyMengerFaceMinor_neg k
  · rw [tetCayleyMengerDet_tetMetricOfSimplex]; exact s.cayleyMengerDet_three_pos

/-- The intrinsic volume of `tetMetricOfSimplex s` equals `s.volume`. -/
@[simp]
theorem tetVolume_tetMetricOfSimplex (s : Affine.Simplex ℝ P 3) :
    tetVolume (tetMetricOfSimplex s) = s.volume := by
  rw [tetVolume_def, tetCayleyMengerDet_tetMetricOfSimplex, s.cayleyMengerDet_three,
    mul_div_cancel_left₀ _ (by norm_num), Real.sqrt_sq s.volume_pos.le]

/-- `tetDihedralCosOpp` of `tetMetricOfSimplex s` equals `cos (s.dihedralAngle k l)`. -/
theorem tetDihedralCosOpp_tetMetricOfSimplex (s : Affine.Simplex ℝ P 3) (k l : Fin 4) :
    tetDihedralCosOpp (tetMetricOfSimplex s) k l = Real.cos (s.dihedralAngle k l) := by
  rw [tetDihedralCosOpp_def, s.cos_dihedralAngle_eq_cayleyMengerCofactor_div,
    tetCayleyMengerCofactor_tetMetricOfSimplex, tetCayleyMengerFaceMinor_tetMetricOfSimplex,
    tetCayleyMengerFaceMinor_tetMetricOfSimplex]

/-- `tetDihedralAngleOpp` of `tetMetricOfSimplex s` equals `s.dihedralAngle k l`. -/
@[simp]
theorem tetDihedralAngleOpp_tetMetricOfSimplex (s : Affine.Simplex ℝ P 3) (k l : Fin 4) :
    tetDihedralAngleOpp (tetMetricOfSimplex s) k l = s.dihedralAngle k l := by
  rw [tetDihedralAngleOpp_def, tetDihedralCosOpp_tetMetricOfSimplex]
  exact Real.arccos_cos (s.dihedralAngle_nonneg k l) (s.dihedralAngle_le_pi k l)

/-- For pairwise distinct vertices `i, j, k, l : Fin 4` of a `3`-simplex `s`, the intrinsic
dihedral angle along edge `(i, j)` equals `s.dihedralAngle k l`. -/
theorem tetDihedralAngle_tetMetricOfSimplex (s : Affine.Simplex ℝ P 3)
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    tetDihedralAngle (tetMetricOfSimplex s) (mkTetEdge i j hij) = s.dihedralAngle k l := by
  rw [tetDihedralAngle_mkTetEdge _ hij hik hil hjk hjl hkl,
    tetDihedralAngleOpp_tetMetricOfSimplex]

end SimplexBridge

end DihedralAndSimplexBridge

/-! ### 4. Scaling homogeneity, Fréchet derivative of dihedral angle, and 3D Schläfli identity -/

section ScalingDerivativeSchlafli

private lemma exists_compl_triple_fin4 (l : Fin 4) :
    ∃ a b c : Fin 4, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ a ≠ l ∧ b ≠ l ∧ c ≠ l := by
  fin_cases l
  · exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩

@[simp, grind =]
theorem tetEdgeLenSq_smul (c : ℝ) (L : TetEdge → ℝ) (i j : Fin 4) :
    tetEdgeLenSq (c • L) i j = c ^ 2 * tetEdgeLenSq L i j := by
  by_cases h : i = j
  · subst h; simp
  · rw [tetEdgeLenSq_of_ne _ h, tetEdgeLenSq_of_ne _ h, Pi.smul_apply, smul_eq_mul, mul_pow]

/-- `tetCayleyMengerDet` is homogeneous of degree `6` under edge-length scaling. -/
theorem tetCayleyMengerDet_smul (c : ℝ) (L : TetEdge → ℝ) :
    tetCayleyMengerDet (c • L) = c ^ 6 * tetCayleyMengerDet L := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, zero_pow (by decide : 6 ≠ 0), zero_mul, tetCayleyMengerDet_def]
    refine Matrix.det_zero_of_row_eq (i := (0 : Fin 4).castSucc) (j := (1 : Fin 4).castSucc)
      (by decide) ?_
    ext m; refine Fin.lastCases ?_ (fun m' ↦ ?_) m
    · rw [show (Fin.last 4 : Fin 5) = 4 from rfl, tetCayleyMengerMatrix_castSucc_four,
        tetCayleyMengerMatrix_castSucc_four]
    · simp only [tetCayleyMengerMatrix_castSucc_castSucc, tetEdgeLenSq_def, Pi.zero_apply,
        zero_pow two_ne_zero, dite_eq_ite, ite_self]
  · let d : Fin 5 → ℝ := Fin.lastCases c⁻¹ (fun _ ↦ c)
    have hd4 : d 4 = c⁻¹ := Fin.lastCases_last
    have hd_cast (k : Fin 4) : d k.castSucc = c := Fin.lastCases_castSucc k
    have hmat : tetCayleyMengerMatrix (c • L) =
        Matrix.diagonal d * tetCayleyMengerMatrix L * Matrix.diagonal d := by
      ext a b; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b
      · simp [hd4]
      · simp [hd4, hd_cast, inv_mul_cancel₀ hc]
      · simp [hd4, hd_cast, mul_inv_cancel₀ hc]
      · simp only [hd_cast, tetCayleyMengerMatrix_castSucc_castSucc, tetEdgeLenSq_smul]; ring
    have hdet_d : (Matrix.diagonal d).det = c ^ 3 := by
      rw [Matrix.det_diagonal, Fin.prod_univ_five]
      have h0 : d 0 = c := hd_cast 0; have h1 : d 1 = c := hd_cast 1
      have h2 : d 2 = c := hd_cast 2; have h3 : d 3 = c := hd_cast 3
      rw [h0, h1, h2, h3, hd4]; field_simp
    rw [tetCayleyMengerDet_def, tetCayleyMengerDet_def, hmat, Matrix.det_mul, Matrix.det_mul,
      hdet_d]; ring

/-- `tetCayleyMengerFaceMinor` is homogeneous of degree `4` under scalar multiplication. -/
theorem tetCayleyMengerFaceMinor_smul (c : ℝ) (L : TetEdge → ℝ) (l : Fin 4) :
    tetCayleyMengerFaceMinor (c • L) l = c ^ 4 * tetCayleyMengerFaceMinor L l := by
  obtain ⟨a, b, d, hab, hbd, hda, hal, hbl, hdl⟩ := exists_compl_triple_fin4 l
  rw [tetCayleyMengerFaceMinor_eq_poly _ hab hbd hda hal hbl hdl,
    tetCayleyMengerFaceMinor_eq_poly _ hab hbd hda hal hbl hdl]
  simp only [tetEdgeLenSq_smul]; ring

/-- `tetCayleyMengerCofactor` is homogeneous of degree `4` under scalar multiplication. -/
theorem tetCayleyMengerCofactor_smul (c : ℝ) (L : TetEdge → ℝ) (k l : Fin 4) :
    tetCayleyMengerCofactor (c • L) k l = c ^ 4 * tetCayleyMengerCofactor L k l := by
  by_cases hkl : k = l
  · subst hkl; simp only [tetCayleyMengerCofactor_self, tetCayleyMengerFaceMinor_smul]
  · obtain ⟨i, j, hij, hik, hil, hjk, hjl⟩ := exists_compl_pair_fin4 hkl
    rw [tetCayleyMengerCofactor_eq_poly _ hij hik hil hjk hjl hkl,
      tetCayleyMengerCofactor_eq_poly _ hij hik hil hjk hjl hkl]
    simp only [tetEdgeLenSq_smul]; ring

/-- Positive rescaling preserves `IsEuclideanTetMetric`. -/
theorem isEuclideanTetMetric_smul {c : ℝ} (hc : 0 < c) {L : TetEdge → ℝ}
    (hL : IsEuclideanTetMetric L) : IsEuclideanTetMetric (c • L) := by
  refine ⟨fun e ↦ mul_pos hc (hL.1 e), fun k ↦ ?_, ?_⟩
  · rw [tetCayleyMengerFaceMinor_smul]; exact mul_neg_of_pos_of_neg (pow_pos hc 4) (hL.2.1 k)
  · rw [tetCayleyMengerDet_smul]; exact mul_pos (pow_pos hc 6) hL.2.2

/-- `tetVolume` is homogeneous of degree `3` under nonnegative scalar multiplication `0 ≤ c`
(in particular for `0 < c`). -/
theorem tetVolume_smul {c : ℝ} (hc : 0 ≤ c) (L : TetEdge → ℝ) :
    tetVolume (c • L) = c ^ 3 * tetVolume L := by
  rw [tetVolume_def, tetVolume_def, tetCayleyMengerDet_smul]
  have hsplit : c ^ 6 * tetCayleyMengerDet L / 288 =
      (c ^ 3) ^ 2 * (tetCayleyMengerDet L / 288) := by ring
  rw [hsplit, Real.sqrt_mul (sq_nonneg (c ^ 3)), Real.sqrt_sq (pow_nonneg hc 3)]

/-- `tetDihedralCosOpp` is invariant under nonzero rescaling `c ≠ 0` (in particular `0 < c`). -/
theorem tetDihedralCosOpp_smul {c : ℝ} (hc : c ≠ 0) (L : TetEdge → ℝ) (k l : Fin 4) :
    tetDihedralCosOpp (c • L) k l = tetDihedralCosOpp L k l := by
  rw [tetDihedralCosOpp_def, tetDihedralCosOpp_def, tetCayleyMengerCofactor_smul,
    tetCayleyMengerFaceMinor_smul, tetCayleyMengerFaceMinor_smul]
  have hc4_pos : 0 < c ^ 4 := by
    rw [show c ^ 4 = (c ^ 2) ^ 2 by ring]; exact sq_pos_of_pos (sq_pos_of_ne_zero hc)
  have hprod : (c ^ 4 * tetCayleyMengerFaceMinor L k) * (c ^ 4 * tetCayleyMengerFaceMinor L l) =
      (c ^ 4) ^ 2 * (tetCayleyMengerFaceMinor L k * tetCayleyMengerFaceMinor L l) := by ring
  rw [hprod, Real.sqrt_mul (sq_nonneg (c ^ 4)), Real.sqrt_sq hc4_pos.le,
    mul_div_mul_left _ _ hc4_pos.ne']

/-- `tetDihedralCos` is invariant under nonzero rescaling `c ≠ 0` (in particular `0 < c`). -/
theorem tetDihedralCos_smul {c : ℝ} (hc : c ≠ 0) (L : TetEdge → ℝ) (e : TetEdge) :
    tetDihedralCos (c • L) e = tetDihedralCos L e := tetDihedralCosOpp_smul hc L _ _

/-- `tetDihedralAngleOpp` is invariant under nonzero rescaling `c ≠ 0` (in particular `0 < c`). -/
theorem tetDihedralAngleOpp_smul {c : ℝ} (hc : c ≠ 0) (L : TetEdge → ℝ) (k l : Fin 4) :
    tetDihedralAngleOpp (c • L) k l = tetDihedralAngleOpp L k l := by
  rw [tetDihedralAngleOpp_def, tetDihedralAngleOpp_def, tetDihedralCosOpp_smul hc]

/-- `tetDihedralAngle` is invariant under nonzero rescaling `c ≠ 0` (in particular `0 < c`). -/
theorem tetDihedralAngle_smul {c : ℝ} (hc : c ≠ 0) (L : TetEdge → ℝ) (e : TetEdge) :
    tetDihedralAngle (c • L) e = tetDihedralAngle L e := by
  rw [tetDihedralAngle_def, tetDihedralAngle_def, tetDihedralCos_smul hc]

/-- Continuous linear Fréchet derivative of `fun L' ↦ tetEdgeLenSq L' i j` at `L`. -/
noncomputable def tetEdgeLenSqFDeriv (L : TetEdge → ℝ) (i j : Fin 4) :
    (TetEdge → ℝ) →L[ℝ] ℝ :=
  if h : i = j then 0
  else (2 * L (mkTetEdge i j h)) • ContinuousLinearMap.proj (mkTetEdge i j h)

/-- Definitional unfolding of `PaperLib.PiecewiseFlat.tetEdgeLenSqFDeriv`. -/
theorem tetEdgeLenSqFDeriv_def (L : TetEdge → ℝ) (i j : Fin 4) :
    tetEdgeLenSqFDeriv L i j =
      if h : i = j then 0
      else (2 * L (mkTetEdge i j h)) • ContinuousLinearMap.proj (mkTetEdge i j h) := by
  unfold tetEdgeLenSqFDeriv; rfl

@[simp, grind =]
theorem tetEdgeLenSqFDeriv_self (L : TetEdge → ℝ) (i : Fin 4) :
    tetEdgeLenSqFDeriv L i i = 0 := by
  simp [tetEdgeLenSqFDeriv]

@[grind =]
theorem tetEdgeLenSqFDeriv_of_ne (L : TetEdge → ℝ) {i j : Fin 4} (h : i ≠ j) :
    tetEdgeLenSqFDeriv L i j =
      (2 * L (mkTetEdge i j h)) • ContinuousLinearMap.proj (mkTetEdge i j h) := by
  simp [tetEdgeLenSqFDeriv, h]

@[simp, grind =]
theorem tetEdgeLenSqFDeriv_apply (L δ : TetEdge → ℝ) (i j : Fin 4) :
    tetEdgeLenSqFDeriv L i j δ =
      if h : i = j then 0 else 2 * L (mkTetEdge i j h) * δ (mkTetEdge i j h) := by
  by_cases h : i = j
  · subst h; simp
  · simp [tetEdgeLenSqFDeriv_of_ne L h, h]

/-- `fun L' ↦ tetEdgeLenSq L' i j` has Fréchet derivative `tetEdgeLenSqFDeriv L i j` at `L`. -/
theorem hasFDerivAt_tetEdgeLenSq (L : TetEdge → ℝ) (i j : Fin 4) :
    HasFDerivAt (fun L' ↦ tetEdgeLenSq L' i j) (tetEdgeLenSqFDeriv L i j) L := by
  by_cases h : i = j
  · subst h; simp only [tetEdgeLenSq_self, tetEdgeLenSqFDeriv_self]; exact hasFDerivAt_const 0 L
  · simp_rw [tetEdgeLenSq_of_ne _ h, tetEdgeLenSqFDeriv_of_ne L h]
    simpa using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TetEdge ↦ ℝ)
      (mkTetEdge i j h)).hasFDerivAt (x := L)).pow 2

/-- Explicit Fréchet derivative of `tetCayleyMengerFaceMinor` at `L` on face `(a, b, c)`. -/
theorem hasFDerivAt_tetCayleyMengerFaceMinor (L : TetEdge → ℝ) {a b c l : Fin 4}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hal : a ≠ l) (hbl : b ≠ l) (hcl : c ≠ l) :
    HasFDerivAt (fun L' ↦ tetCayleyMengerFaceMinor L' l)
      ((4 * tetEdgeLenSq L a b) • tetEdgeLenSqFDeriv L a b +
        (4 * tetEdgeLenSq L b c) • tetEdgeLenSqFDeriv L b c +
        (4 * tetEdgeLenSq L c a) • tetEdgeLenSqFDeriv L c a -
        (2 * (tetEdgeLenSq L a b + tetEdgeLenSq L b c + tetEdgeLenSq L c a)) •
          (tetEdgeLenSqFDeriv L a b + tetEdgeLenSqFDeriv L b c + tetEdgeLenSqFDeriv L c a)) L := by
  have hfun : (fun L' ↦ tetCayleyMengerFaceMinor L' l) = fun L' ↦
      2 * (tetEdgeLenSq L' a b ^ 2 + tetEdgeLenSq L' b c ^ 2 + tetEdgeLenSq L' c a ^ 2) -
        (tetEdgeLenSq L' a b + tetEdgeLenSq L' b c + tetEdgeLenSq L' c a) ^ 2 := by
    ext L'; exact tetCayleyMengerFaceMinor_eq_poly L' hab hbc hca hal hbl hcl
  rw [hfun]
  have hab' := hasFDerivAt_tetEdgeLenSq L a b; have hbc' := hasFDerivAt_tetEdgeLenSq L b c
  have hca' := hasFDerivAt_tetEdgeLenSq L c a
  refine ((((hab'.pow 2).add (hbc'.pow 2)).add (hca'.pow 2)).const_mul 2 |>.sub
    ((hab'.add hbc').add hca' |>.pow 2)).congr_fderiv ?_
  ext δ; simp only [sub_apply, add_apply, smul_apply, Pi.add_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]; ring

/-- Explicit Fréchet derivative formula for `tetCayleyMengerCofactor` at `L`. -/
theorem hasFDerivAt_tetCayleyMengerCofactor (L : TetEdge → ℝ) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    HasFDerivAt (fun L' ↦ tetCayleyMengerCofactor L' k l)
      ((2 * (tetEdgeLenSq L i k + tetEdgeLenSq L i l - tetEdgeLenSq L k l)) •
          tetEdgeLenSqFDeriv L i j +
        (2 * tetEdgeLenSq L i j) •
          (tetEdgeLenSqFDeriv L i k + tetEdgeLenSqFDeriv L i l - tetEdgeLenSqFDeriv L k l) -
        (tetEdgeLenSq L i j + tetEdgeLenSq L i l - tetEdgeLenSq L j l) •
          (tetEdgeLenSqFDeriv L i j + tetEdgeLenSqFDeriv L i k - tetEdgeLenSqFDeriv L j k) -
        (tetEdgeLenSq L i j + tetEdgeLenSq L i k - tetEdgeLenSq L j k) •
          (tetEdgeLenSqFDeriv L i j + tetEdgeLenSqFDeriv L i l - tetEdgeLenSqFDeriv L j l)) L := by
  have hfun : (fun L' ↦ tetCayleyMengerCofactor L' k l) = fun L' ↦
      2 * tetEdgeLenSq L' i j * (tetEdgeLenSq L' i k + tetEdgeLenSq L' i l - tetEdgeLenSq L' k l) -
        (tetEdgeLenSq L' i j + tetEdgeLenSq L' i k - tetEdgeLenSq L' j k) *
          (tetEdgeLenSq L' i j + tetEdgeLenSq L' i l - tetEdgeLenSq L' j l) := by
    ext L'; exact tetCayleyMengerCofactor_eq_poly L' hij hik hil hjk hjl hkl
  rw [hfun]
  have hij' := hasFDerivAt_tetEdgeLenSq L i j; have hik' := hasFDerivAt_tetEdgeLenSq L i k
  have hil' := hasFDerivAt_tetEdgeLenSq L i l; have hjk' := hasFDerivAt_tetEdgeLenSq L j k
  have hjl' := hasFDerivAt_tetEdgeLenSq L j l; have hkl' := hasFDerivAt_tetEdgeLenSq L k l
  refine (((hij'.const_mul 2).mul ((hik'.add hil').sub hkl')).sub
    (((hij'.add hik').sub hjk').mul ((hij'.add hil').sub hjl'))).congr_fderiv ?_
  ext δ; simp only [sub_apply, add_apply, smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring

private lemma contDiff_tetEdgeLenSq {n : WithTop ℕ∞} (i j : Fin 4) :
    ContDiff ℝ n (fun L : TetEdge → ℝ ↦ tetEdgeLenSq L i j) := by
  by_cases h : i = j
  · subst h; simpa only [tetEdgeLenSq_self] using contDiff_const
  · simp_rw [tetEdgeLenSq_of_ne _ h]
    exact (contDiff_apply ℝ (fun _ : TetEdge ↦ ℝ) (mkTetEdge i j h)).pow 2

private lemma contDiff_tetCayleyMengerFaceMinor {n : WithTop ℕ∞} (l : Fin 4) :
    ContDiff ℝ n (fun L' ↦ tetCayleyMengerFaceMinor L' l) := by
  obtain ⟨a, b, c, hab, hbc, hca, hal, hbl, hcl⟩ := exists_compl_triple_fin4 l
  have hfun : (fun L' ↦ tetCayleyMengerFaceMinor L' l) = fun L' ↦
      2 * (tetEdgeLenSq L' a b ^ 2 + tetEdgeLenSq L' b c ^ 2 + tetEdgeLenSq L' c a ^ 2) -
        (tetEdgeLenSq L' a b + tetEdgeLenSq L' b c + tetEdgeLenSq L' c a) ^ 2 := by
    ext L'; exact tetCayleyMengerFaceMinor_eq_poly L' hab hbc hca hal hbl hcl
  rw [hfun]
  exact (contDiff_const.mul (((contDiff_tetEdgeLenSq a b).pow 2).add
    ((contDiff_tetEdgeLenSq b c).pow 2) |>.add ((contDiff_tetEdgeLenSq c a).pow 2))).sub
    (((contDiff_tetEdgeLenSq a b).add (contDiff_tetEdgeLenSq b c) |>.add
      (contDiff_tetEdgeLenSq c a)).pow 2)

private lemma contDiff_tetCayleyMengerCofactor {n : WithTop ℕ∞} (k l : Fin 4) :
    ContDiff ℝ n (fun L' ↦ tetCayleyMengerCofactor L' k l) := by
  by_cases hkl : k = l
  · subst hkl; simp_rw [tetCayleyMengerCofactor_self]; exact contDiff_tetCayleyMengerFaceMinor k
  · obtain ⟨i, j, hij, hik, hil, hjk, hjl⟩ := exists_compl_pair_fin4 hkl
    have hfun : (fun L' ↦ tetCayleyMengerCofactor L' k l) = fun L' ↦
        2 * tetEdgeLenSq L' i j *
            (tetEdgeLenSq L' i k + tetEdgeLenSq L' i l - tetEdgeLenSq L' k l) -
          (tetEdgeLenSq L' i j + tetEdgeLenSq L' i k - tetEdgeLenSq L' j k) *
            (tetEdgeLenSq L' i j + tetEdgeLenSq L' i l - tetEdgeLenSq L' j l) := by
      ext L'; exact tetCayleyMengerCofactor_eq_poly L' hij hik hil hjk hjl hkl
    rw [hfun]
    exact ((contDiff_const.mul (contDiff_tetEdgeLenSq i j)).mul
      (((contDiff_tetEdgeLenSq i k).add (contDiff_tetEdgeLenSq i l)).sub
        (contDiff_tetEdgeLenSq k l))).sub
      ((((contDiff_tetEdgeLenSq i j).add (contDiff_tetEdgeLenSq i k)).sub
        (contDiff_tetEdgeLenSq j k)).mul
        (((contDiff_tetEdgeLenSq i j).add (contDiff_tetEdgeLenSq i l)).sub
          (contDiff_tetEdgeLenSq j l)))

/-- `fun L' ↦ tetCayleyMengerFaceMinor L' l` is differentiable everywhere on `TetEdge → ℝ`. -/
theorem differentiable_tetCayleyMengerFaceMinor (l : Fin 4) :
    Differentiable ℝ (fun L' ↦ tetCayleyMengerFaceMinor L' l) :=
  (contDiff_tetCayleyMengerFaceMinor (n := 1) l).differentiable one_ne_zero

/-- `fun L' ↦ tetCayleyMengerCofactor L' k l` is differentiable everywhere on `TetEdge → ℝ`. -/
theorem differentiable_tetCayleyMengerCofactor (k l : Fin 4) :
    Differentiable ℝ (fun L' ↦ tetCayleyMengerCofactor L' k l) :=
  (contDiff_tetCayleyMengerCofactor (n := 1) k l).differentiable one_ne_zero

/-- `tetVolume` is `C^n` (in particular `C^∞`) at every `L` satisfying `IsEuclideanTetMetric L`. -/
theorem contDiffAt_tetVolume {n : WithTop ℕ∞} {L : TetEdge → ℝ} (hL : IsEuclideanTetMetric L) :
    ContDiffAt ℝ n tetVolume L := by
  let e01 : TetEdge := mkTetEdge 0 1 (by decide)
  have hev : (fun L' ↦ (tetCayleyMengerFaceMinor L' 3 * tetCayleyMengerFaceMinor L' 2 -
        tetCayleyMengerCofactor L' 2 3 ^ 2) / (576 * (L' e01) ^ 2)) =ᶠ[nhds L]
      fun L' ↦ tetCayleyMengerDet L' / 288 := by
    filter_upwards [(isOpen_ne.preimage (continuous_apply e01)).mem_nhds (hL.1 e01).ne']
      with L' hL'
    have hjac := tetCayleyMengerFaceMinor_mul_eq_cofactor_sq_add L' (i := 0) (j := 1) (k := 2)
      (l := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change tetCayleyMengerFaceMinor L' 3 * tetCayleyMengerFaceMinor L' 2 =
      tetCayleyMengerCofactor L' 2 3 ^ 2 + 2 * (L' e01) ^ 2 * tetCayleyMengerDet L' at hjac
    exact (div_eq_div_iff (by positivity [pow_ne_zero 2 hL']) (by norm_num)).mpr (by linarith)
  have hdet_cd : ContDiffAt ℝ n (fun L' ↦ tetCayleyMengerDet L' / 288) L :=
    ((((contDiff_tetCayleyMengerFaceMinor 3).mul
      (contDiff_tetCayleyMengerFaceMinor 2)).sub
        ((contDiff_tetCayleyMengerCofactor 2 3).pow 2)).contDiffAt.div
      ((contDiff_const.mul ((contDiff_apply ℝ (fun _ : TetEdge ↦ ℝ) e01).pow 2)).contDiffAt)
      (by positivity [hL.1 e01])).congr_of_eventuallyEq hev.symm
  exact hdet_cd.sqrt (div_pos hL.2.2 (by norm_num)).ne'

/-- `fun L' ↦ tetDihedralAngle L' e` is `C^n` (in particular `C^∞`) at every `L` satisfying
`IsEuclideanTetMetric L`. -/
theorem contDiffAt_tetDihedralAngle {n : WithTop ℕ∞} {L : TetEdge → ℝ}
    (hL : IsEuclideanTetMetric L) (e : TetEdge) :
    ContDiffAt ℝ n (fun L' ↦ tetDihedralAngle L' e) L := by
  let k := (tetOppositePair e).1; let l := (tetOppositePair e).2
  have hQ_pos : 0 < tetCayleyMengerFaceMinor L k * tetCayleyMengerFaceMinor L l :=
    mul_pos_of_neg_of_neg (hL.2.1 k) (hL.2.1 l)
  have hcos_cd : ContDiffAt ℝ n (fun L' ↦ tetDihedralCos L' e) L :=
    (contDiff_tetCayleyMengerCofactor k l).contDiffAt.div
      (((contDiff_tetCayleyMengerFaceMinor k).mul
        (contDiff_tetCayleyMengerFaceMinor l)).contDiffAt.sqrt hQ_pos.ne')
      (Real.sqrt_pos.mpr hQ_pos).ne'
  exact (Real.contDiffAt_arccos (neg_one_lt_tetDihedralCos hL e).ne'
    (tetDihedralCos_lt_one hL e).ne).comp L hcos_cd

/-- **Exact Fréchet derivative of `tetDihedralAngleOpp`.** For a Euclidean tetrahedron metric `L`
and pairwise distinct vertices `i, j, k, l : Fin 4`, with `C'` the Fréchet derivative of
`tetCayleyMengerCofactor · k l` at `L` and `Q'` the Fréchet derivative of
`tetCayleyMengerFaceMinor · k * tetCayleyMengerFaceMinor · l` at `L`, the Fréchet derivative of
`tetDihedralAngleOpp · k l` at `L` is `(48 L_{ij} V Q)⁻¹ • (C • Q' - (2 Q) • C')`. -/
theorem hasFDerivAt_tetDihedralAngleOpp {L : TetEdge → ℝ} (hL : IsEuclideanTetMetric L)
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    let C' : (TetEdge → ℝ) →L[ℝ] ℝ :=
      fderiv ℝ (fun L' ↦ tetCayleyMengerCofactor L' k l) L
    let Q' : (TetEdge → ℝ) →L[ℝ] ℝ :=
      fderiv ℝ (fun L' ↦ tetCayleyMengerFaceMinor L' k * tetCayleyMengerFaceMinor L' l) L
    HasFDerivAt (fun L' ↦ tetDihedralAngleOpp L' k l)
      (((48 * L (mkTetEdge i j hij) * tetVolume L *
          (tetCayleyMengerFaceMinor L k * tetCayleyMengerFaceMinor L l))⁻¹) •
        (tetCayleyMengerCofactor L k l • Q' -
          (2 * (tetCayleyMengerFaceMinor L k * tetCayleyMengerFaceMinor L l)) • C')) L := by
  dsimp only
  let C : (TetEdge → ℝ) → ℝ := fun L' ↦ tetCayleyMengerCofactor L' k l
  let Q : (TetEdge → ℝ) → ℝ :=
    fun L' ↦ tetCayleyMengerFaceMinor L' k * tetCayleyMengerFaceMinor L' l
  have hC : HasFDerivAt C _ L := (differentiable_tetCayleyMengerCofactor k l L).hasFDerivAt
  have hQ : HasFDerivAt Q _ L :=
    ((differentiable_tetCayleyMengerFaceMinor k L).mul
      (differentiable_tetCayleyMengerFaceMinor l L)).hasFDerivAt
  have hQL_pos : 0 < Q L := mul_pos_of_neg_of_neg (hL.2.1 k) (hL.2.1 l)
  have hQ_inv : HasFDerivAt (fun L' ↦ (Real.sqrt (Q L'))⁻¹)
      ((-(Real.sqrt (Q L) ^ 2)⁻¹) • ((1 / (2 * Real.sqrt (Q L))) • fderiv ℝ Q L)) L :=
    (hasDerivAt_inv (Real.sqrt_pos.mpr hQL_pos).ne').comp_hasFDerivAt L
      ((Real.hasDerivAt_sqrt hQL_pos.ne').comp_hasFDerivAt L hQ)
  have hcos : HasFDerivAt (fun L' ↦ tetDihedralCosOpp L' k l)
      (C L • ((-(Real.sqrt (Q L) ^ 2)⁻¹) • ((1 / (2 * Real.sqrt (Q L))) • fderiv ℝ Q L)) +
        (Real.sqrt (Q L))⁻¹ • fderiv ℝ C L) L := by
    rw [show (fun L' ↦ tetDihedralCosOpp L' k l) = fun L' ↦ C L' * (Real.sqrt (Q L'))⁻¹ from
      funext fun _ ↦ div_eq_mul_inv _ _]
    exact hC.mul hQ_inv
  have habs := abs_tetDihedralCosOpp_lt_one hL hkl
  have harc :=
    (Real.hasDerivAt_arccos (abs_lt.mp habs).1.ne' (abs_lt.mp habs).2.ne).comp_hasFDerivAt L hcos
  have hsin : Real.sqrt (1 - tetDihedralCosOpp L k l ^ 2) =
      24 * L (mkTetEdge i j hij) * tetVolume L / Real.sqrt (Q L) := by
    rw [← Real.sin_arccos, ← tetDihedralAngleOpp_def]
    exact sin_tetDihedralAngleOpp hL hij hik hil hjk hjl hkl
  have hedge_ne : L (mkTetEdge i j hij) ≠ 0 := (hL.1 _).ne'; have hvol_ne := hL.tetVolume_pos.ne'
  refine harc.congr_fderiv ?_
  ext δ; simp only [smul_apply, add_apply, sub_apply, smul_eq_mul]
  rw [hsin, Real.sq_sqrt hQL_pos.le]
  change -(1 / (24 * L (mkTetEdge i j hij) * tetVolume L / Real.sqrt (Q L))) *
      (C L * (-(Q L)⁻¹ * (1 / (2 * Real.sqrt (Q L)) * (fderiv ℝ Q L) δ)) +
        (Real.sqrt (Q L))⁻¹ * (fderiv ℝ C L) δ) =
    (48 * L (mkTetEdge i j hij) * tetVolume L * Q L)⁻¹ *
      (C L * (fderiv ℝ Q L) δ - 2 * Q L * (fderiv ℝ C L) δ)
  field_simp; ring

/-- **Exact Fréchet derivative of `tetDihedralAngle`.** For a Euclidean tetrahedron metric `L` and
pairwise distinct vertices `i, j, k, l : Fin 4`, the Fréchet derivative of
`fun L' ↦ tetDihedralAngle L' (mkTetEdge i j hij)` at `L` is
`(48 L_{ij} V (D_k D_l))⁻¹ • (D_{kl} • Q' - (2 D_k D_l) • C')`. -/
theorem hasFDerivAt_tetDihedralAngle {L : TetEdge → ℝ} (hL : IsEuclideanTetMetric L)
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    let C' : (TetEdge → ℝ) →L[ℝ] ℝ :=
      fderiv ℝ (fun L' ↦ tetCayleyMengerCofactor L' k l) L
    let Q' : (TetEdge → ℝ) →L[ℝ] ℝ :=
      fderiv ℝ (fun L' ↦ tetCayleyMengerFaceMinor L' k * tetCayleyMengerFaceMinor L' l) L
    HasFDerivAt (fun L' ↦ tetDihedralAngle L' (mkTetEdge i j hij))
      (((48 * L (mkTetEdge i j hij) * tetVolume L *
          (tetCayleyMengerFaceMinor L k * tetCayleyMengerFaceMinor L l))⁻¹) •
        (tetCayleyMengerCofactor L k l • Q' -
          (2 * (tetCayleyMengerFaceMinor L k * tetCayleyMengerFaceMinor L l)) • C')) L := by
  have hfun : (fun L' ↦ tetDihedralAngle L' (mkTetEdge i j hij)) =
      fun L' ↦ tetDihedralAngleOpp L' k l := by
    ext L'; exact tetDihedralAngle_mkTetEdge L' hij hik hil hjk hjl hkl
  rw [hfun]; exact hasFDerivAt_tetDihedralAngleOpp hL hij hik hil hjk hjl hkl

/-- Directional polynomial evaluation of `fderiv` of `tetCayleyMengerFaceMinor`. -/
theorem fderiv_tetCayleyMengerFaceMinor_apply (L δ : TetEdge → ℝ) {a b c l : Fin 4}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hal : a ≠ l) (hbl : b ≠ l) (hcl : c ≠ l) :
    fderiv ℝ (fun L' ↦ tetCayleyMengerFaceMinor L' l) L δ =
      4 * tetEdgeLenSq L a b * tetEdgeLenSqFDeriv L a b δ +
        4 * tetEdgeLenSq L b c * tetEdgeLenSqFDeriv L b c δ +
        4 * tetEdgeLenSq L c a * tetEdgeLenSqFDeriv L c a δ -
        2 * (tetEdgeLenSq L a b + tetEdgeLenSq L b c + tetEdgeLenSq L c a) *
          (tetEdgeLenSqFDeriv L a b δ + tetEdgeLenSqFDeriv L b c δ +
            tetEdgeLenSqFDeriv L c a δ) := by
  rw [(hasFDerivAt_tetCayleyMengerFaceMinor L hab hbc hca hal hbl hcl).fderiv]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]

/-- Directional polynomial evaluation of `fderiv` of `tetCayleyMengerCofactor`. -/
theorem fderiv_tetCayleyMengerCofactor_apply (L δ : TetEdge → ℝ) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    fderiv ℝ (fun L' ↦ tetCayleyMengerCofactor L' k l) L δ =
      2 * (tetEdgeLenSq L i k + tetEdgeLenSq L i l - tetEdgeLenSq L k l) *
          tetEdgeLenSqFDeriv L i j δ +
        2 * tetEdgeLenSq L i j *
          (tetEdgeLenSqFDeriv L i k δ + tetEdgeLenSqFDeriv L i l δ -
            tetEdgeLenSqFDeriv L k l δ) -
        (tetEdgeLenSq L i j + tetEdgeLenSq L i l - tetEdgeLenSq L j l) *
          (tetEdgeLenSqFDeriv L i j δ + tetEdgeLenSqFDeriv L i k δ -
            tetEdgeLenSqFDeriv L j k δ) -
        (tetEdgeLenSq L i j + tetEdgeLenSq L i k - tetEdgeLenSq L j k) *
          (tetEdgeLenSqFDeriv L i j δ + tetEdgeLenSqFDeriv L i l δ -
            tetEdgeLenSqFDeriv L j l δ) := by
  rw [(hasFDerivAt_tetCayleyMengerCofactor L hij hik hil hjk hjl hkl).fderiv]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]

/-- Directional evaluation formula for
`fderiv ℝ (fun L' ↦ tetDihedralAngle L' (mkTetEdge i j hij)) L δ` (applicable in particular to
coordinate perturbations `δ = Pi.single e' 1`), expanding the product rule on `D_k * D_l` so that
rewriting with `fderiv_tetCayleyMengerFaceMinor_apply` and `fderiv_tetCayleyMengerCofactor_apply`
reduces concrete edge-length evaluations to pure `norm_num` / `ring`. -/
theorem fderiv_tetDihedralAngle_apply {L : TetEdge → ℝ} (hL : IsEuclideanTetMetric L)
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (δ : TetEdge → ℝ) :
    fderiv ℝ (fun L' ↦ tetDihedralAngle L' (mkTetEdge i j hij)) L δ =
      (tetCayleyMengerCofactor L k l *
          (fderiv ℝ (fun L' ↦ tetCayleyMengerFaceMinor L' k) L δ *
              tetCayleyMengerFaceMinor L l +
            tetCayleyMengerFaceMinor L k *
              fderiv ℝ (fun L' ↦ tetCayleyMengerFaceMinor L' l) L δ) -
        2 * (tetCayleyMengerFaceMinor L k * tetCayleyMengerFaceMinor L l) *
          fderiv ℝ (fun L' ↦ tetCayleyMengerCofactor L' k l) L δ) /
      (48 * L (mkTetEdge i j hij) * tetVolume L *
        (tetCayleyMengerFaceMinor L k * tetCayleyMengerFaceMinor L l)) := by
  have hd := (hasFDerivAt_tetDihedralAngle hL hij hik hil hjk hjl hkl).fderiv
  have hQ :
      HasFDerivAt (fun L' ↦ tetCayleyMengerFaceMinor L' k * tetCayleyMengerFaceMinor L' l)
        (tetCayleyMengerFaceMinor L k • fderiv ℝ (fun L' ↦ tetCayleyMengerFaceMinor L' l) L +
          tetCayleyMengerFaceMinor L l • fderiv ℝ (fun L' ↦ tetCayleyMengerFaceMinor L' k) L) L :=
    ((differentiable_tetCayleyMengerFaceMinor k L).hasFDerivAt).mul
      ((differentiable_tetCayleyMengerFaceMinor l L).hasFDerivAt)
  rw [hd, hQ.fderiv]
  simp only [smul_apply, sub_apply, add_apply, smul_eq_mul, div_eq_inv_mul]
  ring

/-- **3-dimensional Euclidean Schläfli differential identity.** For every Euclidean tetrahedron
metric `L` (`IsEuclideanTetMetric L`) and every tangent edge-length perturbation
`δ : TetEdge → ℝ`,
`∑ e : TetEdge, L e * fderiv ℝ (fun L' ↦ tetDihedralAngle L' e) L δ = 0`. -/
theorem sum_mul_fderiv_tetDihedralAngle_eq_zero {L : TetEdge → ℝ} (hL : IsEuclideanTetMetric L)
    (δ : TetEdge → ℝ) :
    ∑ e : TetEdge, L e * fderiv ℝ (fun L' ↦ tetDihedralAngle L' e) L δ = 0 := by
  let D : Fin 4 → ℝ := fun k ↦ tetCayleyMengerFaceMinor L k
  let C : Fin 4 → Fin 4 → ℝ := fun k l ↦ tetCayleyMengerCofactor L k l
  let dC : Fin 4 → Fin 4 → ℝ := fun k l ↦ fderiv ℝ (fun L' ↦ tetCayleyMengerCofactor L' k l) L δ
  have hdC_self (k) : fderiv ℝ (fun L' ↦ tetCayleyMengerFaceMinor L' k) L δ = dC k k := by
    simp_rw [dC, tetCayleyMengerCofactor_self]
  have hdC_comm (k l) : dC k l = dC l k := by simp_rw [dC, tetCayleyMengerCofactor_comm _ k l]
  have hterm {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
      (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
      L (mkTetEdge i j hij) * fderiv ℝ (fun L' ↦ tetDihedralAngle L' (mkTetEdge i j hij)) L δ =
        (48 * tetVolume L)⁻¹ * (C k l / D k * dC k k + C k l / D l * dC l l - 2 * dC k l) := by
    rw [fderiv_tetDihedralAngle_apply hL hij hik hil hjk hjl hkl δ, hdC_self, hdC_self]
    have h1 : L (mkTetEdge i j hij) ≠ 0 := (hL.1 _).ne'
    have h2 : tetVolume L ≠ 0 := hL.tetVolume_pos.ne'
    have h3 : D k ≠ 0 := (hL.2.1 k).ne; have h4 : D l ≠ 0 := (hL.2.1 l).ne
    change L (mkTetEdge i j hij) *
        ((C k l * (dC k k * D l + D k * dC l l) - 2 * (D k * D l) * dC k l) /
          (48 * L (mkTetEdge i j hij) * tetVolume L * (D k * D l))) =
      (48 * tetVolume L)⁻¹ * (C k l / D k * dC k k + C k l / D l * dC l l - 2 * dC k l)
    field_simp
  have hrow (k : Fin 4) : C k 0 + C k 1 + C k 2 + C k 3 = 0 := by
    simpa [C, Fin.sum_univ_four, add_assoc] using sum_tetCayleyMengerCofactor_eq_zero L k
  have hdrow (k : Fin 4) : dC k 0 + dC k 1 + dC k 2 + dC k 3 = 0 := by
    have hd (l : Fin 4) := (differentiable_tetCayleyMengerCofactor k l L).hasFDerivAt
    have hsum := (((hd 0).add (hd 1)).add (hd 2)).add (hd 3)
    have hzero : (((fun L' ↦ tetCayleyMengerCofactor L' k 0) +
        fun L' ↦ tetCayleyMengerCofactor L' k 1) + fun L' ↦ tetCayleyMengerCofactor L' k 2) +
        (fun L' ↦ tetCayleyMengerCofactor L' k 3) = fun _ ↦ (0 : ℝ) := by
      ext L'; simpa [Pi.add_apply, Fin.sum_univ_four, add_assoc] using
        sum_tetCayleyMengerCofactor_eq_zero L' k
    rw [hzero] at hsum
    simpa only [add_apply, zero_apply, dC, add_assoc] using
      congrArg (fun T : (TetEdge → ℝ) →L[ℝ] ℝ ↦ T δ) (hsum.unique (hasFDerivAt_const (0 : ℝ) L))
  have hCs (k l) : C k l = C l k := tetCayleyMengerCofactor_comm L k l
  have hCd (k) : C k k = D k := tetCayleyMengerCofactor_self L k
  have hC0 : C 0 1 + C 0 2 + C 0 3 = -D 0 := by linarith [hrow 0, hCd 0]
  have hC1 : C 0 1 + C 1 2 + C 1 3 = -D 1 := by linarith [hrow 1, hCd 1, hCs 1 0]
  have hC2 : C 0 2 + C 1 2 + C 2 3 = -D 2 := by linarith [hrow 2, hCd 2, hCs 2 0, hCs 2 1]
  have hC3 : C 0 3 + C 1 3 + C 2 3 = -D 3 := by
    linarith [hrow 3, hCd 3, hCs 3 0, hCs 3 1, hCs 3 2]
  have hdsum : dC 0 0 + dC 1 1 + dC 2 2 + dC 3 3 +
      2 * (dC 0 1 + dC 0 2 + dC 0 3 + dC 1 2 + dC 1 3 + dC 2 3) = 0 := by
    linarith [hdrow 0, hdrow 1, hdrow 2, hdrow 3, hdC_comm 1 0, hdC_comm 2 0, hdC_comm 2 1,
      hdC_comm 3 0, hdC_comm 3 1, hdC_comm 3 2]
  rw [sum_tetEdge,
    hterm (k := 2) (l := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hterm (k := 1) (l := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hterm (k := 1) (l := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hterm (k := 0) (l := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hterm (k := 0) (l := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hterm (k := 0) (l := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [← mul_add]
  refine mul_eq_zero_of_right _ ?_
  have hinner :
      (C 2 3 / D 2 * dC 2 2 + C 2 3 / D 3 * dC 3 3 - 2 * dC 2 3) +
        ((C 1 3 / D 1 * dC 1 1 + C 1 3 / D 3 * dC 3 3 - 2 * dC 1 3) +
          ((C 1 2 / D 1 * dC 1 1 + C 1 2 / D 2 * dC 2 2 - 2 * dC 1 2) +
            ((C 0 3 / D 0 * dC 0 0 + C 0 3 / D 3 * dC 3 3 - 2 * dC 0 3) +
              ((C 0 2 / D 0 * dC 0 0 + C 0 2 / D 2 * dC 2 2 - 2 * dC 0 2) +
                (C 0 1 / D 0 * dC 0 0 + C 0 1 / D 1 * dC 1 1 - 2 * dC 0 1))))) =
      ((C 0 1 + C 0 2 + C 0 3) / D 0) * dC 0 0 + ((C 0 1 + C 1 2 + C 1 3) / D 1) * dC 1 1 +
        ((C 0 2 + C 1 2 + C 2 3) / D 2) * dC 2 2 + ((C 0 3 + C 1 3 + C 2 3) / D 3) * dC 3 3 -
        2 * (dC 0 1 + dC 0 2 + dC 0 3 + dC 1 2 + dC 1 3 + dC 2 3) := by ring
  rw [add_assoc, add_assoc, add_assoc, add_assoc, hinner, hC0, hC1, hC2, hC3,
    neg_div_self (hL.2.1 0).ne, neg_div_self (hL.2.1 1).ne,
    neg_div_self (hL.2.1 2).ne, neg_div_self (hL.2.1 3).ne]
  linarith [hdsum]

end ScalingDerivativeSchlafli

/-! ### 5. Positive and negative benchmark witnesses -/

section BenchmarkWitnesses

/-- The unit regular Euclidean tetrahedron metric assigning edge length `1` to all `6` edges. -/
def regularTetMetric : TetEdge → ℝ := fun _ ↦ 1

@[grind =]
theorem regularTetMetric_apply (e : TetEdge) : regularTetMetric e = 1 := by
  unfold regularTetMetric; rfl

/-- Every face minor of `regularTetMetric` equals `-3`. -/
theorem tetCayleyMengerFaceMinor_regularTetMetric (k : Fin 4) :
    tetCayleyMengerFaceMinor regularTetMetric k = -3 := by
  obtain ⟨a, b, c, hab, hbc, hca, hal, hbl, hcl⟩ := exists_compl_triple_fin4 k
  rw [tetCayleyMengerFaceMinor_eq_poly regularTetMetric hab hbc hca hal hbl hcl,
    tetEdgeLenSq_of_ne _ hab, tetEdgeLenSq_of_ne _ hbc, tetEdgeLenSq_of_ne _ hca]
  norm_num [regularTetMetric_apply]

/-- Every off-diagonal cofactor of `regularTetMetric` equals `1`. -/
theorem tetCayleyMengerCofactor_regularTetMetric {k l : Fin 4} (hkl : k ≠ l) :
    tetCayleyMengerCofactor regularTetMetric k l = 1 := by
  obtain ⟨i, j, hij, hik, hil, hjk, hjl⟩ := exists_compl_pair_fin4 hkl
  rw [tetCayleyMengerCofactor_eq_poly regularTetMetric hij hik hil hjk hjl hkl,
    tetEdgeLenSq_of_ne _ hij, tetEdgeLenSq_of_ne _ hik, tetEdgeLenSq_of_ne _ hil,
    tetEdgeLenSq_of_ne _ hjk, tetEdgeLenSq_of_ne _ hjl, tetEdgeLenSq_of_ne _ hkl]
  norm_num [regularTetMetric_apply]

/-- The Cayley–Menger determinant of `regularTetMetric` equals `4`. -/
theorem tetCayleyMengerDet_regularTetMetric : tetCayleyMengerDet regularTetMetric = 4 := by
  have hjac := tetCayleyMengerFaceMinor_mul_eq_cofactor_sq_add regularTetMetric
    (i := 0) (j := 1) (k := 2) (l := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [tetCayleyMengerFaceMinor_regularTetMetric, tetCayleyMengerFaceMinor_regularTetMetric,
    tetCayleyMengerCofactor_regularTetMetric (by decide), regularTetMetric_apply] at hjac; linarith

/-- Positive benchmark witness: `regularTetMetric` belongs to `IsEuclideanTetMetric`. -/
theorem isEuclideanTetMetric_regularTetMetric : IsEuclideanTetMetric regularTetMetric := by
  refine ⟨fun _ ↦ zero_lt_one, fun k ↦ ?_, ?_⟩
  · rw [tetCayleyMengerFaceMinor_regularTetMetric]; norm_num
  · rw [tetCayleyMengerDet_regularTetMetric]; norm_num

/-- The unit regular tetrahedron metric has volume `√2 / 12`. -/
theorem tetVolume_regularTetMetric : tetVolume regularTetMetric = Real.sqrt 2 / 12 := by
  rw [tetVolume_def, tetCayleyMengerDet_regularTetMetric]
  rw [show (4 : ℝ) / 288 = (1 / 12 : ℝ) ^ 2 * 2 by norm_num,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring

/-- Every edge dihedral cosine of `regularTetMetric` equals `1 / 3`. -/
theorem tetDihedralCos_regularTetMetric (e : TetEdge) :
    tetDihedralCos regularTetMetric e = 1 / 3 := by
  rw [tetDihedralCos_def, tetDihedralCosOpp_def,
    tetCayleyMengerCofactor_regularTetMetric (tetOppositePair_fst_ne_snd e),
    tetCayleyMengerFaceMinor_regularTetMetric, tetCayleyMengerFaceMinor_regularTetMetric,
    show (-3 : ℝ) * (-3) = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]

/-- Degenerate planar benchmark metric corresponding to the four vertices `(0, 0)`, `(3, 0)`,
`(3, 4)`, `(0, 4)` of a planar `3 × 4` rectangle: opposite edges `(0, 1), (2, 3)` have length `3`,
opposite edges `(1, 2), (0, 3)` have length `4`, and diagonals `(0, 2), (1, 3)` have length `5`. -/
def degenerateFlatTetMetric : TetEdge → ℝ := fun e ↦
  if e.1 = s(0, 1) ∨ e.1 = s(2, 3) then 3 else if e.1 = s(1, 2) ∨ e.1 = s(0, 3) then 4 else 5

/-- All six edge lengths of `degenerateFlatTetMetric` are strictly positive. -/
theorem degenerateFlatTetMetric_pos (e : TetEdge) : 0 < degenerateFlatTetMetric e := by
  unfold degenerateFlatTetMetric; split_ifs <;> norm_num

private lemma dflat_sq (i j : Fin 4) (h : i ≠ j) :
    tetEdgeLenSq degenerateFlatTetMetric i j =
      if s(i, j) = s(0, 1) ∨ s(i, j) = s(2, 3) then 9
      else if s(i, j) = s(1, 2) ∨ s(i, j) = s(0, 3) then 16 else 25 := by
  rw [tetEdgeLenSq_of_ne _ h]; unfold degenerateFlatTetMetric
  fin_cases i <;> fin_cases j <;> simp_all [mkTetEdge] <;> norm_num

/-- Every triangular face of `degenerateFlatTetMetric` is a nondegenerate `3-4-5` right triangle
with face minor `-576 < 0`. -/
theorem tetCayleyMengerFaceMinor_degenerateFlatTetMetric (k : Fin 4) :
    tetCayleyMengerFaceMinor degenerateFlatTetMetric k = -576 := by
  fin_cases k
  · rw [tetCayleyMengerFaceMinor_eq_poly _ (a := 1) (b := 2) (c := 3) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), dflat_sq 1 2 (by decide),
      dflat_sq 2 3 (by decide), dflat_sq 3 1 (by decide)]; norm_num [Sym2.eq_iff]
  · rw [tetCayleyMengerFaceMinor_eq_poly _ (a := 0) (b := 2) (c := 3) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), dflat_sq 0 2 (by decide),
      dflat_sq 2 3 (by decide), dflat_sq 3 0 (by decide)]; norm_num [Sym2.eq_iff]
  · rw [tetCayleyMengerFaceMinor_eq_poly _ (a := 0) (b := 1) (c := 3) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), dflat_sq 0 1 (by decide),
      dflat_sq 1 3 (by decide), dflat_sq 3 0 (by decide)]; norm_num [Sym2.eq_iff]
  · rw [tetCayleyMengerFaceMinor_eq_poly _ (a := 0) (b := 1) (c := 2) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), dflat_sq 0 1 (by decide),
      dflat_sq 1 2 (by decide), dflat_sq 2 0 (by decide)]; norm_num [Sym2.eq_iff]

/-- The `5 × 5` Cayley–Menger determinant of the planar `3-4-5` rectangle metric vanishes. -/
theorem tetCayleyMengerDet_degenerateFlatTetMetric :
    tetCayleyMengerDet degenerateFlatTetMetric = 0 := by
  have hjac := tetCayleyMengerFaceMinor_mul_eq_cofactor_sq_add degenerateFlatTetMetric (i := 0)
    (j := 1) (k := 2) (l := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have hcof : tetCayleyMengerCofactor degenerateFlatTetMetric 2 3 = 576 := by
    rw [tetCayleyMengerCofactor_eq_poly _ (i := 0) (j := 1) (k := 2) (l := 3) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), dflat_sq 0 1 (by decide),
      dflat_sq 0 2 (by decide), dflat_sq 0 3 (by decide), dflat_sq 2 3 (by decide),
      dflat_sq 1 2 (by decide), dflat_sq 1 3 (by decide)]; norm_num [Sym2.eq_iff]
  have hedge : degenerateFlatTetMetric (mkTetEdge 0 1 (by decide)) = 3 := by
    unfold degenerateFlatTetMetric; norm_num [coe_mkTetEdge]
  rw [tetCayleyMengerFaceMinor_degenerateFlatTetMetric,
    tetCayleyMengerFaceMinor_degenerateFlatTetMetric, hcof, hedge] at hjac; linarith

/-- Negative benchmark witness: `degenerateFlatTetMetric` has positive edge lengths and negative
face minors on all four faces, yet fails `IsEuclideanTetMetric` since `det C = 0`. -/
theorem not_isEuclideanTetMetric_degenerateFlatTetMetric :
    ¬ IsEuclideanTetMetric degenerateFlatTetMetric := by
  rw [isEuclideanTetMetric_iff, tetCayleyMengerDet_degenerateFlatTetMetric]; simp

end BenchmarkWitnesses

end PaperLib.PiecewiseFlat
