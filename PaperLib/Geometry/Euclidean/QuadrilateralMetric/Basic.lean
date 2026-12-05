module

public import PaperLib.Geometry.Euclidean.AnnulusTrilateration
public import PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.Basic

import PaperLib.Geometry.Euclidean.Tetrahedron
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef

/-!
# Six-Edge Quadrilateral Distance Vectors, Cayley–Menger Realizability, and Planar Area Gradients

This module develops the metric geometry of four-point configurations indexed on `Fin 4` via their
six-edge mutual distance vectors in `EuclideanSpace ℝ (Fin 6)`:

* **Lexicographic six-edge equivalence and mutual distance vectors** (`quadEdgeEquiv`,
  `quadDistVec`, `quadSymDist`): explicit equivalence between `Fin 6` and ordered vertex pairs
  `{p : Fin 4 × Fin 4 // p.1 < p.2}` (`0 ↔ (0, 1)`, `1 ↔ (0, 2)`, `2 ↔ (0, 3)`, `3 ↔ (1, 2)`,
  `4 ↔ (1, 3)`, `5 ↔ (2, 3)`), mutual distance vector `quadDistVec`, symmetric off-diagonal distance
  lookup `quadSymDist`, translation/isometry invariance, and homothety scaling.
* **Five-by-five Cayley–Menger determinant** (`cayleyMengerFourMatrix`, `cayleyMengerFour`,
  `quadGramMatrix`): explicit degree-6 polynomial expansion `cayleyMengerFour_eq_poly`, smoothness
  `contDiff_cayleyMengerFour`, degree-6 homogeneity, bridge to `Affine.Simplex.cayleyMengerDet`,
  Gram-determinant identity, nonnegativity on real inner product spaces, and planar vanishing on
  `EuclideanSpace ℝ (Fin 2)`.
* **Strict quadrilateral triangle inequalities and Menger realizability**
  (`SatisfiesStrictQuadTriangle`, `IsQuadRealizable`): strict positivity of all six coordinates,
  openness in `EuclideanSpace ℝ (Fin 6)`, characterization via pairwise triple non-collinearity,
  three-dimensional Menger realizability via explicit Cholesky factorization, planar realizability
  at `cayleyMengerFour r = 0`, and global affine-isometry congruence rigidity.
* **Signed planar triangle areas and the Cayley–Menger Fréchet derivative**
  (`planarQuadSignedArea`, `fderiv_cayleyMengerFour_quadDistVec_apply`): alternating signed opposite
  triangle areas `α_i`, affine closure identities `∑ i, α_i = 0` and `∑ i, α_i • q_i = 0`,
  one-dimensionality of the planar affine-relation kernel when no three vertices are collinear, and
  the exact planar gradient identity with constant `-64`.

## Main declarations

* `EuclideanGeometry.quadEdgeEquiv`, `EuclideanGeometry.quadDistVec`,
  `EuclideanGeometry.quadSymDist`
* `EuclideanGeometry.cayleyMengerFourMatrix`, `EuclideanGeometry.cayleyMengerFour`,
  `EuclideanGeometry.cayleyMengerFour_eq_poly`, `EuclideanGeometry.contDiff_cayleyMengerFour`,
  `EuclideanGeometry.cayleyMengerDet_eq_cayleyMengerFour`,
  `EuclideanGeometry.cayleyMengerFour_quadDistVec_eq_eight_mul_det_gram`,
  `EuclideanGeometry.cayleyMengerFour_quadDistVec_nonneg`,
  `EuclideanGeometry.cayleyMengerFour_quadDistVec_eq_zero`
* `EuclideanGeometry.SatisfiesStrictQuadTriangle`,
  `EuclideanGeometry.SatisfiesStrictQuadTriangle.pos`,
  `EuclideanGeometry.isOpen_satisfiesStrictQuadTriangle`,
  `EuclideanGeometry.satisfiesStrictQuadTriangle_quadDistVec_iff`
* `EuclideanGeometry.IsQuadRealizable`,
  `EuclideanGeometry.isQuadRealizable_iff_exists_three_dim`,
  `EuclideanGeometry.isQuadRealizable_and_cayleyMengerFour_eq_zero_iff_exists_planar`,
  `EuclideanGeometry.exists_affineIsometryEquiv_of_quadDistVec_eq`
* `EuclideanGeometry.planarQuadSignedArea`,
  `EuclideanGeometry.sum_planarQuadSignedArea_eq_zero`,
  `EuclideanGeometry.sum_planarQuadSignedArea_smul_eq_zero`,
  `EuclideanGeometry.planarQuadSignedArea_ne_zero_iff`,
  `EuclideanGeometry.kernel_planar_rel_eq_span_planarQuadSignedArea`,
  `EuclideanGeometry.fderiv_cayleyMengerFour_quadDistVec_apply`
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace EuclideanGeometry

/-! ### 1. Lexicographic six-edge equivalence -/

section QuadEdgeEquiv

/-- Explicit lexicographic equivalence between `Fin 6` and the six strictly ordered vertex pairs
`{p : Fin 4 × Fin 4 // p.1 < p.2}`:
`0 ↔ (0, 1)`, `1 ↔ (0, 2)`, `2 ↔ (0, 3)`, `3 ↔ (1, 2)`, `4 ↔ (1, 3)`, `5 ↔ (2, 3)`. -/
def quadEdgeEquiv : Fin 6 ≃ {p : Fin 4 × Fin 4 // p.1 < p.2} where
  toFun
    | 0 => ⟨(0, 1), by decide⟩
    | 1 => ⟨(0, 2), by decide⟩
    | 2 => ⟨(0, 3), by decide⟩
    | 3 => ⟨(1, 2), by decide⟩
    | 4 => ⟨(1, 3), by decide⟩
    | 5 => ⟨(2, 3), by decide⟩
  invFun p :=
    match p.1 with
    | (0, 1) => 0
    | (0, 2) => 1
    | (0, 3) => 2
    | (1, 2) => 3
    | (1, 3) => 4
    | (2, 3) => 5
    | _ => 0
  left_inv e := by fin_cases e <;> rfl
  right_inv := by
    rintro ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Definitional unfolding of the forward map of `EuclideanGeometry.quadEdgeEquiv`. -/
theorem quadEdgeEquiv_def (e : Fin 6) :
    quadEdgeEquiv e =
      match e with
      | 0 => ⟨(0, 1), by decide⟩
      | 1 => ⟨(0, 2), by decide⟩
      | 2 => ⟨(0, 3), by decide⟩
      | 3 => ⟨(1, 2), by decide⟩
      | 4 => ⟨(1, 3), by decide⟩
      | 5 => ⟨(2, 3), by decide⟩ := by
  fin_cases e <;> rfl

@[simp, grind =]
theorem quadEdgeEquiv_zero : quadEdgeEquiv 0 = ⟨(0, 1), by decide⟩ := rfl

@[simp, grind =]
theorem quadEdgeEquiv_one : quadEdgeEquiv 1 = ⟨(0, 2), by decide⟩ := rfl

@[simp, grind =]
theorem quadEdgeEquiv_two : quadEdgeEquiv 2 = ⟨(0, 3), by decide⟩ := rfl

@[simp, grind =]
theorem quadEdgeEquiv_three : quadEdgeEquiv 3 = ⟨(1, 2), by decide⟩ := rfl

@[simp, grind =]
theorem quadEdgeEquiv_four : quadEdgeEquiv 4 = ⟨(1, 3), by decide⟩ := rfl

@[simp, grind =]
theorem quadEdgeEquiv_five : quadEdgeEquiv 5 = ⟨(2, 3), by decide⟩ := rfl

@[simp, grind =]
theorem quadEdgeEquiv_symm_zero_one (h : (0 : Fin 4) < 1) :
    quadEdgeEquiv.symm ⟨(0, 1), h⟩ = 0 := rfl

@[simp, grind =]
theorem quadEdgeEquiv_symm_zero_two (h : (0 : Fin 4) < 2) :
    quadEdgeEquiv.symm ⟨(0, 2), h⟩ = 1 := rfl

@[simp, grind =]
theorem quadEdgeEquiv_symm_zero_three (h : (0 : Fin 4) < 3) :
    quadEdgeEquiv.symm ⟨(0, 3), h⟩ = 2 := rfl

@[simp, grind =]
theorem quadEdgeEquiv_symm_one_two (h : (1 : Fin 4) < 2) :
    quadEdgeEquiv.symm ⟨(1, 2), h⟩ = 3 := rfl

@[simp, grind =]
theorem quadEdgeEquiv_symm_one_three (h : (1 : Fin 4) < 3) :
    quadEdgeEquiv.symm ⟨(1, 3), h⟩ = 4 := rfl

@[simp, grind =]
theorem quadEdgeEquiv_symm_two_three (h : (2 : Fin 4) < 3) :
    quadEdgeEquiv.symm ⟨(2, 3), h⟩ = 5 := rfl

end QuadEdgeEquiv

/-! ### 2. Six-edge mutual distance vector and symmetric lookup -/

section QuadDistVec

/-- The six-edge mutual distance vector in `EuclideanSpace ℝ (Fin 6)` of a four-point tuple
`q : Fin 4 → E`, indexed in lexicographic pair order via `quadEdgeEquiv`. -/
noncomputable def quadDistVec {E : Type*} [PseudoMetricSpace E] (q : Fin 4 → E) :
    EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 fun e ↦ dist (q (quadEdgeEquiv e).1.1) (q (quadEdgeEquiv e).1.2)

/-- Definitional unfolding of `EuclideanGeometry.quadDistVec`. -/
theorem quadDistVec_def {E : Type*} [PseudoMetricSpace E] (q : Fin 4 → E) :
    quadDistVec q =
      WithLp.toLp 2 fun e ↦ dist (q (quadEdgeEquiv e).1.1) (q (quadEdgeEquiv e).1.2) := rfl

@[simp, grind =]
theorem quadDistVec_apply {E : Type*} [PseudoMetricSpace E] (q : Fin 4 → E) (e : Fin 6) :
    quadDistVec q e = dist (q (quadEdgeEquiv e).1.1) (q (quadEdgeEquiv e).1.2) := rfl

@[grind =]
theorem quadDistVec_zero {E : Type*} [PseudoMetricSpace E] (q : Fin 4 → E) :
    quadDistVec q 0 = dist (q 0) (q 1) := rfl

@[grind =]
theorem quadDistVec_one {E : Type*} [PseudoMetricSpace E] (q : Fin 4 → E) :
    quadDistVec q 1 = dist (q 0) (q 2) := rfl

@[grind =]
theorem quadDistVec_two {E : Type*} [PseudoMetricSpace E] (q : Fin 4 → E) :
    quadDistVec q 2 = dist (q 0) (q 3) := rfl

@[grind =]
theorem quadDistVec_three {E : Type*} [PseudoMetricSpace E] (q : Fin 4 → E) :
    quadDistVec q 3 = dist (q 1) (q 2) := rfl

@[grind =]
theorem quadDistVec_four {E : Type*} [PseudoMetricSpace E] (q : Fin 4 → E) :
    quadDistVec q 4 = dist (q 1) (q 3) := rfl

@[grind =]
theorem quadDistVec_five {E : Type*} [PseudoMetricSpace E] (q : Fin 4 → E) :
    quadDistVec q 5 = dist (q 2) (q 3) := rfl

/-- Every coordinate of `quadDistVec q` is nonnegative. -/
theorem quadDistVec_apply_nonneg {E : Type*} [PseudoMetricSpace E] (q : Fin 4 → E) (e : Fin 6) :
    0 ≤ quadDistVec q e :=
  dist_nonneg

/-- Any metric isometry preserves `quadDistVec`. -/
theorem quadDistVec_comp_isometry {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {f : E → F} (hf : Isometry f) (q : Fin 4 → E) :
    quadDistVec (f ∘ q) = quadDistVec q := by
  ext e
  exact hf.dist_eq _ _

/-- Left translation invariance of `quadDistVec`. -/
@[simp]
theorem quadDistVec_add_left {E : Type*} [SeminormedAddCommGroup E] (v : E) (q : Fin 4 → E) :
    quadDistVec (fun i ↦ v + q i) = quadDistVec q := by
  ext e
  simp

/-- Right translation invariance of `quadDistVec`. -/
@[simp]
theorem quadDistVec_add_right {E : Type*} [SeminormedAddCommGroup E] (q : Fin 4 → E) (v : E) :
    quadDistVec (fun i ↦ q i + v) = quadDistVec q := by
  ext e
  simp

/-- Right subtraction translation invariance of `quadDistVec`. -/
@[simp]
theorem quadDistVec_sub_right {E : Type*} [SeminormedAddCommGroup E] (q : Fin 4 → E) (v : E) :
    quadDistVec (fun i ↦ q i - v) = quadDistVec q := by
  ext e
  simp

/-- Linear isometries preserve `quadDistVec`. -/
@[simp]
theorem quadDistVec_comp_linearIsometry {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    (L : E →ₗᵢ[ℝ] F) (q : Fin 4 → E) :
    quadDistVec (L ∘ q) = quadDistVec q :=
  quadDistVec_comp_isometry L.isometry q

/-- Linear isometry equivalences preserve `quadDistVec`. -/
@[simp]
theorem quadDistVec_comp_linearIsometryEquiv {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    (L : E ≃ₗᵢ[ℝ] F) (q : Fin 4 → E) :
    quadDistVec (L ∘ q) = quadDistVec q :=
  quadDistVec_comp_isometry L.isometry q

/-- Affine isometries preserve `quadDistVec`. -/
@[simp]
theorem quadDistVec_comp_affineIsometry {V₁ V₂ P₁ P₂ : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [PseudoMetricSpace P₁] [NormedAddTorsor V₁ P₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂]
    (T : P₁ →ᵃⁱ[ℝ] P₂) (q : Fin 4 → P₁) :
    quadDistVec (T ∘ q) = quadDistVec q :=
  quadDistVec_comp_isometry T.isometry q

/-- Affine isometry equivalences preserve `quadDistVec`. -/
@[simp]
theorem quadDistVec_comp_affineIsometryEquiv {V₁ V₂ P₁ P₂ : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [PseudoMetricSpace P₁] [NormedAddTorsor V₁ P₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂]
    (T : P₁ ≃ᵃⁱ[ℝ] P₂) (q : Fin 4 → P₁) :
    quadDistVec (T ∘ q) = quadDistVec q :=
  quadDistVec_comp_isometry T.isometry q

/-- Scalar homothety scales `quadDistVec` by `|c|`. -/
@[simp]
theorem quadDistVec_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (q : Fin 4 → E) :
    quadDistVec (c • q) = |c| • quadDistVec q := by
  ext e
  simp [dist_eq_norm, ← smul_sub, norm_smul]

/-- Symmetric `Fin 4 × Fin 4` distance lookup extracted from a six-edge vector
`r : EuclideanSpace ℝ (Fin 6)`, returning `0` on the diagonal and the matching entry of `r` off
the diagonal. -/
def quadSymDist (r : EuclideanSpace ℝ (Fin 6)) (i j : Fin 4) : ℝ :=
  if hij : i < j then r (quadEdgeEquiv.symm ⟨(i, j), hij⟩)
  else if hji : j < i then r (quadEdgeEquiv.symm ⟨(j, i), hji⟩)
  else 0

/-- Definitional unfolding of `EuclideanGeometry.quadSymDist`. -/
theorem quadSymDist_def (r : EuclideanSpace ℝ (Fin 6)) (i j : Fin 4) :
    quadSymDist r i j =
      if hij : i < j then r (quadEdgeEquiv.symm ⟨(i, j), hij⟩)
      else if hji : j < i then r (quadEdgeEquiv.symm ⟨(j, i), hji⟩)
      else 0 := rfl

@[simp, grind =]
theorem quadSymDist_self (r : EuclideanSpace ℝ (Fin 6)) (i : Fin 4) :
    quadSymDist r i i = 0 := by
  simp [quadSymDist]

/-- Symmetry of `quadSymDist` in its two `Fin 4` arguments. -/
theorem quadSymDist_comm (r : EuclideanSpace ℝ (Fin 6)) (i j : Fin 4) :
    quadSymDist r i j = quadSymDist r j i := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hn : ¬ j < i := asymm hij
    simp [quadSymDist, hij, hn]
  · rfl
  · have hn : ¬ i < j := asymm hji
    simp [quadSymDist, hji, hn]

@[simp, grind =]
theorem quadSymDist_quadEdgeEquiv (r : EuclideanSpace ℝ (Fin 6)) (e : Fin 6) :
    quadSymDist r (quadEdgeEquiv e).1.1 (quadEdgeEquiv e).1.2 = r e := by
  have hlt : (quadEdgeEquiv e).1.1 < (quadEdgeEquiv e).1.2 := (quadEdgeEquiv e).2
  simp [quadSymDist, hlt]

@[simp, grind =]
theorem quadSymDist_quadDistVec {E : Type*} [PseudoMetricSpace E] (q : Fin 4 → E) (i j : Fin 4) :
    quadSymDist (quadDistVec q) i j = dist (q i) (q j) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [quadSymDist, hij]
  · simp
  · have hn : ¬ i < j := asymm hji
    simp [quadSymDist, hn, hji, dist_comm]

@[simp] theorem quadSymDist_zero_one (r : EuclideanSpace ℝ (Fin 6)) : quadSymDist r 0 1 = r 0 := rfl

@[simp] theorem quadSymDist_one_zero (r : EuclideanSpace ℝ (Fin 6)) : quadSymDist r 1 0 = r 0 := rfl

@[simp] theorem quadSymDist_zero_two (r : EuclideanSpace ℝ (Fin 6)) : quadSymDist r 0 2 = r 1 := rfl

@[simp] theorem quadSymDist_two_zero (r : EuclideanSpace ℝ (Fin 6)) : quadSymDist r 2 0 = r 1 := rfl

@[simp] theorem quadSymDist_zero_three (r : EuclideanSpace ℝ (Fin 6)) :
    quadSymDist r 0 3 = r 2 := rfl

@[simp] theorem quadSymDist_three_zero (r : EuclideanSpace ℝ (Fin 6)) :
    quadSymDist r 3 0 = r 2 := rfl

@[simp] theorem quadSymDist_one_two (r : EuclideanSpace ℝ (Fin 6)) : quadSymDist r 1 2 = r 3 := rfl

@[simp] theorem quadSymDist_two_one (r : EuclideanSpace ℝ (Fin 6)) : quadSymDist r 2 1 = r 3 := rfl

@[simp] theorem quadSymDist_one_three (r : EuclideanSpace ℝ (Fin 6)) :
    quadSymDist r 1 3 = r 4 := rfl

@[simp] theorem quadSymDist_three_one (r : EuclideanSpace ℝ (Fin 6)) :
    quadSymDist r 3 1 = r 4 := rfl

@[simp] theorem quadSymDist_two_three (r : EuclideanSpace ℝ (Fin 6)) :
    quadSymDist r 2 3 = r 5 := rfl

@[simp] theorem quadSymDist_three_two (r : EuclideanSpace ℝ (Fin 6)) :
    quadSymDist r 3 2 = r 5 := rfl

@[simp]
theorem quadSymDist_smul (c : ℝ) (r : EuclideanSpace ℝ (Fin 6)) (i j : Fin 4) :
    quadSymDist (c • r) i j = c * quadSymDist r i j := by
  fin_cases i <;> fin_cases j <;> simp

/-- For each fixed pair `(i, j)`, `r ↦ quadSymDist r i j` is continuous. -/
theorem continuous_quadSymDist (i j : Fin 4) :
    Continuous fun r : EuclideanSpace ℝ (Fin 6) ↦ quadSymDist r i j := by
  have hcoord : ∀ e : Fin 6, Continuous fun r : EuclideanSpace ℝ (Fin 6) ↦ r e :=
    fun e ↦ (EuclideanSpace.proj (𝕜 := ℝ) e).continuous
  dsimp [quadSymDist]
  split_ifs <;> fun_prop

end QuadDistVec

/-! ### 3. Five-by-five Cayley–Menger determinant and pseudo-Gram matrix -/

section CayleyMengerFour

/-- The `5 × 5` bordered Cayley–Menger matrix of a six-edge vector `r`, with row and column `0`
equal to `(0, 1, 1, 1, 1)` and trailing `4 × 4` block `(quadSymDist r i j) ^ 2`. -/
def cayleyMengerFourMatrix (r : EuclideanSpace ℝ (Fin 6)) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun a b ↦
    Fin.cases
      (Fin.cases 0 (fun _ ↦ 1) b)
      (fun i ↦ Fin.cases 1 (fun j ↦ quadSymDist r i j ^ 2) b)
      a

/-- Definitional unfolding of `EuclideanGeometry.cayleyMengerFourMatrix`. -/
theorem cayleyMengerFourMatrix_def (r : EuclideanSpace ℝ (Fin 6)) :
    cayleyMengerFourMatrix r =
      Matrix.of fun a b ↦
        Fin.cases
          (Fin.cases 0 (fun _ ↦ 1) b)
          (fun i ↦ Fin.cases 1 (fun j ↦ quadSymDist r i j ^ 2) b)
          a := rfl

@[simp, grind =]
theorem cayleyMengerFourMatrix_zero_zero (r : EuclideanSpace ℝ (Fin 6)) :
    cayleyMengerFourMatrix r 0 0 = 0 := rfl

@[simp, grind =]
theorem cayleyMengerFourMatrix_zero_succ (r : EuclideanSpace ℝ (Fin 6)) (j : Fin 4) :
    cayleyMengerFourMatrix r 0 j.succ = 1 := by
  simp [cayleyMengerFourMatrix]

@[simp, grind =]
theorem cayleyMengerFourMatrix_succ_zero (r : EuclideanSpace ℝ (Fin 6)) (i : Fin 4) :
    cayleyMengerFourMatrix r i.succ 0 = 1 := by
  simp [cayleyMengerFourMatrix]

@[simp, grind =]
theorem cayleyMengerFourMatrix_succ_succ (r : EuclideanSpace ℝ (Fin 6)) (i j : Fin 4) :
    cayleyMengerFourMatrix r i.succ j.succ = quadSymDist r i j ^ 2 := by
  simp [cayleyMengerFourMatrix]

/-- The `5 × 5` Cayley–Menger determinant of a six-edge vector `r : EuclideanSpace ℝ (Fin 6)`. -/
noncomputable def cayleyMengerFour (r : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  (cayleyMengerFourMatrix r).det

/-- Definitional unfolding of `EuclideanGeometry.cayleyMengerFour`. -/
theorem cayleyMengerFour_def (r : EuclideanSpace ℝ (Fin 6)) :
    cayleyMengerFour r = (cayleyMengerFourMatrix r).det := rfl

/-- The `3 × 3` symmetric pseudo-Gram matrix anchored at vertex `0` associated with a six-edge
vector `r : EuclideanSpace ℝ (Fin 6)`. -/
noncomputable def quadGramMatrix (r : EuclideanSpace ℝ (Fin 6)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦
    (quadSymDist r 0 a.succ ^ 2 + quadSymDist r 0 b.succ ^ 2 -
      quadSymDist r a.succ b.succ ^ 2) / 2

/-- Definitional unfolding of `EuclideanGeometry.quadGramMatrix`. -/
theorem quadGramMatrix_def (r : EuclideanSpace ℝ (Fin 6)) :
    quadGramMatrix r =
      Matrix.of fun a b ↦
        (quadSymDist r 0 a.succ ^ 2 + quadSymDist r 0 b.succ ^ 2 -
          quadSymDist r a.succ b.succ ^ 2) / 2 := rfl

@[simp, grind =]
theorem quadGramMatrix_apply (r : EuclideanSpace ℝ (Fin 6)) (a b : Fin 3) :
    quadGramMatrix r a b =
      (quadSymDist r 0 a.succ ^ 2 + quadSymDist r 0 b.succ ^ 2 -
        quadSymDist r a.succ b.succ ^ 2) / 2 := rfl

private def splitTwoThreeEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 5 where
  toFun
    | .inl 0 => 0
    | .inl 1 => 1
    | .inr 0 => 2
    | .inr 1 => 3
    | .inr 2 => 4
  invFun
    | 0 => .inl 0
    | 1 => .inl 1
    | 2 => .inr 0
    | 3 => .inr 1
    | 4 => .inr 2
  left_inv x := by
    rcases x with i | a
    · fin_cases i <;> rfl
    · fin_cases a <;> rfl
  right_inv k := by fin_cases k <;> rfl

private def cmFourReductionMatrix (r : EuclideanSpace ℝ (Fin 6)) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![1, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0],
    ![-(r 0 ^ 2), -1, 1, 0, 0],
    ![-(r 1 ^ 2), -1, 0, 1, 0],
    ![-(r 2 ^ 2), -1, 0, 0, 1]]

private lemma det_cmFourReductionMatrix (r : EuclideanSpace ℝ (Fin 6)) :
    (cmFourReductionMatrix r).det = 1 := by
  have htri : (cmFourReductionMatrix r).IsLowerTriangular := by
    intro i j hij
    have hlt : i < j := hij
    fin_cases i <;> fin_cases j <;> simp [cmFourReductionMatrix] at hlt ⊢
  rw [Matrix.det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  fin_cases i <;> rfl

/-- Universal reduction of `cayleyMengerFour r` to eight times the determinant of the `3 × 3`
pseudo-Gram matrix `quadGramMatrix r`. -/
theorem cayleyMengerFour_eq_eight_mul_det_quadGramMatrix (r : EuclideanSpace ℝ (Fin 6)) :
    cayleyMengerFour r = 8 * (quadGramMatrix r).det := by
  let L := cmFourReductionMatrix r
  let M := L * cayleyMengerFourMatrix r * Lᵀ
  have hdetM : M.det = cayleyMengerFour r := by
    rw [cayleyMengerFour_def]
    simp [M, L, Matrix.det_mul, Matrix.det_transpose, det_cmFourReductionMatrix]
  have hcm_eq : ∀ u v : Fin 5, cayleyMengerFourMatrix r u v =
      Matrix.of ![![0, 1, 1, 1, 1],
        ![1, 0, r 0 ^ 2, r 1 ^ 2, r 2 ^ 2],
        ![1, r 0 ^ 2, 0, r 3 ^ 2, r 4 ^ 2],
        ![1, r 1 ^ 2, r 3 ^ 2, 0, r 5 ^ 2],
        ![1, r 2 ^ 2, r 4 ^ 2, r 5 ^ 2, 0]] u v := by
    intro u v
    refine Fin.cases ?_ (fun i ↦ ?_) u <;> refine Fin.cases ?_ (fun j ↦ ?_) v
    · simp
    · rw [cayleyMengerFourMatrix_zero_succ]; fin_cases j <;> rfl
    · rw [cayleyMengerFourMatrix_succ_zero]; fin_cases i <;> rfl
    · rw [cayleyMengerFourMatrix_succ_succ]; fin_cases i <;> fin_cases j <;> simp
  have hblock :
      M.submatrix splitTwoThreeEquiv splitTwoThreeEquiv =
        Matrix.fromBlocks (Matrix.of ![![(0 : ℝ), 1], ![1, 0]]) 0 0
          ((-2 : ℝ) • quadGramMatrix r) := by
    ext x y
    dsimp only [Matrix.submatrix_apply, M]
    rw [Matrix.mul_apply, Fin.sum_univ_five]
    simp only [Matrix.mul_apply, Fin.sum_univ_five, Matrix.transpose_apply, hcm_eq]
    rcases x with i | a <;> rcases y with j | b
    · fin_cases i <;> fin_cases j <;>
        simp [L, splitTwoThreeEquiv, cmFourReductionMatrix]
    · fin_cases i <;> fin_cases b <;>
        simp [L, splitTwoThreeEquiv, cmFourReductionMatrix]
    · fin_cases a <;> fin_cases j <;>
        simp [L, splitTwoThreeEquiv, cmFourReductionMatrix]
    · fin_cases a <;> fin_cases b <;>
        simp [L, splitTwoThreeEquiv, cmFourReductionMatrix, quadGramMatrix] <;> ring
  have hsub : M.det = (M.submatrix splitTwoThreeEquiv splitTwoThreeEquiv).det :=
    (Matrix.det_submatrix_equiv_self splitTwoThreeEquiv M).symm
  rw [← hdetM, hsub, hblock, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two, Matrix.det_smul,
    Fintype.card_fin]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul,
    zero_sub]
  ring

/-- Explicit expanded degree-6 Euler–Tartaglia–Cayley–Menger polynomial formula for
`cayleyMengerFour r`. -/
theorem cayleyMengerFour_eq_poly (r : EuclideanSpace ℝ (Fin 6)) :
    cayleyMengerFour r =
      2 * (r 0 ^ 2 * r 5 ^ 2 * (r 1 ^ 2 + r 2 ^ 2 + r 3 ^ 2 + r 4 ^ 2 - r 0 ^ 2 - r 5 ^ 2) +
        r 1 ^ 2 * r 4 ^ 2 * (r 0 ^ 2 + r 2 ^ 2 + r 3 ^ 2 + r 5 ^ 2 - r 1 ^ 2 - r 4 ^ 2) +
        r 2 ^ 2 * r 3 ^ 2 * (r 0 ^ 2 + r 1 ^ 2 + r 4 ^ 2 + r 5 ^ 2 - r 2 ^ 2 - r 3 ^ 2) -
        r 0 ^ 2 * r 1 ^ 2 * r 3 ^ 2 -
        r 0 ^ 2 * r 2 ^ 2 * r 4 ^ 2 -
        r 1 ^ 2 * r 2 ^ 2 * r 5 ^ 2 -
        r 3 ^ 2 * r 4 ^ 2 * r 5 ^ 2) := by
  rw [cayleyMengerFour_eq_eight_mul_det_quadGramMatrix, Matrix.det_fin_three]
  simp only [quadGramMatrix_apply, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl, quadSymDist_zero_one, quadSymDist_zero_two,
    quadSymDist_zero_three, quadSymDist_self, quadSymDist_one_two, quadSymDist_one_three,
    quadSymDist_two_one, quadSymDist_two_three, quadSymDist_three_one, quadSymDist_three_two]
  ring

/-- `cayleyMengerFour` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 6)`. -/
theorem contDiff_cayleyMengerFour : ContDiff ℝ ⊤ cayleyMengerFour := by
  have hpoly : cayleyMengerFour = fun r : EuclideanSpace ℝ (Fin 6) ↦
      2 * (r 0 ^ 2 * r 5 ^ 2 * (r 1 ^ 2 + r 2 ^ 2 + r 3 ^ 2 + r 4 ^ 2 - r 0 ^ 2 - r 5 ^ 2) +
        r 1 ^ 2 * r 4 ^ 2 * (r 0 ^ 2 + r 2 ^ 2 + r 3 ^ 2 + r 5 ^ 2 - r 1 ^ 2 - r 4 ^ 2) +
        r 2 ^ 2 * r 3 ^ 2 * (r 0 ^ 2 + r 1 ^ 2 + r 4 ^ 2 + r 5 ^ 2 - r 2 ^ 2 - r 3 ^ 2) -
        r 0 ^ 2 * r 1 ^ 2 * r 3 ^ 2 -
        r 0 ^ 2 * r 2 ^ 2 * r 4 ^ 2 -
        r 1 ^ 2 * r 2 ^ 2 * r 5 ^ 2 -
        r 3 ^ 2 * r 4 ^ 2 * r 5 ^ 2) := funext cayleyMengerFour_eq_poly
  have hcoord : ∀ e : Fin 6, ContDiff ℝ ⊤ (fun r : EuclideanSpace ℝ (Fin 6) ↦ r e) :=
    fun e ↦ (EuclideanSpace.proj (𝕜 := ℝ) e).contDiff
  rw [hpoly]
  fun_prop

/-- `cayleyMengerFour` is homogeneous of degree `6`. -/
theorem cayleyMengerFour_smul (c : ℝ) (r : EuclideanSpace ℝ (Fin 6)) :
    cayleyMengerFour (c • r) = c ^ 6 * cayleyMengerFour r := by
  rw [cayleyMengerFour_eq_poly, cayleyMengerFour_eq_poly]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- Bridge from `Affine.Simplex.cayleyMengerDet` to `cayleyMengerFour`: for any `3`-simplex `s`,
`s.cayleyMengerDet = cayleyMengerFour (quadDistVec s.points)`. -/
theorem cayleyMengerDet_eq_cayleyMengerFour {V P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (s : Affine.Simplex ℝ P 3) :
    s.cayleyMengerDet = cayleyMengerFour (quadDistVec s.points) := by
  let σ : Fin 5 ≃ Fin 5 :=
    { toFun := Fin.lastCases 0 Fin.succ
      invFun := Fin.cases (Fin.last 4) Fin.castSucc
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hmat :
      s.cayleyMengerMatrix =
        (cayleyMengerFourMatrix (quadDistVec s.points)).submatrix σ σ := by
    ext a b
    have hσ_last : σ (Fin.last 4) = 0 := by dsimp [σ]; exact Fin.lastCases_last
    have hσ_cast : ∀ k : Fin 4, σ k.castSucc = k.succ := fun k ↦ by
      dsimp [σ]; exact Fin.lastCases_castSucc k
    refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b
    · rw [Matrix.submatrix_apply, hσ_last,
        Affine.Simplex.cayleyMengerMatrix_last_last, cayleyMengerFourMatrix_zero_zero]
    · rw [Matrix.submatrix_apply, hσ_last, hσ_cast,
        Affine.Simplex.cayleyMengerMatrix_last_castSucc, cayleyMengerFourMatrix_zero_succ]
    · rw [Matrix.submatrix_apply, hσ_cast, hσ_last,
        Affine.Simplex.cayleyMengerMatrix_castSucc_last, cayleyMengerFourMatrix_succ_zero]
    · rw [Matrix.submatrix_apply, hσ_cast, hσ_cast,
        Affine.Simplex.cayleyMengerMatrix_castSucc_castSucc, cayleyMengerFourMatrix_succ_succ,
        quadSymDist_quadDistVec]
  rw [Affine.Simplex.cayleyMengerDet_def, hmat, cayleyMengerFour_def,
    Matrix.det_submatrix_equiv_self]

/-- On any real inner product space `E`, `quadGramMatrix (quadDistVec q)` coincides with the Gram
matrix of the edge vectors `q a.succ - q 0`. -/
theorem quadGramMatrix_quadDistVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : Fin 4 → E) :
    quadGramMatrix (quadDistVec q) =
      Matrix.of fun a b : Fin 3 ↦ ⟪q a.succ - q 0, q b.succ - q 0⟫ := by
  ext a b
  rw [quadGramMatrix_apply, Matrix.of_apply, quadSymDist_quadDistVec, quadSymDist_quadDistVec,
    quadSymDist_quadDistVec, dist_comm (q 0) (q a.succ), dist_comm (q 0) (q b.succ),
    dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show q a.succ - q b.succ = (q a.succ - q 0) - (q b.succ - q 0) by abel,
    norm_sub_sq_real (q a.succ - q 0) (q b.succ - q 0)]
  ring

/-- **Gram-determinant identity**: for any four points `q : Fin 4 → E` in a real inner product
space `E`, `cayleyMengerFour (quadDistVec q)` equals `8` times the Gram determinant of the three
edge vectors `q a.succ - q 0`. -/
theorem cayleyMengerFour_quadDistVec_eq_eight_mul_det_gram {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (q : Fin 4 → E) :
    cayleyMengerFour (quadDistVec q) =
      8 * (Matrix.of fun a b : Fin 3 ↦ ⟪q a.succ - q 0, q b.succ - q 0⟫).det := by
  rw [cayleyMengerFour_eq_eight_mul_det_quadGramMatrix, quadGramMatrix_quadDistVec]

/-- On every real inner product space `E`, `cayleyMengerFour (quadDistVec q)` is nonnegative. -/
theorem cayleyMengerFour_quadDistVec_nonneg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (q : Fin 4 → E) :
    0 ≤ cayleyMengerFour (quadDistVec q) := by
  rw [cayleyMengerFour_quadDistVec_eq_eight_mul_det_gram]
  have hgram : (Matrix.of fun a b : Fin 3 ↦ ⟪q a.succ - q 0, q b.succ - q 0⟫) =
      Matrix.gram ℝ (fun a : Fin 3 ↦ q a.succ - q 0) := rfl
  rw [hgram]
  exact mul_nonneg (by positivity) (Matrix.posSemidef_gram ℝ _).det_nonneg

/-- For every planar four-point configuration `q : Fin 4 → EuclideanSpace ℝ (Fin 2)`, the
five-by-five Cayley–Menger determinant vanishes identically. -/
@[simp]
theorem cayleyMengerFour_quadDistVec_eq_zero (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    cayleyMengerFour (quadDistVec q) = 0 := by
  rw [cayleyMengerFour_quadDistVec_eq_eight_mul_det_gram, mul_eq_zero]
  right
  let u : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun a ↦ q a.succ - q 0
  have hdep : ¬ LinearIndependent ℝ u := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    simp at hcard
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c, hc_zero, a₀, hca₀⟩ := hdep
  have hmul : (Matrix.of fun a b : Fin 3 ↦ ⟪u a, u b⟫) *ᵥ c = 0 := by
    ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    calc
      ∑ b : Fin 3, ⟪u a, u b⟫ * c b = ⟪u a, ∑ b : Fin 3, c b • u b⟫ := by
        rw [inner_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [real_inner_smul_right, mul_comm]
      _ = 0 := by rw [hc_zero, inner_zero_right]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, fun h ↦ hca₀ (congrFun h a₀), hmul⟩

end CayleyMengerFour

/-! ### 4. Strict quadrilateral triangle inequalities -/

section StrictQuadTriangle

/-- Strict triangle inequalities on all four three-vertex subsets of a six-edge vector
`r : EuclideanSpace ℝ (Fin 6)`. -/
def SatisfiesStrictQuadTriangle (r : EuclideanSpace ℝ (Fin 6)) : Prop :=
  ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
    quadSymDist r i k < quadSymDist r i j + quadSymDist r j k

/-- Definitional unfolding of `EuclideanGeometry.SatisfiesStrictQuadTriangle`. -/
theorem satisfiesStrictQuadTriangle_def (r : EuclideanSpace ℝ (Fin 6)) :
    SatisfiesStrictQuadTriangle r ↔
      ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
        quadSymDist r i k < quadSymDist r i j + quadSymDist r j k := Iff.rfl

@[simp, grind =]
theorem satisfiesStrictQuadTriangle_iff {r : EuclideanSpace ℝ (Fin 6)} :
    SatisfiesStrictQuadTriangle r ↔
      ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
        quadSymDist r i k < quadSymDist r i j + quadSymDist r j k := Iff.rfl

/-- Strict quadrilateral triangle inequalities force all six edge coordinates to be strictly
positive. -/
theorem SatisfiesStrictQuadTriangle.pos {r : EuclideanSpace ℝ (Fin 6)}
    (hr : SatisfiesStrictQuadTriangle r) (e : Fin 6) : 0 < r e := by
  have h1 := hr 2 0 1 (by decide) (by decide) (by decide)
  have h2 := hr 2 1 0 (by decide) (by decide) (by decide)
  have h3 := hr 1 0 2 (by decide) (by decide) (by decide)
  have h4 := hr 1 2 0 (by decide) (by decide) (by decide)
  have h5 := hr 1 0 3 (by decide) (by decide) (by decide)
  have h6 := hr 1 3 0 (by decide) (by decide) (by decide)
  have h7 := hr 0 1 2 (by decide) (by decide) (by decide)
  have h8 := hr 0 2 1 (by decide) (by decide) (by decide)
  have h9 := hr 0 1 3 (by decide) (by decide) (by decide)
  have h10 := hr 0 3 1 (by decide) (by decide) (by decide)
  have h11 := hr 0 2 3 (by decide) (by decide) (by decide)
  have h12 := hr 0 3 2 (by decide) (by decide) (by decide)
  dsimp [quadSymDist] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rcases e with ⟨_ | _ | _ | _ | _ | _ | n, he⟩
  · change 0 < r 0; linarith
  · change 0 < r 1; linarith
  · change 0 < r 2; linarith
  · change 0 < r 3; linarith
  · change 0 < r 4; linarith
  · change 0 < r 5; linarith
  · omega

/-- The set of six-edge vectors satisfying `SatisfiesStrictQuadTriangle` is open in
`EuclideanSpace ℝ (Fin 6)`. -/
theorem isOpen_satisfiesStrictQuadTriangle :
    IsOpen {r : EuclideanSpace ℝ (Fin 6) | SatisfiesStrictQuadTriangle r} := by
  have heq : {r : EuclideanSpace ℝ (Fin 6) | SatisfiesStrictQuadTriangle r} =
      ⋂ (i : Fin 4) (j : Fin 4) (k : Fin 4) (_ : i ≠ j) (_ : j ≠ k) (_ : i ≠ k),
        {r | quadSymDist r i k < quadSymDist r i j + quadSymDist r j k} := by
    ext r
    simp [SatisfiesStrictQuadTriangle]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦ ?_
  exact isOpen_lt (continuous_quadSymDist i k)
    ((continuous_quadSymDist i j).add (continuous_quadSymDist j k))

/-- On any real inner product space `E`, `quadDistVec q` satisfies the strict quadrilateral
triangle inequalities if and only if no three vertices of `q` are collinear. -/
theorem satisfiesStrictQuadTriangle_quadDistVec_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (q : Fin 4 → E) :
    SatisfiesStrictQuadTriangle (quadDistVec q) ↔
      ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear ℝ ({q i, q j, q k} : Set E) := by
  constructor
  · intro hr i j k hij hjk hik hcol
    rcases hcol.wbtw_or_wbtw_or_wbtw with hw | hw | hw
    · have hlt := hr i j k hij hjk hik
      rw [quadSymDist_quadDistVec, quadSymDist_quadDistVec, quadSymDist_quadDistVec,
        dist_lt_dist_add_dist_iff (V := E)] at hlt
      exact hlt hw
    · have hlt := hr j k i hjk hik.symm hij.symm
      rw [quadSymDist_quadDistVec, quadSymDist_quadDistVec, quadSymDist_quadDistVec,
        dist_lt_dist_add_dist_iff (V := E)] at hlt
      exact hlt hw
    · have hlt := hr k i j hik.symm hij hjk.symm
      rw [quadSymDist_quadDistVec, quadSymDist_quadDistVec, quadSymDist_quadDistVec,
        dist_lt_dist_add_dist_iff (V := E)] at hlt
      exact hlt hw
  · intro hncol i j k hij hjk hik
    rw [quadSymDist_quadDistVec, quadSymDist_quadDistVec, quadSymDist_quadDistVec,
      dist_lt_dist_add_dist_iff (V := E)]
    intro hw
    exact hncol i j k hij hjk hik hw.collinear

/-- Any four-point configuration `q` whose distance vector satisfies `SatisfiesStrictQuadTriangle`
is injective. -/
theorem SatisfiesStrictQuadTriangle.injective_of_quadDistVec {E : Type*} [PseudoMetricSpace E]
    {q : Fin 4 → E} (hr : SatisfiesStrictQuadTriangle (quadDistVec q)) :
    Function.Injective q := by
  intro i j hij
  by_contra hne
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hpos := hr.pos (quadEdgeEquiv.symm ⟨(i, j), hlt⟩)
    simp [hij] at hpos
  · exact hne rfl
  · have hpos := hr.pos (quadEdgeEquiv.symm ⟨(j, i), hgt⟩)
    simp [hij] at hpos

end StrictQuadTriangle

/-! ### 5. Metric realizability in ℝ³ and ℝ², and congruence rigidity -/

section QuadRealizability

/-- Euclidean realizability predicate for a six-edge distance vector `r : EuclideanSpace ℝ (Fin 6)`
with non-collinear triples: coordinatewise nonnegativity, nonnegative `5 × 5` Cayley–Menger
determinant, and strict quadrilateral triangle inequalities. -/
def IsQuadRealizable (r : EuclideanSpace ℝ (Fin 6)) : Prop :=
  (∀ e : Fin 6, 0 ≤ r e) ∧ 0 ≤ cayleyMengerFour r ∧ SatisfiesStrictQuadTriangle r

/-- Definitional unfolding of `EuclideanGeometry.IsQuadRealizable`. -/
theorem isQuadRealizable_def (r : EuclideanSpace ℝ (Fin 6)) :
    IsQuadRealizable r ↔
      (∀ e : Fin 6, 0 ≤ r e) ∧ 0 ≤ cayleyMengerFour r ∧ SatisfiesStrictQuadTriangle r :=
  Iff.rfl

@[simp, grind =]
theorem isQuadRealizable_iff {r : EuclideanSpace ℝ (Fin 6)} :
    IsQuadRealizable r ↔
      (∀ e : Fin 6, 0 ≤ r e) ∧ 0 ≤ cayleyMengerFour r ∧ SatisfiesStrictQuadTriangle r :=
  Iff.rfl

/-- Every coordinate of a realizable six-edge vector is strictly positive. -/
theorem IsQuadRealizable.pos {r : EuclideanSpace ℝ (Fin 6)} (hr : IsQuadRealizable r)
    (e : Fin 6) : 0 < r e :=
  hr.2.2.pos e

/-- Equivalent characterization of `IsQuadRealizable` with strict coordinate positivity. -/
theorem isQuadRealizable_iff_pos (r : EuclideanSpace ℝ (Fin 6)) :
    IsQuadRealizable r ↔
      (∀ e : Fin 6, 0 < r e) ∧ 0 ≤ cayleyMengerFour r ∧ SatisfiesStrictQuadTriangle r :=
  ⟨fun hr ↦ ⟨hr.pos, hr.2.1, hr.2.2⟩, fun ⟨hp, hcm, hst⟩ ↦ ⟨fun e ↦ (hp e).le, hcm, hst⟩⟩

private lemma cholesky_gram_construct {r : EuclideanSpace ℝ (Fin 6)} (hr : IsQuadRealizable r) :
    ∃ (u₁₀ u₂₀ u₂₁ u₃₀ u₃₁ u₃₂ : ℝ),
      0 < u₁₀ ∧ 0 < u₂₁ ∧ 0 ≤ u₃₂ ∧
      (cayleyMengerFour r = 0 → u₃₂ = 0) ∧
      quadGramMatrix r 0 0 = u₁₀ ^ 2 ∧
      quadGramMatrix r 0 1 = u₁₀ * u₂₀ ∧
      quadGramMatrix r 1 1 = u₂₀ ^ 2 + u₂₁ ^ 2 ∧
      quadGramMatrix r 0 2 = u₁₀ * u₃₀ ∧
      quadGramMatrix r 1 2 = u₂₀ * u₃₀ + u₂₁ * u₃₁ ∧
      quadGramMatrix r 2 2 = u₃₀ ^ 2 + u₃₁ ^ 2 + u₃₂ ^ 2 := by
  let G := quadGramMatrix r
  have hr0 : 0 < r 0 := hr.pos 0
  have hr1 : 0 < r 1 := hr.pos 1
  have hr3 : 0 < r 3 := hr.pos 3
  have ht1 : r 3 < r 0 + r 1 := by
    simpa using hr.2.2 1 0 2 (by decide) (by decide) (by decide)
  have ht2 : r 1 < r 0 + r 3 := by
    simpa using hr.2.2 0 1 2 (by decide) (by decide) (by decide)
  have ht3 : r 0 < r 1 + r 3 := by
    simpa [add_comm] using hr.2.2 0 2 1 (by decide) (by decide) (by decide)
  have hG00 : G 0 0 = r 0 ^ 2 := by simp [G, quadGramMatrix]
  have hG11 : G 1 1 = r 1 ^ 2 := by simp [G, quadGramMatrix]
  have hG01 : G 0 1 = (r 0 ^ 2 + r 1 ^ 2 - r 3 ^ 2) / 2 := by simp [G, quadGramMatrix]
  have hheron : 4 * (G 0 0 * G 1 1 - G 0 1 ^ 2) =
      (r 0 + r 1 + r 3) * (r 0 + r 1 - r 3) * (r 0 + r 3 - r 1) * (r 1 + r 3 - r 0) := by
    rw [hG00, hG11, hG01]; ring
  have hdet2_pos : 0 < G 0 0 * G 1 1 - G 0 1 ^ 2 := by
    have h4 : 0 < 4 * (G 0 0 * G 1 1 - G 0 1 ^ 2) := by
      rw [hheron]
      have f1 : 0 < r 0 + r 1 + r 3 := by linarith
      have f2 : 0 < r 0 + r 1 - r 3 := by linarith
      have f3 : 0 < r 0 + r 3 - r 1 := by linarith
      have f4 : 0 < r 1 + r 3 - r 0 := by linarith
      positivity
    linarith
  let u₁₀ : ℝ := r 0
  let u₂₀ : ℝ := G 0 1 / u₁₀
  have hu₂₁_sq_pos : 0 < G 1 1 - u₂₀ ^ 2 := by
    have hmul : u₁₀ ^ 2 * (G 1 1 - u₂₀ ^ 2) = G 0 0 * G 1 1 - G 0 1 ^ 2 := by
      dsimp [u₂₀, u₁₀]
      rw [hG00]
      field_simp [hr0.ne']
    nlinarith [sq_pos_of_pos hr0]
  let u₂₁ : ℝ := Real.sqrt (G 1 1 - u₂₀ ^ 2)
  have hu₂₁_pos : 0 < u₂₁ := Real.sqrt_pos.mpr hu₂₁_sq_pos
  let u₃₀ : ℝ := G 0 2 / u₁₀
  let u₃₁ : ℝ := (G 1 2 - u₂₀ * u₃₀) / u₂₁
  have eq00 : G 0 0 = u₁₀ ^ 2 := hG00
  have eq01 : G 0 1 = u₁₀ * u₂₀ := by dsimp [u₂₀, u₁₀]; field_simp [hr0.ne']
  have eq10 : G 1 0 = u₁₀ * u₂₀ := by
    have hsymm : G 1 0 = G 0 1 := by simp [G, quadGramMatrix, add_comm]
    rw [hsymm, eq01]
  have eq11 : G 1 1 = u₂₀ ^ 2 + u₂₁ ^ 2 := by
    dsimp [u₂₁]
    rw [Real.sq_sqrt hu₂₁_sq_pos.le]
    ring
  have eq02 : G 0 2 = u₁₀ * u₃₀ := by dsimp [u₃₀, u₁₀]; field_simp [hr0.ne']
  have eq20 : G 2 0 = u₁₀ * u₃₀ := by
    have hsymm : G 2 0 = G 0 2 := by simp [G, quadGramMatrix, add_comm]
    rw [hsymm, eq02]
  have eq12 : G 1 2 = u₂₀ * u₃₀ + u₂₁ * u₃₁ := by
    dsimp [u₃₁]
    field_simp [hu₂₁_pos.ne']
    ring
  have eq21 : G 2 1 = u₂₀ * u₃₀ + u₂₁ * u₃₁ := by
    have hsymm : G 2 1 = G 1 2 := by
      simp [G, quadGramMatrix, show (2 : Fin 3).succ = (3 : Fin 4) from rfl, add_comm]
    rw [hsymm, eq12]
  have hschur : G.det = u₁₀ ^ 2 * u₂₁ ^ 2 * (G 2 2 - u₃₀ ^ 2 - u₃₁ ^ 2) := by
    rw [Matrix.det_fin_three, eq00, eq01, eq10, eq11, eq02, eq20, eq12, eq21]
    ring
  have hcm := cayleyMengerFour_eq_eight_mul_det_quadGramMatrix r
  have hGdet_nonneg : 0 ≤ G.det := by linarith [hr.2.1]
  have hprod_pos : 0 < u₁₀ ^ 2 * u₂₁ ^ 2 := mul_pos (sq_pos_of_pos hr0) (sq_pos_of_pos hu₂₁_pos)
  have hu₃₂_sq_nonneg : 0 ≤ G 2 2 - u₃₀ ^ 2 - u₃₁ ^ 2 := by
    by_contra hneg
    push Not at hneg
    have : G.det < 0 := by rw [hschur]; exact mul_neg_of_pos_of_neg hprod_pos hneg
    linarith
  let u₃₂ : ℝ := Real.sqrt (G 2 2 - u₃₀ ^ 2 - u₃₁ ^ 2)
  refine ⟨u₁₀, u₂₀, u₂₁, u₃₀, u₃₁, u₃₂, hr0, hu₂₁_pos, Real.sqrt_nonneg _, ?_,
    eq00, eq01, eq11, eq02, eq12, ?_⟩
  · intro hcm0
    have hdet0 : G.det = 0 := by linarith
    rw [hschur, mul_eq_zero] at hdet0
    have hsq0 : G 2 2 - u₃₀ ^ 2 - u₃₁ ^ 2 = 0 := hdet0.resolve_left hprod_pos.ne'
    simp [u₃₂, hsq0]
  · dsimp [u₃₂]
    rw [Real.sq_sqrt hu₃₂_sq_nonneg]
    dsimp [G]
    ring

private lemma quadDistVec_eq_of_gram_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q : Fin 4 → E} {r : EuclideanSpace ℝ (Fin 6)} (hr_nonneg : ∀ e, 0 ≤ r e)
    (hgram : ∀ a b : Fin 3, ⟪q a.succ - q 0, q b.succ - q 0⟫ = quadGramMatrix r a b) :
    quadDistVec q = r := by
  have hsym_nonneg : ∀ i j : Fin 4, 0 ≤ quadSymDist r i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hr_nonneg]
  have hdist_sq : ∀ i j : Fin 4, dist (q i) (q j) ^ 2 = quadSymDist r i j ^ 2 := by
    intro i j
    refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
    · simp
    · rw [dist_comm, dist_eq_norm, ← real_inner_self_eq_norm_sq, hgram b b]
      simp [quadGramMatrix, quadSymDist_comm r 0 b.succ]
    · rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, hgram a a]
      simp [quadGramMatrix, quadSymDist_comm r 0 a.succ]
    · rw [dist_eq_norm, show q a.succ - q b.succ = (q a.succ - q 0) - (q b.succ - q 0) by abel,
        norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        hgram a a, hgram b b, hgram a b]
      simp [quadGramMatrix]
      ring
  ext e
  rw [quadDistVec_apply]
  have hsq := hdist_sq (quadEdgeEquiv e).1.1 (quadEdgeEquiv e).1.2
  rw [quadSymDist_quadEdgeEquiv] at hsq
  exact (sq_eq_sq₀ dist_nonneg (hr_nonneg e)).mp hsq

/-- **Three-dimensional Menger realizability theorem**: a six-edge vector `r` satisfies
`IsQuadRealizable r` if and only if it is the mutual distance vector `quadDistVec q` of four points
in `EuclideanSpace ℝ (Fin 3)` with no three collinear. -/
theorem isQuadRealizable_iff_exists_three_dim (r : EuclideanSpace ℝ (Fin 6)) :
    IsQuadRealizable r ↔
      ∃ q : Fin 4 → EuclideanSpace ℝ (Fin 3),
        (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
          ¬ Collinear ℝ ({q i, q j, q k} : Set (EuclideanSpace ℝ (Fin 3)))) ∧
        quadDistVec q = r := by
  constructor
  · intro hr
    obtain ⟨u₁₀, u₂₀, u₂₁, u₃₀, u₃₁, u₃₂, _, _, _, _, h00, h01, h11, h02, h12, h22⟩ :=
      cholesky_gram_construct hr
    let q : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
      ![0, WithLp.toLp 2 ![u₁₀, 0, 0], WithLp.toLp 2 ![u₂₀, u₂₁, 0],
        WithLp.toLp 2 ![u₃₀, u₃₁, u₃₂]]
    have hgram : ∀ a b : Fin 3, ⟪q a.succ - q 0, q b.succ - q 0⟫ = quadGramMatrix r a b := by
      intro a b
      have hq0 : q 0 = 0 := rfl
      rw [hq0, sub_zero, sub_zero, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial]
      have hsym10 : quadGramMatrix r 1 0 = quadGramMatrix r 0 1 := by
        simp [quadGramMatrix, add_comm]
      have hsym20 : quadGramMatrix r 2 0 = quadGramMatrix r 0 2 := by
        simp [quadGramMatrix, add_comm]
      have hsym21 : quadGramMatrix r 2 1 = quadGramMatrix r 1 2 := by
        simp [quadGramMatrix, show (2 : Fin 3).succ = (3 : Fin 4) from rfl, add_comm]
      have ha_eq : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
      have hb_eq : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
      rcases ha_eq with rfl | rfl | rfl <;> rcases hb_eq with rfl | rfl | rfl
      · rw [h00]; dsimp [q]; ring
      · rw [h01]; dsimp [q]; ring
      · rw [h02]; dsimp [q]; ring
      · rw [hsym10, h01]; dsimp [q]; ring
      · rw [h11]; dsimp [q]; ring
      · rw [h12]; dsimp [q]; ring
      · rw [hsym20, h02]; dsimp [q]; ring
      · rw [hsym21, h12]; dsimp [q]; ring
      · rw [h22]; dsimp [q]; ring
    have hq_eq : quadDistVec q = r := quadDistVec_eq_of_gram_eq hr.1 hgram
    refine ⟨q, ?_, hq_eq⟩
    exact (satisfiesStrictQuadTriangle_quadDistVec_iff q).mp (hq_eq.symm ▸ hr.2.2)
  · rintro ⟨q, hncol, rfl⟩
    exact ⟨quadDistVec_apply_nonneg q, cayleyMengerFour_quadDistVec_nonneg q,
      (satisfiesStrictQuadTriangle_quadDistVec_iff q).mpr hncol⟩

/-- **Planar Menger realizability theorem**: a six-edge vector `r` satisfies `IsQuadRealizable r`
and `cayleyMengerFour r = 0` if and only if it is the mutual distance vector `quadDistVec q` of
four points in `EuclideanSpace ℝ (Fin 2)` with no three collinear. -/
theorem isQuadRealizable_and_cayleyMengerFour_eq_zero_iff_exists_planar
    (r : EuclideanSpace ℝ (Fin 6)) :
    IsQuadRealizable r ∧ cayleyMengerFour r = 0 ↔
      ∃ q : Fin 4 → EuclideanSpace ℝ (Fin 2),
        (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
          ¬ Collinear ℝ ({q i, q j, q k} : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        quadDistVec q = r := by
  constructor
  · rintro ⟨hr, hcm0⟩
    obtain ⟨u₁₀, u₂₀, u₂₁, u₃₀, u₃₁, u₃₂, _, _, _, hu₃₂_zero, h00, h01, h11, h02, h12, h22⟩ :=
      cholesky_gram_construct hr
    have hu₃₂ : u₃₂ = 0 := hu₃₂_zero hcm0
    subst hu₃₂
    let q : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![0, WithLp.toLp 2 ![u₁₀, 0], WithLp.toLp 2 ![u₂₀, u₂₁], WithLp.toLp 2 ![u₃₀, u₃₁]]
    have hgram : ∀ a b : Fin 3, ⟪q a.succ - q 0, q b.succ - q 0⟫ = quadGramMatrix r a b := by
      intro a b
      have hq0 : q 0 = 0 := rfl
      rw [hq0, sub_zero, sub_zero, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      have hsym10 : quadGramMatrix r 1 0 = quadGramMatrix r 0 1 := by
        simp [quadGramMatrix, add_comm]
      have hsym20 : quadGramMatrix r 2 0 = quadGramMatrix r 0 2 := by
        simp [quadGramMatrix, add_comm]
      have hsym21 : quadGramMatrix r 2 1 = quadGramMatrix r 1 2 := by
        simp [quadGramMatrix, show (2 : Fin 3).succ = (3 : Fin 4) from rfl, add_comm]
      have ha_eq : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
      have hb_eq : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
      rcases ha_eq with rfl | rfl | rfl <;> rcases hb_eq with rfl | rfl | rfl
      · rw [h00]; dsimp [q]; ring
      · rw [h01]; dsimp [q]; ring
      · rw [h02]; dsimp [q]; ring
      · rw [hsym10, h01]; dsimp [q]; ring
      · rw [h11]; dsimp [q]; ring
      · rw [h12]; dsimp [q]; ring
      · rw [hsym20, h02]; dsimp [q]; ring
      · rw [hsym21, h12]; dsimp [q]
      · rw [h22]; dsimp [q]; ring
    have hq_eq : quadDistVec q = r := quadDistVec_eq_of_gram_eq hr.1 hgram
    refine ⟨q, ?_, hq_eq⟩
    exact (satisfiesStrictQuadTriangle_quadDistVec_iff q).mp (hq_eq.symm ▸ hr.2.2)
  · rintro ⟨q, hncol, rfl⟩
    exact ⟨⟨quadDistVec_apply_nonneg q, cayleyMengerFour_quadDistVec_nonneg q,
      (satisfiesStrictQuadTriangle_quadDistVec_iff q).mpr hncol⟩,
      cayleyMengerFour_quadDistVec_eq_zero q⟩

/-- **Quadrilateral congruence rigidity**: in any finite-dimensional real inner product space `E`
(and in particular in `EuclideanSpace ℝ (Fin 2)`), two four-point configurations `q₁, q₂` have
equal mutual distance vectors if and only if they are related by a global affine isometry
equivalence `T : E ≃ᵃⁱ[ℝ] E` with `q₂ = T ∘ q₁`. -/
theorem exists_affineIsometryEquiv_of_quadDistVec_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (q₁ q₂ : Fin 4 → E) :
    quadDistVec q₁ = quadDistVec q₂ ↔
      ∃ T : E ≃ᵃⁱ[ℝ] E, q₂ = T ∘ q₁ := by
  constructor
  · intro heq
    have hdist : ∀ i j : Fin 4, dist (q₁ i) (q₁ j) = dist (q₂ i) (q₂ j) := by
      intro i j
      rw [← quadSymDist_quadDistVec q₁ i j, ← quadSymDist_quadDistVec q₂ i j, heq]
    obtain ⟨T, hT⟩ := exists_affineIsometryEquiv_of_dist_eq q₁ q₂ hdist
    exact ⟨T, funext fun i ↦ (hT i).symm⟩
  · rintro ⟨T, rfl⟩
    exact (quadDistVec_comp_affineIsometryEquiv T q₁).symm

end QuadRealizability

/-! ### 6. Signed planar triangle areas and the Cayley–Menger Fréchet derivative -/

section PlanarSignedAreaGradient

/-- Alternating signed area of the triangle opposite vertex `i` of a planar four-point
configuration `q : Fin 4 → EuclideanSpace ℝ (Fin 2)`, normalized with the geometric factor `2⁻¹`
so that `|planarQuadSignedArea q i|` equals the Euclidean area of the opposite triangle:
* `i = 0`: `2⁻¹ * planarCross (q 2 - q 1) (q 3 - q 1)`
* `i = 1`: `-(2⁻¹ * planarCross (q 2 - q 0) (q 3 - q 0))`
* `i = 2`: `2⁻¹ * planarCross (q 1 - q 0) (q 3 - q 0)`
* `i = 3`: `-(2⁻¹ * planarCross (q 1 - q 0) (q 2 - q 0))`. -/
noncomputable def planarQuadSignedArea (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) (i : Fin 4) : ℝ :=
  (-1 : ℝ) ^ (i : ℕ) * (2⁻¹ *
    planarCross (q (i.succAbove 1) - q (i.succAbove 0))
      (q (i.succAbove 2) - q (i.succAbove 0)))

/-- Definitional unfolding of `EuclideanGeometry.planarQuadSignedArea`. -/
theorem planarQuadSignedArea_def (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) (i : Fin 4) :
    planarQuadSignedArea q i =
      (-1 : ℝ) ^ (i : ℕ) * (2⁻¹ *
        planarCross (q (i.succAbove 1) - q (i.succAbove 0))
          (q (i.succAbove 2) - q (i.succAbove 0))) := rfl

@[simp, grind =]
theorem planarQuadSignedArea_zero (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    planarQuadSignedArea q 0 = 2⁻¹ * planarCross (q 2 - q 1) (q 3 - q 1) := by
  dsimp [planarQuadSignedArea, Fin.succAbove]; ring

@[simp, grind =]
theorem planarQuadSignedArea_one (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    planarQuadSignedArea q 1 = -(2⁻¹ * planarCross (q 2 - q 0) (q 3 - q 0)) := by
  dsimp [planarQuadSignedArea, Fin.succAbove]; ring

@[simp, grind =]
theorem planarQuadSignedArea_two (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    planarQuadSignedArea q 2 = 2⁻¹ * planarCross (q 1 - q 0) (q 3 - q 0) := by
  dsimp [planarQuadSignedArea, Fin.succAbove]; ring

@[simp, grind =]
theorem planarQuadSignedArea_three (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    planarQuadSignedArea q 3 = -(2⁻¹ * planarCross (q 1 - q 0) (q 2 - q 0)) := by
  dsimp [planarQuadSignedArea, Fin.succAbove]; ring

/-- The four alternating signed triangle areas sum to zero for every planar configuration `q`. -/
@[simp]
theorem sum_planarQuadSignedArea_eq_zero (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 4, planarQuadSignedArea q i = 0 := by
  rw [Fin.sum_univ_four]
  simp only [Fin.isValue, planarQuadSignedArea_zero, planarQuadSignedArea_one,
    planarQuadSignedArea_two, planarQuadSignedArea_three, planarCross_def, PiLp.sub_apply]
  ring

/-- The signed-area-weighted affine combination of any four planar points vanishes identically. -/
@[simp]
theorem sum_planarQuadSignedArea_smul_eq_zero (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 4, planarQuadSignedArea q i • q i = 0 := by
  ext c
  rw [Fin.sum_univ_four]
  fin_cases c <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply, planarQuadSignedArea_zero, planarQuadSignedArea_one,
      planarQuadSignedArea_two, planarQuadSignedArea_three, planarCross_def, PiLp.sub_apply] <;>
    ring

/-- `planarQuadSignedArea q i` is nonzero if and only if the complementary triple of vertices is
non-collinear in `EuclideanSpace ℝ (Fin 2)`. -/
theorem planarQuadSignedArea_ne_zero_iff (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) (i : Fin 4) :
    planarQuadSignedArea q i ≠ 0 ↔
      ¬ Collinear ℝ ({q (i.succAbove 0), q (i.succAbove 1), q (i.succAbove 2)} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [planarQuadSignedArea_def, mul_ne_zero_iff, mul_ne_zero_iff,
    and_iff_right (pow_ne_zero (i : ℕ) (by norm_num : (-1 : ℝ) ≠ 0)),
    and_iff_right (inv_ne_zero (two_ne_zero' ℝ)),
    planarCross_ne_zero_iff_not_collinear]

/-- **Planar affine-dependency kernel theorem**: if no three points of `q` are collinear in
`EuclideanSpace ℝ (Fin 2)` and `k : Fin 4`, then the linear relations among `{q j - q k | j ≠ k}`
form the one-dimensional line spanned by `planarQuadSignedArea q`. -/
theorem kernel_planar_rel_eq_span_planarQuadSignedArea {q : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hncol : ∀ i j l : Fin 4, i ≠ j → j ≠ l → i ≠ l →
      ¬ Collinear ℝ ({q i, q j, q l} : Set (EuclideanSpace ℝ (Fin 2))))
    (k : Fin 4) (c : Fin 4 → ℝ) :
    ∑ j ∈ Finset.univ.erase k, c j • (q j - q k) = 0 ↔
      ∃ μ : ℝ, ∀ j ≠ k, c j = μ * planarQuadSignedArea q j := by
  have hrel : ∀ μ : ℝ, ∑ j ∈ Finset.univ.erase k,
      (μ * planarQuadSignedArea q j) • (q j - q k) = 0 := by
    intro μ
    have herase : ∑ j ∈ Finset.univ.erase k, planarQuadSignedArea q j • (q j - q k) =
        ∑ j : Fin 4, planarQuadSignedArea q j • (q j - q k) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), sub_self, smul_zero, zero_add]
    simp_rw [mul_smul, ← Finset.smul_sum, herase, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, sum_planarQuadSignedArea_smul_eq_zero, sum_planarQuadSignedArea_eq_zero,
      zero_smul, sub_zero, smul_zero]
  constructor
  · intro hc
    let j₀ : Fin 4 := k.succAbove 0
    have hj₀_ne : j₀ ≠ k := k.succAbove_ne 0
    have hα₀_ne : planarQuadSignedArea q j₀ ≠ 0 := by
      rw [planarQuadSignedArea_ne_zero_iff]
      exact hncol (j₀.succAbove 0) (j₀.succAbove 1) (j₀.succAbove 2)
        (j₀.succAbove_right_injective.ne (by decide))
        (j₀.succAbove_right_injective.ne (by decide))
        (j₀.succAbove_right_injective.ne (by decide))
    let μ : ℝ := c j₀ / planarQuadSignedArea q j₀
    refine ⟨μ, ?_⟩
    let d : Fin 4 → ℝ := fun j ↦ c j - μ * planarQuadSignedArea q j
    have hd_sum : ∑ j ∈ Finset.univ.erase k, d j • (q j - q k) = 0 := by
      simp_rw [d, sub_smul, Finset.sum_sub_distrib, hc, hrel μ, sub_zero]
    have hdj₀ : d j₀ = 0 := by
      dsimp [d, μ]
      rw [div_mul_cancel₀ _ hα₀_ne, sub_self]
    let j₁ : Fin 4 := k.succAbove 1
    let j₂ : Fin 4 := k.succAbove 2
    have huniv : Finset.univ.erase k = {j₀, j₁, j₂} := by
      fin_cases k <;> decide
    have hj₀₁ : j₀ ≠ j₁ := k.succAbove_right_injective.ne (by decide)
    have hj₀₂ : j₀ ≠ j₂ := k.succAbove_right_injective.ne (by decide)
    have hj₁₂ : j₁ ≠ j₂ := k.succAbove_right_injective.ne (by decide)
    rw [huniv, Finset.sum_insert (by simp [hj₀₁, hj₀₂]), Finset.sum_pair hj₁₂, hdj₀, zero_smul,
      zero_add] at hd_sum
    have hcross_ne : planarCross (q j₁ - q k) (q j₂ - q k) ≠ 0 := by
      rw [planarCross_ne_zero_iff_not_collinear]
      exact hncol k j₁ j₂ (k.succAbove_ne 1).symm hj₁₂ (k.succAbove_ne 2).symm
    have hdj₂ : d j₂ = 0 := by
      have hc1 := congrArg (planarCross (q j₁ - q k)) hd_sum
      rw [planarCross_add_right, planarCross_smul_right, planarCross_self, mul_zero, zero_add,
        planarCross_smul_right, planarCross_zero_right] at hc1
      exact (mul_eq_zero.mp hc1).resolve_right hcross_ne
    have hdj₁ : d j₁ = 0 := by
      have hc2 := congrArg (fun z ↦ planarCross z (q j₂ - q k)) hd_sum
      rw [planarCross_add_left, planarCross_smul_left, planarCross_smul_left, planarCross_self,
        mul_zero, add_zero, planarCross_zero_left] at hc2
      exact (mul_eq_zero.mp hc2).resolve_right hcross_ne
    intro j hjk
    have hmem : j ∈ ({j₀, j₁, j₂} : Finset (Fin 4)) := by
      rw [← huniv]
      exact Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact sub_eq_zero.mp hdj₀
    · exact sub_eq_zero.mp hdj₁
    · exact sub_eq_zero.mp hdj₂
  · rintro ⟨μ, hμ⟩
    have heq : ∑ j ∈ Finset.univ.erase k, c j • (q j - q k) =
        ∑ j ∈ Finset.univ.erase k, (μ * planarQuadSignedArea q j) • (q j - q k) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hμ j (Finset.mem_erase.mp hj).1]
    rw [heq, hrel μ]

private lemma fin2_dist_sq_coord (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  ring

/-- **Planar Cayley–Menger Fréchet derivative formula**: at any planar four-point configuration
`q : Fin 4 → EuclideanSpace ℝ (Fin 2)`, the Fréchet derivative of `cayleyMengerFour` at
`quadDistVec q` has edge-`e` partial derivative
`-64 * quadDistVec q e * planarQuadSignedArea q i * planarQuadSignedArea q j` where
`(i, j) = (quadEdgeEquiv e).1`. -/
theorem fderiv_cayleyMengerFour_quadDistVec_apply (q : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 6)) :
    fderiv ℝ cayleyMengerFour (quadDistVec q) v =
      ∑ e : Fin 6,
        (-64 * quadDistVec q e *
          planarQuadSignedArea q (quadEdgeEquiv e).1.1 *
          planarQuadSignedArea q (quadEdgeEquiv e).1.2) * v e := by
  let r := quadDistVec q
  have hs : ∀ e : Fin 6, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 6) ↦ x e ^ 2)
      ((2 * r e) • EuclideanSpace.proj (𝕜 := ℝ) e) r := by
    intro e
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) e).hasFDerivAt (x := r)
    convert hp.mul hp using 1
    · ext x; exact sq (x e)
    · ext w; simp [two_mul, add_mul]
  have hd :=
    (((hs 0).mul (hs 5)).mul
        (((((hs 1).add (hs 2)).add (hs 3)).add (hs 4)).sub (hs 0) |>.sub (hs 5))
      |>.add (((hs 1).mul (hs 4)).mul
        (((((hs 0).add (hs 2)).add (hs 3)).add (hs 5)).sub (hs 1) |>.sub (hs 4)))
      |>.add (((hs 2).mul (hs 3)).mul
        (((((hs 0).add (hs 1)).add (hs 4)).add (hs 5)).sub (hs 2) |>.sub (hs 3)))
      |>.sub (((hs 0).mul (hs 1)).mul (hs 3))
      |>.sub (((hs 0).mul (hs 2)).mul (hs 4))
      |>.sub (((hs 1).mul (hs 2)).mul (hs 5))
      |>.sub (((hs 3).mul (hs 4)).mul (hs 5))).const_mul (2 : ℝ)
  have hd' : HasFDerivAt cayleyMengerFour _ r :=
    hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      simp only [cayleyMengerFour_eq_poly, Pi.add_apply, Pi.sub_apply, Pi.mul_apply])
  change fderiv ℝ cayleyMengerFour r v = _
  rw [hd'.fderiv, Fin.sum_univ_six]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, smul_apply, add_apply, sub_apply,
    EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, r, Fin.isValue, quadEdgeEquiv_zero,
    quadEdgeEquiv_one, quadEdgeEquiv_two, quadEdgeEquiv_three, quadEdgeEquiv_four,
    quadEdgeEquiv_five, quadDistVec_apply, fin2_dist_sq_coord, planarQuadSignedArea_zero,
    planarQuadSignedArea_one, planarQuadSignedArea_two, planarQuadSignedArea_three,
    planarCross_def, PiLp.sub_apply]
  ring

end PlanarSignedAreaGradient

end EuclideanGeometry
