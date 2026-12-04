module

public import PaperLib.Analysis.OrthogonalPolynomials.GeneralizedJacobi
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import TauCeti.Algebra.Polynomial.Homogenize
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Reference Tetrahedron Geometry, Homogenization, and Trivariate Koornwinder Polynomials

Develops the unit reference tetrahedron geometry, degree-`d` homogenization into commutative
algebras, and generalized trivariate Koornwinder polynomials
$\mathcal{J}_{i,j,k}^{\boldsymbol{\alpha}} \in K[x, y, z]$ over any characteristic-zero field `K`
(and linearly ordered fields of characteristic zero for positivity and basis properties).

Because `Mathlib.Algebra.Polynomial.Homogenize` already provides `Polynomial.homogenize` with
codomain `MvPolynomial (Fin 2) K`, the degree-`d` evaluation into a commutative `K`-algebra `R` at
`(u, v)` is named `PaperLib.Polynomial.homogenizeDeg` and bridged directly to Mathlib's
`Polynomial.homogenize` via `PaperLib.Polynomial.homogenizeDeg_eq_aeval_homogenize`.

## Main declarations

* Reference tetrahedron geometry (`PaperLib.FiniteElement`):
  `PaperLib.FiniteElement.refTetraVertex`, `PaperLib.FiniteElement.refTetraBaryPoly`,
  `PaperLib.FiniteElement.sum_refTetraBaryPoly`,
  `PaperLib.FiniteElement.eval_refTetraBaryPoly_refTetraVertex`,
  `PaperLib.FiniteElement.refTetraSet`, `PaperLib.FiniteElement.refTetraFace`,
  `PaperLib.FiniteElement.refTetraEdge`, `PaperLib.FiniteElement.mem_refTetraEdge_iff_baryPoly`,
  `PaperLib.FiniteElement.refTetraEdgePairs`, `PaperLib.FiniteElement.refTetraEdges`.
* Degree-`d` univariate-to-algebra homogenization (`PaperLib.Polynomial`, `PaperLib.MvPolynomial`):
  `PaperLib.Polynomial.homogenizeDeg`, `PaperLib.Polynomial.homogenizeDeg_def`,
  `PaperLib.Polynomial.homogenizeDeg_eq_aeval_homogenize`,
  `PaperLib.Polynomial.homogenizeDeg_zero_deg`, `PaperLib.Polynomial.homogenizeDeg_zero`,
  `PaperLib.Polynomial.homogenizeDeg_C`, `PaperLib.Polynomial.homogenizeDeg_X`,
  `PaperLib.Polynomial.homogenizeDeg_add`, `PaperLib.Polynomial.homogenizeDeg_smul`,
  `PaperLib.Polynomial.homogenizeDeg_mul`, `PaperLib.MvPolynomial.eval_homogenizeDeg`,
  `PaperLib.Polynomial.homogenizeDeg_eq_pow_mul_eval_div`,
  `PaperLib.Polynomial.homogenizeDeg_succ_C_mul_X_sub_one_mul`,
  `PaperLib.Polynomial.homogenizeDeg_succ_C_mul_X_add_one_mul`,
  `PaperLib.Polynomial.homogenizeDeg_add_two_X_sub_one_mul_X_add_one_mul`.
* Generalized trivariate Koornwinder polynomials (`PaperLib.MvPolynomial`):
  `PaperLib.MvPolynomial.tetraKoornwinderPoly`,
  `PaperLib.MvPolynomial.tetraKoornwinderPoly_neg_one_zero_zero_zero`,
  `PaperLib.MvPolynomial.tetraKoornwinderPoly_neg_one_one_zero_zero`,
  `PaperLib.MvPolynomial.tetraKoornwinderPoly_neg_one_zero_one_zero`,
  `PaperLib.MvPolynomial.tetraKoornwinderPoly_neg_one_zero_zero_one`,
  `PaperLib.MvPolynomial.eval_tetraKoornwinderPoly_of_ne_zero`,
  `PaperLib.MvPolynomial.totalDegree_tetraKoornwinderPoly_le`,
  `PaperLib.MvPolynomial.tetraKoornwinderPoly_mem_restrictTotalDegree`,
  `PaperLib.MvPolynomial.coeff_tetraKoornwinderPoly_self_pos`,
  `PaperLib.MvPolynomial.totalDegree_tetraKoornwinderPoly`,
  `PaperLib.MvPolynomial.lex_le_of_coeff_tetraKoornwinderPoly_ne_zero`,
  `PaperLib.MvPolynomial.linearIndependent_tetraKoornwinderPoly`,
  `PaperLib.MvPolynomial.span_tetraKoornwinderPoly_eq_restrictTotalDegree`,
  `PaperLib.MvPolynomial.tetraKoornwinderBasis`,
  `PaperLib.MvPolynomial.finrank_restrictTotalDegree_fin_three`.
* Concrete positive and sharpness witnesses:
  `PaperLib.MvPolynomial.eval_tetraKoornwinderPoly_neg_one_two_one_one_quarter`,
  `PaperLib.MvPolynomial.not_linearIndependent_tetraKoornwinderPoly_neg_two`,
  `PaperLib.MvPolynomial.tetraKoornwinderPoly_neg_two_neg_two_two_zero_zero_eq_zero`,
  `PaperLib.MvPolynomial.tetraKoornwinderPoly_neg_five_neg_one_zero_zero_two`.

## References

* Tom H. Koornwinder, *Two-variable analogues of the classical orthogonal polynomials*, in
  *Theory and Application of Special Functions*, Academic Press, 1975, pp. 435–495,
  `doi:10.1016/b978-0-12-064850-4.50015-x`.
* Moshe Dubiner, *Spectral methods on triangles and other domains*, Journal of Scientific Computing
  6 (1991), 345–390, `doi:10.1007/bf01060030`.
* Ben-yu Guo, Jie Shen, and Li-Lian Wang, *Optimal Spectral-Galerkin Methods Using Generalized
  Jacobi Polynomials*, Journal of Scientific Computing 27 (2006), 305–322,
  `doi:10.1007/s10915-005-9055-7`.
* Jie Shen, Tao Tang, and Li-Lian Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer, 2011, `doi:10.1007/978-3-540-71041-7`.
* Feng Dai and Yuan Xu, *Approximation Theory and Harmonic Analysis on Spheres and Balls*,
  Springer, 2013, `doi:10.1007/978-1-4614-6660-4`.
-/

public section

noncomputable section

namespace PaperLib

/-! ### 1. Reference Tetrahedron Geometry -/

namespace FiniteElement

section VerticesAndBarycentric

/-- Vertices `V_0 = (0,0,0), V_1 = (1,0,0), V_2 = (0,1,0), V_3 = (0,0,1)` of the unit reference
tetrahedron in `Fin 3 → K`. -/
@[expose] def refTetraVertex (K : Type*) [Zero K] [One K] : Fin 4 → (Fin 3 → K)
  | 0 => ![0, 0, 0]
  | 1 => ![1, 0, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![0, 0, 1]

/-- Definitional formula for `PaperLib.FiniteElement.refTetraVertex`. -/
theorem refTetraVertex_def (K : Type*) [Zero K] [One K] (a : Fin 4) :
    refTetraVertex K a = match a with
      | 0 => ![0, 0, 0] | 1 => ![1, 0, 0] | 2 => ![0, 1, 0] | 3 => ![0, 0, 1] := by
  fin_cases a <;> rfl
@[simp, grind =] theorem refTetraVertex_zero (K : Type*) [Zero K] [One K] :
    refTetraVertex K 0 = ![0, 0, 0] := rfl
@[simp, grind =] theorem refTetraVertex_one (K : Type*) [Zero K] [One K] :
    refTetraVertex K 1 = ![1, 0, 0] := rfl
@[simp, grind =] theorem refTetraVertex_two (K : Type*) [Zero K] [One K] :
    refTetraVertex K 2 = ![0, 1, 0] := rfl
@[simp, grind =] theorem refTetraVertex_three (K : Type*) [Zero K] [One K] :
    refTetraVertex K 3 = ![0, 0, 1] := rfl
/-- Over any ring with `1 ≠ 0`, the four vertices of the unit reference tetrahedron are
pairwise distinct. -/
theorem refTetraVertex_injective (K : Type*) [Zero K] [One K] [NeZero (1 : K)] :
    Function.Injective (refTetraVertex K) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    first | rfl | exact absurd (congrFun hab 0) one_ne_zero |
      exact absurd (congrFun hab 1) one_ne_zero | exact absurd (congrFun hab 2) one_ne_zero |
      exact absurd (congrFun hab 0).symm one_ne_zero |
      exact absurd (congrFun hab 1).symm one_ne_zero |
      exact absurd (congrFun hab 2).symm one_ne_zero
/-- Barycentric coordinate polynomials `λ_0 = 1 - X 0 - X 1 - X 2`, `λ_1 = X 0`, `λ_2 = X 1`,
`λ_3 = X 2` on the unit reference tetrahedron. -/
@[expose] def refTetraBaryPoly (K : Type*) [CommRing K] : Fin 4 → MvPolynomial (Fin 3) K
  | 0 => 1 - MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2
  | 1 => MvPolynomial.X 0 | 2 => MvPolynomial.X 1 | 3 => MvPolynomial.X 2
/-- Definitional formula for `PaperLib.FiniteElement.refTetraBaryPoly`. -/
theorem refTetraBaryPoly_def (K : Type*) [CommRing K] (r : Fin 4) :
    refTetraBaryPoly K r = match r with
      | 0 => 1 - MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2
      | 1 => MvPolynomial.X 0 | 2 => MvPolynomial.X 1 | 3 => MvPolynomial.X 2 := by
  fin_cases r <;> rfl
@[simp, grind =] theorem refTetraBaryPoly_zero (K : Type*) [CommRing K] :
    refTetraBaryPoly K 0 = 1 - MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2 := rfl
@[simp, grind =] theorem refTetraBaryPoly_one (K : Type*) [CommRing K] :
    refTetraBaryPoly K 1 = MvPolynomial.X 0 := rfl
@[simp, grind =] theorem refTetraBaryPoly_two (K : Type*) [CommRing K] :
    refTetraBaryPoly K 2 = MvPolynomial.X 1 := rfl
@[simp, grind =] theorem refTetraBaryPoly_three (K : Type*) [CommRing K] :
    refTetraBaryPoly K 3 = MvPolynomial.X 2 := rfl
/-- Partition of unity for the barycentric coordinate polynomials on the reference tetrahedron. -/
@[simp, grind =] theorem sum_refTetraBaryPoly (K : Type*) [CommRing K] :
    ∑ r : Fin 4, refTetraBaryPoly K r = 1 := by
  rw [Fin.sum_univ_four]
  simp only [refTetraBaryPoly_zero, refTetraBaryPoly_one, refTetraBaryPoly_two,
    refTetraBaryPoly_three]
  ring
/-- Pointwise partition of unity for `PaperLib.FiniteElement.refTetraBaryPoly`. -/
theorem sum_eval_refTetraBaryPoly (K : Type*) [CommRing K] (x : Fin 3 → K) :
    ∑ r : Fin 4, MvPolynomial.eval x (refTetraBaryPoly K r) = 1 := by
  rw [← map_sum, sum_refTetraBaryPoly, map_one]
/-- Each barycentric coordinate polynomial has total degree at most `1`. -/
theorem totalDegree_refTetraBaryPoly_le (K : Type*) [CommRing K] (r : Fin 4) :
    (refTetraBaryPoly K r).totalDegree ≤ 1 := by
  have hX : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) K).totalDegree ≤ 1 := fun i ↦ by
    rcases subsingleton_or_nontrivial K with _ | _
    · simp [Subsingleton.elim (MvPolynomial.X i : MvPolynomial (Fin 3) K) 0]
    · exact (MvPolynomial.totalDegree_X i).le
  fin_cases r
  · change (refTetraBaryPoly K 0).totalDegree ≤ 1; rw [refTetraBaryPoly_zero]
    have h0 := (MvPolynomial.totalDegree_sub _ _).trans (max_le
      (by rw [MvPolynomial.totalDegree_one]; exact Nat.zero_le 1) (hX 0))
    exact (MvPolynomial.totalDegree_sub _ _).trans
      (max_le ((MvPolynomial.totalDegree_sub _ _).trans (max_le h0 (hX 1))) (hX 2))
  · exact hX 0
  · exact hX 1
  · exact hX 2
/-- Kronecker delta property `λ_a(V_b) = δ_{ab}` of the reference tetrahedron barycentric
coordinate polynomials at the reference vertices. -/
@[simp, grind =] theorem eval_refTetraBaryPoly_refTetraVertex (K : Type*) [CommRing K]
    (a b : Fin 4) :
    MvPolynomial.eval (refTetraVertex K b) (refTetraBaryPoly K a) = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [refTetraBaryPoly_zero, refTetraBaryPoly_one, refTetraBaryPoly_two,
      refTetraBaryPoly_three]
/-- Diagonal Kronecker delta evaluation `λ_a(V_a) = 1`. -/
theorem eval_refTetraBaryPoly_self (K : Type*) [CommRing K] (a : Fin 4) :
    MvPolynomial.eval (refTetraVertex K a) (refTetraBaryPoly K a) = 1 := by simp
/-- Off-diagonal Kronecker delta evaluation `λ_a(V_b) = 0` for `a ≠ b`. -/
theorem eval_refTetraBaryPoly_of_ne (K : Type*) [CommRing K] {a b : Fin 4} (hab : a ≠ b) :
    MvPolynomial.eval (refTetraVertex K b) (refTetraBaryPoly K a) = 0 := by simp [hab]
/-- Barycentric reconstruction identity `∑ r, λ_r(x) • V_r = x` on `Fin 3 → K`. -/
theorem sum_eval_refTetraBaryPoly_smul_refTetraVertex (K : Type*) [CommRing K] (x : Fin 3 → K) :
    ∑ r : Fin 4, MvPolynomial.eval x (refTetraBaryPoly K r) • refTetraVertex K r = x := by
  ext i; rw [Fin.sum_univ_four]; fin_cases i <;> simp
/-- Functoriality of `refTetraBaryPoly` under ring homomorphisms. -/
@[simp] theorem map_refTetraBaryPoly {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (r : Fin 4) :
    MvPolynomial.map f (refTetraBaryPoly K r) = refTetraBaryPoly L r := by
  fin_cases r <;> simp

end VerticesAndBarycentric

section ReferenceTetrahedronSet

/-- The unit reference tetrahedron `{(x, y, z) ∈ ℝ³ | 0 ≤ x, 0 ≤ y, 0 ≤ z, x + y + z ≤ 1}`. -/
@[expose] def refTetraSet : Set (Fin 3 → ℝ) :=
  {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 0 + p 1 + p 2 ≤ 1}
/-- Definitional formula for `PaperLib.FiniteElement.refTetraSet`. -/
theorem refTetraSet_def :
    refTetraSet = {p : Fin 3 → ℝ | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 0 + p 1 + p 2 ≤ 1} := rfl
@[grind =] theorem mem_refTetraSet_iff {p : Fin 3 → ℝ} :
    p ∈ refTetraSet ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 0 + p 1 + p 2 ≤ 1 := Iff.rfl

/-- Membership in `refTetraSet` is equivalent to nonnegativity of all four barycentric
coordinates. -/
theorem mem_refTetraSet_iff_baryPoly_nonneg {p : Fin 3 → ℝ} :
    p ∈ refTetraSet ↔ ∀ r : Fin 4, 0 ≤ MvPolynomial.eval p (refTetraBaryPoly ℝ r) := by
  have h4 : ∀ P : Fin 4 → Prop, (∀ r : Fin 4, P r) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := fun P ↦
    ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ r ↦ by fin_cases r <;> assumption⟩
  rw [mem_refTetraSet_iff, h4]
  simp only [refTetraBaryPoly_zero, refTetraBaryPoly_one, refTetraBaryPoly_two,
    refTetraBaryPoly_three, map_sub, map_one, MvPolynomial.eval_X]
  exact ⟨fun ⟨h0, h1, h2, _⟩ ↦ ⟨by linarith, h0, h1, h2⟩,
    fun ⟨_, h1, h2, h3⟩ ↦ ⟨h1, h2, h3, by linarith⟩⟩

/-- Every vertex of the reference tetrahedron belongs to `refTetraSet`. -/
theorem refTetraVertex_mem_refTetraSet (r : Fin 4) : refTetraVertex ℝ r ∈ refTetraSet := by
  fin_cases r <;> simp [mem_refTetraSet_iff]

/-- The unit reference tetrahedron `refTetraSet` is convex. -/
theorem convex_refTetraSet : Convex ℝ refTetraSet := by
  intro x hx y hy a b ha hb hab
  rw [mem_refTetraSet_iff] at hx hy ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_⟩
  have _hsum : a * x 0 + b * y 0 + (a * x 1 + b * y 1) + (a * x 2 + b * y 2) =
      a * (x 0 + x 1 + x 2) + b * (y 0 + y 1 + y 2) := by ring
  nlinarith

/-- Every barycentric coordinate of a point in `refTetraSet` lies in `[0, 1]`. -/
theorem eval_refTetraBaryPoly_mem_Icc_of_mem_refTetraSet {p : Fin 3 → ℝ}
    (hp : p ∈ refTetraSet) (r : Fin 4) :
    MvPolynomial.eval p (refTetraBaryPoly ℝ r) ∈ Set.Icc 0 1 := by
  have hnn := mem_refTetraSet_iff_baryPoly_nonneg.mp hp
  refine ⟨hnn r, ?_⟩
  rw [← sum_eval_refTetraBaryPoly ℝ p]
  exact Finset.single_le_sum (fun s _ ↦ hnn s) (Finset.mem_univ r)

/-- Face `F_r = {p ∈ refTetraSet | λ_r(p) = 0}` opposite vertex `V_r`. -/
@[expose] def refTetraFace (r : Fin 4) : Set (Fin 3 → ℝ) :=
  {p ∈ refTetraSet | MvPolynomial.eval p (refTetraBaryPoly ℝ r) = 0}
/-- Definitional formula for `PaperLib.FiniteElement.refTetraFace`. -/
theorem refTetraFace_def (r : Fin 4) :
    refTetraFace r = {p ∈ refTetraSet | MvPolynomial.eval p (refTetraBaryPoly ℝ r) = 0} := rfl
@[simp, grind =] theorem mem_refTetraFace_iff {r : Fin 4} {p : Fin 3 → ℝ} :
    p ∈ refTetraFace r ↔ p ∈ refTetraSet ∧ MvPolynomial.eval p (refTetraBaryPoly ℝ r) = 0 := Iff.rfl
/-- Every face is a subset of `refTetraSet`. -/
theorem refTetraFace_subset_refTetraSet (r : Fin 4) : refTetraFace r ⊆ refTetraSet :=
  fun _ hp ↦ hp.1
/-- Vertex `V_b` lies in face `F_a` if and only if `a ≠ b`. -/
theorem refTetraVertex_mem_refTetraFace_iff (a b : Fin 4) :
    refTetraVertex ℝ b ∈ refTetraFace a ↔ a ≠ b := by
  rw [mem_refTetraFace_iff, eval_refTetraBaryPoly_refTetraVertex]
  exact ⟨fun h hab ↦ by simp [hab] at h,
    fun hab ↦ ⟨refTetraVertex_mem_refTetraSet b, by simp [hab]⟩⟩
/-- Coordinate characterization of face `F_0` (`x + y + z = 1`). -/
theorem mem_refTetraFace_zero_iff {p : Fin 3 → ℝ} :
    p ∈ refTetraFace 0 ↔ p ∈ refTetraSet ∧ p 0 + p 1 + p 2 = 1 := by
  simp only [mem_refTetraFace_iff, refTetraBaryPoly_zero, map_sub, map_one, MvPolynomial.eval_X]
  exact ⟨fun ⟨hp, _h⟩ ↦ ⟨hp, by linarith⟩, fun ⟨hp, _h⟩ ↦ ⟨hp, by linarith⟩⟩
/-- Coordinate characterization of face `F_1` (`x = 0`). -/
theorem mem_refTetraFace_one_iff {p : Fin 3 → ℝ} :
    p ∈ refTetraFace 1 ↔ p ∈ refTetraSet ∧ p 0 = 0 := by simp
/-- Coordinate characterization of face `F_2` (`y = 0`). -/
theorem mem_refTetraFace_two_iff {p : Fin 3 → ℝ} :
    p ∈ refTetraFace 2 ↔ p ∈ refTetraSet ∧ p 1 = 0 := by simp
/-- Coordinate characterization of face `F_3` (`z = 0`). -/
theorem mem_refTetraFace_three_iff {p : Fin 3 → ℝ} :
    p ∈ refTetraFace 3 ↔ p ∈ refTetraSet ∧ p 2 = 0 := by simp
/-- Closed edge `E_{ab}` of the reference tetrahedron joining `V_a` and `V_b`. -/
@[expose] def refTetraEdge (a b : Fin 4) : Set (Fin 3 → ℝ) :=
  segment ℝ (refTetraVertex ℝ a) (refTetraVertex ℝ b)
/-- Definitional formula for `PaperLib.FiniteElement.refTetraEdge`. -/
theorem refTetraEdge_def (a b : Fin 4) :
    refTetraEdge a b = segment ℝ (refTetraVertex ℝ a) (refTetraVertex ℝ b) := rfl
/-- Symmetry `E_{ab} = E_{ba}` of reference tetrahedron edges. -/
theorem refTetraEdge_symm (a b : Fin 4) : refTetraEdge a b = refTetraEdge b a :=
  segment_symm ℝ (refTetraVertex ℝ a) (refTetraVertex ℝ b)
/-- Every edge is a subset of `refTetraSet`. -/
theorem refTetraEdge_subset_refTetraSet (a b : Fin 4) : refTetraEdge a b ⊆ refTetraSet :=
  convex_refTetraSet.segment_subset (refTetraVertex_mem_refTetraSet a)
    (refTetraVertex_mem_refTetraSet b)
/-- Endpoint `V_a` lies on edge `E_{ab}`. -/
theorem left_mem_refTetraEdge (a b : Fin 4) : refTetraVertex ℝ a ∈ refTetraEdge a b :=
  left_mem_segment ℝ (refTetraVertex ℝ a) (refTetraVertex ℝ b)
/-- Endpoint `V_b` lies on edge `E_{ab}`. -/
theorem right_mem_refTetraEdge (a b : Fin 4) : refTetraVertex ℝ b ∈ refTetraEdge a b :=
  right_mem_segment ℝ (refTetraVertex ℝ a) (refTetraVertex ℝ b)
/-- The midpoint of `V_a` and `V_b` lies on edge `E_{ab}`. -/
theorem midpoint_mem_refTetraEdge (a b : Fin 4) :
    midpoint ℝ (refTetraVertex ℝ a) (refTetraVertex ℝ b) ∈ refTetraEdge a b :=
  midpoint_mem_segment (refTetraVertex ℝ a) (refTetraVertex ℝ b)

private lemma eval_refTetraBaryPoly_affine_comb (u v : ℝ) (huv : u + v = 1)
    (x y : Fin 3 → ℝ) (r : Fin 4) :
    MvPolynomial.eval (u • x + v • y) (refTetraBaryPoly ℝ r) =
      u * MvPolynomial.eval x (refTetraBaryPoly ℝ r) +
        v * MvPolynomial.eval y (refTetraBaryPoly ℝ r) := by
  fin_cases r
  · change MvPolynomial.eval (u • x + v • y) (refTetraBaryPoly ℝ 0) =
      u * MvPolynomial.eval x (refTetraBaryPoly ℝ 0) +
        v * MvPolynomial.eval y (refTetraBaryPoly ℝ 0)
    simp only [refTetraBaryPoly_zero, map_sub, map_one, MvPolynomial.eval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -huv
  · simp
  · simp
  · simp

private lemma fin_four_sum_eq_add_of_ne {M : Type*} [AddCommMonoid M] {a b : Fin 4}
    (hab : a ≠ b) (f : Fin 4 → M) (hf : ∀ r, r ≠ a → r ≠ b → f r = 0) :
    ∑ r : Fin 4, f r = f a + f b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
  have h0 : ∑ r ∈ (Finset.univ.erase a).erase b, f r = 0 :=
    Finset.sum_eq_zero fun r hr ↦ hf r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      (Finset.mem_erase.mp hr).1
  rw [h0, add_zero]

/-- Barycentric characterization of an edge `E_{ab}` (`a ≠ b`) as the intersection of `refTetraSet`
with the two faces opposite vertices `r ≠ a, b`. -/
theorem mem_refTetraEdge_iff_baryPoly {a b : Fin 4} (hab : a ≠ b) {p : Fin 3 → ℝ} :
    p ∈ refTetraEdge a b ↔ p ∈ refTetraSet ∧
      ∀ r : Fin 4, r ≠ a → r ≠ b → MvPolynomial.eval p (refTetraBaryPoly ℝ r) = 0 := by
  constructor
  · rintro ⟨u, v, hu, hv, huv, rfl⟩
    refine ⟨convex_refTetraSet (refTetraVertex_mem_refTetraSet a)
      (refTetraVertex_mem_refTetraSet b) hu hv huv, fun r hra hrb ↦ ?_⟩
    rw [eval_refTetraBaryPoly_affine_comb u v huv, eval_refTetraBaryPoly_of_ne ℝ hra,
      eval_refTetraBaryPoly_of_ne ℝ hrb, mul_zero, mul_zero, add_zero]
  · rintro ⟨hp, hzero⟩
    let u : ℝ := MvPolynomial.eval p (refTetraBaryPoly ℝ a)
    let v : ℝ := MvPolynomial.eval p (refTetraBaryPoly ℝ b)
    have hnn := mem_refTetraSet_iff_baryPoly_nonneg.mp hp
    have hsum : u + v = 1 :=
      (fin_four_sum_eq_add_of_ne hab (fun r ↦ MvPolynomial.eval p (refTetraBaryPoly ℝ r))
        hzero).symm.trans (sum_eval_refTetraBaryPoly ℝ p)
    have hcomb : u • refTetraVertex ℝ a + v • refTetraVertex ℝ b = p :=
      (fin_four_sum_eq_add_of_ne hab
        (fun r ↦ MvPolynomial.eval p (refTetraBaryPoly ℝ r) • refTetraVertex ℝ r)
        fun r hra hrb ↦ by rw [hzero r hra hrb, zero_smul]).symm.trans
        (sum_eval_refTetraBaryPoly_smul_refTetraVertex ℝ p)
    exact ⟨u, v, hnn a, hnn b, hsum, hcomb⟩

/-- Edge `E_{ab}` lies in face `F_r` whenever `r ≠ a` and `r ≠ b`. -/
theorem refTetraEdge_subset_refTetraFace {a b r : Fin 4} (hab : a ≠ b) (hra : r ≠ a)
    (hrb : r ≠ b) : refTetraEdge a b ⊆ refTetraFace r := fun _ hp ↦
  let h := (mem_refTetraEdge_iff_baryPoly hab).mp hp
  ⟨h.1, h.2 r hra hrb⟩

/-- Canonical enumeration of the six edges `(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)` of the
reference tetrahedron. -/
@[expose] def refTetraEdgePairs : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (1, 2) | 4 => (1, 3) | 5 => (2, 3)
/-- Definitional formula for `PaperLib.FiniteElement.refTetraEdgePairs`. -/
theorem refTetraEdgePairs_def (e : Fin 6) :
    refTetraEdgePairs e = match e with
      | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3)
      | 3 => (1, 2) | 4 => (1, 3) | 5 => (2, 3) := by
  fin_cases e <;> rfl
/-- Each canonical edge pair in `refTetraEdgePairs` has distinct endpoints. -/
theorem refTetraEdgePairs_ne (e : Fin 6) : (refTetraEdgePairs e).1 ≠ (refTetraEdgePairs e).2 := by
  fin_cases e <;> decide
/-- The six edges of the reference tetrahedron indexed by `Fin 6`. -/
@[expose] def refTetraEdges (e : Fin 6) : Set (Fin 3 → ℝ) :=
  refTetraEdge (refTetraEdgePairs e).1 (refTetraEdgePairs e).2
/-- Definitional formula for `PaperLib.FiniteElement.refTetraEdges`. -/
theorem refTetraEdges_def (e : Fin 6) :
    refTetraEdges e = refTetraEdge (refTetraEdgePairs e).1 (refTetraEdgePairs e).2 := rfl

end ReferenceTetrahedronSet

end FiniteElement

/-! ### 2. Degree-`d` Univariate-to-CommRing Homogenization -/

section

open _root_.Polynomial

namespace Polynomial

section HomogenizeDegSemiring

variable {K R : Type*} [CommSemiring K] [CommSemiring R] [Algebra K R]

/-- Degree-`d` homogenization of `P : K[X]` evaluated at `(u, v)` in a commutative `K`-algebra `R`:
`∑ m ∈ Finset.range (d + 1), algebraMap K R (P.coeff m) * u ^ m * v ^ (d - m)`. -/
@[expose] def homogenizeDeg (d : ℕ) (P : K[X]) (u v : R) : R :=
  ∑ m ∈ Finset.range (d + 1), algebraMap K R (P.coeff m) * u ^ m * v ^ (d - m)

/-- Definitional expansion of `PaperLib.Polynomial.homogenizeDeg`. -/
theorem homogenizeDeg_def (d : ℕ) (P : K[X]) (u v : R) :
    homogenizeDeg d P u v =
      ∑ m ∈ Finset.range (d + 1), algebraMap K R (P.coeff m) * u ^ m * v ^ (d - m) := rfl

/-- Bridge connecting `PaperLib.Polynomial.homogenizeDeg` to Mathlib's `Polynomial.homogenize`:
`homogenizeDeg d P u v = MvPolynomial.aeval ![u, v] (Polynomial.homogenize P d)`. -/
theorem homogenizeDeg_eq_aeval_homogenize (d : ℕ) (P : K[X]) (u v : R) :
    homogenizeDeg d P u v = MvPolynomial.aeval ![u, v] (_root_.Polynomial.homogenize P d) := by
  rw [homogenizeDeg_def, aeval_homogenize_eq_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem homogenizeDeg_zero_deg (P : K[X]) (u v : R) :
    homogenizeDeg 0 P u v = algebraMap K R (P.coeff 0) := by simp [homogenizeDeg_def]
@[simp, grind =] theorem homogenizeDeg_zero (d : ℕ) (u v : R) :
    homogenizeDeg d (0 : K[X]) u v = 0 := by simp [homogenizeDeg_def]
@[simp, grind =] theorem homogenizeDeg_C (d : ℕ) (c : K) (u v : R) :
    homogenizeDeg d (C c) u v = algebraMap K R c * v ^ d := by
  rw [homogenizeDeg_eq_aeval_homogenize, homogenize_C, map_mul, MvPolynomial.aeval_C,
    map_pow, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
@[simp, grind =] theorem homogenizeDeg_one (d : ℕ) (u v : R) :
    homogenizeDeg d (1 : K[X]) u v = v ^ d := by
  rw [← map_one C, homogenizeDeg_C, map_one, one_mul]
@[simp, grind =] theorem homogenizeDeg_X_pow (d : ℕ) {m : ℕ} (hm : m ≤ d) (u v : R) :
    homogenizeDeg d (X ^ m : K[X]) u v = u ^ m * v ^ (d - m) := by
  rw [homogenizeDeg_eq_aeval_homogenize, homogenize_X_pow hm, map_mul, map_pow, map_pow,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
@[simp, grind =] theorem homogenizeDeg_X {d : ℕ} (hd : 1 ≤ d) (u v : R) :
    homogenizeDeg d (X : K[X]) u v = u * v ^ (d - 1) := by
  simpa using homogenizeDeg_X_pow d hd u v
/-- Successor-degree specialization `homogenizeDeg (d + 1) (X : K[X]) u v = u * v ^ d`. -/
theorem homogenizeDeg_X_succ (d : ℕ) (u v : R) :
    homogenizeDeg (d + 1) (X : K[X]) u v = u * v ^ d := by simp
@[simp, grind =] theorem homogenizeDeg_add (d : ℕ) (P Q : K[X]) (u v : R) :
    homogenizeDeg d (P + Q) u v = homogenizeDeg d P u v + homogenizeDeg d Q u v := by
  simp only [homogenizeDeg_eq_aeval_homogenize, homogenize_add, map_add]
@[simp, grind =] theorem homogenizeDeg_smul (d : ℕ) (c : K) (P : K[X]) (u v : R) :
    homogenizeDeg d (c • P) u v = c • homogenizeDeg d P u v := by
  simp only [homogenizeDeg_eq_aeval_homogenize, homogenize_smul, map_smul]

/-- Scaling by a constant polynomial `C c * P` under `homogenizeDeg`. -/
theorem homogenizeDeg_C_mul (d : ℕ) (c : K) (P : K[X]) (u v : R) :
    homogenizeDeg d (C c * P) u v = algebraMap K R c * homogenizeDeg d P u v := by
  rw [← smul_eq_C_mul, homogenizeDeg_smul, Algebra.smul_def]

/-- Multiplicativity of `homogenizeDeg`: if `P.natDegree ≤ m` and `Q.natDegree ≤ n`, then
`homogenizeDeg (m + n) (P * Q) u v = homogenizeDeg m P u v * homogenizeDeg n Q u v`. -/
theorem homogenizeDeg_mul {m n : ℕ} {P Q : K[X]} (hm : P.natDegree ≤ m) (hn : Q.natDegree ≤ n)
    (u v : R) :
    homogenizeDeg (m + n) (P * Q) u v = homogenizeDeg m P u v * homogenizeDeg n Q u v := by
  rw [homogenizeDeg_eq_aeval_homogenize, homogenizeDeg_eq_aeval_homogenize,
    homogenizeDeg_eq_aeval_homogenize, homogenize_mul P Q hm hn, map_mul]

/-- Evaluating `homogenizeDeg d P u 1` recovers `Polynomial.aeval u P` when `P.natDegree ≤ d`. -/
theorem homogenizeDeg_one_right {d : ℕ} {P : K[X]} (hd : P.natDegree ≤ d) (u : R) :
    homogenizeDeg d P u 1 = aeval u P := by
  rw [homogenizeDeg_eq_aeval_homogenize, aeval_homogenize_of_eq_one hd ![u, 1] rfl,
    Matrix.cons_val_zero]

/-- Evaluating `homogenizeDeg d P 0 v` isolates the constant-term contribution. -/
theorem homogenizeDeg_zero_left (d : ℕ) (P : K[X]) (v : R) :
    homogenizeDeg d P 0 v = algebraMap K R (P.coeff 0) * v ^ d := by
  rw [homogenizeDeg_def, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm0; simp [zero_pow hm0]
  · simp

/-- Evaluating `homogenizeDeg d P u 0` isolates the degree-`d` coefficient contribution. -/
theorem homogenizeDeg_zero_right (d : ℕ) (P : K[X]) (u : R) :
    homogenizeDeg d P u 0 = algebraMap K R (P.coeff d) * u ^ d := by
  rw [homogenizeDeg_eq_aeval_homogenize, aeval_homogenize_of_eq_zero P d ![u, 0] rfl,
    Matrix.cons_val_zero]

/-- For `0 < d`, `homogenizeDeg d P 0 0 = 0`. -/
theorem homogenizeDeg_zero_zero {d : ℕ} (hd : 0 < d) (P : K[X]) :
    homogenizeDeg d P (0 : R) 0 = 0 := by
  rw [homogenizeDeg_zero_right, zero_pow hd.ne', mul_zero]

/-- Homogeneity under simultaneous scaling:
`homogenizeDeg d P (c * u) (c * v) = c ^ d * homogenizeDeg d P u v`. -/
theorem homogenizeDeg_scale (d : ℕ) (P : K[X]) (c u v : R) :
    homogenizeDeg d P (c * u) (c * v) = c ^ d * homogenizeDeg d P u v := by
  rw [homogenizeDeg_def, homogenizeDeg_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hpow : c ^ m * c ^ (d - m) = c ^ d := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
  rw [mul_pow, mul_pow, ← hpow]; ring

/-- Evaluating `homogenizeDeg d P (algebraMap K R c * v) v` equals
`algebraMap K R (P.eval c) * v ^ d` whenever `P.natDegree ≤ d` (no nonzero assumption on `v`). -/
theorem homogenizeDeg_algebraMap_mul_self {d : ℕ} {P : K[X]} (hd : P.natDegree ≤ d) (c : K)
    (v : R) :
    homogenizeDeg d P (algebraMap K R c * v) v = algebraMap K R (P.eval c) * v ^ d := by
  rw [homogenizeDeg_def, eval_eq_sum_range' (Nat.lt_succ_iff.mpr hd), map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hv : v ^ m * v ^ (d - m) = v ^ d := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
  rw [mul_pow, ← map_pow, mul_assoc, mul_assoc, ← hv]
  simp only [map_mul]; ring

/-- Evaluating `homogenizeDeg d P v v` equals `algebraMap K R (P.eval 1) * v ^ d` when
`P.natDegree ≤ d`. -/
theorem homogenizeDeg_self_self {d : ℕ} {P : K[X]} (hd : P.natDegree ≤ d) (v : R) :
    homogenizeDeg d P v v = algebraMap K R (P.eval 1) * v ^ d := by
  simpa using homogenizeDeg_algebraMap_mul_self hd 1 v

/-- `K`-algebra homomorphisms commute with `PaperLib.Polynomial.homogenizeDeg`. -/
theorem map_homogenizeDeg {S : Type*} [CommSemiring S] [Algebra K S] (φ : R →ₐ[K] S)
    (d : ℕ) (P : K[X]) (u v : R) :
    φ (homogenizeDeg d P u v) = homogenizeDeg d P (φ u) (φ v) := by
  simp only [homogenizeDeg_def, map_sum, map_mul, map_pow, AlgHom.commutes]

/-- Coefficient ring homomorphisms commute with `PaperLib.Polynomial.homogenizeDeg`. -/
theorem homogenizeDeg_map {L : Type*} [CommSemiring L] (f : K →+* L) (d : ℕ) (P : K[X])
    (u v : L) :
    homogenizeDeg d (P.map f) u v =
      MvPolynomial.eval ![u, v] ((_root_.Polynomial.homogenize P d).map f) := by
  rw [← homogenize_map, homogenizeDeg_eq_aeval_homogenize]
  exact congrArg (fun φ : MvPolynomial (Fin 2) L →+* L ↦ φ _) (MvPolynomial.coe_aeval_eq_eval _)

end HomogenizeDegSemiring

section HomogenizeDegRing

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]

@[simp, grind =] theorem homogenizeDeg_neg (d : ℕ) (P : K[X]) (u v : R) :
    homogenizeDeg d (-P) u v = -homogenizeDeg d P u v := by
  simp only [homogenizeDeg_eq_aeval_homogenize, homogenize_neg, map_neg]

@[simp, grind =] theorem homogenizeDeg_sub (d : ℕ) (P Q : K[X]) (u v : R) :
    homogenizeDeg d (P - Q) u v = homogenizeDeg d P u v - homogenizeDeg d Q u v := by
  simp only [homogenizeDeg_eq_aeval_homogenize, homogenize_sub, map_sub]

/-- Evaluating `homogenizeDeg d P (-v) v` equals `algebraMap K R (P.eval (-1)) * v ^ d` when
`P.natDegree ≤ d`. -/
theorem homogenizeDeg_neg_self {d : ℕ} {P : K[X]} (hd : P.natDegree ≤ d) (v : R) :
    homogenizeDeg d P (-v) v = algebraMap K R (P.eval (-1)) * v ^ d := by
  simpa [map_neg, map_one] using homogenizeDeg_algebraMap_mul_self hd (-1 : K) v

/-- General homogenized linear-factor extraction: if `P = C c * (X - C a) * Q` with
`Q.natDegree ≤ d`, then
`homogenizeDeg (d + 1) P u v =
  algebraMap K R c * (u - algebraMap K R a * v) * homogenizeDeg d Q u v`. -/
theorem homogenizeDeg_succ_C_mul_X_sub_C_mul {d : ℕ} {P Q : K[X]} (c a : K)
    (hQ : Q.natDegree ≤ d) (hP : P = C c * (X - C a) * Q) (u v : R) :
    homogenizeDeg (d + 1) P u v =
      algebraMap K R c * (u - algebraMap K R a * v) * homogenizeDeg d Q u v := by
  have hdeg : (C c * (X - C a)).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le a)
  rw [hP, add_comm d 1, homogenizeDeg_mul hdeg hQ, homogenizeDeg_C_mul, homogenizeDeg_sub,
    homogenizeDeg_X le_rfl, homogenizeDeg_C]
  simp

/-- Homogenized endpoint factorization for `(X - 1)`: if `P = C c * (X - 1) * Q` with
`Q.natDegree ≤ d`, then
`homogenizeDeg (d + 1) P u v = algebraMap K R c * (u - v) * homogenizeDeg d Q u v`. -/
theorem homogenizeDeg_succ_C_mul_X_sub_one_mul {d : ℕ} {P Q : K[X]} (c : K)
    (hQ : Q.natDegree ≤ d) (hP : P = C c * (X - 1) * Q) (u v : R) :
    homogenizeDeg (d + 1) P u v = algebraMap K R c * (u - v) * homogenizeDeg d Q u v := by
  simpa using homogenizeDeg_succ_C_mul_X_sub_C_mul c (1 : K) hQ (by simpa using hP) u v
/-- Homogenized endpoint factorization for `(X + 1)`: if `P = C c * (X + 1) * Q` with
`Q.natDegree ≤ d`, then
`homogenizeDeg (d + 1) P u v = algebraMap K R c * (u + v) * homogenizeDeg d Q u v`. -/
theorem homogenizeDeg_succ_C_mul_X_add_one_mul {d : ℕ} {P Q : K[X]} (c : K)
    (hQ : Q.natDegree ≤ d) (hP : P = C c * (X + 1) * Q) (u v : R) :
    homogenizeDeg (d + 1) P u v = algebraMap K R c * (u + v) * homogenizeDeg d Q u v := by
  simpa [sub_eq_add_neg] using
    homogenizeDeg_succ_C_mul_X_sub_C_mul c (-1 : K) hQ (by simpa [sub_eq_add_neg] using hP) u v
/-- Homogenized endpoint factorization for `(X - 1) * Q` without leading scalar. -/
theorem homogenizeDeg_succ_X_sub_one_mul {d : ℕ} {P Q : K[X]} (hQ : Q.natDegree ≤ d)
    (hP : P = (X - 1) * Q) (u v : R) :
    homogenizeDeg (d + 1) P u v = (u - v) * homogenizeDeg d Q u v := by
  simpa using homogenizeDeg_succ_C_mul_X_sub_one_mul (1 : K) hQ (by simpa using hP) u v
/-- Homogenized endpoint factorization for `(X + 1) * Q` without leading scalar. -/
theorem homogenizeDeg_succ_X_add_one_mul {d : ℕ} {P Q : K[X]} (hQ : Q.natDegree ≤ d)
    (hP : P = (X + 1) * Q) (u v : R) :
    homogenizeDeg (d + 1) P u v = (u + v) * homogenizeDeg d Q u v := by
  simpa using homogenizeDeg_succ_C_mul_X_add_one_mul (1 : K) hQ (by simpa using hP) u v
/-- Homogenized joint endpoint factorization for `(X - 1) * (X + 1) * Q`. -/
theorem homogenizeDeg_add_two_X_sub_one_mul_X_add_one_mul {d : ℕ} {P Q : K[X]}
    (hQ : Q.natDegree ≤ d) (hP : P = (X - 1) * (X + 1) * Q) (u v : R) :
    homogenizeDeg (d + 2) P u v = (u - v) * (u + v) * homogenizeDeg d Q u v := by
  have h1 : ((X + 1 : K[X])).natDegree ≤ 1 := by
    simpa [sub_eq_add_neg] using natDegree_X_sub_C_le (-1 : K)
  have hdegQ : ((X + 1) * Q).natDegree ≤ d + 1 :=
    natDegree_mul_le.trans ((add_le_add h1 hQ).trans (by omega))
  rw [show d + 2 = (d + 1) + 1 by omega,
    homogenizeDeg_succ_X_sub_one_mul hdegQ (by rw [hP, mul_assoc]),
    homogenizeDeg_succ_X_add_one_mul hQ rfl]
  ring

end HomogenizeDegRing

section RationalClearing

/-- **Rational clearing bridge** in a semifield algebra: if `P.natDegree ≤ d` and `v ≠ 0`, then
`homogenizeDeg d P u v = v ^ d * Polynomial.aeval (u / v) P`. -/
theorem homogenizeDeg_eq_pow_mul_aeval_div {K R : Type*} [CommSemiring K] [Semifield R]
    [Algebra K R] {d : ℕ} {P : K[X]} (hd : P.natDegree ≤ d) {u v : R} (hv : v ≠ 0) :
    homogenizeDeg d P u v = v ^ d * aeval (u / v) P := by
  rw [homogenizeDeg_eq_aeval_homogenize, aeval_homogenize hd ![u, v] hv]
  simp [mul_comm]
/-- **Rational clearing bridge** over a semifield `K`: if `P.natDegree ≤ d` and `v ≠ 0`, then
`homogenizeDeg d P u v = v ^ d * P.eval (u / v)`. -/
theorem homogenizeDeg_eq_pow_mul_eval_div {K : Type*} [Semifield K] {d : ℕ} {P : K[X]}
    (hd : P.natDegree ≤ d) {u v : K} (hv : v ≠ 0) :
    homogenizeDeg d P u v = v ^ d * P.eval (u / v) := by
  simpa using homogenizeDeg_eq_pow_mul_aeval_div hd hv

end RationalClearing

end Polynomial

end

namespace MvPolynomial

open _root_.MvPolynomial
open scoped _root_.Polynomial

section HomogenizeDegCompat

/-- Pointwise `MvPolynomial.eval` compatibility for `PaperLib.Polynomial.homogenizeDeg`. -/
@[simp] theorem eval_homogenizeDeg {K σ : Type*} [CommSemiring K] (d : ℕ) (P : K[X])
    (u v : MvPolynomial σ K) (x : σ → K) :
    eval x (Polynomial.homogenizeDeg d P u v) =
      Polynomial.homogenizeDeg d P (eval x u) (eval x v) := by
  rw [← coe_aeval_eq_eval]
  exact Polynomial.map_homogenizeDeg (aeval x) d P u v
/-- Total degree bound for `PaperLib.Polynomial.homogenizeDeg` when both arguments have total
degree at most `1`. -/
theorem totalDegree_homogenizeDeg_le {K σ : Type*} [CommSemiring K] (d : ℕ) (P : K[X])
    {u v : MvPolynomial σ K} (hu : u.totalDegree ≤ 1) (hv : v.totalDegree ≤ 1) :
    (Polynomial.homogenizeDeg d P u v).totalDegree ≤ d := by
  rw [Polynomial.homogenizeDeg_def]
  refine totalDegree_finsetSum_le fun m hm ↦ ?_
  have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have h1 : (algebraMap K (MvPolynomial σ K) (P.coeff m) * u ^ m).totalDegree ≤ m := by
    refine (totalDegree_mul _ _).trans ?_
    rw [algebraMap_eq, totalDegree_C, zero_add]
    exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left m hu)
  have h2 : (v ^ (d - m)).totalDegree ≤ d - m :=
    (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d - m) hv)
  exact (totalDegree_mul _ _).trans ((add_le_add h1 h2).trans (by omega))

end HomogenizeDegCompat

/-! ### 3. Generalized Trivariate Koornwinder Polynomials -/

section KoornwinderDef

variable (K : Type*) [Field K] [CharZero K]

/-- Generalized trivariate Koornwinder polynomial `𝒥_{i,j,k}^{α}(X₀, X₁, X₂)` over a
characteristic-zero field `K` in cleared polynomial form. -/
@[expose] def tetraKoornwinderPoly (α : Fin 4 → K) (i j k : ℕ) : MvPolynomial (Fin 3) K :=
  Polynomial.homogenizeDeg i (Polynomial.genJacobiPoly K (α 0) (α 1) i)
      (C 2 * X 0 - (1 - X 1 - X 2)) (1 - X 1 - X 2) *
    Polynomial.homogenizeDeg j
      (Polynomial.genJacobiPoly K (2 * (i : K) + α 0 + α 1 + 1) (α 2) j)
      (C 2 * X 1 - (1 - X 2)) (1 - X 2) *
    _root_.Polynomial.aeval (C (2 : K) * X 2 - 1)
      (Polynomial.genJacobiPoly K (2 * (i : K) + 2 * (j : K) + α 0 + α 1 + α 2 + 2) (α 3) k)
/-- Definitional expansion of `PaperLib.MvPolynomial.tetraKoornwinderPoly`. -/
theorem tetraKoornwinderPoly_def (α : Fin 4 → K) (i j k : ℕ) :
    tetraKoornwinderPoly K α i j k =
      Polynomial.homogenizeDeg i (Polynomial.genJacobiPoly K (α 0) (α 1) i)
          (C 2 * X 0 - (1 - X 1 - X 2)) (1 - X 1 - X 2) *
        Polynomial.homogenizeDeg j
          (Polynomial.genJacobiPoly K (2 * (i : K) + α 0 + α 1 + 1) (α 2) j)
          (C 2 * X 1 - (1 - X 2)) (1 - X 2) *
        _root_.Polynomial.aeval (C (2 : K) * X 2 - 1)
          (Polynomial.genJacobiPoly K (2 * (i : K) + 2 * (j : K) + α 0 + α 1 + α 2 + 2)
            (α 3) k) := rfl
@[simp] theorem tetraKoornwinderPoly_zero_zero_zero (α : Fin 4 → K) :
    tetraKoornwinderPoly K α 0 0 0 = 1 := by simp [tetraKoornwinderPoly_def]
/-- Low-degree Koornwinder formula at `α = -1` and `(0, 0, 0)`: `𝒥_{0,0,0}^{-1} = 1`. -/
theorem tetraKoornwinderPoly_neg_one_zero_zero_zero :
    tetraKoornwinderPoly K (fun _ ↦ -1) 0 0 0 = 1 := tetraKoornwinderPoly_zero_zero_zero K _
/-- Low-degree Koornwinder formula at `α = -1` and `(1, 0, 0)`:
`𝒥_{1,0,0}^{-1} = 2 X₀ + X₁ + X₂ - 1`. -/
theorem tetraKoornwinderPoly_neg_one_one_zero_zero :
    tetraKoornwinderPoly K (fun _ ↦ -1) 1 0 0 = C 2 * X 0 + X 1 + X 2 - 1 := by
  rw [tetraKoornwinderPoly_def]
  simp only [Polynomial.genJacobiPoly_one_neg_one, Polynomial.genJacobiPoly_zero,
    Polynomial.homogenizeDeg_X_succ, pow_zero, mul_one, Polynomial.homogenizeDeg_zero_deg,
    AddMonoidAlgebra.coeff_one_zero, map_one]
  ring
/-- Low-degree Koornwinder formula at `α = -1` and `(0, 1, 0)`:
`𝒥_{0,1,0}^{-1} = 2 X₁ + X₂ - 1`. -/
theorem tetraKoornwinderPoly_neg_one_zero_one_zero :
    tetraKoornwinderPoly K (fun _ ↦ -1) 0 1 0 = C 2 * X 1 + X 2 - 1 := by
  rw [tetraKoornwinderPoly_def]
  have hp2 : (2 * ((0 : ℕ) : K) + (-1 : K) + (-1 : K) + 1) = -1 := by ring
  rw [hp2, Polynomial.genJacobiPoly_zero, Polynomial.genJacobiPoly_one_neg_one,
    Polynomial.genJacobiPoly_zero]
  simp only [Polynomial.homogenizeDeg_zero_deg, AddMonoidAlgebra.coeff_one_zero, map_one, one_mul,
    Polynomial.homogenizeDeg_X_succ, pow_zero, mul_one]
  ring
/-- Low-degree Koornwinder formula at `α = -1` and `(0, 0, 1)`:
`𝒥_{0,0,1}^{-1} = 2 X₂ - 1`. -/
theorem tetraKoornwinderPoly_neg_one_zero_zero_one :
    tetraKoornwinderPoly K (fun _ ↦ -1) 0 0 1 = C 2 * X 2 - 1 := by
  rw [tetraKoornwinderPoly_def]
  have hp3 : (2 * ((0 : ℕ) : K) + 2 * ((0 : ℕ) : K) + (-1 : K) + (-1 : K) + (-1 : K) + 2) = -1 := by
    ring
  rw [hp3, Polynomial.genJacobiPoly_zero, Polynomial.genJacobiPoly_zero,
    Polynomial.genJacobiPoly_one_neg_one]
  simp only [Polynomial.homogenizeDeg_zero_deg, AddMonoidAlgebra.coeff_one_zero, map_one, one_mul,
    _root_.Polynomial.aeval_X]

end KoornwinderDef

private lemma map_homogenizeDeg_mv {K L σ : Type*} [CommSemiring K] [CommSemiring L]
    (f : K →+* L) (d : ℕ) (P : K[X]) (u v : MvPolynomial σ K) :
    map f (Polynomial.homogenizeDeg d P u v) =
      Polynomial.homogenizeDeg d (P.map f) (map f u) (map f v) := by
  simp only [Polynomial.homogenizeDeg_def, map_sum, map_mul, map_pow, algebraMap_eq, map_C,
    _root_.Polynomial.coeff_map]

/-- Functoriality of `tetraKoornwinderPoly` under ring homomorphisms between characteristic-zero
fields. -/
@[simp] theorem map_tetraKoornwinderPoly {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) (α : Fin 4 → K) (i j k : ℕ) :
    map f (tetraKoornwinderPoly K α i j k) = tetraKoornwinderPoly L (f ∘ α) i j k := by
  rw [tetraKoornwinderPoly_def, tetraKoornwinderPoly_def, map_mul, map_mul,
    ← Polynomial.homogenizeDeg_one_right (Polynomial.natDegree_genJacobiPoly_le K _ _ k),
    ← Polynomial.homogenizeDeg_one_right (Polynomial.natDegree_genJacobiPoly_le L _ _ k)]
  simp only [map_homogenizeDeg_mv, Polynomial.map_genJacobiPoly, map_sub, map_mul, map_one, map_X,
    map_ofNat, map_add, map_natCast]
  rfl

section EvaluationBridge

variable (K : Type*) [Field K] [CharZero K]

omit [CharZero K] in
private lemma eval_aeval_poly {σ : Type*} (x : σ → K) (q : MvPolynomial σ K) (P : K[X]) :
    eval x (_root_.Polynomial.aeval q P) = P.eval (eval x q) := by
  simp [_root_.Polynomial.aeval_eq_sum_range, _root_.Polynomial.eval_eq_sum_range]

/-- General pointwise evaluation of `tetraKoornwinderPoly` in terms of
`PaperLib.Polynomial.homogenizeDeg`, valid at all points including the planes `1 - x 1 - x 2 = 0`
and `1 - x 2 = 0`. -/
theorem eval_tetraKoornwinderPoly (α : Fin 4 → K) (i j k : ℕ) (x : Fin 3 → K) :
    eval x (tetraKoornwinderPoly K α i j k) =
      Polynomial.homogenizeDeg i (Polynomial.genJacobiPoly K (α 0) (α 1) i)
          (2 * x 0 - (1 - x 1 - x 2)) (1 - x 1 - x 2) *
        Polynomial.homogenizeDeg j
          (Polynomial.genJacobiPoly K (2 * (i : K) + α 0 + α 1 + 1) (α 2) j)
          (2 * x 1 - (1 - x 2)) (1 - x 2) *
        (Polynomial.genJacobiPoly K (2 * (i : K) + 2 * (j : K) + α 0 + α 1 + α 2 + 2)
          (α 3) k).eval (2 * x 2 - 1) := by
  rw [tetraKoornwinderPoly_def, map_mul, map_mul, eval_homogenizeDeg, eval_homogenizeDeg,
    eval_aeval_poly]
  simp

/-- **Rational evaluation bridge**: whenever `1 - x 1 - x 2 ≠ 0` and `1 - x 2 ≠ 0`,
`MvPolynomial.eval x (tetraKoornwinderPoly K α i j k)` equals the classical rational Koornwinder
product formula. -/
theorem eval_tetraKoornwinderPoly_of_ne_zero (α : Fin 4 → K) (i j k : ℕ) {x : Fin 3 → K}
    (hx12 : 1 - x 1 - x 2 ≠ 0) (hx2 : 1 - x 2 ≠ 0) :
    eval x (tetraKoornwinderPoly K α i j k) =
      (1 - x 1 - x 2) ^ i *
          (Polynomial.genJacobiPoly K (α 0) (α 1) i).eval (2 * x 0 / (1 - x 1 - x 2) - 1) *
        (1 - x 2) ^ j *
          (Polynomial.genJacobiPoly K (2 * (i : K) + α 0 + α 1 + 1) (α 2) j).eval
            (2 * x 1 / (1 - x 2) - 1) *
        (Polynomial.genJacobiPoly K (2 * (i : K) + 2 * (j : K) + α 0 + α 1 + α 2 + 2)
          (α 3) k).eval (2 * x 2 - 1) := by
  rw [eval_tetraKoornwinderPoly,
    Polynomial.homogenizeDeg_eq_pow_mul_eval_div
      (Polynomial.natDegree_genJacobiPoly_le K (α 0) (α 1) i) hx12,
    Polynomial.homogenizeDeg_eq_pow_mul_eval_div
      (Polynomial.natDegree_genJacobiPoly_le K (2 * (i : K) + α 0 + α 1 + 1) (α 2) j) hx2]
  have harg1 : (2 * x 0 - (1 - x 1 - x 2)) / (1 - x 1 - x 2) = 2 * x 0 / (1 - x 1 - x 2) - 1 := by
    field_simp [hx12]
  have harg2 : (2 * x 1 - (1 - x 2)) / (1 - x 2) = 2 * x 1 / (1 - x 2) - 1 := by
    field_simp [hx2]
  rw [harg1, harg2]
  ring

end EvaluationBridge

section SupportHelpers

variable {K : Type*} [CommRing K]

private lemma totalDegree_linear_le {a : K} {b c d : MvPolynomial (Fin 3) K}
    (hb : b.totalDegree ≤ 1) (hc : c.totalDegree ≤ 1) (hd : d.totalDegree ≤ 1) :
    (C a * b - (1 - c - d)).totalDegree ≤ 1 := by
  have hC1 : (1 : MvPolynomial (Fin 3) K).totalDegree ≤ 1 := by
    rw [totalDegree_one]; exact Nat.zero_le 1
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mul _ _).trans (by simpa [totalDegree_C] using hb)
  · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le hC1 hc)) hd)

private lemma support_C_subset' {σ : Type*} (c : K) :
    (C c : MvPolynomial σ K).support ⊆ {0} := by
  classical
  intro t ht; rw [support_C] at ht; split_ifs at ht <;> simp_all

private lemma support_X_subset' {σ : Type*} (a : σ) :
    (X a : MvPolynomial σ K).support ⊆ {Finsupp.single a 1} := by
  classical
  intro t ht
  rcases subsingleton_or_nontrivial K with _ | _
  · simp [Subsingleton.elim (X a : MvPolynomial σ K) 0] at ht
  · rwa [support_X] at ht

private lemma support_add_bound {σ : Type*} {p q : MvPolynomial σ K} {P : (σ →₀ ℕ) → Prop}
    (hp : ∀ t ∈ p.support, P t) (hq : ∀ t ∈ q.support, P t) :
    ∀ t ∈ (p + q).support, P t := fun t ht ↦ by
  classical
  rcases Finset.mem_union.mp (support_add ht) with h | h
  · exact hp t h
  · exact hq t h

private lemma support_sub_bound {σ : Type*} {p q : MvPolynomial σ K} {P : (σ →₀ ℕ) → Prop}
    (hp : ∀ t ∈ p.support, P t) (hq : ∀ t ∈ q.support, P t) :
    ∀ t ∈ (p - q).support, P t :=
  (sub_eq_add_neg p q) ▸ support_add_bound hp fun t ht ↦ hq t (by simpa using ht)

private lemma support_C_mul_bound {σ : Type*} (c : K) {q : MvPolynomial σ K}
    {P : (σ →₀ ℕ) → Prop} (hq : ∀ t ∈ q.support, P t) :
    ∀ t ∈ (C c * q).support, P t := fun t ht ↦ by
  classical
  rcases Finset.mem_add.mp (support_mul _ _ ht) with ⟨x, hx, y, hy, rfl⟩
  rcases Finset.mem_singleton.mp (support_C_subset' c hx) with rfl
  simpa using hq y hy

private lemma support_pow_le {σ : Type*} [Preorder σ] {p : MvPolynomial σ K} (m k : ℕ)
    (a : σ) (hp_a : ∀ t ∈ p.support, t a ≤ k) (hp_lt : ∀ t ∈ p.support, ∀ b < a, t b = 0) :
    ∀ t ∈ (p ^ m).support, t a ≤ m * k ∧ ∀ b < a, t b = 0 := by
  classical
  induction m with
  | zero =>
    intro t ht; rw [pow_zero] at ht
    rcases Finset.mem_singleton.mp (support_C_subset' (1 : K) ht) with rfl; simp
  | succ m ih =>
    intro t ht; rw [pow_succ] at ht
    rcases Finset.mem_add.mp (support_mul _ _ ht) with ⟨u, hu, v, hv, rfl⟩
    exact ⟨by simp only [Finsupp.coe_add, Pi.add_apply]; nlinarith [(ih u hu).1, hp_a v hv],
      fun b hb ↦ by simp [(ih u hu).2 b hb, hp_lt v hv b hb]⟩

private lemma homogenizeDeg_leading_decomp {σ : Type*} [Preorder σ] (d : ℕ) (P : K[X]) (a : σ)
    {r v : MvPolynomial σ K}
    (hr : ∀ t ∈ r.support, ∀ b ≤ a, t b = 0) (hv : ∀ t ∈ v.support, ∀ b ≤ a, t b = 0) :
    ∃ R : MvPolynomial σ K,
      Polynomial.homogenizeDeg d P (C 2 * X a + r) v =
        monomial (Finsupp.single a d) ((2 : K) ^ d * P.coeff d) + R ∧
      ∀ t ∈ R.support, t a < d ∧ ∀ b < a, t b = 0 := by
  classical
  have hu_b : ∀ t ∈ (C (2 : K) * X a + r).support, t a ≤ 1 ∧ ∀ b < a, t b = 0 :=
    support_add_bound (support_C_mul_bound 2 fun t ht ↦ by
      rcases Finset.mem_singleton.mp (support_X_subset' a ht) with rfl
      exact ⟨by simp, fun b hb ↦ by simp [hb.ne]⟩)
      fun t ht ↦ ⟨Nat.le_trans (hr t ht a le_rfl).le (Nat.zero_le 1),
        fun b hb ↦ hr t ht b hb.le⟩
  let Rlow : MvPolynomial σ K := ∑ m ∈ Finset.range d,
    C (P.coeff m) * (C 2 * X a + r) ^ m * v ^ (d - m)
  have hRlow : ∀ t ∈ Rlow.support, t a < d ∧ ∀ b < a, t b = 0 := fun t ht ↦ by
    rcases Finset.mem_biUnion.mp (support_sum ht) with ⟨m, hm, hmt⟩
    have hmd : m < d := Finset.mem_range.mp hm
    rcases Finset.mem_add.mp (support_mul _ _ hmt) with ⟨x, hx, y, hy, rfl⟩
    have hxm := support_C_mul_bound (P.coeff m)
      (support_pow_le m 1 a (fun z hz ↦ (hu_b z hz).1) (fun z hz ↦ (hu_b z hz).2)) x hx
    have hyn := support_pow_le (d - m) 0 a (fun z hz ↦ (hv z hz a le_rfl).le)
      (fun z hz b hb ↦ hv z hz b hb.le) y hy
    exact ⟨by simp only [Finsupp.coe_add, Pi.add_apply]; omega,
      fun b hb ↦ by simp [hxm.2 b hb, hyn.2 b hb]⟩
  let Rtop : MvPolynomial σ K := ∑ k ∈ Finset.range d,
    C (P.coeff d) * (C (d.choose k : K) * ((C (2 : K) * X a) ^ k * r ^ (d - k)))
  have hRtop : ∀ t ∈ Rtop.support, t a < d ∧ ∀ b < a, t b = 0 := fun t ht ↦ by
    rcases Finset.mem_biUnion.mp (support_sum ht) with ⟨k, hk, hkt⟩
    have hkd : k < d := Finset.mem_range.mp hk
    refine support_C_mul_bound (P.coeff d)
      (support_C_mul_bound (P := fun t ↦ t a < d ∧ ∀ b < a, t b = 0) (d.choose k : K)
        fun x hx ↦ ?_) t hkt
    rcases Finset.mem_add.mp (support_mul _ _ hx) with ⟨u, hu, w, hw, rfl⟩
    have hterm : (C (2 : K) * X a) ^ k = monomial (Finsupp.single a k) ((2 : K) ^ k) := by
      rw [mul_pow, ← C_pow, X_pow_eq_monomial, C_mul_monomial, mul_one]
    rw [hterm] at hu
    rcases Finset.mem_singleton.mp (support_monomial_subset hu) with rfl
    have hwm := support_pow_le (d - k) 0 a (fun z hz ↦ (hr z hz a le_rfl).le)
      (fun z hz b hb ↦ hr z hz b hb.le) w hw
    exact ⟨by simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega,
      fun b hb ↦ by simp [hb.ne, hwm.2 b hb]⟩
  refine ⟨Rlow + Rtop, ?_, support_add_bound hRlow hRtop⟩
  rw [Polynomial.homogenizeDeg_def, Finset.sum_range_succ]
  have htop : C (P.coeff d) * (C 2 * X a + r) ^ d * v ^ (d - d) =
      monomial (Finsupp.single a d) ((2 : K) ^ d * P.coeff d) + Rtop := by
    rw [Nat.sub_self, pow_zero, mul_one, add_pow, Finset.sum_range_succ, Nat.choose_self,
      Nat.cast_one, mul_one, mul_add]
    have hlead : C (P.coeff d) * ((C (2 : K) * X a) ^ d * r ^ (d - d)) =
        monomial (Finsupp.single a d) ((2 : K) ^ d * P.coeff d) := by
      rw [Nat.sub_self, pow_zero, mul_one, mul_pow, ← C_pow, X_pow_eq_monomial, C_mul_monomial,
        mul_one, C_mul_monomial, mul_comm (P.coeff d)]
    have hrem : C (P.coeff d) * ∑ k ∈ Finset.range d, (C (2 : K) * X a) ^ k * r ^ (d - k) *
        ((d.choose k : ℕ) : MvPolynomial σ K) = Rtop := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← C_eq_natCast]; ring
    rw [hlead, hrem, add_comm]
  change Rlow + C (P.coeff d) * (C 2 * X a + r) ^ d * v ^ (d - d) = _
  rw [htop]; ring

private lemma support_X_le_zero {r a : Fin 3} (hra : a < r)
    {t : Fin 3 →₀ ℕ} (ht : t ∈ (X r : MvPolynomial (Fin 3) K).support) :
    ∀ b ≤ a, t b = 0 := fun b hb ↦ by
  rcases Finset.mem_singleton.mp (support_X_subset' r ht) with rfl
  simp [(lt_of_le_of_lt hb hra).ne']

private lemma support_one_le_zero (a : Fin 3) {t : Fin 3 →₀ ℕ}
    (ht : t ∈ (1 : MvPolynomial (Fin 3) K).support) : ∀ b ≤ a, t b = 0 := fun b _ ↦ by
  rcases Finset.mem_singleton.mp (support_C_subset' (1 : K) ht) with rfl; simp

end SupportHelpers

section DegreeAndTriangularity

variable {K : Type*} [Field K] [CharZero K]

/-- Total degree bound `(tetraKoornwinderPoly K α i j k).totalDegree ≤ i + j + k`. -/
theorem totalDegree_tetraKoornwinderPoly_le (α : Fin 4 → K) (i j k : ℕ) :
    (tetraKoornwinderPoly K α i j k).totalDegree ≤ i + j + k := by
  rw [tetraKoornwinderPoly_def]
  have hX : ∀ r : Fin 3, (X r : MvPolynomial (Fin 3) K).totalDegree ≤ 1 :=
    fun r ↦ (totalDegree_X r).le
  have h1 : (1 : MvPolynomial (Fin 3) K).totalDegree ≤ 1 := by
    rw [totalDegree_one]; exact Nat.zero_le 1
  have hu1 := totalDegree_linear_le (a := (2 : K)) (hX 0) (hX 1) (hX 2)
  have hv1 : (1 - X 1 - X 2 : MvPolynomial (Fin 3) K).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le h1 (hX 1))) (hX 2))
  have hv2 : (1 - X 2 : MvPolynomial (Fin 3) K).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le h1 (hX 2))
  have hu2 : (C (2 : K) * X 1 - (1 - X 2) : MvPolynomial (Fin 3) K).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans
      (by rw [totalDegree_C, zero_add]; exact hX 1)) hv2)
  have hF1 := totalDegree_homogenizeDeg_le i (Polynomial.genJacobiPoly K (α 0) (α 1) i) hu1 hv1
  have hF2 := totalDegree_homogenizeDeg_le j
    (Polynomial.genJacobiPoly K (2 * (i : K) + α 0 + α 1 + 1) (α 2) j) hu2 hv2
  have hF3 : (_root_.Polynomial.aeval (C (2 : K) * X 2 - 1 : MvPolynomial (Fin 3) K)
      (Polynomial.genJacobiPoly K (2 * (i : K) + 2 * (j : K) + α 0 + α 1 + α 2 + 2)
        (α 3) k)).totalDegree ≤ k := by
    rw [← Polynomial.homogenizeDeg_one_right (Polynomial.natDegree_genJacobiPoly_le K _ _ k)]
    exact totalDegree_homogenizeDeg_le k _ ((totalDegree_sub _ _).trans
      (max_le ((totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hX 2)) h1)) h1
  exact (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans
    (add_le_add hF1 hF2)) hF3)

/-- `tetraKoornwinderPoly K α i j k` lies in
`MvPolynomial.restrictTotalDegree (Fin 3) K (i + j + k)`. -/
theorem tetraKoornwinderPoly_mem_restrictTotalDegree (α : Fin 4 → K) (i j k : ℕ) :
    tetraKoornwinderPoly K α i j k ∈ restrictTotalDegree (Fin 3) K (i + j + k) :=
  (mem_restrictTotalDegree (Fin 3) (i + j + k) _).mpr (totalDegree_tetraKoornwinderPoly_le α i j k)

/-- Monotonicity: `tetraKoornwinderPoly K α i j k ∈ restrictTotalDegree (Fin 3) K p` whenever
`i + j + k ≤ p`. -/
theorem tetraKoornwinderPoly_mem_restrictTotalDegree_of_le (α : Fin 4 → K) {i j k p : ℕ}
    (h : i + j + k ≤ p) :
    tetraKoornwinderPoly K α i j k ∈ restrictTotalDegree (Fin 3) K p :=
  restrictTotalDegree_mono (Fin 3) K h (tetraKoornwinderPoly_mem_restrictTotalDegree α i j k)

private lemma tetraKoornwinderPoly_decomp (α : Fin 4 → K) (i j k : ℕ) :
    ∃ (R₁ R₂ R₃ : MvPolynomial (Fin 3) K),
      tetraKoornwinderPoly K α i j k =
        (monomial (Finsupp.single 0 i)
            ((2 : K) ^ i * (Polynomial.genJacobiPoly K (α 0) (α 1) i).coeff i) + R₁) *
          (monomial (Finsupp.single 1 j) ((2 : K) ^ j *
            (Polynomial.genJacobiPoly K (2 * (i : K) + α 0 + α 1 + 1) (α 2) j).coeff j) + R₂) *
          (monomial (Finsupp.single 2 k) ((2 : K) ^ k * (Polynomial.genJacobiPoly K
            (2 * (i : K) + 2 * (j : K) + α 0 + α 1 + α 2 + 2) (α 3) k).coeff k) + R₃) ∧
      (∀ t ∈ R₁.support, t 0 < i) ∧ (∀ t ∈ R₂.support, t 1 < j ∧ t 0 = 0) ∧
      (∀ t ∈ R₃.support, t 2 < k ∧ t 0 = 0 ∧ t 1 = 0) := by
  have hr1 : ∀ t ∈ (X 1 + X 2 - (1 : MvPolynomial (Fin 3) K)).support, ∀ b ≤ (0 : Fin 3), t b = 0 :=
    support_sub_bound (P := fun t ↦ ∀ b ≤ (0 : Fin 3), t b = 0)
      (support_add_bound (P := fun t ↦ ∀ b ≤ (0 : Fin 3), t b = 0)
        (fun t ht ↦ support_X_le_zero (r := 1) (a := 0) (by decide) ht)
        (fun t ht ↦ support_X_le_zero (r := 2) (a := 0) (by decide) ht))
      (fun t ht ↦ support_one_le_zero 0 ht)
  have hv1 : ∀ t ∈ ((1 : MvPolynomial (Fin 3) K) - X 1 - X 2).support, ∀ b ≤ (0 : Fin 3), t b = 0 :=
    support_sub_bound (P := fun t ↦ ∀ b ≤ (0 : Fin 3), t b = 0)
      (support_sub_bound (P := fun t ↦ ∀ b ≤ (0 : Fin 3), t b = 0)
        (fun t ht ↦ support_one_le_zero 0 ht)
        (fun t ht ↦ support_X_le_zero (r := 1) (a := 0) (by decide) ht))
      (fun t ht ↦ support_X_le_zero (r := 2) (a := 0) (by decide) ht)
  have hr2 : ∀ t ∈ (X 2 - (1 : MvPolynomial (Fin 3) K)).support, ∀ b ≤ (1 : Fin 3), t b = 0 :=
    support_sub_bound (P := fun t ↦ ∀ b ≤ (1 : Fin 3), t b = 0)
      (fun t ht ↦ support_X_le_zero (r := 2) (a := 1) (by decide) ht)
      (fun t ht ↦ support_one_le_zero 1 ht)
  have hv2 : ∀ t ∈ ((1 : MvPolynomial (Fin 3) K) - X 2).support, ∀ b ≤ (1 : Fin 3), t b = 0 :=
    support_sub_bound (P := fun t ↦ ∀ b ≤ (1 : Fin 3), t b = 0)
      (fun t ht ↦ support_one_le_zero 1 ht)
      (fun t ht ↦ support_X_le_zero (r := 2) (a := 1) (by decide) ht)
  have hr3 : ∀ t ∈ (-(1 : MvPolynomial (Fin 3) K)).support, ∀ b ≤ (2 : Fin 3), t b = 0 :=
    fun t ht ↦ support_one_le_zero 2 (by rw [support_neg] at ht; exact ht)
  obtain ⟨R₁, hR₁_eq, hR₁⟩ := homogenizeDeg_leading_decomp i
    (Polynomial.genJacobiPoly K (α 0) (α 1) i) (0 : Fin 3) hr1 hv1
  obtain ⟨R₂, hR₂_eq, hR₂⟩ := homogenizeDeg_leading_decomp j
    (Polynomial.genJacobiPoly K (2 * (i : K) + α 0 + α 1 + 1) (α 2) j) (1 : Fin 3) hr2 hv2
  obtain ⟨R₃, hR₃_eq, hR₃⟩ := homogenizeDeg_leading_decomp k
    (Polynomial.genJacobiPoly K (2 * (i : K) + 2 * (j : K) + α 0 + α 1 + α 2 + 2) (α 3) k)
    (2 : Fin 3) hr3 (fun t ht ↦ support_one_le_zero 2 ht)
  refine ⟨R₁, R₂, R₃, ?_, fun t ht ↦ (hR₁ t ht).1,
    fun t ht ↦ ⟨(hR₂ t ht).1, (hR₂ t ht).2 0 (by decide)⟩,
    fun t ht ↦ ⟨(hR₃ t ht).1, (hR₃ t ht).2 0 (by decide), (hR₃ t ht).2 1 (by decide)⟩⟩
  have hu1 : (C (2 : K) * X 0 - (1 - X 1 - X 2) : MvPolynomial (Fin 3) K) =
      C 2 * X 0 + (X 1 + X 2 - 1) := by ring
  have hu2 : (C (2 : K) * X 1 - (1 - X 2) : MvPolynomial (Fin 3) K) =
      C 2 * X 1 + (X 2 - 1) := by ring
  rw [tetraKoornwinderPoly_def, hu1, hu2,
    ← Polynomial.homogenizeDeg_one_right (Polynomial.natDegree_genJacobiPoly_le K _ _ k),
    sub_eq_add_neg (C (2 : K) * X 2) 1, hR₁_eq, hR₂_eq, hR₃_eq]

private lemma tetraKoornwinderPoly_expanded (α : Fin 4 → K) (i j k : ℕ) :
    ∃ R : MvPolynomial (Fin 3) K,
      tetraKoornwinderPoly K α i j k =
        monomial (Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k)
          ((2 : K) ^ (i + j + k) *
            (Polynomial.genJacobiPoly K (α 0) (α 1) i).coeff i *
            (Polynomial.genJacobiPoly K (2 * (i : K) + α 0 + α 1 + 1) (α 2) j).coeff j *
            (Polynomial.genJacobiPoly K
              (2 * (i : K) + 2 * (j : K) + α 0 + α 1 + α 2 + 2) (α 3) k).coeff k) + R ∧
      ∀ t ∈ R.support, t 0 < i ∨ (t 0 = i ∧ t 1 < j) ∨ (t 0 = i ∧ t 1 = j ∧ t 2 < k) := by
  classical
  obtain ⟨R₁, R₂, R₃, heq, hR₁, hR₂, hR₃⟩ := tetraKoornwinderPoly_decomp α i j k
  set M₁ : MvPolynomial (Fin 3) K := monomial (Finsupp.single 0 i)
    ((2 : K) ^ i * (Polynomial.genJacobiPoly K (α 0) (α 1) i).coeff i)
  set M₂ : MvPolynomial (Fin 3) K := monomial (Finsupp.single 1 j)
    ((2 : K) ^ j * (Polynomial.genJacobiPoly K (2 * (i : K) + α 0 + α 1 + 1) (α 2) j).coeff j)
  set M₃ : MvPolynomial (Fin 3) K := monomial (Finsupp.single 2 k) ((2 : K) ^ k *
    (Polynomial.genJacobiPoly K (2 * (i : K) + 2 * (j : K) + α 0 + α 1 + α 2 + 2) (α 3) k).coeff k)
  have hM₁ : ∀ t ∈ M₁.support, t = Finsupp.single 0 i := fun t ht ↦
    Finset.mem_singleton.mp (support_monomial_subset ht)
  have hM₂ : ∀ t ∈ M₂.support, t = Finsupp.single 1 j := fun t ht ↦
    Finset.mem_singleton.mp (support_monomial_subset ht)
  have hM₃ : ∀ t ∈ M₃.support, t = Finsupp.single 2 k := fun t ht ↦
    Finset.mem_singleton.mp (support_monomial_subset ht)
  have hF₂ : ∀ t ∈ (M₂ + R₂).support, t 0 = 0 ∧ t 1 ≤ j :=
    support_add_bound (fun t ht ↦ by rw [hM₂ t ht]; simp)
      fun t ht ↦ ⟨(hR₂ t ht).2, (hR₂ t ht).1.le⟩
  have hF₃ : ∀ t ∈ (M₃ + R₃).support, t 0 = 0 ∧ t 1 = 0 ∧ t 2 ≤ k :=
    support_add_bound (fun t ht ↦ by rw [hM₃ t ht]; simp)
      fun t ht ↦ ⟨(hR₃ t ht).2.1, (hR₃ t ht).2.2, (hR₃ t ht).1.le⟩
  let R := M₁ * M₂ * R₃ + M₁ * R₂ * (M₃ + R₃) + R₁ * ((M₂ + R₂) * (M₃ + R₃))
  have hT1 : ∀ t ∈ (M₁ * M₂ * R₃).support, t 0 = i ∧ t 1 = j ∧ t 2 < k := fun t ht ↦ by
    rcases Finset.mem_add.mp (support_mul _ _ ht) with ⟨ab, hab, c, hc, rfl⟩
    rcases Finset.mem_add.mp (support_mul _ _ hab) with ⟨a, ha, b, hb, rfl⟩
    rw [hM₁ a ha, hM₂ b hb]
    rcases hR₃ c hc with ⟨hc2, hc0, hc1⟩
    simp [hc0, hc1, hc2]
  have hT2 : ∀ t ∈ (M₁ * R₂ * (M₃ + R₃)).support, t 0 = i ∧ t 1 < j := fun t ht ↦ by
    rcases Finset.mem_add.mp (support_mul _ _ ht) with ⟨ab, hab, c, hc, rfl⟩
    rcases Finset.mem_add.mp (support_mul _ _ hab) with ⟨a, ha, b, hb, rfl⟩
    rw [hM₁ a ha]
    rcases hR₂ b hb with ⟨hb1, hb0⟩
    rcases hF₃ c hc with ⟨hc0, hc1, _⟩
    exact ⟨by simp [hb0, hc0], by simp [hb1, hc1]⟩
  have hT3 : ∀ t ∈ (R₁ * ((M₂ + R₂) * (M₃ + R₃))).support, t 0 < i := fun t ht ↦ by
    rcases Finset.mem_add.mp (support_mul _ _ ht) with ⟨a, ha, bc, hbc, rfl⟩
    rcases Finset.mem_add.mp (support_mul _ _ hbc) with ⟨b, hb, c, hc, rfl⟩
    simp [hR₁ a ha, (hF₂ b hb).1, (hF₃ c hc).1]
  refine ⟨R, ?_, support_add_bound (support_add_bound (fun t ht ↦ Or.inr (Or.inr (hT1 t ht)))
    (fun t ht ↦ Or.inr (Or.inl (hT2 t ht)))) (fun t ht ↦ Or.inl (hT3 t ht))⟩
  have hMprod : M₁ * M₂ * M₃ =
      monomial (Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k)
        ((2 : K) ^ (i + j + k) *
          (Polynomial.genJacobiPoly K (α 0) (α 1) i).coeff i *
          (Polynomial.genJacobiPoly K (2 * (i : K) + α 0 + α 1 + 1) (α 2) j).coeff j *
          (Polynomial.genJacobiPoly K
            (2 * (i : K) + 2 * (j : K) + α 0 + α 1 + α 2 + 2) (α 3) k).coeff k) := by
    simp only [M₁, M₂, M₃, monomial_mul_monomial, pow_add]
    congr 1; ring
  rw [heq, ← hMprod]
  dsimp only [R]
  ring

/-- Exact coefficient of `X₀^i X₁^j X₂^k` in `tetraKoornwinderPoly K α i j k`. -/
theorem coeff_tetraKoornwinderPoly_self_eq (α : Fin 4 → K) (i j k : ℕ) :
    (tetraKoornwinderPoly K α i j k).coeff
        (Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k) =
      (2 : K) ^ (i + j + k) *
        (Polynomial.genJacobiPoly K (α 0) (α 1) i).coeff i *
        (Polynomial.genJacobiPoly K (2 * (i : K) + α 0 + α 1 + 1) (α 2) j).coeff j *
        (Polynomial.genJacobiPoly K
          (2 * (i : K) + 2 * (j : K) + α 0 + α 1 + α 2 + 2) (α 3) k).coeff k := by
  obtain ⟨R, heq, hR⟩ := tetraKoornwinderPoly_expanded α i j k
  have hR0 : R.coeff (Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k) = 0 := by
    by_contra hne
    rcases hR _ (mem_support_iff.mpr hne) with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> simp at h
  rw [heq]
  simp [coeff_monomial, hR0]

/-- **Lexicographical triangularity**: every monomial `t` with nonzero coefficient in
`tetraKoornwinderPoly K α i j k` satisfies `t ≤_lex (i, j, k)`. -/
theorem lex_le_of_coeff_tetraKoornwinderPoly_ne_zero (α : Fin 4 → K) {i j k : ℕ} {t : Fin 3 →₀ ℕ}
    (ht : (tetraKoornwinderPoly K α i j k).coeff t ≠ 0) :
    t 0 < i ∨ (t 0 = i ∧ t 1 < j) ∨ (t 0 = i ∧ t 1 = j ∧ t 2 ≤ k) := by
  classical
  obtain ⟨R, heq, hR⟩ := tetraKoornwinderPoly_expanded α i j k
  have hmem : t ∈ (tetraKoornwinderPoly K α i j k).support := mem_support_iff.mpr ht
  rw [heq] at hmem
  rcases Finset.mem_union.mp (support_add hmem) with hm | hr
  · rcases Finset.mem_singleton.mp (support_monomial_subset hm) with rfl
    exact Or.inr (Or.inr ⟨by simp, by simp, by simp⟩)
  · rcases hR t hr with h | h | ⟨h0, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h0, h1, h2.le⟩)

section OrderedField

variable [LinearOrder K] [IsStrictOrderedRing K]

private lemma tetraKoornwinder_param2_ge_neg_one {α : Fin 4 → K} (hα : ∀ r, -1 ≤ α r) (i : ℕ) :
    (-1 : K) ≤ 2 * (i : K) + α 0 + α 1 + 1 := by
  have hi : (0 : K) ≤ i := Nat.cast_nonneg i
  linarith [hα 0, hα 1, hi]

private lemma tetraKoornwinder_param3_ge_neg_one {α : Fin 4 → K} (hα : ∀ r, -1 ≤ α r) (i j : ℕ) :
    (-1 : K) ≤ 2 * (i : K) + 2 * (j : K) + α 0 + α 1 + α 2 + 2 := by
  have hi : (0 : K) ≤ i := Nat.cast_nonneg i
  have hj : (0 : K) ≤ j := Nat.cast_nonneg j
  linarith [hα 0, hα 1, hα 2, hi, hj]

/-- Strict positivity of the lexicographical leading coefficient `x^i y^j z^k` of
`tetraKoornwinderPoly K α i j k` whenever `∀ r, -1 ≤ α r`. -/
theorem coeff_tetraKoornwinderPoly_self_pos {α : Fin 4 → K} (hα : ∀ r, -1 ≤ α r) (i j k : ℕ) :
    0 < (tetraKoornwinderPoly K α i j k).coeff
      (Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k) := by
  rw [coeff_tetraKoornwinderPoly_self_eq]
  have hc1 := Polynomial.coeff_genJacobiPoly_self_pos (hα 0) (hα 1) i
  have hc2 := Polynomial.coeff_genJacobiPoly_self_pos
    (tetraKoornwinder_param2_ge_neg_one hα i) (hα 2) j
  have hc3 := Polynomial.coeff_genJacobiPoly_self_pos
    (tetraKoornwinder_param3_ge_neg_one hα i j) (hα 3) k
  positivity

/-- Nonvanishing of the lexicographical leading coefficient `x^i y^j z^k` of
`tetraKoornwinderPoly K α i j k` whenever `∀ r, -1 ≤ α r`. -/
theorem coeff_tetraKoornwinderPoly_self_ne_zero {α : Fin 4 → K} (hα : ∀ r, -1 ≤ α r) (i j k : ℕ) :
    (tetraKoornwinderPoly K α i j k).coeff
      (Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k) ≠ 0 :=
  (coeff_tetraKoornwinderPoly_self_pos hα i j k).ne'

/-- Exact total degree `(tetraKoornwinderPoly K α i j k).totalDegree = i + j + k` whenever
`∀ r, -1 ≤ α r`. -/
theorem totalDegree_tetraKoornwinderPoly {α : Fin 4 → K} (hα : ∀ r, -1 ≤ α r) (i j k : ℕ) :
    (tetraKoornwinderPoly K α i j k).totalDegree = i + j + k := by
  refine le_antisymm (totalDegree_tetraKoornwinderPoly_le α i j k) ?_
  have hmem : Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k ∈
      (tetraKoornwinderPoly K α i j k).support :=
    mem_support_iff.mpr (coeff_tetraKoornwinderPoly_self_ne_zero hα i j k)
  have hdeg : (Finsupp.single (0 : Fin 3) i + Finsupp.single 1 j + Finsupp.single 2 k).sum
      (fun _ e ↦ e) = i + j + k := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]; simp
  exact hdeg ▸ le_totalDegree hmem

/-- Nonvanishing of `tetraKoornwinderPoly K α i j k` whenever `∀ r, -1 ≤ α r`. -/
theorem tetraKoornwinderPoly_ne_zero {α : Fin 4 → K} (hα : ∀ r, -1 ≤ α r) (i j k : ℕ) :
    tetraKoornwinderPoly K α i j k ≠ 0 := by
  intro hz
  have hc := coeff_tetraKoornwinderPoly_self_ne_zero hα i j k
  rw [hz] at hc; simp at hc

end OrderedField

end DegreeAndTriangularity

section BasisProperty

/-- Dimension `(p + 3).choose 3` of the trivariate polynomial space
`MvPolynomial.restrictTotalDegree (Fin 3) K p` over any field `K`. -/
theorem finrank_restrictTotalDegree_fin_three (K : Type*) [Field K] (p : ℕ) :
    Module.finrank K (restrictTotalDegree (Fin 3) K p) = (p + 3).choose 3 := by
  simpa using TauCeti.finrank_restrictTotalDegree (Fin 3) K p

/-- Monotonicity with `Finsupp.degree`: `tetraKoornwinderPoly K α (s 0) (s 1) (s 2)` lies in
`restrictTotalDegree (Fin 3) K p` whenever `s.degree ≤ p`. -/
theorem tetraKoornwinderPoly_mem_restrictTotalDegree_of_deg_le {K : Type*} [Field K] [CharZero K]
    (α : Fin 4 → K) {s : Fin 3 →₀ ℕ} {p : ℕ} (hs : s.degree ≤ p) :
    tetraKoornwinderPoly K α (s 0) (s 1) (s 2) ∈ restrictTotalDegree (Fin 3) K p :=
  tetraKoornwinderPoly_mem_restrictTotalDegree_of_le α <| by
    simpa [Finsupp.degree_eq_sum, Fin.sum_univ_three, add_assoc] using hs

private lemma fin_three_eq_of_coords {s t : Fin 3 →₀ ℕ} (h0 : s 0 = t 0) (h1 : s 1 = t 1)
    (h2 : s 2 = t 2) : s = t := by
  ext m; fin_cases m <;> assumption

private def finsetDegreeFinThreeLe (p : ℕ) : Finset {s : Fin 3 →₀ ℕ // s.degree ≤ p} := by
  classical
  let S : Finset (Fin 3 →₀ ℕ) :=
    (Finset.range (p + 1)).biUnion ((Finset.univ : Finset (Fin 3)).finsuppAntidiag ·)
  let f : ↥S ↪ {s : Fin 3 →₀ ℕ // s.degree ≤ p} :=
    ⟨fun s ↦ ⟨s.1, by
      rcases Finset.mem_biUnion.mp s.2 with ⟨d, hd, hsd⟩
      rw [Finset.mem_finsuppAntidiag] at hsd
      rw [Finsupp.degree_eq_sum, hsd.1]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : {s : Fin 3 →₀ ℕ // s.degree ≤ p} ↦ x.1) h)⟩
  exact S.attach.map f

private lemma mem_finsetDegreeFinThreeLe (p : ℕ) (s : {s : Fin 3 →₀ ℕ // s.degree ≤ p}) :
    s ∈ finsetDegreeFinThreeLe p := by
  classical
  rw [finsetDegreeFinThreeLe]
  refine Finset.mem_map.mpr ⟨⟨s.1, Finset.mem_biUnion.mpr ⟨s.1.degree,
    Finset.mem_range.mpr (Nat.lt_succ_of_le s.2),
    Finset.mem_finsuppAntidiag.mpr ⟨(Finsupp.degree_eq_sum s.1).symm,
      fun _ _ ↦ Finset.mem_univ _⟩⟩⟩, Finset.mem_attach _ _, rfl⟩

variable (K : Type*) [Field K] [CharZero K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Linear independence** of `{tetraKoornwinderPoly K α i j k | i + j + k ≤ p}` for
`∀ r, -1 ≤ α r` by lexicographical triangularity. -/
theorem linearIndependent_tetraKoornwinderPoly {α : Fin 4 → K} (hα : ∀ r, -1 ≤ α r) (p : ℕ) :
    LinearIndependent K (fun s : {s : Fin 3 →₀ ℕ // s.degree ≤ p} ↦
      (⟨tetraKoornwinderPoly K α (s.1 0) (s.1 1) (s.1 2),
        tetraKoornwinderPoly_mem_restrictTotalDegree_of_deg_le α s.2⟩ :
        restrictTotalDegree (Fin 3) K p)) := by
  classical
  have hfin : Fintype {s : Fin 3 →₀ ℕ // s.degree ≤ p} :=
    ⟨finsetDegreeFinThreeLe p, mem_finsetDegreeFinThreeLe p⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg s
  by_contra hg_ne
  let S : Finset {s : Fin 3 →₀ ℕ // s.degree ≤ p} := Finset.univ.filter (fun t ↦ g t ≠ 0)
  have hSne : S.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hg_ne⟩⟩
  obtain ⟨t₁, ht₁, hmax0⟩ := S.exists_max_image (fun t ↦ t.1 0) hSne
  let S₁ := S.filter (fun t ↦ t.1 0 = t₁.1 0)
  have hS₁ne : S₁.Nonempty := ⟨t₁, Finset.mem_filter.mpr ⟨ht₁, rfl⟩⟩
  obtain ⟨t₂, ht₂, hmax1⟩ := S₁.exists_max_image (fun t ↦ t.1 1) hS₁ne
  let S₂ := S₁.filter (fun t ↦ t.1 1 = t₂.1 1)
  have hS₂ne : S₂.Nonempty := ⟨t₂, Finset.mem_filter.mpr ⟨ht₂, rfl⟩⟩
  obtain ⟨s₀, hs₀, hmax2⟩ := S₂.exists_max_image (fun t ↦ t.1 2) hS₂ne
  have hs₀_S₁ : s₀ ∈ S₁ := (Finset.mem_filter.mp hs₀).1
  have hs₀_S : s₀ ∈ S := (Finset.mem_filter.mp hs₀_S₁).1
  have hs₀_i : s₀.1 0 = t₁.1 0 := (Finset.mem_filter.mp hs₀_S₁).2
  have hs₀_j : s₀.1 1 = t₂.1 1 := (Finset.mem_filter.mp hs₀).2
  have hsum_poly : ∑ t : {s : Fin 3 →₀ ℕ // s.degree ≤ p},
      g t • tetraKoornwinderPoly K α (t.1 0) (t.1 1) (t.1 2) = 0 := by
    simpa [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hg
  have hcoeff := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff s₀.1) hsum_poly
  rw [coeff_sum] at hcoeff
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
  have hsingle : (∑ t : {s : Fin 3 →₀ ℕ // s.degree ≤ p},
      (g t • tetraKoornwinderPoly K α (t.1 0) (t.1 1) (t.1 2)).coeff s₀.1) =
      g s₀ * (tetraKoornwinderPoly K α (s₀.1 0) (s₀.1 1) (s₀.1 2)).coeff s₀.1 := by
    rw [Finset.sum_eq_single s₀]
    · rw [coeff_smul, smul_eq_mul]
    · intro t _ hts₀
      by_cases htS : t ∈ S
      · rw [coeff_smul, smul_eq_mul]
        have hzero : (tetraKoornwinderPoly K α (t.1 0) (t.1 1) (t.1 2)).coeff s₀.1 = 0 := by
          by_contra hne
          rcases lex_le_of_coeff_tetraKoornwinderPoly_ne_zero α hne with
            hi_lt | ⟨hi_eq, hj_lt⟩ | ⟨hi_eq, hj_eq, hk_le⟩
          · exact absurd (hs₀_i ▸ hi_lt) (not_lt_of_ge (hmax0 t htS))
          · exact absurd (hs₀_j ▸ hj_lt)
              (not_lt_of_ge (hmax1 t (Finset.mem_filter.mpr ⟨htS, hs₀_i ▸ hi_eq.symm⟩)))
          · have hk_eq : t.1 2 = s₀.1 2 := le_antisymm (hmax2 t (Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨htS, hs₀_i ▸ hi_eq.symm⟩, hs₀_j ▸ hj_eq.symm⟩)) hk_le
            exact hts₀ (Subtype.ext (fin_three_eq_of_coords hi_eq.symm hj_eq.symm hk_eq))
        rw [hzero, mul_zero]
      · have hgt : g t = 0 := by_contra fun hne ↦
          htS (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩)
        simp [hgt]
    · intro hnot; exact absurd (Finset.mem_univ s₀) hnot
  rw [hsingle] at hcoeff
  have hlead_ne : (tetraKoornwinderPoly K α (s₀.1 0) (s₀.1 1) (s₀.1 2)).coeff s₀.1 ≠ 0 := by
    have hs₀_single : s₀.1 =
        Finsupp.single 0 (s₀.1 0) + Finsupp.single 1 (s₀.1 1) + Finsupp.single 2 (s₀.1 2) := by
      ext m; fin_cases m <;> simp
    have hlead := coeff_tetraKoornwinderPoly_self_ne_zero hα (s₀.1 0) (s₀.1 1) (s₀.1 2)
    rwa [← hs₀_single] at hlead
  exact (Finset.mem_filter.mp hs₀_S).2 ((mul_eq_zero.mp hcoeff).resolve_right hlead_ne)

/-- Spanning property in the bounded-degree submodule: the Koornwinder family spans
`⊤ : Submodule K (restrictTotalDegree (Fin 3) K p)`. -/
theorem span_tetraKoornwinderPoly_subtype_eq_top {α : Fin 4 → K} (hα : ∀ r, -1 ≤ α r) (p : ℕ) :
    Submodule.span K (Set.range fun s : {s : Fin 3 →₀ ℕ // s.degree ≤ p} ↦
        (⟨tetraKoornwinderPoly K α (s.1 0) (s.1 1) (s.1 2),
          tetraKoornwinderPoly_mem_restrictTotalDegree_of_deg_le α s.2⟩ :
          restrictTotalDegree (Fin 3) K p)) = ⊤ := by
  have hfin : Fintype {s : Fin 3 →₀ ℕ // s.degree ≤ p} :=
    ⟨finsetDegreeFinThreeLe p, mem_finsetDegreeFinThreeLe p⟩
  have hcard : Fintype.card {s : Fin 3 →₀ ℕ // s.degree ≤ p} =
      Module.finrank K (restrictTotalDegree (Fin 3) K p) :=
    (Module.finrank_eq_card_basis (basisRestrictTotalDegree (Fin 3) K p)).symm
  have hne : Nonempty {s : Fin 3 →₀ ℕ // s.degree ≤ p} := ⟨⟨0, by simp⟩⟩
  let b :=
    basisOfLinearIndependentOfCardEqFinrank (linearIndependent_tetraKoornwinderPoly K hα p) hcard
  have hs := b.span_eq
  rwa [coe_basisOfLinearIndependentOfCardEqFinrank] at hs

/-- **Spanning property**: for `∀ r, -1 ≤ α r`, the Koornwinder polynomials
`{tetraKoornwinderPoly K α i j k | i + j + k ≤ p}` span
`MvPolynomial.restrictTotalDegree (Fin 3) K p`. -/
theorem span_tetraKoornwinderPoly_eq_restrictTotalDegree {α : Fin 4 → K} (hα : ∀ r, -1 ≤ α r)
    (p : ℕ) :
    Submodule.span K (Set.range fun s : {s : Fin 3 →₀ ℕ // s.degree ≤ p} ↦
        tetraKoornwinderPoly K α (s.1 0) (s.1 1) (s.1 2)) =
      restrictTotalDegree (Fin 3) K p := by
  let v : {s : Fin 3 →₀ ℕ // s.degree ≤ p} → restrictTotalDegree (Fin 3) K p :=
    fun s ↦ ⟨tetraKoornwinderPoly K α (s.1 0) (s.1 1) (s.1 2),
      tetraKoornwinderPoly_mem_restrictTotalDegree_of_deg_le α s.2⟩
  have himg : (Set.range fun s : {s : Fin 3 →₀ ℕ // s.degree ≤ p} ↦
      tetraKoornwinderPoly K α (s.1 0) (s.1 1) (s.1 2)) =
      (restrictTotalDegree (Fin 3) K p).subtype '' Set.range v := by
    ext q; exact ⟨fun ⟨s, hs⟩ ↦ ⟨v s, ⟨s, rfl⟩, hs⟩, fun ⟨_, ⟨s, rfl⟩, hs⟩ ↦ ⟨s, hs⟩⟩
  rw [himg, ← Submodule.map_span, span_tetraKoornwinderPoly_subtype_eq_top K hα p,
    Submodule.map_top, Submodule.range_subtype]

/-- **Generalized Koornwinder basis**: for any linearly ordered field `K` of characteristic zero,
parameters `∀ r, -1 ≤ α r`, and order `p : ℕ`, the family
`{tetraKoornwinderPoly K α (s 0) (s 1) (s 2) | s.degree ≤ p}` forms a `K`-basis of
`MvPolynomial.restrictTotalDegree (Fin 3) K p`. -/
@[expose] def tetraKoornwinderBasis {α : Fin 4 → K} (hα : ∀ r, -1 ≤ α r) (p : ℕ) :
    Module.Basis {s : Fin 3 →₀ ℕ // s.degree ≤ p} K (restrictTotalDegree (Fin 3) K p) :=
  Module.Basis.mk (linearIndependent_tetraKoornwinderPoly K hα p)
    (span_tetraKoornwinderPoly_subtype_eq_top K hα p).ge

/-- Definitional formula for `PaperLib.MvPolynomial.tetraKoornwinderBasis`. -/
theorem tetraKoornwinderBasis_def {α : Fin 4 → K} (hα : ∀ r, -1 ≤ α r) (p : ℕ) :
    tetraKoornwinderBasis K hα p =
      Module.Basis.mk (linearIndependent_tetraKoornwinderPoly K hα p)
        (span_tetraKoornwinderPoly_subtype_eq_top K hα p).ge := rfl

@[simp, grind =]
theorem coe_tetraKoornwinderBasis {α : Fin 4 → K} (hα : ∀ r, -1 ≤ α r) (p : ℕ)
    (s : {s : Fin 3 →₀ ℕ // s.degree ≤ p}) :
    ((tetraKoornwinderBasis K hα p s : restrictTotalDegree (Fin 3) K p) : MvPolynomial (Fin 3) K) =
      tetraKoornwinderPoly K α (s.1 0) (s.1 1) (s.1 2) := by
  rw [tetraKoornwinderBasis_def, Module.Basis.coe_mk]

/-- Evaluation of `tetraKoornwinderBasis` in the submodule `restrictTotalDegree (Fin 3) K p`. -/
theorem tetraKoornwinderBasis_apply {α : Fin 4 → K} (hα : ∀ r, -1 ≤ α r) (p : ℕ)
    (s : {s : Fin 3 →₀ ℕ // s.degree ≤ p}) :
    tetraKoornwinderBasis K hα p s =
      ⟨tetraKoornwinderPoly K α (s.1 0) (s.1 1) (s.1 2),
        tetraKoornwinderPoly_mem_restrictTotalDegree_of_deg_le α s.2⟩ :=
  Subtype.ext (coe_tetraKoornwinderBasis K hα p s)

end BasisProperty

section Witnesses

/-- **Positive evaluation witness**: at `(1/4, 1/4, 1/4)`, the lowest interior Koornwinder
polynomial `tetraKoornwinderPoly ℚ (fun _ ↦ -1) 2 1 1` evaluates to `-3 / 32 ≠ 0`. -/
theorem eval_tetraKoornwinderPoly_neg_one_two_one_one_quarter :
    eval ![1 / 4, 1 / 4, 1 / 4] (tetraKoornwinderPoly ℚ (fun _ ↦ -1) 2 1 1) = -3 / 32 := by
  rw [eval_tetraKoornwinderPoly_of_ne_zero ℚ (fun _ ↦ -1) 2 1 1 (by norm_num) (by norm_num)]
  have hp1 : Polynomial.genJacobiPoly ℚ (-1 : ℚ) (-1 : ℚ) 2 =
      _root_.Polynomial.C (1 / 4 : ℚ) * (_root_.Polynomial.X ^ 2 - 1) :=
    Polynomial.genJacobiPoly_neg_one_neg_one_two ℚ
  have hp2 : Polynomial.genJacobiPoly ℚ (2 * ((2 : ℕ) : ℚ) + (-1 : ℚ) + (-1 : ℚ) + 1) (-1 : ℚ) 1 =
      _root_.Polynomial.C (2 : ℚ) * _root_.Polynomial.X + _root_.Polynomial.C 2 := by
    rw [show (2 * ((2 : ℕ) : ℚ) + (-1 : ℚ) + (-1 : ℚ) + 1) = 3 by norm_num,
      Polynomial.genJacobiPoly_one_of_ne ℚ (by norm_num)]
    norm_num
  have hp3 : Polynomial.genJacobiPoly ℚ
      (2 * ((2 : ℕ) : ℚ) + 2 * ((1 : ℕ) : ℚ) + (-1 : ℚ) + (-1 : ℚ) + (-1 : ℚ) + 2) (-1 : ℚ) 1 =
      _root_.Polynomial.C (3 : ℚ) * _root_.Polynomial.X + _root_.Polynomial.C 3 := by
    rw [show (2 * ((2 : ℕ) : ℚ) + 2 * ((1 : ℕ) : ℚ) + (-1 : ℚ) + (-1 : ℚ) + (-1 : ℚ) + 2) = 5 by
        norm_num,
      Polynomial.genJacobiPoly_one_of_ne ℚ (by norm_num)]
    norm_num
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    hp1, hp2, hp3, _root_.Polynomial.eval_mul, _root_.Polynomial.eval_add,
    _root_.Polynomial.eval_sub, _root_.Polynomial.eval_pow, _root_.Polynomial.eval_X,
    _root_.Polynomial.eval_C, _root_.Polynomial.eval_one]
  norm_num

/-- Nonvanishing corollary for `tetraKoornwinderPoly ℚ (fun _ ↦ -1) 2 1 1` at `(1/4, 1/4, 1/4)`. -/
theorem eval_tetraKoornwinderPoly_neg_one_two_one_one_quarter_ne_zero :
    eval ![1 / 4, 1 / 4, 1 / 4] (tetraKoornwinderPoly ℚ (fun _ ↦ -1) 2 1 1) ≠ 0 := by
  rw [eval_tetraKoornwinderPoly_neg_one_two_one_one_quarter]; norm_num

/-- **Sharpness witness (`α₀ = -2 < -1`)**: for `α = ![-2, 0, 0, 0]`,
`tetraKoornwinderPoly ℚ α 1 0 0` degenerates to `X 1 + X 2 - 1` (killing its `X₀` coefficient),
coinciding with `tetraKoornwinderPoly ℚ α 0 1 0`. -/
theorem tetraKoornwinderPoly_neg_two_zero_zero_zero_one_zero_zero :
    tetraKoornwinderPoly ℚ ![-2, 0, 0, 0] 1 0 0 = X 1 + X 2 - 1 ∧
      tetraKoornwinderPoly ℚ ![-2, 0, 0, 0] 0 1 0 = X 1 + X 2 - 1 ∧
      (tetraKoornwinderPoly ℚ ![-2, 0, 0, 0] 1 0 0).coeff (Finsupp.single 0 1) = 0 := by
  have h100 : tetraKoornwinderPoly ℚ ![-2, 0, 0, 0] 1 0 0 = X 1 + X 2 - 1 := by
    rw [tetraKoornwinderPoly_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Polynomial.genJacobiPoly_zero, Polynomial.homogenizeDeg_zero_deg,
      AddMonoidAlgebra.coeff_one_zero, map_one, mul_one]
    rw [Polynomial.genJacobiPoly_one_of_ne ℚ (by norm_num)]; norm_num; ring
  have h010 : tetraKoornwinderPoly ℚ ![-2, 0, 0, 0] 0 1 0 = X 1 + X 2 - 1 := by
    rw [tetraKoornwinderPoly_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Polynomial.genJacobiPoly_zero, Polynomial.homogenizeDeg_zero_deg,
      AddMonoidAlgebra.coeff_one_zero, map_one, one_mul, mul_one, Nat.cast_zero, mul_zero,
      zero_add]
    rw [show (-2 : ℚ) + 0 + 1 = -1 by norm_num, Polynomial.genJacobiPoly_one_of_ne ℚ (by norm_num)]
    norm_num; rw [Polynomial.homogenizeDeg_C_mul, Polynomial.homogenizeDeg_X le_rfl]
    simp only [Nat.sub_self, pow_zero, mul_one, algebraMap_eq]
    have h12 : (C (1 / 2 : ℚ) : MvPolynomial (Fin 3) ℚ) + C (1 / 2 : ℚ) = 1 := by
      rw [← C_add]; norm_num
    have h2 : (C (1 / 2 : ℚ) : MvPolynomial (Fin 3) ℚ) * C 2 = 1 := by
      rw [← C_mul]; norm_num
    linear_combination X 1 * h2 - (1 - X 2) * h12
  refine ⟨h100, h010, ?_⟩
  rw [h100]
  have h1 : (X 1 : MvPolynomial (Fin 3) ℚ).coeff (Finsupp.single 0 1) = 0 := by
    rw [coeff_X]; simp [Finsupp.single_eq_single_iff]
  have h2 : (X 2 : MvPolynomial (Fin 3) ℚ).coeff (Finsupp.single 0 1) = 0 := by
    rw [coeff_X]; simp [Finsupp.single_eq_single_iff]
  have h3 : (1 : MvPolynomial (Fin 3) ℚ).coeff (Finsupp.single 0 1) = 0 := by
    rw [← C_1, coeff_C]
    exact ite_eq_right_iff.mpr fun h ↦ by have := Finsupp.ext_iff.mp h 0; simp at this
  simp [h1, h2, h3]

/-- **Sharpness witness for linear independence (`α₀ = -2 < -1`)**: at `α = ![-2, 0, 0, 0]`,
the order-`1` Koornwinder family is linearly dependent since `𝒥_{1,0,0} - 𝒥_{0,1,0} = 0`. -/
theorem not_linearIndependent_tetraKoornwinderPoly_neg_two :
    ¬ LinearIndependent ℚ (fun s : {s : Fin 3 →₀ ℕ // s.degree ≤ 1} ↦
      (⟨tetraKoornwinderPoly ℚ ![-2, 0, 0, 0] (s.1 0) (s.1 1) (s.1 2),
        tetraKoornwinderPoly_mem_restrictTotalDegree_of_deg_le ![-2, 0, 0, 0] s.2⟩ :
        restrictTotalDegree (Fin 3) ℚ 1)) := by
  intro hli
  let s₁ : {s : Fin 3 →₀ ℕ // s.degree ≤ 1} := ⟨Finsupp.single 0 1, by simp⟩
  let s₂ : {s : Fin 3 →₀ ℕ // s.degree ≤ 1} := ⟨Finsupp.single 1 1, by simp⟩
  have hne : s₁ ≠ s₂ := fun h ↦ by
    have := congrArg (fun s : {s : Fin 3 →₀ ℕ // s.degree ≤ 1} ↦ s.1 0) h; simp [s₁, s₂] at this
  have h1 : tetraKoornwinderPoly ℚ ![-2, 0, 0, 0] (s₁.1 0) (s₁.1 1) (s₁.1 2) = X 1 + X 2 - 1 := by
    simpa [s₁, Finsupp.single_apply] using
      tetraKoornwinderPoly_neg_two_zero_zero_zero_one_zero_zero.1
  have h2 : tetraKoornwinderPoly ℚ ![-2, 0, 0, 0] (s₂.1 0) (s₂.1 1) (s₂.1 2) = X 1 + X 2 - 1 := by
    simpa [s₂, Finsupp.single_apply] using
      tetraKoornwinderPoly_neg_two_zero_zero_zero_one_zero_zero.2.1
  have heq : (⟨tetraKoornwinderPoly ℚ ![-2, 0, 0, 0] (s₁.1 0) (s₁.1 1) (s₁.1 2),
        tetraKoornwinderPoly_mem_restrictTotalDegree_of_deg_le ![-2, 0, 0, 0] s₁.2⟩ :
        restrictTotalDegree (Fin 3) ℚ 1) =
      ⟨tetraKoornwinderPoly ℚ ![-2, 0, 0, 0] (s₂.1 0) (s₂.1 1) (s₂.1 2),
        tetraKoornwinderPoly_mem_restrictTotalDegree_of_deg_le ![-2, 0, 0, 0] s₂.2⟩ :=
    Subtype.ext (by dsimp only; rw [h1, h2])
  exact hne (hli.injective heq)

/-- **Degree-two degeneracy witness (`α₀ = -2, α₁ = -2`)**: `J_2^{(-2, -2)} = 0`, so
`tetraKoornwinderPoly ℚ ![-2, -2, 0, 0] 2 0 0 = 0` identically, violating nonvanishing and
degree `2`. -/
theorem tetraKoornwinderPoly_neg_two_neg_two_two_zero_zero_eq_zero :
    tetraKoornwinderPoly ℚ ![-2, -2, 0, 0] 2 0 0 = 0 := by
  have hJ : Polynomial.genJacobiPoly ℚ (-2 : ℚ) (-2 : ℚ) 2 = 0 := by
    rw [Polynomial.genJacobiPoly_of_ne ℚ (by norm_num), _root_.Polynomial.jacobiPoly_def,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  rw [tetraKoornwinderPoly_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hJ, Polynomial.homogenizeDeg_zero, zero_mul]

/-- **Nontrivial degree-drop sharpness witness (`α₂ = -5, α₃ = -1`)**: at `(0, 0, 2)`,
`tetraKoornwinderPoly ℚ ![0, 0, -5, -1] 0 0 2 = X 2`, which is nonzero yet has total degree
`1 < 2` and vanishing `X₂^2` coefficient. -/
theorem tetraKoornwinderPoly_neg_five_neg_one_zero_zero_two :
    tetraKoornwinderPoly ℚ ![0, 0, -5, -1] 0 0 2 = X 2 ∧
      (tetraKoornwinderPoly ℚ ![0, 0, -5, -1] 0 0 2).totalDegree = 1 ∧
      (tetraKoornwinderPoly ℚ ![0, 0, -5, -1] 0 0 2).coeff (Finsupp.single 2 2) = 0 := by
  have hc1 : Ring.choose (-1 : ℚ) 2 = 1 := by
    have h := Ring.choose_neg (1 : ℚ) 2
    simp only [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast] at h
    rw [show (1 + (2 : ℕ) - 1 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, Ring.choose_natCast] at h
    norm_num at h; exact h
  have hc2 : Ring.choose (1 : ℚ) 2 = 0 := by
    rw [show (1 : ℚ) = ((1 : ℕ) : ℚ) by norm_num, Ring.choose_natCast]; norm_num
  have hJ : Polynomial.genJacobiPoly ℚ (-3 : ℚ) (-1 : ℚ) 2 =
      _root_.Polynomial.C (1 / 2 : ℚ) * (_root_.Polynomial.X + 1) := by
    rw [Polynomial.genJacobiPoly_of_ne ℚ (by norm_num), _root_.Polynomial.jacobiPoly_def,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [hc1, hc2, zero_mul, mul_zero, mul_one, zero_add,
      show (-3 : ℚ) + (2 : ℕ) = -1 by norm_num, show (-1 : ℚ) + (2 : ℕ) = 1 by norm_num,
      Ring.choose_zero_right, Ring.choose_one_right, pow_zero, pow_one, map_zero,
      show (2 - 1 : ℕ) = 1 by rfl, show (2 - 2 : ℕ) = 0 by rfl]
    exact _root_.Polynomial.funext fun x ↦ by simp; ring
  have h002 : tetraKoornwinderPoly ℚ ![0, 0, -5, -1] 0 0 2 = X 2 := by
    rw [tetraKoornwinderPoly_def]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Polynomial.genJacobiPoly_zero,
      Polynomial.homogenizeDeg_zero_deg, AddMonoidAlgebra.coeff_one_zero, map_one, one_mul,
      Nat.cast_zero, mul_zero, zero_add, add_zero]
    rw [show (Matrix.vecHead ![-5, -1] + 2 : ℚ) = -3 by norm_num,
      show (![0, 0, -5, -1] : Fin 4 → ℚ) 3 = -1 by norm_num, hJ]
    simp only [map_mul, map_add, _root_.Polynomial.aeval_C, _root_.Polynomial.aeval_X, map_one]
    rw [sub_add_cancel, algebraMap_eq, ← mul_assoc, ← C_mul]; norm_num
  refine ⟨h002, ?_, ?_⟩
  · rw [h002, totalDegree_X]
  · rw [h002, coeff_X]; simp [Finsupp.single_eq_single_iff]

end Witnesses

end MvPolynomial

end PaperLib
