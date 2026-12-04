module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.VecNotation
import PaperLib.Dynamics.Hamiltonian.DifferenceForm.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Broken-Cube Three-Dimensional Consistency and Quad-Equation Discriminants

This module develops the universe-polymorphic theory of three-dimensional broken-cube
configurations for partial difference equations on two-dimensional integer lattices
$\mathbb{Z}^2$, together with triangular bilinear face equations, consistency around a broken
cube (CABC), the tetrahedron property, discrete reflection and rotation symmetries of broken-cube
cells, Zariski-open rational solvability, Kleinian symmetry, and quadratic discriminants of
four-variable quad-equations.

## Main definitions

* `PaperLib.Dynamics.IsTriangularBilinear`: triangular bilinear face equations
  $B(x, y, z) = c_{11}(x) y z + c_{10}(x) y + c_{01}(x) z + c_{00}(x)$ with $\deg_x B \ge 1$
  and $\deg_y B = \deg_z B = 1$.
* `PaperLib.Dynamics.BrokenCube`, `PaperLib.Dynamics.BrokenCube.IsSolution`,
  `PaperLib.Dynamics.BrokenCube.IsConsistentAroundBrokenCube`,
  `PaperLib.Dynamics.BrokenCube.HasTetrahedronProperty`: elementary broken-cube configuration
  of four quad-equations ($\mathcal{A}, \mathcal{S}, \mathcal{C}, \mathcal{C}'$) and two
  triangular face equations ($\mathcal{B}, \mathcal{B}'$), solution space, CABC property, and
  tetrahedron property.
* `PaperLib.Dynamics.BrokenCube.horizontalReflect`,
  `PaperLib.Dynamics.BrokenCube.IsVerticallyReflectedSolution`,
  `PaperLib.Dynamics.BrokenCube.IsVerticalAxisRotated180Solution`,
  `PaperLib.Dynamics.BrokenCube.IsVerticalAxisRotated90Solution`: reflection and rotation
  symmetries on broken-cube cells and alternating vertical stacks.
* `PaperLib.Dynamics.IsZariskiOpenDense4`, `PaperLib.Dynamics.IsRationalFunctionOn2`,
  `PaperLib.Dynamics.IsRationalFunctionOn3`, `PaperLib.Dynamics.IsRationalFunctionOn013`,
  `PaperLib.Dynamics.IsRationalFunctionOn4`, `PaperLib.Dynamics.HasPolynomialForm4`,
  `PaperLib.Dynamics.cellBrokenCube`, `PaperLib.Dynamics.autoBrokenCube`,
  `PaperLib.Dynamics.IsPDeltaESystemSolution`, `PaperLib.Dynamics.IsCABCSystem`,
  `PaperLib.Dynamics.PDeltaEHasCABC`, `PaperLib.Dynamics.HasTetrahedronSystem`: Zariski-open
  rational solvability and cell-by-cell broken-cube embedding of P$\Delta$E systems on
  $\mathbb{Z}^2$.
* `PaperLib.Dynamics.HasKleinianSymmetry`, `PaperLib.Dynamics.IsAffineLinearQuad`,
  `PaperLib.Dynamics.IsMultiQuadraticQuad`, `PaperLib.Dynamics.quadDiscriminant`: Kleinian
  symmetry, degree structure, and quadratic discriminants of four-variable quad-equations.

## Main results

* `PaperLib.Dynamics.IsTriangularBilinear.solve_y_and_z`,
  `PaperLib.Dynamics.IsTriangularBilinear.solve_y_iff`,
  `PaperLib.Dynamics.IsTriangularBilinear.solve_z_iff`,
  `PaperLib.Dynamics.IsTriangularBilinear.exists_hy_den_ne_zero`,
  `PaperLib.Dynamics.IsTriangularBilinear.exists_hz_den_ne_zero`: unique rational solvability
  and non-vanishing denominator loci for triangular bilinear equations.
* `PaperLib.Dynamics.BrokenCube.IsConsistentAroundBrokenCube.v12FromB'_eq_v12FromC'`,
  `PaperLib.Dynamics.BrokenCube.IsConsistentAroundBrokenCube.isSolution`,
  `PaperLib.Dynamics.BrokenCube.IsConsistentAroundBrokenCube.eq_of_isSolution`,
  `PaperLib.Dynamics.BrokenCube.isSolution_of_five_relations`,
  `PaperLib.Dynamics.BrokenCube.isConsistentAroundBrokenCube_of_five_relations`: unique vertex
  propagation and five-relation reduction for CABC.
* `PaperLib.Dynamics.BrokenCube.horizontalReflect_horizontalReflect`,
  `PaperLib.Dynamics.BrokenCube.isSolution_horizontalReflect_iff`,
  `PaperLib.Dynamics.BrokenCube.isVerticallyReflectedSolution_shared_top_face`,
  `PaperLib.Dynamics.BrokenCube.horizontalReflect_shared_right_face`: involutive reflection
  and shared-interface stacking lemmas.
* `PaperLib.Dynamics.IsZariskiOpenDense4.nonempty`,
  `PaperLib.Dynamics.hasPolynomialForm4_of_mvPolynomial`,
  `PaperLib.Dynamics.cellBrokenCube_const`,
  `PaperLib.Dynamics.IsPDeltaESystemSolution.cellBrokenCube_isSolution`,
  `PaperLib.Dynamics.isPDeltaESystemSolution_iff_cellBrokenCube_isSolution`: non-emptiness of
  Zariski-open dense domains and equivalence between P$\Delta$E and cell broken-cube solutions.
* `PaperLib.Dynamics.HasKleinianSymmetry.swap_both`,
  `PaperLib.Dynamics.IsMultiQuadraticQuad.of_hasKleinianSymmetry`,
  `PaperLib.Dynamics.quadDiscriminant_C_mul_X_sq_add_C_mul_X_add_C`: Kleinian-symmetry
  propagation of multi-quadraticity and explicit quadratic discriminant evaluation.

## References

* N. Nakazono, *Properties of the Non-Autonomous Lattice Sine-Gordon Equation: Consistency around
  a Broken Cube Property*, SIGMA (2022), doi:10.3842/sigma.2022.032.
* V. E. Adler, A. I. Bobenko, and Yu. B. Suris, *Classification of Integrable Equations on
  Quad-Graphs. The Consistency Approach*, Comm. Math. Phys. (2003),
  doi:10.1007/s00220-002-0762-8.
* R. Boll, *Classification of 3D Consistent Quad-Equations*, J. Nonlinear Math. Phys. (2011),
  doi:10.1142/s1402925111001647.
* J. Hietarinta, N. Joshi, and F. W. Nijhoff, *Discrete Systems and Integrability*,
  Cambridge University Press (2016), doi:10.1017/cbo9781107337411.
-/

public section

namespace PaperLib.Dynamics

universe u

/-! ### Triangular Bilinear Face Equations -/

/-- A three-variable function $B(x, y, z)$ over a field $K$ admits a triangular bilinear
polynomial representation $B(x, y, z) = c_{11}(x) y z + c_{10}(x) y + c_{01}(x) z + c_{00}(x)$
with at least one coefficient polynomial of degree $\ge 1$ in $x$ and neither the $y$-leading nor
the $z$-leading coefficient polynomial identically zero. Over an infinite field $K$, the
polynomial representation is unique, so this captures $\deg_x B \ge 1$ and
$\deg_y B = \deg_z B = 1$. -/
def IsTriangularBilinear {K : Type u} [Field K] (B : K → K → K → K) : Prop :=
  ∃ c₁₁ c₁₀ c₀₁ c₀₀ : Polynomial K,
    (∀ x y z : K,
      B x y z =
        c₁₁.eval x * y * z + c₁₀.eval x * y + c₀₁.eval x * z + c₀₀.eval x) ∧
    (1 ≤ c₁₁.natDegree ∨ 1 ≤ c₁₀.natDegree ∨ 1 ≤ c₀₁.natDegree ∨ 1 ≤ c₀₀.natDegree) ∧
    (c₁₁ ≠ 0 ∨ c₁₀ ≠ 0) ∧
    (c₁₁ ≠ 0 ∨ c₀₁ ≠ 0)

theorem isTriangularBilinear_def {K : Type u} [Field K] (B : K → K → K → K) :
    IsTriangularBilinear B =
      (∃ c₁₁ c₁₀ c₀₁ c₀₀ : Polynomial K,
        (∀ x y z : K,
          B x y z =
            c₁₁.eval x * y * z + c₁₀.eval x * y + c₀₁.eval x * z + c₀₀.eval x) ∧
        (1 ≤ c₁₁.natDegree ∨ 1 ≤ c₁₀.natDegree ∨ 1 ≤ c₀₁.natDegree ∨ 1 ≤ c₀₀.natDegree) ∧
        (c₁₁ ≠ 0 ∨ c₁₀ ≠ 0) ∧
        (c₁₁ ≠ 0 ∨ c₀₁ ≠ 0)) := by
  rfl

theorem isTriangularBilinear_iff {K : Type u} [Field K] (B : K → K → K → K) :
    IsTriangularBilinear B ↔
      ∃ c₁₁ c₁₀ c₀₁ c₀₀ : Polynomial K,
        (∀ x y z : K,
          B x y z =
            c₁₁.eval x * y * z + c₁₀.eval x * y + c₀₁.eval x * z + c₀₀.eval x) ∧
        (1 ≤ c₁₁.natDegree ∨ 1 ≤ c₁₀.natDegree ∨ 1 ≤ c₀₁.natDegree ∨ 1 ≤ c₀₀.natDegree) ∧
        (c₁₁ ≠ 0 ∨ c₁₀ ≠ 0) ∧
        (c₁₁ ≠ 0 ∨ c₀₁ ≠ 0) :=
  Iff.rfl

/-- When a triangular equation $B(x, y, z) = c_{11}(x) y z + c_{10}(x) y + c_{01}(x) z + c_{00}(x)$
vanishes, $y$ and $z$ are uniquely determined as rational functions of the remaining two arguments
whenever the affine denominators $c_{11}(x) z + c_{10}(x)$ and $c_{11}(x) y + c_{01}(x)$ are
non-zero. -/
theorem IsTriangularBilinear.solve_y_and_z {K : Type u} [Field K]
    {B : K → K → K → K} {c₁₁ c₁₀ c₀₁ c₀₀ : Polynomial K}
    (hB : ∀ x y z : K,
      B x y z = c₁₁.eval x * y * z + c₁₀.eval x * y + c₀₁.eval x * z + c₀₀.eval x)
    {x y z : K} (hzero : B x y z = 0)
    (hy_den : c₁₁.eval x * z + c₁₀.eval x ≠ 0)
    (hz_den : c₁₁.eval x * y + c₀₁.eval x ≠ 0) :
    y = -(c₀₁.eval x * z + c₀₀.eval x) / (c₁₁.eval x * z + c₁₀.eval x) ∧
      z = -(c₁₀.eval x * y + c₀₀.eval x) / (c₁₁.eval x * y + c₀₁.eval x) := by
  have heq := hB x y z
  rw [hzero] at heq
  refine ⟨?_, ?_⟩
  · rw [eq_div_iff hy_den]
    linear_combination -heq
  · rw [eq_div_iff hz_den]
    linear_combination -heq

/-- When $B(x, y, z) = c_{11}(x) y z + c_{10}(x) y + c_{01}(x) z + c_{00}(x)$ and the affine
denominator $c_{11}(x) z + c_{10}(x)$ is non-zero, $B(x, y, z) = 0$ holds if and only if
$y = -(c_{01}(x) z + c_{00}(x)) / (c_{11}(x) z + c_{10}(x))$. -/
theorem IsTriangularBilinear.solve_y_iff {K : Type u} [Field K]
    {B : K → K → K → K} {c₁₁ c₁₀ c₀₁ c₀₀ : Polynomial K}
    (hB : ∀ x y z : K,
      B x y z = c₁₁.eval x * y * z + c₁₀.eval x * y + c₀₁.eval x * z + c₀₀.eval x)
    {x y z : K} (hy_den : c₁₁.eval x * z + c₁₀.eval x ≠ 0) :
    B x y z = 0 ↔ y = -(c₀₁.eval x * z + c₀₀.eval x) / (c₁₁.eval x * z + c₁₀.eval x) := by
  rw [hB x y z, eq_div_iff hy_den]
  constructor <;> intro h <;> linear_combination h

/-- When $B(x, y, z) = c_{11}(x) y z + c_{10}(x) y + c_{01}(x) z + c_{00}(x)$ and the affine
denominator $c_{11}(x) y + c_{01}(x)$ is non-zero, $B(x, y, z) = 0$ holds if and only if
$z = -(c_{10}(x) y + c_{00}(x)) / (c_{11}(x) y + c_{01}(x))$. -/
theorem IsTriangularBilinear.solve_z_iff {K : Type u} [Field K]
    {B : K → K → K → K} {c₁₁ c₁₀ c₀₁ c₀₀ : Polynomial K}
    (hB : ∀ x y z : K,
      B x y z = c₁₁.eval x * y * z + c₁₀.eval x * y + c₀₁.eval x * z + c₀₀.eval x)
    {x y z : K} (hz_den : c₁₁.eval x * y + c₀₁.eval x ≠ 0) :
    B x y z = 0 ↔ z = -(c₁₀.eval x * y + c₀₀.eval x) / (c₁₁.eval x * y + c₀₁.eval x) := by
  rw [hB x y z, eq_div_iff hz_den]
  constructor <;> intro h <;> linear_combination h

private theorem exists_eval_ne_zero_of_ne_zero {K : Type u} [Field K] [Infinite K]
    {p : Polynomial K} (hp : p ≠ 0) : ∃ x : K, p.eval x ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset p.roots.toFinset
  exact ⟨x, fun h0 => hx (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr h0))⟩

/-- Over an infinite field $K$, the non-vanishing leading $y$-term condition $c_{11} \neq 0 \vee
c_{10} \neq 0$ guarantees that the rational denominator $c_{11}(x) z + c_{10}(x)$ is non-zero
on a non-empty locus. -/
theorem IsTriangularBilinear.exists_hy_den_ne_zero {K : Type u} [Field K] [Infinite K]
    {c₁₁ c₁₀ : Polynomial K} (h : c₁₁ ≠ 0 ∨ c₁₀ ≠ 0) :
    ∃ x z : K, c₁₁.eval x * z + c₁₀.eval x ≠ 0 := by
  rcases h with hc₁₁ | hc₁₀
  · obtain ⟨x, hx⟩ := exists_eval_ne_zero_of_ne_zero hc₁₁
    by_cases h0 : c₁₀.eval x = 0
    · exact ⟨x, 1, by simp [h0, hx]⟩
    · exact ⟨x, 0, by simp [h0]⟩
  · obtain ⟨x, hx⟩ := exists_eval_ne_zero_of_ne_zero hc₁₀
    exact ⟨x, 0, by simp [hx]⟩

/-- Over an infinite field $K$, the non-vanishing leading $z$-term condition $c_{11} \neq 0 \vee
c_{01} \neq 0$ guarantees that the rational denominator $c_{11}(x) y + c_{01}(x)$ is non-zero
on a non-empty locus. -/
theorem IsTriangularBilinear.exists_hz_den_ne_zero {K : Type u} [Field K] [Infinite K]
    {c₁₁ c₀₁ : Polynomial K} (h : c₁₁ ≠ 0 ∨ c₀₁ ≠ 0) :
    ∃ x y : K, c₁₁.eval x * y + c₀₁.eval x ≠ 0 :=
  IsTriangularBilinear.exists_hy_den_ne_zero h

/-! ### Broken Cube Configuration, CABC Property, and Tetrahedron Property -/

/-- A broken cube configuration of four quadrilateral equations (`quadA` on the bottom face,
`quadS` on the interior diagonal slice, `quadC` on the front face, and `quadC'` on the back face)
and two triangular equations (`triB` on the left face and `triB'` on the right face) associated
with an elementary cubic cell carrying eight vertex variables
$(u_0, u_1, u_2, u_{12}, v_0, v_1, v_2, v_{12}) \in K^8$. -/
@[ext]
structure BrokenCube (K : Type u) where
  /-- The quad-equation $\mathcal{A}(u_0, u_1, u_2, u_{12})$ on the bottom face of the cube. -/
  quadA : K → K → K → K → K
  /-- The quad-equation $\mathcal{S}(u_0, u_1, v_2, v_{12})$ on the interior diagonal slice of the
  cube. -/
  quadS : K → K → K → K → K
  /-- The triangular equation $\mathcal{B}(u_0, v_0, v_2)$ on the left face of the cube. -/
  triB : K → K → K → K
  /-- The triangular equation $\mathcal{B}'(u_1, v_1, v_{12})$ on the right face of the cube. -/
  triB' : K → K → K → K
  /-- The quad-equation $\mathcal{C}(u_0, u_1, v_0, v_1)$ on the front face of the cube. -/
  quadC : K → K → K → K → K
  /-- The quad-equation $\mathcal{C}'(u_2, u_{12}, v_2, v_{12})$ on the back face of the cube. -/
  quadC' : K → K → K → K → K

/-- An eight-tuple of vertex values
$(u_0, u_1, u_2, u_{12}, v_0, v_1, v_2, v_{12}) \in K^8$ satisfies the broken-cube system
if all four quad-equations and both triangular equations vanish:
$\mathcal{A}(u_0, u_1, u_2, u_{12}) = 0$, $\mathcal{S}(u_0, u_1, v_2, v_{12}) = 0$,
$\mathcal{B}(u_0, v_0, v_2) = 0$, $\mathcal{B}'(u_1, v_1, v_{12}) = 0$,
$\mathcal{C}(u_0, u_1, v_0, v_1) = 0$, and $\mathcal{C}'(u_2, u_{12}, v_2, v_{12}) = 0$. -/
def BrokenCube.IsSolution {K : Type u} [Zero K] (cube : BrokenCube K)
    (u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ : K) : Prop :=
  cube.quadA u₀ u₁ u₂ u₁₂ = 0 ∧
    cube.quadS u₀ u₁ v₂ v₁₂ = 0 ∧
    cube.triB u₀ v₀ v₂ = 0 ∧
    cube.triB' u₁ v₁ v₁₂ = 0 ∧
    cube.quadC u₀ u₁ v₀ v₁ = 0 ∧
    cube.quadC' u₂ u₁₂ v₂ v₁₂ = 0

theorem BrokenCube.isSolution_def {K : Type u} [Zero K] (cube : BrokenCube K)
    (u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ : K) :
    cube.IsSolution u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ =
      (cube.quadA u₀ u₁ u₂ u₁₂ = 0 ∧
        cube.quadS u₀ u₁ v₂ v₁₂ = 0 ∧
        cube.triB u₀ v₀ v₂ = 0 ∧
        cube.triB' u₁ v₁ v₁₂ = 0 ∧
        cube.quadC u₀ u₁ v₀ v₁ = 0 ∧
        cube.quadC' u₂ u₁₂ v₂ v₁₂ = 0) := by
  rfl

@[grind =]
theorem BrokenCube.isSolution_iff {K : Type u} [Zero K] (cube : BrokenCube K)
    (u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ : K) :
    cube.IsSolution u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ ↔
      cube.quadA u₀ u₁ u₂ u₁₂ = 0 ∧
        cube.quadS u₀ u₁ v₂ v₁₂ = 0 ∧
        cube.triB u₀ v₀ v₂ = 0 ∧
        cube.triB' u₁ v₁ v₁₂ = 0 ∧
        cube.quadC u₀ u₁ v₀ v₁ = 0 ∧
        cube.quadC' u₂ u₁₂ v₂ v₁₂ = 0 :=
  Iff.rfl

/-- A broken cube satisfies the consistency around a broken cube (CABC) property on an initial-value
domain `dom` with respect to intermediate vertex solvers `solveU12` (uniquely solving
$\mathcal{A} = 0$), `solveV1` (uniquely solving $\mathcal{C} = 0$), `solveV2` (uniquely solving
$\mathcal{B} = 0$), and the three expressions `v12FromS` (uniquely solving $\mathcal{S} = 0$),
`v12FromB'` (uniquely solving $\mathcal{B}' = 0$), and `v12FromC'` (uniquely solving
$\mathcal{C}' = 0$) for $v_{12}$ in terms of the initial values $(u_0, u_1, u_2, v_0)$ if, for all
$(u_0, u_1, u_2, v_0)$ satisfying `dom`, each of the six equations uniquely determines its target
vertex value and the three resulting expressions for $v_{12}$ coincide. -/
def BrokenCube.IsConsistentAroundBrokenCube {K : Type u} [Zero K] (cube : BrokenCube K)
    (dom : K → K → K → K → Prop)
    (solveU12 : K → K → K → K)
    (solveV1 : K → K → K → K)
    (solveV2 : K → K → K)
    (v12FromS v12FromB' v12FromC' : K → K → K → K → K) : Prop :=
  ∀ u₀ u₁ u₂ v₀ : K, dom u₀ u₁ u₂ v₀ →
    (∀ u₁₂ : K, cube.quadA u₀ u₁ u₂ u₁₂ = 0 ↔ u₁₂ = solveU12 u₀ u₁ u₂) ∧
      (∀ v₁ : K, cube.quadC u₀ u₁ v₀ v₁ = 0 ↔ v₁ = solveV1 u₀ u₁ v₀) ∧
      (∀ v₂ : K, cube.triB u₀ v₀ v₂ = 0 ↔ v₂ = solveV2 u₀ v₀) ∧
      (∀ v₁₂ : K,
        cube.quadS u₀ u₁ (solveV2 u₀ v₀) v₁₂ = 0 ↔ v₁₂ = v12FromS u₀ u₁ u₂ v₀) ∧
      (∀ v₁₂ : K,
        cube.triB' u₁ (solveV1 u₀ u₁ v₀) v₁₂ = 0 ↔ v₁₂ = v12FromB' u₀ u₁ u₂ v₀) ∧
      (∀ v₁₂ : K,
        cube.quadC' u₂ (solveU12 u₀ u₁ u₂) (solveV2 u₀ v₀) v₁₂ = 0 ↔
          v₁₂ = v12FromC' u₀ u₁ u₂ v₀) ∧
      v12FromS u₀ u₁ u₂ v₀ = v12FromB' u₀ u₁ u₂ v₀ ∧
      v12FromS u₀ u₁ u₂ v₀ = v12FromC' u₀ u₁ u₂ v₀

theorem BrokenCube.isConsistentAroundBrokenCube_def {K : Type u} [Zero K] (cube : BrokenCube K)
    (dom : K → K → K → K → Prop)
    (solveU12 : K → K → K → K)
    (solveV1 : K → K → K → K)
    (solveV2 : K → K → K)
    (v12FromS v12FromB' v12FromC' : K → K → K → K → K) :
    cube.IsConsistentAroundBrokenCube dom solveU12 solveV1 solveV2
        v12FromS v12FromB' v12FromC' =
      (∀ u₀ u₁ u₂ v₀ : K, dom u₀ u₁ u₂ v₀ →
        (∀ u₁₂ : K, cube.quadA u₀ u₁ u₂ u₁₂ = 0 ↔ u₁₂ = solveU12 u₀ u₁ u₂) ∧
          (∀ v₁ : K, cube.quadC u₀ u₁ v₀ v₁ = 0 ↔ v₁ = solveV1 u₀ u₁ v₀) ∧
          (∀ v₂ : K, cube.triB u₀ v₀ v₂ = 0 ↔ v₂ = solveV2 u₀ v₀) ∧
          (∀ v₁₂ : K,
            cube.quadS u₀ u₁ (solveV2 u₀ v₀) v₁₂ = 0 ↔ v₁₂ = v12FromS u₀ u₁ u₂ v₀) ∧
          (∀ v₁₂ : K,
            cube.triB' u₁ (solveV1 u₀ u₁ v₀) v₁₂ = 0 ↔ v₁₂ = v12FromB' u₀ u₁ u₂ v₀) ∧
          (∀ v₁₂ : K,
            cube.quadC' u₂ (solveU12 u₀ u₁ u₂) (solveV2 u₀ v₀) v₁₂ = 0 ↔
              v₁₂ = v12FromC' u₀ u₁ u₂ v₀) ∧
          v12FromS u₀ u₁ u₂ v₀ = v12FromB' u₀ u₁ u₂ v₀ ∧
          v12FromS u₀ u₁ u₂ v₀ = v12FromC' u₀ u₁ u₂ v₀) := by
  rfl

theorem BrokenCube.isConsistentAroundBrokenCube_iff {K : Type u} [Zero K] (cube : BrokenCube K)
    (dom : K → K → K → K → Prop)
    (solveU12 : K → K → K → K)
    (solveV1 : K → K → K → K)
    (solveV2 : K → K → K)
    (v12FromS v12FromB' v12FromC' : K → K → K → K → K) :
    cube.IsConsistentAroundBrokenCube dom solveU12 solveV1 solveV2
        v12FromS v12FromB' v12FromC' ↔
      ∀ u₀ u₁ u₂ v₀ : K, dom u₀ u₁ u₂ v₀ →
        (∀ u₁₂ : K, cube.quadA u₀ u₁ u₂ u₁₂ = 0 ↔ u₁₂ = solveU12 u₀ u₁ u₂) ∧
          (∀ v₁ : K, cube.quadC u₀ u₁ v₀ v₁ = 0 ↔ v₁ = solveV1 u₀ u₁ v₀) ∧
          (∀ v₂ : K, cube.triB u₀ v₀ v₂ = 0 ↔ v₂ = solveV2 u₀ v₀) ∧
          (∀ v₁₂ : K,
            cube.quadS u₀ u₁ (solveV2 u₀ v₀) v₁₂ = 0 ↔ v₁₂ = v12FromS u₀ u₁ u₂ v₀) ∧
          (∀ v₁₂ : K,
            cube.triB' u₁ (solveV1 u₀ u₁ v₀) v₁₂ = 0 ↔ v₁₂ = v12FromB' u₀ u₁ u₂ v₀) ∧
          (∀ v₁₂ : K,
            cube.quadC' u₂ (solveU12 u₀ u₁ u₂) (solveV2 u₀ v₀) v₁₂ = 0 ↔
              v₁₂ = v12FromC' u₀ u₁ u₂ v₀) ∧
          v12FromS u₀ u₁ u₂ v₀ = v12FromB' u₀ u₁ u₂ v₀ ∧
          v12FromS u₀ u₁ u₂ v₀ = v12FromC' u₀ u₁ u₂ v₀ :=
  Iff.rfl

/-- Under `IsConsistentAroundBrokenCube`, the expression for $v_{12}$ obtained from
$\mathcal{B}' = 0$ agrees with the expression obtained from $\mathcal{C}' = 0$. -/
theorem BrokenCube.IsConsistentAroundBrokenCube.v12FromB'_eq_v12FromC' {K : Type u} [Zero K]
    {cube : BrokenCube K} {dom : K → K → K → K → Prop}
    {solveU12 : K → K → K → K} {solveV1 : K → K → K → K} {solveV2 : K → K → K}
    {v12FromS v12FromB' v12FromC' : K → K → K → K → K}
    (hcabc : cube.IsConsistentAroundBrokenCube dom solveU12 solveV1 solveV2
      v12FromS v12FromB' v12FromC')
    {u₀ u₁ u₂ v₀ : K} (hdom : dom u₀ u₁ u₂ v₀) :
    v12FromB' u₀ u₁ u₂ v₀ = v12FromC' u₀ u₁ u₂ v₀ := by
  obtain ⟨_, _, _, _, _, _, hSB', hSC'⟩ := hcabc u₀ u₁ u₂ v₀ hdom
  exact hSB'.symm.trans hSC'

/-- Under `IsConsistentAroundBrokenCube`, the eight vertex values generated from initial values
$(u_0, u_1, u_2, v_0)$ in `dom` form a solution of all six broken-cube equations. -/
theorem BrokenCube.IsConsistentAroundBrokenCube.isSolution {K : Type u} [Zero K]
    {cube : BrokenCube K} {dom : K → K → K → K → Prop}
    {solveU12 : K → K → K → K} {solveV1 : K → K → K → K} {solveV2 : K → K → K}
    {v12FromS v12FromB' v12FromC' : K → K → K → K → K}
    (hcabc : cube.IsConsistentAroundBrokenCube dom solveU12 solveV1 solveV2
      v12FromS v12FromB' v12FromC')
    {u₀ u₁ u₂ v₀ : K} (hdom : dom u₀ u₁ u₂ v₀) :
    cube.IsSolution u₀ u₁ u₂ (solveU12 u₀ u₁ u₂) v₀ (solveV1 u₀ u₁ v₀) (solveV2 u₀ v₀)
      (v12FromS u₀ u₁ u₂ v₀) := by
  obtain ⟨hA, hC, hB, hS, hB', hC', hSB', hSC'⟩ := hcabc u₀ u₁ u₂ v₀ hdom
  exact ⟨(hA _).mpr rfl, (hS _).mpr rfl, (hB _).mpr rfl, (hB' _).mpr hSB',
    (hC _).mpr rfl, (hC' _).mpr hSC'⟩

/-- Under `IsConsistentAroundBrokenCube`, any solution of the broken-cube equations extending
initial values $(u_0, u_1, u_2, v_0)$ in `dom` coincides uniquely with the solver outputs. -/
theorem BrokenCube.IsConsistentAroundBrokenCube.eq_of_isSolution {K : Type u} [Zero K]
    {cube : BrokenCube K} {dom : K → K → K → K → Prop}
    {solveU12 : K → K → K → K} {solveV1 : K → K → K → K} {solveV2 : K → K → K}
    {v12FromS v12FromB' v12FromC' : K → K → K → K → K}
    (hcabc : cube.IsConsistentAroundBrokenCube dom solveU12 solveV1 solveV2
      v12FromS v12FromB' v12FromC')
    {u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ : K} (hdom : dom u₀ u₁ u₂ v₀)
    (hsol : cube.IsSolution u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂) :
    u₁₂ = solveU12 u₀ u₁ u₂ ∧
      v₁ = solveV1 u₀ u₁ v₀ ∧
      v₂ = solveV2 u₀ v₀ ∧
      v₁₂ = v12FromS u₀ u₁ u₂ v₀ := by
  obtain ⟨hA, hC, hB, hS, _, _, _, _⟩ := hcabc u₀ u₁ u₂ v₀ hdom
  obtain ⟨hsA, hsS, hsB, _, hsC, _⟩ := hsol
  have hu₁₂ : u₁₂ = solveU12 u₀ u₁ u₂ := (hA u₁₂).mp hsA
  have hv₁ : v₁ = solveV1 u₀ u₁ v₀ := (hC v₁).mp hsC
  have hv₂ : v₂ = solveV2 u₀ v₀ := (hB v₂).mp hsB
  rw [hv₂] at hsS
  exact ⟨hu₁₂, hv₁, hv₂, (hS v₁₂).mp hsS⟩

/-- If the interior diagonal slice equation $\mathcal{S}(u_0, u_1, v_2, v_{12}) = 0$ is a
consequence of the bottom equation $\mathcal{A}(u_0, u_1, u_2, u_{12}) = 0$ and the back equation
$\mathcal{C}'(u_2, u_{12}, v_2, v_{12}) = 0$, then the five relations
$\mathcal{A} = 0$, $\mathcal{B} = 0$, $\mathcal{B}' = 0$, $\mathcal{C} = 0$, $\mathcal{C}' = 0$
suffice to establish the full six-equation broken-cube system. -/
theorem BrokenCube.isSolution_of_five_relations {K : Type u} [Zero K] (cube : BrokenCube K)
    {u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ : K}
    (hS : cube.quadA u₀ u₁ u₂ u₁₂ = 0 → cube.quadC' u₂ u₁₂ v₂ v₁₂ = 0 →
      cube.quadS u₀ u₁ v₂ v₁₂ = 0)
    (hA : cube.quadA u₀ u₁ u₂ u₁₂ = 0)
    (hB : cube.triB u₀ v₀ v₂ = 0)
    (hB' : cube.triB' u₁ v₁ v₁₂ = 0)
    (hC : cube.quadC u₀ u₁ v₀ v₁ = 0)
    (hC' : cube.quadC' u₂ u₁₂ v₂ v₁₂ = 0) :
    cube.IsSolution u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ :=
  ⟨hA, hS hA hC', hB, hB', hC, hC'⟩

/-- Five-relation CABC criterion: when $\mathcal{A} = 0$ and $\mathcal{C}' = 0$ imply
$\mathcal{S} = 0$, unique solvability of $\mathcal{A}, \mathcal{C}, \mathcal{B}, \mathcal{S},
\mathcal{B}', \mathcal{C}'$ together with agreement of the two remaining expressions
`v12FromB' = v12FromC'` yields full consistency around the broken cube. -/
theorem BrokenCube.isConsistentAroundBrokenCube_of_five_relations {K : Type u} [Zero K]
    (cube : BrokenCube K)
    (dom : K → K → K → K → Prop)
    (solveU12 : K → K → K → K)
    (solveV1 : K → K → K → K)
    (solveV2 : K → K → K)
    (v12FromS v12FromB' v12FromC' : K → K → K → K → K)
    (hS_impl : ∀ u₀ u₁ u₂ v₀ u₁₂ v₂ v₁₂ : K,
      dom u₀ u₁ u₂ v₀ →
      cube.quadA u₀ u₁ u₂ u₁₂ = 0 →
      cube.quadC' u₂ u₁₂ v₂ v₁₂ = 0 →
      cube.quadS u₀ u₁ v₂ v₁₂ = 0)
    (hsolvers : ∀ u₀ u₁ u₂ v₀ : K, dom u₀ u₁ u₂ v₀ →
      (∀ u₁₂ : K, cube.quadA u₀ u₁ u₂ u₁₂ = 0 ↔ u₁₂ = solveU12 u₀ u₁ u₂) ∧
        (∀ v₁ : K, cube.quadC u₀ u₁ v₀ v₁ = 0 ↔ v₁ = solveV1 u₀ u₁ v₀) ∧
        (∀ v₂ : K, cube.triB u₀ v₀ v₂ = 0 ↔ v₂ = solveV2 u₀ v₀) ∧
        (∀ v₁₂ : K,
          cube.quadS u₀ u₁ (solveV2 u₀ v₀) v₁₂ = 0 ↔ v₁₂ = v12FromS u₀ u₁ u₂ v₀) ∧
        (∀ v₁₂ : K,
          cube.triB' u₁ (solveV1 u₀ u₁ v₀) v₁₂ = 0 ↔ v₁₂ = v12FromB' u₀ u₁ u₂ v₀) ∧
        (∀ v₁₂ : K,
          cube.quadC' u₂ (solveU12 u₀ u₁ u₂) (solveV2 u₀ v₀) v₁₂ = 0 ↔
            v₁₂ = v12FromC' u₀ u₁ u₂ v₀) ∧
        v12FromB' u₀ u₁ u₂ v₀ = v12FromC' u₀ u₁ u₂ v₀) :
    cube.IsConsistentAroundBrokenCube dom solveU12 solveV1 solveV2
      v12FromS v12FromB' v12FromC' := by
  intro u₀ u₁ u₂ v₀ hdom
  obtain ⟨hA, hC, hB, hS, hB', hC', hBC'⟩ := hsolvers u₀ u₁ u₂ v₀ hdom
  have hSval : cube.quadS u₀ u₁ (solveV2 u₀ v₀) (v12FromC' u₀ u₁ u₂ v₀) = 0 :=
    hS_impl u₀ u₁ u₂ v₀ (solveU12 u₀ u₁ u₂) (solveV2 u₀ v₀) (v12FromC' u₀ u₁ u₂ v₀)
      hdom ((hA _).mpr rfl) ((hC' _).mpr rfl)
  have hSC' : v12FromS u₀ u₁ u₂ v₀ = v12FromC' u₀ u₁ u₂ v₀ := ((hS _).mp hSval).symm
  exact ⟨hA, hC, hB, hS, hB', hC', hSC'.trans hBC'.symm, hSC'⟩

/-- A broken cube satisfies the tetrahedron property on a domain `dom` with respect to
quad-equations $\mathcal{K}_1$ and $\mathcal{K}_2$ if every solution
$(u_0, u_1, u_2, u_{12}, v_0, v_1, v_2, v_{12})$ of the broken-cube equations in `dom` satisfies
the tetrahedron equations $\mathcal{K}_1(u_0, u_1, v_0, v_{12}) = 0$ and
$\mathcal{K}_2(u_0, u_1, v_1, v_2) = 0$. -/
def BrokenCube.HasTetrahedronProperty {K : Type u} [Zero K] (cube : BrokenCube K)
    (dom : K → K → K → K → K → K → K → K → Prop)
    (K₁ K₂ : K → K → K → K → K) : Prop :=
  ∀ u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ : K,
    dom u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ →
    cube.IsSolution u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ →
    K₁ u₀ u₁ v₀ v₁₂ = 0 ∧ K₂ u₀ u₁ v₁ v₂ = 0

theorem BrokenCube.hasTetrahedronProperty_def {K : Type u} [Zero K] (cube : BrokenCube K)
    (dom : K → K → K → K → K → K → K → K → Prop)
    (K₁ K₂ : K → K → K → K → K) :
    cube.HasTetrahedronProperty dom K₁ K₂ =
      (∀ u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ : K,
        dom u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ →
        cube.IsSolution u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ →
        K₁ u₀ u₁ v₀ v₁₂ = 0 ∧ K₂ u₀ u₁ v₁ v₂ = 0) := by
  rfl

theorem BrokenCube.hasTetrahedronProperty_iff {K : Type u} [Zero K] (cube : BrokenCube K)
    (dom : K → K → K → K → K → K → K → K → Prop)
    (K₁ K₂ : K → K → K → K → K) :
    cube.HasTetrahedronProperty dom K₁ K₂ ↔
      ∀ u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ : K,
        dom u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ →
        cube.IsSolution u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ →
        K₁ u₀ u₁ v₀ v₁₂ = 0 ∧ K₂ u₀ u₁ v₁ v₂ = 0 :=
  Iff.rfl

/-! ### Reflections and Rotations of a Broken Cube -/

/-- Horizontal reflection of a broken cube exchanging the left vertices $(u_0, u_2, v_0, v_2)$
with the right vertices $(u_1, u_{12}, v_1, v_{12})$ and swapping the left and right triangular
face equations $\mathcal{B}$ and $\mathcal{B}'$. -/
@[expose] def BrokenCube.horizontalReflect {K : Type u} (cube : BrokenCube K) : BrokenCube K where
  quadA u₀ u₁ u₂ u₁₂ := cube.quadA u₁ u₀ u₁₂ u₂
  quadS u₀ u₁ v₂ v₁₂ := cube.quadS u₁ u₀ v₁₂ v₂
  triB := cube.triB'
  triB' := cube.triB
  quadC u₀ u₁ v₀ v₁ := cube.quadC u₁ u₀ v₁ v₀
  quadC' u₂ u₁₂ v₂ v₁₂ := cube.quadC' u₁₂ u₂ v₁₂ v₂

theorem BrokenCube.horizontalReflect_def {K : Type u} (cube : BrokenCube K) :
    cube.horizontalReflect =
      { quadA := fun u₀ u₁ u₂ u₁₂ => cube.quadA u₁ u₀ u₁₂ u₂
        quadS := fun u₀ u₁ v₂ v₁₂ => cube.quadS u₁ u₀ v₁₂ v₂
        triB := cube.triB'
        triB' := cube.triB
        quadC := fun u₀ u₁ v₀ v₁ => cube.quadC u₁ u₀ v₁ v₀
        quadC' := fun u₂ u₁₂ v₂ v₁₂ => cube.quadC' u₁₂ u₂ v₁₂ v₂ } := by
  rfl

/-- Horizontal reflection of a broken cube is an involution. -/
@[simp, grind =]
theorem BrokenCube.horizontalReflect_horizontalReflect {K : Type u} (cube : BrokenCube K) :
    cube.horizontalReflect.horizontalReflect = cube := by
  rfl

/-- An eight-tuple of vertex values satisfies the horizontally reflected broken cube if and only if
the reflected eight-tuple $(u_1, u_0, u_{12}, u_2, v_1, v_0, v_{12}, v_2)$ satisfies the original
broken cube. -/
theorem BrokenCube.isSolution_horizontalReflect_iff {K : Type u} [Zero K] (cube : BrokenCube K)
    (u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ : K) :
    cube.horizontalReflect.IsSolution u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ ↔
      cube.IsSolution u₁ u₀ u₁₂ u₂ v₁ v₀ v₁₂ v₂ := by
  simp only [BrokenCube.IsSolution, BrokenCube.horizontalReflect]
  tauto

/-- Satisfaction of the broken-cube equations after reflecting the cube across a horizontal plane
through its centre, exchanging the bottom vertices $(u_0, u_1, u_2, u_{12})$ with the top vertices
$(v_0, v_1, v_2, v_{12})$ to form a vertically alternating column of broken cubes. -/
def BrokenCube.IsVerticallyReflectedSolution {K : Type u} [Zero K] (cube : BrokenCube K)
    (u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ : K) : Prop :=
  cube.IsSolution v₀ v₁ v₂ v₁₂ u₀ u₁ u₂ u₁₂

theorem BrokenCube.isVerticallyReflectedSolution_def {K : Type u} [Zero K] (cube : BrokenCube K)
    (u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ : K) :
    cube.IsVerticallyReflectedSolution u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ =
      cube.IsSolution v₀ v₁ v₂ v₁₂ u₀ u₁ u₂ u₁₂ := by
  rfl

@[simp, grind =]
theorem BrokenCube.isVerticallyReflectedSolution_iff {K : Type u} [Zero K] (cube : BrokenCube K)
    (u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ : K) :
    cube.IsVerticallyReflectedSolution u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ ↔
      cube.IsSolution v₀ v₁ v₂ v₁₂ u₀ u₁ u₂ u₁₂ :=
  Iff.rfl

/-- Satisfaction of the broken-cube equations after a $180^\circ$ rotation around the vertical
axis of symmetry of the cube, mapping $(u_0, u_1, u_2, u_{12}, v_0, v_1, v_2, v_{12})$ to
$(u_{12}, u_2, u_1, u_0, v_{12}, v_2, v_1, v_0)$. -/
def BrokenCube.IsVerticalAxisRotated180Solution {K : Type u} [Zero K] (cube : BrokenCube K)
    (u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ : K) : Prop :=
  cube.IsSolution u₁₂ u₂ u₁ u₀ v₁₂ v₂ v₁ v₀

theorem BrokenCube.isVerticalAxisRotated180Solution_def {K : Type u} [Zero K] (cube : BrokenCube K)
    (u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ : K) :
    cube.IsVerticalAxisRotated180Solution u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ =
      cube.IsSolution u₁₂ u₂ u₁ u₀ v₁₂ v₂ v₁ v₀ := by
  rfl

@[simp, grind =]
theorem BrokenCube.isVerticalAxisRotated180Solution_iff {K : Type u} [Zero K] (cube : BrokenCube K)
    (u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ : K) :
    cube.IsVerticalAxisRotated180Solution u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ ↔
      cube.IsSolution u₁₂ u₂ u₁ u₀ v₁₂ v₂ v₁ v₀ :=
  Iff.rfl

/-- Satisfaction of the broken-cube equations after a $90^\circ$ rotation around the vertical
axis of symmetry of the cube, mapping $(u_0, u_1, u_2, u_{12}, v_0, v_1, v_2, v_{12})$ to
$(u_1, u_{12}, u_0, u_2, v_1, v_{12}, v_0, v_2)$. -/
def BrokenCube.IsVerticalAxisRotated90Solution {K : Type u} [Zero K] (cube : BrokenCube K)
    (u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ : K) : Prop :=
  cube.IsSolution u₁ u₁₂ u₀ u₂ v₁ v₁₂ v₀ v₂

theorem BrokenCube.isVerticalAxisRotated90Solution_def {K : Type u} [Zero K] (cube : BrokenCube K)
    (u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ : K) :
    cube.IsVerticalAxisRotated90Solution u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ =
      cube.IsSolution u₁ u₁₂ u₀ u₂ v₁ v₁₂ v₀ v₂ := by
  rfl

@[simp, grind =]
theorem BrokenCube.isVerticalAxisRotated90Solution_iff {K : Type u} [Zero K] (cube : BrokenCube K)
    (u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ : K) :
    cube.IsVerticalAxisRotated90Solution u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ ↔
      cube.IsSolution u₁ u₁₂ u₀ u₂ v₁ v₁₂ v₀ v₂ :=
  Iff.rfl

/-- Stacking a vertically reflected broken cube with vertices
$(v_0, v_1, v_2, v_{12}, w_0, w_1, w_2, w_{12})$ directly above a broken cube with vertices
$(u_0, u_1, u_2, u_{12}, v_0, v_1, v_2, v_{12})$ identifies the shared horizontal interface
$(v_0, v_1, v_2, v_{12})$ with the top face of both cells. -/
theorem BrokenCube.isVerticallyReflectedSolution_shared_top_face {K : Type u} [Zero K]
    (cube : BrokenCube K)
    {u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ w₀ w₁ w₂ w₁₂ : K}
    (hlower : cube.IsSolution u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂)
    (hupper : cube.IsVerticallyReflectedSolution v₀ v₁ v₂ v₁₂ w₀ w₁ w₂ w₁₂) :
    cube.IsSolution u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ ∧
      cube.IsSolution w₀ w₁ w₂ w₁₂ v₀ v₁ v₂ v₁₂ :=
  ⟨hlower, hupper⟩

/-- Stacking a horizontally reflected broken cube with vertices
$(u_1, u_{12}, u'_1, u'_{12}, v_1, v_{12}, v'_1, v'_{12})$ adjacent to a broken cube with vertices
$(u_0, u_1, u_2, u_{12}, v_0, v_1, v_2, v_{12})$ identifies the shared vertical interface
$(u_1, u_{12}, v_1, v_{12})$ with the right face of both cells. -/
theorem BrokenCube.horizontalReflect_shared_right_face {K : Type u} [Zero K]
    (cube : BrokenCube K)
    {u₀ u₁ u₂ u₁₂ u'₁ u'₁₂ v₀ v₁ v₂ v₁₂ v'₁ v'₁₂ : K}
    (hleft : cube.IsSolution u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂)
    (hright : cube.horizontalReflect.IsSolution u₁ u'₁ u₁₂ u'₁₂ v₁ v'₁ v₁₂ v'₁₂) :
    cube.IsSolution u₀ u₁ u₂ u₁₂ v₀ v₁ v₂ v₁₂ ∧
      cube.IsSolution u'₁ u₁ u'₁₂ u₁₂ v'₁ v₁ v'₁₂ v₁₂ :=
  ⟨hleft, (cube.isSolution_horizontalReflect_iff _ _ _ _ _ _ _ _).mp hright⟩

/-! ### Zariski-Open Rational Solvability and Lattice PΔE System Embedding -/

/-- A predicate `dom` on $K^4$ contains the non-vanishing locus of a non-zero four-variable
polynomial $D \in K[u_0, u_1, u_2, v_0]$, meaning `dom u₀ u₁ u₂ v₀` holds whenever
$D(u_0, u_1, u_2, v_0) \neq 0$. Over an infinite integral domain $K$, this implies that `dom`
contains a non-empty Zariski-open dense subset (see `IsZariskiOpenDense4.nonempty`). -/
def IsZariskiOpenDense4 {K : Type u} [CommRing K] (dom : K → K → K → K → Prop) : Prop :=
  ∃ D : MvPolynomial (Fin 4) K,
    D ≠ 0 ∧ ∀ u₀ u₁ u₂ v₀ : K, MvPolynomial.eval ![u₀, u₁, u₂, v₀] D ≠ 0 → dom u₀ u₁ u₂ v₀

theorem isZariskiOpenDense4_iff {K : Type u} [CommRing K] (dom : K → K → K → K → Prop) :
    IsZariskiOpenDense4 dom ↔
      ∃ D : MvPolynomial (Fin 4) K,
        D ≠ 0 ∧ ∀ u₀ u₁ u₂ v₀ : K, MvPolynomial.eval ![u₀, u₁, u₂, v₀] D ≠ 0 → dom u₀ u₁ u₂ v₀ :=
  Iff.rfl

/-- Over an infinite integral domain $K$, any predicate satisfying `IsZariskiOpenDense4` is
inhabited. -/
theorem IsZariskiOpenDense4.nonempty {K : Type u} [CommRing K] [IsDomain K] [Infinite K]
    {dom : K → K → K → K → Prop} (hdom : IsZariskiOpenDense4 dom) :
    ∃ u₀ u₁ u₂ v₀ : K, dom u₀ u₁ u₂ v₀ := by
  obtain ⟨D, hD, hsub⟩ := hdom
  have hex : ∃ x : Fin 4 → K, MvPolynomial.eval x D ≠ 0 := by
    by_contra h
    push Not at h
    exact hD (MvPolynomial.funext h)
  obtain ⟨x, hx⟩ := hex
  have hvec : (![x 0, x 1, x 2, x 3] : Fin 4 → K) = x := by
    ext i
    fin_cases i <;> rfl
  rw [← hvec] at hx
  exact ⟨x 0, x 1, x 2, x 3, hsub (x 0) (x 1) (x 2) (x 3) hx⟩

/-- A function $f : K^4 \to K$ is a rational function on `dom` if there exist four-variable
polynomials `num` and `den` such that `den` does not vanish on `dom` and $f = \mathrm{num} /
\mathrm{den}$ throughout `dom`. -/
def IsRationalFunctionOn4 {K : Type u} [Field K]
    (dom : K → K → K → K → Prop) (f : K → K → K → K → K) : Prop :=
  ∃ num den : MvPolynomial (Fin 4) K,
    ∀ u₀ u₁ u₂ v₀ : K, dom u₀ u₁ u₂ v₀ →
      MvPolynomial.eval ![u₀, u₁, u₂, v₀] den ≠ 0 ∧
        f u₀ u₁ u₂ v₀ =
          MvPolynomial.eval ![u₀, u₁, u₂, v₀] num / MvPolynomial.eval ![u₀, u₁, u₂, v₀] den

theorem isRationalFunctionOn4_iff {K : Type u} [Field K]
    (dom : K → K → K → K → Prop) (f : K → K → K → K → K) :
    IsRationalFunctionOn4 dom f ↔
      ∃ num den : MvPolynomial (Fin 4) K,
        ∀ u₀ u₁ u₂ v₀ : K, dom u₀ u₁ u₂ v₀ →
          MvPolynomial.eval ![u₀, u₁, u₂, v₀] den ≠ 0 ∧
            f u₀ u₁ u₂ v₀ =
              MvPolynomial.eval ![u₀, u₁, u₂, v₀] num / MvPolynomial.eval ![u₀, u₁, u₂, v₀] den :=
  Iff.rfl

/-- A function $f : K^3 \to K$ is a rational function on the $(u_0, u_1, u_2)$-projection of `dom`
if there exist three-variable polynomials `num` and `den` such that `den` does not vanish on
`(u₀, u₁, u₂)` whenever `dom u₀ u₁ u₂ v₀` holds, and $f = \mathrm{num} / \mathrm{den}$ there. -/
def IsRationalFunctionOn3 {K : Type u} [Field K]
    (dom : K → K → K → K → Prop) (f : K → K → K → K) : Prop :=
  ∃ num den : MvPolynomial (Fin 3) K,
    ∀ u₀ u₁ u₂ v₀ : K, dom u₀ u₁ u₂ v₀ →
      MvPolynomial.eval ![u₀, u₁, u₂] den ≠ 0 ∧
        f u₀ u₁ u₂ =
          MvPolynomial.eval ![u₀, u₁, u₂] num / MvPolynomial.eval ![u₀, u₁, u₂] den

theorem isRationalFunctionOn3_iff {K : Type u} [Field K]
    (dom : K → K → K → K → Prop) (f : K → K → K → K) :
    IsRationalFunctionOn3 dom f ↔
      ∃ num den : MvPolynomial (Fin 3) K,
        ∀ u₀ u₁ u₂ v₀ : K, dom u₀ u₁ u₂ v₀ →
          MvPolynomial.eval ![u₀, u₁, u₂] den ≠ 0 ∧
            f u₀ u₁ u₂ =
              MvPolynomial.eval ![u₀, u₁, u₂] num / MvPolynomial.eval ![u₀, u₁, u₂] den :=
  Iff.rfl

/-- A function $f : K^3 \to K$ is a rational function on the $(u_0, u_1, v_0)$-projection of `dom`
if there exist three-variable polynomials `num` and `den` such that `den` does not vanish on
`(u₀, u₁, v₀)` whenever `dom u₀ u₁ u₂ v₀` holds, and $f = \mathrm{num} / \mathrm{den}$ there. -/
def IsRationalFunctionOn013 {K : Type u} [Field K]
    (dom : K → K → K → K → Prop) (f : K → K → K → K) : Prop :=
  ∃ num den : MvPolynomial (Fin 3) K,
    ∀ u₀ u₁ u₂ v₀ : K, dom u₀ u₁ u₂ v₀ →
      MvPolynomial.eval ![u₀, u₁, v₀] den ≠ 0 ∧
        f u₀ u₁ v₀ =
          MvPolynomial.eval ![u₀, u₁, v₀] num / MvPolynomial.eval ![u₀, u₁, v₀] den

theorem isRationalFunctionOn013_iff {K : Type u} [Field K]
    (dom : K → K → K → K → Prop) (f : K → K → K → K) :
    IsRationalFunctionOn013 dom f ↔
      ∃ num den : MvPolynomial (Fin 3) K,
        ∀ u₀ u₁ u₂ v₀ : K, dom u₀ u₁ u₂ v₀ →
          MvPolynomial.eval ![u₀, u₁, v₀] den ≠ 0 ∧
            f u₀ u₁ v₀ =
              MvPolynomial.eval ![u₀, u₁, v₀] num / MvPolynomial.eval ![u₀, u₁, v₀] den :=
  Iff.rfl

/-- A function $f : K^2 \to K$ is a rational function on the $(u_0, v_0)$-projection of `dom`
if there exist two-variable polynomials `num` and `den` such that `den` does not vanish on
`(u₀, v₀)` whenever `dom u₀ u₁ u₂ v₀` holds, and $f = \mathrm{num} / \mathrm{den}$ there. -/
def IsRationalFunctionOn2 {K : Type u} [Field K]
    (dom : K → K → K → K → Prop) (f : K → K → K) : Prop :=
  ∃ num den : MvPolynomial (Fin 2) K,
    ∀ u₀ u₁ u₂ v₀ : K, dom u₀ u₁ u₂ v₀ →
      MvPolynomial.eval ![u₀, v₀] den ≠ 0 ∧
        f u₀ v₀ =
          MvPolynomial.eval ![u₀, v₀] num / MvPolynomial.eval ![u₀, v₀] den

theorem isRationalFunctionOn2_iff {K : Type u} [Field K]
    (dom : K → K → K → K → Prop) (f : K → K → K) :
    IsRationalFunctionOn2 dom f ↔
      ∃ num den : MvPolynomial (Fin 2) K,
        ∀ u₀ u₁ u₂ v₀ : K, dom u₀ u₁ u₂ v₀ →
          MvPolynomial.eval ![u₀, v₀] den ≠ 0 ∧
            f u₀ v₀ =
              MvPolynomial.eval ![u₀, v₀] num / MvPolynomial.eval ![u₀, v₀] den :=
  Iff.rfl

/-- A four-variable equation $F(x_0, x_1, x_2, x_3) = 0$ admits a cleared polynomial form on a
Zariski-open locus if there exist $d, P \in K[x_0, x_1, x_2, x_3]$ with $d \neq 0$ such that
$F = 0 \iff P = 0$ whenever $d \neq 0$. -/
def HasPolynomialForm4 {K : Type u} [CommRing K] (F : K → K → K → K → K) : Prop :=
  ∃ den poly : MvPolynomial (Fin 4) K,
    den ≠ 0 ∧
      ∀ x₀ x₁ x₂ x₃ : K, MvPolynomial.eval ![x₀, x₁, x₂, x₃] den ≠ 0 →
        (F x₀ x₁ x₂ x₃ = 0 ↔ MvPolynomial.eval ![x₀, x₁, x₂, x₃] poly = 0)

theorem hasPolynomialForm4_iff {K : Type u} [CommRing K] (F : K → K → K → K → K) :
    HasPolynomialForm4 F ↔
      ∃ den poly : MvPolynomial (Fin 4) K,
        den ≠ 0 ∧
          ∀ x₀ x₁ x₂ x₃ : K, MvPolynomial.eval ![x₀, x₁, x₂, x₃] den ≠ 0 →
            (F x₀ x₁ x₂ x₃ = 0 ↔ MvPolynomial.eval ![x₀, x₁, x₂, x₃] poly = 0) :=
  Iff.rfl

/-- Any four-variable polynomial expression has a cleared polynomial form (`HasPolynomialForm4`)
with denominator $1$. -/
theorem hasPolynomialForm4_of_mvPolynomial {K : Type u} [CommRing K] [Nontrivial K]
    (poly : MvPolynomial (Fin 4) K) :
    HasPolynomialForm4 (K := K)
      (fun x₀ x₁ x₂ x₃ => MvPolynomial.eval (![x₀, x₁, x₂, x₃] : Fin 4 → K) poly) :=
  ⟨(1 : MvPolynomial (Fin 4) K), poly, one_ne_zero, fun _ _ _ _ _ => Iff.rfl⟩

/-- The broken cube associated with the elementary cubic cell at lattice site
$(l, m) \in \mathbb{Z}^2$ induced by a (possibly non-autonomous) system of four partial difference
equations $\mathsf{A}_{l,m}(u, \overline{u}, \widetilde{u}, \widetilde{\overline{u}}) = 0$,
$\mathsf{S}_{l,m}(u, \overline{u}, \widetilde{v}, \widetilde{\overline{v}}) = 0$,
$\mathsf{B}_{l,m}(u, v, \widetilde{v}) = 0$, and
$\mathsf{C}_{l,m}(u, \overline{u}, v, \overline{v}) = 0$, where the shifted face equations are
$\mathcal{B}' = \mathsf{B}_{l+1,m}(\overline{u}, \overline{v}, \widetilde{\overline{v}})$ and
$\mathcal{C}' = \mathsf{C}_{l,m+1}(\widetilde{u}, \widetilde{\overline{u}}, \widetilde{v},
\widetilde{\overline{v}})$. -/
@[expose] def cellBrokenCube {K : Type u}
    (A S : ℤ → ℤ → K → K → K → K → K)
    (B : ℤ → ℤ → K → K → K → K)
    (C : ℤ → ℤ → K → K → K → K → K)
    (l m : ℤ) : BrokenCube K where
  quadA := A l m
  quadS := S l m
  triB := B l m
  triB' := B (l + 1) m
  quadC := C l m
  quadC' := C l (m + 1)

theorem cellBrokenCube_def {K : Type u}
    (A S : ℤ → ℤ → K → K → K → K → K)
    (B : ℤ → ℤ → K → K → K → K)
    (C : ℤ → ℤ → K → K → K → K → K)
    (l m : ℤ) :
    cellBrokenCube A S B C l m =
      { quadA := A l m
        quadS := S l m
        triB := B l m
        triB' := B (l + 1) m
        quadC := C l m
        quadC' := C l (m + 1) } := by
  rfl

/-- The autonomous broken cube induced by site-independent partial difference equations
$\mathsf{A}(u, \overline{u}, \widetilde{u}, \widetilde{\overline{u}}) = 0$,
$\mathsf{S}(u, \overline{u}, \widetilde{v}, \widetilde{\overline{v}}) = 0$,
$\mathsf{B}(u, v, \widetilde{v}) = 0$, and
$\mathsf{C}(u, \overline{u}, v, \overline{v}) = 0$. -/
@[expose] def autoBrokenCube {K : Type u}
    (A S : K → K → K → K → K)
    (B : K → K → K → K)
    (C : K → K → K → K → K) : BrokenCube K where
  quadA := A
  quadS := S
  triB := B
  triB' := B
  quadC := C
  quadC' := C

theorem autoBrokenCube_def {K : Type u}
    (A S : K → K → K → K → K)
    (B : K → K → K → K)
    (C : K → K → K → K → K) :
    autoBrokenCube A S B C =
      { quadA := A
        quadS := S
        triB := B
        triB' := B
        quadC := C
        quadC' := C } := by
  rfl

/-- When the partial difference equations are independent of $(l, m)$, the elementary cell broken
cube at every site $(l, m) \in \mathbb{Z}^2$ coincides with `autoBrokenCube`. -/
@[simp]
theorem cellBrokenCube_const {K : Type u}
    (A S : K → K → K → K → K)
    (B : K → K → K → K)
    (C : K → K → K → K → K)
    (l m : ℤ) :
    cellBrokenCube (fun _ _ => A) (fun _ _ => S) (fun _ _ => B) (fun _ _ => C) l m =
      autoBrokenCube A S B C := by
  rfl

/-- A pair of lattice fields $u, v : \mathbb{Z} \to \mathbb{Z} \to K$ is a solution of the
four-equation partial difference system
$\mathsf{A}_{l,m}(u, \overline{u}, \widetilde{u}, \widetilde{\overline{u}}) = 0$,
$\mathsf{S}_{l,m}(u, \overline{u}, \widetilde{v}, \widetilde{\overline{v}}) = 0$,
$\mathsf{B}_{l,m}(u, v, \widetilde{v}) = 0$, and
$\mathsf{C}_{l,m}(u, \overline{u}, v, \overline{v}) = 0$ if all four equations vanish at every
lattice site $(l, m) \in \mathbb{Z}^2$. -/
def IsPDeltaESystemSolution {K : Type u} [Zero K]
    (A S : ℤ → ℤ → K → K → K → K → K)
    (B : ℤ → ℤ → K → K → K → K)
    (C : ℤ → ℤ → K → K → K → K → K)
    (u v : ℤ → ℤ → K) : Prop :=
  ∀ l m : ℤ,
    A l m (u l m) (shift2P u l m) (shift2Q u l m) (shift2Q (shift2P u) l m) = 0 ∧
      S l m (u l m) (shift2P u l m) (shift2Q v l m) (shift2Q (shift2P v) l m) = 0 ∧
      B l m (u l m) (v l m) (shift2Q v l m) = 0 ∧
      C l m (u l m) (shift2P u l m) (v l m) (shift2P v l m) = 0

theorem isPDeltaESystemSolution_def {K : Type u} [Zero K]
    (A S : ℤ → ℤ → K → K → K → K → K)
    (B : ℤ → ℤ → K → K → K → K)
    (C : ℤ → ℤ → K → K → K → K → K)
    (u v : ℤ → ℤ → K) :
    IsPDeltaESystemSolution A S B C u v =
      (∀ l m : ℤ,
        A l m (u l m) (u (l + 1) m) (u l (m + 1)) (u (l + 1) (m + 1)) = 0 ∧
          S l m (u l m) (u (l + 1) m) (v l (m + 1)) (v (l + 1) (m + 1)) = 0 ∧
          B l m (u l m) (v l m) (v l (m + 1)) = 0 ∧
          C l m (u l m) (u (l + 1) m) (v l m) (v (l + 1) m) = 0) := by
  rfl

theorem isPDeltaESystemSolution_iff {K : Type u} [Zero K]
    (A S : ℤ → ℤ → K → K → K → K → K)
    (B : ℤ → ℤ → K → K → K → K)
    (C : ℤ → ℤ → K → K → K → K → K)
    (u v : ℤ → ℤ → K) :
    IsPDeltaESystemSolution A S B C u v ↔
      ∀ l m : ℤ,
        A l m (u l m) (u (l + 1) m) (u l (m + 1)) (u (l + 1) (m + 1)) = 0 ∧
          S l m (u l m) (u (l + 1) m) (v l (m + 1)) (v (l + 1) (m + 1)) = 0 ∧
          B l m (u l m) (v l m) (v l (m + 1)) = 0 ∧
          C l m (u l m) (u (l + 1) m) (v l m) (v (l + 1) m) = 0 :=
  Iff.rfl

/-- If $(u, v)$ solves the four-equation partial difference system on $\mathbb{Z}^2$, then at every
lattice site $(l, m) \in \mathbb{Z}^2$ the eight cell vertex iterates
$(u_{l,m}, u_{l+1,m}, u_{l,m+1}, u_{l+1,m+1}, v_{l,m}, v_{l+1,m}, v_{l,m+1}, v_{l+1,m+1})$ satisfy
the six equations of `cellBrokenCube A S B C l m`. -/
theorem IsPDeltaESystemSolution.cellBrokenCube_isSolution {K : Type u} [Zero K]
    {A S : ℤ → ℤ → K → K → K → K → K}
    {B : ℤ → ℤ → K → K → K → K}
    {C : ℤ → ℤ → K → K → K → K → K}
    {u v : ℤ → ℤ → K}
    (hsol : IsPDeltaESystemSolution A S B C u v) (l m : ℤ) :
    (cellBrokenCube A S B C l m).IsSolution
      (u l m) (u (l + 1) m) (u l (m + 1)) (u (l + 1) (m + 1))
      (v l m) (v (l + 1) m) (v l (m + 1)) (v (l + 1) (m + 1)) :=
  ⟨(hsol l m).1, (hsol l m).2.1, (hsol l m).2.2.1, (hsol (l + 1) m).2.2.1,
    (hsol l m).2.2.2, (hsol l (m + 1)).2.2.2⟩

/-- A pair of lattice fields $(u, v)$ solves the four-equation partial difference system on
$\mathbb{Z}^2$ if and only if at every lattice site $(l, m) \in \mathbb{Z}^2$ the eight cell vertex
iterates satisfy `cellBrokenCube A S B C l m`. -/
theorem isPDeltaESystemSolution_iff_cellBrokenCube_isSolution {K : Type u} [Zero K]
    (A S : ℤ → ℤ → K → K → K → K → K)
    (B : ℤ → ℤ → K → K → K → K)
    (C : ℤ → ℤ → K → K → K → K → K)
    (u v : ℤ → ℤ → K) :
    IsPDeltaESystemSolution A S B C u v ↔
      ∀ l m : ℤ,
        (cellBrokenCube A S B C l m).IsSolution
          (u l m) (u (l + 1) m) (u l (m + 1)) (u (l + 1) (m + 1))
          (v l m) (v (l + 1) m) (v l (m + 1)) (v (l + 1) (m + 1)) :=
  ⟨fun h l m => h.cellBrokenCube_isSolution l m,
    fun h l m => ⟨(h l m).1, (h l m).2.1, (h l m).2.2.1, (h l m).2.2.2.2.1⟩⟩

/-- A (possibly non-autonomous) system of four partial difference equations
$(\mathsf{A}, \mathsf{S}, \mathsf{B}, \mathsf{C})$ has the CABC property on cell domains `dom`
with respect to cell-indexed solvers if `cellBrokenCube A S B C l m` satisfies
`IsConsistentAroundBrokenCube` at every lattice site $(l, m) \in \mathbb{Z}^2$ and each cell
domain `dom l m` is non-empty. -/
def IsCABCSystem {K : Type u} [Zero K]
    (A S : ℤ → ℤ → K → K → K → K → K)
    (B : ℤ → ℤ → K → K → K → K)
    (C : ℤ → ℤ → K → K → K → K → K)
    (dom : ℤ → ℤ → K → K → K → K → Prop)
    (solveU12 solveV1 : ℤ → ℤ → K → K → K → K)
    (solveV2 : ℤ → ℤ → K → K → K)
    (v12FromS v12FromB' v12FromC' : ℤ → ℤ → K → K → K → K → K) : Prop :=
  ∀ l m : ℤ,
    (∃ u₀ u₁ u₂ v₀ : K, dom l m u₀ u₁ u₂ v₀) ∧
      (cellBrokenCube A S B C l m).IsConsistentAroundBrokenCube
        (dom l m) (solveU12 l m) (solveV1 l m) (solveV2 l m)
        (v12FromS l m) (v12FromB' l m) (v12FromC' l m)

theorem isCABCSystem_def {K : Type u} [Zero K]
    (A S : ℤ → ℤ → K → K → K → K → K)
    (B : ℤ → ℤ → K → K → K → K)
    (C : ℤ → ℤ → K → K → K → K → K)
    (dom : ℤ → ℤ → K → K → K → K → Prop)
    (solveU12 solveV1 : ℤ → ℤ → K → K → K → K)
    (solveV2 : ℤ → ℤ → K → K → K)
    (v12FromS v12FromB' v12FromC' : ℤ → ℤ → K → K → K → K → K) :
    IsCABCSystem A S B C dom solveU12 solveV1 solveV2 v12FromS v12FromB' v12FromC' =
      (∀ l m : ℤ,
        (∃ u₀ u₁ u₂ v₀ : K, dom l m u₀ u₁ u₂ v₀) ∧
          (cellBrokenCube A S B C l m).IsConsistentAroundBrokenCube
            (dom l m) (solveU12 l m) (solveV1 l m) (solveV2 l m)
            (v12FromS l m) (v12FromB' l m) (v12FromC' l m)) := by
  rfl

theorem isCABCSystem_iff {K : Type u} [Zero K]
    (A S : ℤ → ℤ → K → K → K → K → K)
    (B : ℤ → ℤ → K → K → K → K)
    (C : ℤ → ℤ → K → K → K → K → K)
    (dom : ℤ → ℤ → K → K → K → K → Prop)
    (solveU12 solveV1 : ℤ → ℤ → K → K → K → K)
    (solveV2 : ℤ → ℤ → K → K → K)
    (v12FromS v12FromB' v12FromC' : ℤ → ℤ → K → K → K → K → K) :
    IsCABCSystem A S B C dom solveU12 solveV1 solveV2 v12FromS v12FromB' v12FromC' ↔
      ∀ l m : ℤ,
        (∃ u₀ u₁ u₂ v₀ : K, dom l m u₀ u₁ u₂ v₀) ∧
          (cellBrokenCube A S B C l m).IsConsistentAroundBrokenCube
            (dom l m) (solveU12 l m) (solveV1 l m) (solveV2 l m)
            (v12FromS l m) (v12FromB' l m) (v12FromC' l m) :=
  Iff.rfl

/-- A quad-equation P$\Delta$E $\mathsf{A}_{l,m}(u, \overline{u}, \widetilde{u},
\widetilde{\overline{u}}) = 0$ over a field $K$ has the CABC property if there exist companion
equations $(\mathsf{S}, \mathsf{B}, \mathsf{C})$ — with each triangular equation $\mathsf{B}_{l,m}$
having a cleared polynomial form satisfying `IsTriangularBilinear` and each $\mathsf{S}_{l,m},
\mathsf{C}_{l,m}$ having a cleared polynomial form (`HasPolynomialForm4`) — together with
Zariski-open dense initial-value domains (`IsZariskiOpenDense4`) and rational-function vertex
solvers (`IsRationalFunctionOn3`, `IsRationalFunctionOn013`, `IsRationalFunctionOn2`,
`IsRationalFunctionOn4`) making the system $(\mathsf{A}, \mathsf{S}, \mathsf{B}, \mathsf{C})$
satisfy `IsCABCSystem`. -/
def PDeltaEHasCABC {K : Type u} [Field K] (A : ℤ → ℤ → K → K → K → K → K) : Prop :=
  ∃ (S : ℤ → ℤ → K → K → K → K → K)
    (B : ℤ → ℤ → K → K → K → K)
    (C : ℤ → ℤ → K → K → K → K → K)
    (dom : ℤ → ℤ → K → K → K → K → Prop)
    (solveU12 solveV1 : ℤ → ℤ → K → K → K → K)
    (solveV2 : ℤ → ℤ → K → K → K)
    (v12FromS v12FromB' v12FromC' : ℤ → ℤ → K → K → K → K → K),
    (∀ l m : ℤ,
      (∃ (d : Polynomial K) (Bpoly : K → K → K → K),
        d ≠ 0 ∧ IsTriangularBilinear Bpoly ∧
          ∀ x y z : K, d.eval x ≠ 0 → (B l m x y z = 0 ↔ Bpoly x y z = 0)) ∧
      HasPolynomialForm4 (S l m) ∧
      HasPolynomialForm4 (C l m) ∧
      IsZariskiOpenDense4 (dom l m) ∧
      IsRationalFunctionOn3 (dom l m) (solveU12 l m) ∧
      IsRationalFunctionOn013 (dom l m) (solveV1 l m) ∧
      IsRationalFunctionOn2 (dom l m) (solveV2 l m) ∧
      IsRationalFunctionOn4 (dom l m) (v12FromS l m) ∧
      IsRationalFunctionOn4 (dom l m) (v12FromB' l m) ∧
      IsRationalFunctionOn4 (dom l m) (v12FromC' l m)) ∧
    IsCABCSystem A S B C dom solveU12 solveV1 solveV2 v12FromS v12FromB' v12FromC'

theorem pDeltaEHasCABC_def {K : Type u} [Field K] (A : ℤ → ℤ → K → K → K → K → K) :
    PDeltaEHasCABC A =
      (∃ (S : ℤ → ℤ → K → K → K → K → K)
        (B : ℤ → ℤ → K → K → K → K)
        (C : ℤ → ℤ → K → K → K → K → K)
        (dom : ℤ → ℤ → K → K → K → K → Prop)
        (solveU12 solveV1 : ℤ → ℤ → K → K → K → K)
        (solveV2 : ℤ → ℤ → K → K → K)
        (v12FromS v12FromB' v12FromC' : ℤ → ℤ → K → K → K → K → K),
        (∀ l m : ℤ,
          (∃ (d : Polynomial K) (Bpoly : K → K → K → K),
            d ≠ 0 ∧ IsTriangularBilinear Bpoly ∧
              ∀ x y z : K, d.eval x ≠ 0 → (B l m x y z = 0 ↔ Bpoly x y z = 0)) ∧
          HasPolynomialForm4 (S l m) ∧
          HasPolynomialForm4 (C l m) ∧
          IsZariskiOpenDense4 (dom l m) ∧
          IsRationalFunctionOn3 (dom l m) (solveU12 l m) ∧
          IsRationalFunctionOn013 (dom l m) (solveV1 l m) ∧
          IsRationalFunctionOn2 (dom l m) (solveV2 l m) ∧
          IsRationalFunctionOn4 (dom l m) (v12FromS l m) ∧
          IsRationalFunctionOn4 (dom l m) (v12FromB' l m) ∧
          IsRationalFunctionOn4 (dom l m) (v12FromC' l m)) ∧
        IsCABCSystem A S B C dom solveU12 solveV1 solveV2 v12FromS v12FromB' v12FromC') := by
  rfl

theorem pDeltaEHasCABC_iff {K : Type u} [Field K] (A : ℤ → ℤ → K → K → K → K → K) :
    PDeltaEHasCABC A ↔
      ∃ (S : ℤ → ℤ → K → K → K → K → K)
        (B : ℤ → ℤ → K → K → K → K)
        (C : ℤ → ℤ → K → K → K → K → K)
        (dom : ℤ → ℤ → K → K → K → K → Prop)
        (solveU12 solveV1 : ℤ → ℤ → K → K → K → K)
        (solveV2 : ℤ → ℤ → K → K → K)
        (v12FromS v12FromB' v12FromC' : ℤ → ℤ → K → K → K → K → K),
        (∀ l m : ℤ,
          (∃ (d : Polynomial K) (Bpoly : K → K → K → K),
            d ≠ 0 ∧ IsTriangularBilinear Bpoly ∧
              ∀ x y z : K, d.eval x ≠ 0 → (B l m x y z = 0 ↔ Bpoly x y z = 0)) ∧
          HasPolynomialForm4 (S l m) ∧
          HasPolynomialForm4 (C l m) ∧
          IsZariskiOpenDense4 (dom l m) ∧
          IsRationalFunctionOn3 (dom l m) (solveU12 l m) ∧
          IsRationalFunctionOn013 (dom l m) (solveV1 l m) ∧
          IsRationalFunctionOn2 (dom l m) (solveV2 l m) ∧
          IsRationalFunctionOn4 (dom l m) (v12FromS l m) ∧
          IsRationalFunctionOn4 (dom l m) (v12FromB' l m) ∧
          IsRationalFunctionOn4 (dom l m) (v12FromC' l m)) ∧
        IsCABCSystem A S B C dom solveU12 solveV1 solveV2 v12FromS v12FromB' v12FromC' :=
  Iff.rfl

/-- A (possibly non-autonomous) system of four partial difference equations
$(\mathsf{A}, \mathsf{S}, \mathsf{B}, \mathsf{C})$ has the tetrahedron property with respect to
cell-indexed tetrahedron equations $\mathcal{K}_1, \mathcal{K}_2$ on cell domains `dom` if
`cellBrokenCube A S B C l m` satisfies `HasTetrahedronProperty` at every lattice site
$(l, m) \in \mathbb{Z}^2$. -/
def HasTetrahedronSystem {K : Type u} [Zero K]
    (A S : ℤ → ℤ → K → K → K → K → K)
    (B : ℤ → ℤ → K → K → K → K)
    (C : ℤ → ℤ → K → K → K → K → K)
    (dom : ℤ → ℤ → K → K → K → K → K → K → K → K → Prop)
    (K₁ K₂ : ℤ → ℤ → K → K → K → K → K) : Prop :=
  ∀ l m : ℤ,
    (cellBrokenCube A S B C l m).HasTetrahedronProperty (dom l m) (K₁ l m) (K₂ l m)

theorem hasTetrahedronSystem_def {K : Type u} [Zero K]
    (A S : ℤ → ℤ → K → K → K → K → K)
    (B : ℤ → ℤ → K → K → K → K)
    (C : ℤ → ℤ → K → K → K → K → K)
    (dom : ℤ → ℤ → K → K → K → K → K → K → K → K → Prop)
    (K₁ K₂ : ℤ → ℤ → K → K → K → K → K) :
    HasTetrahedronSystem A S B C dom K₁ K₂ =
      (∀ l m : ℤ,
        (cellBrokenCube A S B C l m).HasTetrahedronProperty (dom l m) (K₁ l m) (K₂ l m)) := by
  rfl

theorem hasTetrahedronSystem_iff {K : Type u} [Zero K]
    (A S : ℤ → ℤ → K → K → K → K → K)
    (B : ℤ → ℤ → K → K → K → K)
    (C : ℤ → ℤ → K → K → K → K → K)
    (dom : ℤ → ℤ → K → K → K → K → K → K → K → K → Prop)
    (K₁ K₂ : ℤ → ℤ → K → K → K → K → K) :
    HasTetrahedronSystem A S B C dom K₁ K₂ ↔
      ∀ l m : ℤ,
        (cellBrokenCube A S B C l m).HasTetrahedronProperty (dom l m) (K₁ l m) (K₂ l m) :=
  Iff.rfl

/-! ### Kleinian Symmetry, Degree Structure, and Quadratic Discriminants -/

/-- A four-variable function $Q(v_0, v_1, v_2, v_{12})$ satisfies the Kleinian symmetry if it is
invariant under the involution $(v_0, v_1, v_2, v_{12}) \mapsto (v_1, v_0, v_{12}, v_2)$ and under
the involution $(v_0, v_1, v_2, v_{12}) \mapsto (v_2, v_{12}, v_0, v_1)$. -/
def HasKleinianSymmetry {K : Type u} (Q : K → K → K → K → K) : Prop :=
  ∀ v₀ v₁ v₂ v₁₂ : K,
    Q v₁ v₀ v₁₂ v₂ = Q v₀ v₁ v₂ v₁₂ ∧
      Q v₂ v₁₂ v₀ v₁ = Q v₀ v₁ v₂ v₁₂

theorem hasKleinianSymmetry_def {K : Type u} (Q : K → K → K → K → K) :
    HasKleinianSymmetry Q =
      (∀ v₀ v₁ v₂ v₁₂ : K,
        Q v₁ v₀ v₁₂ v₂ = Q v₀ v₁ v₂ v₁₂ ∧
          Q v₂ v₁₂ v₀ v₁ = Q v₀ v₁ v₂ v₁₂) := by
  rfl

@[grind =]
theorem hasKleinianSymmetry_iff {K : Type u} (Q : K → K → K → K → K) :
    HasKleinianSymmetry Q ↔
      ∀ v₀ v₁ v₂ v₁₂ : K,
        Q v₁ v₀ v₁₂ v₂ = Q v₀ v₁ v₂ v₁₂ ∧
          Q v₂ v₁₂ v₀ v₁ = Q v₀ v₁ v₂ v₁₂ :=
  Iff.rfl

/-- Composing the two generating involutions of Kleinian symmetry shows invariance under reversing
all four arguments $(v_0, v_1, v_2, v_{12}) \mapsto (v_{12}, v_2, v_1, v_0)$. -/
theorem HasKleinianSymmetry.swap_both {K : Type u} {Q : K → K → K → K → K}
    (hQ : HasKleinianSymmetry Q) (v₀ v₁ v₂ v₁₂ : K) :
    Q v₁₂ v₂ v₁ v₀ = Q v₀ v₁ v₂ v₁₂ := by
  rw [(hQ v₂ v₁₂ v₀ v₁).1, (hQ v₀ v₁ v₂ v₁₂).2]

/-- A four-variable function $Q(u_0, u_1, u_2, u_{12})$ over a commutative ring $K$ is an
affine-linear quad-equation polynomial if it is represented by a four-variable polynomial
$P \in K[u_0, u_1, u_2, u_{12}]$ and is polynomial of degree $1$ in each variable individually. -/
def IsAffineLinearQuad {K : Type u} [CommRing K] (Q : K → K → K → K → K) : Prop :=
  (∃ P : MvPolynomial (Fin 4) K, ∀ x₀ x₁ x₂ x₃ : K, Q x₀ x₁ x₂ x₃ =
    MvPolynomial.eval ![x₀, x₁, x₂, x₃] P) ∧
  (∃ a b : K → K → K → K,
    (∀ u₀ u₁ u₂ u₁₂ : K, Q u₀ u₁ u₂ u₁₂ = a u₁ u₂ u₁₂ * u₀ + b u₁ u₂ u₁₂) ∧
      (∃ u₁ u₂ u₁₂ : K, a u₁ u₂ u₁₂ ≠ 0)) ∧
  (∃ a b : K → K → K → K,
    (∀ u₀ u₁ u₂ u₁₂ : K, Q u₀ u₁ u₂ u₁₂ = a u₀ u₂ u₁₂ * u₁ + b u₀ u₂ u₁₂) ∧
      (∃ u₀ u₂ u₁₂ : K, a u₀ u₂ u₁₂ ≠ 0)) ∧
  (∃ a b : K → K → K → K,
    (∀ u₀ u₁ u₂ u₁₂ : K, Q u₀ u₁ u₂ u₁₂ = a u₀ u₁ u₁₂ * u₂ + b u₀ u₁ u₁₂) ∧
      (∃ u₀ u₁ u₁₂ : K, a u₀ u₁ u₁₂ ≠ 0)) ∧
  (∃ a b : K → K → K → K,
    (∀ u₀ u₁ u₂ u₁₂ : K, Q u₀ u₁ u₂ u₁₂ = a u₀ u₁ u₂ * u₁₂ + b u₀ u₁ u₂) ∧
      (∃ u₀ u₁ u₂ : K, a u₀ u₁ u₂ ≠ 0))

@[grind =]
theorem isAffineLinearQuad_iff {K : Type u} [CommRing K] (Q : K → K → K → K → K) :
    IsAffineLinearQuad Q ↔
      (∃ P : MvPolynomial (Fin 4) K, ∀ x₀ x₁ x₂ x₃ : K, Q x₀ x₁ x₂ x₃ =
        MvPolynomial.eval ![x₀, x₁, x₂, x₃] P) ∧
      (∃ a b : K → K → K → K,
        (∀ u₀ u₁ u₂ u₁₂ : K, Q u₀ u₁ u₂ u₁₂ = a u₁ u₂ u₁₂ * u₀ + b u₁ u₂ u₁₂) ∧
          (∃ u₁ u₂ u₁₂ : K, a u₁ u₂ u₁₂ ≠ 0)) ∧
      (∃ a b : K → K → K → K,
        (∀ u₀ u₁ u₂ u₁₂ : K, Q u₀ u₁ u₂ u₁₂ = a u₀ u₂ u₁₂ * u₁ + b u₀ u₂ u₁₂) ∧
          (∃ u₀ u₂ u₁₂ : K, a u₀ u₂ u₁₂ ≠ 0)) ∧
      (∃ a b : K → K → K → K,
        (∀ u₀ u₁ u₂ u₁₂ : K, Q u₀ u₁ u₂ u₁₂ = a u₀ u₁ u₁₂ * u₂ + b u₀ u₁ u₁₂) ∧
          (∃ u₀ u₁ u₁₂ : K, a u₀ u₁ u₁₂ ≠ 0)) ∧
      (∃ a b : K → K → K → K,
        (∀ u₀ u₁ u₂ u₁₂ : K, Q u₀ u₁ u₂ u₁₂ = a u₀ u₁ u₂ * u₁₂ + b u₀ u₁ u₂) ∧
          (∃ u₀ u₁ u₂ : K, a u₀ u₁ u₂ ≠ 0)) :=
  Iff.rfl

/-- A four-variable function $Q(v_0, v_1, v_2, v_{12})$ over a commutative ring $K$ is a
multi-quadratic quad-equation polynomial if it is represented by a four-variable polynomial
$P \in K[v_0, v_1, v_2, v_{12}]$ and is quadratic in each variable individually with non-vanishing
leading quadratic coefficient. -/
def IsMultiQuadraticQuad {K : Type u} [CommRing K] (Q : K → K → K → K → K) : Prop :=
  (∃ P : MvPolynomial (Fin 4) K, ∀ x₀ x₁ x₂ x₃ : K, Q x₀ x₁ x₂ x₃ =
    MvPolynomial.eval ![x₀, x₁, x₂, x₃] P) ∧
  (∃ a b c : K → K → K → K,
    (∀ v₀ v₁ v₂ v₁₂ : K,
      Q v₀ v₁ v₂ v₁₂ = a v₁ v₂ v₁₂ * v₀ ^ 2 + b v₁ v₂ v₁₂ * v₀ + c v₁ v₂ v₁₂) ∧
      (∃ v₁ v₂ v₁₂ : K, a v₁ v₂ v₁₂ ≠ 0)) ∧
  (∃ a b c : K → K → K → K,
    (∀ v₀ v₁ v₂ v₁₂ : K,
      Q v₀ v₁ v₂ v₁₂ = a v₀ v₂ v₁₂ * v₁ ^ 2 + b v₀ v₂ v₁₂ * v₁ + c v₀ v₂ v₁₂) ∧
      (∃ v₀ v₂ v₁₂ : K, a v₀ v₂ v₁₂ ≠ 0)) ∧
  (∃ a b c : K → K → K → K,
    (∀ v₀ v₁ v₂ v₁₂ : K,
      Q v₀ v₁ v₂ v₁₂ = a v₀ v₁ v₁₂ * v₂ ^ 2 + b v₀ v₁ v₁₂ * v₂ + c v₀ v₁ v₁₂) ∧
      (∃ v₀ v₁ v₁₂ : K, a v₀ v₁ v₁₂ ≠ 0)) ∧
  (∃ a b c : K → K → K → K,
    (∀ v₀ v₁ v₂ v₁₂ : K,
      Q v₀ v₁ v₂ v₁₂ = a v₀ v₁ v₂ * v₁₂ ^ 2 + b v₀ v₁ v₂ * v₁₂ + c v₀ v₁ v₂) ∧
      (∃ v₀ v₁ v₂ : K, a v₀ v₁ v₂ ≠ 0))

@[grind =]
theorem isMultiQuadraticQuad_iff {K : Type u} [CommRing K] (Q : K → K → K → K → K) :
    IsMultiQuadraticQuad Q ↔
      (∃ P : MvPolynomial (Fin 4) K, ∀ x₀ x₁ x₂ x₃ : K, Q x₀ x₁ x₂ x₃ =
        MvPolynomial.eval ![x₀, x₁, x₂, x₃] P) ∧
      (∃ a b c : K → K → K → K,
        (∀ v₀ v₁ v₂ v₁₂ : K,
          Q v₀ v₁ v₂ v₁₂ = a v₁ v₂ v₁₂ * v₀ ^ 2 + b v₁ v₂ v₁₂ * v₀ + c v₁ v₂ v₁₂) ∧
          (∃ v₁ v₂ v₁₂ : K, a v₁ v₂ v₁₂ ≠ 0)) ∧
      (∃ a b c : K → K → K → K,
        (∀ v₀ v₁ v₂ v₁₂ : K,
          Q v₀ v₁ v₂ v₁₂ = a v₀ v₂ v₁₂ * v₁ ^ 2 + b v₀ v₂ v₁₂ * v₁ + c v₀ v₂ v₁₂) ∧
          (∃ v₀ v₂ v₁₂ : K, a v₀ v₂ v₁₂ ≠ 0)) ∧
      (∃ a b c : K → K → K → K,
        (∀ v₀ v₁ v₂ v₁₂ : K,
          Q v₀ v₁ v₂ v₁₂ = a v₀ v₁ v₁₂ * v₂ ^ 2 + b v₀ v₁ v₁₂ * v₂ + c v₀ v₁ v₁₂) ∧
          (∃ v₀ v₁ v₁₂ : K, a v₀ v₁ v₁₂ ≠ 0)) ∧
      (∃ a b c : K → K → K → K,
        (∀ v₀ v₁ v₂ v₁₂ : K,
          Q v₀ v₁ v₂ v₁₂ = a v₀ v₁ v₂ * v₁₂ ^ 2 + b v₀ v₁ v₂ * v₁₂ + c v₀ v₁ v₂) ∧
          (∃ v₀ v₁ v₂ : K, a v₀ v₁ v₂ ≠ 0)) :=
  Iff.rfl

/-- A four-variable polynomial $Q(v_0, v_1, v_2, v_{12})$ with Kleinian symmetry that is quadratic
with non-vanishing leading coefficient in its first variable $v_0$ is multi-quadratic across all
four variables. -/
theorem IsMultiQuadraticQuad.of_hasKleinianSymmetry {K : Type u} [CommRing K]
    {Q : K → K → K → K → K}
    (hpoly : ∃ P : MvPolynomial (Fin 4) K,
      ∀ v₀ v₁ v₂ v₁₂ : K, Q v₀ v₁ v₂ v₁₂ = MvPolynomial.eval ![v₀, v₁, v₂, v₁₂] P)
    (hK : HasKleinianSymmetry Q)
    (hquad0 : ∃ a b c : K → K → K → K,
      (∀ v₀ v₁ v₂ v₁₂ : K,
        Q v₀ v₁ v₂ v₁₂ = a v₁ v₂ v₁₂ * v₀ ^ 2 + b v₁ v₂ v₁₂ * v₀ + c v₁ v₂ v₁₂) ∧
        (∃ v₁ v₂ v₁₂ : K, a v₁ v₂ v₁₂ ≠ 0)) :
    IsMultiQuadraticQuad Q := by
  obtain ⟨a, b, c, hQ0, w₁, w₂, w₁₂, hw⟩ := hquad0
  refine ⟨hpoly, ⟨a, b, c, hQ0, w₁, w₂, w₁₂, hw⟩,
    ⟨fun v₀ v₂ v₁₂ => a v₀ v₁₂ v₂, fun v₀ v₂ v₁₂ => b v₀ v₁₂ v₂,
      fun v₀ v₂ v₁₂ => c v₀ v₁₂ v₂, ?_, w₁, w₁₂, w₂, ?_⟩,
    ⟨fun v₀ v₁ v₁₂ => a v₁₂ v₀ v₁, fun v₀ v₁ v₁₂ => b v₁₂ v₀ v₁,
      fun v₀ v₁ v₁₂ => c v₁₂ v₀ v₁, ?_, w₂, w₁₂, w₁, ?_⟩,
    ⟨fun v₀ v₁ v₂ => a v₂ v₁ v₀, fun v₀ v₁ v₂ => b v₂ v₁ v₀,
      fun v₀ v₁ v₂ => c v₂ v₁ v₀, ?_, w₁₂, w₂, w₁, ?_⟩⟩
  · intro v₀ v₁ v₂ v₁₂
    rw [← (hK v₀ v₁ v₂ v₁₂).1]
    exact hQ0 v₁ v₀ v₁₂ v₂
  · exact hw
  · intro v₀ v₁ v₂ v₁₂
    rw [← (hK v₀ v₁ v₂ v₁₂).2]
    exact hQ0 v₂ v₁₂ v₀ v₁
  · exact hw
  · intro v₀ v₁ v₂ v₁₂
    rw [← hK.swap_both v₀ v₁ v₂ v₁₂]
    exact hQ0 v₁₂ v₂ v₁ v₀
  · exact hw

/-- The discriminant $\Delta[P, x] = b^2 - 4ac$ of a quadratic polynomial
$P(x) = a x^2 + b x + c \in K[x]$, defined via its degree-$1$, degree-$2$, and degree-$0$
coefficients. -/
@[expose] noncomputable def quadDiscriminant {K : Type u} [CommRing K] (P : Polynomial K) : K :=
  P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0

theorem quadDiscriminant_def {K : Type u} [CommRing K] (P : Polynomial K) :
    quadDiscriminant P = P.coeff 1 ^ 2 - 4 * P.coeff 2 * P.coeff 0 := by
  rfl

/-- For a quadratic polynomial $P(x) = a x^2 + b x + c$ over a commutative ring $K$,
`quadDiscriminant` evaluates to $b^2 - 4ac$. -/
@[simp, grind =]
theorem quadDiscriminant_C_mul_X_sq_add_C_mul_X_add_C {K : Type u} [CommRing K] (a b c : K) :
    quadDiscriminant
        (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) =
      b ^ 2 - 4 * a * c := by
  simp [quadDiscriminant]

end PaperLib.Dynamics
