module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Frobenius Manifolds, WDVV Equations, and Dubrovin's Structure Connection Pencil

This module develops the foundational differential-geometric and algebraic structures of
Frobenius manifolds, the coordinate Witten--Dijkgraaf--Verlinde--Verlinde (WDVV) equations and
their $\mathbb{Z}/2\mathbb{Z}$-graded supermanifold counterpart, Dubrovin's structure connection
pencil $\nabla_{\lambda, X} Y = \nabla_{0, X} Y + \lambda (X \circ Y)$, and Manin's flatness
criterion characterizing Frobenius structures via flatness of the pencil.

## Main declarations

- `PaperLib.FrobeniusManifold.TangentAlgebraStructure`,
  `PaperLib.FrobeniusManifold.IsAssocTangentAlgebra`,
  `PaperLib.FrobeniusManifold.IsMetricInvariantTangentAlgebra`,
  `PaperLib.FrobeniusManifold.covDerivMul`,
  `PaperLib.FrobeniusManifold.IsPotentialTangentAlgebra`,
  `PaperLib.FrobeniusManifold.PreFrobeniusStructure`,
  `PaperLib.FrobeniusManifold.FrobeniusStructure`: smooth commutative tangent bundle algebras,
  metric invariance, covariant differentiation of the product, local potentiality, and Frobenius
  manifolds.
- `PaperLib.FrobeniusManifold.SatisfiesWDVV`,
  `PaperLib.FrobeniusManifold.SatisfiesSuperWDVV`,
  `PaperLib.FrobeniusManifold.satisfiesWDVV_iff_assoc_at`: coordinate WDVV and super-WDVV
  equations and the equivalence between WDVV and associativity for a commutative metric-invariant
  product.
- `PaperLib.FrobeniusManifold.structureConnection`,
  `PaperLib.FrobeniusManifold.isTorsionFree_structureConnection`,
  `PaperLib.FrobeniusManifold.curvatureTensor_structureConnection`,
  `PaperLib.FrobeniusManifold.isFlat_structureConnection_forall_iff`: Dubrovin's structure
  connection pencil, preservation of torsion-freeness, exact quadratic curvature expansion, and
  Manin's flatness theorem.
- `PaperLib.FrobeniusManifold.euclidProdTangentAlgebra`,
  `PaperLib.FrobeniusManifold.euclidProdFrobenius`: concrete nontrivial flat Frobenius manifold
  witness on $\mathbb{R}^2$ with the semisimple product algebra and Euclidean metric.

## References

- B. Dubrovin, *Geometry of 2D topological field theories*, Lecture Notes in Mathematics 1620,
  Springer, 1996, doi:10.1007/BFb0094793.
- Yu. I. Manin, *Frobenius Manifolds, Quantum Cohomology, and Moduli Spaces*, AMS Colloquium
  Publications 47, 1999, doi:10.1090/coll/047.
- C. Hertling, *Frobenius Manifolds and Moduli Spaces for Singularities*, Cambridge University
  Press, 2002, doi:10.1017/CBO9780511543104.
- M. Kontsevich and Yu. Manin, *Gromov-Witten classes, quantum cohomology, and enumerative
  geometry*, Comm. Math. Phys. 164 (1994), doi:10.1007/BF02101490.
-/

public section

noncomputable section

open Bundle FiberBundle Matrix Module Set TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace PaperLib.FrobeniusManifold

section TangentAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section SmoothAlgebra

variable [IsManifold I ∞ M]

variable (I M) in
/-- A smooth family of commutative continuous bilinear multiplications on the tangent fibres of a
smooth real manifold `M`. -/
structure TangentAlgebraStructure where
  /-- The fibrewise continuous bilinear multiplication on `TM`. -/
  mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x
  /-- Smoothness of the multiplication section in the bilinear endomorphism bundle. -/
  contMDiff : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E) x (mul x))
  /-- Fibrewise commutativity of the tangent multiplication. -/
  mul_comm (x : M) (u v : TangentSpace I x) : mul x u v = mul x v u

namespace TangentAlgebraStructure

instance : CoeFun (TangentAlgebraStructure I M) fun _ ↦
    ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x where
  coe A := A.mul

/-- Smooth tangent algebra structures are equal when their fibrewise multiplications agree. -/
@[ext]
theorem ext {A B : TangentAlgebraStructure I M} (heq : ∀ x u v, A x u v = B x u v) : A = B := by
  cases A with
  | mk amul acont acomm =>
    cases B with
    | mk bmul bcont bcomm =>
      congr 1; funext x; ext u v; exact heq x u v

/-- Evaluation of a tangent algebra multiplication is symmetric in its vector arguments. -/
theorem apply_comm (A : TangentAlgebraStructure I M) (x : M) (u v : TangentSpace I x) :
    A x u v = A x v u := A.mul_comm x u v

/-- Multiplying two smooth vector fields under a `TangentAlgebraStructure` yields a smooth vector
field. -/
theorem contMDiff_apply (A : TangentAlgebraStructure I M)
    {Y Z : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    CMDiff ∞ (T% (fun y ↦ A y (Y y) (Z y))) :=
  A.contMDiff.clm_bundle_apply₂ hY hZ

/-- Multiplying two vector fields differentiable at `x` under a `TangentAlgebraStructure` yields
a vector field differentiable at `x`. -/
theorem mdifferentiableAt_apply (A : TangentAlgebraStructure I M)
    {Y Z : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    MDiffAt (T% (fun y ↦ A y (Y y) (Z y))) x :=
  (A.contMDiff.mdifferentiable (by simp)).mdifferentiableAt.clm_bundle_apply₂ hY hZ

end TangentAlgebraStructure

end SmoothAlgebra

/-- Fibrewise associativity of a tangent bundle multiplication. -/
def IsAssocTangentAlgebra
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x), mul x (mul x u v) w = mul x u (mul x v w)

/-- Definitional unfolding of `IsAssocTangentAlgebra`. -/
theorem isAssocTangentAlgebra_def
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :
    IsAssocTangentAlgebra mul =
      ∀ (x : M) (u v w : TangentSpace I x), mul x (mul x u v) w = mul x u (mul x v w) := by
  rfl

/-- Pointwise characterization of `IsAssocTangentAlgebra`. -/
@[grind =]
theorem isAssocTangentAlgebra_iff
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :
    IsAssocTangentAlgebra mul ↔
      ∀ (x : M) (u v w : TangentSpace I x), mul x (mul x u v) w = mul x u (mul x v w) := by
  exact Iff.rfl

section MetricAndCovDeriv

variable [IsManifold I ∞ M]

/-- Associativity predicate for a `TangentAlgebraStructure`. -/
def TangentAlgebraStructure.IsAssoc (A : TangentAlgebraStructure I M) : Prop :=
  IsAssocTangentAlgebra A.mul

/-- Pointwise characterization of `TangentAlgebraStructure.IsAssoc`. -/
theorem TangentAlgebraStructure.isAssoc_iff (A : TangentAlgebraStructure I M) :
    A.IsAssoc ↔ IsAssocTangentAlgebra A.mul := by
  exact Iff.rfl

/-- Compatibility (Frobenius invariance) of a tangent multiplication `mul` with a smooth
nondegenerate metric `g`: `g_x(u ∘ v, w) = g_x(u, v ∘ w)` for all tangent vectors `u, v, w`. -/
def IsMetricInvariantTangentAlgebra
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x), g x (mul x u v) w = g x u (mul x v w)

/-- Definitional unfolding of `IsMetricInvariantTangentAlgebra`. -/
theorem isMetricInvariantTangentAlgebra_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :
    IsMetricInvariantTangentAlgebra g mul =
      ∀ (x : M) (u v w : TangentSpace I x), g x (mul x u v) w = g x u (mul x v w) := by
  rfl

/-- Pointwise characterization of `IsMetricInvariantTangentAlgebra`. -/
@[grind =]
theorem isMetricInvariantTangentAlgebra_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :
    IsMetricInvariantTangentAlgebra g mul ↔
      ∀ (x : M) (u v w : TangentSpace I x), g x (mul x u v) w = g x u (mul x v w) := by
  exact Iff.rfl

/-- Metric invariance predicate for a `TangentAlgebraStructure`. -/
def TangentAlgebraStructure.IsMetricInvariant (A : TangentAlgebraStructure I M)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  IsMetricInvariantTangentAlgebra g A.mul

/-- Pointwise characterization of `TangentAlgebraStructure.IsMetricInvariant`. -/
theorem TangentAlgebraStructure.isMetricInvariant_iff (A : TangentAlgebraStructure I M)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    A.IsMetricInvariant g ↔ IsMetricInvariantTangentAlgebra g A.mul := by
  exact Iff.rfl

/-- For a commutative `g`-invariant multiplication, `g_x(u ∘ v, w) = g_x(u ∘ w, v)`. -/
theorem IsMetricInvariantTangentAlgebra.apply_comm_right
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hinv : IsMetricInvariantTangentAlgebra g mul)
    (hcomm : ∀ (x : M) (u v : TangentSpace I x), mul x u v = mul x v u)
    (x : M) (u v w : TangentSpace I x) :
    g x (mul x u v) w = g x (mul x u w) v := by
  rw [hinv x u v w, hcomm x v w, ← hinv x u w v]

/-- For a commutative `g`-invariant multiplication, `g_x(u ∘ v, w) = g_x(w ∘ v, u)`. -/
theorem IsMetricInvariantTangentAlgebra.apply_comm_left
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hinv : IsMetricInvariantTangentAlgebra g mul)
    (hcomm : ∀ (x : M) (u v : TangentSpace I x), mul x u v = mul x v u)
    (x : M) (u v w : TangentSpace I x) :
    g x (mul x u v) w = g x (mul x w v) u := by
  rw [hcomm x u v, hinv.apply_comm_right hcomm x v u w, hcomm x v w]

section CovDerivMul

variable [FiniteDimensional ℝ E]

/-- Auxiliary difference operator defining `(∇_u mul)(v, w)` on sections before tensoriality
bundling. -/
def covDerivMulAux
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (Y Z : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  let _ : IsNormableSpace ℝ (TangentSpace I x) :=
    (VectorBundle.continuousLinearEquivAt ℝ E (fun y : M ↦ TangentSpace I y) x).isNormableSpace
  cov (fun y ↦ mul y (Y y) (Z y)) x - mul x (Y x) ∘L cov Z x -
    (mul x).flip (Z x) ∘L cov Y x

omit [FiniteDimensional ℝ E] in
/-- Pointwise evaluation of `covDerivMulAux`. -/
theorem covDerivMulAux_apply
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (Y Z : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) :
    covDerivMulAux cov mul Y Z x u =
      cov (fun y ↦ mul y (Y y) (Z y)) x u - mul x (cov Y x u) (Z x) -
        mul x (Y x) (cov Z x u) := by
  let _ : IsNormableSpace ℝ (TangentSpace I x) :=
    (VectorBundle.continuousLinearEquivAt ℝ E (fun y : M ↦ TangentSpace I y) x).isNormableSpace
  simp only [covDerivMulAux, sub_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.flip_apply]
  abel

omit [FiniteDimensional ℝ E] in
/-- Left tensoriality of `covDerivMulAux` in its first section argument. -/
theorem tensorialAt_covDerivMulAux_left
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    {x : M}
    (hmul : ∀ ⦃Y Z : Π y : M, TangentSpace I y⦄, MDiffAt (T% Y) x → MDiffAt (T% Z) x →
      MDiffAt (T% (fun y ↦ mul y (Y y) (Z y))) x)
    {Z : Π y : M, TangentSpace I y} (hZ : MDiffAt (T% Z) x) :
    TensorialAt I E (covDerivMulAux cov mul · Z x) x where
  smul {f Y} hf hY := by
    ext u
    have hfY : (fun y ↦ mul y ((f • Y) y) (Z y)) = f • fun y ↦ mul y (Y y) (Z y) := by
      funext y; simp
    have hfx : (f • Y) x = f x • Y x := rfl
    simp only [smul_apply, add_apply, covDerivMulAux_apply, hfY, hfx,
      cov.covariantDerivative_smul_section_apply hf (hmul hY hZ),
      cov.covariantDerivative_smul_section_apply hf hY,
      map_add, map_smul, smul_sub]
    abel
  add {Y Y'} hY hY' := by
    ext u
    have hsum : (fun y ↦ mul y ((Y + Y') y) (Z y)) =
        (fun y ↦ mul y (Y y) (Z y)) + fun y ↦ mul y (Y' y) (Z y) := by
      funext y; simp
    have hsumx : (Y + Y') x = Y x + Y' x := rfl
    simp only [add_apply, covDerivMulAux_apply, hsum, hsumx,
      cov.isCovariantDerivativeOnUniv.add (hmul hY hZ) (hmul hY' hZ),
      cov.isCovariantDerivativeOnUniv.add hY hY',
      map_add, sub_add_eq_sub_sub]
    abel

omit [FiniteDimensional ℝ E] in
/-- Right tensoriality of `covDerivMulAux` in its second section argument. -/
theorem tensorialAt_covDerivMulAux_right
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    {x : M}
    (hmul : ∀ ⦃Y Z : Π y : M, TangentSpace I y⦄, MDiffAt (T% Y) x → MDiffAt (T% Z) x →
      MDiffAt (T% (fun y ↦ mul y (Y y) (Z y))) x)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) :
    TensorialAt I E (covDerivMulAux cov mul Y · x) x where
  smul {f Z} hf hZ := by
    ext u
    have hfZ : (fun y ↦ mul y (Y y) ((f • Z) y)) = f • fun y ↦ mul y (Y y) (Z y) := by
      funext y; simp
    have hfx : (f • Z) x = f x • Z x := rfl
    simp only [smul_apply, covDerivMulAux_apply, hfZ, hfx,
      cov.covariantDerivative_smul_section_apply hf (hmul hY hZ),
      cov.covariantDerivative_smul_section_apply hf hZ,
      map_add, map_smul, smul_sub, sub_add_eq_sub_sub]
    abel
  add {Z Z'} hZ hZ' := by
    ext u
    have hsum : (fun y ↦ mul y (Y y) ((Z + Z') y)) =
        (fun y ↦ mul y (Y y) (Z y)) + fun y ↦ mul y (Y y) (Z' y) := by
      funext y; simp
    have hsumx : (Z + Z') x = Z x + Z' x := rfl
    simp only [add_apply, covDerivMulAux_apply, hsum, hsumx,
      cov.isCovariantDerivativeOnUniv.add (hmul hY hZ) (hmul hY hZ'),
      cov.isCovariantDerivativeOnUniv.add hZ hZ',
      map_add, sub_add_eq_sub_sub]
    abel

/-- Auxiliary tensorial operator `(v, w, u) ↦ (∇_u mul)(v, w)` before argument reordering. -/
def covDerivMulRaw
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x := by
  classical
  exact if hmul : ∀ ⦃Y Z : Π y : M, TangentSpace I y⦄, MDiffAt (T% Y) x → MDiffAt (T% Z) x →
      MDiffAt (T% (fun y ↦ mul y (Y y) (Z y))) x then
    TensorialAt.mkHom₂ (covDerivMulAux cov mul · · x) x
      (fun _ ↦ tensorialAt_covDerivMulAux_left cov hmul)
      (fun _ ↦ tensorialAt_covDerivMulAux_right cov hmul)
  else 0

/-- The covariant derivative `(∇_u mul)(v, w)` of a differentiable field of tangent bilinear
multiplications `mul` at `x : M`, ordered as `(u, v, w) ↦ (∇_u mul)(v, w)`. -/
def covDerivMul
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  let _ : IsNormableSpace ℝ (TangentSpace I x) :=
    (VectorBundle.continuousLinearEquivAt ℝ E (fun y : M ↦ TangentSpace I y) x).isNormableSpace
  let raw := covDerivMulRaw cov mul x
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun u v ↦ (raw v).flip u)
    (fun u₁ u₂ v ↦ by ext w; exact map_add (raw v w) u₁ u₂)
    (fun c u v ↦ by ext w; exact map_smul (raw v w) c u)
    (fun u v₁ v₂ ↦ by ext w; simp)
    (fun c u v ↦ by ext w; simp)

end CovDerivMul

variable [FiniteDimensional ℝ E]

/-- Pointwise evaluation of `covDerivMul` on differentiable vector fields `Y, Z`:
`(∇_u mul)(Y_x, Z_x) = ∇_u(Y ∘ Z) - (∇_u Y) ∘ Z_x - Y_x ∘ (∇_u Z)`. -/
theorem covDerivMul_apply
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    {x : M}
    (hmul : ∀ ⦃Y Z : Π y : M, TangentSpace I y⦄, MDiffAt (T% Y) x → MDiffAt (T% Z) x →
      MDiffAt (T% (fun y ↦ mul y (Y y) (Z y))) x)
    {Y Z : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (u : TangentSpace I x) :
    covDerivMul cov mul x u (Y x) (Z x) =
      cov (fun y ↦ mul y (Y y) (Z y)) x u - mul x (cov Y x u) (Z x) -
        mul x (Y x) (cov Z x u) := by
  let _ : IsNormableSpace ℝ (TangentSpace I x) :=
    (VectorBundle.continuousLinearEquivAt ℝ E (fun y : M ↦ TangentSpace I y) x).isNormableSpace
  simp only [covDerivMul, LinearMap.toContinuousBilinearMap_apply, LinearMap.mk₂_apply,
    ContinuousLinearMap.flip_apply, covDerivMulRaw, dite_eq_left hmul,
    TensorialAt.mkHom₂_apply _ _ hY hZ, covDerivMulAux_apply]

/-- Evaluation of `covDerivMul` on arbitrary fibre vectors through `FiberBundle.extend`. -/
theorem covDerivMul_apply_eq_extend
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    {x : M}
    (hmul : ∀ ⦃Y Z : Π y : M, TangentSpace I y⦄, MDiffAt (T% Y) x → MDiffAt (T% Z) x →
      MDiffAt (T% (fun y ↦ mul y (Y y) (Z y))) x)
    (u v w : TangentSpace I x) :
    covDerivMul cov mul x u v w =
      cov (fun y ↦ mul y (extend E v y) (extend E w y)) x u -
        mul x (cov (extend E v) x u) w - mul x v (cov (extend E w) x u) := by
  simpa only [extend_apply_self] using
    covDerivMul_apply cov hmul (mdifferentiableAt_extend I E v) (mdifferentiableAt_extend I E w) u

/-- The covariant derivative of a commutative tangent multiplication is symmetric in its last two
arguments. -/
theorem covDerivMul_apply_comm
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hcomm : ∀ (y : M) (v w : TangentSpace I y), mul y v w = mul y w v)
    (x : M) (u v w : TangentSpace I x) :
    covDerivMul cov mul x u v w = covDerivMul cov mul x u w v := by
  by_cases hmul : ∀ ⦃Y Z : Π y : M, TangentSpace I y⦄, MDiffAt (T% Y) x → MDiffAt (T% Z) x →
      MDiffAt (T% (fun y ↦ mul y (Y y) (Z y))) x
  · have hprod : (fun y ↦ mul y (extend E v y) (extend E w y)) =
        fun y ↦ mul y (extend E w y) (extend E v y) :=
      funext fun y ↦ hcomm y _ _
    rw [covDerivMul_apply_eq_extend cov hmul, covDerivMul_apply_eq_extend cov hmul,
      hprod, hcomm x (cov (extend E v) x u) w, hcomm x v (cov (extend E w) x u)]
    abel
  · have hraw0 : covDerivMulRaw cov mul x = 0 := by
      simp [covDerivMulRaw, hmul]
    simp [covDerivMul, hraw0]

/-- Local potentiality (Codazzi symmetry) of a tangent multiplication `mul` with respect to a
connection `cov`: `(∇_u mul)(v, w) = (∇_v mul)(u, w)` for all `x : M` and `u, v, w ∈ T_x M`. -/
def IsPotentialTangentAlgebra
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x),
    covDerivMul cov mul x u v w = covDerivMul cov mul x v u w

/-- Definitional unfolding of `IsPotentialTangentAlgebra`. -/
theorem isPotentialTangentAlgebra_def
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :
    IsPotentialTangentAlgebra cov mul =
      ∀ (x : M) (u v w : TangentSpace I x),
        covDerivMul cov mul x u v w = covDerivMul cov mul x v u w := by
  rfl

/-- Pointwise characterization of `IsPotentialTangentAlgebra`. -/
@[grind =]
theorem isPotentialTangentAlgebra_iff
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :
    IsPotentialTangentAlgebra cov mul ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        covDerivMul cov mul x u v w = covDerivMul cov mul x v u w := by
  exact Iff.rfl

/-- Local potentiality predicate for a `TangentAlgebraStructure`. -/
def TangentAlgebraStructure.IsPotential (A : TangentAlgebraStructure I M)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) : Prop :=
  IsPotentialTangentAlgebra cov A.mul

/-- Pointwise characterization of `TangentAlgebraStructure.IsPotential`. -/
theorem TangentAlgebraStructure.isPotential_iff (A : TangentAlgebraStructure I M)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    A.IsPotential cov ↔ IsPotentialTangentAlgebra cov A.mul := by
  exact Iff.rfl

variable [T2Space M]

variable (I M) in
/-- A **pre-Frobenius structure** `(M, ∘, ∇_0, g)` on a smooth finite-dimensional manifold `M`
equipped with a smooth symmetric nondegenerate metric `g`: a smooth commutative tangent bundle
algebra `∘` that is `g`-invariant, together with a flat torsion-free metric-compatible connection
`∇_0` for which `∇_0 ∘` is symmetric (local potentiality). -/
structure PreFrobeniusStructure
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) extends
    TangentAlgebraStructure I M where
  /-- Metric invariance `g(u ∘ v, w) = g(u, v ∘ w)`. -/
  metricInvariant : IsMetricInvariantTangentAlgebra g mul
  /-- The flat Levi-Civita connection `∇_0` of `g`. -/
  cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)
  /-- Smoothness of `∇_0`. -/
  [instContMDiffCov₀ : CovariantDerivative.ContMDiffCovariantDerivative cov₀ ∞]
  /-- `∇_0` is torsion-free and compatible with `g`. -/
  isLeviCivita : g.IsLeviCivitaConnection cov₀
  /-- `∇_0` is flat on `M`. -/
  isFlat : ∀ x : M, cov₀.curvatureTensor x = 0
  /-- Local potentiality: `∇_0 ∘` is symmetric in its first two arguments. -/
  isPotential : IsPotentialTangentAlgebra cov₀ mul

attribute [instance] PreFrobeniusStructure.instContMDiffCov₀

/-- The distinguished flat connection of a `PreFrobeniusStructure` is compatible with `g`. -/
theorem PreFrobeniusStructure.isMetricCompatible
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (P : PreFrobeniusStructure I M g) : g.IsMetricCompatible P.cov₀ :=
  P.isLeviCivita.isMetricCompatible

/-- The distinguished flat connection of a `PreFrobeniusStructure` is torsion-free. -/
theorem PreFrobeniusStructure.isTorsionFree
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (P : PreFrobeniusStructure I M g) : P.cov₀.IsTorsionFree :=
  (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero P.cov₀).mpr P.isLeviCivita.torsion

variable (I M) in
/-- A **Frobenius manifold structure** `(M, ∘, ∇_0, g)`: a pre-Frobenius structure whose
commutative tangent bundle multiplication `∘` is also associative. -/
structure FrobeniusStructure
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) extends
    PreFrobeniusStructure I M g where
  /-- Fibrewise associativity `(u ∘ v) ∘ w = u ∘ (v ∘ w)` of the tangent multiplication. -/
  isAssoc : IsAssocTangentAlgebra mul

end MetricAndCovDeriv

end TangentAlgebra

section WDVV

/-- The coordinate **WDVV (Witten--Dijkgraaf--Verlinde--Verlinde) equations** for structure
constants `C_{abc}` and inverse metric `(g^{ef})`:
`∑_{e,f} C_{abe} g^{ef} C_{fcd} = ∑_{e,f} C_{bce} g^{ef} C_{fad}` for all `a, b, c, d`. -/
def SatisfiesWDVV {n : ℕ} (C : Fin n → Fin n → Fin n → ℝ)
    (gInv : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ a b c d : Fin n,
    ∑ e : Fin n, ∑ f : Fin n, C a b e * gInv e f * C f c d =
      ∑ e : Fin n, ∑ f : Fin n, C b c e * gInv e f * C f a d

/-- Definitional unfolding of `SatisfiesWDVV`. -/
theorem satisfiesWDVV_def {n : ℕ} (C : Fin n → Fin n → Fin n → ℝ)
    (gInv : Matrix (Fin n) (Fin n) ℝ) :
    SatisfiesWDVV C gInv =
      ∀ a b c d : Fin n,
        ∑ e : Fin n, ∑ f : Fin n, C a b e * gInv e f * C f c d =
          ∑ e : Fin n, ∑ f : Fin n, C b c e * gInv e f * C f a d := by
  rfl

/-- Index-wise characterization of `SatisfiesWDVV`. -/
@[grind =]
theorem satisfiesWDVV_iff {n : ℕ} (C : Fin n → Fin n → Fin n → ℝ)
    (gInv : Matrix (Fin n) (Fin n) ℝ) :
    SatisfiesWDVV C gInv ↔
      ∀ a b c d : Fin n,
        ∑ e : Fin n, ∑ f : Fin n, C a b e * gInv e f * C f c d =
          ∑ e : Fin n, ∑ f : Fin n, C b c e * gInv e f * C f a d := by
  exact Iff.rfl

/-- The $\mathbb{Z}/2\mathbb{Z}$-graded **super-WDVV equations** with parity assignment
`parity : Fin n → ℕ`:
`∑_{e,f} C_{abe} g^{ef} C_{fcd} = (-1)^{|a|(|b| + |c|)} ∑_{e,f} C_{bce} g^{ef} C_{fad}`. -/
def SatisfiesSuperWDVV {n : ℕ} (parity : Fin n → ℕ)
    (C : Fin n → Fin n → Fin n → ℝ) (gInv : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ a b c d : Fin n,
    ∑ e : Fin n, ∑ f : Fin n, C a b e * gInv e f * C f c d =
      (-1 : ℝ) ^ (parity a * (parity b + parity c)) *
        ∑ e : Fin n, ∑ f : Fin n, C b c e * gInv e f * C f a d

/-- Definitional unfolding of `SatisfiesSuperWDVV`. -/
theorem satisfiesSuperWDVV_def {n : ℕ} (parity : Fin n → ℕ)
    (C : Fin n → Fin n → Fin n → ℝ) (gInv : Matrix (Fin n) (Fin n) ℝ) :
    SatisfiesSuperWDVV parity C gInv =
      ∀ a b c d : Fin n,
        ∑ e : Fin n, ∑ f : Fin n, C a b e * gInv e f * C f c d =
          (-1 : ℝ) ^ (parity a * (parity b + parity c)) *
            ∑ e : Fin n, ∑ f : Fin n, C b c e * gInv e f * C f a d := by
  rfl

/-- Index-wise characterization of `SatisfiesSuperWDVV`. -/
@[grind =]
theorem satisfiesSuperWDVV_iff {n : ℕ} (parity : Fin n → ℕ)
    (C : Fin n → Fin n → Fin n → ℝ) (gInv : Matrix (Fin n) (Fin n) ℝ) :
    SatisfiesSuperWDVV parity C gInv ↔
      ∀ a b c d : Fin n,
        ∑ e : Fin n, ∑ f : Fin n, C a b e * gInv e f * C f c d =
          (-1 : ℝ) ^ (parity a * (parity b + parity c)) *
            ∑ e : Fin n, ∑ f : Fin n, C b c e * gInv e f * C f a d := by
  exact Iff.rfl

/-- In purely even grading (`parity = 0`), `SatisfiesSuperWDVV` reduces to `SatisfiesWDVV`. -/
theorem satisfiesSuperWDVV_zero_iff {n : ℕ}
    (C : Fin n → Fin n → Fin n → ℝ) (gInv : Matrix (Fin n) (Fin n) ℝ) :
    SatisfiesSuperWDVV (fun _ ↦ 0) C gInv ↔ SatisfiesWDVV C gInv := by
  simp [SatisfiesSuperWDVV, SatisfiesWDVV]

section BasisEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The Gram matrix `g_{ab} = g_x(e_a, e_b)` of a smooth nondegenerate metric `g` in a basis `e` of
`T_x M`. -/
def fiberMetricMatrix (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) {n : ℕ}
    (e : Module.Basis (Fin n) ℝ (TangentSpace I x)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦ g x (e a) (e b)

/-- Entrywise evaluation of `fiberMetricMatrix`. -/
theorem fiberMetricMatrix_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I x)) (a b : Fin n) :
    fiberMetricMatrix g x e a b = g x (e a) (e b) := by
  rfl

/-- Lowered-index structure constants `Φ_{abc} = g_x(e_a ∘ e_b, e_c)` in a basis `e` of `T_x M`. -/
def fiberStructureConstants₃ (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (a b c : Fin n) : ℝ :=
  g x (mul x (e a) (e b)) (e c)

/-- Evaluation of `fiberStructureConstants₃`. -/
theorem fiberStructureConstants₃_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I x)) (a b c : Fin n) :
    fiberStructureConstants₃ g mul x e a b c = g x (mul x (e a) (e b)) (e c) := by
  rfl

/-- The Gram matrix `g_{ab} = g_x(e_a, e_b)` of a nondegenerate metric in any basis `e` of `T_x M`
is symmetric. -/
theorem fiberMetricMatrix_transpose (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I x)) :
    (fiberMetricMatrix g x e)ᵀ = fiberMetricMatrix g x e := by
  ext a b; simp [fiberMetricMatrix, g.apply_comm]

/-- The Gram matrix `g_{ab} = g_x(e_a, e_b)` of a nondegenerate metric in any basis `e` of `T_x M`
has invertible determinant. -/
theorem isUnit_det_fiberMetricMatrix (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I x)) :
    IsUnit (fiberMetricMatrix g x e).det := by
  have hinj : Function.Injective (fiberMetricMatrix g x e).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hw : ∑ b : Fin n, v b • e b = 0 := by
      refine (g.nondegenerate x).1 _ fun u ↦ ?_
      change g x (∑ b : Fin n, v b • e b) u = 0
      rw [map_sum]
      simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply, smul_eq_mul]
      have hu : ∀ b : Fin n, g x (e b) u = ∑ a : Fin n, e.repr u a * g x (e a) (e b) := by
        intro b
        conv_lhs => rw [← e.sum_repr u, map_sum]
        simp only [map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [g.apply_comm x (e b) (e a)]
      rw [Finset.sum_congr rfl fun b _ ↦ by rw [hu b, Finset.mul_sum]]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have ha : ∑ b : Fin n, g x (e a) (e b) * v b = 0 := congrFun hv a
      calc ∑ b : Fin n, v b * (e.repr u a * g x (e a) (e b))
          = e.repr u a * ∑ b : Fin n, g x (e a) (e b) * v b := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ by ring
        _ = 0 := by rw [ha, mul_zero]
    ext b
    exact Fintype.linearIndependent_iff.mp e.linearIndependent v hw b
  have hbij : Function.Bijective (fiberMetricMatrix g x e).mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let eqv := LinearEquiv.ofBijective (fiberMetricMatrix g x e).mulVecLin hbij
  have hcomp : eqv.toLinearMap.det * eqv.symm.toLinearMap.det = 1 := by
    rw [← LinearMap.det_comp, LinearEquiv.comp_symm, LinearMap.det_id]
  have hdet : IsUnit (fiberMetricMatrix g x e).mulVecLin.det :=
    isUnit_iff_exists_inv.mpr ⟨eqv.symm.toLinearMap.det, hcomp⟩
  have hlin : (fiberMetricMatrix g x e).mulVecLin = Matrix.toLin' (fiberMetricMatrix g x e) := by
    ext v i; simp [Matrix.toLin'_apply]
  rw [hlin, LinearMap.det_toLin'] at hdet
  exact hdet

/-- Raising the third index of `Φ_{abe} = g_x(e_a ∘ e_b, e_e)` by `(g_{ab})⁻¹` recovers the
expansion coefficients of `e_a ∘ e_b` in the basis `e`. -/
theorem sum_fiberStructureConstants₃_mul_inv_eq_repr
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (a b f : Fin n) :
    ∑ e' : Fin n, fiberStructureConstants₃ g mul x e a b e' *
        (fiberMetricMatrix g x e)⁻¹ e' f =
      e.repr (mul x (e a) (e b)) f := by
  have hinv : fiberMetricMatrix g x e * (fiberMetricMatrix g x e)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_det_fiberMetricMatrix g x e)
  have hexp : mul x (e a) (e b) = ∑ k : Fin n, e.repr (mul x (e a) (e b)) k • e k :=
    (e.sum_repr (mul x (e a) (e b))).symm
  have hΦ (e' : Fin n) :
      fiberStructureConstants₃ g mul x e a b e' =
        ∑ k : Fin n, e.repr (mul x (e a) (e b)) k * fiberMetricMatrix g x e k e' := by
    rw [fiberStructureConstants₃]
    conv_lhs => rw [hexp, map_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, fiberMetricMatrix,
      Matrix.of_apply]
    rfl
  simp_rw [hΦ, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc ∑ k : Fin n, ∑ e' : Fin n,
        e.repr (mul x (e a) (e b)) k * fiberMetricMatrix g x e k e' *
          (fiberMetricMatrix g x e)⁻¹ e' f
      = ∑ k : Fin n, e.repr (mul x (e a) (e b)) k *
          (fiberMetricMatrix g x e * (fiberMetricMatrix g x e)⁻¹) k f := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    _ = e.repr (mul x (e a) (e b)) f := by simp [hinv, Matrix.one_apply]

/-- For a commutative `g`-invariant tangent multiplication, the left-hand side of the coordinate
WDVV equation equals `g_x((e_a ∘ e_b) ∘ e_c, e_d)`. -/
theorem wdvv_lhs_eq_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (hinv : IsMetricInvariantTangentAlgebra g mul)
    (hcomm : ∀ (y : M) (u v : TangentSpace I y), mul y u v = mul y v u)
    (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (a b c d : Fin n) :
    ∑ e' : Fin n, ∑ f : Fin n,
        fiberStructureConstants₃ g mul x e a b e' *
          (fiberMetricMatrix g x e)⁻¹ e' f *
          fiberStructureConstants₃ g mul x e f c d =
      g x (mul x (mul x (e a) (e b)) (e c)) (e d) := by
  have hsum_e : ∀ f : Fin n,
      ∑ e' : Fin n, fiberStructureConstants₃ g mul x e a b e' *
        (fiberMetricMatrix g x e)⁻¹ e' f *
        fiberStructureConstants₃ g mul x e f c d =
      e.repr (mul x (e a) (e b)) f * fiberStructureConstants₃ g mul x e f c d := by
    intro f; rw [← Finset.sum_mul, sum_fiberStructureConstants₃_mul_inv_eq_repr]
  rw [Finset.sum_comm]
  simp_rw [hsum_e]
  have hΦ3 (f : Fin n) :
      fiberStructureConstants₃ g mul x e f c d = g x (mul x (e c) (e d)) (e f) := by
    rw [fiberStructureConstants₃, hinv.apply_comm_left hcomm x (e f) (e c) (e d),
      hcomm x (e d) (e c)]
  simp_rw [hΦ3]
  have hexp : mul x (e a) (e b) = ∑ f : Fin n, e.repr (mul x (e a) (e b)) f • e f :=
    (e.sum_repr (mul x (e a) (e b))).symm
  rw [hinv.apply_comm_left hcomm x (mul x (e a) (e b)) (e c) (e d), hcomm x (e d) (e c)]
  conv_rhs => rw [hexp, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- For a commutative `g`-invariant tangent multiplication, the right-hand side of the coordinate
WDVV equation equals `g_x(e_a ∘ (e_b ∘ e_c), e_d)`. -/
theorem wdvv_rhs_eq_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (hinv : IsMetricInvariantTangentAlgebra g mul)
    (hcomm : ∀ (y : M) (u v : TangentSpace I y), mul y u v = mul y v u)
    (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (a b c d : Fin n) :
    ∑ e' : Fin n, ∑ f : Fin n,
        fiberStructureConstants₃ g mul x e b c e' *
          (fiberMetricMatrix g x e)⁻¹ e' f *
          fiberStructureConstants₃ g mul x e f a d =
      g x (mul x (e a) (mul x (e b) (e c))) (e d) := by
  rw [wdvv_lhs_eq_apply g mul hinv hcomm x e b c a d, hcomm x (mul x (e b) (e c)) (e a)]

/-- **WDVV equivalence on basis elements**: for a commutative `g`-invariant tangent
multiplication, the coordinate WDVV equations in a basis `e` of `T_x M` hold if and only if
`(e_a ∘ e_b) ∘ e_c = e_a ∘ (e_b ∘ e_c)` for all basis indices `a, b, c`. -/
theorem satisfiesWDVV_iff_basis_assoc
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (hinv : IsMetricInvariantTangentAlgebra g mul)
    (hcomm : ∀ (y : M) (u v : TangentSpace I y), mul y u v = mul y v u)
    (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I x)) :
    SatisfiesWDVV (fiberStructureConstants₃ g mul x e) (fiberMetricMatrix g x e)⁻¹ ↔
      ∀ a b c : Fin n, mul x (mul x (e a) (e b)) (e c) = mul x (e a) (mul x (e b) (e c)) := by
  simp only [SatisfiesWDVV, wdvv_lhs_eq_apply g mul hinv hcomm x e]
  constructor
  · intro h a b c
    rw [← sub_eq_zero]
    refine (g.nondegenerate x).2 _ fun w ↦ ?_
    change g x w (mul x (mul x (e a) (e b)) (e c) - mul x (e a) (mul x (e b) (e c))) = 0
    rw [← e.sum_repr w, map_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    have hd : g x (e d) (mul x (mul x (e a) (e b)) (e c)) =
        g x (e d) (mul x (e a) (mul x (e b) (e c))) := by
      rw [g.apply_comm x (e d), g.apply_comm x (e d), h a b c d,
        hcomm x (e a) (mul x (e b) (e c))]
    rw [map_sub ((g.toContMDiffSection x) (e d)), sub_eq_zero.mpr hd, mul_zero]
  · intro hassoc a b c d
    rw [hassoc a b c, hcomm x (e a) (mul x (e b) (e c))]

/-- **Pointwise WDVV associativity equivalence**: for a commutative `g`-invariant tangent
multiplication, the coordinate WDVV equations in any basis `e` of `T_x M` hold if and only if
`mul x` is associative on `T_x M`. -/
theorem satisfiesWDVV_iff_assoc_at
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (hinv : IsMetricInvariantTangentAlgebra g mul)
    (hcomm : ∀ (y : M) (u v : TangentSpace I y), mul y u v = mul y v u)
    (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I x)) :
    SatisfiesWDVV (fiberStructureConstants₃ g mul x e) (fiberMetricMatrix g x e)⁻¹ ↔
      ∀ u v w : TangentSpace I x, mul x (mul x u v) w = mul x u (mul x v w) := by
  rw [satisfiesWDVV_iff_basis_assoc g mul hinv hcomm x e]
  refine ⟨fun h u v w ↦ ?_, fun h a b c ↦ h (e a) (e b) (e c)⟩
  rw [← e.sum_repr u, ← e.sum_repr v, ← e.sum_repr w]
  simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply,
    Finset.smul_sum, smul_smul, mul_assoc, h]

/-- **Global WDVV associativity equivalence**: relative to a fibrewise basis of `TM`, a
commutative `g`-invariant tangent multiplication is associative everywhere if and only if its
structure constants satisfy the WDVV equations at every point. -/
theorem forall_satisfiesWDVV_iff_isAssocTangentAlgebra
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (hinv : IsMetricInvariantTangentAlgebra g mul)
    (hcomm : ∀ (y : M) (u v : TangentSpace I y), mul y u v = mul y v u)
    {n : ℕ} (e : ∀ x : M, Module.Basis (Fin n) ℝ (TangentSpace I x)) :
    (∀ x : M, SatisfiesWDVV (fiberStructureConstants₃ g mul x (e x))
        (fiberMetricMatrix g x (e x))⁻¹) ↔
      IsAssocTangentAlgebra mul := by
  simp only [satisfiesWDVV_iff_assoc_at g mul hinv hcomm, IsAssocTangentAlgebra]

end BasisEquivalence

end WDVV

section StructureConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The endomorphism-valued `1`-form `v ↦ (Y ↦ lam • (v ∘ Y))` generating Dubrovin's structure
connection pencil. -/
def structureOneForm
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (lam : ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  let _ : IsNormableSpace ℝ (TangentSpace I x) :=
    (VectorBundle.continuousLinearEquivAt ℝ E (fun y : M ↦ TangentSpace I y) x).isNormableSpace
  lam • (mul x).flip

/-- Evaluation of `structureOneForm`. -/
@[simp, grind =]
theorem structureOneForm_apply
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (lam : ℝ) (x : M) (y v : TangentSpace I x) :
    structureOneForm mul lam x y v = lam • mul x v y := by
  rfl

/-- **Dubrovin's structure connection pencil** `∇_λ` associated to a base connection `cov₀`, a
tangent multiplication `mul`, and a spectral parameter `lam : ℝ`, defined by
`(∇_λ)_v Y = ∇_{0, v} Y + λ (v ∘ Y)`. -/
def structureConnection
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (lam : ℝ) :
    CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  cov₀.addOneForm (structureOneForm mul lam)

/-- Definitional unfolding of `structureConnection`. -/
theorem structureConnection_def
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (lam : ℝ) :
    structureConnection cov₀ mul lam = cov₀.addOneForm (structureOneForm mul lam) := by
  rfl

/-- Pointwise evaluation of `structureConnection cov₀ mul lam`:
`structureConnection cov₀ mul lam Y x v = cov₀ Y x v + lam • mul x v (Y x)`. -/
@[simp, grind =]
theorem structureConnection_apply
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (lam : ℝ) (Y : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    structureConnection cov₀ mul lam Y x v = cov₀ Y x v + lam • mul x v (Y x) := by
  simp [structureConnection, CovariantDerivative.addOneForm_apply]

/-- At `lam = 0`, Dubrovin's structure connection agrees pointwise with `cov₀`. -/
theorem structureConnection_zero_apply
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (Y : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    structureConnection cov₀ mul 0 Y x v = cov₀ Y x v := by
  simp

/-- When `cov₀` is torsion-free and `mul` is commutative, every connection in Dubrovin's pencil
`structureConnection cov₀ mul lam` is torsion-free. -/
theorem isTorsionFree_structureConnection
    {cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (ht : cov₀.IsTorsionFree)
    {mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hcomm : ∀ (x : M) (u v : TangentSpace I x), mul x u v = mul x v u)
    (lam : ℝ) :
    (structureConnection cov₀ mul lam).IsTorsionFree := by
  refine CovariantDerivative.isTorsionFree_addOneForm ht fun x v w ↦ ?_
  simp only [structureOneForm_apply, hcomm x w v]

/-- Smoothness of `structureConnection cov₀ mul lam` when `cov₀` is smooth and `mul` is smooth. -/
theorem contMDiffCovariantDerivative_structureConnection
    [FiniteDimensional ℝ E] [T2Space M]
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov₀ ∞]
    {mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hcont : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E) x (mul x)))
    (lam : ℝ) :
    CovariantDerivative.ContMDiffCovariantDerivative (structureConnection cov₀ mul lam) ∞ where
  contMDiff.contMDiff {Z} hZ := by
    rw [contMDiffOn_univ] at hZ ⊢
    have hZ' : CMDiff ∞ (T% Z) := by simpa using hZ
    have hiff := contMDiff_hom_iff (I := I) (F := E) (V := TangentSpace I)
      (G := E) (W := TangentSpace I) (fun y : M ↦ structureConnection cov₀ mul lam Z y)
    refine hiff.2 fun X hX ↦ ?_
    have h1 : CMDiff ∞ (T% (fun y ↦ cov₀ Z y (X y))) :=
      cov₀.contMDiff_apply hX (by simpa using hZ')
    have h2 : CMDiff ∞ (T% (fun y ↦ lam • mul y (X y) (Z y))) :=
      contMDiff_const.smul_section (hcont.clm_bundle_apply₂ hX hZ')
    exact (h1.add_section h2).congr fun y ↦ by simp [structureConnection_apply]

instance instContMDiffCovariantDerivativeStructureConnection
    [FiniteDimensional ℝ E] [T2Space M]
    (cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov₀ ∞]
    (A : TangentAlgebraStructure I M) (lam : ℝ) :
    CovariantDerivative.ContMDiffCovariantDerivative (structureConnection cov₀ A.mul lam) ∞ :=
  contMDiffCovariantDerivative_structureConnection cov₀ A.contMDiff lam

section CurvatureAndManin

variable [FiniteDimensional ℝ E]

/-- **Quadratic curvature operator expansion** for Dubrovin's structure connection pencil on
smooth vector fields `X, Y, Z`:
`R^{∇_λ}(X, Y) Z(x) = R^{∇_0}(X, Y) Z(x) + λ ((∇_{0, X} mul)(Y, Z) - (∇_{0, Y} mul)(X, Z))`
`+ λ^2 (X ∘ (Y ∘ Z) - Y ∘ (X ∘ Z))`. -/
theorem curvatureOperator_structureConnection
    {cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov₀ ∞]
    (ht : cov₀.IsTorsionFree)
    {mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hcont : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E) x (mul x)))
    (lam : ℝ) {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    (structureConnection cov₀ mul lam).curvatureOperator X Y Z x =
      cov₀.curvatureOperator X Y Z x +
        lam • (covDerivMul cov₀ mul x (X x) (Y x) (Z x) -
          covDerivMul cov₀ mul x (Y x) (X x) (Z x)) +
        lam ^ 2 • (mul x (X x) (mul x (Y x) (Z x)) - mul x (Y x) (mul x (X x) (Z x))) := by
  have hmul_diff : ∀ ⦃U V : Π y : M, TangentSpace I y⦄ ⦃z : M⦄,
      MDiffAt (T% U) z → MDiffAt (T% V) z →
      MDiffAt (T% (fun y ↦ mul y (U y) (V y))) z := fun {_ _ _} hU hV ↦
    (hcont.mdifferentiable (by simp)).mdifferentiableAt.clm_bundle_apply₂ hU hV
  have hXd := hX.mdifferentiable (by simp)
  have hYd := hY.mdifferentiable (by simp)
  have hZd := hZ.mdifferentiable (by simp)
  have hYZ_cov : CMDiff ∞ (T% (fun y ↦ cov₀ Z y (Y y))) :=
    cov₀.contMDiff_apply hY (by simpa using hZ)
  have hXZ_cov : CMDiff ∞ (T% (fun y ↦ cov₀ Z y (X y))) :=
    cov₀.contMDiff_apply hX (by simpa using hZ)
  have hYZ_mul : CMDiff ∞ (T% (fun y ↦ mul y (Y y) (Z y))) :=
    hcont.clm_bundle_apply₂ hY hZ
  have hXZ_mul : CMDiff ∞ (T% (fun y ↦ mul y (X y) (Z y))) :=
    hcont.clm_bundle_apply₂ hX hZ
  have hXY : (fun y ↦ structureConnection cov₀ mul lam Z y (Y y)) =
      (fun y ↦ cov₀ Z y (Y y)) + (fun _ : M ↦ lam) • fun y ↦ mul y (Y y) (Z y) := by
    funext y; simp [structureConnection_apply]
  have hYX : (fun y ↦ structureConnection cov₀ mul lam Z y (X y)) =
      (fun y ↦ cov₀ Z y (X y)) + (fun _ : M ↦ lam) • fun y ↦ mul y (X y) (Z y) := by
    funext y; simp [structureConnection_apply]
  have hsmulYZ : MDiffAt (T% ((fun _ : M ↦ lam) • fun y ↦ mul y (Y y) (Z y))) x :=
    ((contMDiff_const (c := lam)).smul_section hYZ_mul).mdifferentiable (by simp) x
  have hsmulXZ : MDiffAt (T% ((fun _ : M ↦ lam) • fun y ↦ mul y (X y) (Z y))) x :=
    ((contMDiff_const (c := lam)).smul_section hXZ_mul).mdifferentiable (by simp) x
  have hterm1 : structureConnection cov₀ mul lam
      (fun y ↦ structureConnection cov₀ mul lam Z y (Y y)) x (X x) =
      cov₀ (fun y ↦ cov₀ Z y (Y y)) x (X x) +
        lam • cov₀ (fun y ↦ mul y (Y y) (Z y)) x (X x) +
        lam • mul x (X x) (cov₀ Z x (Y x)) +
        lam ^ 2 • mul x (X x) (mul x (Y x) (Z x)) := by
    rw [hXY, structureConnection_apply, Pi.add_apply,
      cov₀.isCovariantDerivativeOnUniv.add (hYZ_cov.mdifferentiable (by simp) x) hsmulYZ,
      add_apply, cov₀.covariantDerivative_smul_section_apply mdifferentiableAt_const
        (hYZ_mul.mdifferentiable (by simp) x) (X x),
      mvfderiv_const]
    simp only [Pi.smul_apply', zero_apply, zero_smul, add_zero, map_add, map_smul,
      smul_add, smul_smul, sq]
    abel
  have hterm2 : structureConnection cov₀ mul lam
      (fun y ↦ structureConnection cov₀ mul lam Z y (X y)) x (Y x) =
      cov₀ (fun y ↦ cov₀ Z y (X y)) x (Y x) +
        lam • cov₀ (fun y ↦ mul y (X y) (Z y)) x (Y x) +
        lam • mul x (Y x) (cov₀ Z x (X x)) +
        lam ^ 2 • mul x (Y x) (mul x (X x) (Z x)) := by
    rw [hYX, structureConnection_apply, Pi.add_apply,
      cov₀.isCovariantDerivativeOnUniv.add (hXZ_cov.mdifferentiable (by simp) x) hsmulXZ,
      add_apply, cov₀.covariantDerivative_smul_section_apply mdifferentiableAt_const
        (hXZ_mul.mdifferentiable (by simp) x) (Y x),
      mvfderiv_const]
    simp only [Pi.smul_apply', zero_apply, zero_smul, add_zero, map_add, map_smul,
      smul_add, smul_smul, sq]
    abel
  have hterm3 : structureConnection cov₀ mul lam Z x (mlieBracket I X Y x) =
      cov₀ Z x (mlieBracket I X Y x) +
        lam • (mul x (cov₀ Y x (X x)) (Z x) - mul x (cov₀ X x (Y x)) (Z x)) := by
    rw [structureConnection_apply,
      ← (CovariantDerivative.isTorsionFree_iff cov₀).mp ht (hXd x) (hYd x)]
    simp [map_sub]
  rw [CovariantDerivative.curvatureOperator_apply, hterm1, hterm2, hterm3,
    CovariantDerivative.curvatureOperator_apply,
    covDerivMul_apply (mul := mul) cov₀ (fun {_ _} hU hV ↦ hmul_diff hU hV) (hYd x) (hZd x) (X x),
    covDerivMul_apply (mul := mul) cov₀ (fun {_ _} hU hV ↦ hmul_diff hU hV) (hXd x) (hZd x) (Y x)]
  module

variable [T2Space M]

/-- **Exact quadratic curvature tensor expansion** for Dubrovin's structure connection pencil:
`R^{∇_λ}_x(u, v) w = R^{∇_0}_x(u, v) w + λ ((∇_{0, u} mul)(v, w) - (∇_{0, v} mul)(u, w))`
`+ λ^2 (u ∘ (v ∘ w) - v ∘ (u ∘ w))`. -/
theorem curvatureTensor_structureConnection
    {cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov₀ ∞]
    (ht : cov₀.IsTorsionFree)
    {mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hcont : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E) x (mul x)))
    (lam : ℝ) (x : M) (u v w : TangentSpace I x) :
    let _ := contMDiffCovariantDerivative_structureConnection cov₀ hcont lam
    (structureConnection cov₀ mul lam).curvatureTensor x u v w =
      cov₀.curvatureTensor x u v w +
        lam • (covDerivMul cov₀ mul x u v w - covDerivMul cov₀ mul x v u w) +
        lam ^ 2 • (mul x u (mul x v w) - mul x v (mul x u w)) := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  let _ := contMDiffCovariantDerivative_structureConnection cov₀ hcont lam
  dsimp only
  rw [CovariantDerivative.curvatureTensor_apply (structureConnection cov₀ mul lam) x hX hY hZ,
    cov₀.curvatureTensor_apply x hX hY hZ]
  exact curvatureOperator_structureConnection ht hcont lam hX hY hZ x

/-- A quadratic expression `A + lam • B + lam ^ 2 • C` in a real vector space vanishes at three
pairwise distinct scalars `lam₀, lam₁, lam₂ : ℝ` only if `A = 0`, `B = 0`, and `C = 0`. -/
theorem eq_zero_of_quadratic_three_distinct {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A B C : V} {lam₀ lam₁ lam₂ : ℝ}
    (h01 : lam₀ ≠ lam₁) (h02 : lam₀ ≠ lam₂) (h12 : lam₁ ≠ lam₂)
    (hp0 : A + lam₀ • B + lam₀ ^ 2 • C = 0)
    (hp1 : A + lam₁ • B + lam₁ ^ 2 • C = 0)
    (hp2 : A + lam₂ • B + lam₂ ^ 2 • C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have cancel_smul {c : ℝ} {v : V} (hc : c ≠ 0) (hv : c • v = 0) : v = 0 := by
    rw [← one_smul ℝ v, ← inv_mul_cancel₀ hc, mul_smul, hv, smul_zero]
  have hq1 : B + (lam₁ + lam₀) • C = 0 :=
    cancel_smul (sub_ne_zero.mpr h01.symm) <| by
      have : (lam₁ - lam₀) • (B + (lam₁ + lam₀) • C) =
          (A + lam₁ • B + lam₁ ^ 2 • C) - (A + lam₀ • B + lam₀ ^ 2 • C) := by module
      rw [this, hp1, hp0, sub_zero]
  have hq2 : B + (lam₂ + lam₀) • C = 0 :=
    cancel_smul (sub_ne_zero.mpr h02.symm) <| by
      have : (lam₂ - lam₀) • (B + (lam₂ + lam₀) • C) =
          (A + lam₂ • B + lam₂ ^ 2 • C) - (A + lam₀ • B + lam₀ ^ 2 • C) := by module
      rw [this, hp2, hp0, sub_zero]
  have hC : C = 0 :=
    cancel_smul (sub_ne_zero.mpr h12.symm) <| by
      have : (lam₂ - lam₁) • C =
          (B + (lam₂ + lam₀) • C) - (B + (lam₁ + lam₀) • C) := by module
      rw [this, hq2, hq1, sub_zero]
  have hB : B = 0 := by simpa [hC] using hq1
  exact ⟨by simpa [hB, hC] using hp0, hB, hC⟩

/-- **Manin's flatness theorem (three-parameter form)**: if `∇_0` is torsion-free, `mul` is
smooth and commutative, and `structureConnection cov₀ mul lam` has vanishing curvature tensor at
`x` for three pairwise distinct parameters `lam₀, lam₁, lam₂`, then `∇_0` is flat at `x`,
`(∇_0 mul)_x` is symmetric in its first two arguments, and `mul x` is associative. -/
theorem isFlat_structureConnection_of_three_distinct
    {cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov₀ ∞]
    (ht : cov₀.IsTorsionFree)
    {mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hcont : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E) x (mul x)))
    (hcomm : ∀ (x : M) (u v : TangentSpace I x), mul x u v = mul x v u)
    {lam₀ lam₁ lam₂ : ℝ} (h01 : lam₀ ≠ lam₁) (h02 : lam₀ ≠ lam₂) (h12 : lam₁ ≠ lam₂)
    (x : M)
    (hflat₀ : let _ := contMDiffCovariantDerivative_structureConnection cov₀ hcont lam₀
      (structureConnection cov₀ mul lam₀).curvatureTensor x = 0)
    (hflat₁ : let _ := contMDiffCovariantDerivative_structureConnection cov₀ hcont lam₁
      (structureConnection cov₀ mul lam₁).curvatureTensor x = 0)
    (hflat₂ : let _ := contMDiffCovariantDerivative_structureConnection cov₀ hcont lam₂
      (structureConnection cov₀ mul lam₂).curvatureTensor x = 0) :
    cov₀.curvatureTensor x = 0 ∧
      (∀ u v w : TangentSpace I x, covDerivMul cov₀ mul x u v w = covDerivMul cov₀ mul x v u w) ∧
      (∀ u v w : TangentSpace I x, mul x (mul x u v) w = mul x u (mul x v w)) := by
  have hvanish : ∀ u v w : TangentSpace I x,
      cov₀.curvatureTensor x u v w = 0 ∧
        (covDerivMul cov₀ mul x u v w - covDerivMul cov₀ mul x v u w = 0) ∧
        (mul x u (mul x v w) - mul x v (mul x u w) = 0) := by
    intro u v w
    have hp₀ := congr($(hflat₀) u v w)
    have hp₁ := congr($(hflat₁) u v w)
    have hp₂ := congr($(hflat₂) u v w)
    rw [curvatureTensor_structureConnection ht hcont lam₀ x u v w, LinearMap.zero_apply,
      LinearMap.zero_apply, LinearMap.zero_apply] at hp₀
    rw [curvatureTensor_structureConnection ht hcont lam₁ x u v w, LinearMap.zero_apply,
      LinearMap.zero_apply, LinearMap.zero_apply] at hp₁
    rw [curvatureTensor_structureConnection ht hcont lam₂ x u v w, LinearMap.zero_apply,
      LinearMap.zero_apply, LinearMap.zero_apply] at hp₂
    exact eq_zero_of_quadratic_three_distinct h01 h02 h12 hp₀ hp₁ hp₂
  refine ⟨by ext u v w; exact (hvanish u v w).1,
    fun u v w ↦ sub_eq_zero.mp (hvanish u v w).2.1, fun u v w ↦ ?_⟩
  have h1 := sub_eq_zero.mp (hvanish w u v).2.2
  calc mul x (mul x u v) w
      = mul x w (mul x u v) := hcomm x _ _
    _ = mul x u (mul x w v) := h1
    _ = mul x u (mul x v w) := by rw [hcomm x w v]

/-- **Manin's flatness theorem**: for a torsion-free smooth connection `cov₀` and a smooth
commutative bilinear tangent multiplication `mul`, Dubrovin's structure connection
`structureConnection cov₀ mul lam` has vanishing curvature tensor for all `lam : ℝ` if and only if
`cov₀` is flat, `covDerivMul cov₀ mul` is symmetric in its first two arguments (local
potentiality), and `mul` is associative. -/
theorem isFlat_structureConnection_forall_iff
    {cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov₀ ∞]
    (ht : cov₀.IsTorsionFree)
    {mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hcont : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E) x (mul x)))
    (hcomm : ∀ (x : M) (u v : TangentSpace I x), mul x u v = mul x v u) :
    (∀ (lam : ℝ) (x : M),
        let _ := contMDiffCovariantDerivative_structureConnection cov₀ hcont lam
        (structureConnection cov₀ mul lam).curvatureTensor x = 0) ↔
      (∀ x : M, cov₀.curvatureTensor x = 0) ∧
        IsPotentialTangentAlgebra cov₀ mul ∧
        IsAssocTangentAlgebra mul := by
  rw [isPotentialTangentAlgebra_iff]
  constructor
  · intro hforall
    have h3 (x : M) := isFlat_structureConnection_of_three_distinct ht hcont hcomm
      (lam₀ := 0) (lam₁ := 1) (lam₂ := 2) (by norm_num) (by norm_num) (by norm_num)
      x (hforall 0 x) (hforall 1 x) (hforall 2 x)
    exact ⟨fun x ↦ (h3 x).1, fun x ↦ (h3 x).2.1, fun x ↦ (h3 x).2.2⟩
  · rintro ⟨hflat, hpot, hassoc⟩ lam x
    let _ := contMDiffCovariantDerivative_structureConnection cov₀ hcont lam
    ext u v w
    rw [curvatureTensor_structureConnection ht hcont lam x u v w]
    have hR0 : cov₀.curvatureTensor x u v w = 0 := by simp [hflat x]
    have hP : covDerivMul cov₀ mul x u v w - covDerivMul cov₀ mul x v u w = 0 :=
      sub_eq_zero.mpr (hpot x u v w)
    have hA : mul x u (mul x v w) - mul x v (mul x u w) = 0 := by
      rw [← hassoc x u v w, hcomm x u v, hassoc x v u w, sub_self]
    simp [hR0, hP, hA]

/-- Equivalence between flatness of `structureConnection cov₀ mul lam` for all `lam : ℝ` and
flatness at any three pairwise distinct spectral parameters `lam₀, lam₁, lam₂ : ℝ`. -/
theorem isFlat_structureConnection_forall_iff_three_distinct
    {cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov₀ ∞]
    (ht : cov₀.IsTorsionFree)
    {mul : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hcont : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E) x (mul x)))
    (hcomm : ∀ (x : M) (u v : TangentSpace I x), mul x u v = mul x v u)
    {lam₀ lam₁ lam₂ : ℝ} (h01 : lam₀ ≠ lam₁) (h02 : lam₀ ≠ lam₂) (h12 : lam₁ ≠ lam₂) :
    (∀ (lam : ℝ) (x : M),
        let _ := contMDiffCovariantDerivative_structureConnection cov₀ hcont lam
        (structureConnection cov₀ mul lam).curvatureTensor x = 0) ↔
      (∀ x : M,
          let _ := contMDiffCovariantDerivative_structureConnection cov₀ hcont lam₀
          (structureConnection cov₀ mul lam₀).curvatureTensor x = 0) ∧
        (∀ x : M,
          let _ := contMDiffCovariantDerivative_structureConnection cov₀ hcont lam₁
          (structureConnection cov₀ mul lam₁).curvatureTensor x = 0) ∧
        (∀ x : M,
          let _ := contMDiffCovariantDerivative_structureConnection cov₀ hcont lam₂
          (structureConnection cov₀ mul lam₂).curvatureTensor x = 0) := by
  refine ⟨fun h ↦ ⟨h lam₀, h lam₁, h lam₂⟩, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  rw [isFlat_structureConnection_forall_iff ht hcont hcomm, isPotentialTangentAlgebra_iff]
  have h3 (x : M) :=
    isFlat_structureConnection_of_three_distinct ht hcont hcomm h01 h02 h12 x (h0 x) (h1 x) (h2 x)
  exact ⟨fun x ↦ (h3 x).1, fun x ↦ (h3 x).2.1, fun x ↦ (h3 x).2.2⟩

end CurvatureAndManin

end StructureConnection

section EuclideanWitness

/-- Componentwise product on `EuclideanSpace ℝ (Fin 2)` as a continuous bilinear map. -/
def euclidProdBilin :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun u v ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ u i * v i))
    (fun u₁ u₂ v ↦ by ext i; simp [add_mul])
    (fun c u v ↦ by ext i; simp [mul_assoc])
    (fun u v₁ v₂ ↦ by ext i; simp [mul_add])
    (fun c u v ↦ by ext i; simp [mul_left_comm])

/-- Componentwise evaluation of `euclidProdBilin`. -/
@[simp, grind =]
theorem euclidProdBilin_apply (u v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    euclidProdBilin u v i = u i * v i := by
  rfl

/-- Constant field of componentwise product multiplications on `EuclideanSpace ℝ (Fin 2)`. -/
def euclidProdMul (x : EuclideanSpace ℝ (Fin 2)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
  euclidProdBilin

/-- Componentwise evaluation of `euclidProdMul`. -/
@[simp, grind =]
theorem euclidProdMul_apply (x : EuclideanSpace ℝ (Fin 2))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) (i : Fin 2) :
    WithLp.ofLp (euclidProdMul x u v) i = WithLp.ofLp u i * WithLp.ofLp v i := by
  rfl

/-- The semisimple product algebra `ℝ × ℝ` as a smooth `TangentAlgebraStructure` on
`EuclideanSpace ℝ (Fin 2)`. -/
def euclidProdTangentAlgebra :
    TangentAlgebraStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  mul := euclidProdMul
  contMDiff := by
    have hiff₁ := contMDiff_hom_iff
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (F := EuclideanSpace ℝ (Fin 2))
      (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (G := EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (W := fun x : EuclideanSpace ℝ (Fin 2) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ euclidProdMul x)
    refine hiff₁.2 fun X hX ↦ ?_
    have hiff₂ := contMDiff_hom_iff
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (F := EuclideanSpace ℝ (Fin 2))
      (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (G := EuclideanSpace ℝ (Fin 2)) (W := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ euclidProdMul x (X x))
    refine hiff₂.2 fun Y hY ↦ ?_
    have hXc : ContDiff ℝ ∞ X := contMDiff_vectorSpace_iff_contDiff.mp hX
    have hYc : ContDiff ℝ ∞ Y := contMDiff_vectorSpace_iff_contDiff.mp hY
    exact contMDiff_vectorSpace_iff_contDiff.mpr
      (euclidProdBilin.isBoundedBilinearMap.contDiff.comp (hXc.prodMk hYc))
  mul_comm x u v := by
    apply PiLp.ext
    intro i
    exact mul_comm (WithLp.ofLp u i) (WithLp.ofLp v i)

/-- Nontriviality witness: `euclidProdTangentAlgebra` is non-zero. -/
theorem euclidProdTangentAlgebra_ne_zero :
    euclidProdTangentAlgebra.mul ≠ 0 := by
  intro h0
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have h1 : (euclidProdTangentAlgebra.mul 0 e₀ e₀).ofLp 0 =
      (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 := by
    rw [h0]; rfl
  change e₀.ofLp 0 * e₀.ofLp 0 = 0 at h1
  have he₀ : e₀.ofLp 0 = 1 := by simp [e₀]
  rw [he₀] at h1
  norm_num at h1

/-- Associativity of `euclidProdTangentAlgebra`. -/
theorem euclidProdTangentAlgebra_isAssoc :
    IsAssocTangentAlgebra euclidProdTangentAlgebra.mul := by
  intro x u v w
  apply PiLp.ext
  intro i
  exact mul_assoc (WithLp.ofLp u i) (WithLp.ofLp v i) (WithLp.ofLp w i)

/-- The standard Euclidean metric on `EuclideanSpace ℝ (Fin 2)` as a smooth nondegenerate
metric. -/
def euclidProdMetric :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := EuclideanSpace ℝ (Fin 2)) :=
  ContMDiffNondegenerateMetric.ofRiemannianBundle
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))

/-- Metric invariance `g(u ∘ v, w) = g(u, v ∘ w)` of `euclidProdTangentAlgebra` with respect to
the standard Euclidean metric on `EuclideanSpace ℝ (Fin 2)`. -/
theorem euclidProdTangentAlgebra_isMetricInvariant :
    IsMetricInvariantTangentAlgebra euclidProdMetric euclidProdTangentAlgebra.mul := by
  intro x u v w
  rw [euclidProdMetric, ContMDiffNondegenerateMetric.ofRiemannianBundle_apply,
    ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]
  change ∑ i : Fin 2, inner ℝ (u.ofLp i * v.ofLp i) (w.ofLp i) =
    ∑ i : Fin 2, inner ℝ (u.ofLp i) (v.ofLp i * w.ofLp i)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Local potentiality (parallelism of multiplication) of `euclidProdTangentAlgebra` with respect
to the Euclidean Levi-Civita connection. -/
theorem euclidProdTangentAlgebra_isPotential :
    IsPotentialTangentAlgebra
      (CovariantDerivative.leviCivitaConnection
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      euclidProdTangentAlgebra.mul := by
  let cov₀ := CovariantDerivative.leviCivitaConnection
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  have hzero : ∀ (x : EuclideanSpace ℝ (Fin 2))
      (u v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x),
      covDerivMul cov₀ euclidProdTangentAlgebra.mul x u v w = 0 := by
    intro x u v w
    let Cv : Π y : EuclideanSpace ℝ (Fin 2),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y := fun _ ↦ v
    let Cw : Π y : EuclideanSpace ℝ (Fin 2),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y := fun _ ↦ w
    have hCv : MDiffAt (T% Cv) x :=
      (contMDiff_vectorSpace_iff_contDiff (n := ∞).2 contDiff_const).mdifferentiableAt (by simp)
    have hCw : MDiffAt (T% Cw) x :=
      (contMDiff_vectorSpace_iff_contDiff (n := ∞).2 contDiff_const).mdifferentiableAt (by simp)
    change covDerivMul cov₀ euclidProdTangentAlgebra.mul x u (Cv x) (Cw x) = 0
    rw [covDerivMul_apply (mul := euclidProdTangentAlgebra.mul) cov₀
      (fun {_ _} ↦ euclidProdTangentAlgebra.mdifferentiableAt_apply) hCv hCw u]
    have h1 : cov₀ (fun y ↦ euclidProdTangentAlgebra.mul y (Cv y) (Cw y)) x = 0 :=
      leviCivitaConnection_const_model_space (euclidProdBilin v w) x
    have h2 : cov₀ Cv x = 0 :=
      leviCivitaConnection_const_model_space (F := EuclideanSpace ℝ (Fin 2))
        (v : EuclideanSpace ℝ (Fin 2)) x
    have h3 : cov₀ Cw x = 0 :=
      leviCivitaConnection_const_model_space (F := EuclideanSpace ℝ (Fin 2))
        (w : EuclideanSpace ℝ (Fin 2)) x
    rw [h1, h2, h3]
    simp
  rw [isPotentialTangentAlgebra_iff]
  intro x u v w
  rw [hzero, hzero]

/-- Concrete nontrivial pre-Frobenius structure on `EuclideanSpace ℝ (Fin 2)`. -/
def euclidProdPreFrobenius :
    PreFrobeniusStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      euclidProdMetric where
  toTangentAlgebraStructure := euclidProdTangentAlgebra
  metricInvariant := euclidProdTangentAlgebra_isMetricInvariant
  cov₀ := CovariantDerivative.leviCivitaConnection
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  isLeviCivita :=
    ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  isFlat := curvatureTensor_leviCivitaConnection_model_space
  isPotential := euclidProdTangentAlgebra_isPotential

/-- **Concrete nontrivial flat Frobenius manifold witness** on `EuclideanSpace ℝ (Fin 2)` with the
semisimple product algebra `ℝ × ℝ`, standard Euclidean metric, and flat Euclidean connection. -/
def euclidProdFrobenius :
    FrobeniusStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      euclidProdMetric where
  toPreFrobeniusStructure := euclidProdPreFrobenius
  isAssoc := euclidProdTangentAlgebra_isAssoc

/-- In the standard orthonormal basis of `EuclideanSpace ℝ (Fin 2)`, the Gram matrix of
`euclidProdMetric` is the identity matrix. -/
theorem euclidProd_fiberMetricMatrix_eq_one (x : EuclideanSpace ℝ (Fin 2)) :
    fiberMetricMatrix euclidProdMetric x
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis :
        Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)) = 1 := by
  ext a b
  simp only [fiberMetricMatrix, Matrix.of_apply, euclidProdMetric,
    ContMDiffNondegenerateMetric.ofRiemannianBundle_apply, Matrix.one_apply]
  exact orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal a b

/-- The structure constants of `euclidProdFrobenius` in the standard orthonormal basis satisfy
the coordinate WDVV equations at every point of `EuclideanSpace ℝ (Fin 2)`. -/
theorem euclidProd_satisfiesWDVV (x : EuclideanSpace ℝ (Fin 2)) :
    SatisfiesWDVV
      (fiberStructureConstants₃ euclidProdMetric euclidProdTangentAlgebra.mul x
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis :
          Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)))
      (fiberMetricMatrix euclidProdMetric x
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis :
          Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)))⁻¹ :=
  (satisfiesWDVV_iff_assoc_at euclidProdMetric euclidProdTangentAlgebra.mul
    euclidProdTangentAlgebra_isMetricInvariant euclidProdTangentAlgebra.mul_comm x
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).mpr (euclidProdTangentAlgebra_isAssoc x)

/-- Every connection in Dubrovin's structure connection pencil for `euclidProdFrobenius` is
flat on `EuclideanSpace ℝ (Fin 2)` by Manin's flatness theorem. -/
theorem euclidProd_structureConnection_isFlat (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    let _ := instContMDiffCovariantDerivativeStructureConnection
      euclidProdPreFrobenius.cov₀ euclidProdTangentAlgebra lam
    (structureConnection euclidProdPreFrobenius.cov₀
      euclidProdTangentAlgebra.mul lam).curvatureTensor x = 0 := by
  have hforall := (isFlat_structureConnection_forall_iff euclidProdPreFrobenius.isTorsionFree
    euclidProdTangentAlgebra.contMDiff euclidProdTangentAlgebra.mul_comm).mpr
    ⟨euclidProdPreFrobenius.isFlat, euclidProdTangentAlgebra_isPotential,
      euclidProdTangentAlgebra_isAssoc⟩
  exact hforall lam x

end EuclideanWitness

end PaperLib.FrobeniusManifold
