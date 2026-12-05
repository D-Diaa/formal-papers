module

public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.Algebra.Lie.AffineLine
public import TauCeti.Algebra.Lie.Heisenberg.Basic
public import TauCeti.Geometry.Lie.Exponential.Basic
public import TauCeti.Geometry.Lie.Interior
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.ModelSpace
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Reductive Metric Lie Algebras, Geodesic Orbit Spaces, and Lorentz Double Extensions

Foundational algebraic and homogeneous-geometric structures for reductive pseudo-Riemannian metric
Lie algebras, geodesic-orbit decompositions, nilmanifold decompositions, signature predicates, and
Lorentz double extensions:

- **Reductive metric Lie decompositions (`LieAlgebra.ReductiveMetricLie`)**: a real Lie algebra
  $\mathfrak{g} = \mathfrak{h} \oplus \mathfrak{m}$ with isotropy subalgebra $\mathfrak{h}$,
  $\mathrm{ad}_{\mathfrak{g}}(\mathfrak{h})$-invariant complement $\mathfrak{m}$, canonical
  projections `projH`, `projM`, alternative complement equivalence `complementEquiv` and induced
  bilinear form `inducedForm`, the algebraic Geodesic Lemma predicate `IsGeodesicOrbit`, linear
  $\mathrm{ad}(\mathfrak{h})$-equivariant geodesic graphs `IsLinearEquivariantGeodesicGraph`,
  and $G$-natural reductivity `IsNaturallyReductive`.
- **Geometric reductive homogeneous spaces (`PseudoRiemannian.HomogeneousReductiveSpace`)**:
  connected smooth real Lie groups acting smoothly, transitively, and by isometries on
  pseudo-Riemannian manifolds $(M, ds^2)$ with reductive splitting at a basepoint, inducing
  `toReductiveMetricLie` and the geometric geodesic-orbit predicate `IsGeometricGO`.
- **Signature predicates, two-step nilpotency, nilmanifold decompositions, and Lorentz double
  extensions**: `LinearMap.BilinForm.IsDefiniteForm`, `LinearMap.BilinForm.IsLorentzSignature`,
  `LieAlgebra.IsTwoStepOrAbelian`, `LieAlgebra.ReductiveNilmanifoldLie`, and
  `LieAlgebra.IsLorentzDoubleExtension`, together with basic properties and non-degenerate positive
  and negative witnesses.

## Main declarations

* `LieAlgebra.ReductiveMetricLie`, `LieAlgebra.ReductiveMetricLie.projM`,
  `LieAlgebra.ReductiveMetricLie.projH`, `LieAlgebra.ReductiveMetricLie.IsGeodesicOrbit`,
  `LieAlgebra.ReductiveMetricLie.IsLinearEquivariantGeodesicGraph`,
  `LieAlgebra.ReductiveMetricLie.complementEquiv`, `LieAlgebra.ReductiveMetricLie.inducedForm`,
  `LieAlgebra.ReductiveMetricLie.IsNaturallyReductive`.
* `PseudoRiemannian.HomogeneousReductiveSpace`,
  `PseudoRiemannian.HomogeneousReductiveSpace.toReductiveMetricLie`,
  `PseudoRiemannian.HomogeneousReductiveSpace.IsGeometricGO`.
* `LinearMap.BilinForm.IsDefiniteForm`, `LinearMap.BilinForm.IsLorentzSignature`.
* `LieAlgebra.IsTwoStepOrAbelian`, `LieAlgebra.isTwoStepOrAbelian_iff_bracket_eq_zero`,
  `LieAlgebra.ReductiveNilmanifoldLie`, `LieAlgebra.IsLorentzDoubleExtension`.
-/

public section

/-! ### 1. Reductive Metric Lie Decompositions and Geodesic Orbit Predicates -/

namespace LieAlgebra

section ReductiveLie

/-- A **reductive metric Lie decomposition** $\mathfrak{g} = \mathfrak{h} \oplus \mathfrak{m}$:
a real Lie algebra $\mathfrak{g}$, a Lie subalgebra $\mathfrak{h} \le \mathfrak{g}$, an
$\mathrm{ad}_{\mathfrak{g}}(\mathfrak{h})$-invariant complementary subspace $\mathfrak{m}$,
and an $\mathrm{ad}_{\mathfrak{g}}(\mathfrak{h})$-invariant symmetric nondegenerate
bilinear form $B$ on $\mathfrak{m}$. -/
structure ReductiveMetricLie (g : Type*) [LieRing g] [LieAlgebra ℝ g] where
  /-- The isotropy Lie subalgebra $\mathfrak{h} \le \mathfrak{g}$. -/
  h : LieSubalgebra ℝ g
  /-- The reductive complement $\mathfrak{m} \le \mathfrak{g}$. -/
  m : Submodule ℝ g
  /-- Direct-sum decomposition $\mathfrak{g} = \mathfrak{h} \oplus \mathfrak{m}$. -/
  isCompl : IsCompl h.toSubmodule m
  /-- Stability $\mathrm{ad}_{\mathfrak{g}}(\mathfrak{h})(\mathfrak{m}) \subseteq
  \mathfrak{m}$. -/
  ad_mem : ∀ L ∈ h, ∀ X ∈ m, ⁅L, X⁆ ∈ m
  /-- The symmetric nondegenerate inner product on $\mathfrak{m}$. -/
  B : LinearMap.BilinForm ℝ m
  /-- Symmetry of $B$. -/
  B_symm : B.IsSymm
  /-- Nondegeneracy of $B$. -/
  B_nondegenerate : B.Nondegenerate
  /-- Skew-symmetry of $\mathrm{ad}_{\mathfrak{g}}(\mathfrak{h})$ on $\mathfrak{m}$
  with respect to $B$. -/
  B_ad_invariant : ∀ (L : h) (X Y : m),
    B ⟨⁅(L : g), (X : g)⁆, ad_mem (L : g) L.2 (X : g) X.2⟩ Y +
      B X ⟨⁅(L : g), (Y : g)⁆, ad_mem (L : g) L.2 (Y : g) Y.2⟩ = 0

namespace ReductiveMetricLie

variable {g : Type*} [LieRing g] [LieAlgebra ℝ g] (R : ReductiveMetricLie g)

/-- The canonical projection $\pi_{\mathfrak{m}} \colon \mathfrak{g} \to_{\mathbb{R}} \mathfrak{m}$
along $\mathfrak{h}$ in $\mathfrak{g} = \mathfrak{h} \oplus \mathfrak{m}$. -/
@[expose] noncomputable def projM : g →ₗ[ℝ] R.m :=
  Submodule.projectionOnto R.m R.h.toSubmodule R.isCompl.symm

theorem projM_def : R.projM = Submodule.projectionOnto R.m R.h.toSubmodule R.isCompl.symm := rfl

/-- The canonical projection $\pi_{\mathfrak{h}} \colon \mathfrak{g} \to_{\mathbb{R}} \mathfrak{h}$
along $\mathfrak{m}$ in $\mathfrak{g} = \mathfrak{h} \oplus \mathfrak{m}$. -/
@[expose] noncomputable def projH : g →ₗ[ℝ] R.h :=
  Submodule.projectionOnto R.h.toSubmodule R.m R.isCompl

theorem projH_def : R.projH = Submodule.projectionOnto R.h.toSubmodule R.m R.isCompl := rfl

/-- Decomposition $Z = \pi_{\mathfrak{h}}(Z) + \pi_{\mathfrak{m}}(Z)$ in $\mathfrak{g}$. -/
@[simp] theorem projH_add_projM (Z : g) : (R.projH Z : g) + (R.projM Z : g) = Z := by
  rw [projH, projM, Submodule.coe_projectionOnto_apply, Submodule.coe_projectionOnto_apply]
  simpa using (Submodule.prodEquivOfIsCompl R.h.toSubmodule R.m R.isCompl).apply_symm_apply Z

/-- The projection $\pi_{\mathfrak{m}}$ restricts to the identity on $\mathfrak{m}$. -/
@[simp] theorem projM_coe (X : R.m) : R.projM (X : g) = X :=
  Submodule.projectionOnto_apply_left R.isCompl.symm X

/-- The projection $\pi_{\mathfrak{m}}$ vanishes on $\mathfrak{h}$. -/
@[simp] theorem projM_of_mem_h {L : g} (hL : L ∈ R.h) : R.projM L = 0 :=
  Submodule.projectionOnto_apply_right R.isCompl.symm ⟨L, hL⟩

/-- The projection $\pi_{\mathfrak{h}}$ restricts to the identity on $\mathfrak{h}$. -/
@[simp] theorem projH_coe (L : R.h) : R.projH (L : g) = L :=
  Submodule.projectionOnto_apply_left R.isCompl L

/-- The projection $\pi_{\mathfrak{h}}$ vanishes on $\mathfrak{m}$. -/
@[simp] theorem projH_of_mem_m {X : g} (hX : X ∈ R.m) : R.projH X = 0 :=
  Submodule.projectionOnto_apply_right R.isCompl ⟨X, hX⟩

/-- For $L \in \mathfrak{h}$ and $X \in \mathfrak{m}$, $[L, X] \in \mathfrak{m}$ so
$\pi_{\mathfrak{m}}([L, X]) = [L, X]$. -/
@[simp] theorem projM_bracket_h_m (L : R.h) (X : R.m) :
    R.projM ⁅(L : g), (X : g)⁆ = ⟨⁅(L : g), (X : g)⁆, R.ad_mem (L : g) L.2 (X : g) X.2⟩ :=
  R.projM_coe ⟨⁅(L : g), (X : g)⁆, R.ad_mem (L : g) L.2 (X : g) X.2⟩

/-- Skew-symmetry of $\mathrm{ad}(L)$ on $\mathfrak{m}$ written with `projM`. -/
theorem B_projM_bracket_h_self (L : R.h) (X : R.m) :
    R.B (R.projM ⁅(L : g), (X : g)⁆) X = 0 := by
  rw [projM_bracket_h_m]
  have h := R.B_ad_invariant L X X
  have hsym := R.B_symm.eq X ⟨⁅(L : g), (X : g)⁆, R.ad_mem (L : g) L.2 (X : g) X.2⟩
  linarith

/-- **Geodesic Lemma condition**: for every $T \in \mathfrak{m}$, there exist $A \in \mathfrak{h}$
and $k \in \mathbb{R}$ such that $\langle [T + A, T']_{\mathfrak{m}}, T \rangle =
k \langle T, T' \rangle$ for all $T' \in \mathfrak{m}$. -/
@[expose] def IsGeodesicOrbit : Prop :=
  ∀ T : R.m, ∃ (A : R.h) (k : ℝ), ∀ T' : R.m,
    R.B (R.projM ⁅(T : g) + (A : g), (T' : g)⁆) T = k * R.B T T'

theorem isGeodesicOrbit_def :
    R.IsGeodesicOrbit = ∀ T : R.m, ∃ (A : R.h) (k : ℝ), ∀ T' : R.m,
      R.B (R.projM ⁅(T : g) + (A : g), (T' : g)⁆) T = k * R.B T T' := rfl

@[simp, grind =]
theorem isGeodesicOrbit_iff :
    R.IsGeodesicOrbit ↔ ∀ T : R.m, ∃ (A : R.h) (k : ℝ), ∀ T' : R.m,
      R.B (R.projM ⁅(T : g) + (A : g), (T' : g)⁆) T = k * R.B T T' := Iff.rfl

/-- Substituting $T' = T$ in the geodesic-orbit equation yields $k(T) \langle T, T \rangle = 0$,
so $k(T) = 0$ whenever $T$ is non-null. -/
theorem geodesicOrbit_param_mul_self_eq_zero {T : R.m} {A : R.h} {k : ℝ}
    (hgo : ∀ T' : R.m, R.B (R.projM ⁅(T : g) + (A : g), (T' : g)⁆) T = k * R.B T T') :
    k * R.B T T = 0 := by
  have h1 := hgo T
  have hbr : ⁅(T : g) + (A : g), (T : g)⁆ = ⁅(A : g), (T : g)⁆ := by
    rw [add_lie, lie_self, zero_add]
  rw [hbr, R.B_projM_bracket_h_self A T] at h1
  exact h1.symm

/-- For a non-null vector $T$ ($\langle T, T \rangle \ne 0$), any geodesic-orbit parameter
$k(T)$ vanishes. -/
theorem geodesicOrbit_param_eq_zero_of_nonnull {T : R.m} {A : R.h} {k : ℝ}
    (hgo : ∀ T' : R.m, R.B (R.projM ⁅(T : g) + (A : g), (T' : g)⁆) T = k * R.B T T')
    (hT : R.B T T ≠ 0) : k = 0 :=
  (mul_eq_zero.mp (R.geodesicOrbit_param_mul_self_eq_zero hgo)).resolve_right hT

/-- When $B$ is positive definite (Riemannian signature), every $T \in \mathfrak{m}$ admits
$A(T) \in \mathfrak{h}$ satisfying the geodesic-orbit equation with $k(T) = 0$. -/
theorem exists_geodesicGraph_zero_param_of_posDef (hpos : R.B.toQuadraticMap.PosDef)
    (hgo : R.IsGeodesicOrbit) (T : R.m) :
    ∃ A : R.h, ∀ T' : R.m, R.B (R.projM ⁅(T : g) + (A : g), (T' : g)⁆) T = 0 := by
  by_cases hT : T = 0
  · subst hT
    refine ⟨0, fun T' ↦ ?_⟩
    simp
  · obtain ⟨A, k, hA⟩ := hgo T
    have hk : k = 0 := R.geodesicOrbit_param_eq_zero_of_nonnull hA (by
      have hq : R.B.toQuadraticMap T ≠ 0 := (hpos T hT).ne'
      simpa [LinearMap.BilinMap.toQuadraticMap_apply] using hq)
    exact ⟨A, fun T' ↦ by rw [hA T', hk, zero_mul]⟩

/-- A linear $\mathrm{ad}_{\mathfrak{g}}(\mathfrak{h})$-equivariant **geodesic graph**
$A \colon \mathfrak{m} \to_{\mathbb{R}} \mathfrak{h}$. -/
@[expose] def IsLinearEquivariantGeodesicGraph (A : R.m →ₗ[ℝ] R.h) : Prop :=
  (∀ (L : R.h) (X : R.m),
    A ⟨⁅(L : g), (X : g)⁆, R.ad_mem (L : g) L.2 (X : g) X.2⟩ =
      ⟨⁅(L : g), (A X : g)⁆, R.h.lie_mem L.2 (A X).2⟩) ∧
  ∀ T : R.m, ∃ k : ℝ, ∀ T' : R.m,
    R.B (R.projM ⁅(T : g) + (A T : g), (T' : g)⁆) T = k * R.B T T'

theorem isLinearEquivariantGeodesicGraph_def (A : R.m →ₗ[ℝ] R.h) :
    R.IsLinearEquivariantGeodesicGraph A =
      ((∀ (L : R.h) (X : R.m),
        A ⟨⁅(L : g), (X : g)⁆, R.ad_mem (L : g) L.2 (X : g) X.2⟩ =
          ⟨⁅(L : g), (A X : g)⁆, R.h.lie_mem L.2 (A X).2⟩) ∧
      ∀ T : R.m, ∃ k : ℝ, ∀ T' : R.m,
        R.B (R.projM ⁅(T : g) + (A T : g), (T' : g)⁆) T = k * R.B T T') := rfl

@[simp, grind =]
theorem isLinearEquivariantGeodesicGraph_iff {A : R.m →ₗ[ℝ] R.h} :
    R.IsLinearEquivariantGeodesicGraph A ↔
      (∀ (L : R.h) (X : R.m),
        A ⟨⁅(L : g), (X : g)⁆, R.ad_mem (L : g) L.2 (X : g) X.2⟩ =
          ⟨⁅(L : g), (A X : g)⁆, R.h.lie_mem L.2 (A X).2⟩) ∧
      ∀ T : R.m, ∃ k : ℝ, ∀ T' : R.m,
        R.B (R.projM ⁅(T : g) + (A T : g), (T' : g)⁆) T = k * R.B T T' := Iff.rfl

/-- Canonical linear equivalence $\mathfrak{m}' \simeq_{\mathbb{R}} \mathfrak{m}$ between any
complementary subspace $\mathfrak{m}'$ to $\mathfrak{h}$ and $\mathfrak{m}$, given by projecting
along $\mathfrak{h}$. -/
@[expose] noncomputable def complementEquiv (m' : Submodule ℝ g)
    (hcompl' : IsCompl R.h.toSubmodule m') : m' ≃ₗ[ℝ] R.m :=
  LinearEquiv.ofBijective (R.projM.comp m'.subtype)
    ⟨fun x y hxy ↦ by
        have hdiff : ((x : g) - (y : g)) ∈ R.h := by
          have h0 : R.projM ((x : g) - (y : g)) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
          have hsum := R.projH_add_projM ((x : g) - (y : g))
          rw [h0, Submodule.coe_zero, add_zero] at hsum
          rw [← hsum]; exact (R.projH ((x : g) - (y : g))).2
        have hm' : ((x : g) - (y : g)) ∈ m' := m'.sub_mem x.2 y.2
        have hzero : ((x : g) - (y : g)) = 0 :=
          (Submodule.disjoint_def.mp hcompl'.disjoint) _ hdiff hm'
        exact Subtype.ext (sub_eq_zero.mp hzero),
      fun y ↦ by
        let p := (Submodule.prodEquivOfIsCompl R.h.toSubmodule m' hcompl').symm (y : g)
        have hp : (p.1 : g) + (p.2 : g) = (y : g) :=
          (Submodule.prodEquivOfIsCompl R.h.toSubmodule m' hcompl').apply_symm_apply (y : g)
        refine ⟨p.2, ?_⟩
        change R.projM (p.2 : g) = y
        have h1 : R.projM ((p.1 : g) + (p.2 : g)) = R.projM (y : g) := congrArg R.projM hp
        rw [map_add, R.projM_of_mem_h p.1.2, zero_add, R.projM_coe] at h1
        exact h1⟩

@[simp] theorem complementEquiv_apply (m' : Submodule ℝ g) (hcompl' : IsCompl R.h.toSubmodule m')
    (x : m') : R.complementEquiv m' hcompl' x = R.projM (x : g) := rfl

theorem complementEquiv_symm_sub_mem_h (m' : Submodule ℝ g) (hcompl' : IsCompl R.h.toSubmodule m')
    (y : R.m) : (((R.complementEquiv m' hcompl').symm y : m') : g) - (y : g) ∈ R.h := by
  have hy : R.projM (((R.complementEquiv m' hcompl').symm y : m') : g) = y :=
    (R.complementEquiv m' hcompl').apply_symm_apply y
  have hsum := R.projH_add_projM ((((R.complementEquiv m' hcompl').symm y : m') : g) - (y : g))
  have h0 : R.projM ((((R.complementEquiv m' hcompl').symm y : m') : g) - (y : g)) = 0 := by
    rw [map_sub, hy, R.projM_coe, sub_self]
  rw [h0, Submodule.coe_zero, add_zero] at hsum
  rw [← hsum]
  exact (R.projH _).2

/-- The bilinear form on an alternative reductive complement $\mathfrak{m}'$ induced from $B$ on
$\mathfrak{m}$ via the canonical identification $\mathfrak{m}' \simeq \mathfrak{g}/\mathfrak{h}
\simeq \mathfrak{m}$. -/
@[expose] noncomputable def inducedForm (m' : Submodule ℝ g)
    (hcompl' : IsCompl R.h.toSubmodule m') : LinearMap.BilinForm ℝ m' :=
  R.B.compl₁₂ (R.complementEquiv m' hcompl').toLinearMap
    (R.complementEquiv m' hcompl').toLinearMap

@[simp] theorem inducedForm_apply (m' : Submodule ℝ g) (hcompl' : IsCompl R.h.toSubmodule m')
    (x y : m') :
    R.inducedForm m' hcompl' x y = R.B (R.projM (x : g)) (R.projM (y : g)) := rfl

/-- **$G$-natural reductivity**: there exists an
$\mathrm{ad}_{\mathfrak{g}}(\mathfrak{h})$-invariant complementary subspace $\mathfrak{m}'$ to
$\mathfrak{h}$ such that the induced metric $B'$ on $\mathfrak{m}'$ satisfies
$B'([T', T]_{\mathfrak{m}'}, T) = 0$ for all $T, T' \in \mathfrak{m}'$. -/
@[expose] def IsNaturallyReductive : Prop :=
  ∃ (m' : Submodule ℝ g) (hcompl' : IsCompl R.h.toSubmodule m'),
    (∀ L ∈ R.h, ∀ X ∈ m', ⁅L, X⁆ ∈ m') ∧
    ∀ T T' : m',
      R.inducedForm m' hcompl'
        (Submodule.projectionOnto m' R.h.toSubmodule hcompl'.symm ⁅(T' : g), (T : g)⁆) T = 0

theorem isNaturallyReductive_def :
    R.IsNaturallyReductive =
      ∃ (m' : Submodule ℝ g) (hcompl' : IsCompl R.h.toSubmodule m'),
        (∀ L ∈ R.h, ∀ X ∈ m', ⁅L, X⁆ ∈ m') ∧
        ∀ T T' : m',
          R.inducedForm m' hcompl'
            (Submodule.projectionOnto m' R.h.toSubmodule hcompl'.symm ⁅(T' : g), (T : g)⁆) T = 0 :=
  rfl

@[simp, grind =]
theorem isNaturallyReductive_iff :
    R.IsNaturallyReductive ↔
      ∃ (m' : Submodule ℝ g) (hcompl' : IsCompl R.h.toSubmodule m'),
        (∀ L ∈ R.h, ∀ X ∈ m', ⁅L, X⁆ ∈ m') ∧
        ∀ T T' : m',
          R.inducedForm m' hcompl'
            (Submodule.projectionOnto m' R.h.toSubmodule hcompl'.symm ⁅(T' : g), (T : g)⁆) T = 0 :=
  Iff.rfl

end ReductiveMetricLie

end ReductiveLie

end LieAlgebra

/-! ### 2. Geometric Reductive Homogeneous Spaces -/

namespace PseudoRiemannian

section GeometricReductive

open Bundle CovariantDerivative FiberBundle Function Manifold Set Topology
open scoped ContDiff Manifold Topology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private noncomputable local instance instCompleteSpaceOfFiniteDimensional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

/-- A **reductive pseudo-Riemannian homogeneous space** $(M = G/H, ds^2)$ with reductive
decomposition $\mathfrak{g} = \mathfrak{h} \oplus \mathfrak{m}$ at a basepoint $p_0 \in M$: a
connected smooth real Lie group $G$ acting smoothly, transitively, and by isometries on $(M, ds^2)$,
whose orbit map $x \mapsto x \cdot p_0$ identifies $\mathfrak{m}$ linearly with $T_{p_0} M$ with
kernel $\mathfrak{h}$ (the Lie subalgebra of the stabilizer $H = G_{p_0}$), inducing an
$\mathrm{ad}_{\mathfrak{g}}(\mathfrak{h})$-invariant metric $B$ on $\mathfrak{m}$. -/
structure HomogeneousReductiveSpace
    (EG : Type*) [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    (G : Type*) [TopologicalSpace G] [ChartedSpace EG G] [Group G]
    [LieGroup 𝓘(ℝ, EG) ∞ G] [T2Space G] [ConnectedSpace G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MulAction G M] [ContMDiffSMul 𝓘(ℝ, EG) I ∞ G M]
    (ds2 : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) where
  /-- Basepoint $p_0 \in M$ representing the identity coset $1 H$. -/
  basepoint : M
  /-- Transitivity of the $G$-action on $M$. -/
  isPretransitive : MulAction.IsPretransitive G M
  /-- Every element of $G$ acts by a pseudo-Riemannian isometry of $(M, ds^2)$. -/
  isometry_action : ∀ (a : G) (x : M) (u v : TangentSpace I x),
    ds2 (a • x) (mfderiv I I (fun y : M ↦ a • y) x u) (mfderiv I I (fun y : M ↦ a • y) x v) =
      ds2 x u v
  /-- The isotropy Lie subalgebra $\mathfrak{h} \le \mathfrak{g} = \mathrm{Lie}(G)$. -/
  h : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)
  /-- One-parameter subgroups generated by $\mathfrak{h}$ stabilize $p_0$. -/
  exp_h_mem_stabilizer : ∀ L ∈ h, ∀ t : ℝ,
    mulInvariantExp (I := 𝓘(ℝ, EG)) (G := G) (t • L) ∈ MulAction.stabilizer G basepoint
  /-- The reductive complement $\mathfrak{m} \le \mathfrak{g}$. -/
  m : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)
  /-- Reductive splitting $\mathfrak{g} = \mathfrak{h} \oplus \mathfrak{m}$. -/
  isCompl : IsCompl h.toSubmodule m
  /-- Stability $\mathrm{ad}_{\mathfrak{g}}(\mathfrak{h})(\mathfrak{m}) \subseteq
  \mathfrak{m}$. -/
  ad_mem : ∀ L ∈ h, ∀ X ∈ m, ⁅L, X⁆ ∈ m
  /-- The orbit map differential $d(\pi_{p_0})_1 \colon \mathfrak{g} \to T_{p_0} M$ has kernel
  $\mathfrak{h}$ and restricts to an isomorphism $\mathfrak{m} \simeq_{\mathbb{R}} T_{p_0} M$. -/
  orbitDerivEquiv : m ≃ₗ[ℝ] TangentSpace I basepoint
  /-- Compatibility of `orbitDerivEquiv` with `mfderiv` of the orbit map $x \mapsto x \cdot p_0$. -/
  orbitDerivEquiv_apply : ∀ X : m,
    (orbitDerivEquiv X : TangentSpace I basepoint) =
      mfderiv 𝓘(ℝ, EG) I (fun x : G ↦ x • basepoint) (1 : G) (X : GroupLieAlgebra 𝓘(ℝ, EG) G)
  /-- $\mathrm{ad}_{\mathfrak{g}}(\mathfrak{h})$-invariance of the pulled-back metric on
  $\mathfrak{m}$. -/
  B_ad_invariant : ∀ (L : h) (X Y : m),
    ds2 basepoint (orbitDerivEquiv ⟨⁅(L : GroupLieAlgebra 𝓘(ℝ, EG) G),
      (X : GroupLieAlgebra 𝓘(ℝ, EG) G)⁆, ad_mem (L : GroupLieAlgebra 𝓘(ℝ, EG) G) L.2
        (X : GroupLieAlgebra 𝓘(ℝ, EG) G) X.2⟩) (orbitDerivEquiv Y) +
      ds2 basepoint (orbitDerivEquiv X) (orbitDerivEquiv ⟨⁅(L : GroupLieAlgebra 𝓘(ℝ, EG) G),
        (Y : GroupLieAlgebra 𝓘(ℝ, EG) G)⁆, ad_mem (L : GroupLieAlgebra 𝓘(ℝ, EG) G) L.2
          (Y : GroupLieAlgebra 𝓘(ℝ, EG) G) Y.2⟩) = 0

namespace HomogeneousReductiveSpace

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {G : Type*} [TopologicalSpace G] [ChartedSpace EG G] [Group G]
  [LieGroup 𝓘(ℝ, EG) ∞ G] [T2Space G] [ConnectedSpace G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MulAction G M] [ContMDiffSMul 𝓘(ℝ, EG) I ∞ G M]
  {ds2 : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
  (S : HomogeneousReductiveSpace EG G ds2)

/-- The reductive metric Lie decomposition $\mathfrak{g} = \mathfrak{h} \oplus \mathfrak{m}$
associated to $(M = G/H, ds^2)$ at $p_0$. -/
@[expose] noncomputable def toReductiveMetricLie :
    LieAlgebra.ReductiveMetricLie (GroupLieAlgebra 𝓘(ℝ, EG) G) where
  h := S.h
  m := S.m
  isCompl := S.isCompl
  ad_mem := S.ad_mem
  B := (ds2 S.basepoint).toBilinForm.compl₁₂ S.orbitDerivEquiv.toLinearMap
    S.orbitDerivEquiv.toLinearMap
  B_symm := ⟨fun X Y ↦ ds2.apply_comm S.basepoint (S.orbitDerivEquiv X) (S.orbitDerivEquiv Y)⟩
  B_nondegenerate := by
    rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot]
    ext X
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    refine ⟨fun hX ↦ S.orbitDerivEquiv.injective ?_, fun hX ↦ by simp [hX]⟩
    rw [map_zero]
    refine (ds2.nondegenerate S.basepoint).1 _ fun v ↦ ?_
    obtain ⟨Y, rfl⟩ := S.orbitDerivEquiv.surjective v
    exact LinearMap.congr_fun hX Y
  B_ad_invariant := S.B_ad_invariant

@[simp] theorem toReductiveMetricLie_h : S.toReductiveMetricLie.h = S.h := rfl

@[simp] theorem toReductiveMetricLie_m : S.toReductiveMetricLie.m = S.m := rfl

theorem toReductiveMetricLie_B_apply (X Y : S.m) :
    S.toReductiveMetricLie.B X Y =
      ds2 S.basepoint (S.orbitDerivEquiv X) (S.orbitDerivEquiv Y) := rfl

/-- **Geometric $G$-geodesic orbit property**: for every initial tangent vector $v_0 \in T_{p_0} M$
(equivalently every $T \in \mathfrak{m}$), there exist $A \in \mathfrak{h}$ and a reparametrization
$f \colon \mathbb{R} \to \mathbb{R}$ with $f(0) = 0$ and $f'(0) = 1$ on an open interval
$I_0 \ni 0$ such that the $1$-parameter subgroup orbit $s \mapsto \exp(f(s)(T + A)) \cdot p_0$ is
$C^2$ on $I_0$ and has vanishing Levi-Civita covariant acceleration on $I_0$ (a pseudo-Riemannian
geodesic of $(M, ds^2)$ on $I_0$). -/
@[expose] def IsGeometricGO : Prop :=
  ∀ T : S.m, ∃ (A : S.h) (I₀ : Set ℝ) (f : ℝ → ℝ),
    IsOpen I₀ ∧ (0 : ℝ) ∈ I₀ ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
    let γ : ℝ → M := fun s : ℝ ↦ mulInvariantExp (I := 𝓘(ℝ, EG)) (G := G)
      (f s • ((T : GroupLieAlgebra 𝓘(ℝ, EG) G) + (A : GroupLieAlgebra 𝓘(ℝ, EG) G))) •
      S.basepoint
    ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ I₀ ∧
    ∀ r ∈ I₀, accelerationWithin ds2.leviCivitaConnection γ I₀ r = 0

theorem isGeometricGO_def :
    S.IsGeometricGO =
      ∀ T : S.m, ∃ (A : S.h) (I₀ : Set ℝ) (f : ℝ → ℝ),
        IsOpen I₀ ∧ (0 : ℝ) ∈ I₀ ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
        let γ : ℝ → M := fun s : ℝ ↦ mulInvariantExp (I := 𝓘(ℝ, EG)) (G := G)
          (f s • ((T : GroupLieAlgebra 𝓘(ℝ, EG) G) + (A : GroupLieAlgebra 𝓘(ℝ, EG) G))) •
          S.basepoint
        ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ I₀ ∧
        ∀ r ∈ I₀, accelerationWithin ds2.leviCivitaConnection γ I₀ r = 0 := rfl

@[simp, grind =]
theorem isGeometricGO_iff :
    S.IsGeometricGO ↔
      ∀ T : S.m, ∃ (A : S.h) (I₀ : Set ℝ) (f : ℝ → ℝ),
        IsOpen I₀ ∧ (0 : ℝ) ∈ I₀ ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
        let γ : ℝ → M := fun s : ℝ ↦ mulInvariantExp (I := 𝓘(ℝ, EG)) (G := G)
          (f s • ((T : GroupLieAlgebra 𝓘(ℝ, EG) G) + (A : GroupLieAlgebra 𝓘(ℝ, EG) G))) •
          S.basepoint
        ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ I₀ ∧
        ∀ r ∈ I₀, accelerationWithin ds2.leviCivitaConnection γ I₀ r = 0 := Iff.rfl

end HomogeneousReductiveSpace

end GeometricReductive

end PseudoRiemannian

/-! ### 3. Signature Predicates, Two-Step Nilpotency, and Lorentz Double Extensions -/

namespace LinearMap.BilinForm

section Signatures

/-- A bilinear form $B$ on a vector space $V$ over an ordered field $K$ is **definite** if it
is symmetric, nondegenerate, and either $B$ or $-B$ is positive definite. -/
@[expose] def IsDefiniteForm {K V : Type*} [Field K] [LinearOrder K]
    [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) : Prop :=
  B.IsSymm ∧ B.Nondegenerate ∧ (B.toQuadraticMap.PosDef ∨ (-B.toQuadraticMap).PosDef)

theorem isDefiniteForm_def {K V : Type*} [Field K] [LinearOrder K]
    [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) :
    B.IsDefiniteForm =
      (B.IsSymm ∧ B.Nondegenerate ∧ (B.toQuadraticMap.PosDef ∨ (-B.toQuadraticMap).PosDef)) := rfl

@[simp, grind =]
theorem isDefiniteForm_iff {K V : Type*} [Field K] [LinearOrder K]
    [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V} :
    B.IsDefiniteForm ↔
      B.IsSymm ∧ B.Nondegenerate ∧ (B.toQuadraticMap.PosDef ∨ (-B.toQuadraticMap).PosDef) := Iff.rfl

theorem IsDefiniteForm.symm {K V : Type*} [Field K] [LinearOrder K]
    [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V} (h : B.IsDefiniteForm) :
    B.IsSymm := h.1

theorem IsDefiniteForm.nondegenerate {K V : Type*} [Field K] [LinearOrder K]
    [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}
    (h : B.IsDefiniteForm) : B.Nondegenerate := h.2.1

theorem IsDefiniteForm.neg {K V : Type*} [Field K] [LinearOrder K]
    [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V} (h : B.IsDefiniteForm) :
    (-B).IsDefiniteForm := by
  refine ⟨⟨fun x y ↦ by simp [h.1.eq x y]⟩, ?_, ?_⟩
  · refine ⟨fun x hx ↦ h.2.1.1 x fun y ↦ ?_, fun x hx ↦ h.2.1.2 x fun y ↦ ?_⟩
    · simpa using hx y
    · simpa using hx y
  · rw [LinearMap.BilinMap.toQuadraticMap_neg, neg_neg]
    exact h.2.2.symm

/-- A bilinear form $B$ on a vector space $V$ over an ordered field $K$ has **Lorentz signature**
$(\dim V - 1, 1)$ if it is symmetric, nondegenerate, and its quadratic form has negative index of
inertia `sigNeg = 1` and positive index of inertia `sigPos` with `sigPos + 1 = finrank K V`. -/
@[expose] def IsLorentzSignature {K V : Type*} [Field K] [LinearOrder K]
    [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) : Prop :=
  B.IsSymm ∧ B.Nondegenerate ∧
    _root_.sigNeg B.toQuadraticMap = 1 ∧
    _root_.sigPos B.toQuadraticMap + 1 = Module.finrank K V

theorem isLorentzSignature_def {K V : Type*} [Field K] [LinearOrder K]
    [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) :
    B.IsLorentzSignature =
      (B.IsSymm ∧ B.Nondegenerate ∧
        _root_.sigNeg B.toQuadraticMap = 1 ∧
        _root_.sigPos B.toQuadraticMap + 1 = Module.finrank K V) := rfl

@[simp, grind =]
theorem isLorentzSignature_iff {K V : Type*} [Field K] [LinearOrder K]
    [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V} :
    B.IsLorentzSignature ↔
      B.IsSymm ∧ B.Nondegenerate ∧
        _root_.sigNeg B.toQuadraticMap = 1 ∧
        _root_.sigPos B.toQuadraticMap + 1 = Module.finrank K V := Iff.rfl

theorem IsLorentzSignature.symm {K V : Type*} [Field K] [LinearOrder K]
    [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V} (h : B.IsLorentzSignature) :
    B.IsSymm := h.1

theorem IsLorentzSignature.nondegenerate {K V : Type*} [Field K] [LinearOrder K]
    [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}
    (h : B.IsLorentzSignature) : B.Nondegenerate := h.2.1

end Signatures

end LinearMap.BilinForm

namespace LieAlgebra

section NilpotentAndDoubleExtension

/-- A Lie algebra $\mathfrak{n}$ over a commutative ring $R$ is **abelian or $2$-step
nilpotent** if its lower central series terminates at step $2$:
$\gamma_2(\mathfrak{n}) = [\mathfrak{n}, [\mathfrak{n}, \mathfrak{n}]] = 0$. -/
@[expose] def IsTwoStepOrAbelian (R : Type*) (n : Type*) [CommRing R] [LieRing n] [LieAlgebra R n] :
    Prop :=
  LieModule.lowerCentralSeries R n n 2 = ⊥

theorem isTwoStepOrAbelian_def (R : Type*) (n : Type*) [CommRing R] [LieRing n] [LieAlgebra R n] :
    IsTwoStepOrAbelian R n = (LieModule.lowerCentralSeries R n n 2 = ⊥) := rfl

@[simp, grind =]
theorem isTwoStepOrAbelian_iff {R : Type*} {n : Type*} [CommRing R] [LieRing n] [LieAlgebra R n] :
    IsTwoStepOrAbelian R n ↔ LieModule.lowerCentralSeries R n n 2 = ⊥ := Iff.rfl

/-- Elementwise characterization of `IsTwoStepOrAbelian`: $[x, [y, z]] = 0$ for all
$x, y, z \in \mathfrak{n}$. -/
theorem isTwoStepOrAbelian_iff_bracket_eq_zero {R : Type*} {n : Type*} [CommRing R]
    [LieRing n] [LieAlgebra R n] :
    IsTwoStepOrAbelian R n ↔ ∀ x y z : n, ⁅x, ⁅y, z⁆⁆ = 0 := by
  rw [isTwoStepOrAbelian_iff, LieModule.lowerCentralSeries_succ,
    LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
  refine ⟨fun h x y z ↦ ?_, fun h ↦ ?_⟩
  · have hyz : ⁅y, z⁆ ∈ (⁅(⊤ : LieIdeal R n), (⊤ : LieSubmodule R n n)⁆ : LieSubmodule R n n) :=
      LieSubmodule.lie_mem_lie trivial trivial
    have hxyz : ⁅x, ⁅y, z⁆⁆ ∈
        (⁅(⊤ : LieIdeal R n), ⁅(⊤ : LieIdeal R n), (⊤ : LieSubmodule R n n)⁆⁆ :
          LieSubmodule R n n) :=
      LieSubmodule.lie_mem_lie trivial hyz
    rw [h, LieSubmodule.mem_bot] at hxyz
    exact hxyz
  · rw [eq_bot_iff, LieSubmodule.lie_le_iff]
    intro x _ w hw
    have hle : (⁅(⊤ : LieIdeal R n), (⊤ : LieSubmodule R n n)⁆ : LieSubmodule R n n) ≤
        LieModule.maxTrivSubmodule R n n := by
      rw [LieSubmodule.lie_le_iff]
      intro y _ z _
      rw [LieModule.mem_maxTrivSubmodule]
      intro u
      exact h u y z
    rw [LieSubmodule.mem_bot]
    exact (LieModule.mem_maxTrivSubmodule R n n w).mp (hle hw) x

/-- Every Lie-abelian Lie algebra is `IsTwoStepOrAbelian`. -/
theorem isTwoStepOrAbelian_of_isLieAbelian {R : Type*} {n : Type*} [CommRing R]
    [LieRing n] [LieAlgebra R n] [IsLieAbelian n] : IsTwoStepOrAbelian R n :=
  isTwoStepOrAbelian_iff_bracket_eq_zero.mpr fun _ y z ↦ by
    have h : ⁅y, z⁆ = 0 := LieModule.IsTrivial.trivial y z
    rw [h, lie_zero]

/-- A **reductive nilmanifold decomposition** $\mathfrak{g} = \mathfrak{h} \oplus \mathfrak{n}$
corresponding to $G = N \rtimes H$ with $N$ nilpotent: a `ReductiveMetricLie g` whose reductive
complement $\mathfrak{m}$ is the underlying submodule of a nilpotent Lie ideal
$\mathfrak{n} \trianglelefteq \mathfrak{g}$. -/
structure ReductiveNilmanifoldLie (g : Type*) [LieRing g] [LieAlgebra ℝ g]
    extends ReductiveMetricLie g where
  /-- The nilpotent Lie ideal $\mathfrak{n} \trianglelefteq \mathfrak{g}$. -/
  n : LieIdeal ℝ g
  /-- Identification of the reductive complement $\mathfrak{m}$ with $\mathfrak{n}$. -/
  m_eq_n : m = n.toSubmodule
  /-- Nilpotency of $\mathfrak{n}$. -/
  n_nilpotent : LieRing.IsNilpotent n

/-- **Lorentz double extension**: a real Lie algebra $\mathfrak{n}$ with symmetric bilinear form
$B$ is a Lorentz double extension of a positive-definite metric Lie algebra $(\mathfrak{m}_0, B_0)$
if there exist nonzero isotropic vectors $e, f \in \mathfrak{n}$, an ideal
$\mathfrak{m}_1 \trianglelefteq \mathfrak{n}$ with $e \in \mathfrak{z}(\mathfrak{m}_1)$ and
$\mathfrak{m}_1 = \mathbb{R} e \oplus \mathfrak{m}_0$ (lifting the Lie bracket $[\cdot, \cdot]_0$
of $\mathfrak{m}_0$ modulo $\mathbb{R} e$), and $\mathfrak{n} = \mathbb{R} f \oplus
\mathfrak{m}_1$, such that $B|_{\mathfrak{m}_0} = B_0$, $\langle e, \mathfrak{m}_0 \rangle =
\langle f, \mathfrak{m}_0 \rangle = 0$, $\langle e, e \rangle = \langle f, f \rangle = 0$, and
$\langle e, f \rangle = 1$. -/
@[expose] def IsLorentzDoubleExtension (n : Type*) [LieRing n] [LieAlgebra ℝ n]
    (B : LinearMap.BilinForm ℝ n) : Prop :=
  B.IsSymm ∧
  ∃ (e f : n) (m₁ : LieSubalgebra ℝ n) (m₀ : Submodule ℝ n)
    (_ : LieRing m₀) (_ : LieAlgebra ℝ m₀) (B₀ : LinearMap.BilinForm ℝ m₀),
    e ≠ 0 ∧ f ≠ 0 ∧
    (∃ he : e ∈ m₁, ∀ x : m₁, ⁅(⟨e, he⟩ : m₁), x⁆ = 0) ∧
    (∀ x ∈ m₁, ⁅f, x⁆ ∈ m₁) ∧
    IsCompl (Submodule.span ℝ ({f} : Set n)) m₁.toSubmodule ∧
    Disjoint (Submodule.span ℝ ({e} : Set n)) m₀ ∧
    Submodule.span ℝ ({e} : Set n) ⊔ m₀ = m₁.toSubmodule ∧
    (∀ (X Y : m₀), ⁅(X : n), (Y : n)⁆ - (⁅X, Y⁆ : m₀).1 ∈ Submodule.span ℝ ({e} : Set n)) ∧
    B₀.IsSymm ∧ B₀.toQuadraticMap.PosDef ∧
    (∀ X Y : m₀, B (X : n) (Y : n) = B₀ X Y) ∧
    (∀ X ∈ m₀, B e X = 0 ∧ B f X = 0) ∧
    B e e = 0 ∧ B f f = 0 ∧ B e f = 1

theorem isLorentzDoubleExtension_def (n : Type*) [LieRing n] [LieAlgebra ℝ n]
    (B : LinearMap.BilinForm ℝ n) :
    IsLorentzDoubleExtension n B =
      (B.IsSymm ∧
      ∃ (e f : n) (m₁ : LieSubalgebra ℝ n) (m₀ : Submodule ℝ n)
        (_ : LieRing m₀) (_ : LieAlgebra ℝ m₀) (B₀ : LinearMap.BilinForm ℝ m₀),
        e ≠ 0 ∧ f ≠ 0 ∧
        (∃ he : e ∈ m₁, ∀ x : m₁, ⁅(⟨e, he⟩ : m₁), x⁆ = 0) ∧
        (∀ x ∈ m₁, ⁅f, x⁆ ∈ m₁) ∧
        IsCompl (Submodule.span ℝ ({f} : Set n)) m₁.toSubmodule ∧
        Disjoint (Submodule.span ℝ ({e} : Set n)) m₀ ∧
        Submodule.span ℝ ({e} : Set n) ⊔ m₀ = m₁.toSubmodule ∧
        (∀ (X Y : m₀),
          ⁅(X : n), (Y : n)⁆ - (⁅X, Y⁆ : m₀).1 ∈ Submodule.span ℝ ({e} : Set n)) ∧
        B₀.IsSymm ∧ B₀.toQuadraticMap.PosDef ∧
        (∀ X Y : m₀, B (X : n) (Y : n) = B₀ X Y) ∧
        (∀ X ∈ m₀, B e X = 0 ∧ B f X = 0) ∧
        B e e = 0 ∧ B f f = 0 ∧ B e f = 1) := rfl

@[simp, grind =]
theorem isLorentzDoubleExtension_iff {n : Type*} [LieRing n] [LieAlgebra ℝ n]
    {B : LinearMap.BilinForm ℝ n} :
    IsLorentzDoubleExtension n B ↔
      B.IsSymm ∧
      ∃ (e f : n) (m₁ : LieSubalgebra ℝ n) (m₀ : Submodule ℝ n)
        (_ : LieRing m₀) (_ : LieAlgebra ℝ m₀) (B₀ : LinearMap.BilinForm ℝ m₀),
        e ≠ 0 ∧ f ≠ 0 ∧
        (∃ he : e ∈ m₁, ∀ x : m₁, ⁅(⟨e, he⟩ : m₁), x⁆ = 0) ∧
        (∀ x ∈ m₁, ⁅f, x⁆ ∈ m₁) ∧
        IsCompl (Submodule.span ℝ ({f} : Set n)) m₁.toSubmodule ∧
        Disjoint (Submodule.span ℝ ({e} : Set n)) m₀ ∧
        Submodule.span ℝ ({e} : Set n) ⊔ m₀ = m₁.toSubmodule ∧
        (∀ (X Y : m₀),
          ⁅(X : n), (Y : n)⁆ - (⁅X, Y⁆ : m₀).1 ∈ Submodule.span ℝ ({e} : Set n)) ∧
        B₀.IsSymm ∧ B₀.toQuadraticMap.PosDef ∧
        (∀ X Y : m₀, B (X : n) (Y : n) = B₀ X Y) ∧
        (∀ X ∈ m₀, B e X = 0 ∧ B f X = 0) ∧
        B e e = 0 ∧ B f f = 0 ∧ B e f = 1 := Iff.rfl

end NilpotentAndDoubleExtension

/-! ### 4. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

private noncomputable def stdDotBilin (r : ℕ) : LinearMap.BilinForm ℝ (Fin r → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y ↦ x ⬝ᵥ y)
    (fun _ _ _ ↦ add_dotProduct _ _ _)
    (fun _ _ _ ↦ smul_dotProduct _ _ _)
    (fun _ _ _ ↦ dotProduct_add _ _ _)
    (fun _ _ _ ↦ dotProduct_smul _ _ _)

/-- Standard Euclidean dot form on `Fin 2 → ℝ` is definite, separating `IsDefiniteForm` from
the zero form. -/
theorem exists_isDefiniteForm_and_not_zero :
    ∃ (B₁ B₂ : LinearMap.BilinForm ℝ (Fin 2 → ℝ)),
      B₁.IsDefiniteForm ∧ ¬ B₂.IsDefiniteForm := by
  let B₁ : LinearMap.BilinForm ℝ (Fin 2 → ℝ) := stdDotBilin 2
  refine ⟨B₁, 0, ?_, ?_⟩
  · have hsym : B₁.IsSymm := ⟨fun x y ↦ dotProduct_comm x y⟩
    have hpos : B₁.toQuadraticMap.PosDef := by
      intro x hx
      change 0 < x ⬝ᵥ x
      exact lt_of_le_of_ne (Matrix.dotProduct_self_nonneg x)
        (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
    have hnd : B₁.Nondegenerate := by
      have hsep : B₁.SeparatingLeft := fun x hx ↦ by
        by_contra hx0
        have hxx := hx x
        have hp := hpos x hx0
        simp only [LinearMap.BilinMap.toQuadraticMap_apply] at hp
        linarith
      exact ⟨hsep, fun x hx ↦ hsep x fun y ↦ by rw [hsym.eq]; exact hx y⟩
    exact ⟨hsym, hnd, Or.inl hpos⟩
  · intro h0
    have h1 := h0.2.1.1 (fun _ ↦ 1) (fun _ ↦ rfl)
    have hv : (1 : ℝ) = 0 := congrFun h1 0
    exact one_ne_zero hv

/-- Two-dimensional hyperbolic plane form on `ℝ × ℝ` has Lorentz signature `(1, 1)`, whereas the
Euclidean dot form on `Fin 2 → ℝ` does not. -/
theorem exists_isLorentzSignature_and_not_posDef :
    (∃ B : LinearMap.BilinForm ℝ (ℝ × ℝ), B.IsLorentzSignature) ∧
    (∃ B' : LinearMap.BilinForm ℝ (Fin 2 → ℝ), B'.IsDefiniteForm ∧ ¬ B'.IsLorentzSignature) := by
  let B : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
    LinearMap.mk₂ ℝ (fun x y ↦ x.1 * y.2 + x.2 * y.1)
      (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
      (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
  refine ⟨⟨B, ?_⟩, ⟨stdDotBilin 2, ?_, ?_⟩⟩
  · have hsym : B.IsSymm := ⟨fun x y ↦ by dsimp [B]; ring⟩
    have hsep : B.SeparatingLeft := fun x hx ↦ by
      have h1 := hx (0, 1)
      have h2 := hx (1, 0)
      simp only [B, LinearMap.mk₂_apply, mul_one, mul_zero, add_zero, zero_add] at h1 h2
      exact Prod.ext h1 h2
    have hnd : B.Nondegenerate := ⟨hsep, fun x hx ↦ hsep x fun y ↦ by rw [hsym.eq]; exact hx y⟩
    have hflip : LinearMap.flip B = B := LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ hsym.eq y x
    have hqnd : B.toQuadraticMap.Nondegenerate :=
      LinearMap.BilinForm.Nondegenerate.toQuadraticMap hnd hflip
    let A : Submodule ℝ (ℝ × ℝ) := LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)
    let C : Submodule ℝ (ℝ × ℝ) := LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)
    have hAC : IsCompl A C := by
      rw [isCompl_iff]
      exact ⟨Submodule.disjoint_def.mpr fun x hxA hxC ↦ Prod.ext hxC hxA,
        Submodule.codisjoint_iff_exists_add_eq.mpr fun x ↦
          ⟨(x.1, 0), (0, x.2), rfl, rfl, by ext <;> simp⟩⟩
    have hAiso : B.toQuadraticMap.IsTotallyIsotropic A := by
      rw [QuadraticMap.isTotallyIsotropic_iff]
      intro x hx
      have hx2 : x.2 = 0 := hx
      simp [B, LinearMap.BilinMap.toQuadraticMap_apply, hx2]
    have hCiso : B.toQuadraticMap.IsTotallyIsotropic C := by
      rw [QuadraticMap.isTotallyIsotropic_iff]
      intro x hx
      have hx1 : x.1 = 0 := hx
      simp [B, LinearMap.BilinMap.toQuadraticMap_apply, hx1]
    have heq : A ≃ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x.1.1, invFun := fun r ↦ ⟨(r, 0), rfl⟩,
        left_inv := fun x ↦ Subtype.ext (Prod.ext rfl x.2.symm),
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hsp : _root_.sigPos B.toQuadraticMap = 1 := by
      rw [QuadraticForm.sigPos_eq_finrank_of_isCompl _ hqnd hAC hAiso hCiso, heq.finrank_eq,
        Module.finrank_self]
    have hsn : _root_.sigNeg B.toQuadraticMap = 1 := by
      rw [QuadraticForm.sigNeg_eq_finrank_of_isCompl _ hqnd hAC hAiso hCiso, heq.finrank_eq,
        Module.finrank_self]
    refine ⟨hsym, hnd, hsn, ?_⟩
    rw [hsp, Module.finrank_prod, Module.finrank_self]
  · have hsym : (stdDotBilin 2).IsSymm := ⟨fun x y ↦ dotProduct_comm x y⟩
    have hpos : (stdDotBilin 2).toQuadraticMap.PosDef := by
      intro x hx
      change 0 < x ⬝ᵥ x
      exact lt_of_le_of_ne (Matrix.dotProduct_self_nonneg x)
        (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
    have hnd : (stdDotBilin 2).Nondegenerate := by
      have hsep : (stdDotBilin 2).SeparatingLeft := fun x hx ↦ by
        by_contra hx0
        have hxx := hx x
        have hp := hpos x hx0
        simp only [LinearMap.BilinMap.toQuadraticMap_apply] at hp
        linarith
      exact ⟨hsep, fun x hx ↦ hsep x fun y ↦ by rw [hsym.eq]; exact hx y⟩
    exact ⟨hsym, hnd, Or.inl hpos⟩
  · intro hlor
    have hnn : ∀ x : Fin 2 → ℝ, 0 ≤ (stdDotBilin 2).toQuadraticMap x := by
      intro x
      change 0 ≤ x ⬝ᵥ x
      exact Matrix.dotProduct_self_nonneg x
    have hsn0 : _root_.sigNeg (stdDotBilin 2).toQuadraticMap = 0 :=
      (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero _).mp hnn
    have hsn1 : _root_.sigNeg (stdDotBilin 2).toQuadraticMap = 1 := hlor.2.2.1
    omega

/-- The `3`-dimensional Heisenberg Lie algebra is non-abelian and `2`-step nilpotent, whereas
`TauCeti.LieAlgebra.AffineLine ℝ` is not `2`-step nilpotent or abelian. -/
theorem exists_isTwoStepOrAbelian_heisenberg_and_not_affineLine :
    (IsTwoStepOrAbelian ℝ (TauCeti.heisenberg ℝ) ∧ ¬ IsLieAbelian (TauCeti.heisenberg ℝ)) ∧
    ¬ IsTwoStepOrAbelian ℝ (TauCeti.LieAlgebra.AffineLine ℝ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [isTwoStepOrAbelian_iff_bracket_eq_zero]
    intro x y z
    exact TauCeti.lie_lie_heisenberg_eq_zero' x y z
  · exact TauCeti.not_isLieAbelian_heisenberg ℝ
  · rw [isTwoStepOrAbelian_iff_bracket_eq_zero]
    push Not
    refine ⟨TauCeti.LieAlgebra.AffineLine.dilation ℝ,
      TauCeti.LieAlgebra.AffineLine.dilation ℝ,
      TauCeti.LieAlgebra.AffineLine.translation ℝ, ?_⟩
    simp [TauCeti.LieAlgebra.AffineLine.translation_ne_zero]

private noncomputable def heisenbergDotForm :
    LinearMap.BilinForm ℝ (⊤ : Submodule ℝ (TauCeti.heisenberg ℝ)) :=
  (stdDotBilin 3).compl₁₂
    (Submodule.topEquiv.trans (TauCeti.heisenbergEquivFun ℝ)).toLinearMap
    (Submodule.topEquiv.trans (TauCeti.heisenbergEquivFun ℝ)).toLinearMap

private structure Abelian3 where
  fCoeff : ℝ
  xCoord : ℝ
  eCoeff : ℝ

private instance instZeroAbelian3 : Zero Abelian3 := ⟨⟨0, 0, 0⟩⟩

private instance instAddAbelian3 : Add Abelian3 :=
  ⟨fun a b ↦ ⟨a.1 + b.1, a.2 + b.2, a.3 + b.3⟩⟩

private instance instNegAbelian3 : Neg Abelian3 := ⟨fun a ↦ ⟨-a.1, -a.2, -a.3⟩⟩

private instance instSubAbelian3 : Sub Abelian3 :=
  ⟨fun a b ↦ ⟨a.1 - b.1, a.2 - b.2, a.3 - b.3⟩⟩

private instance instSMulRealAbelian3 : SMul ℝ Abelian3 :=
  ⟨fun c a ↦ ⟨c * a.1, c * a.2, c * a.3⟩⟩

private theorem abelian3_ext {a b : Abelian3}
    (h1 : a.fCoeff = b.fCoeff) (h2 : a.xCoord = b.xCoord) (h3 : a.eCoeff = b.eCoeff) : a = b := by
  cases a; cases b; simp only [Abelian3.mk.injEq]; exact ⟨h1, h2, h3⟩

private instance instAddCommGroupAbelian3 : AddCommGroup Abelian3 where
  add_assoc a b c := abelian3_ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := abelian3_ext (zero_add _) (zero_add _) (zero_add _)
  add_zero a := abelian3_ext (add_zero _) (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := abelian3_ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := abelian3_ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := abelian3_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

private instance instModuleRealAbelian3 : Module ℝ Abelian3 where
  one_smul _ := abelian3_ext (one_mul _) (one_mul _) (one_mul _)
  mul_smul _ _ _ := abelian3_ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ := abelian3_ext (mul_zero _) (mul_zero _) (mul_zero _)
  smul_add _ _ _ := abelian3_ext (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := abelian3_ext (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := abelian3_ext (zero_mul _) (zero_mul _) (zero_mul _)

private instance instBracketAbelian3 : Bracket Abelian3 Abelian3 := ⟨fun _ _ ↦ 0⟩

private instance instLieRingAbelian3 : LieRing Abelian3 where
  add_lie _ _ _ := (add_zero (0 : Abelian3)).symm
  lie_add _ _ _ := (add_zero (0 : Abelian3)).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := by change (0 : Abelian3) = 0 + 0; simp

private instance instLieAlgebraRealAbelian3 : LieAlgebra ℝ Abelian3 where
  lie_smul _ _ _ := (smul_zero _).symm

private def abelian3EquivFin3 : Abelian3 ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun u := ![u.fCoeff, u.xCoord, u.eCoeff]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv _ := rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' _ _ := by
    ext i
    fin_cases i <;> rfl
  map_smul' _ _ := by
    ext i
    fin_cases i <;> rfl

private instance instFiniteDimensionalAbelian3 : FiniteDimensional ℝ Abelian3 :=
  Module.Finite.equiv abelian3EquivFin3.symm

private theorem finrank_abelian3 : Module.finrank ℝ Abelian3 = 3 := by
  rw [abelian3EquivFin3.finrank_eq, Module.finrank_fin_fun]

/-- Non-degenerate `ReductiveNilmanifoldLie` witness on `TauCeti.heisenberg ℝ` (non-abelian,
`3`-dimensional, `h = ⊥`, `n = ⊤`) together with an abelian geodesic-orbit, naturally reductive,
and linear-equivariant-geodesic-graph `ReductiveMetricLie` witness on a `3`-dimensional Lie
algebra. -/
theorem exists_reductiveNilmanifoldLie_and_geodesicOrbit_witness :
    (∃ R : ReductiveNilmanifoldLie (TauCeti.heisenberg ℝ), R.h = ⊥ ∧ R.n = ⊤) ∧
    (∃ (g : Type) (_ : LieRing g) (_ : LieAlgebra ℝ g)
      (R₀ : ReductiveMetricLie g),
      Module.finrank ℝ g = 3 ∧ R₀.h = ⊥ ∧ R₀.m = ⊤ ∧
      R₀.IsGeodesicOrbit ∧ R₀.IsNaturallyReductive ∧
      R₀.IsLinearEquivariantGeodesicGraph 0) := by
  let eH : (⊤ : Submodule ℝ (TauCeti.heisenberg ℝ)) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    (Submodule.topEquiv.trans (TauCeti.heisenbergEquivFun ℝ))
  have hdotH_symm : heisenbergDotForm.IsSymm :=
    ⟨fun x y ↦ dotProduct_comm (eH x) (eH y)⟩
  have hdotH_nd : heisenbergDotForm.Nondegenerate := by
    have hsep : heisenbergDotForm.SeparatingLeft := fun x hx ↦ by
      have h0 := hx x
      change eH x ⬝ᵥ eH x = 0 at h0
      exact eH.injective (by simpa using dotProduct_self_eq_zero.mp h0)
    exact ⟨hsep, fun x hx ↦ hsep x fun y ↦ by rw [hdotH_symm.eq]; exact hx y⟩
  have hnilH : LieRing.IsNilpotent (⊤ : LieIdeal ℝ (TauCeti.heisenberg ℝ)) := by
    rw [LieRing.IsNilpotent, LieModule.isNilpotent_iff ℝ]
    refine ⟨2, ?_⟩
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_succ,
      LieModule.lowerCentralSeries_zero, eq_bot_iff, LieSubmodule.lie_le_iff]
    intro x _ w hw
    have hle : (⁅(⊤ : LieIdeal ℝ (⊤ : LieIdeal ℝ (TauCeti.heisenberg ℝ))),
        (⊤ : LieSubmodule ℝ (⊤ : LieIdeal ℝ (TauCeti.heisenberg ℝ))
          (⊤ : LieIdeal ℝ (TauCeti.heisenberg ℝ)))⁆ :
        LieSubmodule ℝ (⊤ : LieIdeal ℝ (TauCeti.heisenberg ℝ))
          (⊤ : LieIdeal ℝ (TauCeti.heisenberg ℝ))) ≤
        LieModule.maxTrivSubmodule ℝ (⊤ : LieIdeal ℝ (TauCeti.heisenberg ℝ))
          (⊤ : LieIdeal ℝ (TauCeti.heisenberg ℝ)) := by
      rw [LieSubmodule.lie_le_iff]
      intro y _ z _
      rw [LieModule.mem_maxTrivSubmodule]
      intro u
      exact Subtype.ext (TauCeti.lie_lie_heisenberg_eq_zero' u.1 y.1 z.1)
    rw [LieSubmodule.mem_bot]
    exact (LieModule.mem_maxTrivSubmodule ℝ _ _ w).mp (hle hw) x
  let R : ReductiveNilmanifoldLie (TauCeti.heisenberg ℝ) :=
    { h := ⊥
      m := ⊤
      isCompl := isCompl_bot_top
      ad_mem := fun _ _ _ _ ↦ trivial
      B := heisenbergDotForm
      B_symm := hdotH_symm
      B_nondegenerate := hdotH_nd
      B_ad_invariant := fun L X Y ↦ by
        have hL : (L : TauCeti.heisenberg ℝ) = 0 := (LieSubalgebra.mem_bot _).mp L.2
        have hLX : (⟨⁅(L : TauCeti.heisenberg ℝ), (X : TauCeti.heisenberg ℝ)⁆,
            trivial⟩ : (⊤ : Submodule ℝ (TauCeti.heisenberg ℝ))) = 0 := by
          ext; simp [hL]
        have hLY : (⟨⁅(L : TauCeti.heisenberg ℝ), (Y : TauCeti.heisenberg ℝ)⁆,
            trivial⟩ : (⊤ : Submodule ℝ (TauCeti.heisenberg ℝ))) = 0 := by
          ext; simp [hL]
        rw [hLX, hLY, map_zero, LinearMap.zero_apply, map_zero, add_zero]
      n := ⊤
      m_eq_n := rfl
      n_nilpotent := hnilH }
  let B₀ : LinearMap.BilinForm ℝ (⊤ : Submodule ℝ Abelian3) :=
    LinearMap.mk₂ ℝ (fun u v ↦ u.1.1 * v.1.1 + u.1.2 * v.1.2 + u.1.3 * v.1.3)
      (fun a b c ↦ by
        change (a.1.1 + b.1.1) * _ + (a.1.2 + b.1.2) * _ + (a.1.3 + b.1.3) * _ = _; ring)
      (fun c a b ↦ by
        change (c * a.1.1) * _ + (c * a.1.2) * _ + (c * a.1.3) * _ = _; ring)
      (fun a b c ↦ by
        change _ * (b.1.1 + c.1.1) + _ * (b.1.2 + c.1.2) + _ * (b.1.3 + c.1.3) = _; ring)
      (fun c a b ↦ by
        change _ * (c * b.1.1) + _ * (c * b.1.2) + _ * (c * b.1.3) = _; ring)
  have hB₀_symm : B₀.IsSymm := ⟨fun x y ↦ by dsimp [B₀]; ring⟩
  have hB₀_nd : B₀.Nondegenerate := by
    have hsep : B₀.SeparatingLeft := fun x hx ↦ by
      have h1 := hx ⟨⟨1, 0, 0⟩, trivial⟩
      have h2 := hx ⟨⟨0, 1, 0⟩, trivial⟩
      have h3 := hx ⟨⟨0, 0, 1⟩, trivial⟩
      simp only [B₀, LinearMap.mk₂_apply, mul_one, mul_zero, add_zero, zero_add] at h1 h2 h3
      exact Subtype.ext (abelian3_ext h1 h2 h3)
    exact ⟨hsep, fun x hx ↦ hsep x fun y ↦ by rw [hB₀_symm.eq]; exact hx y⟩
  let R₀ : ReductiveMetricLie Abelian3 :=
    { h := ⊥
      m := ⊤
      isCompl := isCompl_bot_top
      ad_mem := fun _ _ _ _ ↦ trivial
      B := B₀
      B_symm := hB₀_symm
      B_nondegenerate := hB₀_nd
      B_ad_invariant := fun L X Y ↦ by
        have hLX : (⟨⁅(L : Abelian3), (X : Abelian3)⁆, trivial⟩ :
            (⊤ : Submodule ℝ Abelian3)) = 0 := rfl
        have hLY : (⟨⁅(L : Abelian3), (Y : Abelian3)⁆, trivial⟩ :
            (⊤ : Submodule ℝ Abelian3)) = 0 := rfl
        rw [hLX, hLY, map_zero, LinearMap.zero_apply, map_zero, add_zero] }
  refine ⟨⟨R, rfl, rfl⟩,
    ⟨Abelian3, inferInstance, inferInstance, R₀, finrank_abelian3, rfl, rfl, ?_, ?_, ?_⟩⟩
  · intro T
    refine ⟨0, 0, fun T' ↦ ?_⟩
    have hbr : ⁅(T : Abelian3) + ((0 : R₀.h) : Abelian3), (T' : Abelian3)⁆ = 0 := rfl
    rw [hbr, map_zero, map_zero, LinearMap.zero_apply, zero_mul]
  · refine ⟨⊤, isCompl_bot_top, fun _ _ _ _ ↦ trivial, fun T T' ↦ ?_⟩
    have hbr : ⁅(T' : Abelian3), (T : Abelian3)⁆ = 0 := rfl
    rw [hbr, map_zero, map_zero, LinearMap.zero_apply]
  · refine ⟨fun _ _ ↦ rfl, fun T ↦ ⟨0, fun T' ↦ ?_⟩⟩
    have hbr : ⁅(T : Abelian3) + (((0 : R₀.m →ₗ[ℝ] R₀.h) T : R₀.h) : Abelian3),
        (T' : Abelian3)⁆ = 0 := rfl
    rw [hbr, map_zero, map_zero, LinearMap.zero_apply, zero_mul]

/-- Three-dimensional abelian Lorentz space `(Abelian3, α₁ η₂ + α₂ η₁ + x₁ x₂)` witnesses
`IsLorentzDoubleExtension` with `finrank = 3`, Lorentz signature `(2, 1)`, and nontrivial `m₀`
for every double-extension decomposition. -/
theorem exists_isLorentzDoubleExtension_nontrivial :
    ∃ (n : Type) (_ : LieRing n) (_ : LieAlgebra ℝ n)
      (B : LinearMap.BilinForm ℝ n),
      Module.finrank ℝ n = 3 ∧ B.IsLorentzSignature ∧ IsLorentzDoubleExtension n B ∧
      ∀ (e f : n) (m₁ : LieSubalgebra ℝ n) (m₀ : Submodule ℝ n),
        IsCompl (Submodule.span ℝ ({f} : Set n)) m₁.toSubmodule →
        Submodule.span ℝ ({e} : Set n) ⊔ m₀ = m₁.toSubmodule →
        Nontrivial m₀ := by
  let B : LinearMap.BilinForm ℝ Abelian3 :=
    LinearMap.mk₂ ℝ (fun u v ↦ u.fCoeff * v.eCoeff + u.eCoeff * v.fCoeff + u.xCoord * v.xCoord)
      (fun a b c ↦ by change (a.1 + b.1) * _ + (a.3 + b.3) * _ + (a.2 + b.2) * _ = _; ring)
      (fun c a b ↦ by change (c * a.1) * _ + (c * a.3) * _ + (c * a.2) * _ = _; ring)
      (fun a b c ↦ by change _ * (b.3 + c.3) + _ * (b.1 + c.1) + _ * (b.2 + c.2) = _; ring)
      (fun c a b ↦ by change _ * (c * b.3) + _ * (c * b.1) + _ * (c * b.2) = _; ring)
  have hB_symm : B.IsSymm := ⟨fun x y ↦ by dsimp [B]; ring⟩
  have hB_nd : B.Nondegenerate := by
    have hsep : B.SeparatingLeft := fun x hx ↦ by
      have h1 := hx ⟨0, 0, 1⟩
      have h2 := hx ⟨0, 1, 0⟩
      have h3 := hx ⟨1, 0, 0⟩
      simp only [B, LinearMap.mk₂_apply, mul_one, mul_zero, add_zero, zero_add] at h1 h2 h3
      exact abelian3_ext h1 h2 h3
    exact ⟨hsep, fun x hx ↦ hsep x fun y ↦ by rw [hB_symm.eq]; exact hx y⟩
  have hB_lor : B.IsLorentzSignature := by
    let P : Submodule ℝ Abelian3 :=
      { carrier := {u | u.fCoeff = u.eCoeff}
        zero_mem' := rfl
        add_mem' := fun {a b} ha hb ↦ by
          have ha' : a.fCoeff = a.eCoeff := ha
          have hb' : b.fCoeff = b.eCoeff := hb
          change a.fCoeff + b.fCoeff = a.eCoeff + b.eCoeff
          linarith
        smul_mem' := fun c {a} ha ↦ by
          have ha' : a.fCoeff = a.eCoeff := ha
          change c * a.fCoeff = c * a.eCoeff
          rw [ha'] }
    let N : Submodule ℝ Abelian3 :=
      { carrier := {u | u.fCoeff + u.eCoeff = 0 ∧ u.xCoord = 0}
        zero_mem' := ⟨add_zero 0, rfl⟩
        add_mem' := fun {a b} ha hb ↦
          ⟨by change (a.fCoeff + b.fCoeff) + (a.eCoeff + b.eCoeff) = 0; linarith [ha.1, hb.1],
           by change a.xCoord + b.xCoord = 0; linarith [ha.2, hb.2]⟩
        smul_mem' := fun c {a} ha ↦
          ⟨by change c * a.fCoeff + c * a.eCoeff = 0
              have := congrArg (c * ·) ha.1; linarith,
           by change c * a.xCoord = 0; rw [ha.2, mul_zero]⟩ }
    have hPN : IsCompl P N := by
      rw [isCompl_iff]
      refine ⟨Submodule.disjoint_def.mpr fun u huP huN ↦ ?_,
        Submodule.codisjoint_iff_exists_add_eq.mpr fun u ↦ ?_⟩
      · have h1 : u.fCoeff = u.eCoeff := huP
        have h2 : u.fCoeff + u.eCoeff = 0 := huN.1
        have h3 : u.xCoord = 0 := huN.2
        exact abelian3_ext (by change u.fCoeff = 0; linarith) h3 (by change u.eCoeff = 0; linarith)
      · refine ⟨⟨(u.fCoeff + u.eCoeff) / 2, u.xCoord, (u.fCoeff + u.eCoeff) / 2⟩,
          ⟨(u.fCoeff - u.eCoeff) / 2, 0, (u.eCoeff - u.fCoeff) / 2⟩, rfl,
          ⟨by ring, rfl⟩, abelian3_ext ?_ ?_ ?_⟩
        · change (u.fCoeff + u.eCoeff) / 2 + (u.fCoeff - u.eCoeff) / 2 = u.fCoeff; ring
        · change u.xCoord + 0 = u.xCoord; ring
        · change (u.fCoeff + u.eCoeff) / 2 + (u.eCoeff - u.fCoeff) / 2 = u.eCoeff; ring
    have hP_pos : (B.toQuadraticMap.restrict P).PosDef := by
      intro u hu
      have hfe : u.1.fCoeff = u.1.eCoeff := u.2
      change u.1.fCoeff * u.1.eCoeff + u.1.eCoeff * u.1.fCoeff + u.1.xCoord * u.1.xCoord > 0
      rw [hfe]
      have hne : u.1.eCoeff ≠ 0 ∨ u.1.xCoord ≠ 0 := by
        by_contra h
        push Not at h
        exact hu (Subtype.ext (abelian3_ext (by change u.1.fCoeff = 0; linarith) h.2 h.1))
      rcases hne with h1 | h2
      · nlinarith [mul_self_pos.mpr h1, mul_self_nonneg u.1.xCoord]
      · nlinarith [mul_self_nonneg u.1.eCoeff, mul_self_pos.mpr h2]
    have hN_neg : ((-B.toQuadraticMap).restrict N).PosDef := by
      intro u hu
      have hfe : u.1.fCoeff + u.1.eCoeff = 0 := u.2.1
      have hx : u.1.xCoord = 0 := u.2.2
      change -(u.1.fCoeff * u.1.eCoeff + u.1.eCoeff * u.1.fCoeff + u.1.xCoord * u.1.xCoord) > 0
      have hne : u.1.fCoeff ≠ 0 := by
        intro h0
        exact hu (Subtype.ext (abelian3_ext h0 hx (by change u.1.eCoeff = 0; linarith)))
      have he : u.1.eCoeff = -u.1.fCoeff := by linarith
      rw [he, hx]
      nlinarith [mul_self_pos.mpr hne]
    have hP_nonneg : ∀ u ∈ P, 0 ≤ B.toQuadraticMap u := by
      intro u hu
      by_cases h0 : (⟨u, hu⟩ : P) = 0
      · have : u = 0 := congrArg Subtype.val h0
        rw [this, map_zero]
      · exact le_of_lt (hP_pos ⟨u, hu⟩ h0)
    have hN_nonpos : ∀ u ∈ N, B.toQuadraticMap u ≤ 0 := by
      intro u hu
      by_cases h0 : (⟨u, hu⟩ : N) = 0
      · have : u = 0 := congrArg Subtype.val h0
        rw [this, map_zero]
      · have hpos := hN_neg ⟨u, hu⟩ h0
        change -(B.toQuadraticMap u) > 0 at hpos
        linarith
    have eP : P ≃ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun u ↦ (u.1.fCoeff, u.1.xCoord)
        invFun := fun p ↦ ⟨⟨p.1, p.2, p.1⟩, rfl⟩
        left_inv := fun u ↦ Subtype.ext (abelian3_ext rfl rfl u.2)
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have eN : N ≃ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ u.1.fCoeff
        invFun := fun r ↦ ⟨⟨r, 0, -r⟩, ⟨add_neg_cancel r, rfl⟩⟩
        left_inv := fun u ↦ Subtype.ext (abelian3_ext rfl u.2.2.symm (by linarith [u.2.1]))
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hsp : _root_.sigPos B.toQuadraticMap = 2 := by
      rw [QuadraticForm.sigPos_eq_finrank_of_isCompl_of_posDef _ hPN hP_pos hN_nonpos,
        eP.finrank_eq, Module.finrank_prod, Module.finrank_self]
    have hsn : _root_.sigNeg B.toQuadraticMap = 1 := by
      rw [QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef _ hPN.symm hN_neg hP_nonneg,
        eN.finrank_eq, Module.finrank_self]
    exact ⟨hB_symm, hB_nd, hsn, by rw [hsp, finrank_abelian3]⟩
  let e : Abelian3 := ⟨0, 0, 1⟩
  let f : Abelian3 := ⟨1, 0, 0⟩
  let m₁ : LieSubalgebra ℝ Abelian3 :=
    { carrier := {u | u.fCoeff = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ by change a.fCoeff + b.fCoeff = 0; rw [ha, hb, add_zero]
      smul_mem' := fun c {a} ha ↦ by change c * a.fCoeff = 0; rw [ha, mul_zero]
      lie_mem' := fun _ _ ↦ rfl }
  let m₀ : Submodule ℝ Abelian3 :=
    { carrier := {u | u.fCoeff = 0 ∧ u.eCoeff = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun {a b} ha hb ↦
        ⟨by change a.fCoeff + b.fCoeff = 0; rw [ha.1, hb.1, add_zero],
         by change a.eCoeff + b.eCoeff = 0; rw [ha.2, hb.2, add_zero]⟩
      smul_mem' := fun c {a} ha ↦
        ⟨by change c * a.fCoeff = 0; rw [ha.1, mul_zero],
         by change c * a.eCoeff = 0; rw [ha.2, mul_zero]⟩ }
  let instBracketM₀ : Bracket m₀ m₀ := ⟨fun _ _ ↦ 0⟩
  let instLieRingM₀ : LieRing m₀ :=
    { add_lie := fun _ _ _ ↦ (add_zero 0).symm
      lie_add := fun _ _ _ ↦ (add_zero 0).symm
      lie_self := fun _ ↦ rfl
      leibniz_lie := fun _ _ _ ↦ by change (0 : m₀) = 0 + 0; simp }
  let instLieAlgM₀ : LieAlgebra ℝ m₀ :=
    { lie_smul := fun _ _ _ ↦ (smul_zero _).symm }
  let B₀ : LinearMap.BilinForm ℝ m₀ := B.restrict m₀
  refine ⟨Abelian3, inferInstance, inferInstance, B, finrank_abelian3, hB_lor,
    ⟨hB_symm, e, f, m₁, m₀, instLieRingM₀, instLieAlgM₀,
      B₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h0; exact one_ne_zero (congrArg Abelian3.eCoeff h0)
  · intro h0; exact one_ne_zero (congrArg Abelian3.fCoeff h0)
  · exact ⟨rfl, fun _ ↦ rfl⟩
  · intro x _; rfl
  · rw [isCompl_iff]
    refine ⟨Submodule.disjoint_def.mpr fun x hxf hxm ↦ ?_,
      Submodule.codisjoint_iff_exists_add_eq.mpr fun x ↦ ?_⟩
    · rcases Submodule.mem_span_singleton.mp hxf with ⟨c, rfl⟩
      have hc : c = 0 := by
        have hxm' : c * f.fCoeff = 0 := hxm
        simpa [f] using hxm'
      rw [hc, zero_smul]
    · refine ⟨x.fCoeff • f, ⟨0, x.xCoord, x.eCoeff⟩,
        Submodule.smul_mem _ _ (Submodule.subset_span rfl), rfl, abelian3_ext ?_ ?_ ?_⟩
      · change x.fCoeff * 1 + 0 = x.fCoeff; ring
      · change x.fCoeff * 0 + x.xCoord = x.xCoord; ring
      · change x.fCoeff * 0 + x.eCoeff = x.eCoeff; ring
  · rw [Submodule.disjoint_def]
    intro x hxe hxm
    rcases Submodule.mem_span_singleton.mp hxe with ⟨c, rfl⟩
    have hc : c = 0 := by
      have hxm' : c * e.eCoeff = 0 := hxm.2
      simpa [e] using hxm'
    rw [hc, zero_smul]
  · apply le_antisymm
    · refine sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr rfl)) ?_
      intro x hx; exact hx.1
    · intro x hx
      have hx1 : x.fCoeff = 0 := hx
      have hdecomp : x = x.eCoeff • e + ⟨0, x.xCoord, 0⟩ := abelian3_ext
        (by change x.fCoeff = x.eCoeff * 0 + 0; linarith)
        (by change x.xCoord = x.eCoeff * 0 + x.xCoord; ring)
        (by change x.eCoeff = x.eCoeff * 1 + 0; ring)
      rw [hdecomp]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl)) ⟨rfl, rfl⟩
  · intro X Y
    have hsub : ⁅(X : Abelian3), (Y : Abelian3)⁆ - (⁅X, Y⁆ : m₀).1 = 0 := by
      change (0 : Abelian3) - 0 = 0; simp
    rw [hsub]
    exact Submodule.zero_mem _
  · exact ⟨fun X Y ↦ by
      simp only [B₀, LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, B,
        LinearMap.mk₂_apply]
      ring⟩
  · intro X hX
    simp only [B₀, LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.BilinForm.restrict_apply,
      LinearMap.domRestrict_apply, B, LinearMap.mk₂_apply, X.2.1, X.2.2, mul_zero, zero_add]
    have hne : X.1.xCoord ≠ 0 := fun h0 ↦ hX (Subtype.ext (abelian3_ext X.2.1 h0 X.2.2))
    exact mul_self_pos.mpr hne
  · intro X Y; rfl
  · intro X hX
    simp only [B, LinearMap.mk₂_apply, e, f, hX.1, hX.2, mul_zero, zero_mul, add_zero, and_self]
  · simp [B, e]
  · simp [B, f]
  · simp [B, e, f]
  · intro e' f' m₁' m₀' hcompl hsup
    have h1 := Submodule.finrank_add_eq_of_isCompl hcompl
    have h2 : Module.finrank ℝ (Submodule.span ℝ ({f'} : Set Abelian3)) ≤ 1 := by
      simpa using finrank_span_le_card ({f'} : Set Abelian3)
    have h3 : Module.finrank ℝ (Submodule.span ℝ ({e'} : Set Abelian3)) ≤ 1 := by
      simpa using finrank_span_le_card ({e'} : Set Abelian3)
    have h4 := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span ℝ ({e'} : Set Abelian3)) m₀'
    rw [hsup] at h4
    have hpos : 0 < Module.finrank ℝ m₀' := by
      rw [finrank_abelian3] at h1
      omega
    exact Module.nontrivial_of_finrank_pos hpos

end Witnesses

end LieAlgebra

namespace PseudoRiemannian

section GeometricWitness

open Bundle CovariantDerivative FiberBundle Function Manifold Set TauCeti.Manifold Topology
open scoped ContDiff Manifold Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private structure Vec2Group where
  val : E2

private def vec2GroupEquiv : Vec2Group ≃ E2 where
  toFun := Vec2Group.val
  invFun := Vec2Group.mk
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv := fun _ ↦ rfl

private instance instGroupVec2Group : Group Vec2Group where
  one := ⟨0⟩
  mul a b := ⟨a.val + b.val⟩
  inv a := ⟨-a.val⟩
  mul_assoc a b c := congrArg Vec2Group.mk (add_assoc _ _ _)
  one_mul a := congrArg Vec2Group.mk (zero_add _)
  mul_one a := congrArg Vec2Group.mk (add_zero _)
  inv_mul_cancel a := congrArg Vec2Group.mk (neg_add_cancel _)

private instance instTopologicalSpaceVec2Group : TopologicalSpace Vec2Group :=
  TopologicalSpace.induced Vec2Group.val inferInstance

private def vec2GroupHomeomorph : Vec2Group ≃ₜ E2 where
  toEquiv := vec2GroupEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private instance instT2SpaceVec2Group : T2Space Vec2Group :=
  vec2GroupHomeomorph.isEmbedding.t2Space

private instance instConnectedSpaceVec2Group : ConnectedSpace Vec2Group :=
  vec2GroupHomeomorph.symm.surjective.connectedSpace vec2GroupHomeomorph.symm.continuous

private instance instChartedSpaceVec2Group : ChartedSpace E2 Vec2Group :=
  vec2GroupHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace rfl

private instance instIsManifoldVec2Group : IsManifold 𝓘(ℝ, E2) ∞ Vec2Group := by
  have : HasGroupoid Vec2Group (contDiffGroupoid ∞ 𝓘(ℝ, E2)) :=
    vec2GroupHomeomorph.toOpenPartialHomeomorph.singleton_hasGroupoid rfl
      (contDiffGroupoid ∞ 𝓘(ℝ, E2))
  exact ⟨⟩

private instance instContMDiffMulVec2Group : ContMDiffMul 𝓘(ℝ, E2) ∞ Vec2Group where
  contMDiff_mul := by
    rw [contMDiff_iff]
    refine ⟨vec2GroupHomeomorph.symm.continuous.comp
        ((vec2GroupHomeomorph.continuous.comp continuous_fst).add
          (vec2GroupHomeomorph.continuous.comp continuous_snd)), fun _ _ ↦ ?_⟩
    change ContDiffOn ℝ ∞ (fun p : E2 × E2 ↦ p.1 + p.2) _
    exact contDiff_add.contDiffOn

private instance instLieGroupVec2Group : LieGroup 𝓘(ℝ, E2) ∞ Vec2Group where
  contMDiff_inv := by
    rw [contMDiff_iff]
    refine ⟨vec2GroupHomeomorph.symm.continuous.comp
        (vec2GroupHomeomorph.continuous.neg), fun _ _ ↦ ?_⟩
    change ContDiffOn ℝ ∞ (fun x : E2 ↦ -x) _
    exact contDiff_neg.contDiffOn

private instance instMulActionVec2Group : MulAction Vec2Group E2 where
  smul a x := a.val + x
  one_smul x := zero_add x
  mul_smul a b x := add_assoc a.val b.val x

private instance instContMDiffSMulVec2Group :
    ContMDiffSMul 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ Vec2Group E2 where
  contMDiff_smul := by
    rw [contMDiff_iff]
    refine ⟨(vec2GroupHomeomorph.continuous.comp continuous_fst).add continuous_snd,
      fun _ _ ↦ ?_⟩
    change ContDiffOn ℝ ∞ (fun p : E2 × E2 ↦ p.1 + p.2) _
    exact contDiff_add.contDiffOn

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private theorem mfderiv_vec2Group_smul (a : Vec2Group) (x : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y : E2 ↦ a • y) x = ContinuousLinearMap.id ℝ E2 := by
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (fun y : E2 ↦ a.val + y) x = ContinuousLinearMap.id ℝ E2
  exact ((hasFDerivAt_const a.val x).add (hasFDerivAt_id x)).fderiv.trans (by simp)

private theorem mfderiv_vec2Group_mul_left (a b : Vec2Group) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y : Vec2Group ↦ a * y) b = ContinuousLinearMap.id ℝ E2 := by
  have hmd : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y : Vec2Group ↦ a * y) b
      (ContinuousLinearMap.id ℝ E2) := by
    refine ⟨(contMDiff_mul_left (I := 𝓘(ℝ, E2)) (n := (∞ : ℕ∞ω)) (a := a)).continuous.continuousAt,
      ?_⟩
    change HasFDerivWithinAt (fun y : E2 ↦ a.val + y) (ContinuousLinearMap.id ℝ E2)
      (Set.range (id : E2 → E2)) b.val
    rw [Set.range_id, hasFDerivWithinAt_univ]
    exact (hasFDerivAt_id b.val).const_add a.val
  exact hmd.mfderiv

private theorem mfderiv_vec2Group_orbit_zero :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun x : Vec2Group ↦ x • (0 : E2)) (1 : Vec2Group) =
      ContinuousLinearMap.id ℝ E2 := by
  have hmd : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun x : Vec2Group ↦ x • (0 : E2)) (1 : Vec2Group)
      (ContinuousLinearMap.id ℝ E2) := by
    refine ⟨(vec2GroupHomeomorph.continuous.add continuous_const).continuousAt, ?_⟩
    change HasFDerivWithinAt (fun y : E2 ↦ y + 0) (ContinuousLinearMap.id ℝ E2)
      (Set.range (id : E2 → E2)) (0 : E2)
    rw [Set.range_id, hasFDerivWithinAt_univ]
    have hfun : (fun y : E2 ↦ y + 0) = id := funext add_zero
    rw [hfun]
    exact hasFDerivAt_id (0 : E2)
  exact hmd.mfderiv

private theorem mulInvariantExp_vec2Group (v : GroupLieAlgebra 𝓘(ℝ, E2) Vec2Group) :
    mulInvariantExp (I := 𝓘(ℝ, E2)) (G := Vec2Group) v = ⟨v⟩ := by
  let w : E2 := v
  have hcurve : (fun t : ℝ ↦ (⟨t • w⟩ : Vec2Group)) =
      mulInvariantIntegralCurve (I := 𝓘(ℝ, E2)) v (1 : Vec2Group) := by
    apply eq_mulInvariantIntegralCurve v (1 : Vec2Group)
    · exact congrArg Vec2Group.mk (zero_smul ℝ w)
    · intro t
      have hhas : HasDerivAt (fun s : ℝ ↦ s • w) w t := by
        simpa using (hasDerivAt_id t).smul_const w
      have hmd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun s : ℝ ↦ (⟨s • w⟩ : Vec2Group)) t
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w) := by
        refine ⟨(vec2GroupHomeomorph.symm.continuous.comp
          (continuous_id.smul continuous_const)).continuousAt, ?_⟩
        change HasFDerivWithinAt (fun s : ℝ ↦ s • w)
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w) (Set.range (id : ℝ → ℝ)) t
        rw [Set.range_id, hasFDerivWithinAt_univ]
        exact hhas.hasFDerivAt
      have hinv : mulInvariantVectorField (I := 𝓘(ℝ, E2)) v (⟨t • w⟩ : Vec2Group) = w := by
        change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y : Vec2Group ↦ (⟨t • w⟩ : Vec2Group) * y)
          (1 : Vec2Group) v = w
        rw [mfderiv_vec2Group_mul_left]
        rfl
      rw [hinv]
      exact hmd
  rw [mulInvariantExp_eq_mulInvariantIntegralCurve, ← hcurve]
  exact congrArg Vec2Group.mk (one_smul ℝ w)

/-- Non-degenerate `2`-dimensional witness instantiating `HomogeneousReductiveSpace` on Euclidean
`ℝ²` under translation, proving `IsGeometricGO`. -/
theorem exists_homogeneousReductiveSpace_isGeometricGO :
    ∃ (EG : Type) (_ : NormedAddCommGroup EG) (_ : NormedSpace ℝ EG)
      (_ : FiniteDimensional ℝ EG)
      (G : Type) (_ : TopologicalSpace G) (_ : ChartedSpace EG G) (_ : Group G)
      (_ : LieGroup 𝓘(ℝ, EG) ∞ G) (_ : T2Space G) (_ : ConnectedSpace G)
      (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E)
      (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E M)
      (_ : IsManifold 𝓘(ℝ, E) ∞ M)
      (_ : MulAction G M) (_ : ContMDiffSMul 𝓘(ℝ, EG) 𝓘(ℝ, E) ∞ G M)
      (ds2 : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := M))
      (S : HomogeneousReductiveSpace EG G ds2),
      Module.finrank ℝ E = 2 ∧ S.IsGeometricGO := by
  let ds2 : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E2)) (M := E2) :=
    TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, E2) E2
  let orbitEquiv : (⊤ : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E2) Vec2Group)) ≃ₗ[ℝ]
      TangentSpace 𝓘(ℝ, E2) (0 : E2) :=
    { toFun := fun X ↦ (X.1 : E2)
      invFun := fun v ↦ ⟨v, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let S : HomogeneousReductiveSpace E2 Vec2Group ds2 :=
    { basepoint := (0 : E2)
      isPretransitive := ⟨fun x y ↦ ⟨⟨y - x⟩, sub_add_cancel y x⟩⟩
      isometry_action := fun a x u v ↦ by
        simp only [mfderiv_vec2Group_smul, ds2,
          TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]
        rfl
      h := ⊥
      exp_h_mem_stabilizer := fun L hL t ↦ by
        have hL0 : L = 0 := (LieSubalgebra.mem_bot _).mp hL
        subst hL0
        rw [smul_zero, mulInvariantExp_zero]
        exact one_smul Vec2Group (0 : E2)
      m := ⊤
      isCompl := isCompl_bot_top
      ad_mem := fun _ _ _ _ ↦ trivial
      orbitDerivEquiv := orbitEquiv
      orbitDerivEquiv_apply := fun X ↦ by
        rw [mfderiv_vec2Group_orbit_zero]
        rfl
      B_ad_invariant := fun L X Y ↦ by
        have hL : (L : GroupLieAlgebra 𝓘(ℝ, E2) Vec2Group) = 0 :=
          (LieSubalgebra.mem_bot _).mp L.2
        have hLX : (⟨⁅(L : GroupLieAlgebra 𝓘(ℝ, E2) Vec2Group),
            (X : GroupLieAlgebra 𝓘(ℝ, E2) Vec2Group)⁆, trivial⟩ :
            (⊤ : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E2) Vec2Group))) = 0 := by
          ext; simp [hL]
        have hLY : (⟨⁅(L : GroupLieAlgebra 𝓘(ℝ, E2) Vec2Group),
            (Y : GroupLieAlgebra 𝓘(ℝ, E2) Vec2Group)⁆, trivial⟩ :
            (⊤ : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E2) Vec2Group))) = 0 := by
          ext; simp [hL]
        rw [hLX, hLY, map_zero, map_zero, zero_apply, map_zero, add_zero] }
  have hchr (x : E2) :
      christoffelMap (Module.finBasis ℝ E2)
        (ds2.leviCivitaConnection.isCovariantDerivativeOn
          (s := (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x).baseSet)) x = 0 := by
    refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun u ↦ ?_
    rw [christoffelMap_model_space]
    have hconst : MDifferentiableAt 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))
        (fun y : E2 ↦ (TotalSpace.mk' E2 y (v : TangentSpace 𝓘(ℝ, E2) y) :
          TangentBundle 𝓘(ℝ, E2) E2)) x := by
      simpa using ((contMDiffAt_vectorSpace_iff_contDiffAt (n := (1 : ℕ∞ω))
        (V := fun _ : E2 ↦ v)).2 contDiffAt_const).mdifferentiableAt one_ne_zero
    rw [ds2.leviCivitaConnection_apply_eq_of_apply_eq_inner
      (fun y a b ↦ TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply
        𝓘(ℝ, E2) E2 y a b) hconst u]
    simp only [TauCeti.Manifold.leviCivitaConnection_const_model_space, zero_apply]
    rfl
  have hgo : S.IsGeometricGO := by
    intro T
    let w : E2 := T.1
    have hγ : (fun s : ℝ ↦ mulInvariantExp (I := 𝓘(ℝ, E2)) (G := Vec2Group)
        (id s • ((T : GroupLieAlgebra 𝓘(ℝ, E2) Vec2Group) +
          ((0 : S.h) : GroupLieAlgebra 𝓘(ℝ, E2) Vec2Group))) • S.basepoint) =
        fun s : ℝ ↦ s • w := by
      funext s
      simp only [id_eq, Submodule.coe_zero, add_zero, mulInvariantExp_vec2Group]
      exact add_zero (s • w)
    refine ⟨0, Set.univ, id, isOpen_univ, trivial, rfl, deriv_id 0, ?_, ?_⟩
    · rw [hγ]
      exact (contDiff_id.smul contDiff_const).contMDiff.contMDiffOn
    · intro r _
      rw [hγ, accelerationWithin_eq_zero_iff ds2.leviCivitaConnection (fun s : ℝ ↦ s • w)
        (((contDiff_id.smul (contDiff_const (c := w))).contMDiff (n := (2 : ℕ∞ω))).mdifferentiable
          (by simp)).mdifferentiableOn
        trivial]
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_comp, hchr,
        zero_apply, add_zero, derivWithin_univ]
      have hd1 : deriv (fun s : ℝ ↦ s • w) = fun _ ↦ w := by
        funext s
        simpa using ((hasDerivAt_id s).smul_const w).deriv
      rw [hd1, deriv_const]
  exact ⟨E2, inferInstance, inferInstance, inferInstance,
    Vec2Group, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, E2, inferInstance, inferInstance, inferInstance,
    E2, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ds2, S, by simp [E2], hgo⟩

end GeometricWitness

end PseudoRiemannian
