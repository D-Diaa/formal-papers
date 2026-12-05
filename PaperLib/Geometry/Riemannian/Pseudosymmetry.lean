module

public import TauCeti.Geometry.Manifold.Riemannian.Nil.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.LocallySymmetric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Tachibana Tensors, Deszcz Pseudosymmetry, and Projective Curvature

Algebraic and Riemannian theory of metric wedge endomorphisms `x ∧_g y`, endomorphism derivations
on `(0, 2)` and `(1, 3)` tensors, Tachibana tensors `Q(g, S)` and `Q(g, T)`, the Weyl projective
curvature tensor `P` (and its division-free scaled form), curvature semi-symmetry (`R · R = 0`),
and Deszcz pseudosymmetry (`R · T = L Q(g, T)`).

## Main declarations
* **Wedge endomorphisms & derivations** (`LinearMap`, `LinearMap.BilinForm`):
  `LinearMap.BilinForm.wedgeEndo`, `LinearMap.BilinForm.wedgeEndoBilin`,
  `LinearMap.BilinForm.IsSymm.wedgeEndo_skew`, `LinearMap.endoDeriv02`, `LinearMap.endoDeriv13`,
  `LinearMap.endoDeriv02_eq_zero_of_skew`, `LinearMap.endoDeriv13_wedgeEndoBilin`,
  `LinearMap.endoDeriv13_wedgeEndoBilin_eq_zero_of_skew`, `LinearMap.trace_endoDeriv13`.
* **Tachibana tensors, projective curvature & pointwise pseudosymmetry**:
  `LinearMap.BilinForm.tachibana02`, `LinearMap.BilinForm.tachibana13`,
  `LinearMap.BilinForm.tachibana02_self_right`, `LinearMap.BilinForm.tachibana13_wedgeEndoBilin`,
  `LinearMap.scaledProjectiveCurvature`, `LinearMap.projectiveCurvature`,
  `LinearMap.smul_projectiveCurvature`, `LinearMap.projectiveCurvature_eq_zero_iff_scaled`,
  `LinearMap.projectiveCurvature_cyclic_eq_zero`,
  `LinearMap.projectiveCurvature_of_const_curvature`,
  `LinearMap.BilinForm.IsPseudosymmetric13`, `LinearMap.BilinForm.IsPseudosymmetric02`,
  `LinearMap.BilinForm.IsPseudosymmetric13.isPseudosymmetric02_of_trace`,
  `LinearMap.BilinForm.IsPseudosymmetric13.isPseudosymmetric02_innerₗ`,
  `LinearMap.BilinForm.IsPseudosymmetric13.projectiveCurvature`.
* **Smooth manifold theory** (`CovariantDerivative`):
  `CovariantDerivative.scaledProjectiveCurvature`, `CovariantDerivative.projectiveCurvature`,
  `CovariantDerivative.IsProjectivelyFlatAt`, `CovariantDerivative.IsProjectivelyFlat`,
  `CovariantDerivative.IsCurvatureSemiSymmetricAt`, `CovariantDerivative.IsCurvatureSemiSymmetric`,
  `CovariantDerivative.HasParallelCurvature.isCurvatureSemiSymmetric` (Cartan–Szabó integrability),
  `CovariantDerivative.IsPseudosymmetricAt`, `CovariantDerivative.IsPseudosymmetric`,
  `CovariantDerivative.IsRicciPseudosymmetricAt`, `CovariantDerivative.IsRicciPseudosymmetric`,
  `CovariantDerivative.IsProjectivelyPseudosymmetricAt`,
  `CovariantDerivative.IsProjectivelyPseudosymmetric`,
  `CovariantDerivative.IsPseudosymmetric.isRicciPseudosymmetric`,
  `CovariantDerivative.IsPseudosymmetric.isProjectivelyPseudosymmetric`,
  `CovariantDerivative.IsMetricCompatible.isRicciPseudosymmetricAt_of_isPseudosymmetricAt`,
  `CovariantDerivative.IsMetricCompatible.isRicciPseudosymmetric_of_isPseudosymmetric`.
* **Concrete witnesses**:
  `LinearMap.BilinForm.exists_isRicciPseudosymmetric_and_not_isPseudosymmetric` (4D Ricci-flat
  algebraic Weyl tensor on `EuclideanSpace ℝ (Fin 4)`), round spheres `Sⁿ`
  (`TauCeti.isProjectivelyFlat_sphere`, `TauCeti.isCurvatureSemiSymmetric_sphere`,
  `TauCeti.isPseudosymmetric_sphere`), `TauCeti.Nil` (`L = 1 / 4`, not semi-symmetric, not
  projectively flat), and `TauCeti.Nil × ℝ` (neither pseudosymmetric, Ricci-pseudosymmetric, nor
  projectively pseudosymmetric).

## References
* É. Cartan, *Sur une classe remarquable d'espaces de Riemann*, Bull. Soc. Math. France 54 (1926).
* Z. I. Szabó, *Structure theorems on Riemannian spaces satisfying `R(X, Y) · R = 0`*,
  J. Differential Geom. 17 (1982), 531–582.
* R. Deszcz, *On pseudosymmetric spaces*, Bull. Soc. Math. Belg. Sér. A 44 (1992), 1–34.
-/

public section

open Bundle FiberBundle LinearMap.BilinForm Manifold Metric Module VectorField
open LinearMap (BilinForm)
open scoped ContDiff Manifold RealInnerProductSpace TauCeti Topology

noncomputable section

/-! ### Section 1: Metric wedge endomorphisms -/

namespace LinearMap.BilinForm
section WedgeEndo
variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

/-- The metric wedge endomorphism `x ∧_g y` associated to a bilinear form `g` and vectors `x, y`,
acting by `(x ∧_g y) z = g y z • x - g x z • y`. -/
def wedgeEndo (g : BilinForm R V) (x y : V) : V →ₗ[R] V := (g y).smulRight x - (g x).smulRight y

/-- Unfolding identity for `wedgeEndo`. -/
theorem wedgeEndo_def (g : BilinForm R V) (x y : V) :
    g.wedgeEndo x y = (g y).smulRight x - (g x).smulRight y := (rfl)

@[simp, grind =] theorem wedgeEndo_apply (g : BilinForm R V) (x y z : V) :
    g.wedgeEndo x y z = g y z • x - g x z • y := (rfl)

/-- Swapping the two arguments negates the wedge endomorphism: `y ∧_g x = -(x ∧_g y)`. -/
theorem wedgeEndo_swap (g : BilinForm R V) (x y : V) : g.wedgeEndo y x = -g.wedgeEndo x y := by
  ext z; simp only [wedgeEndo_apply, LinearMap.neg_apply, neg_sub]

@[simp, grind =] theorem wedgeEndo_self (g : BilinForm R V) (x : V) : g.wedgeEndo x x = 0 := by
  ext z; simp only [wedgeEndo_apply, LinearMap.zero_apply, sub_self]

@[simp, grind =] theorem wedgeEndo_zero_left (g : BilinForm R V) (y : V) : g.wedgeEndo 0 y = 0 := by
  ext z; simp only [wedgeEndo_apply, map_zero, LinearMap.zero_apply, smul_zero, zero_smul, sub_self]

@[simp, grind =] theorem wedgeEndo_zero_right (g : BilinForm R V) (x : V) :
    g.wedgeEndo x 0 = 0 := by
  ext z; simp only [wedgeEndo_apply, map_zero, LinearMap.zero_apply, zero_smul, smul_zero, sub_self]

/-- Left additivity of `wedgeEndo`. -/
theorem wedgeEndo_add_left (g : BilinForm R V) (x₁ x₂ y : V) :
    g.wedgeEndo (x₁ + x₂) y = g.wedgeEndo x₁ y + g.wedgeEndo x₂ y := by
  ext z; simp only [wedgeEndo_apply, map_add, LinearMap.add_apply, smul_add, add_smul]; abel

/-- Right additivity of `wedgeEndo`. -/
theorem wedgeEndo_add_right (g : BilinForm R V) (x y₁ y₂ : V) :
    g.wedgeEndo x (y₁ + y₂) = g.wedgeEndo x y₁ + g.wedgeEndo x y₂ := by
  ext z; simp only [wedgeEndo_apply, map_add, LinearMap.add_apply, add_smul, smul_add]; abel

@[simp, grind =] theorem wedgeEndo_smul_left (g : BilinForm R V) (c : R) (x y : V) :
    g.wedgeEndo (c • x) y = c • g.wedgeEndo x y := by
  ext z; simp only [wedgeEndo_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_sub,
    smul_smul, mul_comm]

@[simp, grind =] theorem wedgeEndo_smul_right (g : BilinForm R V) (c : R) (x y : V) :
    g.wedgeEndo x (c • y) = c • g.wedgeEndo x y := by
  ext z; simp only [wedgeEndo_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_sub,
    smul_smul, mul_comm]

@[simp, grind =] theorem wedgeEndo_neg_left (g : BilinForm R V) (x y : V) :
    g.wedgeEndo (-x) y = -g.wedgeEndo x y := by
  ext z; simp only [wedgeEndo_apply, map_neg, LinearMap.neg_apply, smul_neg, neg_smul, neg_sub]
  abel

@[simp, grind =] theorem wedgeEndo_neg_right (g : BilinForm R V) (x y : V) :
    g.wedgeEndo x (-y) = -g.wedgeEndo x y := by
  ext z; simp only [wedgeEndo_apply, map_neg, LinearMap.neg_apply, neg_smul, smul_neg, neg_sub]
  abel

@[simp, grind =] theorem wedgeEndo_zero_form (x y : V) : (0 : BilinForm R V).wedgeEndo x y = 0 := by
  ext z; simp only [wedgeEndo_apply, LinearMap.zero_apply, zero_smul, sub_self]

@[simp, grind =] theorem wedgeEndo_smul_form (c : R) (g : BilinForm R V) (x y : V) :
    (c • g).wedgeEndo x y = c • g.wedgeEndo x y := by
  ext z; simp only [wedgeEndo_apply, LinearMap.smul_apply, smul_eq_mul, smul_sub, mul_smul]

/-- The metric wedge endomorphism packaged as a trilinear map `V →ₗ[R] V →ₗ[R] V →ₗ[R] V`. -/
def wedgeEndoBilin (g : BilinForm R V) : V →ₗ[R] V →ₗ[R] V →ₗ[R] V :=
  LinearMap.mk₂ R g.wedgeEndo
    g.wedgeEndo_add_left g.wedgeEndo_smul_left g.wedgeEndo_add_right g.wedgeEndo_smul_right

@[simp, grind =] theorem wedgeEndoBilin_apply (g : BilinForm R V) (x y : V) :
    g.wedgeEndoBilin x y = g.wedgeEndo x y := (rfl)

@[simp, grind =] theorem wedgeEndoBilin_zero : (0 : BilinForm R V).wedgeEndoBilin = 0 := by
  ext x y z; simp

@[simp, grind =] theorem wedgeEndoBilin_smul (c : R) (g : BilinForm R V) :
    (c • g).wedgeEndoBilin = c • g.wedgeEndoBilin := by ext x y z; simp

/-- When `g` is symmetric, every wedge endomorphism `x ∧_g y` is `g`-skew-adjoint:
`g ((x ∧_g y) u) v + g u ((x ∧_g y) v) = 0`. -/
theorem IsSymm.wedgeEndo_skew {g : BilinForm R V} (hg : g.IsSymm) (x y u v : V) :
    g (g.wedgeEndo x y u) v + g u (g.wedgeEndo x y v) = 0 := by
  simp only [wedgeEndo_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul]
  rw [hg.eq u x, hg.eq u y]; ring

/-- Cyclic (first Bianchi) vanishing of `g.wedgeEndoBilin` when `g` is symmetric. -/
theorem IsSymm.wedgeEndoBilin_cyclic {g : BilinForm R V} (hg : g.IsSymm) (u v w : V) :
    g.wedgeEndoBilin u v w + g.wedgeEndoBilin v w u + g.wedgeEndoBilin w u v = 0 := by
  simp only [wedgeEndoBilin_apply, wedgeEndo_apply]; rw [hg.eq w u, hg.eq v u, hg.eq w v]; abel

end WedgeEndo
end LinearMap.BilinForm

/-! ### Section 2: Endomorphism derivation actions on `(0, 2)` and `(1, 3)` tensors -/

namespace LinearMap
section EndoDeriv
variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

/-- Derivation action of an endomorphism `A : V →ₗ[R] V` on a `(0, 2)` tensor `S : BilinForm R V`,
defined by `(A · S)(u, v) = -S (A u) v - S u (A v)`. -/
def endoDeriv02 (A : V →ₗ[R] V) (S : BilinForm R V) : BilinForm R V :=
  -(S ∘ₗ A) - (S.flip ∘ₗ A).flip

/-- Unfolding identity for `endoDeriv02`. -/
theorem endoDeriv02_def (A : V →ₗ[R] V) (S : BilinForm R V) :
    endoDeriv02 A S = -(S ∘ₗ A) - (S.flip ∘ₗ A).flip := (rfl)

@[simp, grind =] theorem endoDeriv02_apply (A : V →ₗ[R] V) (S : BilinForm R V) (u v : V) :
    endoDeriv02 A S u v = -S (A u) v - S u (A v) := (rfl)

@[simp, grind =] theorem endoDeriv02_zero_left (S : BilinForm R V) :
    endoDeriv02 (0 : V →ₗ[R] V) S = 0 := by ext u v; simp

@[simp, grind =] theorem endoDeriv02_zero_right (A : V →ₗ[R] V) :
    endoDeriv02 A (0 : BilinForm R V) = 0 := by ext u v; simp

@[simp, grind =] theorem endoDeriv02_neg (A : V →ₗ[R] V) (S : BilinForm R V) :
    endoDeriv02 (-A) S = -endoDeriv02 A S := by ext u v; simp; abel

@[simp, grind =] theorem endoDeriv02_neg_right (A : V →ₗ[R] V) (S : BilinForm R V) :
    endoDeriv02 A (-S) = -endoDeriv02 A S := by ext u v; simp; abel

/-- Left additivity of `endoDeriv02`. -/
theorem endoDeriv02_add_left (A₁ A₂ : V →ₗ[R] V) (S : BilinForm R V) :
    endoDeriv02 (A₁ + A₂) S = endoDeriv02 A₁ S + endoDeriv02 A₂ S := by ext u v; simp; abel

/-- Right additivity of `endoDeriv02`. -/
theorem endoDeriv02_add_right (A : V →ₗ[R] V) (S₁ S₂ : BilinForm R V) :
    endoDeriv02 A (S₁ + S₂) = endoDeriv02 A S₁ + endoDeriv02 A S₂ := by ext u v; simp; abel

/-- Left subtraction law for `endoDeriv02`. -/
theorem endoDeriv02_sub_left (A₁ A₂ : V →ₗ[R] V) (S : BilinForm R V) :
    endoDeriv02 (A₁ - A₂) S = endoDeriv02 A₁ S - endoDeriv02 A₂ S := by ext u v; simp; abel

/-- Right subtraction law for `endoDeriv02`. -/
theorem endoDeriv02_sub_right (A : V →ₗ[R] V) (S₁ S₂ : BilinForm R V) :
    endoDeriv02 A (S₁ - S₂) = endoDeriv02 A S₁ - endoDeriv02 A S₂ := by ext u v; simp; abel

@[simp, grind =] theorem endoDeriv02_smul_left (c : R) (A : V →ₗ[R] V) (S : BilinForm R V) :
    endoDeriv02 (c • A) S = c • endoDeriv02 A S := by
  ext u v; simp only [endoDeriv02_apply, LinearMap.smul_apply, map_smul, smul_eq_mul]; ring

@[simp, grind =] theorem endoDeriv02_smul_right (c : R) (A : V →ₗ[R] V) (S : BilinForm R V) :
    endoDeriv02 A (c • S) = c • endoDeriv02 A S := by
  ext u v; simp only [endoDeriv02_apply, LinearMap.smul_apply, smul_eq_mul]; ring

/-- Symmetry of a bilinear form is preserved by `endoDeriv02`. -/
theorem endoDeriv02_isSymm (A : V →ₗ[R] V) {S : BilinForm R V} (hS : S.IsSymm) :
    (endoDeriv02 A S).IsSymm := ⟨fun u v ↦ by
  simp only [endoDeriv02_apply]; rw [hS.eq (A u) v, hS.eq u (A v)]; abel⟩

/-- Any `g`-skew-adjoint endomorphism annihilates `g` under the `(0, 2)` derivation action. -/
theorem endoDeriv02_eq_zero_of_skew {A : V →ₗ[R] V} {g : BilinForm R V}
    (hA : ∀ u v, g (A u) v + g u (A v) = 0) : endoDeriv02 A g = 0 := by
  ext u v
  simp only [endoDeriv02_apply, LinearMap.zero_apply, sub_eq_add_neg, ← neg_add, hA u v, neg_zero]

/-- Any `g`-skew-adjoint endomorphism annihilates every scalar multiple `c • g`. -/
theorem endoDeriv02_smul_eq_zero_of_skew {A : V →ₗ[R] V} {g : BilinForm R V}
    (hA : ∀ u v, g (A u) v + g u (A v) = 0) (c : R) : endoDeriv02 A (c • g) = 0 := by
  rw [endoDeriv02_smul_right, endoDeriv02_eq_zero_of_skew hA, smul_zero]

/-- Derivation action of an endomorphism `A : V →ₗ[R] V` on a `(1, 3)` tensor
`T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V`, defined by
`(A · T)(u, v) w = A (T u v w) - T (A u) v w - T u (A v) w - T u v (A w)`. -/
def endoDeriv13 (A : V →ₗ[R] V) (T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) :
    V →ₗ[R] V →ₗ[R] V →ₗ[R] V :=
  T.compr₂ (LinearMap.llcomp R V V V A) - T ∘ₗ A - (T.flip ∘ₗ A).flip -
    T.compr₂ ((LinearMap.llcomp R V V V).flip A)

/-- Unfolding identity for `endoDeriv13`. -/
theorem endoDeriv13_def (A : V →ₗ[R] V) (T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) :
    endoDeriv13 A T = T.compr₂ (LinearMap.llcomp R V V V A) - T ∘ₗ A - (T.flip ∘ₗ A).flip -
      T.compr₂ ((LinearMap.llcomp R V V V).flip A) := (rfl)

@[simp, grind =] theorem endoDeriv13_apply (A : V →ₗ[R] V)
    (T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (u v w : V) :
    endoDeriv13 A T u v w = A (T u v w) - T (A u) v w - T u (A v) w - T u v (A w) := (rfl)

@[simp, grind =] theorem endoDeriv13_zero_left (T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) :
    endoDeriv13 (0 : V →ₗ[R] V) T = 0 := by ext u v w; simp

@[simp, grind =] theorem endoDeriv13_zero_right (A : V →ₗ[R] V) :
    endoDeriv13 A (0 : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) = 0 := by ext u v w; simp

@[simp, grind =] theorem endoDeriv13_neg (A : V →ₗ[R] V) (T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) :
    endoDeriv13 (-A) T = -endoDeriv13 A T := by ext u v w; simp; abel

@[simp, grind =] theorem endoDeriv13_neg_right (A : V →ₗ[R] V) (T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) :
    endoDeriv13 A (-T) = -endoDeriv13 A T := by ext u v w; simp; abel

/-- Left additivity of `endoDeriv13`. -/
theorem endoDeriv13_add_left (A₁ A₂ : V →ₗ[R] V) (T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) :
    endoDeriv13 (A₁ + A₂) T = endoDeriv13 A₁ T + endoDeriv13 A₂ T := by ext u v w; simp; abel

/-- Right additivity of `endoDeriv13`. -/
theorem endoDeriv13_add_right (A : V →ₗ[R] V) (T₁ T₂ : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) :
    endoDeriv13 A (T₁ + T₂) = endoDeriv13 A T₁ + endoDeriv13 A T₂ := by ext u v w; simp; abel

/-- Left subtraction law for `endoDeriv13`. -/
theorem endoDeriv13_sub_left (A₁ A₂ : V →ₗ[R] V) (T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) :
    endoDeriv13 (A₁ - A₂) T = endoDeriv13 A₁ T - endoDeriv13 A₂ T := by ext u v w; simp; abel

/-- Right subtraction law for `endoDeriv13`. -/
theorem endoDeriv13_sub_right (A : V →ₗ[R] V) (T₁ T₂ : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) :
    endoDeriv13 A (T₁ - T₂) = endoDeriv13 A T₁ - endoDeriv13 A T₂ := by ext u v w; simp; abel

@[simp, grind =] theorem endoDeriv13_smul_left (c : R) (A : V →ₗ[R] V)
    (T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) : endoDeriv13 (c • A) T = c • endoDeriv13 A T := by
  ext u v w; simp only [endoDeriv13_apply, LinearMap.smul_apply, map_smul, smul_sub]

@[simp, grind =] theorem endoDeriv13_smul_right (c : R) (A : V →ₗ[R] V)
    (T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) : endoDeriv13 A (c • T) = c • endoDeriv13 A T := by
  ext u v w; simp only [endoDeriv13_apply, LinearMap.smul_apply, map_smul, smul_sub]

/-- The `(1, 3)` derivation action commutes with forming the wedge trilinear tensor of a
`(0, 2)` form: `A · (∧_S) = ∧_{A · S}`. -/
theorem endoDeriv13_wedgeEndoBilin (A : V →ₗ[R] V) (S : BilinForm R V) :
    endoDeriv13 A S.wedgeEndoBilin = (endoDeriv02 A S).wedgeEndoBilin := by
  ext u v w
  simp only [endoDeriv13_apply, wedgeEndoBilin_apply, wedgeEndo_apply, endoDeriv02_apply,
    map_sub, map_smul, sub_smul, neg_smul]; abel

/-- Any `g`-skew-adjoint endomorphism annihilates the metric wedge tensor `g.wedgeEndoBilin`. -/
theorem endoDeriv13_wedgeEndoBilin_eq_zero_of_skew {A : V →ₗ[R] V} {g : BilinForm R V}
    (hA : ∀ u v, g (A u) v + g u (A v) = 0) : endoDeriv13 A g.wedgeEndoBilin = 0 := by
  rw [endoDeriv13_wedgeEndoBilin, endoDeriv02_eq_zero_of_skew hA, wedgeEndoBilin_zero]

/-- **Trace-contraction compatibility of endomorphism derivations**: contracting the first slot of
`A · T` yields `A · S`, where `S(u, v) = tr(w ↦ T w u v)`. -/
theorem trace_endoDeriv13 (A : V →ₗ[R] V) (T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V)
    (S : BilinForm R V) (hS : ∀ u v, S u v = LinearMap.trace R V ((T.flip u).flip v)) (u v : V) :
    LinearMap.trace R V (((endoDeriv13 A T).flip u).flip v) = endoDeriv02 A S u v := by
  let F : V →ₗ[R] V := (T.flip u).flip v
  have hmap : ((endoDeriv13 A T).flip u).flip v =
      A * F - F * A - (T.flip (A u)).flip v - (T.flip u).flip (A v) := by
    ext w; simp [F, endoDeriv13_apply]
  rw [hmap, map_sub, map_sub, map_sub, LinearMap.trace_mul_comm R A F, sub_self, zero_sub,
    ← hS (A u) v, ← hS u (A v), endoDeriv02_apply]

end EndoDeriv
end LinearMap

/-! ### Section 3: Tachibana tensors `Q(g, S)` and `Q(g, T)` -/

namespace LinearMap.BilinForm
section Tachibana
variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

/-- The Tachibana tensor `Q(g, S)` of a bilinear form `S` with respect to `g`:
`Q(g, S)(u, v; x, y) = ((x ∧_g y) · S)(u, v)`. -/
def tachibana02 (g S : BilinForm R V) (x y : V) : BilinForm R V :=
  LinearMap.endoDeriv02 (g.wedgeEndo x y) S

/-- Unfolding identity for `tachibana02`. -/
theorem tachibana02_def (g S : BilinForm R V) (x y : V) :
    g.tachibana02 S x y = LinearMap.endoDeriv02 (g.wedgeEndo x y) S := (rfl)

@[simp, grind =] theorem tachibana02_apply (g S : BilinForm R V) (x y u v : V) :
    g.tachibana02 S x y u v =
      g x u * S y v - g y u * S x v + (g x v * S u y - g y v * S u x) := by
  simp only [tachibana02_def, LinearMap.endoDeriv02_apply, wedgeEndo_apply, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; ring

@[simp, grind =] theorem tachibana02_self (g S : BilinForm R V) (x : V) :
    g.tachibana02 S x x = 0 := by
  rw [tachibana02_def, wedgeEndo_self, LinearMap.endoDeriv02_zero_left]

/-- Skew-symmetry of `tachibana02` in `x` and `y`. -/
theorem tachibana02_swap (g S : BilinForm R V) (x y : V) :
    g.tachibana02 S y x = -g.tachibana02 S x y := by
  rw [tachibana02_def, wedgeEndo_swap, LinearMap.endoDeriv02_neg, ← tachibana02_def]

@[simp, grind =] theorem tachibana02_zero_right (g : BilinForm R V) (x y : V) :
    g.tachibana02 0 x y = 0 := by rw [tachibana02_def, LinearMap.endoDeriv02_zero_right]

/-- Linearity of `tachibana02` in the bilinear form `S`. -/
theorem tachibana02_add_right (g S₁ S₂ : BilinForm R V) (x y : V) :
    g.tachibana02 (S₁ + S₂) x y = g.tachibana02 S₁ x y + g.tachibana02 S₂ x y := by
  rw [tachibana02_def, LinearMap.endoDeriv02_add_right, ← tachibana02_def, ← tachibana02_def]

@[simp, grind =] theorem tachibana02_smul_right (g : BilinForm R V) (c : R) (S : BilinForm R V)
    (x y : V) : g.tachibana02 (c • S) x y = c • g.tachibana02 S x y := by
  rw [tachibana02_def, LinearMap.endoDeriv02_smul_right, ← tachibana02_def]

/-- When `g` is symmetric, the Tachibana tensor `Q(g, g)` vanishes identically. -/
theorem tachibana02_self_right {g : BilinForm R V} (hg : g.IsSymm) (x y : V) :
    g.tachibana02 g x y = 0 :=
  LinearMap.endoDeriv02_eq_zero_of_skew (hg.wedgeEndo_skew x y)

/-- The Tachibana tensor `Q(g, T)` of a `(1, 3)` tensor `T` with respect to `g`:
`Q(g, T)(u, v; x, y) w = ((x ∧_g y) · T)(u, v) w`. -/
def tachibana13 (g : BilinForm R V) (T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (x y : V) :
    V →ₗ[R] V →ₗ[R] V →ₗ[R] V :=
  LinearMap.endoDeriv13 (g.wedgeEndo x y) T

/-- Unfolding identity for `tachibana13`. -/
theorem tachibana13_def (g : BilinForm R V) (T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (x y : V) :
    g.tachibana13 T x y = LinearMap.endoDeriv13 (g.wedgeEndo x y) T := (rfl)

@[simp, grind =] theorem tachibana13_apply (g : BilinForm R V)
    (T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (x y u v w : V) :
    g.tachibana13 T x y u v w =
      (g y (T u v w) • x - g x (T u v w) • y) - (g y u • T x v w - g x u • T y v w) -
        (g y v • T u x w - g x v • T u y w) - (g y w • T u v x - g x w • T u v y) := by
  simp only [tachibana13_def, LinearMap.endoDeriv13_apply, wedgeEndo_apply, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply]

@[simp, grind =] theorem tachibana13_self (g : BilinForm R V)
    (T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (x : V) : g.tachibana13 T x x = 0 := by
  rw [tachibana13_def, wedgeEndo_self, LinearMap.endoDeriv13_zero_left]

/-- Skew-symmetry of `tachibana13` in `x` and `y`. -/
theorem tachibana13_swap (g : BilinForm R V) (T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (x y : V) :
    g.tachibana13 T y x = -g.tachibana13 T x y := by
  rw [tachibana13_def, wedgeEndo_swap, LinearMap.endoDeriv13_neg, ← tachibana13_def]

@[simp, grind =] theorem tachibana13_zero_right (g : BilinForm R V) (x y : V) :
    g.tachibana13 0 x y = 0 := by rw [tachibana13_def, LinearMap.endoDeriv13_zero_right]

/-- Linearity of `tachibana13` in the `(1, 3)` tensor `T`. -/
theorem tachibana13_add_right (g : BilinForm R V) (T₁ T₂ : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (x y : V) :
    g.tachibana13 (T₁ + T₂) x y = g.tachibana13 T₁ x y + g.tachibana13 T₂ x y := by
  rw [tachibana13_def, LinearMap.endoDeriv13_add_right, ← tachibana13_def, ← tachibana13_def]

@[simp, grind =] theorem tachibana13_smul_right (g : BilinForm R V) (c : R)
    (T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (x y : V) :
    g.tachibana13 (c • T) x y = c • g.tachibana13 T x y := by
  rw [tachibana13_def, LinearMap.endoDeriv13_smul_right, ← tachibana13_def]

/-- When `g` is symmetric, the Tachibana tensor `Q(g, ∧_g)` vanishes identically. -/
theorem tachibana13_wedgeEndoBilin {g : BilinForm R V} (hg : g.IsSymm) (x y : V) :
    g.tachibana13 g.wedgeEndoBilin x y = 0 :=
  LinearMap.endoDeriv13_wedgeEndoBilin_eq_zero_of_skew (hg.wedgeEndo_skew x y)

end Tachibana
end LinearMap.BilinForm

/-! ### Section 4: Pointwise projective curvature tensor -/

namespace LinearMap
section ScaledProjective
variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

/-- The division-free scaled projective curvature tensor `(n - 1) Rm - ∧_S`, acting by
`(u, v, w) ↦ (n - 1) • Rm u v w - (S v w • u - S u w • v)`. -/
def scaledProjectiveCurvature (n : R) (Rm : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (S : BilinForm R V) :
    V →ₗ[R] V →ₗ[R] V →ₗ[R] V :=
  (n - 1) • Rm - S.wedgeEndoBilin

/-- Unfolding identity for `scaledProjectiveCurvature`. -/
theorem scaledProjectiveCurvature_def (n : R) (Rm : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (S : BilinForm R V) :
    scaledProjectiveCurvature n Rm S = (n - 1) • Rm - S.wedgeEndoBilin := (rfl)

@[simp, grind =] theorem scaledProjectiveCurvature_apply (n : R)
    (Rm : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (S : BilinForm R V) (u v w : V) :
    scaledProjectiveCurvature n Rm S u v w = (n - 1) • Rm u v w - (S v w • u - S u w • v) := (rfl)

/-- Skew-symmetry of `scaledProjectiveCurvature` in its first two arguments. -/
theorem scaledProjectiveCurvature_swap (n : R) {Rm : V →ₗ[R] V →ₗ[R] V →ₗ[R] V}
    (hRm : ∀ u v, Rm v u = -Rm u v) (S : BilinForm R V) (u v : V) :
    scaledProjectiveCurvature n Rm S v u = -scaledProjectiveCurvature n Rm S u v := by
  ext w; simp only [scaledProjectiveCurvature_apply, hRm u v, LinearMap.neg_apply, smul_neg]; abel

/-- First Bianchi identity for `scaledProjectiveCurvature` when `Rm` satisfies first Bianchi and
`S` is symmetric. -/
theorem scaledProjectiveCurvature_cyclic_eq_zero (n : R) {Rm : V →ₗ[R] V →ₗ[R] V →ₗ[R] V}
    (hBianchi : ∀ u v w, Rm u v w + Rm v w u + Rm w u v = 0)
    {S : BilinForm R V} (hS : S.IsSymm) (u v w : V) :
    scaledProjectiveCurvature n Rm S u v w + scaledProjectiveCurvature n Rm S v w u +
      scaledProjectiveCurvature n Rm S w u v = 0 := by
  have hsum :
      scaledProjectiveCurvature n Rm S u v w + scaledProjectiveCurvature n Rm S v w u +
        scaledProjectiveCurvature n Rm S w u v =
      (n - 1) • (Rm u v w + Rm v w u + Rm w u v) -
        (S.wedgeEndoBilin u v w + S.wedgeEndoBilin v w u + S.wedgeEndoBilin w u v) := by
    simp only [scaledProjectiveCurvature_apply, wedgeEndoBilin_apply, wedgeEndo_apply, smul_add]
    abel
  rw [hsum, hBianchi u v w, hS.wedgeEndoBilin_cyclic u v w, smul_zero, sub_self]

/-- A constant-curvature tensor `Rm = κ • ∧_g` with `S = ((n - 1) * κ) • g` has vanishing
`scaledProjectiveCurvature`. -/
theorem scaledProjectiveCurvature_of_const_curvature (n κ : R) (g : BilinForm R V) :
    scaledProjectiveCurvature n (κ • g.wedgeEndoBilin) (((n - 1) * κ) • g) = 0 := by
  rw [scaledProjectiveCurvature_def, wedgeEndoBilin_smul, smul_smul, sub_self]

/-- Endomorphism derivation of `scaledProjectiveCurvature`. -/
theorem endoDeriv13_scaledProjectiveCurvature (A : V →ₗ[R] V) (n : R)
    (Rm : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (S : BilinForm R V) :
    endoDeriv13 A (scaledProjectiveCurvature n Rm S) =
      (n - 1) • endoDeriv13 A Rm - (endoDeriv02 A S).wedgeEndoBilin := by
  rw [scaledProjectiveCurvature_def, endoDeriv13_sub_right, endoDeriv13_smul_right,
    endoDeriv13_wedgeEndoBilin]

end ScaledProjective

section Projective
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The pointwise Weyl projective curvature tensor `Rm - (n - 1)⁻¹ • ∧_S`, acting by
`(u, v, w) ↦ Rm u v w - (n - 1)⁻¹ • (S v w • u - S u w • v)`. Guard with `n - 1 ≠ 0`
(`smul_projectiveCurvature`) or use the division-free `scaledProjectiveCurvature`. -/
def projectiveCurvature (n : K) (Rm : V →ₗ[K] V →ₗ[K] V →ₗ[K] V) (S : BilinForm K V) :
    V →ₗ[K] V →ₗ[K] V →ₗ[K] V :=
  Rm - (n - 1)⁻¹ • S.wedgeEndoBilin

/-- Unfolding identity for `projectiveCurvature`. -/
theorem projectiveCurvature_def (n : K) (Rm : V →ₗ[K] V →ₗ[K] V →ₗ[K] V) (S : BilinForm K V) :
    projectiveCurvature n Rm S = Rm - (n - 1)⁻¹ • S.wedgeEndoBilin := (rfl)

@[simp, grind =] theorem projectiveCurvature_apply (n : K) (Rm : V →ₗ[K] V →ₗ[K] V →ₗ[K] V)
    (S : BilinForm K V) (u v w : V) :
    projectiveCurvature n Rm S u v w = Rm u v w - (n - 1)⁻¹ • (S v w • u - S u w • v) := (rfl)

/-- Clearing `(n - 1)⁻¹` recovers `scaledProjectiveCurvature` whenever `n - 1 ≠ 0`. -/
theorem smul_projectiveCurvature {n : K} (hn : n - 1 ≠ 0) (Rm : V →ₗ[K] V →ₗ[K] V →ₗ[K] V)
    (S : BilinForm K V) :
    (n - 1) • projectiveCurvature n Rm S = scaledProjectiveCurvature n Rm S := by
  rw [projectiveCurvature_def, scaledProjectiveCurvature_def, smul_sub, smul_smul,
    mul_inv_cancel₀ hn, one_smul]

/-- For `n - 1 ≠ 0`, vanishing of `projectiveCurvature` is equivalent to vanishing of
`scaledProjectiveCurvature`. -/
theorem projectiveCurvature_eq_zero_iff_scaled {n : K} (hn : n - 1 ≠ 0)
    (Rm : V →ₗ[K] V →ₗ[K] V →ₗ[K] V) (S : BilinForm K V) :
    projectiveCurvature n Rm S = 0 ↔ scaledProjectiveCurvature n Rm S = 0 := by
  rw [← smul_projectiveCurvature hn, smul_eq_zero]; simp [hn]

/-- Skew-symmetry of `projectiveCurvature` in its first two arguments. -/
theorem projectiveCurvature_swap (n : K) {Rm : V →ₗ[K] V →ₗ[K] V →ₗ[K] V}
    (hRm : ∀ u v, Rm v u = -Rm u v) (S : BilinForm K V) (u v : V) :
    projectiveCurvature n Rm S v u = -projectiveCurvature n Rm S u v := by
  ext w; simp only [projectiveCurvature_apply, hRm u v, LinearMap.neg_apply, smul_sub]; abel

/-- First Bianchi identity for `projectiveCurvature` when `Rm` satisfies first Bianchi and `S` is
symmetric. -/
theorem projectiveCurvature_cyclic_eq_zero (n : K) {Rm : V →ₗ[K] V →ₗ[K] V →ₗ[K] V}
    (hBianchi : ∀ u v w, Rm u v w + Rm v w u + Rm w u v = 0)
    {S : BilinForm K V} (hS : S.IsSymm) (u v w : V) :
    projectiveCurvature n Rm S u v w + projectiveCurvature n Rm S v w u +
      projectiveCurvature n Rm S w u v = 0 := by
  have hsum :
      projectiveCurvature n Rm S u v w + projectiveCurvature n Rm S v w u +
        projectiveCurvature n Rm S w u v =
      (Rm u v w + Rm v w u + Rm w u v) -
        (n - 1)⁻¹ • (S.wedgeEndoBilin u v w + S.wedgeEndoBilin v w u + S.wedgeEndoBilin w u v) := by
    simp only [projectiveCurvature_apply, wedgeEndoBilin_apply, wedgeEndo_apply, smul_add]; abel
  rw [hsum, hBianchi u v w, hS.wedgeEndoBilin_cyclic u v w, smul_zero, sub_self]

/-- A constant-curvature tensor `Rm = κ • ∧_g` with `S = ((n - 1) * κ) • g` and `n - 1 ≠ 0` is
projectively flat. -/
theorem projectiveCurvature_of_const_curvature {n : K} (hn : n - 1 ≠ 0) (κ : K)
    (g : BilinForm K V) :
    projectiveCurvature n (κ • g.wedgeEndoBilin) (((n - 1) * κ) • g) = 0 :=
  (projectiveCurvature_eq_zero_iff_scaled hn _ _).mpr
    (scaledProjectiveCurvature_of_const_curvature n κ g)

/-- Endomorphism derivation of `projectiveCurvature`. -/
theorem endoDeriv13_projectiveCurvature (A : V →ₗ[K] V) (n : K)
    (Rm : V →ₗ[K] V →ₗ[K] V →ₗ[K] V) (S : BilinForm K V) :
    endoDeriv13 A (projectiveCurvature n Rm S) =
      endoDeriv13 A Rm - (n - 1)⁻¹ • (endoDeriv02 A S).wedgeEndoBilin := by
  rw [projectiveCurvature_def, endoDeriv13_sub_right, endoDeriv13_smul_right,
    endoDeriv13_wedgeEndoBilin]

end Projective
end LinearMap

/-! ### Section 5: Pointwise Deszcz pseudosymmetry -/

namespace LinearMap.BilinForm
section Pseudosymmetry
variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

/-- Pointwise Deszcz pseudosymmetry of a `(1, 3)` tensor `T` with respect to `Rm` and `g` with
factor `L`: `Rm(x, y) · T = L • Q(g, T)(·; x, y)`. -/
def IsPseudosymmetric13 (g : BilinForm R V) (Rm T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (L : R) : Prop :=
  ∀ x y : V, LinearMap.endoDeriv13 (Rm x y) T = L • g.tachibana13 T x y

theorem isPseudosymmetric13_iff (g : BilinForm R V) (Rm T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (L : R) :
    g.IsPseudosymmetric13 Rm T L ↔
      ∀ x y : V, LinearMap.endoDeriv13 (Rm x y) T = L • g.tachibana13 T x y := Iff.rfl

/-- Pointwise Deszcz pseudosymmetry of a `(0, 2)` tensor `S` with respect to `Rm` and `g` with
factor `L`: `Rm(x, y) · S = L • Q(g, S)(·; x, y)`. -/
def IsPseudosymmetric02 (g : BilinForm R V) (Rm : V →ₗ[R] V →ₗ[R] V →ₗ[R] V)
    (S : BilinForm R V) (L : R) : Prop :=
  ∀ x y : V, LinearMap.endoDeriv02 (Rm x y) S = L • g.tachibana02 S x y

theorem isPseudosymmetric02_iff (g : BilinForm R V) (Rm : V →ₗ[R] V →ₗ[R] V →ₗ[R] V)
    (S : BilinForm R V) (L : R) :
    g.IsPseudosymmetric02 Rm S L ↔
      ∀ x y : V, LinearMap.endoDeriv02 (Rm x y) S = L • g.tachibana02 S x y := Iff.rfl

/-- The zero `(1, 3)` tensor is `(1, 3)`-pseudosymmetric for every factor `L`. -/
theorem isPseudosymmetric13_zero (g : BilinForm R V) (Rm : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (L : R) :
    g.IsPseudosymmetric13 Rm 0 L := fun x y ↦ by simp [tachibana13_zero_right]

/-- The zero `(0, 2)` tensor is `(0, 2)`-pseudosymmetric for every factor `L`. -/
theorem isPseudosymmetric02_zero (g : BilinForm R V) (Rm : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (L : R) :
    g.IsPseudosymmetric02 Rm 0 L := fun x y ↦ by simp [tachibana02_zero_right]

/-- **Contraction preserves Deszcz pseudosymmetry**: if `T` is `(1, 3)`-pseudosymmetric with
respect to `Rm`, `g`, and `L`, then its Ricci contraction `S(u, v) = tr(w ↦ T w u v)` is
`(0, 2)`-pseudosymmetric with the same factor `L`. -/
theorem IsPseudosymmetric13.isPseudosymmetric02_of_trace {g : BilinForm R V}
    {Rm T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V} {L : R}
    (h : g.IsPseudosymmetric13 Rm T L) (S : BilinForm R V)
    (hS : ∀ u v, S u v = LinearMap.trace R V ((T.flip u).flip v)) :
    g.IsPseudosymmetric02 Rm S L := by
  intro x y; ext u v
  rw [← LinearMap.trace_endoDeriv13 (Rm x y) T S hS u v, h x y]
  have hflip : ((L • g.tachibana13 T x y).flip u).flip v =
      L • ((g.tachibana13 T x y).flip u).flip v := by ext w; rfl
  rw [hflip, map_smul, tachibana13_def,
    LinearMap.trace_endoDeriv13 (g.wedgeEndo x y) T S hS u v, ← tachibana02_def,
    LinearMap.smul_apply, LinearMap.smul_apply]

end Pseudosymmetry

section PseudosymmetryField
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- If both `Rm` and `S` are pseudosymmetric with the same factor `L`, then
`LinearMap.projectiveCurvature n Rm S` is also pseudosymmetric with factor `L`. -/
theorem IsPseudosymmetric13.projectiveCurvature {g : BilinForm K V}
    {Rm : V →ₗ[K] V →ₗ[K] V →ₗ[K] V} {S : BilinForm K V} {L : K} (n : K)
    (hR : g.IsPseudosymmetric13 Rm Rm L) (hS : g.IsPseudosymmetric02 Rm S L) :
    g.IsPseudosymmetric13 Rm (LinearMap.projectiveCurvature n Rm S) L := by
  intro x y
  rw [LinearMap.endoDeriv13_projectiveCurvature, hR x y, hS x y, tachibana13_def, tachibana13_def,
    tachibana02_def, LinearMap.endoDeriv13_projectiveCurvature, wedgeEndoBilin_smul, smul_sub,
    smul_comm L (n - 1)⁻¹]

end PseudosymmetryField

section PseudosymmetryInner
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- On a finite-dimensional real inner product space `W`, if `Ric(u, v) = tr(w ↦ Rm w u v)`, then
`Ric(u, v) = ∑ i, ⟪b i, Rm (b i) u v⟫` in the standard orthonormal basis `b`, and
`(1, 3)`-pseudosymmetry of `Rm` implies `(0, 2)`-pseudosymmetry of `Ric` with factor `L`. -/
theorem IsPseudosymmetric13.isPseudosymmetric02_innerₗ
    {Rm : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W} {Ric : BilinForm ℝ W} {L : ℝ}
    (hRic : ∀ u v : W, Ric u v = LinearMap.trace ℝ W ((Rm.flip u).flip v))
    (h : BilinForm.IsPseudosymmetric13 (innerₗ W) Rm Rm L) :
    (∀ u v : W, Ric u v =
      ∑ i, ⟪stdOrthonormalBasis ℝ W i, Rm (stdOrthonormalBasis ℝ W i) u v⟫) ∧
    BilinForm.IsPseudosymmetric02 (innerₗ W) Rm Ric L :=
  ⟨fun u v ↦ by rw [hRic u v, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ W)]; rfl,
    h.isPseudosymmetric02_of_trace Ric hRic⟩

end PseudosymmetryInner
end LinearMap.BilinForm

/-! ### Section 6: Projective curvature on smooth manifolds -/

namespace CovariantDerivative
section ProjectiveManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

section ExplicitCov
variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- The division-free scaled projective curvature tensor `(n - 1) R_x - ∧_{Ric_x}` at `x`. -/
def scaledProjectiveCurvature (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  LinearMap.scaledProjectiveCurvature (Module.finrank ℝ E : ℝ)
    (cov.curvatureTensor x) (cov.ricciTensor x)

/-- Unfolding identity for `CovariantDerivative.scaledProjectiveCurvature`. -/
theorem scaledProjectiveCurvature_def (x : M) :
    cov.scaledProjectiveCurvature x = LinearMap.scaledProjectiveCurvature (Module.finrank ℝ E : ℝ)
      (cov.curvatureTensor x) (cov.ricciTensor x) := (rfl)

@[simp, grind =] theorem scaledProjectiveCurvature_apply (x : M) (u v w : TangentSpace I x) :
    cov.scaledProjectiveCurvature x u v w =
      ((Module.finrank ℝ E : ℝ) - 1) • cov.curvatureTensor x u v w -
        (cov.ricciTensor x v w • u - cov.ricciTensor x u w • v) := (rfl)

/-- The Weyl projective curvature tensor of a smooth connection at `x`:
`P(u, v) w = R(u, v) w - (n - 1)⁻¹ • (Ric(v, w) u - Ric(u, w) v)`. -/
def projectiveCurvature (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  LinearMap.projectiveCurvature (Module.finrank ℝ E : ℝ)
    (cov.curvatureTensor x) (cov.ricciTensor x)

/-- Unfolding identity for `CovariantDerivative.projectiveCurvature`. -/
theorem projectiveCurvature_def (x : M) :
    cov.projectiveCurvature x = LinearMap.projectiveCurvature (Module.finrank ℝ E : ℝ)
      (cov.curvatureTensor x) (cov.ricciTensor x) := (rfl)

@[simp, grind =] theorem projectiveCurvature_apply (x : M) (u v w : TangentSpace I x) :
    cov.projectiveCurvature x u v w =
      cov.curvatureTensor x u v w - ((Module.finrank ℝ E : ℝ) - 1)⁻¹ •
        (cov.ricciTensor x v w • u - cov.ricciTensor x u w • v) := (rfl)

/-- Clearing `(finrank ℝ E - 1)⁻¹` recovers `scaledProjectiveCurvature` when `finrank ℝ E ≠ 1`. -/
theorem smul_projectiveCurvature (hdim : Module.finrank ℝ E ≠ 1) (x : M) :
    ((Module.finrank ℝ E : ℝ) - 1) • cov.projectiveCurvature x =
      cov.scaledProjectiveCurvature x :=
  LinearMap.smul_projectiveCurvature (sub_ne_zero.mpr (by exact_mod_cast hdim)) _ _

/-- For `finrank ℝ E ≠ 1`, vanishing of `projectiveCurvature` is equivalent to vanishing of
`scaledProjectiveCurvature`. -/
theorem projectiveCurvature_eq_zero_iff_scaled (hdim : Module.finrank ℝ E ≠ 1) (x : M) :
    cov.projectiveCurvature x = 0 ↔ cov.scaledProjectiveCurvature x = 0 :=
  LinearMap.projectiveCurvature_eq_zero_iff_scaled (sub_ne_zero.mpr (by exact_mod_cast hdim)) _ _

/-- Skew-symmetry of `cov.projectiveCurvature x` in its first two tangent arguments. -/
theorem projectiveCurvature_swap (x : M) (u v : TangentSpace I x) :
    cov.projectiveCurvature x v u = -cov.projectiveCurvature x u v :=
  LinearMap.projectiveCurvature_swap _ (fun a b ↦ cov.curvatureTensor_antisymm x b a) _ u v

/-- A connection on a manifold of dimension at most `1` has vanishing projective curvature. -/
theorem projectiveCurvature_eq_zero_of_finrank_le_one (hdim : Module.finrank ℝ E ≤ 1) (x : M) :
    cov.projectiveCurvature x = 0 := by
  ext u v w
  have hR : cov.curvatureTensor x = 0 := cov.curvatureTensor_eq_zero_of_finrank_le_one x
    (by simpa only [TauCeti.finrank_tangentSpace] using hdim)
  simp [projectiveCurvature_apply, hR]

/-- A smooth connection on the tangent bundle is **projectively flat at `x`** if `P_x = 0`. -/
def IsProjectivelyFlatAt (x : M) : Prop := cov.projectiveCurvature x = 0

theorem isProjectivelyFlatAt_iff (x : M) :
    cov.IsProjectivelyFlatAt x ↔ cov.projectiveCurvature x = 0 := Iff.rfl

/-- A smooth connection on the tangent bundle is **projectively flat** if `P_x = 0` everywhere. -/
def IsProjectivelyFlat : Prop := ∀ x : M, cov.IsProjectivelyFlatAt x

theorem isProjectivelyFlat_iff :
    cov.IsProjectivelyFlat ↔ ∀ x : M, cov.projectiveCurvature x = 0 := Iff.rfl

/-- A pointwise constant-curvature form `R(w, u) v = κ (⟪u, v⟫ w - ⟪w, v⟫ u)` is projectively
flat at `x` in every dimension. -/
theorem isProjectivelyFlatAt_of_curvatureTensor_eq_smul_inner_sub
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (x : M) (κ : ℝ)
    (h : ∀ w u v : TangentSpace I x,
      cov.curvatureTensor x w u v = κ • (⟪u, v⟫ • w - ⟪w, v⟫ • u)) :
    cov.IsProjectivelyFlatAt x := by
  by_cases hdim : Module.finrank ℝ E = 1
  · exact cov.projectiveCurvature_eq_zero_of_finrank_le_one hdim.le x
  · rw [isProjectivelyFlatAt_iff, cov.projectiveCurvature_eq_zero_iff_scaled hdim]
    have hR : cov.curvatureTensor x =
        κ • BilinForm.wedgeEndoBilin (innerₗ (TangentSpace I x)) := by
      ext w u v; simpa [wedgeEndo_apply] using h w u v
    have hS : cov.ricciTensor x =
        (((Module.finrank ℝ E : ℝ) - 1) * κ) • innerₗ (TangentSpace I x) := by
      rw [cov.ricciTensor_eq_of_curvatureTensor_eq_smul_inner_sub x κ h,
        TauCeti.finrank_tangentSpace]
    rw [scaledProjectiveCurvature_def, hR, hS]
    exact LinearMap.scaledProjectiveCurvature_of_const_curvature _ κ _

end ExplicitCov

section ImplicitCov
variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov ∞]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]

/-- First Bianchi identity for `cov.projectiveCurvature` of a metric-compatible torsion-free
connection. -/
theorem IsMetricCompatible.projectiveCurvature_cyclic_eq_zero
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (ht : cov.torsion = 0) (x : M) (u v w : TangentSpace I x) :
    cov.projectiveCurvature x u v w + cov.projectiveCurvature x v w u +
      cov.projectiveCurvature x w u v = 0 :=
  LinearMap.projectiveCurvature_cyclic_eq_zero _ (cov.curvatureTensor_cyclic_eq_zero ht x)
    (BilinForm.isSymm_iff.mpr (IsMetricCompatible.ricciTensor_isSymm (cov := cov) hcov ht x)) u v w

/-- Constant sectional curvature at `x` implies projective flatness at `x`. -/
theorem HasSectionalCurvatureAt.isProjectivelyFlatAt
    {hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov}
    {x : M} {κ : ℝ} (h : cov.HasSectionalCurvatureAt hcov x κ) (ht : cov.torsion = 0) :
    cov.IsProjectivelyFlatAt x :=
  cov.isProjectivelyFlatAt_of_curvatureTensor_eq_smul_inner_sub x κ
    (h.curvatureTensor_eq_smul_inner_sub ht)

/-- Constant sectional curvature implies global projective flatness. -/
theorem HasConstantSectionalCurvature.isProjectivelyFlat
    {hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov}
    {κ : ℝ} (h : cov.HasConstantSectionalCurvature hcov κ) (ht : cov.torsion = 0) :
    cov.IsProjectivelyFlat :=
  fun x ↦ (h.hasSectionalCurvatureAt x).isProjectivelyFlatAt ht

end ImplicitCov
end ProjectiveManifold

/-! ### Section 7: Curvature semi-symmetry, Cartan–Szabó integrability, and Deszcz pseudosymmetry -/

section CurvatureSemiSymmetry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

section ExplicitCov
variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- A smooth connection on the tangent bundle is **curvature semi-symmetric at `x`** if
`R(u, v) · R = 0` at `x` for all `u, v ∈ T_x M`. -/
def IsCurvatureSemiSymmetricAt (x : M) : Prop :=
  ∀ u v : TangentSpace I x,
    LinearMap.endoDeriv13 (cov.curvatureTensor x u v) (cov.curvatureTensor x) = 0

theorem isCurvatureSemiSymmetricAt_iff (x : M) :
    cov.IsCurvatureSemiSymmetricAt x ↔ ∀ u v : TangentSpace I x,
      LinearMap.endoDeriv13 (cov.curvatureTensor x u v) (cov.curvatureTensor x) = 0 := Iff.rfl

/-- A smooth connection on the tangent bundle is **curvature semi-symmetric** if `R · R = 0`
everywhere on `M`. -/
def IsCurvatureSemiSymmetric : Prop := ∀ x : M, cov.IsCurvatureSemiSymmetricAt x

theorem isCurvatureSemiSymmetric_iff :
    cov.IsCurvatureSemiSymmetric ↔ ∀ x : M, cov.IsCurvatureSemiSymmetricAt x := Iff.rfl

end ExplicitCov

section ImplicitCov
variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov ∞]

/-- **Cartan–Szabó integrability theorem**: every smooth connection with parallel curvature
(`∇R = 0`) is curvature semi-symmetric (`R · R = 0`). No metric or torsion hypothesis is needed. -/
theorem HasParallelCurvature.isCurvatureSemiSymmetric
    (h : cov.HasParallelCurvature) : cov.IsCurvatureSemiSymmetric := by
  have hpar := cov.hasParallelCurvature_iff_curvatureOperator.mp h
  intro x u v; ext y z w
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ y
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hsecond : ∀ {A B : Π p : M, TangentSpace I p}, CMDiff ∞ (T% A) → CMDiff ∞ (T% B) →
      cov (fun p ↦ cov (cov.curvatureOperator Y Z W) p (B p)) x (A x) =
        cov.curvatureTensor x (cov (fun q ↦ cov Y q (B q)) x (A x)) (Z x) (W x) +
        cov.curvatureTensor x (cov Y x (B x)) (cov Z x (A x)) (W x) +
        cov.curvatureTensor x (cov Y x (B x)) (Z x) (cov W x (A x)) +
        (cov.curvatureTensor x (cov Y x (A x)) (cov Z x (B x)) (W x) +
        cov.curvatureTensor x (Y x) (cov (fun q ↦ cov Z q (B q)) x (A x)) (W x) +
        cov.curvatureTensor x (Y x) (cov Z x (B x)) (cov W x (A x))) +
        (cov.curvatureTensor x (cov Y x (A x)) (Z x) (cov W x (B x)) +
        cov.curvatureTensor x (Y x) (cov Z x (A x)) (cov W x (B x)) +
        cov.curvatureTensor x (Y x) (Z x) (cov (fun q ↦ cov W q (B q)) x (A x))) := by
    intro A B hA hB
    have hBY := cov.contMDiff_apply hB hY; have hBZ := cov.contMDiff_apply hB hZ
    have hBW := cov.contMDiff_apply hB hW; have hAY := cov.contMDiff_apply hA hY
    have hAZ := cov.contMDiff_apply hA hZ; have hAW := cov.contMDiff_apply hA hW
    have h1 := cov.contMDiff_curvatureOperator hBY hZ hW
    have h2 := cov.contMDiff_curvatureOperator hY hBZ hW
    have h3 := cov.contMDiff_curvatureOperator hY hZ hBW
    have hfun : (fun p ↦ cov (cov.curvatureOperator Y Z W) p (B p)) =
        (cov.curvatureOperator (fun q ↦ cov Y q (B q)) Z W +
          cov.curvatureOperator Y (fun q ↦ cov Z q (B q)) W) +
          cov.curvatureOperator Y Z (fun q ↦ cov W q (B q)) := by
      funext p; exact hpar hB hY hZ hW p
    rw [hfun,
      cov.isCovariantDerivativeOnUniv.add
        ((h1.add_section h2).mdifferentiableAt (by simp)) (h3.mdifferentiableAt (by simp)),
      cov.isCovariantDerivativeOnUniv.add
        (h1.mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp))]
    simp only [_root_.add_apply]
    rw [hpar hA hBY hZ hW x, hpar hA hY hBZ hW x, hpar hA hY hZ hBW x,
      ← cov.curvatureTensor_apply x (cov.contMDiff_apply hA hBY) hZ hW,
      ← cov.curvatureTensor_apply x hBY hAZ hW, ← cov.curvatureTensor_apply x hBY hZ hAW,
      ← cov.curvatureTensor_apply x hAY hBZ hW,
      ← cov.curvatureTensor_apply x hY (cov.contMDiff_apply hA hBZ) hW,
      ← cov.curvatureTensor_apply x hY hBZ hAW, ← cov.curvatureTensor_apply x hAY hZ hBW,
      ← cov.curvatureTensor_apply x hY hAZ hBW,
      ← cov.curvatureTensor_apply x hY hZ (cov.contMDiff_apply hA hBW)]
  have hbr := contMDiff_mlieBracket hU hV
  have hbrEq : cov (cov.curvatureOperator Y Z W) x (mlieBracket I U V x) =
      cov.curvatureTensor x (cov Y x (mlieBracket I U V x)) (Z x) (W x) +
      cov.curvatureTensor x (Y x) (cov Z x (mlieBracket I U V x)) (W x) +
      cov.curvatureTensor x (Y x) (Z x) (cov W x (mlieBracket I U V x)) := by
    rw [hpar hbr hY hZ hW x,
      ← cov.curvatureTensor_apply x (cov.contMDiff_apply hbr hY) hZ hW,
      ← cov.curvatureTensor_apply x hY (cov.contMDiff_apply hbr hZ) hW,
      ← cov.curvatureTensor_apply x hY hZ (cov.contMDiff_apply hbr hW)]
  have hLHS : cov.curvatureTensor x (U x) (V x) (cov.curvatureTensor x (Y x) (Z x) (W x)) =
      cov.curvatureTensor x (cov.curvatureTensor x (U x) (V x) (Y x)) (Z x) (W x) +
      cov.curvatureTensor x (Y x) (cov.curvatureTensor x (U x) (V x) (Z x)) (W x) +
      cov.curvatureTensor x (Y x) (Z x) (cov.curvatureTensor x (U x) (V x) (W x)) := by
    rw [cov.curvatureTensor_apply x hY hZ hW,
      cov.curvatureTensor_apply x hU hV (cov.contMDiff_curvatureOperator hY hZ hW),
      cov.curvatureOperator_apply, hsecond hU hV, hsecond hV hU, hbrEq,
      cov.curvatureTensor_apply x hU hV hY, cov.curvatureTensor_apply x hU hV hZ,
      cov.curvatureTensor_apply x hU hV hW,
      cov.curvatureOperator_apply, cov.curvatureOperator_apply, cov.curvatureOperator_apply]
    simp only [map_sub, LinearMap.sub_apply]; abel
  simp only [LinearMap.endoDeriv13_apply, LinearMap.zero_apply, hLHS]; abel

end ImplicitCov
end CurvatureSemiSymmetry

section DeszczManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section Defs
variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- A smooth connection on a Riemannian manifold is **Deszcz pseudosymmetric at `x`** with factor
`L` if `R(u, v) · R = L • Q(g, R)(·; u, v)` at `x`. -/
def IsPseudosymmetricAt (x : M) (L : ℝ) : Prop :=
  BilinForm.IsPseudosymmetric13 (innerₗ (TangentSpace I x))
    (cov.curvatureTensor x) (cov.curvatureTensor x) L

theorem isPseudosymmetricAt_iff (x : M) (L : ℝ) :
    cov.IsPseudosymmetricAt x L ↔ ∀ u v : TangentSpace I x,
      LinearMap.endoDeriv13 (cov.curvatureTensor x u v) (cov.curvatureTensor x) =
        L • BilinForm.tachibana13 (innerₗ (TangentSpace I x)) (cov.curvatureTensor x) u v :=
  Iff.rfl

/-- A smooth connection on a Riemannian manifold is **Deszcz pseudosymmetric** with factor
`L : M → ℝ` if `R · R = L • Q(g, R)` holds on `U_R = {x ∈ M | R_x ≠ 0}`. -/
def IsPseudosymmetric (L : M → ℝ) : Prop :=
  ∀ x : M, cov.curvatureTensor x ≠ 0 → cov.IsPseudosymmetricAt x (L x)

/-- Pseudosymmetry on `U_R = {x | R_x ≠ 0}` is equivalent to pointwise pseudosymmetry everywhere. -/
theorem isPseudosymmetric_iff_forall (L : M → ℝ) :
    cov.IsPseudosymmetric L ↔ ∀ x : M, cov.IsPseudosymmetricAt x (L x) := by
  refine ⟨fun h x ↦ ?_, fun h x _ ↦ h x⟩
  by_cases hx : cov.curvatureTensor x = 0
  · intro u v; simp [hx, tachibana13_zero_right]
  · exact h x hx

/-- A smooth connection on a Riemannian manifold is **Ricci-pseudosymmetric at `x`** with factor
`L` if `R(u, v) · Ric = L • Q(g, Ric)(·; u, v)` at `x`. -/
def IsRicciPseudosymmetricAt (x : M) (L : ℝ) : Prop :=
  BilinForm.IsPseudosymmetric02 (innerₗ (TangentSpace I x))
    (cov.curvatureTensor x) (cov.ricciTensor x) L

theorem isRicciPseudosymmetricAt_iff (x : M) (L : ℝ) :
    cov.IsRicciPseudosymmetricAt x L ↔ ∀ u v : TangentSpace I x,
      LinearMap.endoDeriv02 (cov.curvatureTensor x u v) (cov.ricciTensor x) =
        L • BilinForm.tachibana02 (innerₗ (TangentSpace I x)) (cov.ricciTensor x) u v :=
  Iff.rfl

/-- A smooth connection on a Riemannian manifold is **Ricci-pseudosymmetric** with factor
`L : M → ℝ` if `R · Ric = L • Q(g, Ric)` holds on `U_S = {x ∈ M | Ric_x ≠ 0}`. -/
def IsRicciPseudosymmetric (L : M → ℝ) : Prop :=
  ∀ x : M, cov.ricciTensor x ≠ 0 → cov.IsRicciPseudosymmetricAt x (L x)

/-- Ricci-pseudosymmetry on `U_S = {x | Ric_x ≠ 0}` is equivalent to pointwise
Ricci-pseudosymmetry everywhere. -/
theorem isRicciPseudosymmetric_iff_forall (L : M → ℝ) :
    cov.IsRicciPseudosymmetric L ↔ ∀ x : M, cov.IsRicciPseudosymmetricAt x (L x) := by
  refine ⟨fun h x ↦ ?_, fun h x _ ↦ h x⟩
  by_cases hx : cov.ricciTensor x = 0
  · intro u v; simp [hx, tachibana02_zero_right]
  · exact h x hx

/-- A smooth connection on a Riemannian manifold is **projectively pseudosymmetric at `x`** with
factor `L` if `R(u, v) · P = L • Q(g, P)(·; u, v)` at `x`. -/
def IsProjectivelyPseudosymmetricAt (x : M) (L : ℝ) : Prop :=
  BilinForm.IsPseudosymmetric13 (innerₗ (TangentSpace I x))
    (cov.curvatureTensor x) (cov.projectiveCurvature x) L

theorem isProjectivelyPseudosymmetricAt_iff (x : M) (L : ℝ) :
    cov.IsProjectivelyPseudosymmetricAt x L ↔ ∀ u v : TangentSpace I x,
      LinearMap.endoDeriv13 (cov.curvatureTensor x u v) (cov.projectiveCurvature x) =
        L • BilinForm.tachibana13 (innerₗ (TangentSpace I x))
          (cov.projectiveCurvature x) u v := Iff.rfl

/-- A smooth connection on a Riemannian manifold is **projectively pseudosymmetric** with factor
`L : M → ℝ` if `R · P = L • Q(g, P)` holds on `U_P = {x ∈ M | P_x ≠ 0}`. -/
def IsProjectivelyPseudosymmetric (L : M → ℝ) : Prop :=
  ∀ x : M, cov.projectiveCurvature x ≠ 0 → cov.IsProjectivelyPseudosymmetricAt x (L x)

/-- Projective pseudosymmetry on `U_P = {x | P_x ≠ 0}` is equivalent to pointwise projective
pseudosymmetry everywhere. -/
theorem isProjectivelyPseudosymmetric_iff_forall (L : M → ℝ) :
    cov.IsProjectivelyPseudosymmetric L ↔ ∀ x : M, cov.IsProjectivelyPseudosymmetricAt x (L x) := by
  refine ⟨fun h x ↦ ?_, fun h x _ ↦ h x⟩
  by_cases hx : cov.projectiveCurvature x = 0
  · intro u v; simp [hx, tachibana13_zero_right]
  · exact h x hx

/-- Pointwise constant-curvature form `R(w, u) v = κ (⟪u, v⟫ w - ⟪w, v⟫ u)` implies curvature
semi-symmetry at `x`. -/
theorem isCurvatureSemiSymmetricAt_of_curvatureTensor_eq_smul_inner_sub (x : M) (κ : ℝ)
    (h : ∀ w u v : TangentSpace I x,
      cov.curvatureTensor x w u v = κ • (⟪u, v⟫ • w - ⟪w, v⟫ • u)) :
    cov.IsCurvatureSemiSymmetricAt x := by
  have hR : cov.curvatureTensor x =
      κ • BilinForm.wedgeEndoBilin (innerₗ (TangentSpace I x)) := by
    ext w u v; simpa [wedgeEndo_apply] using h w u v
  have hsymm : BilinForm.IsSymm (innerₗ (TangentSpace I x)) := ⟨fun u v ↦ real_inner_comm v u⟩
  intro u v
  rw [hR, LinearMap.smul_apply, LinearMap.smul_apply, wedgeEndoBilin_apply,
    LinearMap.endoDeriv13_smul_left, LinearMap.endoDeriv13_smul_right,
    ← tachibana13_def, tachibana13_wedgeEndoBilin hsymm, smul_zero, smul_zero]

/-- Pointwise constant-curvature form implies Deszcz pseudosymmetry at `x` for every factor `L`. -/
theorem isPseudosymmetricAt_of_curvatureTensor_eq_smul_inner_sub (x : M) (κ L : ℝ)
    (h : ∀ w u v : TangentSpace I x,
      cov.curvatureTensor x w u v = κ • (⟪u, v⟫ • w - ⟪w, v⟫ • u)) :
    cov.IsPseudosymmetricAt x L := by
  have hR : cov.curvatureTensor x =
      κ • BilinForm.wedgeEndoBilin (innerₗ (TangentSpace I x)) := by
    ext w u v; simpa [wedgeEndo_apply] using h w u v
  have hsymm : BilinForm.IsSymm (innerₗ (TangentSpace I x)) := ⟨fun u v ↦ real_inner_comm v u⟩
  intro u v
  rw [cov.isCurvatureSemiSymmetricAt_of_curvatureTensor_eq_smul_inner_sub x κ h u v,
    hR, tachibana13_smul_right, tachibana13_wedgeEndoBilin hsymm, smul_zero, smul_zero]

end Defs

section Bridges
variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov ∞]

/-- Curvature semi-symmetry at `x` implies Deszcz pseudosymmetry at `x` with factor `0`. -/
theorem IsCurvatureSemiSymmetricAt.isPseudosymmetricAt_zero {x : M}
    (h : cov.IsCurvatureSemiSymmetricAt x) : cov.IsPseudosymmetricAt x 0 :=
  fun u v ↦ by rw [h u v, zero_smul]

/-- Global curvature semi-symmetry implies Deszcz pseudosymmetry with factor `0`. -/
theorem IsCurvatureSemiSymmetric.isPseudosymmetric_zero (h : cov.IsCurvatureSemiSymmetric) :
    cov.IsPseudosymmetric 0 :=
  (cov.isPseudosymmetric_iff_forall 0).mpr fun x ↦ (h x).isPseudosymmetricAt_zero

/-- Pointwise Deszcz pseudosymmetry implies Ricci-pseudosymmetry with the same factor `L`. -/
theorem IsPseudosymmetricAt.isRicciPseudosymmetricAt {x : M} {L : ℝ}
    (h : cov.IsPseudosymmetricAt x L) : cov.IsRicciPseudosymmetricAt x L :=
  h.isPseudosymmetric02_of_trace (cov.ricciTensor x) fun u v ↦ cov.ricciTensor_apply x u v

/-- Global Deszcz pseudosymmetry implies Ricci-pseudosymmetry with the same factor `L`. -/
theorem IsPseudosymmetric.isRicciPseudosymmetric {L : M → ℝ} (h : cov.IsPseudosymmetric L) :
    cov.IsRicciPseudosymmetric L :=
  (cov.isRicciPseudosymmetric_iff_forall L).mpr fun x ↦
    ((cov.isPseudosymmetric_iff_forall L).mp h x).isRicciPseudosymmetricAt

/-- Pointwise Deszcz pseudosymmetry implies projective pseudosymmetry with the same factor `L`. -/
theorem IsPseudosymmetricAt.isProjectivelyPseudosymmetricAt {x : M} {L : ℝ}
    (h : cov.IsPseudosymmetricAt x L) : cov.IsProjectivelyPseudosymmetricAt x L :=
  h.projectiveCurvature (Module.finrank ℝ E : ℝ) h.isRicciPseudosymmetricAt

/-- Global Deszcz pseudosymmetry implies projective pseudosymmetry with the same factor `L`. -/
theorem IsPseudosymmetric.isProjectivelyPseudosymmetric {L : M → ℝ} (h : cov.IsPseudosymmetric L) :
    cov.IsProjectivelyPseudosymmetric L :=
  (cov.isProjectivelyPseudosymmetric_iff_forall L).mpr fun x ↦
    ((cov.isPseudosymmetric_iff_forall L).mp h x).isProjectivelyPseudosymmetricAt

/-- Projective flatness at `x` implies projective pseudosymmetry at `x` for every factor `L`. -/
theorem IsProjectivelyFlatAt.isProjectivelyPseudosymmetricAt {x : M}
    (h : cov.IsProjectivelyFlatAt x) (L : ℝ) : cov.IsProjectivelyPseudosymmetricAt x L := by
  rw [isProjectivelyFlatAt_iff] at h; intro u v; simp [h, tachibana13_zero_right]

/-- Global projective flatness implies projective pseudosymmetry for every function `L`. -/
theorem IsProjectivelyFlat.isProjectivelyPseudosymmetric (h : cov.IsProjectivelyFlat)
    (L : M → ℝ) : cov.IsProjectivelyPseudosymmetric L :=
  (cov.isProjectivelyPseudosymmetric_iff_forall L).mpr fun x ↦
    (h x).isProjectivelyPseudosymmetricAt (L x)

variable [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]

/-- For a metric-compatible torsion-free connection, Deszcz pseudosymmetry at `x` yields both
symmetry and `(0, 2)`-pseudosymmetry of the Ricci tensor at `x`. -/
theorem IsMetricCompatible.isRicciPseudosymmetricAt_of_isPseudosymmetricAt
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (ht : cov.torsion = 0) {x : M} {L : ℝ} (h : cov.IsPseudosymmetricAt x L) :
    (cov.ricciTensor x).IsSymm ∧ cov.IsRicciPseudosymmetricAt x L :=
  ⟨IsMetricCompatible.ricciTensor_isSymm (cov := cov) hcov ht x, h.isRicciPseudosymmetricAt⟩

/-- For a metric-compatible torsion-free connection, global Deszcz pseudosymmetry yields global
symmetry and Ricci-pseudosymmetry of the Ricci tensor. -/
theorem IsMetricCompatible.isRicciPseudosymmetric_of_isPseudosymmetric
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (ht : cov.torsion = 0) {L : M → ℝ} (h : cov.IsPseudosymmetric L) :
    (∀ x, (cov.ricciTensor x).IsSymm) ∧ cov.IsRicciPseudosymmetric L :=
  ⟨fun x ↦ IsMetricCompatible.ricciTensor_isSymm (cov := cov) hcov ht x,
    h.isRicciPseudosymmetric⟩

variable {hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov}

/-- Constant sectional curvature implies curvature semi-symmetry. -/
theorem HasConstantSectionalCurvature.isCurvatureSemiSymmetric {κ : ℝ}
    (h : cov.HasConstantSectionalCurvature hcov κ) (ht : cov.torsion = 0) :
    cov.IsCurvatureSemiSymmetric := fun x ↦
  cov.isCurvatureSemiSymmetricAt_of_curvatureTensor_eq_smul_inner_sub x κ
    ((h.hasSectionalCurvatureAt x).curvatureTensor_eq_smul_inner_sub ht)

/-- Constant sectional curvature implies Deszcz pseudosymmetry for every function `L`. -/
theorem HasConstantSectionalCurvature.isPseudosymmetric {κ : ℝ}
    (h : cov.HasConstantSectionalCurvature hcov κ) (ht : cov.torsion = 0) (L : M → ℝ) :
    cov.IsPseudosymmetric L :=
  (cov.isPseudosymmetric_iff_forall L).mpr fun x ↦
    cov.isPseudosymmetricAt_of_curvatureTensor_eq_smul_inner_sub x κ (L x)
      ((h.hasSectionalCurvatureAt x).curvatureTensor_eq_smul_inner_sub ht)

/-- Constant sectional curvature implies Ricci-pseudosymmetry for every function `L`. -/
theorem HasConstantSectionalCurvature.isRicciPseudosymmetric {κ : ℝ}
    (h : cov.HasConstantSectionalCurvature hcov κ) (ht : cov.torsion = 0) (L : M → ℝ) :
    cov.IsRicciPseudosymmetric L := (h.isPseudosymmetric ht L).isRicciPseudosymmetric

/-- Constant sectional curvature implies projective pseudosymmetry for every function `L`. -/
theorem HasConstantSectionalCurvature.isProjectivelyPseudosymmetric {κ : ℝ}
    (h : cov.HasConstantSectionalCurvature hcov κ) (ht : cov.torsion = 0) (L : M → ℝ) :
    cov.IsProjectivelyPseudosymmetric L := (h.isProjectivelyFlat ht).isProjectivelyPseudosymmetric L

end Bridges
end DeszczManifold
end CovariantDerivative

/-! ### Section 8: Concrete witnesses on `EuclideanSpace ℝ (Fin 4)`, `Sⁿ`, `Nil`, and `Nil × ℝ` -/

namespace LinearMap.BilinForm
section FourDimWeylWitness

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private def weylCoeff : Fin 4 → Fin 4 → ℝ
  | 0, 1 | 1, 0 | 2, 3 | 3, 2 => 1
  | 0, 2 | 2, 0 | 1, 3 | 3, 1 => 2
  | 0, 3 | 3, 0 | 1, 2 | 2, 1 => -3
  | _, _ => 0

private def e4 (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)

private theorem inner_e4 (i : Fin 4) (x : E4) : ⟪e4 i, x⟫ = x i := by
  simp [e4, EuclideanSpace.inner_single_left]

private theorem e4_apply (i k : Fin 4) : e4 i k = if k = i then 1 else 0 := by
  simp [e4, PiLp.single_apply]

private def weylPetrovI : E4 →ₗ[ℝ] E4 →ₗ[ℝ] E4 →ₗ[ℝ] E4 :=
  ∑ i : Fin 4, ∑ j : Fin 4, weylCoeff i j •
    ((innerₗ E4 (e4 i)).smulRight
      ((innerₗ E4 (e4 j)).smulRight (BilinForm.wedgeEndo (innerₗ E4) (e4 i) (e4 j))))

private theorem weylPetrovI_apply_coord (u v w : E4) (k : Fin 4) :
    weylPetrovI u v w k = ∑ i : Fin 4, ∑ j : Fin 4,
      weylCoeff i j * (u i * v j * (w j * (if k = i then 1 else 0) -
        w i * (if k = j then 1 else 0))) := by
  simp only [weylPetrovI, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, innerₗ_apply_apply, wedgeEndo_apply, inner_e4,
    WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply,
    e4_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem weylPetrovI_basis (a b : Fin 4) (w : E4) :
    weylPetrovI (e4 a) (e4 b) w =
      weylCoeff a b • (BilinForm.wedgeEndo (innerₗ E4) (e4 a) (e4 b) w) := by
  ext k; rw [weylPetrovI_apply_coord]
  simp only [e4_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, PiLp.smul_apply, PiLp.sub_apply,
    wedgeEndo_apply, innerₗ_apply_apply, inner_e4, smul_eq_mul]

private theorem weylPetrovI_skew_first (u v : E4) : weylPetrovI v u = -weylPetrovI u v := by
  ext w k
  rw [LinearMap.neg_apply, PiLp.neg_apply, weylPetrovI_apply_coord, weylPetrovI_apply_coord,
    Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym : weylCoeff j i = weylCoeff i j := by fin_cases i <;> fin_cases j <;> rfl
  rw [hsym]; ring

private theorem weylPetrovI_skew_last (u v w z : E4) :
    ⟪weylPetrovI u v w, z⟫ + ⟪w, weylPetrovI u v z⟫ = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    weylPetrovI_apply_coord, Fin.sum_univ_four, weylCoeff, Fin.reduceEq, ↓reduceIte]; ring

private theorem weylPetrovI_first_bianchi (u v w : E4) :
    weylPetrovI u v w + weylPetrovI v w u + weylPetrovI w u v = 0 := by
  ext k; simp only [PiLp.add_apply, PiLp.zero_apply, weylPetrovI_apply_coord]
  fin_cases k <;> simp only [Fin.sum_univ_four, weylCoeff] <;> ring

private theorem weylPetrovI_trace_eq_zero (u v : E4) :
    LinearMap.trace ℝ E4 ((weylPetrovI.flip u).flip v) = 0 := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 4) ℝ)]
  simp only [LinearMap.flip_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
    conj_trivial, one_mul, weylPetrovI_apply_coord, PiLp.single_apply, Fin.sum_univ_four,
    weylCoeff, Fin.reduceEq, ↓reduceIte]; ring

private theorem weylPetrovI_not_isPseudosymmetric13 (L : ℝ) :
    ¬ BilinForm.IsPseudosymmetric13 (innerₗ E4) weylPetrovI weylPetrovI L := by
  intro h
  have h01 := congrArg (fun f : E4 →ₗ[ℝ] E4 →ₗ[ℝ] E4 →ₗ[ℝ] E4 ↦ f (e4 0) (e4 2) (e4 2) 1)
    (h (e4 0) (e4 1))
  have h02 := congrArg (fun f : E4 →ₗ[ℝ] E4 →ₗ[ℝ] E4 →ₗ[ℝ] E4 ↦ f (e4 0) (e4 1) (e4 1) 2)
    (h (e4 0) (e4 2))
  simp only [LinearMap.endoDeriv13_apply, LinearMap.smul_apply, PiLp.smul_apply, PiLp.sub_apply,
    tachibana13_def, weylPetrovI_basis, wedgeEndo_apply, innerₗ_apply_apply, inner_e4, e4_apply,
    Fin.reduceEq, ↓reduceIte, one_smul, zero_smul, sub_zero, zero_sub, map_neg, map_smul,
    map_zero, LinearMap.neg_apply, LinearMap.zero_apply, PiLp.neg_apply, PiLp.zero_apply,
    smul_eq_mul, weylCoeff] at h01 h02
  linarith

/-- **Strict inclusion of pseudosymmetry in Ricci-pseudosymmetry**: on `EuclideanSpace ℝ (Fin 4)`
there exists a genuine algebraic curvature tensor (skew-symmetric in the first pair, metric
skew-adjoint in the last pair, satisfying the first Bianchi identity) that is Ricci-flat (hence
Ricci-pseudosymmetric for every `L`), yet is neither pseudosymmetric nor projectively
pseudosymmetric for any `L : ℝ`, and is not projectively flat. -/
theorem exists_isRicciPseudosymmetric_and_not_isPseudosymmetric :
    ∃ R : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4),
      (∀ u v, R v u = -R u v) ∧
      (∀ u v w z, ⟪R u v w, z⟫ + ⟪w, R u v z⟫ = 0) ∧
      (∀ u v w, R u v w + R v w u + R w u v = 0) ∧
      (∀ u v, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 4)) ((R.flip u).flip v) = 0) ∧
      (∀ L : ℝ, BilinForm.IsPseudosymmetric02 (innerₗ (EuclideanSpace ℝ (Fin 4))) R 0 L) ∧
      (∀ L : ℝ, ¬ BilinForm.IsPseudosymmetric13 (innerₗ (EuclideanSpace ℝ (Fin 4))) R R L) ∧
      LinearMap.projectiveCurvature (4 : ℝ) R 0 ≠ 0 ∧
      (∀ L : ℝ, ¬ BilinForm.IsPseudosymmetric13 (innerₗ (EuclideanSpace ℝ (Fin 4))) R
        (LinearMap.projectiveCurvature (4 : ℝ) R 0) L) := by
  refine ⟨weylPetrovI, weylPetrovI_skew_first, weylPetrovI_skew_last, weylPetrovI_first_bianchi,
    weylPetrovI_trace_eq_zero, fun L ↦ BilinForm.isPseudosymmetric02_zero (innerₗ E4) weylPetrovI L,
    weylPetrovI_not_isPseudosymmetric13, ?_, ?_⟩
  · intro hP
    have h0 := congrArg (fun f : E4 →ₗ[ℝ] E4 →ₗ[ℝ] E4 →ₗ[ℝ] E4 ↦ f (e4 0) (e4 1) (e4 1) 0) hP
    simp only [LinearMap.projectiveCurvature_apply, LinearMap.zero_apply, zero_smul, sub_zero,
      smul_zero, weylPetrovI_basis, wedgeEndo_apply, innerₗ_apply_apply, inner_e4, e4_apply,
      Fin.reduceEq, ↓reduceIte, one_smul, PiLp.zero_apply, weylCoeff] at h0
    norm_num at h0
  · intro L h
    have hP : LinearMap.projectiveCurvature (4 : ℝ) weylPetrovI 0 = weylPetrovI := by
      ext u v w; simp [LinearMap.projectiveCurvature_apply]
    rw [hP] at h; exact weylPetrovI_not_isPseudosymmetric13 L h

end FourDimWeylWitness
end LinearMap.BilinForm

namespace TauCeti
section SphereWitnesses
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (Module.finrank ℝ E = n + 1)]

/-- Every round unit `n`-sphere is projectively flat. -/
theorem isProjectivelyFlat_sphere :
    (CovariantDerivative.leviCivitaConnection (𝓡 n) (sphere (0 : E) 1)).IsProjectivelyFlat :=
  hasConstantSectionalCurvature_sphere.isProjectivelyFlat
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (𝓡 n))

/-- Every round unit `n`-sphere is curvature semi-symmetric. -/
theorem isCurvatureSemiSymmetric_sphere :
    (CovariantDerivative.leviCivitaConnection (𝓡 n)
      (sphere (0 : E) 1)).IsCurvatureSemiSymmetric :=
  hasConstantSectionalCurvature_sphere.isCurvatureSemiSymmetric
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (𝓡 n))

/-- Every round unit `n`-sphere is Deszcz pseudosymmetric (with any factor `L`). -/
theorem isPseudosymmetric_sphere (L : sphere (0 : E) 1 → ℝ) :
    (CovariantDerivative.leviCivitaConnection (𝓡 n) (sphere (0 : E) 1)).IsPseudosymmetric L :=
  hasConstantSectionalCurvature_sphere.isPseudosymmetric
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (𝓡 n)) L

/-- Every round unit `n`-sphere is Ricci-pseudosymmetric (with any factor `L`). -/
theorem isRicciPseudosymmetric_sphere (L : sphere (0 : E) 1 → ℝ) :
    (CovariantDerivative.leviCivitaConnection (𝓡 n)
      (sphere (0 : E) 1)).IsRicciPseudosymmetric L :=
  (isPseudosymmetric_sphere L).isRicciPseudosymmetric

/-- Every round unit `n`-sphere is projectively pseudosymmetric (with any factor `L`). -/
theorem isProjectivelyPseudosymmetric_sphere (L : sphere (0 : E) 1 → ℝ) :
    (CovariantDerivative.leviCivitaConnection (𝓡 n)
      (sphere (0 : E) 1)).IsProjectivelyPseudosymmetric L :=
  (isProjectivelyFlat_sphere (E := E) (n := n)).isProjectivelyPseudosymmetric L

end SphereWitnesses

namespace Nil

local notation "P3" => ℝ × ℝ × ℝ
local notation "J" => 𝓘(ℝ, P3)
local notation "∇" => CovariantDerivative.leviCivitaConnection J Nil

private theorem inner_eq_frame (p : Nil) (a b : TangentSpace J p) :
    let A := tangentSpaceCastModel J p a; let B := tangentSpaceCastModel J p b
    ⟪a, b⟫ = A.1 * B.1 + A.2.1 * B.2.1 + (A.2.2 - p.x * A.2.1) * (B.2.2 - p.x * B.2.1) := by
  simp [Nil.inner_def]

/-- The 3-dimensional Heisenberg manifold `TauCeti.Nil` is Deszcz pseudosymmetric at every point
with constant factor `L = 1 / 4`. -/
theorem isPseudosymmetricAt (p : Nil) : ∇.IsPseudosymmetricAt p (1 / 4) := by
  intro x y; ext u v w; apply (tangentSpaceCastModel J p).injective
  simp only [LinearMap.endoDeriv13_apply, LinearMap.smul_apply, tachibana13_apply,
    innerₗ_apply_apply, map_sub, map_smul, curvatureTensor_eq, inner_eq_frame]
  ext <;> simp <;> ring

/-- The 3-dimensional Heisenberg manifold `TauCeti.Nil` is Deszcz pseudosymmetric with constant
factor `1 / 4`. -/
theorem isPseudosymmetric : ∇.IsPseudosymmetric (fun _ ↦ 1 / 4) :=
  (∇.isPseudosymmetric_iff_forall _).mpr isPseudosymmetricAt

/-- `TauCeti.Nil` is Ricci-pseudosymmetric with constant factor `1 / 4`. -/
theorem isRicciPseudosymmetric : ∇.IsRicciPseudosymmetric (fun _ ↦ 1 / 4) :=
  isPseudosymmetric.isRicciPseudosymmetric

/-- `TauCeti.Nil` is projectively pseudosymmetric with constant factor `1 / 4`. -/
theorem isProjectivelyPseudosymmetric : ∇.IsProjectivelyPseudosymmetric (fun _ ↦ 1 / 4) :=
  isPseudosymmetric.isProjectivelyPseudosymmetric

/-- `TauCeti.Nil` is not curvature semi-symmetric at any point (witnessing that Deszcz
pseudosymmetry strictly generalizes curvature semi-symmetry). -/
theorem not_isCurvatureSemiSymmetricAt (p : Nil) : ¬ ∇.IsCurvatureSemiSymmetricAt p := by
  intro h
  let e1 : TangentSpace J p := (tangentSpaceCastModel J p).symm (1, 0, 0)
  let e2 : TangentSpace J p := (tangentSpaceCastModel J p).symm (0, 1, p.x)
  let e3 : TangentSpace J p := (tangentSpaceCastModel J p).symm (0, 0, 1)
  have hval := congrArg (fun f : TangentSpace J p →ₗ[ℝ] TangentSpace J p →ₗ[ℝ]
      TangentSpace J p →ₗ[ℝ] TangentSpace J p ↦ (tangentSpaceCastModel J p (f e1 e2 e2)).2.2)
    (h e1 e3)
  simp only [LinearMap.endoDeriv13_apply, LinearMap.zero_apply, map_sub, map_zero,
    curvatureTensor_eq, e1, e2, e3, ContinuousLinearEquiv.apply_symm_apply, Prod.snd_zero] at hval
  norm_num at hval

/-- `TauCeti.Nil` is not curvature semi-symmetric. -/
theorem not_isCurvatureSemiSymmetric : ¬ ∇.IsCurvatureSemiSymmetric :=
  fun h ↦ not_isCurvatureSemiSymmetricAt 1 (h 1)

/-- `TauCeti.Nil` is not projectively flat at any point. -/
theorem not_isProjectivelyFlatAt (p : Nil) : ¬ ∇.IsProjectivelyFlatAt p := by
  intro h
  let e1 : TangentSpace J p := (tangentSpaceCastModel J p).symm (1, 0, 0)
  let e2 : TangentSpace J p := (tangentSpaceCastModel J p).symm (0, 1, p.x)
  have hdim : Module.finrank ℝ P3 = 3 := by simp [Module.finrank_prod, Module.finrank_self]
  have hval := congrArg (fun f : TangentSpace J p →ₗ[ℝ] TangentSpace J p →ₗ[ℝ]
      TangentSpace J p →ₗ[ℝ] TangentSpace J p ↦ (tangentSpaceCastModel J p (f e1 e2 e2)).1) h
  simp only [CovariantDerivative.projectiveCurvature_apply, LinearMap.zero_apply, map_sub,
    map_smul, map_zero, curvatureTensor_eq, ricciTensor_eq, hdim, e1, e2,
    ContinuousLinearEquiv.apply_symm_apply, Prod.fst_zero] at hval
  norm_num at hval

/-- `TauCeti.Nil` is not projectively flat. -/
theorem not_isProjectivelyFlat : ¬ ∇.IsProjectivelyFlat :=
  fun h ↦ not_isProjectivelyFlatAt 1 (h 1)

section ProdRealWitness

local notation "J4" => ModelWithCorners.prod J 𝓘(ℝ)
local notation "∇4" => CovariantDerivative.leviCivitaConnection J4 (Nil × ℝ)
private abbrev T4 := TangentSpace J4 ((1 : Nil), (0 : ℝ))

private def nilProdFrame (i : Fin 4) : T4 :=
  (TauCeti.Manifold.tangentSpaceProdEquiv ((1 : Nil), (0 : ℝ))).symm <| match i with
    | 0 => ((tangentSpaceCastModel J (1 : Nil)).symm (1, 0, 0), 0)
    | 1 => ((tangentSpaceCastModel J (1 : Nil)).symm (0, 1, 0), 0)
    | 2 => ((tangentSpaceCastModel J (1 : Nil)).symm (0, 0, 1), 0)
    | 3 => (0, 1)

private theorem inner_nilProdFrame (i j : Fin 4) :
    ⟪nilProdFrame i, nilProdFrame j⟫ = if i = j then 1 else 0 := by
  have h1 : ⟪(1 : TangentSpace 𝓘(ℝ) (0 : ℝ)), (1 : TangentSpace 𝓘(ℝ) (0 : ℝ))⟫ = 1 := by
    change ⟪(1 : ℝ), (1 : ℝ)⟫ = 1; simp
  rw [TauCeti.Manifold.inner_tangentSpace_prod]
  simp only [nilProdFrame, ContinuousLinearEquiv.apply_symm_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [↓reduceIte, Nil.inner_def, ContinuousLinearEquiv.apply_symm_apply, x_one,
      inner_zero_left, inner_zero_right, h1] <;> norm_num

private theorem curvature_prod_eq (u v w : T4) :
    TauCeti.Manifold.tangentSpaceProdEquiv ((1 : Nil), (0 : ℝ))
        (∇4.curvatureTensor ((1 : Nil), (0 : ℝ)) u v w) =
      (∇.curvatureTensor (1 : Nil)
          (TauCeti.Manifold.tangentSpaceProdEquiv ((1 : Nil), (0 : ℝ)) u).1
          (TauCeti.Manifold.tangentSpaceProdEquiv ((1 : Nil), (0 : ℝ)) v).1
          (TauCeti.Manifold.tangentSpaceProdEquiv ((1 : Nil), (0 : ℝ)) w).1, 0) := by
  have h := TauCeti.Manifold.tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod
    ((1 : Nil), (0 : ℝ)) u v w
  have hR0 : (CovariantDerivative.leviCivitaConnection 𝓘(ℝ) ℝ).curvatureTensor (0 : ℝ) = 0 :=
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ) ℝ).curvatureTensor_eq_zero_of_finrank_le_one 0
      (by simp)
  simpa only [hR0, LinearMap.zero_apply] using h

private theorem nilProd_eq {v w : T4}
    (h1 : tangentSpaceCastModel J (1 : Nil)
        (TauCeti.Manifold.tangentSpaceProdEquiv ((1 : Nil), (0 : ℝ)) v).1 =
      tangentSpaceCastModel J (1 : Nil)
        (TauCeti.Manifold.tangentSpaceProdEquiv ((1 : Nil), (0 : ℝ)) w).1)
    (h2 : (TauCeti.Manifold.tangentSpaceProdEquiv ((1 : Nil), (0 : ℝ)) v).2 =
      (TauCeti.Manifold.tangentSpaceProdEquiv ((1 : Nil), (0 : ℝ)) w).2) : v = w :=
  (TauCeti.Manifold.tangentSpaceProdEquiv ((1 : Nil), (0 : ℝ))).injective <|
    Prod.ext ((tangentSpaceCastModel J (1 : Nil)).injective h1) h2

private theorem curvature_nilProdFrame_three_left (b c : Fin 4) :
    ∇4.curvatureTensor ((1 : Nil), (0 : ℝ)) (nilProdFrame 3) (nilProdFrame b) (nilProdFrame c) =
      0 := by
  apply (TauCeti.Manifold.tangentSpaceProdEquiv ((1 : Nil), (0 : ℝ))).injective
  rw [curvature_prod_eq, map_zero]; simp [nilProdFrame]

private theorem curvature_nilProdFrame_02 (k : Fin 4) :
    ∇4.curvatureTensor ((1 : Nil), (0 : ℝ)) (nilProdFrame 0) (nilProdFrame 2) (nilProdFrame k) =
      match k with
      | 0 => -(1 / 4 : ℝ) • nilProdFrame 2
      | 2 => (1 / 4 : ℝ) • nilProdFrame 0
      | _ => 0 := by
  fin_cases k <;> refine nilProd_eq ?_ ?_ <;>
    (rw [curvature_prod_eq]; simp [nilProdFrame, curvatureTensor_eq, x_one]); norm_num

private theorem curvature_nilProdFrame_011 :
    ∇4.curvatureTensor ((1 : Nil), (0 : ℝ)) (nilProdFrame 0) (nilProdFrame 1) (nilProdFrame 1) =
      -(3 / 4 : ℝ) • nilProdFrame 0 := by
  refine nilProd_eq ?_ ?_ <;>
    (rw [curvature_prod_eq]; simp [nilProdFrame, curvatureTensor_eq, x_one]); norm_num

private theorem curvature_nilProdFrame_211 :
    ∇4.curvatureTensor ((1 : Nil), (0 : ℝ)) (nilProdFrame 2) (nilProdFrame 1) (nilProdFrame 1) =
      (1 / 4 : ℝ) • nilProdFrame 2 := by
  refine nilProd_eq ?_ ?_ <;>
    (rw [curvature_prod_eq]; simp [nilProdFrame, curvatureTensor_eq, x_one])

private theorem ricci_nilProdFrame (i j : Fin 4) :
    ∇4.ricciTensor ((1 : Nil), (0 : ℝ)) (nilProdFrame i) (nilProdFrame j) =
      if i = j then (match i with | 0 => -1 / 2 | 1 => -1 / 2 | 2 => 1 / 2 | 3 => 0) else 0 := by
  rw [TauCeti.Manifold.ricciTensor_leviCivitaConnection_prod]
  have hS0 : (CovariantDerivative.leviCivitaConnection 𝓘(ℝ) ℝ).ricciTensor (0 : ℝ) = 0 :=
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ) ℝ).ricciTensor_eq_zero_of_finrank_le_one 0
      (by simp)
  simp only [hS0, LinearMap.zero_apply, add_zero, nilProdFrame,
    ContinuousLinearEquiv.apply_symm_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [↓reduceIte, ricciTensor_eq, ContinuousLinearEquiv.apply_symm_apply, map_zero,
      x_one] <;> norm_num

/-- The 4-dimensional Riemannian product `TauCeti.Nil × ℝ` is not Deszcz pseudosymmetric for any
function `L`. -/
theorem not_isPseudosymmetric_prod_real (L : Nil × ℝ → ℝ) : ¬ ∇4.IsPseudosymmetric L := by
  intro h
  have hAt := (∇4.isPseudosymmetric_iff_forall L).mp h ((1 : Nil), (0 : ℝ))
  have h1 := congrArg (fun f : T4 →ₗ[ℝ] T4 →ₗ[ℝ] T4 →ₗ[ℝ] T4 ↦
      ⟪nilProdFrame 0, f (nilProdFrame 3) (nilProdFrame 1) (nilProdFrame 1)⟫)
    (hAt (nilProdFrame 3) (nilProdFrame 0))
  have h2 := congrArg (fun f : T4 →ₗ[ℝ] T4 →ₗ[ℝ] T4 →ₗ[ℝ] T4 ↦
      ⟪nilProdFrame 2, f (nilProdFrame 0) (nilProdFrame 1) (nilProdFrame 1)⟫)
    (hAt (nilProdFrame 0) (nilProdFrame 2))
  simp only [LinearMap.endoDeriv13_apply, LinearMap.smul_apply, tachibana13_apply,
    innerₗ_apply_apply, curvature_nilProdFrame_three_left, curvature_nilProdFrame_02,
    curvature_nilProdFrame_011, curvature_nilProdFrame_211, inner_nilProdFrame,
    map_zero, map_smul, LinearMap.zero_apply, inner_zero_right, inner_sub_right,
    inner_smul_right, inner_neg_right, Fin.reduceEq, ↓reduceIte, one_smul, zero_smul,
    sub_zero, zero_sub, smul_zero] at h1 h2
  norm_num at h1 h2; linarith

/-- The 4-dimensional Riemannian product `TauCeti.Nil × ℝ` is not Ricci-pseudosymmetric for any
function `L`. -/
theorem not_isRicciPseudosymmetric_prod_real (L : Nil × ℝ → ℝ) :
    ¬ ∇4.IsRicciPseudosymmetric L := by
  intro h
  have hAt := (∇4.isRicciPseudosymmetric_iff_forall L).mp h ((1 : Nil), (0 : ℝ))
  have h1 := congrArg (fun f : BilinForm ℝ T4 ↦ f (nilProdFrame 3) (nilProdFrame 0))
    (hAt (nilProdFrame 3) (nilProdFrame 0))
  have h2 := congrArg (fun f : BilinForm ℝ T4 ↦ f (nilProdFrame 0) (nilProdFrame 2))
    (hAt (nilProdFrame 0) (nilProdFrame 2))
  simp only [LinearMap.endoDeriv02_apply, LinearMap.smul_apply, tachibana02_apply,
    innerₗ_apply_apply, curvature_nilProdFrame_three_left, curvature_nilProdFrame_02,
    ricci_nilProdFrame, inner_nilProdFrame, map_zero, map_smul, LinearMap.zero_apply,
    smul_eq_mul, Fin.reduceEq, ↓reduceIte] at h1 h2
  norm_num at h1 h2; linarith

/-- The 4-dimensional Riemannian product `TauCeti.Nil × ℝ` is not projectively pseudosymmetric for
any function `L`. -/
theorem not_isProjectivelyPseudosymmetric_prod_real (L : Nil × ℝ → ℝ) :
    ¬ ∇4.IsProjectivelyPseudosymmetric L := by
  intro h
  have hAt := (∇4.isProjectivelyPseudosymmetric_iff_forall L).mp h ((1 : Nil), (0 : ℝ))
  have hdim : Module.finrank ℝ (P3 × ℝ) = 4 := by simp [Module.finrank_prod, Module.finrank_self]
  have h1 := congrArg (fun f : T4 →ₗ[ℝ] T4 →ₗ[ℝ] T4 →ₗ[ℝ] T4 ↦
      ⟪nilProdFrame 0, f (nilProdFrame 3) (nilProdFrame 2) (nilProdFrame 2)⟫)
    (hAt (nilProdFrame 3) (nilProdFrame 0))
  have h2 := congrArg (fun f : T4 →ₗ[ℝ] T4 →ₗ[ℝ] T4 →ₗ[ℝ] T4 ↦
      ⟪nilProdFrame 2, f (nilProdFrame 0) (nilProdFrame 1) (nilProdFrame 1)⟫)
    (hAt (nilProdFrame 0) (nilProdFrame 2))
  simp only [LinearMap.endoDeriv13_apply, LinearMap.smul_apply, tachibana13_apply,
    CovariantDerivative.projectiveCurvature_apply, innerₗ_apply_apply, hdim,
    curvature_nilProdFrame_three_left, curvature_nilProdFrame_02, curvature_nilProdFrame_011,
    curvature_nilProdFrame_211, ricci_nilProdFrame, inner_nilProdFrame,
    map_zero, map_neg, map_smul, map_sub, LinearMap.zero_apply,
    inner_zero_right, inner_sub_right, inner_smul_right, inner_neg_right,
    Fin.reduceEq, ↓reduceIte, one_smul, zero_smul, sub_zero, zero_sub, smul_zero] at h1 h2
  norm_num at h1 h2; linarith

end ProdRealWitness
end Nil
end TauCeti
