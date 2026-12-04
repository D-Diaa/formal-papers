module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Convex.Recession.Basic

/-!
# Quadratic and Polynomial Functions and the Belousov–Klatte Attainment Theorem

Coordinate-free quadratic and polynomial functions on real modules, operator and Euclidean matrix
characterizations, univariate and multivariate ray rigidity, the Belousov–Klatte convex polynomial
attainment and sublevel projection theorem, and low-dimensional positive and sharpness benchmarks.

## Main declarations

* `Optimization.IsQuadFun`: coordinate-free real quadratic functions
  `f x = (1 / 2) * B x x + ℓ x + c` for symmetric bilinear `B`, with `isQuadFun_def`,
  `isQuadFun_iff`, `isQuadFun_iff_exists_bilinear`,
  `isQuadFun_iff_exists_isSymmetric`, `isQuadFun_euclideanSpace_iff`, algebraic and
  affine-composition closure, `isQuadFun_norm_sq_affineMap`, and `IsQuadFun.continuous`.
* `Optimization.IsPolynomialFun`: coordinate-free real polynomial functions
  `f x = MvPolynomial.eval (φ x) p` along linear coordinate maps `φ : E →ₗ[ℝ] (Fin n → ℝ)`, with
  `isPolynomialFun_def`, `isPolynomialFun_iff`, `isPolynomialFun_euclideanSpace_iff`,
  `isPolynomialFun_real_iff`, ring and affine-composition closure, `IsQuadFun.isPolynomialFun`,
  and `IsPolynomialFun.continuous`.
* `Optimization.eval_eq_eval_zero_of_bddBelow_of_bddAbove_Ici`,
  `Optimization.exists_affine_of_convexOn_of_bddAbove_Ici`,
  `Optimization.eq_zero_of_isPolynomialFun_of_isOpen`: univariate ray rigidity for bounded and
  upper-bounded convex polynomials on `[0, ∞)`, and the open-set identity theorem for
  `IsPolynomialFun`.
* `Optimization.exists_isMinOn_isPolynomialFun_of_forall_isClosed_starProjection`,
  `Optimization.isClosed_starProjection_polynomial_sublevel`: Belousov–Klatte attainment and
  closed-projection sublevel stability for convex polynomials on sets whose orthogonal projections
  are all closed.
* `Optimization.quartic_sublevel_and_min_euclideanSpace`,
  `Optimization.exp_coord_not_isPolynomialFun_and_no_min`: planar quartic attainment witness vs.
  transcendental convex exponential non-attainment witness.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix Pointwise RealInnerProductSpace

namespace Optimization

/-! ### Coordinate-free quadratic functions -/

section Quadratic

variable {E E₁ : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E₁] [Module ℝ E₁]

/-- A real-valued function on a real module `E` is *quadratic* if it can be written as
`f x = (1 / 2) * B x x + ℓ x + c` for a symmetric bilinear form `B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ`, a linear
functional `ℓ : E →ₗ[ℝ] ℝ`, and a constant `c : ℝ`. -/
def IsQuadFun (f : E → ℝ) : Prop :=
  ∃ (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ),
    (∀ x y, B x y = B y x) ∧ ∀ x, f x = (1 / 2 : ℝ) * B x x + ℓ x + c

/-- Definitional unfolding of `Optimization.IsQuadFun`. -/
theorem isQuadFun_def (f : E → ℝ) :
    IsQuadFun f ↔
      ∃ (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ),
        (∀ x y, B x y = B y x) ∧ ∀ x, f x = (1 / 2 : ℝ) * B x x + ℓ x + c :=
  Iff.rfl

/-- Characterization of `Optimization.IsQuadFun`. -/
@[simp, grind =]
theorem isQuadFun_iff {f : E → ℝ} :
    IsQuadFun f ↔
      ∃ (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ),
        (∀ x y, B x y = B y x) ∧ ∀ x, f x = (1 / 2 : ℝ) * B x x + ℓ x + c :=
  Iff.rfl

/-- Unsymmetrized bilinear characterization of `IsQuadFun`: any not-necessarily-symmetric
bilinear form `B` can be symmetrized via `B + B.flip`. -/
theorem isQuadFun_iff_exists_bilinear {f : E → ℝ} :
    IsQuadFun f ↔
      ∃ (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ), ∀ x, f x = B x x + ℓ x + c := by
  constructor
  · rintro ⟨B, ℓ, c, -, hf⟩
    exact ⟨(1 / 2 : ℝ) • B, ℓ, c, fun x ↦ by simpa [LinearMap.smul_apply] using hf x⟩
  · rintro ⟨B, ℓ, c, hf⟩
    refine ⟨B + B.flip, ℓ, c, fun x y ↦ by simp [add_comm], fun x ↦ ?_⟩
    rw [hf x]
    simp only [LinearMap.add_apply, LinearMap.flip_apply]
    ring

/-- Every constant function on a real module is quadratic. -/
theorem isQuadFun_const (c : ℝ) : IsQuadFun (fun _ : E ↦ c) :=
  ⟨0, 0, c, fun _ _ ↦ rfl, fun _ ↦ by simp⟩

/-- Every real-linear functional on a real module is quadratic. -/
theorem isQuadFun_linear (ℓ : E →ₗ[ℝ] ℝ) : IsQuadFun ℓ :=
  ⟨0, ℓ, 0, fun _ _ ↦ rfl, fun x ↦ by simp⟩

/-- Sum of two quadratic functions is quadratic. -/
theorem IsQuadFun.add {f g : E → ℝ} (hf : IsQuadFun f) (hg : IsQuadFun g) :
    IsQuadFun (f + g) := by
  rcases hf with ⟨B₁, ℓ₁, c₁, hB₁, hf⟩
  rcases hg with ⟨B₂, ℓ₂, c₂, hB₂, hg⟩
  refine ⟨B₁ + B₂, ℓ₁ + ℓ₂, c₁ + c₂, fun x y ↦ by simp [hB₁ x y, hB₂ x y], fun x ↦ ?_⟩
  simp only [Pi.add_apply, hf x, hg x, LinearMap.add_apply]
  ring

/-- Scalar multiple of a quadratic function is quadratic. -/
theorem IsQuadFun.smul {f : E → ℝ} (a : ℝ) (hf : IsQuadFun f) :
    IsQuadFun (a • f) := by
  rcases hf with ⟨B, ℓ, c, hB, hf⟩
  refine ⟨a • B, a • ℓ, a * c, fun x y ↦ by simp [hB x y], fun x ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hf x, LinearMap.smul_apply]
  ring

/-- Negation of a quadratic function is quadratic. -/
theorem IsQuadFun.neg {f : E → ℝ} (hf : IsQuadFun f) : IsQuadFun (-f) := by
  simpa using hf.smul (-1 : ℝ)

/-- Difference of two quadratic functions is quadratic. -/
theorem IsQuadFun.sub {f g : E → ℝ} (hf : IsQuadFun f) (hg : IsQuadFun g) :
    IsQuadFun (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Precomposing a quadratic function with an affine map yields a quadratic function. -/
theorem IsQuadFun.comp_affineMap {f : E → ℝ} (hf : IsQuadFun f) (T : E₁ →ᵃ[ℝ] E) :
    IsQuadFun (f ∘ T) := by
  rcases hf with ⟨B, ℓ, c, hB, hf⟩
  let v₀ : E := T 0
  have hT : ∀ x : E₁, T x = T.linear x + v₀ := fun x ↦ by
    simpa [v₀, vadd_eq_add] using T.map_vadd 0 x
  let B' : E₁ →ₗ[ℝ] E₁ →ₗ[ℝ] ℝ := (B.compl₂ T.linear).comp T.linear
  let ℓ' : E₁ →ₗ[ℝ] ℝ := (B v₀).comp T.linear + ℓ.comp T.linear
  refine ⟨B', ℓ', (1 / 2 : ℝ) * B v₀ v₀ + ℓ v₀ + c,
    fun x y ↦ by simp [B', hB (T.linear x) (T.linear y)], fun x ↦ ?_⟩
  rw [Function.comp_apply, hf (T x), hT x]
  simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.compl₂_apply, B', ℓ']
  rw [hB (T.linear x) v₀]
  ring

end Quadratic

section QuadraticInner

/-- Squared norm of an affine map into a real inner product space is quadratic. -/
theorem isQuadFun_norm_sq_affineMap {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (T : E →ᵃ[ℝ] F) :
    IsQuadFun (fun x ↦ ‖T x‖ ^ 2) := by
  have hnorm : IsQuadFun (fun y : F ↦ ‖y‖ ^ 2) := by
    refine ⟨(2 : ℝ) • innerₗ F, 0, 0, fun x y ↦ by simp [real_inner_comm], fun y ↦ ?_⟩
    simp
  exact hnorm.comp_affineMap T

/-- Self-adjoint operator characterization of `IsQuadFun` on a finite-dimensional real inner
product space. -/
theorem isQuadFun_iff_exists_isSymmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} :
    IsQuadFun f ↔
      ∃ (A : E →ₗ[ℝ] E) (b : E) (c : ℝ),
        A.IsSymmetric ∧ ∀ x, f x = (1 / 2 : ℝ) * ⟪x, A x⟫_ℝ + ⟪b, x⟫_ℝ + c := by
  constructor
  · rintro ⟨B, ℓ, c, hB, hf⟩
    let toVec : (E →ₗ[ℝ] ℝ) →ₗ[ℝ] E :=
      (InnerProductSpace.toDual ℝ E).symm.toLinearEquiv.toLinearMap.comp
        LinearMap.toContinuousLinearMap.toLinearMap
    let A : E →ₗ[ℝ] E := toVec.comp B
    let b : E := toVec ℓ
    have hAx : ∀ x y : E, ⟪A x, y⟫_ℝ = B x y := fun x y ↦ by simp [A, toVec]
    have hbx : ∀ x : E, ⟪b, x⟫_ℝ = ℓ x := fun x ↦ by simp [b, toVec]
    refine ⟨A, b, c, fun x y ↦ ?_, fun x ↦ ?_⟩
    · change ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ
      rw [hAx x y, real_inner_comm (A y) x, hAx y x, hB x y]
    · rw [hf x, ← hAx x x, real_inner_comm (A x) x, hbx x]
  · rintro ⟨A, b, c, hA, hf⟩
    let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := (innerₗ E).compl₂ A
    let ℓ : E →ₗ[ℝ] ℝ := innerₗ E b
    refine ⟨B, ℓ, c, fun x y ↦ ?_, fun x ↦ by simpa [B, ℓ] using hf x⟩
    simp only [B, LinearMap.compl₂_apply, innerₗ_apply_apply]
    have hsym : ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := hA x y
    rw [← hsym, real_inner_comm y (A x)]

/-- Symmetric matrix characterization of `IsQuadFun` on `EuclideanSpace ℝ ι`. -/
theorem isQuadFun_euclideanSpace_iff {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} :
    IsQuadFun f ↔
      ∃ (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ),
        A.IsSymm ∧
          ∀ x : EuclideanSpace ℝ ι,
            f x = (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) + ⟪b, x⟫_ℝ + c := by
  classical
  rw [isQuadFun_iff_exists_isSymmetric]
  let e := EuclideanSpace.equiv ι ℝ
  constructor
  · rintro ⟨A, b, c, hA, hf⟩
    let A_pi : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
      e.toLinearEquiv.toLinearMap.comp (A.comp e.symm.toLinearEquiv.toLinearMap)
    let M : Matrix ι ι ℝ := LinearMap.toMatrix' A_pi
    have hinner : ∀ x y : EuclideanSpace ℝ ι, ⟪x, A y⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
      intro x y
      have hAy : (A y).ofLp = M *ᵥ y.ofLp := (LinearMap.toMatrix'_mulVec A_pi y.ofLp).symm
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hAy, dotProduct_comm]
    refine ⟨M, b, c, ?_, fun x ↦ by rw [hf x, hinner x x]⟩
    ext i j
    let ei : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
    let ej : EuclideanSpace ℝ ι := EuclideanSpace.single j 1
    have hij : ⟪A ej, ei⟫_ℝ = ⟪ej, A ei⟫_ℝ := hA ej ei
    rw [real_inner_comm ei (A ej), hinner, hinner] at hij
    simpa [Matrix.IsSymm, ei, ej] using hij.symm
  · rintro ⟨M, b, c, hM, hf⟩
    let A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
      e.symm.toLinearEquiv.toLinearMap.comp
        ((Matrix.mulVecBilin ℝ ℝ M).comp e.toLinearEquiv.toLinearMap)
    have hinner : ∀ x y : EuclideanSpace ℝ ι, ⟪x, A y⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
      intro x y
      have hAy : (A y).ofLp = M *ᵥ y.ofLp := rfl
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hAy, dotProduct_comm]
    refine ⟨A, b, c, fun x y ↦ ?_, fun x ↦ by rw [hf x, ← hinner x x]⟩
    change ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ
    rw [real_inner_comm y (A x), hinner y x, hinner x y, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]

/-- Every quadratic function on a finite-dimensional real normed space is continuous. -/
theorem IsQuadFun.continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} (hf : IsQuadFun f) : Continuous f := by
  rcases hf with ⟨B, ℓ, c, -, hf⟩
  let Bc : E →L[ℝ] E →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)
  have hB : Continuous (fun x : E ↦ B x x) := by
    have : (fun x : E ↦ B x x) = fun x ↦ Bc x x := rfl
    rw [this]
    exact Bc.isBoundedBilinearMap.continuous.comp (continuous_id.prodMk continuous_id)
  have hℓ : Continuous ℓ := ℓ.continuous_of_finiteDimensional
  have hfeq : f = fun x ↦ (1 / 2 : ℝ) * B x x + ℓ x + c := funext hf
  rw [hfeq]
  exact ((continuous_const.mul hB).add hℓ).add continuous_const

end QuadraticInner

/-! ### Coordinate-free polynomial functions and ray rigidity -/

section Polynomial

variable {E E₁ : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E₁] [Module ℝ E₁]

/-- A real-valued function on a real module `E` is *polynomial* if it factors as
`f x = MvPolynomial.eval (φ x) p` for a linear coordinate map `φ : E →ₗ[ℝ] (Fin n → ℝ)` and a
multivariate polynomial `p : MvPolynomial (Fin n) ℝ`. -/
def IsPolynomialFun (f : E → ℝ) : Prop :=
  ∃ (n : ℕ) (φ : E →ₗ[ℝ] (Fin n → ℝ)) (p : MvPolynomial (Fin n) ℝ),
    ∀ x, f x = MvPolynomial.eval (φ x) p

/-- Definitional unfolding of `Optimization.IsPolynomialFun`. -/
theorem isPolynomialFun_def (f : E → ℝ) :
    IsPolynomialFun f ↔
      ∃ (n : ℕ) (φ : E →ₗ[ℝ] (Fin n → ℝ)) (p : MvPolynomial (Fin n) ℝ),
        ∀ x, f x = MvPolynomial.eval (φ x) p :=
  Iff.rfl

/-- Characterization of `Optimization.IsPolynomialFun`. -/
@[simp, grind =]
theorem isPolynomialFun_iff {f : E → ℝ} :
    IsPolynomialFun f ↔
      ∃ (n : ℕ) (φ : E →ₗ[ℝ] (Fin n → ℝ)) (p : MvPolynomial (Fin n) ℝ),
        ∀ x, f x = MvPolynomial.eval (φ x) p :=
  Iff.rfl

/-- Multivariate polynomial characterization of `IsPolynomialFun` on `EuclideanSpace ℝ (Fin d)`. -/
theorem isPolynomialFun_euclideanSpace_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPolynomialFun f ↔
      ∃ p : MvPolynomial (Fin d) ℝ, ∀ x : EuclideanSpace ℝ (Fin d),
        f x = MvPolynomial.eval x.ofLp p := by
  let bFun := EuclideanSpace.basisFun (Fin d) ℝ
  constructor
  · rintro ⟨n, φ, p, hf⟩
    let q : Fin n → MvPolynomial (Fin d) ℝ :=
      fun j ↦ ∑ i : Fin d, MvPolynomial.C (φ (bFun i) j) * MvPolynomial.X i
    refine ⟨MvPolynomial.aeval q p, fun x ↦ ?_⟩
    have heval := MvPolynomial.comp_aeval_apply (R := ℝ) (S₁ := MvPolynomial (Fin d) ℝ) (B := ℝ)
      (f := q) (MvPolynomial.aeval x.ofLp) p
    rw [hf x, ← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval, heval]
    congr 1
    ext j
    have hx : x = ∑ i : Fin d, x.ofLp i • bFun i := (bFun.sum_repr x).symm
    conv_lhs => rw [hx, map_sum]
    simp [q, Finset.sum_apply, mul_comm]
  · rintro ⟨p, hf⟩
    refine ⟨d, (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv.toLinearMap, p, fun x ↦ ?_⟩
    exact hf x

/-- Univariate polynomial characterization of `IsPolynomialFun` on `ℝ`. -/
theorem isPolynomialFun_real_iff {f : ℝ → ℝ} :
    IsPolynomialFun f ↔ ∃ p : Polynomial ℝ, ∀ t : ℝ, f t = p.eval t := by
  constructor
  · rintro ⟨n, φ, p, hf⟩
    let q : Fin n → Polynomial ℝ := fun j ↦ Polynomial.C (φ 1 j) * Polynomial.X
    refine ⟨MvPolynomial.aeval q p, fun t ↦ ?_⟩
    have hφ : ∀ j, φ t j = φ 1 j * t := fun j ↦ by
      have ht : t = t • (1 : ℝ) := by simp
      conv_lhs => rw [ht, map_smul]
      simp [mul_comm]
    rw [hf t, ← MvPolynomial.aeval_eq_eval]
    have heval := MvPolynomial.comp_aeval_apply (R := ℝ) (S₁ := Polynomial ℝ) (B := ℝ)
      (f := q) (Polynomial.aeval t) p
    rw [Polynomial.coe_aeval_eq_eval] at heval
    rw [heval]
    congr 1
    ext j
    simp [q, hφ j]
  · rintro ⟨p, hf⟩
    let φ : ℝ →ₗ[ℝ] (Fin 1 → ℝ) := LinearMap.pi fun _ ↦ LinearMap.id
    let q : MvPolynomial (Fin 1) ℝ := Polynomial.aeval (MvPolynomial.X 0) p
    refine ⟨1, φ, q, fun t ↦ ?_⟩
    rw [hf t]
    have heval := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (φ t)) (MvPolynomial.X 0) p
    simpa [q, φ, Polynomial.coe_aeval_eq_eval] using heval

/-- Every constant function on a real module is a polynomial function. -/
theorem isPolynomialFun_const (c : ℝ) : IsPolynomialFun (fun _ : E ↦ c) :=
  ⟨0, 0, MvPolynomial.C c, fun _ ↦ by simp⟩

/-- Every real-linear functional on a real module is a polynomial function. -/
theorem isPolynomialFun_linear (ℓ : E →ₗ[ℝ] ℝ) : IsPolynomialFun ℓ :=
  ⟨1, LinearMap.pi fun _ ↦ ℓ, MvPolynomial.X 0, fun x ↦ by simp⟩

private def combineCoords {n₁ n₂ : ℕ} (φ₁ : E →ₗ[ℝ] (Fin n₁ → ℝ))
    (φ₂ : E →ₗ[ℝ] (Fin n₂ → ℝ)) : E →ₗ[ℝ] (Fin (n₁ + n₂) → ℝ) :=
  LinearMap.pi fun k ↦
    match finSumFinEquiv.symm k with
    | Sum.inl i => LinearMap.proj i ∘ₗ φ₁
    | Sum.inr j => LinearMap.proj j ∘ₗ φ₂

private lemma combineCoords_castAdd {n₁ n₂ : ℕ} (φ₁ : E →ₗ[ℝ] (Fin n₁ → ℝ))
    (φ₂ : E →ₗ[ℝ] (Fin n₂ → ℝ)) (x : E) (i : Fin n₁) :
    combineCoords φ₁ φ₂ x (Fin.castAdd n₂ i) = φ₁ x i := by
  simp [combineCoords]

private lemma combineCoords_natAdd {n₁ n₂ : ℕ} (φ₁ : E →ₗ[ℝ] (Fin n₁ → ℝ))
    (φ₂ : E →ₗ[ℝ] (Fin n₂ → ℝ)) (x : E) (j : Fin n₂) :
    combineCoords φ₁ φ₂ x (Fin.natAdd n₁ j) = φ₂ x j := by
  simp [combineCoords]

/-- Sum of two polynomial functions is a polynomial function. -/
theorem IsPolynomialFun.add {f g : E → ℝ} (hf : IsPolynomialFun f) (hg : IsPolynomialFun g) :
    IsPolynomialFun (f + g) := by
  rcases hf with ⟨n₁, φ₁, p₁, hf⟩
  rcases hg with ⟨n₂, φ₂, p₂, hg⟩
  refine ⟨n₁ + n₂, combineCoords φ₁ φ₂,
    MvPolynomial.rename (Fin.castAdd n₂) p₁ + MvPolynomial.rename (Fin.natAdd n₁) p₂, fun x ↦ ?_⟩
  simp only [Pi.add_apply, hf x, hg x, map_add, MvPolynomial.eval_rename]
  congr 1 <;> congr 1 <;> ext k <;> simp [combineCoords_castAdd, combineCoords_natAdd]

/-- Product of two polynomial functions is a polynomial function. -/
theorem IsPolynomialFun.mul {f g : E → ℝ} (hf : IsPolynomialFun f) (hg : IsPolynomialFun g) :
    IsPolynomialFun (f * g) := by
  rcases hf with ⟨n₁, φ₁, p₁, hf⟩
  rcases hg with ⟨n₂, φ₂, p₂, hg⟩
  refine ⟨n₁ + n₂, combineCoords φ₁ φ₂,
    MvPolynomial.rename (Fin.castAdd n₂) p₁ * MvPolynomial.rename (Fin.natAdd n₁) p₂, fun x ↦ ?_⟩
  simp only [Pi.mul_apply, hf x, hg x, map_mul, MvPolynomial.eval_rename]
  congr 1 <;> congr 1 <;> ext k <;> simp [combineCoords_castAdd, combineCoords_natAdd]

/-- Scalar multiple of a polynomial function is a polynomial function. -/
theorem IsPolynomialFun.smul {f : E → ℝ} (a : ℝ) (hf : IsPolynomialFun f) :
    IsPolynomialFun (a • f) := by
  rcases hf with ⟨n, φ, p, hf⟩
  refine ⟨n, φ, a • p, fun x ↦ ?_⟩
  simp [hf x]

/-- Negation of a polynomial function is a polynomial function. -/
theorem IsPolynomialFun.neg {f : E → ℝ} (hf : IsPolynomialFun f) : IsPolynomialFun (-f) := by
  simpa using hf.smul (-1 : ℝ)

/-- Difference of two polynomial functions is a polynomial function. -/
theorem IsPolynomialFun.sub {f g : E → ℝ} (hf : IsPolynomialFun f) (hg : IsPolynomialFun g) :
    IsPolynomialFun (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Precomposing a polynomial function with an affine map yields a polynomial function. -/
theorem IsPolynomialFun.comp_affineMap {f : E → ℝ} (hf : IsPolynomialFun f) (T : E₁ →ᵃ[ℝ] E) :
    IsPolynomialFun (f ∘ T) := by
  rcases hf with ⟨n, φ, p, hf⟩
  let v₀ : E := T 0
  have hT : ∀ x : E₁, T x = T.linear x + v₀ := fun x ↦ by
    simpa [v₀, vadd_eq_add] using T.map_vadd 0 x
  let q : Fin n → MvPolynomial (Fin n) ℝ :=
    fun j ↦ MvPolynomial.X j + MvPolynomial.C (φ v₀ j)
  refine ⟨n, φ.comp T.linear, MvPolynomial.aeval q p, fun x ↦ ?_⟩
  have heval := MvPolynomial.comp_aeval_apply (R := ℝ) (S₁ := MvPolynomial (Fin n) ℝ) (B := ℝ)
    (f := q) (MvPolynomial.aeval (φ (T.linear x))) p
  rw [Function.comp_apply, hf (T x), hT x, map_add, ← MvPolynomial.aeval_eq_eval,
    ← MvPolynomial.aeval_eq_eval, LinearMap.comp_apply, heval]
  congr 1
  ext j
  simp [q]

/-- On a finite-dimensional real vector space, every quadratic function is a polynomial function. -/
theorem IsQuadFun.isPolynomialFun [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf : IsQuadFun f) : IsPolynomialFun f := by
  rcases hf with ⟨B, ℓ, c, -, hf⟩
  let b := Module.finBasis ℝ E
  let d := Module.finrank ℝ E
  let p : MvPolynomial (Fin d) ℝ :=
    MvPolynomial.C (1 / 2 : ℝ) *
      (∑ i : Fin d, ∑ j : Fin d,
        MvPolynomial.C (B (b i) (b j)) * MvPolynomial.X i * MvPolynomial.X j) +
    (∑ i : Fin d, MvPolynomial.C (ℓ (b i)) * MvPolynomial.X i) +
    MvPolynomial.C c
  refine ⟨d, b.equivFun.toLinearMap, p, fun x ↦ ?_⟩
  have hx : x = ∑ i : Fin d, b.equivFun x i • b i := (b.sum_equivFun x).symm
  have hBxx :
      B x x = ∑ i : Fin d, ∑ j : Fin d, B (b i) (b j) * b.equivFun x i * b.equivFun x j := by
    have h1 : B x = ∑ i : Fin d, b.equivFun x i • B (b i) := by
      conv_lhs => rw [hx, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul B _ _
    rw [h1, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.smul_apply, smul_eq_mul]
    have h2 : B (b i) x = ∑ j : Fin d, b.equivFun x j * B (b i) (b j) := by
      conv_lhs => rw [hx, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp
    rw [h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hℓx : ℓ x = ∑ i : Fin d, ℓ (b i) * b.equivFun x i := by
    conv_lhs => rw [hx, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  rw [hf x, hBxx, hℓx]
  simp [p, map_add, map_mul, map_sum]

/-- Every polynomial function on a finite-dimensional real normed space is continuous. -/
theorem IsPolynomialFun.continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : F → ℝ} (hf : IsPolynomialFun f) : Continuous f := by
  rcases hf with ⟨n, φ, p, hf⟩
  have hfeq : f = (fun y : Fin n → ℝ ↦ MvPolynomial.eval y p) ∘ φ := funext hf
  rw [hfeq]
  exact (MvPolynomial.continuous_eval p).comp φ.continuous_of_finiteDimensional

/-- **Univariate polynomial ray rigidity (bounded case)**: if a real polynomial `p` is bounded both
below and above on `[0, ∞)`, then `p` is constant on all of `ℝ`. -/
theorem eval_eq_eval_zero_of_bddBelow_of_bddAbove_Ici {p : Polynomial ℝ}
    (hlow : BddBelow ((fun t : ℝ ↦ p.eval t) '' Ici 0))
    (hhigh : BddAbove ((fun t : ℝ ↦ p.eval t) '' Ici 0)) (t : ℝ) :
    p.eval t = p.eval 0 := by
  rcases hlow with ⟨L, hL⟩
  rcases hhigh with ⟨U, hU⟩
  have hdeg : p.degree ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have habs := p.abs_tendsto_atTop hpos
    let M : ℝ := max |L| |U| + 1
    rcases ((habs.eventually_gt_atTop M).and (eventually_ge_atTop (0 : ℝ))).exists with
      ⟨s, hsM, hs0⟩
    have hsL : L ≤ p.eval s := hL ⟨s, hs0, rfl⟩
    have hsU : p.eval s ≤ U := hU ⟨s, hs0, rfl⟩
    have habsle : |p.eval s| ≤ max |L| |U| := by
      rw [abs_le]
      exact ⟨by linarith [neg_le_abs L, le_max_left |L| |U|],
        by linarith [le_abs_self U, le_max_right |L| |U|]⟩
    linarith [M]
  have hp : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_degree_le_zero hdeg
  rw [hp]
  simp

/-- **Univariate polynomial ray rigidity (convex upper-bounded case)**: if a real polynomial `p` is
convex and bounded above on `[0, ∞)`, then `p` is affine with nonpositive slope (`p.eval t = a * t +
b` with `a ≤ 0`). -/
theorem exists_affine_of_convexOn_of_bddAbove_Ici {p : Polynomial ℝ}
    (hconv : ConvexOn ℝ (Ici 0) (fun t : ℝ ↦ p.eval t))
    (hhigh : BddAbove ((fun t : ℝ ↦ p.eval t) '' Ici 0)) :
    ∃ a b : ℝ, a ≤ 0 ∧ ∀ t : ℝ, p.eval t = a * t + b := by
  rcases hhigh with ⟨U, hU⟩
  have hdeg : p.degree ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hdeg_pos : 0 < p.degree := lt_trans zero_lt_one hgt
    rcases le_or_gt 0 p.leadingCoeff with hlc | hlc
    · have htop := p.tendsto_atTop_of_leadingCoeff_nonneg hdeg_pos hlc
      rcases ((htop.eventually_gt_atTop U).and (eventually_ge_atTop (0 : ℝ))).exists with
        ⟨s, hsU, hs0⟩
      linarith [hU ⟨s, hs0, rfl⟩]
    · let q : Polynomial ℝ := p - Polynomial.C (p.eval 0)
      have hq_deg : q.degree = p.degree :=
        Polynomial.degree_sub_eq_left_of_degree_lt (Polynomial.degree_C_le.trans_lt hdeg_pos)
      have hq_lc : q.leadingCoeff = p.leadingCoeff :=
        Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_C_le.trans_lt hdeg_pos)
      have hdiv : Tendsto (fun t : ℝ ↦ q.eval t / Polynomial.X.eval t) atTop atBot := by
        refine q.div_tendsto_atBot_of_degree_gt (Q := Polynomial.X) ?_ Polynomial.X_ne_zero ?_
        · simpa [hq_deg] using hgt
        · simp [hq_lc, hlc.le]
      let slope1 : ℝ := p.eval 1 - p.eval 0
      rcases ((hdiv.eventually_lt_atBot (slope1 - 1)).and (eventually_ge_atTop (1 : ℝ))).exists with
        ⟨s, hs_lt, hs1⟩
      have hs0 : (0 : ℝ) < s := lt_of_lt_of_le zero_lt_one hs1
      have hsec := hconv.secant_mono (a := 0) (x := 1) (y := s) self_mem_Ici
        (mem_Ici.2 zero_le_one) (mem_Ici.2 hs0.le) one_ne_zero hs0.ne' hs1
      simp only [sub_zero, div_one] at hsec
      have hq_eval : q.eval s / Polynomial.X.eval s = (p.eval s - p.eval 0) / s := by
        simp [q]
      rw [hq_eval] at hs_lt
      linarith
  have hp := Polynomial.eq_X_add_C_of_degree_le_one hdeg
  refine ⟨p.coeff 1, p.coeff 0, ?_, fun t ↦ by rw [hp]; simp⟩
  by_contra ha
  push Not at ha
  let s : ℝ := max 0 ((U - p.coeff 0 + 1) / p.coeff 1)
  have hs0 : (0 : ℝ) ≤ s := le_max_left _ _
  have hs_ge : (U - p.coeff 0 + 1) / p.coeff 1 ≤ s := le_max_right _ _
  have hps : p.eval s ≤ U := hU ⟨s, hs0, rfl⟩
  have heval : p.eval s = p.coeff 1 * s + p.coeff 0 := by rw [hp]; simp
  have hmul : U - p.coeff 0 + 1 ≤ p.coeff 1 * s := by
    have := mul_le_mul_of_nonneg_left hs_ge ha.le
    rwa [mul_div_cancel₀ _ ha.ne'] at this
  linarith

/-- **Identity theorem for polynomial functions**: if `f : F → ℝ` is a polynomial function on a
real normed space that vanishes on a nonempty open set `U ⊆ F`, then `f` is identically zero on
`F`. -/
theorem eq_zero_of_isPolynomialFun_of_isOpen {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} (hf : IsPolynomialFun f) {U : Set F} (hU_open : IsOpen U)
    (hU_ne : U.Nonempty) (hzero : ∀ x ∈ U, f x = 0) (x : F) : f x = 0 := by
  obtain ⟨x₀, hx₀⟩ := hU_ne
  let γ : ℝ →ᵃ[ℝ] F := AffineMap.lineMap x₀ x
  have hγ_poly : IsPolynomialFun (f ∘ γ) := hf.comp_affineMap γ
  obtain ⟨p, hp⟩ := isPolynomialFun_real_iff.mp hγ_poly
  have hγ_cont : Continuous γ := by
    have : (γ : ℝ → F) = fun t : ℝ ↦ t • (x - x₀) + x₀ := by
      ext t
      simp [γ, AffineMap.lineMap_apply]
    rw [this]
    exact (continuous_id.smul continuous_const).add continuous_const
  have hpre : IsOpen (γ ⁻¹' U) := hU_open.preimage hγ_cont
  have h0_mem : (0 : ℝ) ∈ γ ⁻¹' U := by simpa [γ] using hx₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre 0 h0_mem
  have hp_zero : p = 0 := by
    by_contra hp_ne
    have hfin : (Ioo (-ε) ε).Finite := by
      refine (p.rootSet_finite ℝ).subset fun t ht ↦ ?_
      rw [Polynomial.mem_rootSet_of_ne hp_ne, Polynomial.coe_aeval_eq_eval, ← hp t]
      apply hzero (γ t)
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ht
    exact (Ioo_infinite (by linarith : -ε < ε)) hfin
  have h1 := hp 1
  simpa [γ, hp_zero] using h1

end Polynomial

/-! ### Belousov–Klatte polynomial attainment and sublevel projection theorems -/

section BelousovKlatte

private def affineLine {E : Type*} [AddCommGroup E] [Module ℝ E] (x d : E) : ℝ →ᵃ[ℝ] E where
  toFun s := x + s • d
  linear := LinearMap.toSpanSingleton ℝ E d
  map_vadd' s₁ s₂ := by simp only [vadd_eq_add, LinearMap.toSpanSingleton_apply, add_smul]; abel

private lemma affineLine_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (x d : E) (s : ℝ) :
    affineLine x d s = x + s • d := rfl

private lemma isClosed_of_forall_isClosed_starProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : Set E}
    (hF_proj : ∀ W : Submodule ℝ E, IsClosed (W.starProjection '' F)) : IsClosed F := by
  simpa [Submodule.starProjection_top] using hF_proj ⊤

private lemma isClosed_linearMap_image_of_forall_isClosed_starProjection {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set V}
    (hA_proj : ∀ U : Submodule ℝ V, IsClosed (U.starProjection '' A)) (L : V →ₗ[ℝ] E) :
    IsClosed (L '' A) := by
  let K : Submodule ℝ V := LinearMap.ker L
  let U : Submodule ℝ V := Kᗮ
  let L_U : U →ₗ[ℝ] LinearMap.range L := L.rangeRestrict.domRestrict U
  have hinj : Function.Injective L_U := by
    intro u₁ u₂ h
    have hsub : (u₁ - u₂ : V) ∈ K := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact congrArg Subtype.val h
    have horth : (u₁ - u₂ : V) ∈ Kᗮ := U.sub_mem u₁.2 u₂.2
    have hzero : (u₁ - u₂ : V) = 0 :=
      inner_self_eq_zero.mp ((Submodule.mem_orthogonal K _).mp horth _ hsub)
    exact Subtype.ext (sub_eq_zero.mp hzero)
  have hsurj : Function.Surjective L_U := by
    rintro ⟨y, v, rfl⟩
    refine ⟨⟨U.starProjection v, U.starProjection_apply_mem v⟩, Subtype.ext ?_⟩
    have hvK : v - U.starProjection v ∈ K := by
      have : v - U.starProjection v ∈ Uᗮ := Submodule.sub_starProjection_mem_orthogonal v
      rwa [Submodule.orthogonal_orthogonal] at this
    change L (U.starProjection v) = L v
    have hsub0 : L (v - U.starProjection v) = 0 := LinearMap.mem_ker.mp hvK
    rw [map_sub, sub_eq_zero] at hsub0
    exact hsub0.symm
  let e : U ≃L[ℝ] LinearMap.range L :=
    (LinearEquiv.ofBijective L_U ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  let incl : LinearMap.range L →ₗ[ℝ] E := (LinearMap.range L).subtype
  have hincl_closed : IsClosedMap incl :=
    (LinearMap.isClosedEmbedding_of_injective (LinearMap.range L).ker_subtype).isClosedMap
  have himg : L '' A = incl '' (e '' ((↑) ⁻¹' (U.starProjection '' A))) := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hvK : v - U.starProjection v ∈ K := by
        have : v - U.starProjection v ∈ Uᗮ := Submodule.sub_starProjection_mem_orthogonal v
        rwa [Submodule.orthogonal_orthogonal] at this
      refine ⟨e ⟨U.starProjection v, U.starProjection_apply_mem v⟩, ?_, ?_⟩
      · exact ⟨⟨U.starProjection v, U.starProjection_apply_mem v⟩, ⟨v, hv, rfl⟩, rfl⟩
      · change L (U.starProjection v) = L v
        have hsub0 : L (v - U.starProjection v) = 0 := LinearMap.mem_ker.mp hvK
        rw [map_sub, sub_eq_zero] at hsub0
        exact hsub0.symm
    · rintro ⟨_, ⟨⟨u, huU⟩, ⟨v, hvA, hvu⟩, rfl⟩, rfl⟩
      have hu_eq : u = U.starProjection v := hvu.symm
      have hvK : v - u ∈ K := by
        rw [hu_eq]
        have : v - U.starProjection v ∈ Uᗮ := Submodule.sub_starProjection_mem_orthogonal v
        rwa [Submodule.orthogonal_orthogonal] at this
      refine ⟨v, hvA, ?_⟩
      change L v = L u
      have hsub0 : L (v - u) = 0 := LinearMap.mem_ker.mp hvK
      rwa [map_sub, sub_eq_zero] at hsub0
  rw [himg]
  exact hincl_closed _
    (e.toHomeomorph.isClosedMap _ ((hA_proj U).preimage continuous_subtype_val))

private lemma isClosed_starProjection_subspace_translate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : Set E}
    (hF_proj : ∀ W : Submodule ℝ E, IsClosed (W.starProjection '' F)) (V : Submodule ℝ E)
    (x₀ : E) (hF_sub : ∀ y ∈ F, y - x₀ ∈ V) (U : Submodule ℝ V) :
    IsClosed (U.starProjection '' {v : V | x₀ + (v : E) ∈ F}) := by
  let U_E : Submodule ℝ E := U.map V.subtypeₗᵢ.toLinearMap
  have hmap : ∀ v : V, (V.subtypeₗᵢ : V → E) (U.starProjection v) = U_E.starProjection v :=
    fun v ↦ V.subtypeₗᵢ.map_starProjection U v
  have hpre : U.starProjection '' {v : V | x₀ + (v : E) ∈ F} =
      (fun v : V ↦ (v : E) + U_E.starProjection x₀) ⁻¹' (U_E.starProjection '' F) := by
    ext u
    constructor
    · rintro ⟨v, hvF, rfl⟩
      change (V.subtypeₗᵢ : V → E) (U.starProjection v) + U_E.starProjection x₀ ∈
        U_E.starProjection '' F
      rw [hmap v, add_comm, ← map_add]
      exact ⟨x₀ + (v : E), hvF, rfl⟩
    · rintro ⟨y, hyF, hyu⟩
      let v : V := ⟨y - x₀, hF_sub y hyF⟩
      have hy : x₀ + (v : E) = y := by simp [v]
      refine ⟨v, ?_, ?_⟩
      · change x₀ + (v : E) ∈ F
        rwa [hy]
      apply V.subtype_injective
      change (V.subtypeₗᵢ : V → E) (U.starProjection v) = (u : E)
      rw [hmap v]
      have h1 : U_E.starProjection y = U_E.starProjection x₀ + U_E.starProjection v := by
        rw [← hy, map_add]
      calc
        U_E.starProjection (v : E) = U_E.starProjection y - U_E.starProjection x₀ :=
          eq_sub_of_add_eq' h1.symm
        _ = ((u : E) + U_E.starProjection x₀) - U_E.starProjection x₀ := by rw [hyu]
        _ = (u : E) := add_sub_cancel_right _ _
  rw [hpre]
  exact (hF_proj U_E).preimage (continuous_subtype_val.add continuous_const)

private lemma mem_recessionCone_of_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS_conv : Convex ℝ S) (hS_closed : IsClosed S) {p₀ d : E} (hp₀ : p₀ ∈ S)
    (hray : ∀ t : ℝ, 0 ≤ t → p₀ + t • d ∈ S) : d ∈ Set.recessionCone ℝ S := by
  change d ∈ (Set.recessionCone ℝ S : Set E)
  rw [hS_conv.recessionCone_eq_asymptoticCone hS_closed ⟨p₀, hp₀⟩, mem_asymptoticCone_iff]
  refine (tendsto_id.atTop_smul_const_tendsto_asymptoticNhds d).asymptoticNhds_vadd_const p₀
    |>.frequently (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa [vadd_eq_add, add_comm] using hray t ht

private lemma exists_unit_recession_of_unbounded_seq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} (hS_conv : Convex ℝ S)
    (hS_closed : IsClosed S) {p₀ : E} (hp₀ : p₀ ∈ S) {x : ℕ → E} (hx : ∀ k, x k ∈ S)
    (hunbdd : Tendsto (fun k ↦ ‖x k - p₀‖) atTop atTop) :
    ∃ (d : E) (φ : ℕ → ℕ), StrictMono φ ∧ ‖d‖ = 1 ∧ d ∈ Set.recessionCone ℝ S ∧
      Tendsto (fun k ↦ ‖x (φ k) - p₀‖⁻¹ • (x (φ k) - p₀)) atTop (𝓝 d) := by
  obtain ⟨N, hN⟩ := (hunbdd.eventually_ge_atTop (1 : ℝ)).exists_forall_of_atTop
  let u : ℕ → E := fun k ↦ ‖x (k + N) - p₀‖⁻¹ • (x (k + N) - p₀)
  have hu_mem : ∀ k, u k ∈ Metric.sphere (0 : E) 1 := fun k ↦ by
    have hpos : 0 < ‖x (k + N) - p₀‖ :=
      lt_of_lt_of_le zero_lt_one (hN (k + N) (Nat.le_add_left N k))
    rw [Metric.mem_sphere, dist_zero_right]
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  obtain ⟨d, hd_sphere, ψ, hψ_mono, hψ_tend⟩ := (isCompact_sphere (0 : E) 1).isSeqCompact hu_mem
  have hd_norm : ‖d‖ = 1 := by simpa using hd_sphere
  let φ : ℕ → ℕ := fun k ↦ ψ k + N
  have hφ_mono : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hψ_mono hab) N
  have hray : ∀ t : ℝ, 0 ≤ t → p₀ + t • d ∈ S := fun t ht ↦ by
    refine hS_closed.mem_of_tendsto (tendsto_const_nhds.add (hψ_tend.const_smul t)) ?_
    filter_upwards [(hunbdd.comp hφ_mono.tendsto_atTop).eventually_ge_atTop (max t 1)] with k hk
    have hpos : 0 < ‖x (φ k) - p₀‖ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right t 1) hk)
    have htle : t ≤ ‖x (φ k) - p₀‖ := le_trans (le_max_left t 1) hk
    set α : ℝ := t / ‖x (φ k) - p₀‖
    change p₀ + t • u (ψ k) ∈ S
    have hcomb : p₀ + t • u (ψ k) = (1 - α) • p₀ + α • x (φ k) := by
      dsimp [u, φ, α]
      rw [smul_smul, div_eq_mul_inv]
      module
    rw [hcomb]
    exact hS_conv hp₀ (hx (φ k)) (by linarith [(div_le_one hpos).mpr htle])
      (div_nonneg ht hpos.le) (by ring)
  exact ⟨d, φ, hφ_mono, hd_norm, mem_recessionCone_of_ray hS_conv hS_closed hp₀ hray, hψ_tend⟩

private lemma exists_nonzero_recession_of_unbounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} (hS_conv : Convex ℝ S)
    (hS_closed : IsClosed S) (hS_ne : S.Nonempty) (hunbdd : ¬ Bornology.IsBounded S) :
    ∃ d ∈ Set.recessionCone ℝ S, d ≠ 0 := by
  obtain ⟨p₀, hp₀⟩ := hS_ne
  have hex : ∀ k : ℕ, ∃ x ∈ S, (k : ℝ) + 1 ≤ ‖x - p₀‖ := fun k ↦ by
    by_contra h
    push Not at h
    apply hunbdd
    exact (Metric.isBounded_closedBall (x := p₀) (r := (k : ℝ) + 1)).subset fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (h x hx).le
  choose seq hseqS hseqNorm using hex
  have htend : Tendsto (fun k : ℕ ↦ ‖seq k - p₀‖) atTop atTop :=
    tendsto_atTop_mono (f := fun k : ℕ ↦ (k : ℝ) + 1) hseqNorm
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨d, _, _, hd_norm, hd_rec, _⟩ :=
    exists_unit_recession_of_unbounded_seq hS_conv hS_closed hp₀ hseqS htend
  exact ⟨d, hd_rec, fun h0 ↦ by simp [h0] at hd_norm⟩

private lemma finrank_orthogonal_span_singleton_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {d : E} (hd : d ≠ 0) :
    Module.finrank ℝ (ℝ ∙ d)ᗮ < Module.finrank ℝ E := by
  refine Submodule.finrank_lt fun htop ↦ hd ?_
  have hd_mem : d ∈ (ℝ ∙ d)ᗮ := htop ▸ Submodule.mem_top
  exact inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hd_mem)

private lemma isClosed_starProjection_orthogonal_preimage {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : Set E}
    (hF_proj : ∀ W : Submodule ℝ E, IsClosed (W.starProjection '' F)) (H : Submodule ℝ E)
    (W' : Submodule ℝ H) :
    IsClosed (W'.starProjection '' ((↑) ⁻¹' (H.starProjection '' F) : Set H)) := by
  let W'_E : Submodule ℝ E := W'.map H.subtypeₗᵢ.toLinearMap
  have hle : W'_E ≤ H := by
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  have hmap : ∀ u : H, (H.subtypeₗᵢ : H → E) (W'.starProjection u) = W'_E.starProjection (u : E) :=
    fun u ↦ H.subtypeₗᵢ.map_starProjection W' u
  have hpre : W'.starProjection '' ((↑) ⁻¹' (H.starProjection '' F) : Set H) =
      (↑) ⁻¹' (W'_E.starProjection '' F) := by
    ext w
    constructor
    · rintro ⟨u, ⟨x, hxF, hxu⟩, rfl⟩
      change (H.subtypeₗᵢ : H → E) (W'.starProjection u) ∈ W'_E.starProjection '' F
      rw [hmap u, ← hxu]
      have hcomp := DFunLike.congr_fun
        (Submodule.starProjection_comp_starProjection_of_le hle) x
      simpa using ⟨x, hxF, hcomp.symm⟩
    · rintro ⟨x, hxF, hxw⟩
      let u : H := ⟨H.starProjection x, H.starProjection_apply_mem x⟩
      refine ⟨u, ⟨x, hxF, rfl⟩, ?_⟩
      apply H.subtype_injective
      change (H.subtypeₗᵢ : H → E) (W'.starProjection u) = (w : E)
      rw [hmap u]
      have hcomp := DFunLike.congr_fun
        (Submodule.starProjection_comp_starProjection_of_le hle) x
      exact hcomp.trans hxw
  rw [hpre]
  exact (hF_proj W'_E).preimage continuous_subtype_val

private lemma exists_isMinOn_poly_aux :
    ∀ (n : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = n →
      ∀ {F : Set E}, Convex ℝ F →
      (∀ W : Submodule ℝ E, IsClosed (W.starProjection '' F)) →
      ∀ {f : E → ℝ}, IsPolynomialFun f → BddBelow (f '' F) →
      (∃ α : ℝ, ({x ∈ F | f x ≤ α}).Nonempty ∧ Convex ℝ {x ∈ F | f x ≤ α}) →
      ∃ x ∈ F, IsMinOn f F x := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E _ _ _ hdim F hF_conv hF_proj f hf hbdd hsub
    rcases hsub with ⟨α, ⟨x₀, hx₀F, hx₀α⟩, hSα_conv⟩
    set Sα : Set E := {x ∈ F | f x ≤ α}
    by_cases hspan : affineSpan ℝ F = ⊤
    · by_cases hmin₀ : ∀ y ∈ F, α ≤ f y
      · exact ⟨x₀, hx₀F, fun y hy ↦ le_trans hx₀α (hmin₀ y hy)⟩
      · push Not at hmin₀
        obtain ⟨p₁, hp₁F, hp₁α⟩ := hmin₀
        obtain ⟨p₂, hp₂_int⟩ := (hF_conv.interior_nonempty_iff_affineSpan_eq_top).mpr hspan
        have hf_cont : Continuous f := hf.continuous
        let seg : ℝ → E := fun t ↦ p₁ + t • (p₂ - p₁)
        have hseg_cont : Continuous seg :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), f (seg t) < α :=
          (isOpen_Iio.preimage (hf_cont.comp hseg_cont)).mem_nhds (by simpa [seg] using hp₁α)
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
        let t₀ : ℝ := min (δ / 2) 1
        have ht₀_mem : t₀ ∈ Ioc (0 : ℝ) 1 :=
          ⟨lt_min (half_pos hδ_pos) zero_lt_one, min_le_right _ _⟩
        have ht₀_lt : dist t₀ 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_mem.1]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
        have hseg_int : seg t₀ ∈ interior F :=
          hF_conv.add_smul_mem_interior hp₁F (by simpa using hp₂_int) ht₀_mem
        let U : Set E := interior F ∩ f ⁻¹' Iio α
        have hU_open : IsOpen U := isOpen_interior.inter (isOpen_Iio.preimage hf_cont)
        have hU_ne : U.Nonempty := ⟨seg t₀, hseg_int, hδ ht₀_lt⟩
        have hU_sub : U ⊆ Sα := fun _ ⟨hz_int, hz_lt⟩ ↦ ⟨interior_subset hz_int, le_of_lt hz_lt⟩
        have hSα_closed : IsClosed Sα :=
          (isClosed_of_forall_isClosed_starProjection hF_proj).inter (isClosed_Iic.preimage hf_cont)
        by_cases hSα_bdd : Bornology.IsBounded Sα
        · obtain ⟨x_star, hx_star_mem, hx_star_min⟩ :=
            (Metric.isCompact_of_isClosed_isBounded hSα_closed hSα_bdd).exists_isMinOn
              ⟨x₀, hx₀F, hx₀α⟩ hf_cont.continuousOn
          refine ⟨x_star, hx_star_mem.1, fun y hyF ↦ ?_⟩
          by_cases hyα : f y ≤ α
          · exact hx_star_min ⟨hyF, hyα⟩
          · push Not at hyα
            exact le_trans hx_star_mem.2 (le_of_lt hyα)
        · obtain ⟨d, hd_rec, hd_ne⟩ :=
            exists_nonzero_recession_of_unbounded hSα_conv hSα_closed ⟨x₀, hx₀F, hx₀α⟩ hSα_bdd
          rcases hbdd with ⟨γ, hγ⟩
          have hconst_Sα : ∀ x ∈ Sα, ∀ t : ℝ, f (x + t • d) = f x := by
            intro x hx t
            let ray : ℝ →ᵃ[ℝ] E := affineLine x d
            obtain ⟨p, hp⟩ := isPolynomialFun_real_iff.mp (hf.comp_affineMap ray)
            have hlow : BddBelow ((fun s : ℝ ↦ p.eval s) '' Ici 0) := by
              refine ⟨γ, ?_⟩
              rintro _ ⟨s, hs0, rfl⟩
              have hxs := (Set.mem_recessionCone.mp hd_rec x hx s hs0).1
              have hle := hγ ⟨x + s • d, hxs, rfl⟩
              simpa [ray, affineLine_apply, ← hp s] using hle
            have hhigh : BddAbove ((fun s : ℝ ↦ p.eval s) '' Ici 0) := by
              refine ⟨α, ?_⟩
              rintro _ ⟨s, hs0, rfl⟩
              have hxs := (Set.mem_recessionCone.mp hd_rec x hx s hs0).2
              simpa [ray, affineLine_apply, ← hp s] using hxs
            have hpt := eval_eq_eval_zero_of_bddBelow_of_bddAbove_Ici hlow hhigh t
            have ht_eq := hp t
            have h0_eq := hp 0
            simp only [Function.comp_apply, ray, affineLine_apply, zero_smul, add_zero]
              at ht_eq h0_eq
            linarith
          have hconst_all : ∀ t : ℝ, ∀ x : E, f (x + t • d) = f x := by
            intro t
            let T_d : E →ᵃ[ℝ] E := AffineEquiv.vaddConst ℝ (t • d)
            have hdiff_poly : IsPolynomialFun (fun x : E ↦ f (x + t • d) - f x) := by
              have h2 : (fun x : E ↦ f (x + t • d) - f x) = (f ∘ T_d) - f := by
                ext x; simp [T_d, vadd_eq_add]
              rw [h2]; exact (hf.comp_affineMap T_d).sub hf
            exact fun x ↦ sub_eq_zero.mp (eq_zero_of_isPolynomialFun_of_isOpen hdiff_poly hU_open
              hU_ne (fun z hz ↦ sub_eq_zero.mpr (hconst_Sα z (hU_sub hz) t)) x)
          let H : Submodule ℝ E := (ℝ ∙ d)ᗮ
          have hdimH : Module.finrank ℝ H < n := hdim ▸ finrank_orthogonal_span_singleton_lt hd_ne
          let F_H : Set H := (↑) ⁻¹' (H.starProjection '' F)
          let f_H : H → ℝ := fun u ↦ f (u : E)
          have hf_proj : ∀ x : E, f (H.starProjection x) = f x := fun x ↦ by
            have hmem : x - H.starProjection x ∈ ℝ ∙ d := by
              have := Submodule.sub_starProjection_mem_orthogonal (K := H) x
              rwa [Submodule.orthogonal_orthogonal] at this
            obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
            have hx_eq : x = H.starProjection x + t • d := by
              rw [ht, add_sub_cancel]
            conv_rhs => rw [hx_eq, hconst_all t (H.starProjection x)]
          have hF_H_conv : Convex ℝ F_H :=
            (hF_conv.linear_image H.starProjection.toLinearMap).linear_preimage H.subtype
          have hbdd_H : BddBelow (f_H '' F_H) := ⟨γ, by
            rintro _ ⟨u, ⟨x, hxF, hxu⟩, rfl⟩
            change γ ≤ f (u : E); rw [← hxu, hf_proj x]; exact hγ ⟨x, hxF, rfl⟩⟩
          have hsub_H : ∃ β : ℝ, ({u ∈ F_H | f_H u ≤ β}).Nonempty ∧
              Convex ℝ {u ∈ F_H | f_H u ≤ β} := by
            refine ⟨α, ⟨⟨H.starProjection x₀, H.starProjection_apply_mem x₀⟩, ⟨x₀, hx₀F, rfl⟩,
              by change f (H.starProjection x₀) ≤ α; rwa [hf_proj x₀]⟩, ?_⟩
            have heq : {u ∈ F_H | f_H u ≤ α} = (↑) ⁻¹' (H.starProjection '' Sα) := by
              ext u; constructor
              · rintro ⟨⟨x, hxF, hxu⟩, hfu⟩; exact ⟨x, ⟨hxF, by rwa [← hf_proj x, hxu]⟩, hxu⟩
              · rintro ⟨x, ⟨hxF, hfx⟩, hxu⟩
                exact ⟨⟨x, hxF, hxu⟩, by change f (u : E) ≤ α; rwa [← hxu, hf_proj x]⟩
            rw [heq]; exact (hSα_conv.linear_image H.starProjection.toLinearMap).linear_preimage
              H.subtype
          obtain ⟨u_star, ⟨x_star, hx_star_F, hxu_star⟩, hu_min⟩ :=
            ih (Module.finrank ℝ H) hdimH rfl hF_H_conv
              (isClosed_starProjection_orthogonal_preimage hF_proj H)
              (hf.comp_affineMap H.subtype.toAffineMap) hbdd_H hsub_H
          refine ⟨x_star, hx_star_F, fun y hyF ↦ ?_⟩
          have hle := hu_min ⟨y, hyF, rfl⟩
          change f (u_star : E) ≤ f (H.starProjection y) at hle
          rwa [← hxu_star, hf_proj x_star, hf_proj y] at hle
    · let V : Submodule ℝ E := vectorSpan ℝ F
      have hV_ne_top : V ≠ ⊤ := fun htop ↦ hspan <| by
        rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x₀, subset_affineSpan ℝ F hx₀F⟩,
          direction_affineSpan]
        exact htop
      have hdimV : Module.finrank ℝ V < n := hdim ▸ Submodule.finrank_lt hV_ne_top
      have hF_sub : ∀ y ∈ F, y - x₀ ∈ V := fun y hy ↦ vsub_mem_vectorSpan ℝ hy hx₀F
      let F' : Set V := {v : V | x₀ + (v : E) ∈ F}
      let T : V →ᵃ[ℝ] E := (AffineEquiv.vaddConst ℝ x₀).toAffineMap.comp V.subtype.toAffineMap
      have hT : ∀ v : V, T v = x₀ + (v : E) := fun v ↦ by simp [T, vadd_eq_add, add_comm]
      have hTF : T ⁻¹' F = F' := by ext v; simp [F', hT]
      have hF'_conv : Convex ℝ F' := hTF ▸ hF_conv.affine_preimage T
      have hbdd' : BddBelow ((f ∘ T) '' F') := by
        rcases hbdd with ⟨γ, hγ⟩
        refine ⟨γ, ?_⟩
        rintro _ ⟨v, hvF', rfl⟩
        exact hγ ⟨x₀ + (v : E), hvF', by simp [Function.comp_apply, hT]⟩
      have hsub' : ∃ β : ℝ, ({v ∈ F' | (f ∘ T) v ≤ β}).Nonempty ∧
          Convex ℝ {v ∈ F' | (f ∘ T) v ≤ β} := by
        refine ⟨α, ⟨0, by simpa [F'] using hx₀F, by simpa [hT] using hx₀α⟩, ?_⟩
        have heq : {v ∈ F' | (f ∘ T) v ≤ α} = T ⁻¹' Sα := by ext v; simp [F', Sα, hT]
        rw [heq]; exact hSα_conv.affine_preimage T
      obtain ⟨v_star, hv_star_F', hv_min⟩ :=
        ih (Module.finrank ℝ V) hdimV rfl hF'_conv
          (isClosed_starProjection_subspace_translate hF_proj V x₀ hF_sub)
          (hf.comp_affineMap T) hbdd' hsub'
      refine ⟨x₀ + (v_star : E), hv_star_F', fun y hyF ↦ ?_⟩
      let vy : V := ⟨y - x₀, hF_sub y hyF⟩
      have hy_eq : x₀ + (vy : E) = y := by simp [vy]
      have hvy : vy ∈ F' := by change x₀ + (vy : E) ∈ F; rwa [hy_eq]
      have hle := hv_min hvy
      simpa [Function.comp_apply, hT, hy_eq] using hle

/-- **Belousov–Klatte Convex Polynomial Attainment Theorem**: on any convex subset `F` of a
finite-dimensional real inner product space `E` whose orthogonal projections `W.starProjection '' F`
are all closed, every polynomial function `f` bounded below on `F` that possesses at least one
nonempty convex sublevel set `{x ∈ F | f x ≤ α}` attains its global minimum on `F`. -/
theorem exists_isMinOn_isPolynomialFun_of_forall_isClosed_starProjection {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : Set E}
    (hF_conv : Convex ℝ F) (hF_proj : ∀ W : Submodule ℝ E, IsClosed (W.starProjection '' F))
    {f : E → ℝ} (hf : IsPolynomialFun f) (hbdd : BddBelow (f '' F))
    (hsub : ∃ α : ℝ, ({x ∈ F | f x ≤ α}).Nonempty ∧ Convex ℝ {x ∈ F | f x ≤ α}) :
    ∃ x ∈ F, IsMinOn f F x :=
  exists_isMinOn_poly_aux (Module.finrank ℝ E) rfl hF_conv hF_proj hf hbdd hsub

private lemma slope_le_of_midpoint_ray_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F₀ : Set E} {d : E} (hd_recF₀ : d ∈ Set.recessionCone ℝ F₀) {g ψ : E → ℝ}
    (hg_conv : ConvexOn ℝ F₀ g) (hray : ∀ t : ℝ, ∀ x : E, g (x + t • d) = g x + t * ψ x)
    {u v : E} (hu : u ∈ F₀) (h2v : (2 : ℝ) • v - u ∈ F₀) : ψ v ≤ ψ u := by
  by_contra hgt
  push Not at hgt
  let δ : ℝ := ψ v - ψ u
  have hδ_pos : 0 < δ := sub_pos.mpr hgt
  let B : ℝ := |g u + g ((2 : ℝ) • v - u) - 2 * g v|
  let t : ℝ := (B + 2) / δ
  have hu2t : u + (2 * t) • d ∈ F₀ :=
    Set.mem_recessionCone.mp hd_recF₀ u hu (2 * t) (by positivity)
  have hmid := hg_conv.2 hu2t h2v (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hpt_eq : (1 / 2 : ℝ) • (u + (2 * t) • d) + (1 / 2 : ℝ) • ((2 : ℝ) • v - u) =
      v + t • d := by module
  rw [hpt_eq, hray t v, hray (2 * t) u] at hmid
  simp only [smul_eq_mul] at hmid
  have hle_B : g u + g ((2 : ℝ) • v - u) - 2 * g v ≤ B := le_abs_self _
  have hmul : t * ψ v - t * ψ u = B + 2 := by
    have htd : t * δ = B + 2 := div_mul_cancel₀ (B + 2) hδ_pos.ne'
    calc
      t * ψ v - t * ψ u = t * δ := by dsimp [δ]; ring
      _ = B + 2 := htd
  have h2mid : 2 * (t * ψ v - t * ψ u) ≤ g u + g ((2 : ℝ) • v - u) - 2 * g v := by linarith
  rw [hmul] at h2mid
  have hB_nonneg : 0 ≤ B := abs_nonneg _
  linarith

private lemma exists_ray_slope_of_convexOn_sublevel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F₀ : Set E}
    (hint : (interior F₀).Nonempty) {p₀ d : E} (hp₀F₀ : p₀ ∈ F₀)
    (hd_recF₀ : d ∈ Set.recessionCone ℝ F₀) {g : E → ℝ} (hg : IsPolynomialFun g)
    (hg_conv : ConvexOn ℝ F₀ g) (hp₀_ray : ∀ t : ℝ, 0 ≤ t → g (p₀ + t • d) ≤ 0) :
    ∃ c_d : ℝ, c_d ≤ 0 ∧ ∀ x : E, ∀ t : ℝ, g (x + t • d) = g x + t * c_d := by
  let T₁ : E →ᵃ[ℝ] E := AffineEquiv.vaddConst ℝ d
  let ψ : E → ℝ := fun x ↦ g (x + d) - g x
  have hψ_poly : IsPolynomialFun ψ := by
    have h2 : ψ = (g ∘ T₁) - g := by ext x; simp [ψ, T₁, vadd_eq_add, add_comm]
    rw [h2]; exact (hg.comp_affineMap T₁).sub hg
  have hray_int : ∀ x ∈ interior F₀, ψ x ≤ 0 ∧ ∀ t : ℝ, g (x + t • d) = g x + t * ψ x := by
    intro x hx_int
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
    let ε : ℝ := min (1 / 2) (r / (2 * (‖x - p₀‖ + 1)))
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    have h1mε_pos : 0 < 1 - ε := sub_pos.mpr (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
    let z : E := (1 - ε)⁻¹ • (x - ε • p₀)
    have hz_dist : dist z x < r := by
      have hzx : z - x = (ε / (1 - ε)) • (x - p₀) := by
        dsimp [z]; rw [div_eq_mul_inv, mul_comm ε, ← smul_smul]
        conv_lhs => rhs; rw [(inv_smul_smul₀ h1mε_pos.ne' x).symm]
        rw [← smul_sub]; congr 1; module
      rw [dist_eq_norm, hzx, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε_pos h1mε_pos)]
      have h1mε_ge : (1 / 2 : ℝ) ≤ 1 - ε := by
        linarith [min_le_left (1 / 2) (r / (2 * (‖x - p₀‖ + 1)))]
      have hdiv_le : ε / (1 - ε) ≤ 2 * ε := by rw [div_le_iff₀ h1mε_pos]; nlinarith
      calc
        (ε / (1 - ε)) * ‖x - p₀‖ ≤ (2 * ε) * ‖x - p₀‖ :=
          mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg _)
        _ ≤ (2 * (r / (2 * (‖x - p₀‖ + 1)))) * ‖x - p₀‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two) (norm_nonneg _)
        _ = r * (‖x - p₀‖ / (‖x - p₀‖ + 1)) := by field_simp
        _ < r * 1 := mul_lt_mul_of_pos_left
          ((div_lt_one (by positivity)).mpr (lt_add_one _)) hr_pos
        _ = r := mul_one r
    have hzF₀ : z ∈ F₀ := interior_subset (hr_ball hz_dist)
    let ray_x : ℝ →ᵃ[ℝ] E := affineLine x d
    obtain ⟨p, hp⟩ := isPolynomialFun_real_iff.mp (hg.comp_affineMap ray_x)
    have hp_conv : ConvexOn ℝ (Ici 0) (fun t : ℝ ↦ p.eval t) := by
      have heq : (fun t : ℝ ↦ p.eval t) = g ∘ ray_x := funext fun t ↦ (hp t).symm
      rw [heq]
      exact (hg_conv.comp_affineMap ray_x).subset
        (fun t ht ↦ Set.mem_recessionCone.mp hd_recF₀ x (interior_subset hx_int) t ht)
        (convex_Ici 0)
    have hp_bdd : BddAbove ((fun t : ℝ ↦ p.eval t) '' Ici 0) := by
      refine ⟨(1 - ε) * g z, ?_⟩
      rintro _ ⟨t, ht0, rfl⟩
      have hp0_mem : p₀ + (t / ε) • d ∈ F₀ :=
        Set.mem_recessionCone.mp hd_recF₀ p₀ hp₀F₀ (t / ε) (div_nonneg ht0 hε_pos.le)
      have hcomb : x + t • d = ε • (p₀ + (t / ε) • d) + (1 - ε) • z := by
        dsimp [z]
        rw [smul_smul (1 - ε) (1 - ε)⁻¹, mul_inv_cancel₀ h1mε_pos.ne', one_smul, smul_add,
          smul_smul, mul_div_cancel₀ _ hε_pos.ne']
        abel
      have hjensen := hg_conv.2 hp0_mem hzF₀ hε_pos.le h1mε_pos.le (by ring)
      simp only [smul_eq_mul] at hjensen
      change p.eval t ≤ (1 - ε) * g z
      rw [← hp t]
      simp only [Function.comp_apply, ray_x, affineLine_apply, hcomb]
      linarith [mul_nonpos_of_nonneg_of_nonpos hε_pos.le
        (hp₀_ray (t / ε) (div_nonneg ht0 hε_pos.le))]
    obtain ⟨a, b, ha_nonpos, hab⟩ := exists_affine_of_convexOn_of_bddAbove_Ici hp_conv hp_bdd
    have hb : b = g x := by
      have h0 := hp 0
      simp only [Function.comp_apply, ray_x, affineLine_apply, zero_smul, add_zero, hab 0,
        mul_zero, zero_add] at h0
      exact h0.symm
    have ha : a = ψ x := by
      have h1 := hp 1
      simp only [Function.comp_apply, ray_x, affineLine_apply, one_smul, hab 1, mul_one, hb] at h1
      dsimp [ψ]
      linarith
    refine ⟨ha ▸ ha_nonpos, fun t ↦ ?_⟩
    have hpt := hp t
    simp only [Function.comp_apply, ray_x, affineLine_apply, hab t, hb, ha] at hpt
    linarith
  have hray_all : ∀ t : ℝ, ∀ x : E, g (x + t • d) = g x + t * ψ x := by
    intro t
    let T_t : E →ᵃ[ℝ] E := AffineEquiv.vaddConst ℝ (t • d)
    have hdiff_poly : IsPolynomialFun (fun x : E ↦ g (x + t • d) - (g x + t * ψ x)) := by
      have h2 : (fun x : E ↦ g (x + t • d) - (g x + t * ψ x)) = (g ∘ T_t) - g - t • ψ := by
        ext x
        simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, T_t,
          AffineEquiv.coe_toAffineMap, AffineEquiv.vaddConst_apply, vadd_eq_add]
        ring
      rw [h2]; exact ((hg.comp_affineMap T_t).sub hg).sub (hψ_poly.smul t)
    exact fun x ↦ sub_eq_zero.mp (eq_zero_of_isPolynomialFun_of_isOpen hdiff_poly isOpen_interior
      hint (fun z hz ↦ sub_eq_zero.mpr ((hray_int z hz).2 t)) x)
  obtain ⟨x₀, hx₀_int⟩ := hint
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
  have hψ_ball : ∀ w ∈ Metric.ball x₀ (r / 3), ψ w = ψ x₀ := by
    intro w hw
    have hw_norm : ‖w - x₀‖ < r / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have h2x_mem : (2 : ℝ) • x₀ - w ∈ F₀ := interior_subset <| hr_ball <| by
      rw [Metric.mem_ball, dist_eq_norm, show (2 : ℝ) • x₀ - w - x₀ = -(w - x₀) by module, norm_neg]
      linarith
    have h2w_mem : (2 : ℝ) • w - x₀ ∈ F₀ := interior_subset <| hr_ball <| by
      rw [Metric.mem_ball, dist_eq_norm, show (2 : ℝ) • w - x₀ - x₀ = (2 : ℝ) • (w - x₀) by module,
        norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two]; linarith
    have hwF₀ : w ∈ F₀ :=
      interior_subset (hr_ball (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith)))
    exact le_antisymm
      (slope_le_of_midpoint_ray_convex hd_recF₀ hg_conv hray_all (interior_subset hx₀_int) h2w_mem)
      (slope_le_of_midpoint_ray_convex hd_recF₀ hg_conv hray_all hwF₀ h2x_mem)
  have hψ_const : ∀ x : E, ψ x = ψ x₀ := fun x ↦ sub_eq_zero.mp <|
    eq_zero_of_isPolynomialFun_of_isOpen (hψ_poly.sub (isPolynomialFun_const (ψ x₀)))
      Metric.isOpen_ball ⟨x₀, Metric.mem_ball_self (by positivity)⟩
      (fun w hw ↦ sub_eq_zero.mpr (hψ_ball w hw)) x
  exact ⟨ψ x₀, (hray_int x₀ hx₀_int).1, fun x t ↦ by rw [hray_all t x, hψ_const x]⟩

private lemma isClosed_starProjection_sublevel_aux :
    ∀ (n : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = n →
      ∀ {F₀ : Set E}, Convex ℝ F₀ →
      (∀ W : Submodule ℝ E, IsClosed (W.starProjection '' F₀)) →
      ∀ {g : E → ℝ}, IsPolynomialFun g → ConvexOn ℝ F₀ g →
      ∀ W : Submodule ℝ E, IsClosed (W.starProjection '' {x ∈ F₀ | g x ≤ 0}) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E _ _ _ hdim F₀ hF₀_conv hF₀_proj g hg hg_conv W
    set S : Set E := {x ∈ F₀ | g x ≤ 0}
    by_cases hS_ne : S.Nonempty
    · obtain ⟨p₀, hp₀F₀, hp₀g⟩ := hS_ne
      have hF₀_closed : IsClosed F₀ := isClosed_of_forall_isClosed_starProjection hF₀_proj
      have hS_closed : IsClosed S := hF₀_closed.inter (isClosed_Iic.preimage hg.continuous)
      have hS_conv : Convex ℝ S := hg_conv.convex_le 0
      by_cases hspan : affineSpan ℝ F₀ = ⊤
      · have hint : (interior F₀).Nonempty :=
          (hF₀_conv.interior_nonempty_iff_affineSpan_eq_top).mpr hspan
        rw [← isSeqClosed_iff_isClosed]
        intro yseq y hyseq hy_tend
        have hy_F₀ : y ∈ W.starProjection '' F₀ :=
          (hF₀_proj W).mem_of_tendsto hy_tend (Eventually.of_forall fun k ↦ by
            rcases hyseq k with ⟨x, hxS, hx_eq⟩
            exact ⟨x, hxS.1, hx_eq⟩)
        obtain ⟨z₀, hz₀F₀, hz₀y⟩ := hy_F₀
        have hex_x : ∀ k, ∃ x ∈ S, W.starProjection x = yseq k := hyseq
        choose xseq hxseqS hxseq_proj using hex_x
        by_cases hbdd_seq : ∃ M : ℝ, ∃ᶠ k in atTop, ‖xseq k - p₀‖ ≤ M
        · rcases hbdd_seq with ⟨M, hfreq⟩
          have hBM_comp : IsCompact (S ∩ Metric.closedBall p₀ (max M 0)) :=
            (isCompact_closedBall p₀ (max M 0)).inter_left hS_closed
          have hfreq_mem : ∃ᶠ k in atTop, xseq k ∈ S ∩ Metric.closedBall p₀ (max M 0) :=
            hfreq.mono fun k hk ↦ ⟨hxseqS k, by
              rw [Metric.mem_closedBall, dist_eq_norm]; exact le_trans hk (le_max_left M 0)⟩
          obtain ⟨φ, hφ_mono, hφ_mem⟩ := Filter.extraction_of_frequently_atTop hfreq_mem
          obtain ⟨x_star, hx_star_mem, ψ, hψ_mono, hψ_tend⟩ := hBM_comp.isSeqCompact hφ_mem
          have hproj_tend := (W.starProjection.continuous.tendsto x_star).comp hψ_tend
          have hproj_tend' : Tendsto (fun k ↦ W.starProjection (xseq (φ (ψ k)))) atTop (𝓝 y) := by
            simp_rw [hxseq_proj]; exact hy_tend.comp (hφ_mono.comp hψ_mono).tendsto_atTop
          exact ⟨x_star, hx_star_mem.1, tendsto_nhds_unique hproj_tend hproj_tend'⟩
        · have hunbdd : Tendsto (fun k ↦ ‖xseq k - p₀‖) atTop atTop := by
            rw [Filter.tendsto_atTop]; intro M; push Not at hbdd_seq
            filter_upwards [hbdd_seq M] with k hk using le_of_lt hk
          obtain ⟨d, φ, hφ_mono, hd_norm, hd_recS, hu_tend⟩ :=
            exists_unit_recession_of_unbounded_seq hS_conv hS_closed ⟨hp₀F₀, hp₀g⟩ hxseqS hunbdd
          have hd_ne : d ≠ 0 := fun h0 ↦ by simp [h0] at hd_norm
          have hp₀_rayS : ∀ t : ℝ, 0 ≤ t → p₀ + t • d ∈ S :=
            fun t ht ↦ Set.mem_recessionCone.mp hd_recS p₀ ⟨hp₀F₀, hp₀g⟩ t ht
          have hd_recF₀ : d ∈ Set.recessionCone ℝ F₀ :=
            mem_recessionCone_of_ray hF₀_conv hF₀_closed hp₀F₀ fun t ht ↦ (hp₀_rayS t ht).1
          have hWd : W.starProjection d = 0 := by
            have h1 := (W.starProjection.continuous.tendsto d).comp hu_tend
            have hinv := tendsto_inv_atTop_zero.comp (hunbdd.comp hφ_mono.tendsto_atTop)
            have h2 : Tendsto (fun k ↦ ‖xseq (φ k) - p₀‖⁻¹ • (yseq (φ k) - W.starProjection p₀))
                atTop (𝓝 (0 : E)) := by
              simpa using hinv.smul
                ((hy_tend.comp hφ_mono.tendsto_atTop).sub tendsto_const_nhds)
            have h1' : Tendsto (fun k ↦ ‖xseq (φ k) - p₀‖⁻¹ • (yseq (φ k) - W.starProjection p₀))
                atTop (𝓝 (W.starProjection d)) := by
              refine h1.congr fun k ↦ ?_
              simp only [Function.comp_apply, map_smul, map_sub, hxseq_proj (φ k)]
            exact tendsto_nhds_unique h1' h2
          obtain ⟨c_d, hc_d_nonpos, hg_ray⟩ := exists_ray_slope_of_convexOn_sublevel hint
            hp₀F₀ hd_recF₀ hg hg_conv fun t ht ↦ (hp₀_rayS t ht).2
          rcases lt_or_eq_of_le hc_d_nonpos with hc_neg | hc_zero
          · let t_star : ℝ := max 0 (g z₀ / (-c_d))
            have hz_le0 : g (z₀ + t_star • d) ≤ 0 := by
              rw [hg_ray z₀ t_star]
              have hpos : 0 < -c_d := neg_pos.mpr hc_neg
              have hmul : g z₀ ≤ t_star * (-c_d) := by
                have := mul_le_mul_of_nonneg_right (le_max_right 0 (g z₀ / (-c_d))) hpos.le
                rwa [div_mul_cancel₀ _ hpos.ne'] at this
              linarith
            refine ⟨z₀ + t_star • d,
              ⟨Set.mem_recessionCone.mp hd_recF₀ z₀ hz₀F₀ t_star (le_max_left _ _), hz_le0⟩, ?_⟩
            rw [map_add, map_smul, hWd, smul_zero, add_zero, hz₀y]
          · let H : Submodule ℝ E := (ℝ ∙ d)ᗮ
            have hdimH : Module.finrank ℝ H < n :=
              hdim ▸ finrank_orthogonal_span_singleton_lt hd_ne
            have hW_le_H : W ≤ H := fun w hw ↦ by
              rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
              have hd_orth : d ∈ Wᗮ := (Submodule.starProjection_apply_eq_zero_iff (K := W)).mp hWd
              exact (Submodule.mem_orthogonal W d).mp hd_orth w hw
            have hg_proj : ∀ x : E, g (H.starProjection x) = g x := fun x ↦ by
              have hmem : x - H.starProjection x ∈ ℝ ∙ d := by
                have := Submodule.sub_starProjection_mem_orthogonal (K := H) x
                rwa [Submodule.orthogonal_orthogonal] at this
              obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
              have hx_eq : x = H.starProjection x + t • d := by
                rw [ht, add_sub_cancel]
              conv_rhs => rw [hx_eq, hg_ray (H.starProjection x) t, hc_zero, mul_zero, add_zero]
            let F₀_H : Set H := (↑) ⁻¹' (H.starProjection '' F₀)
            let g_H : H → ℝ := fun u ↦ g (u : E)
            have hF₀_H_conv : Convex ℝ F₀_H :=
              (hF₀_conv.linear_image H.starProjection.toLinearMap).linear_preimage H.subtype
            have hg_H_conv : ConvexOn ℝ F₀_H g_H := by
              refine ⟨hF₀_H_conv, ?_⟩
              rintro u₁ ⟨x₁, hx₁F₀, hxu₁⟩ u₂ ⟨x₂, hx₂F₀, hxu₂⟩ a b ha hb hab
              change g ((a • u₁ + b • u₂ : H) : E) ≤ a • g (u₁ : E) + b • g (u₂ : E)
              have hval : ((a • u₁ + b • u₂ : H) : E) = H.starProjection (a • x₁ + b • x₂) := by
                push_cast; rw [← hxu₁, ← hxu₂, map_add, map_smul, map_smul]
              rw [hval, hg_proj, ← hxu₁, ← hxu₂, hg_proj x₁, hg_proj x₂]
              exact hg_conv.2 hx₁F₀ hx₂F₀ ha hb hab
            have hSH_proj := ih (Module.finrank ℝ H) hdimH rfl hF₀_H_conv
              (isClosed_starProjection_orthogonal_preimage hF₀_proj H)
              (hg.comp_affineMap H.subtype.toAffineMap) hg_H_conv
            let L : H →ₗ[ℝ] E := W.starProjection.toLinearMap.comp H.subtype
            have hL_closed : IsClosed (L '' {u ∈ F₀_H | g_H u ≤ 0}) :=
              isClosed_linearMap_image_of_forall_isClosed_starProjection hSH_proj L
            have himg_eq : L '' {u ∈ F₀_H | g_H u ≤ 0} = W.starProjection '' S := by
              ext z; constructor
              · rintro ⟨u, ⟨⟨x, hxF₀, hxu⟩, hgu⟩, rfl⟩
                refine ⟨x, ⟨hxF₀, by rwa [← hg_proj x, hxu]⟩, ?_⟩
                change W.starProjection x = W.starProjection (u : E)
                rw [← hxu]
                exact (DFunLike.congr_fun
                  (Submodule.starProjection_comp_starProjection_of_le hW_le_H) x).symm
              · rintro ⟨x, ⟨hxF₀, hxg⟩, rfl⟩
                refine ⟨⟨H.starProjection x, H.starProjection_apply_mem x⟩,
                  ⟨⟨x, hxF₀, rfl⟩, by change g (H.starProjection x) ≤ 0; rwa [hg_proj x]⟩,
                  DFunLike.congr_fun
                    (Submodule.starProjection_comp_starProjection_of_le hW_le_H) x⟩
            rw [himg_eq] at hL_closed
            exact hL_closed.mem_of_tendsto hy_tend (Eventually.of_forall hyseq)
      · let V : Submodule ℝ E := vectorSpan ℝ F₀
        have hV_ne_top : V ≠ ⊤ := fun htop ↦ hspan <| by
          rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ⟨p₀, subset_affineSpan ℝ F₀ hp₀F₀⟩,
            direction_affineSpan]
          exact htop
        have hdimV : Module.finrank ℝ V < n := hdim ▸ Submodule.finrank_lt hV_ne_top
        have hF₀_sub : ∀ y ∈ F₀, y - p₀ ∈ V := fun y hy ↦ vsub_mem_vectorSpan ℝ hy hp₀F₀
        let F₀' : Set V := {v : V | p₀ + (v : E) ∈ F₀}
        let T : V →ᵃ[ℝ] E := (AffineEquiv.vaddConst ℝ p₀).toAffineMap.comp V.subtype.toAffineMap
        have hT : ∀ v : V, T v = p₀ + (v : E) := fun v ↦ by simp [T, vadd_eq_add, add_comm]
        have hTF₀ : T ⁻¹' F₀ = F₀' := by ext v; simp [F₀', hT]
        have hF₀'_conv : Convex ℝ F₀' := hTF₀ ▸ hF₀_conv.affine_preimage T
        have hg'_conv : ConvexOn ℝ F₀' (g ∘ T) := hTF₀ ▸ hg_conv.comp_affineMap T
        have hS'_proj := ih (Module.finrank ℝ V) hdimV rfl hF₀'_conv
          (isClosed_starProjection_subspace_translate hF₀_proj V p₀ hF₀_sub)
          (hg.comp_affineMap T) hg'_conv
        let L : V →ₗ[ℝ] E := W.starProjection.toLinearMap.comp V.subtype
        have hL_closed : IsClosed (L '' {v ∈ F₀' | (g ∘ T) v ≤ 0}) :=
          isClosed_linearMap_image_of_forall_isClosed_starProjection hS'_proj L
        have himg_eq : W.starProjection '' S =
            (fun z : E ↦ z - W.starProjection p₀) ⁻¹' (L '' {v ∈ F₀' | (g ∘ T) v ≤ 0}) := by
          ext z; constructor
          · rintro ⟨x, ⟨hxF₀, hxg⟩, rfl⟩
            let v : V := ⟨x - p₀, hF₀_sub x hxF₀⟩
            have hx_eq : p₀ + (v : E) = x := by simp [v]
            refine ⟨v, ⟨by simpa [F₀', hx_eq] using hxF₀, by simpa [hT, hx_eq] using hxg⟩, ?_⟩
            change W.starProjection (v : E) = W.starProjection x - W.starProjection p₀
            rw [← hx_eq, map_add, add_sub_cancel_left]
          · rintro ⟨v, ⟨hvF₀', hvg⟩, hvz⟩
            refine ⟨p₀ + (v : E), ⟨hvF₀', by simpa [hT] using hvg⟩, ?_⟩
            rw [map_add]
            have h1 : W.starProjection (v : E) = z - W.starProjection p₀ := hvz
            rw [h1, add_sub_cancel]
        rw [himg_eq]
        exact hL_closed.preimage (continuous_id.sub continuous_const)
    · rw [Set.not_nonempty_iff_eq_empty.mp hS_ne, Set.image_empty]
      exact isClosed_empty

/-- **Belousov–Klatte Convex Polynomial Sublevel Projection Theorem**: if `F₀` is a convex subset
of a finite-dimensional real inner product space `E` whose orthogonal projections are all closed,
and `g : E → ℝ` is a polynomial function that is convex on `F₀`, then every orthogonal projection of
the sublevel set `{x ∈ F₀ | g x ≤ 0}` is closed in `E`. -/
theorem isClosed_starProjection_polynomial_sublevel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F₀ : Set E} (hF₀_conv : Convex ℝ F₀)
    (hF₀_proj : ∀ W : Submodule ℝ E, IsClosed (W.starProjection '' F₀)) {g : E → ℝ}
    (hg : IsPolynomialFun g) (hg_conv : ConvexOn ℝ F₀ g) (W : Submodule ℝ E) :
    IsClosed (W.starProjection '' {x ∈ F₀ | g x ≤ 0}) :=
  isClosed_starProjection_sublevel_aux (Module.finrank ℝ E) rfl hF₀_conv hF₀_proj hg hg_conv W

end BelousovKlatte

/-! ### Low-dimensional positive and sharpness witnesses -/

section Witnesses

/-- **Quartic planar attainment and sublevel benchmark**: the quartic function
`f x = x.ofLp 0 ^ 4 + x.ofLp 1 ^ 2` on `EuclideanSpace ℝ (Fin 2)` is a non-quadratic convex
polynomial function whose unit sublevel set `{x | x.ofLp 0 ^ 4 + x.ofLp 1 ^ 2 ≤ 1}` has closed
orthogonal projections onto all subspaces, and `f` attains its global minimum `0` at `0`. -/
theorem quartic_sublevel_and_min_euclideanSpace :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x.ofLp 0 ^ 4 + x.ofLp 1 ^ 2
    IsPolynomialFun f ∧ ¬ IsQuadFun f ∧ ConvexOn ℝ Set.univ f ∧
      (∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
        IsClosed (W.starProjection '' {x : EuclideanSpace ℝ (Fin 2) | f x ≤ 1})) ∧
      ∃ x : EuclideanSpace ℝ (Fin 2), IsMinOn f Set.univ x := by
  intro f
  have hf_poly : IsPolynomialFun f := by
    rw [isPolynomialFun_euclideanSpace_iff]
    refine ⟨MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 2, fun x ↦ ?_⟩
    simp [f]
  have hf_not_quad : ¬ IsQuadFun f := by
    intro hq
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let ray : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) := affineLine 0 e₀
    rcases hq.comp_affineMap ray with ⟨B, ℓ, c, -, hray⟩
    have heval : ∀ t : ℝ, t ^ 4 = (1 / 2 : ℝ) * B 1 1 * t ^ 2 + ℓ 1 * t + c := fun t ↦ by
      have ht := hray t
      have hB : B t t = t ^ 2 * B 1 1 := by
        have ht1 : t = t • (1 : ℝ) := by simp
        have h1 : B t = t • B 1 := by conv_lhs => rw [ht1, map_smul]
        have h2 : (B 1) t = t * (B 1) 1 := by conv_lhs => rw [ht1, map_smul, smul_eq_mul]
        rw [h1, LinearMap.smul_apply, h2, smul_eq_mul]
        ring
      have hℓ : ℓ t = t * ℓ 1 := by
        have ht1 : t = t • (1 : ℝ) := by simp
        conv_lhs => rw [ht1, map_smul, smul_eq_mul]
      have hft : (f ∘ ray) t = t ^ 4 := by
        simp [f, ray, affineLine_apply, e₀]
      rw [hft, hB, hℓ] at ht
      linarith
    have h0 := heval 0
    have h1 := heval 1
    have hm1 := heval (-1)
    have h2 := heval 2
    linarith
  let proj0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    (LinearMap.proj 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.toLinearMap
  let proj1 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    (LinearMap.proj 1).comp (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.toLinearMap
  have hf_conv : ConvexOn ℝ Set.univ f := by
    have h0 : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 ^ 4) :=
      (Even.convexOn_pow (𝕜 := ℝ) (by decide : Even 4)).comp_linearMap proj0
    have h1 : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1 ^ 2) :=
      (Even.convexOn_pow (𝕜 := ℝ) (by decide : Even 2)).comp_linearMap proj1
    exact h0.add h1
  have huniv_proj : ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
      IsClosed (W.starProjection '' (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) := by
    intro W
    have himg : W.starProjection '' (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) = (W : Set _) := by
      ext y
      constructor
      · rintro ⟨x, -, rfl⟩
        exact W.starProjection_apply_mem x
      · intro hy
        exact ⟨y, trivial, Submodule.starProjection_eq_self_iff.mpr hy⟩
    rw [himg]
    exact W.isClosed_of_finiteDimensional
  have hsub_proj : ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
      IsClosed (W.starProjection '' {x : EuclideanSpace ℝ (Fin 2) | f x ≤ 1}) := by
    intro W
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ f x - 1
    have hg_poly : IsPolynomialFun g := hf_poly.sub (isPolynomialFun_const 1)
    have hg_conv : ConvexOn ℝ Set.univ g := by
      have hsub_eq : g = f + fun _ ↦ (-1 : ℝ) := by ext x; simp [g, sub_eq_add_neg]
      rw [hsub_eq]
      exact hf_conv.add (convexOn_const (-1) convex_univ)
    have hset : {x : EuclideanSpace ℝ (Fin 2) | f x ≤ 1} = {x ∈ Set.univ | g x ≤ 0} := by
      ext x
      simp [g]
    rw [hset]
    exact isClosed_starProjection_polynomial_sublevel convex_univ huniv_proj hg_poly hg_conv W
  have hmin : ∃ x : EuclideanSpace ℝ (Fin 2), IsMinOn f Set.univ x := by
    refine ⟨0, fun x _ ↦ ?_⟩
    have hx : 0 ≤ x.ofLp 0 ^ 4 + x.ofLp 1 ^ 2 := by positivity
    simpa [f] using hx
  exact ⟨hf_poly, hf_not_quad, hf_conv, hsub_proj, hmin⟩

/-- **Transcendental convex sharpness witness**: `x ↦ Real.exp (x.ofLp 0)` on
`EuclideanSpace ℝ (Fin 2)` is convex, bounded below by `0`, and has nonempty convex sublevel sets
for every positive threshold, yet is not a polynomial function and never attains its infimum on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exp_coord_not_isPolynomialFun_and_no_min :
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.exp (x.ofLp 0)
    ConvexOn ℝ Set.univ g ∧ (∀ x, 0 < g x) ∧ BddBelow (g '' Set.univ) ∧
      (∀ α : ℝ, 0 < α → ({x : EuclideanSpace ℝ (Fin 2) | g x ≤ α}).Nonempty ∧
        Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | g x ≤ α}) ∧
      ¬ IsPolynomialFun g ∧ ¬ ∃ x : EuclideanSpace ℝ (Fin 2), IsMinOn g Set.univ x := by
  intro g
  let proj0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    (LinearMap.proj 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.toLinearMap
  have hg_conv : ConvexOn ℝ Set.univ g := convexOn_exp.comp_linearMap proj0
  have hg_pos : ∀ x, 0 < g x := fun x ↦ Real.exp_pos (x.ofLp 0)
  have hg_bdd : BddBelow (g '' Set.univ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, -, rfl⟩
    exact (hg_pos x).le
  have hg_sub : ∀ α : ℝ, 0 < α → ({x : EuclideanSpace ℝ (Fin 2) | g x ≤ α}).Nonempty ∧
      Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | g x ≤ α} := by
    intro α hα
    refine ⟨⟨EuclideanSpace.single 0 (Real.log α), ?_⟩, ?_⟩
    · simp [g, Real.exp_log hα]
    · simpa using hg_conv.convex_le α
  have hg_not_poly : ¬ IsPolynomialFun g := by
    intro hpoly
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (-1)
    let ray : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) := affineLine 0 e₀
    obtain ⟨p, hp⟩ := isPolynomialFun_real_iff.mp (hpoly.comp_affineMap ray)
    have hpeq : ∀ t : ℝ, p.eval t = Real.exp (-t) := fun t ↦ by
      have ht := hp t
      simpa [g, ray, affineLine_apply, e₀] using ht.symm
    have hlow : BddBelow ((fun t : ℝ ↦ p.eval t) '' Ici 0) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨t, -, rfl⟩
      change 0 ≤ p.eval t
      rw [hpeq t]
      exact (Real.exp_pos (-t)).le
    have hhigh : BddAbove ((fun t : ℝ ↦ p.eval t) '' Ici 0) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨t, ht0, rfl⟩
      change p.eval t ≤ 1
      rw [hpeq t]
      exact Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp ht0])
    have hconst := eval_eq_eval_zero_of_bddBelow_of_bddAbove_Ici hlow hhigh 1
    rw [hpeq 1, hpeq 0, neg_zero, Real.exp_zero] at hconst
    have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hg_nomin : ¬ ∃ x : EuclideanSpace ℝ (Fin 2), IsMinOn g Set.univ x := by
    rintro ⟨x, hx_min⟩
    let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (x.ofLp 0 - 1)
    have hle : g x ≤ g y := hx_min (Set.mem_univ y)
    have hy0 : y.ofLp 0 = x.ofLp 0 - 1 := by simp [y]
    have hlt : g y < g x := by
      dsimp [g]
      rw [hy0]
      exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  exact ⟨hg_conv, hg_pos, hg_bdd, hg_sub, hg_not_poly, hg_nomin⟩

end Witnesses

end Optimization
