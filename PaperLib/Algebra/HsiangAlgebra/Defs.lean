module

public import PaperLib.Algebra.Jordan.EuclideanSpectral.Basic
public import PaperLib.Algebra.NonAssociative.Structurable
public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Trace

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Metrized Algebras, Hsiang Algebras, Quasicomposition Algebras, and Peirce Structures

Foundational definitions and structural APIs for nonassociative real algebras equipped with
involutions and invariant metrics (`HsiangAlgebra` namespace):

1. **Metrics, involutive invariance, and exactness**:
   - `HsiangAlgebra.IsMetric`, `HsiangAlgebra.IsEuclideanMetric`,
     `HsiangAlgebra.IsInvolutivelyInvariant`, `HsiangAlgebra.IsInvariantMetric`: symmetric
     nondegenerate / positive-definite bilinear forms satisfying `B (star x) (star y) = B x y`
     and `B (x * y) z = B x (z * star y)`.
   - `HsiangAlgebra.IsExact`: tracelessness `LinearMap.trace ℝ A (LinearMap.mulLeft ℝ x) = 0`.
   - `HsiangAlgebra.killingBilinForm`, `HsiangAlgebra.IsKillingMetrized`: Killing trace form
     $\kappa(x, y) = \mathrm{tr}(L_x L_y)$ and Killing-metrizability.
   - `HsiangAlgebra.cubicForm`: associated cubic form $u(x) = \frac{1}{6} B(x \cdot x, x)$.
   - `HsiangAlgebra.IsPseudocompositionAlg`, `HsiangAlgebra.IsEikonalAlg`: cubic power laws
     $(x \cdot x) \cdot x = b(x, x) x$.
   - `HsiangAlgebra.IsQuasicompositionAlg`, `HsiangAlgebra.defect`: algebras with involution
     satisfying $x \cdot (\bar{x} \cdot (x \cdot y)) = B(x, x) (x \cdot y)$ and the defect
     $\delta(A)$.
2. **Hsiang, polar, mutant, and exceptional algebras**:
   - `HsiangAlgebra.IsNonradialHsiang`, `HsiangAlgebra.IsRadialHsiang`,
     `HsiangAlgebra.IsExactRadialHsiang`, `HsiangAlgebra.IsNormalizedRadialHsiang`: the quartic
     Hsiang identity with parameter $\theta$ (normalized at $\theta = 4/3$).
   - `HsiangAlgebra.IsPolarDecomposition`, `HsiangAlgebra.IsPolarAlg`,
     `HsiangAlgebra.IsMutantPolarAlg`, `HsiangAlgebra.IsRegularPolarAlg`,
     `HsiangAlgebra.IsAlgebraIsoToPolar`, `HsiangAlgebra.IsExceptionalHsiangAlg`:
     $\mathbb{Z}_2$-graded Clifford-type decompositions, mutants ($\dim A_1 = 2 \dim A_0$), and
     exceptionality (no algebra isomorphism to a polar algebra).
3. **Peirce eigenspaces, hidden Jordan algebra, and Table 1 invariants**:
   - `HsiangAlgebra.peirceEigenspace`, `HsiangAlgebra.peirceDimNegOne`,
     `HsiangAlgebra.peirceDimNegHalf`, `HsiangAlgebra.peirceDimHalf`.
   - `HsiangAlgebra.HiddenJordan`, `HsiangAlgebra.hiddenMul`: carrier $B_c = A_c(1) \oplus
     A_c(-1/2)$ with the modified rank-three Jordan multiplication.
   - `HsiangAlgebra.exceptionalPeirceTable`, `HsiangAlgebra.HasHurwitzDimAt`,
     `HsiangAlgebra.HasHurwitzDim`, `HsiangAlgebra.hurwitzDim`: Table 1 exceptional Peirce
     dimension triples $(n, n_1, n_2)$ and the Hurwitz dimension $d(A)$ defined by
     $n_2 = 3 d + 2$.

## Main declarations

- `HsiangAlgebra.IsMetric`, `HsiangAlgebra.IsEuclideanMetric`,
  `HsiangAlgebra.IsInvolutivelyInvariant`, `HsiangAlgebra.IsInvariantMetric`,
  `HsiangAlgebra.IsExact`, `HsiangAlgebra.cubicForm`, `HsiangAlgebra.killingBilinForm`,
  `HsiangAlgebra.IsKillingMetrized`
- `HsiangAlgebra.IsNonradialHsiang`, `HsiangAlgebra.IsRadialHsiang`,
  `HsiangAlgebra.IsExactRadialHsiang`, `HsiangAlgebra.IsNormalizedRadialHsiang`
- `HsiangAlgebra.IsPolarDecomposition`, `HsiangAlgebra.IsPolarAlg`,
  `HsiangAlgebra.IsMutantPolarAlg`, `HsiangAlgebra.IsRegularPolarAlg`,
  `HsiangAlgebra.IsAlgebraIsoToPolar`, `HsiangAlgebra.IsExceptionalHsiangAlg`
- `HsiangAlgebra.peirceEigenspace`, `HsiangAlgebra.peirceDimNegOne`,
  `HsiangAlgebra.peirceDimNegHalf`, `HsiangAlgebra.peirceDimHalf`,
  `HsiangAlgebra.HiddenJordan`, `HsiangAlgebra.hiddenMul`
- `HsiangAlgebra.IsPseudocompositionAlg`, `HsiangAlgebra.IsEikonalAlg`,
  `HsiangAlgebra.IsQuasicompositionAlg`, `HsiangAlgebra.defect`
- `HsiangAlgebra.exceptionalPeirceTable`, `HsiangAlgebra.HasHurwitzDimAt`,
  `HsiangAlgebra.HasHurwitzDim`, `HsiangAlgebra.hurwitzDim`
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace HsiangAlgebra

/-! ### 1. Bilinear metrics, involutive invariance, exactness, and Killing forms -/

section MetricDefs

variable {A : Type*} [AddCommGroup A] [Module ℝ A]

/-- A real symmetric bilinear form `B` is a **metric** if it is symmetric and nondegenerate. -/
def IsMetric (B : LinearMap.BilinForm ℝ A) : Prop :=
  B.IsSymm ∧ B.Nondegenerate

/-- Definitional unfolding of `HsiangAlgebra.IsMetric`. -/
theorem isMetric_def (B : LinearMap.BilinForm ℝ A) :
    IsMetric B ↔ B.IsSymm ∧ B.Nondegenerate := Iff.rfl

/-- A real symmetric bilinear form `B` is a **Euclidean metric** if it is symmetric and strictly
positive definite. -/
def IsEuclideanMetric (B : LinearMap.BilinForm ℝ A) : Prop :=
  B.IsSymm ∧ ∀ x : A, x ≠ 0 → 0 < B x x

/-- Definitional unfolding of `HsiangAlgebra.IsEuclideanMetric`. -/
theorem isEuclideanMetric_def (B : LinearMap.BilinForm ℝ A) :
    IsEuclideanMetric B ↔ B.IsSymm ∧ ∀ x : A, x ≠ 0 → 0 < B x x := Iff.rfl

/-- Every Euclidean metric is a nondegenerate metric. -/
theorem IsEuclideanMetric.isMetric {B : LinearMap.BilinForm ℝ A} (hB : IsEuclideanMetric B) :
    IsMetric B :=
  ⟨hB.1, ⟨fun x hx ↦ by by_contra hx0; exact (hB.2 x hx0).ne' (hx x),
    fun y hy ↦ by by_contra hy0; exact (hB.2 y hy0).ne' (hy y)⟩⟩

/-- Positivity of `B x x` for nonzero `x` under a Euclidean metric. -/
theorem IsEuclideanMetric.pos {B : LinearMap.BilinForm ℝ A} (hB : IsEuclideanMetric B)
    {x : A} (hx : x ≠ 0) : 0 < B x x :=
  hB.2 x hx

/-- Nonnegativity of `B x x` under a Euclidean metric. -/
theorem IsEuclideanMetric.nonneg {B : LinearMap.BilinForm ℝ A} (hB : IsEuclideanMetric B)
    (x : A) : 0 ≤ B x x := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact (hB.pos hx).le

/-- Zero diagonal equivalence `B x x = 0 ↔ x = 0` under a Euclidean metric. -/
@[simp, grind =]
theorem IsEuclideanMetric.self_eq_zero_iff {B : LinearMap.BilinForm ℝ A}
    (hB : IsEuclideanMetric B) (x : A) : B x x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by by_contra hx; exact (hB.pos hx).ne' h, fun h ↦ by subst h; simp⟩

/-- Symmetry `B x y = B y x` of a Euclidean metric. -/
theorem IsEuclideanMetric.symm {B : LinearMap.BilinForm ℝ A} (hB : IsEuclideanMetric B)
    (x y : A) : B x y = B y x :=
  hB.1.eq x y

/-- Induced symmetric bilinear form `⟪x, y⟫_ℝ` on any real inner product space. -/
noncomputable def innerBilin (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    LinearMap.BilinForm ℝ E :=
  innerₛₗ ℝ

/-- Pointwise evaluation of `HsiangAlgebra.innerBilin`. -/
@[simp, grind =]
theorem innerBilin_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : innerBilin E x y = ⟪x, y⟫_ℝ := rfl

/-- The inner product bilinear form on an inner product space is a Euclidean metric. -/
theorem isEuclideanMetric_innerBilin (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : IsEuclideanMetric (innerBilin E) :=
  ⟨⟨fun x y ↦ real_inner_comm y x⟩, fun _ hx ↦ real_inner_self_pos.mpr hx⟩

/-- Construct a `PreInnerProductSpace.Core ℝ A` from a Euclidean metric `B`. -/
@[instance_reducible]
def IsEuclideanMetric.toCore {B : LinearMap.BilinForm ℝ A} (hB : IsEuclideanMetric B) :
    InnerProductSpace.Core ℝ A where
  inner x y := B x y
  conj_inner_symm x y := by simpa using hB.symm y x
  re_inner_nonneg x := hB.nonneg x
  add_left x y z := B.add_left x y z
  smul_left x y r := B.smul_left r x y
  definite x hx := (hB.self_eq_zero_iff x).mp hx

end MetricDefs

section PullbackMetric

/-- Pullback of a bilinear form along a linear equivalence. -/
def pullBilin {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (e : A ≃ₗ[ℝ] B) (h : LinearMap.BilinForm ℝ B) : LinearMap.BilinForm ℝ A :=
  h.comp e.toLinearMap e.toLinearMap

@[simp, grind =]
theorem pullBilin_apply {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (e : A ≃ₗ[ℝ] B) (h : LinearMap.BilinForm ℝ B) (x y : A) :
    pullBilin e h x y = h (e x) (e y) := rfl

/-- `IsEuclideanMetric` transfers along linear equivalences. -/
theorem isEuclideanMetric_pullBilin_iff {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (e : A ≃ₗ[ℝ] B) (h : LinearMap.BilinForm ℝ B) :
    IsEuclideanMetric (pullBilin e h) ↔ IsEuclideanMetric h := by
  refine ⟨fun ⟨hs, hp⟩ ↦ ⟨⟨fun x y ↦ ?_⟩, fun x hx ↦ ?_⟩,
    fun ⟨hs, hp⟩ ↦ ⟨⟨fun x y ↦ hs.eq (e x) (e y)⟩, fun x hx ↦ hp (e x) (by simpa using hx)⟩⟩
  · simpa using hs.eq (e.symm x) (e.symm y)
  · have h' : e.symm x ≠ 0 := by simpa using hx
    simpa using hp (e.symm x) h'

end PullbackMetric

section InvolutionAndExact

section GeneralInvolution

variable {A : Type*} [NonUnitalNonAssocRing A] [Module ℝ A]

/-- A symmetric bilinear form `B` on an algebra with involution `star` is **involutively
invariant** if `star` is `B`-orthogonal and `B (x * y) z = B x (z * star y)`. -/
def IsInvolutivelyInvariant [Star A] (B : LinearMap.BilinForm ℝ A) : Prop :=
  B.IsSymm ∧ (∀ x y : A, B (star x) (star y) = B x y) ∧
    (∀ x y z : A, B (x * y) z = B x (z * star y))

/-- Definitional unfolding of `HsiangAlgebra.IsInvolutivelyInvariant`. -/
theorem isInvolutivelyInvariant_def [Star A] (B : LinearMap.BilinForm ℝ A) :
    IsInvolutivelyInvariant B ↔
      B.IsSymm ∧ (∀ x y : A, B (star x) (star y) = B x y) ∧
        (∀ x y z : A, B (x * y) z = B x (z * star y)) := Iff.rfl

/-- A symmetric bilinear form `B` on a nonassociative algebra is **invariant** (associative) if
`B (x * y) z = B x (y * z)`. For commutative algebras this coincides with involutive invariance
under the identity involution. -/
def IsInvariantMetric (B : LinearMap.BilinForm ℝ A) : Prop :=
  B.IsSymm ∧ ∀ x y z : A, B (x * y) z = B x (y * z)

/-- Definitional unfolding of `HsiangAlgebra.IsInvariantMetric`. -/
theorem isInvariantMetric_def (B : LinearMap.BilinForm ℝ A) :
    IsInvariantMetric B ↔ B.IsSymm ∧ ∀ x y z : A, B (x * y) z = B x (y * z) := Iff.rfl

/-- Associated cubic form $u(x) = \frac{1}{6} B(x \cdot x, x)$ of a metrized algebra. -/
noncomputable def cubicForm (B : LinearMap.BilinForm ℝ A) (x : A) : ℝ :=
  (1 / 6 : ℝ) * B (x * x) x

/-- Pointwise evaluation of `HsiangAlgebra.cubicForm`. -/
@[simp, grind =]
theorem cubicForm_apply (B : LinearMap.BilinForm ℝ A) (x : A) :
    cubicForm B x = (1 / 6 : ℝ) * B (x * x) x := rfl

/-- Cubic homogeneity of `HsiangAlgebra.cubicForm`. -/
theorem cubicForm_smul [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]
    (B : LinearMap.BilinForm ℝ A) (r : ℝ) (x : A) :
    cubicForm B (r • x) = r ^ 3 * cubicForm B x := by
  simp only [cubicForm_apply, smul_mul_assoc, mul_smul_comm, B.smul_left, B.smul_right]
  ring

end GeneralInvolution

/-- For a commutative algebra equipped with `TrivialStar`, involutive invariance equals
`IsInvariantMetric`. -/
theorem isInvolutivelyInvariant_iff_isInvariantMetric_of_comm
    {C : Type*} [NonUnitalNonAssocCommRing C] [Module ℝ C]
    [Star C] [TrivialStar C] (B : LinearMap.BilinForm ℝ C) :
    IsInvolutivelyInvariant B ↔ IsInvariantMetric B := by
  refine ⟨fun ⟨hs, _, hi⟩ ↦ ⟨hs, fun x y z ↦ ?_⟩,
    fun ⟨hs, hi⟩ ↦ ⟨hs, fun x y ↦ by simp, fun x y z ↦ ?_⟩⟩
  · simpa [star_trivial, mul_comm z y] using hi x y z
  · simpa [star_trivial, mul_comm z y] using hi x y z

section TraceAndKilling

variable {A : Type*} [NonUnitalNonAssocRing A] [Module ℝ A] [SMulCommClass ℝ A A]

variable (A) in
/-- A real finite-dimensional algebra is **exact** if every left multiplication operator is
traceless: $\mathrm{tr}\, L(x) = 0$ for all $x \in A$. -/
def IsExact : Prop :=
  ∀ x : A, LinearMap.trace ℝ A (LinearMap.mulLeft ℝ x) = 0

/-- Definitional unfolding of `HsiangAlgebra.IsExact`. -/
theorem isExact_def :
    IsExact A ↔ ∀ x : A, LinearMap.trace ℝ A (LinearMap.mulLeft ℝ x) = 0 := Iff.rfl

variable (A) in
/-- The **Killing trace form** $\kappa(x, y) = \mathrm{tr}(L(x) \circ L(y))$ on a real algebra. -/
noncomputable def killingBilinForm [IsScalarTower ℝ A A] : LinearMap.BilinForm ℝ A :=
  LinearMap.mk₂ ℝ
    (fun x y ↦ LinearMap.trace ℝ A (LinearMap.mulLeft ℝ x ∘ₗ LinearMap.mulLeft ℝ y))
    (fun x₁ x₂ y ↦ by
      have h : LinearMap.mulLeft ℝ (x₁ + x₂) =
          LinearMap.mulLeft ℝ x₁ + LinearMap.mulLeft ℝ x₂ := by ext z; simp [add_mul]
      rw [h, LinearMap.add_comp, map_add])
    (fun r x y ↦ by
      have h : LinearMap.mulLeft ℝ (r • x) = r • LinearMap.mulLeft ℝ x := by
        ext z; exact smul_mul_assoc r x z
      rw [h, LinearMap.smul_comp, map_smul, smul_eq_mul])
    (fun x y₁ y₂ ↦ by
      have h : LinearMap.mulLeft ℝ (y₁ + y₂) =
          LinearMap.mulLeft ℝ y₁ + LinearMap.mulLeft ℝ y₂ := by ext z; simp [add_mul]
      rw [h, LinearMap.comp_add, map_add])
    (fun r x y ↦ by
      have h : LinearMap.mulLeft ℝ (r • y) = r • LinearMap.mulLeft ℝ y := by
        ext z; exact smul_mul_assoc r y z
      rw [h, LinearMap.comp_smul, map_smul, smul_eq_mul])

/-- Pointwise evaluation of `HsiangAlgebra.killingBilinForm`. -/
@[simp, grind =]
theorem killingBilinForm_apply [IsScalarTower ℝ A A] (x y : A) :
    killingBilinForm A x y =
      LinearMap.trace ℝ A (LinearMap.mulLeft ℝ x ∘ₗ LinearMap.mulLeft ℝ y) := rfl

/-- Symmetry of the Killing trace form $\kappa(x, y) = \kappa(y, x)$. -/
theorem isSymm_killingBilinForm [IsScalarTower ℝ A A] : (killingBilinForm A).IsSymm :=
  ⟨fun x y ↦ by
    simpa only [killingBilinForm_apply, ← Module.End.mul_eq_comp] using
      LinearMap.trace_mul_comm ℝ (LinearMap.mulLeft ℝ x) (LinearMap.mulLeft ℝ y)⟩

variable (A) in
/-- A real algebra is **Killing-metrized** if its Killing trace form $\kappa(x, y) =
\mathrm{tr}(L(x) L(y))$ is a nondegenerate invariant metric. -/
def IsKillingMetrized [IsScalarTower ℝ A A] : Prop :=
  IsMetric (killingBilinForm A) ∧ IsInvariantMetric (killingBilinForm A)

/-- Definitional unfolding of `HsiangAlgebra.IsKillingMetrized`. -/
theorem isKillingMetrized_def [IsScalarTower ℝ A A] :
    IsKillingMetrized A ↔
      IsMetric (killingBilinForm A) ∧ IsInvariantMetric (killingBilinForm A) := Iff.rfl

end TraceAndKilling

end InvolutionAndExact

/-! ### 2. Nonradial and radial Hsiang algebras -/

section HsiangDefs

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A] [SMulCommClass ℝ A A]

/-- A commutative real algebra with Euclidean invariant metric `B` is a **(nonradial) Hsiang
algebra** with auxiliary symmetric bilinear form `b` if
$B(x^2, x^3) - B(x^2, x^2) \mathrm{tr}\, L(x) = b(x, x) B(x, x^2)$ for all $x \in A$. -/
def IsNonradialHsiang (B b : LinearMap.BilinForm ℝ A) : Prop :=
  IsEuclideanMetric B ∧ IsInvariantMetric B ∧ b.IsSymm ∧
    ∀ x : A, B (x * x) ((x * x) * x) -
      B (x * x) (x * x) * LinearMap.trace ℝ A (LinearMap.mulLeft ℝ x) =
      b x x * B x (x * x)

/-- Definitional unfolding of `HsiangAlgebra.IsNonradialHsiang`. -/
theorem isNonradialHsiang_def (B b : LinearMap.BilinForm ℝ A) :
    IsNonradialHsiang B b ↔
      IsEuclideanMetric B ∧ IsInvariantMetric B ∧ b.IsSymm ∧
      ∀ x : A, B (x * x) ((x * x) * x) -
        B (x * x) (x * x) * LinearMap.trace ℝ A (LinearMap.mulLeft ℝ x) =
        b x x * B x (x * x) := Iff.rfl

/-- A commutative real algebra with Euclidean invariant metric `B` is a **radial Hsiang algebra**
with scalar parameter `θ` if
$B(x^2, x^3) - B(x^2, x^2) \mathrm{tr}\, L(x) = \theta B(x, x) B(x, x^2)$ for all $x \in A$. -/
def IsRadialHsiang (B : LinearMap.BilinForm ℝ A) (θ : ℝ) : Prop :=
  IsEuclideanMetric B ∧ IsInvariantMetric B ∧
    ∀ x : A, B (x * x) ((x * x) * x) -
      B (x * x) (x * x) * LinearMap.trace ℝ A (LinearMap.mulLeft ℝ x) =
      θ * B x x * B x (x * x)

/-- Definitional unfolding of `HsiangAlgebra.IsRadialHsiang`. -/
theorem isRadialHsiang_def (B : LinearMap.BilinForm ℝ A) (θ : ℝ) :
    IsRadialHsiang B θ ↔
      IsEuclideanMetric B ∧ IsInvariantMetric B ∧
      ∀ x : A, B (x * x) ((x * x) * x) -
        B (x * x) (x * x) * LinearMap.trace ℝ A (LinearMap.mulLeft ℝ x) =
        θ * B x x * B x (x * x) := Iff.rfl

/-- Every radial Hsiang algebra solves the nonradial Hsiang equation with `b = θ • B`. -/
theorem IsRadialHsiang.isNonradialHsiang {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsRadialHsiang B θ) : IsNonradialHsiang B (θ • B) :=
  ⟨h.1, h.2.1, ⟨fun x y ↦ by simp [h.1.symm x y]⟩, fun x ↦ by
    simpa [mul_assoc] using h.2.2 x⟩

/-- An **exact radial Hsiang algebra** is a Euclidean metrized commutative exact algebra solving
$B(x^2, x^3) = \theta B(x, x) B(x^2, x)$ for all $x \in A$. -/
def IsExactRadialHsiang (B : LinearMap.BilinForm ℝ A) (θ : ℝ) : Prop :=
  IsRadialHsiang B θ ∧ IsExact A

/-- Definitional unfolding of `HsiangAlgebra.IsExactRadialHsiang`. -/
theorem isExactRadialHsiang_def (B : LinearMap.BilinForm ℝ A) (θ : ℝ) :
    IsExactRadialHsiang B θ ↔ IsRadialHsiang B θ ∧ IsExact A := Iff.rfl

/-- Equivalent quartic formulation of exact radial Hsiang algebras. -/
theorem isExactRadialHsiang_iff {B : LinearMap.BilinForm ℝ A} {θ : ℝ} :
    IsExactRadialHsiang B θ ↔
      IsEuclideanMetric B ∧ IsInvariantMetric B ∧ IsExact A ∧
        ∀ x : A, B (x * x) ((x * x) * x) = θ * B x x * B x (x * x) := by
  refine ⟨fun ⟨⟨hE, hI, hR⟩, hEx⟩ ↦ ⟨hE, hI, hEx, fun x ↦ ?_⟩,
    fun ⟨hE, hI, hEx, hR⟩ ↦ ⟨⟨hE, hI, fun x ↦ ?_⟩, hEx⟩⟩
  · have hx := hR x
    rwa [hEx x, mul_zero, sub_zero] at hx
  · rw [hEx x, mul_zero, sub_zero]
    exact hR x

/-- A **normalized radial Hsiang algebra** is an exact radial Hsiang algebra with $\theta = 4/3$. -/
def IsNormalizedRadialHsiang (B : LinearMap.BilinForm ℝ A) : Prop :=
  IsExactRadialHsiang B (4 / 3 : ℝ)

/-- Definitional unfolding of `HsiangAlgebra.IsNormalizedRadialHsiang`. -/
theorem isNormalizedRadialHsiang_def (B : LinearMap.BilinForm ℝ A) :
    IsNormalizedRadialHsiang B ↔ IsExactRadialHsiang B (4 / 3 : ℝ) := Iff.rfl

end HsiangDefs

/-! ### 3. Polar, mutant, regular, and exceptional Hsiang algebras -/

section PolarDefs

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A] [SMulCommClass ℝ A A]

/-- A pair of submodules `(A₀, A₁)` forms a **polar decomposition** of `(A, B)` if:
1. Both `A₀` and `A₁` are nontrivial, orthogonal under `B`, and span `A` as a direct sum;
2. `A₀ * A₀ = {0}` and `A₁ * A₁ ⊆ A₀`;
3. `x * (x * y) = B x x • y` for all `x ∈ A₀` and `y ∈ A₁`;
4. If `dim A₀ = 1`, then `tr L(x) = 0` for all `x ∈ A₀`. -/
def IsPolarDecomposition (B : LinearMap.BilinForm ℝ A) (A₀ A₁ : Submodule ℝ A) : Prop :=
  A₀ ≠ ⊥ ∧ A₁ ≠ ⊥ ∧
  (∀ x ∈ A₀, ∀ y ∈ A₁, B x y = 0) ∧
  A₀ ⊔ A₁ = ⊤ ∧
  (∀ x ∈ A₀, ∀ y ∈ A₀, x * y = 0) ∧
  (∀ x ∈ A₁, ∀ y ∈ A₁, x * y ∈ A₀) ∧
  (∀ x ∈ A₀, ∀ y ∈ A₁, x * (x * y) = B x x • y) ∧
  (Module.finrank ℝ A₀ = 1 → ∀ x ∈ A₀, LinearMap.trace ℝ A (LinearMap.mulLeft ℝ x) = 0)

/-- Definitional unfolding of `HsiangAlgebra.IsPolarDecomposition`. -/
theorem isPolarDecomposition_def (B : LinearMap.BilinForm ℝ A) (A₀ A₁ : Submodule ℝ A) :
    IsPolarDecomposition B A₀ A₁ ↔
      A₀ ≠ ⊥ ∧ A₁ ≠ ⊥ ∧
      (∀ x ∈ A₀, ∀ y ∈ A₁, B x y = 0) ∧
      A₀ ⊔ A₁ = ⊤ ∧
      (∀ x ∈ A₀, ∀ y ∈ A₀, x * y = 0) ∧
      (∀ x ∈ A₁, ∀ y ∈ A₁, x * y ∈ A₀) ∧
      (∀ x ∈ A₀, ∀ y ∈ A₁, x * (x * y) = B x x • y) ∧
      (Module.finrank ℝ A₀ = 1 → ∀ x ∈ A₀, LinearMap.trace ℝ A (LinearMap.mulLeft ℝ x) = 0) :=
  Iff.rfl

/-- A commutative real algebra with Euclidean invariant metric `B` is a **polar algebra** if it
admits a polar decomposition `A = A₀ ⊕ A₁`. -/
def IsPolarAlg (B : LinearMap.BilinForm ℝ A) : Prop :=
  IsEuclideanMetric B ∧ IsInvariantMetric B ∧
    ∃ A₀ A₁ : Submodule ℝ A, IsPolarDecomposition B A₀ A₁

/-- Definitional unfolding of `HsiangAlgebra.IsPolarAlg`. -/
theorem isPolarAlg_def (B : LinearMap.BilinForm ℝ A) :
    IsPolarAlg B ↔ IsEuclideanMetric B ∧ IsInvariantMetric B ∧
      ∃ A₀ A₁ : Submodule ℝ A, IsPolarDecomposition B A₀ A₁ := Iff.rfl

/-- A polar algebra is a **mutant** if it admits a polar decomposition with
`dim A₁ = 2 * dim A₀`. -/
def IsMutantPolarAlg (B : LinearMap.BilinForm ℝ A) : Prop :=
  IsEuclideanMetric B ∧ IsInvariantMetric B ∧
    ∃ A₀ A₁ : Submodule ℝ A,
      IsPolarDecomposition B A₀ A₁ ∧ Module.finrank ℝ A₁ = 2 * Module.finrank ℝ A₀

/-- Definitional unfolding of `HsiangAlgebra.IsMutantPolarAlg`. -/
theorem isMutantPolarAlg_def (B : LinearMap.BilinForm ℝ A) :
    IsMutantPolarAlg B ↔ IsEuclideanMetric B ∧ IsInvariantMetric B ∧
      ∃ A₀ A₁ : Submodule ℝ A,
        IsPolarDecomposition B A₀ A₁ ∧ Module.finrank ℝ A₁ = 2 * Module.finrank ℝ A₀ := Iff.rfl

/-- A polar algebra is **regular** if it is not a mutant. -/
def IsRegularPolarAlg (B : LinearMap.BilinForm ℝ A) : Prop :=
  IsPolarAlg B ∧ ¬ IsMutantPolarAlg B

/-- Definitional unfolding of `HsiangAlgebra.IsRegularPolarAlg`. -/
theorem isRegularPolarAlg_def (B : LinearMap.BilinForm ℝ A) :
    IsRegularPolarAlg B ↔ IsPolarAlg B ∧ ¬ IsMutantPolarAlg B := Iff.rfl

end PolarDefs

section ExceptionalDefs

/-- A normalized Euclidean radial Hsiang algebra `(C, *, B)` is **isomorphic to a polar algebra**
if there exists a non-unital `ℝ`-algebra isomorphism from `C` onto some polar algebra `(P, B_P)`. -/
def IsAlgebraIsoToPolar.{u} (C : Type u) [NonUnitalNonAssocCommRing C] [Module ℝ C] : Prop :=
  ∃ (P : Type u) (_ : NonUnitalNonAssocCommRing P) (_ : Module ℝ P)
    (_ : SMulCommClass ℝ P P) (BP : LinearMap.BilinForm ℝ P),
    IsPolarAlg BP ∧
      ∃ e : C ≃ₗ[ℝ] P, ∀ x y : C, e (x * y) = e x * e y

/-- A normalized Euclidean radial Hsiang algebra `(C, B)` is **exceptional** if it has nonzero
multiplication and is not algebra-isomorphic to any polar algebra. -/
def IsExceptionalHsiangAlg {C : Type*} [NonUnitalNonAssocCommRing C] [Module ℝ C]
    [SMulCommClass ℝ C C] (B : LinearMap.BilinForm ℝ C) : Prop :=
  IsNormalizedRadialHsiang B ∧ (∃ x y : C, x * y ≠ 0) ∧ ¬ IsAlgebraIsoToPolar C

/-- Definitional unfolding of `HsiangAlgebra.IsExceptionalHsiangAlg`. -/
theorem isExceptionalHsiangAlg_def {C : Type*} [NonUnitalNonAssocCommRing C] [Module ℝ C]
    [SMulCommClass ℝ C C] (B : LinearMap.BilinForm ℝ C) :
    IsExceptionalHsiangAlg B ↔
      IsNormalizedRadialHsiang B ∧ (∃ x y : C, x * y ≠ 0) ∧ ¬ IsAlgebraIsoToPolar C := Iff.rfl

end ExceptionalDefs

/-! ### 4. Peirce eigenspaces, hidden Jordan algebra, and Table 1 invariants -/

section PeirceDefs

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A] [SMulCommClass ℝ A A]

/-- Peirce eigenspace $A_c(\mu) = \{x \in A \mid c \cdot x = \mu x\}$ associated with `c : A`. -/
def peirceEigenspace (c : A) (μ : ℝ) : Submodule ℝ A :=
  LinearMap.ker (LinearMap.mulLeft ℝ c - μ • LinearMap.id)

/-- Membership characterization for `HsiangAlgebra.peirceEigenspace`. -/
@[simp, grind =]
theorem mem_peirceEigenspace_iff (c : A) (μ : ℝ) (x : A) :
    x ∈ peirceEigenspace c μ ↔ c * x = μ • x := by
  simp [peirceEigenspace, sub_eq_zero]

/-- Peirce dimension $n_1(c) = \dim A_c(-1)$. -/
noncomputable def peirceDimNegOne (c : A) : ℕ :=
  Module.finrank ℝ (peirceEigenspace c (-1))

/-- Peirce dimension $n_2(c) = \dim A_c(-1/2)$. -/
noncomputable def peirceDimNegHalf (c : A) : ℕ :=
  Module.finrank ℝ (peirceEigenspace c (-1 / 2))

/-- Peirce dimension $\dim A_c(1/2)$. -/
noncomputable def peirceDimHalf (c : A) : ℕ :=
  Module.finrank ℝ (peirceEigenspace c (1 / 2))

/-- Carrier subspace $\mathbb{B}_c = A_c(1) \sqcup A_c(-1/2)$ of the hidden rank-3 Jordan
algebra associated with an idempotent `c` in a normalized Hsiang algebra. -/
@[ext]
structure HiddenJordan (c : A) where
  /-- Underlying vector in `A`. -/
  val : A
  /-- Membership in `peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2)`. -/
  mem : val ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2)

/-- Modified Jordan product on `A` relative to an idempotent `c` and metric `B`:
$x \ast y = \frac{1}{2} (x \cdot y) + B(x, c) y + B(y, c) x - 2 B(x \cdot y, c) c$. -/
noncomputable def hiddenMul (B : LinearMap.BilinForm ℝ A) (c x y : A) : A :=
  (1 / 2 : ℝ) • (x * y) + B x c • y + B y c • x - (2 * B (x * y) c) • c

omit [SMulCommClass ℝ A A] in
/-- Definitional unfolding of `HsiangAlgebra.hiddenMul`. -/
theorem hiddenMul_def (B : LinearMap.BilinForm ℝ A) (c x y : A) :
    hiddenMul B c x y =
      (1 / 2 : ℝ) • (x * y) + B x c • y + B y c • x - (2 * B (x * y) c) • c := rfl

/-- Explicit 24-entry table (Table 1 of Fox–Tkachev / NTV Ch. 6) of potentially realizable
exceptional dimension triples `(n, n₁, n₂)` where `n = dim A`, `n₁ = dim A_c(-1)`, and
`n₂ = dim A_c(-1/2)`. -/
def exceptionalPeirceTable : List (ℕ × ℕ × ℕ) :=
  [ (2, 1, 0), (5, 2, 0), (8, 3, 0), (14, 5, 0), (26, 9, 0),
    (9, 0, 5), (12, 1, 5), (15, 2, 5), (21, 4, 5),
    (15, 0, 8), (18, 1, 8), (21, 2, 8), (24, 3, 8), (30, 5, 8), (42, 9, 8),
    (27, 0, 14), (30, 1, 14), (33, 2, 14), (36, 3, 14),
    (51, 0, 26), (54, 1, 26), (57, 2, 26), (60, 3, 26), (72, 7, 26) ]

/-- Predicate asserting that `d : ℕ` is the Hurwitz dimension of `A` relative to an idempotent `c`:
$n_2(c) = 3 d + 2$. -/
def HasHurwitzDimAt (c : A) (d : ℕ) : Prop :=
  peirceDimNegHalf c = 3 * d + 2

variable (A) in
/-- Predicate asserting that every nonzero idempotent `c` of `A` has `dim A_c(-1/2) = 3 d + 2`. -/
def HasHurwitzDim (d : ℕ) : Prop :=
  ∀ c : A, c ≠ 0 → c * c = c → peirceDimNegHalf c = 3 * d + 2

/-- Hurwitz dimension of `A` (equals `(n₂ - 2) / 3` at `c`, matching `HasHurwitzDimAt`). -/
noncomputable def hurwitzDim (c : A) : ℕ :=
  (peirceDimNegHalf c - 2) / 3

/-- When `HasHurwitzDimAt c d`, `hurwitzDim c = d`. -/
theorem hurwitzDim_eq {c : A} {d : ℕ} (h : HasHurwitzDimAt c d) : hurwitzDim c = d := by
  rw [hurwitzDim, h]
  omega

end PeirceDefs

/-! ### 5. Pseudocomposition, eikonal, and quasicomposition algebras -/

section QuasicompositionDefs

section CommPseudo

variable {C : Type*} [NonUnitalNonAssocCommRing C] [Module ℝ C]

/-- A commutative real algebra with nonzero symmetric bilinear form `b` is a **pseudocomposition
algebra** if $(x \cdot x) \cdot x = b(x, x) x$ for all $x \in C$. -/
def IsPseudocompositionAlg (b : LinearMap.BilinForm ℝ C) : Prop :=
  b.IsSymm ∧ b ≠ 0 ∧ ∀ x : C, (x * x) * x = b x x • x

/-- Definitional unfolding of `HsiangAlgebra.IsPseudocompositionAlg`. -/
theorem isPseudocompositionAlg_def (b : LinearMap.BilinForm ℝ C) :
    IsPseudocompositionAlg b ↔ b.IsSymm ∧ b ≠ 0 ∧ ∀ x : C, (x * x) * x = b x x • x := Iff.rfl

/-- An **eikonal algebra** is a commutative pseudocomposition algebra whose form `b` is a nonzero
scalar multiple `θ • h` of a Euclidean metric `h`. -/
def IsEikonalAlg (h : LinearMap.BilinForm ℝ C) (θ : ℝ) : Prop :=
  IsEuclideanMetric h ∧ θ ≠ 0 ∧ ∀ x : C, (x * x) * x = (θ * h x x) • x

/-- Definitional unfolding of `HsiangAlgebra.IsEikonalAlg`. -/
theorem isEikonalAlg_def (h : LinearMap.BilinForm ℝ C) (θ : ℝ) :
    IsEikonalAlg h θ ↔
      IsEuclideanMetric h ∧ θ ≠ 0 ∧ ∀ x : C, (x * x) * x = (θ * h x x) • x := Iff.rfl

end CommPseudo

section Quasicomp

variable {A : Type*} [NonUnitalNonAssocRing A] [Module ℝ A]

/-- An algebra with involution `star` and involutively invariant metric `B` is a **quasicomposition
algebra** if $x \cdot (\bar{x} \cdot (x \cdot y)) = B(x, x) (x \cdot y)$ for all $x, y \in A$. -/
def IsQuasicompositionAlg [StarRing A] (B : LinearMap.BilinForm ℝ A) : Prop :=
  IsMetric B ∧ IsInvolutivelyInvariant B ∧
    ∀ x y : A, x * (star x * (x * y)) = B x x • (x * y)

/-- Definitional unfolding of `HsiangAlgebra.IsQuasicompositionAlg`. -/
theorem isQuasicompositionAlg_def [StarRing A] (B : LinearMap.BilinForm ℝ A) :
    IsQuasicompositionAlg B ↔
      IsMetric B ∧ IsInvolutivelyInvariant B ∧
        ∀ x y : A, x * (star x * (x * y)) = B x x • (x * y) := Iff.rfl

/-- A **Euclidean quasicomposition algebra** is a quasicomposition algebra whose metric `B` is
positive definite. -/
def IsEuclideanQuasicompositionAlg [StarRing A] (B : LinearMap.BilinForm ℝ A) : Prop :=
  IsEuclideanMetric B ∧ IsInvolutivelyInvariant B ∧
    ∀ x y : A, x * (star x * (x * y)) = B x x • (x * y)

/-- Every Euclidean quasicomposition algebra is a quasicomposition algebra. -/
theorem IsEuclideanQuasicompositionAlg.isQuasicompositionAlg [StarRing A]
    {B : LinearMap.BilinForm ℝ A} (h : IsEuclideanQuasicompositionAlg B) :
    IsQuasicompositionAlg B :=
  ⟨h.1.isMetric, h.2.1, h.2.2⟩

/-- A real algebra with involution `star` and metric `B` satisfies the **composition identity** if
$\bar{x} \cdot (x \cdot y) = B(x, x) y$ for all $x, y \in A$. -/
def IsCompositionIdentity [StarRing A] (B : LinearMap.BilinForm ℝ A) : Prop :=
  IsMetric B ∧ IsInvolutivelyInvariant B ∧
    ∀ x y : A, star x * (x * y) = B x x • y

/-- Any algebra satisfying the composition identity is a quasicomposition algebra. -/
theorem IsCompositionIdentity.isQuasicompositionAlg [StarRing A]
    [SMulCommClass ℝ A A] {B : LinearMap.BilinForm ℝ A} (h : IsCompositionIdentity B) :
    IsQuasicompositionAlg B :=
  ⟨h.1, h.2.1, fun x y ↦ by rw [h.2.2 x y, mul_smul_comm]⟩

/-- The **defect** $\delta(A)$ of a quasicomposition algebra, defined as $\dim A - m$ where
$\mathrm{tr}(L(x) L(\bar{x})) = m B(x, x)$ at any element with $B(x, x) \neq 0$. -/
noncomputable def defect [SMulCommClass ℝ A A] [StarRing A]
    (B : LinearMap.BilinForm ℝ A) : ℕ := by
  classical
  exact if h : ∃ x : A, B x x ≠ 0 then
    Module.finrank ℝ A -
      Int.toNat (⌊LinearMap.trace ℝ A
        (LinearMap.mulLeft ℝ h.choose ∘ₗ LinearMap.mulLeft ℝ (star h.choose)) /
        B h.choose h.choose⌋)
  else 0

end Quasicomp

end QuasicompositionDefs

end HsiangAlgebra
