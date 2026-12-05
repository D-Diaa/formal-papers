module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Coordinate Algebra, Isotropic Subspace, and Affine Plane Dichotomy in Galilean Three-Space

This module develops the foundational coordinate, linear-algebraic, and affine-plane structures on
three-dimensional Galilean space $\mathbb{G}_3$, represented canonically on
$\mathrm{Fin}\, 3 \to \mathbb{R}$:

- Explicit coordinate constructor `PaperLib.GalileanSpace.vec3`, standard basis vectors
  `PaperLib.GalileanSpace.e₁`, `PaperLib.GalileanSpace.e₂`, `PaperLib.GalileanSpace.e₃`, basis
  expansion, and coordinatewise calculus bridges (`PaperLib.GalileanSpace.hasDerivAt_vec3`,
  `PaperLib.GalileanSpace.deriv_vec3`, `PaperLib.GalileanSpace.contDiff_vec3_iff`).
- Isotropic and non-isotropic vectors (`PaperLib.GalileanSpace.IsIsotropicVec`,
  `PaperLib.GalileanSpace.IsNonIsotropicVec`), the two-dimensional isotropic $\mathbb{R}$-submodule
  `PaperLib.GalileanSpace.isotropicSubmodule`, and its canonical $\mathbb{R}$-linear equivalence
  `PaperLib.GalileanSpace.isotropicLinearEquivEuclidean2` with `EuclideanSpace ℝ (Fin 2)`.
- The exclusive dichotomy of affine planes (`PaperLib.GalileanSpace.IsAffinePlane`) into Euclidean
  planes (`PaperLib.GalileanSpace.IsEuclideanPlane`) and isotropic planes
  (`PaperLib.GalileanSpace.IsIsotropicPlane`).

## Main definitions

- `PaperLib.GalileanSpace.vec3`, `PaperLib.GalileanSpace.e₁`, `PaperLib.GalileanSpace.e₂`,
  `PaperLib.GalileanSpace.e₃`: coordinate constructor and standard basis of $\mathbb{G}_3$.
- `PaperLib.GalileanSpace.IsIsotropicVec`, `PaperLib.GalileanSpace.IsNonIsotropicVec`,
  `PaperLib.GalileanSpace.isotropicSubmodule`,
  `PaperLib.GalileanSpace.isotropicLinearEquivEuclidean2`: vector isotropy dichotomy and
  canonical identification of the isotropic subspace with $\mathbb{E}^2$.
- `PaperLib.GalileanSpace.affinePlane`, `PaperLib.GalileanSpace.euclideanPlaneAt`,
  `PaperLib.GalileanSpace.IsAffinePlane`, `PaperLib.GalileanSpace.IsEuclideanPlane`,
  `PaperLib.GalileanSpace.IsIsotropicPlane`: affine coordinate planes, Euclidean planes, and
  isotropic planes in $\mathbb{G}_3$.

## Main results

- `PaperLib.GalileanSpace.eq_smul_basis`, `PaperLib.GalileanSpace.hasDerivAt_vec3`,
  `PaperLib.GalileanSpace.deriv_vec3`, `PaperLib.GalileanSpace.contDiff_vec3_iff`: standard basis
  expansion and coordinatewise calculus bridges.
- `PaperLib.GalileanSpace.isIsotropicVec_or_isNonIsotropicVec`,
  `PaperLib.GalileanSpace.not_isIsotropicVec_and_isNonIsotropicVec`,
  `PaperLib.GalileanSpace.sub_mem_isotropicSubmodule_of_mem_euclideanPlaneAt`: vector isotropy
  dichotomy and displacement isotropy within Euclidean planes.
- `PaperLib.GalileanSpace.not_isEuclideanPlane_and_isIsotropicPlane`,
  `PaperLib.GalileanSpace.isAffinePlane_iff_isEuclideanPlane_or_isIsotropicPlane`: exclusive plane
  dichotomy in $\mathbb{G}_3$.

## References

- I. M. Yaglom, *A Simple Non-Euclidean Geometry and Its Physical Basis*, Springer, 1979,
  DOI: `10.1007/978-1-4612-6135-3`.
- H. Sachs, *Isotrope Geometrie des Raumes*, Vieweg, 1990, DOI: `10.1007/978-3-322-83785-1`.
- B. Divjak and Ž. Milin Šipuš, *Special curves on ruled surfaces in Galilean and
  pseudo-Galilean spaces*, Acta Math. Hungar., DOI: `10.1023/a:1022821824927`.
-/

public section

namespace PaperLib.GalileanSpace

section CoordinateAlgebra

/-- Explicit coordinate constructor sending $(x, y, z) \in \mathbb{R}^3$ to the three-tuple
$(x, y, z) \in \mathbb{G}_3$. -/
@[expose] def vec3 (x y z : ℝ) : Fin 3 → ℝ :=
  ![x, y, z]

/-- Definitional equality for `PaperLib.GalileanSpace.vec3`. -/
lemma vec3_def (x y z : ℝ) : vec3 x y z = ![x, y, z] :=
  rfl

/-- Zeroth coordinate of `PaperLib.GalileanSpace.vec3`. -/
@[simp, grind =]
lemma vec3_zero (x y z : ℝ) : vec3 x y z 0 = x :=
  rfl

/-- First coordinate of `PaperLib.GalileanSpace.vec3`. -/
@[simp, grind =]
lemma vec3_one (x y z : ℝ) : vec3 x y z 1 = y :=
  rfl

/-- Second coordinate of `PaperLib.GalileanSpace.vec3`. -/
@[simp, grind =]
lemma vec3_two (x y z : ℝ) : vec3 x y z 2 = z :=
  rfl

/-- Every vector $X \in \mathbb{G}_3$ equals `PaperLib.GalileanSpace.vec3` applied to
$(X_0, X_1, X_2)$. -/
lemma eq_vec3 (X : Fin 3 → ℝ) : X = vec3 (X 0) (X 1) (X 2) := by
  ext i
  fin_cases i <;> rfl

/-- A coordinate triple `vec3 x y z` vanishes if and only if all three coordinates vanish. -/
@[grind =]
lemma vec3_eq_zero_iff (x y z : ℝ) : vec3 x y z = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0 := by
  refine ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  ext i
  fin_cases i <;> rfl

/-- The coordinate triple `(0, 0, 0)` is the zero vector in $\mathbb{G}_3$. -/
@[simp, grind =]
lemma vec3_zero_zero_zero : vec3 0 0 0 = 0 :=
  (vec3_eq_zero_iff 0 0 0).mpr ⟨rfl, rfl, rfl⟩

/-- Injectivity of `PaperLib.GalileanSpace.vec3` in all three real coordinates. -/
@[simp, grind =]
lemma vec3_inj (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ = vec3 x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  refine ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  rfl

/-- Coordinatewise addition for `PaperLib.GalileanSpace.vec3`. -/
@[simp, grind =]
lemma vec3_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ + vec3 x₂ y₂ z₂ = vec3 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise negation for `PaperLib.GalileanSpace.vec3`. -/
@[simp, grind =]
lemma vec3_neg (x y z : ℝ) : -vec3 x y z = vec3 (-x) (-y) (-z) := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise subtraction for `PaperLib.GalileanSpace.vec3`. -/
@[simp, grind =]
lemma vec3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ - vec3 x₂ y₂ z₂ = vec3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise scalar multiplication for `PaperLib.GalileanSpace.vec3`. -/
@[simp, grind =]
lemma vec3_smul (c x y z : ℝ) : c • vec3 x y z = vec3 (c * x) (c * y) (c * z) := by
  ext i
  fin_cases i <;> rfl

/-- First standard basis vector $e_1 = (1, 0, 0)$ in $\mathbb{G}_3$. -/
@[expose] def e₁ : Fin 3 → ℝ :=
  vec3 1 0 0

/-- Definitional equality for `PaperLib.GalileanSpace.e₁`. -/
lemma e₁_def : e₁ = vec3 1 0 0 :=
  rfl

/-- Second standard basis vector $e_2 = (0, 1, 0)$ in $\mathbb{G}_3$. -/
@[expose] def e₂ : Fin 3 → ℝ :=
  vec3 0 1 0

/-- Definitional equality for `PaperLib.GalileanSpace.e₂`. -/
lemma e₂_def : e₂ = vec3 0 1 0 :=
  rfl

/-- Third standard basis vector $e_3 = (0, 0, 1)$ in $\mathbb{G}_3$. -/
@[expose] def e₃ : Fin 3 → ℝ :=
  vec3 0 0 1

/-- Definitional equality for `PaperLib.GalileanSpace.e₃`. -/
lemma e₃_def : e₃ = vec3 0 0 1 :=
  rfl

@[simp, grind =] lemma e₁_zero : e₁ 0 = 1 := rfl

@[simp, grind =] lemma e₁_one : e₁ 1 = 0 := rfl

@[simp, grind =] lemma e₁_two : e₁ 2 = 0 := rfl

@[simp, grind =] lemma e₂_zero : e₂ 0 = 0 := rfl

@[simp, grind =] lemma e₂_one : e₂ 1 = 1 := rfl

@[simp, grind =] lemma e₂_two : e₂ 2 = 0 := rfl

@[simp, grind =] lemma e₃_zero : e₃ 0 = 0 := rfl

@[simp, grind =] lemma e₃_one : e₃ 1 = 0 := rfl

@[simp, grind =] lemma e₃_two : e₃ 2 = 1 := rfl

/-- The first standard basis vector $e_1$ is nonzero. -/
lemma e₁_ne_zero : e₁ ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  norm_num at h0

/-- The second standard basis vector $e_2$ is nonzero. -/
lemma e₂_ne_zero : e₂ ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  norm_num at h1

/-- The third standard basis vector $e_3$ is nonzero. -/
lemma e₃_ne_zero : e₃ ≠ 0 := by
  intro h
  have h2 := congrFun h 2
  norm_num at h2

/-- Expansion of `vec3 x y z` in the standard basis $(e_1, e_2, e_3)$. -/
lemma vec3_eq_smul_basis (x y z : ℝ) : vec3 x y z = x • e₁ + y • e₂ + z • e₃ := by
  ext i
  fin_cases i <;> simp [e₁, e₂, e₃]

/-- Every vector $X \in \mathbb{G}_3$ expands in the standard basis $(e_1, e_2, e_3)$ as
$X_0 e_1 + X_1 e_2 + X_2 e_3$. -/
lemma eq_smul_basis (X : Fin 3 → ℝ) : X = X 0 • e₁ + X 1 • e₂ + X 2 • e₃ := by
  conv_lhs => rw [eq_vec3 X]
  exact vec3_eq_smul_basis (X 0) (X 1) (X 2)

/-- Coordinatewise `HasDerivAt` rule for $t \mapsto (x(t), y(t), z(t))$ via
`PaperLib.GalileanSpace.vec3`. -/
lemma hasDerivAt_vec3 {x y z : ℝ → ℝ} {x' y' z' s : ℝ}
    (hx : HasDerivAt x x' s) (hy : HasDerivAt y y' s) (hz : HasDerivAt z z' s) :
    HasDerivAt (fun t ↦ vec3 (x t) (y t) (z t)) (vec3 x' y' z') s := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

private lemma forall_vec3_iff (P : (ℝ → ℝ) → Prop) (x y z : ℝ → ℝ) :
    (∀ i : Fin 3, P (fun t ↦ vec3 (x t) (y t) (z t) i)) ↔ P x ∧ P y ∧ P z := by
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, ?_⟩
  rintro ⟨hx, hy, hz⟩ i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

/-- Coordinatewise `DifferentiableAt` characterization for $t \mapsto (x(t), y(t), z(t))$. -/
lemma differentiableAt_vec3_iff {x y z : ℝ → ℝ} {s : ℝ} :
    DifferentiableAt ℝ (fun t ↦ vec3 (x t) (y t) (z t)) s ↔
      DifferentiableAt ℝ x s ∧ DifferentiableAt ℝ y s ∧ DifferentiableAt ℝ z s :=
  differentiableAt_pi.trans (forall_vec3_iff (DifferentiableAt ℝ · s) x y z)

/-- Coordinatewise `Differentiable` characterization for $t \mapsto (x(t), y(t), z(t))$. -/
lemma differentiable_vec3_iff {x y z : ℝ → ℝ} :
    Differentiable ℝ (fun t ↦ vec3 (x t) (y t) (z t)) ↔
      Differentiable ℝ x ∧ Differentiable ℝ y ∧ Differentiable ℝ z :=
  differentiable_pi.trans (forall_vec3_iff (Differentiable ℝ) x y z)

/-- Coordinatewise `deriv` formula for $t \mapsto (x(t), y(t), z(t))$ when all three coordinate
functions are differentiable at $s$. -/
lemma deriv_vec3 {x y z : ℝ → ℝ} {s : ℝ}
    (hx : DifferentiableAt ℝ x s) (hy : DifferentiableAt ℝ y s) (hz : DifferentiableAt ℝ z s) :
    deriv (fun t ↦ vec3 (x t) (y t) (z t)) s = vec3 (deriv x s) (deriv y s) (deriv z s) :=
  (hasDerivAt_vec3 hx.hasDerivAt hy.hasDerivAt hz.hasDerivAt).deriv

/-- Coordinatewise `ContDiff` characterization for $t \mapsto (x(t), y(t), z(t))$. -/
lemma contDiff_vec3_iff {x y z : ℝ → ℝ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun t ↦ vec3 (x t) (y t) (z t)) ↔
      ContDiff ℝ n x ∧ ContDiff ℝ n y ∧ ContDiff ℝ n z :=
  contDiff_pi.trans (forall_vec3_iff (ContDiff ℝ n) x y z)

end CoordinateAlgebra

section IsotropicVectorsAndSubmodule

/-- A vector $X \in \mathbb{G}_3$ is *isotropic* if its first coordinate vanishes ($X_0 = 0$). -/
@[expose] def IsIsotropicVec (X : Fin 3 → ℝ) : Prop :=
  X 0 = 0

/-- Definitional equality for `PaperLib.GalileanSpace.IsIsotropicVec`. -/
lemma isIsotropicVec_def (X : Fin 3 → ℝ) : IsIsotropicVec X = (X 0 = 0) :=
  rfl

/-- Unfolding equivalence for `PaperLib.GalileanSpace.IsIsotropicVec`. -/
@[simp, grind =]
lemma isIsotropicVec_iff (X : Fin 3 → ℝ) : IsIsotropicVec X ↔ X 0 = 0 :=
  Iff.rfl

/-- A vector $X \in \mathbb{G}_3$ is *non-isotropic* if its first coordinate is nonzero
($X_0 \neq 0$). -/
@[expose] def IsNonIsotropicVec (X : Fin 3 → ℝ) : Prop :=
  X 0 ≠ 0

/-- Definitional equality for `PaperLib.GalileanSpace.IsNonIsotropicVec`. -/
lemma isNonIsotropicVec_def (X : Fin 3 → ℝ) : IsNonIsotropicVec X = (X 0 ≠ 0) :=
  rfl

/-- Unfolding equivalence for `PaperLib.GalileanSpace.IsNonIsotropicVec`. -/
@[simp, grind =]
lemma isNonIsotropicVec_iff (X : Fin 3 → ℝ) : IsNonIsotropicVec X ↔ X 0 ≠ 0 :=
  Iff.rfl

/-- A vector in $\mathbb{G}_3$ is non-isotropic if and only if it is not isotropic. -/
lemma isNonIsotropicVec_iff_not_isIsotropicVec (X : Fin 3 → ℝ) :
    IsNonIsotropicVec X ↔ ¬ IsIsotropicVec X :=
  Iff.rfl

/-- Every vector in $\mathbb{G}_3$ is either isotropic or non-isotropic. -/
theorem isIsotropicVec_or_isNonIsotropicVec (X : Fin 3 → ℝ) :
    IsIsotropicVec X ∨ IsNonIsotropicVec X :=
  em (X 0 = 0)

/-- No vector in $\mathbb{G}_3$ is simultaneously isotropic and non-isotropic. -/
theorem not_isIsotropicVec_and_isNonIsotropicVec (X : Fin 3 → ℝ) :
    ¬ (IsIsotropicVec X ∧ IsNonIsotropicVec X) :=
  fun ⟨h₁, h₂⟩ ↦ h₂ h₁

/-- The zero vector in $\mathbb{G}_3$ is isotropic. -/
lemma isIsotropicVec_zero : IsIsotropicVec 0 :=
  rfl

/-- Isotropic vectors in $\mathbb{G}_3$ are closed under addition. -/
lemma IsIsotropicVec.add {X Y : Fin 3 → ℝ} (hX : IsIsotropicVec X) (hY : IsIsotropicVec Y) :
    IsIsotropicVec (X + Y) := by
  rw [isIsotropicVec_iff] at hX hY ⊢
  simp [hX, hY]

/-- Isotropic vectors in $\mathbb{G}_3$ are closed under negation. -/
lemma IsIsotropicVec.neg {X : Fin 3 → ℝ} (hX : IsIsotropicVec X) :
    IsIsotropicVec (-X) := by
  rw [isIsotropicVec_iff] at hX ⊢
  simp [hX]

/-- Isotropic vectors in $\mathbb{G}_3$ are closed under subtraction. -/
lemma IsIsotropicVec.sub {X Y : Fin 3 → ℝ} (hX : IsIsotropicVec X) (hY : IsIsotropicVec Y) :
    IsIsotropicVec (X - Y) := by
  rw [isIsotropicVec_iff] at hX hY ⊢
  simp [hX, hY]

/-- Isotropic vectors in $\mathbb{G}_3$ are closed under real scalar multiplication. -/
lemma IsIsotropicVec.smul (c : ℝ) {X : Fin 3 → ℝ} (hX : IsIsotropicVec X) :
    IsIsotropicVec (c • X) := by
  rw [isIsotropicVec_iff] at hX ⊢
  simp [hX]

/-- The second standard basis vector $e_2$ is isotropic. -/
lemma isIsotropicVec_e₂ : IsIsotropicVec e₂ :=
  rfl

/-- The third standard basis vector $e_3$ is isotropic. -/
lemma isIsotropicVec_e₃ : IsIsotropicVec e₃ :=
  rfl

/-- The first standard basis vector $e_1$ is non-isotropic. -/
lemma isNonIsotropicVec_e₁ : IsNonIsotropicVec e₁ :=
  one_ne_zero

/-- The first standard basis vector $e_1$ is not isotropic. -/
lemma not_isIsotropicVec_e₁ : ¬ IsIsotropicVec e₁ :=
  one_ne_zero

/-- The second standard basis vector $e_2$ is not non-isotropic. -/
lemma not_isNonIsotropicVec_e₂ : ¬ IsNonIsotropicVec e₂ :=
  not_not.mpr rfl

/-- Nonzero positive witness for `PaperLib.GalileanSpace.IsIsotropicVec`. -/
lemma exists_isIsotropicVec_ne_zero : ∃ X : Fin 3 → ℝ, X ≠ 0 ∧ IsIsotropicVec X :=
  ⟨e₂, e₂_ne_zero, isIsotropicVec_e₂⟩

/-- Negative non-tautology witness for `PaperLib.GalileanSpace.IsIsotropicVec`. -/
lemma exists_not_isIsotropicVec : ∃ X : Fin 3 → ℝ, ¬ IsIsotropicVec X :=
  ⟨e₁, not_isIsotropicVec_e₁⟩

/-- Positive witness for `PaperLib.GalileanSpace.IsNonIsotropicVec`. -/
lemma exists_isNonIsotropicVec : ∃ X : Fin 3 → ℝ, IsNonIsotropicVec X :=
  ⟨e₁, isNonIsotropicVec_e₁⟩

/-- Nonzero negative non-tautology witness for `PaperLib.GalileanSpace.IsNonIsotropicVec`. -/
lemma exists_not_isNonIsotropicVec_ne_zero : ∃ X : Fin 3 → ℝ, X ≠ 0 ∧ ¬ IsNonIsotropicVec X :=
  ⟨e₂, e₂_ne_zero, not_isNonIsotropicVec_e₂⟩

/-- The two-dimensional $\mathbb{R}$-submodule of isotropic vectors
$\{X \in \mathbb{G}_3 \mid X_0 = 0\}$. -/
@[expose] def isotropicSubmodule : Submodule ℝ (Fin 3 → ℝ) where
  carrier := {X : Fin 3 → ℝ | X 0 = 0}
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    simp [hx, hy]
  zero_mem' := rfl
  smul_mem' c {x} hx := by
    rw [Set.mem_ofPred_eq] at hx ⊢
    simp [hx]

/-- Definitional carrier equality for `PaperLib.GalileanSpace.isotropicSubmodule`. -/
lemma isotropicSubmodule_def :
    (isotropicSubmodule : Set (Fin 3 → ℝ)) = {X : Fin 3 → ℝ | X 0 = 0} :=
  rfl

/-- Membership in `PaperLib.GalileanSpace.isotropicSubmodule` is vanishing of the zeroth
coordinate. -/
@[simp, grind =]
lemma mem_isotropicSubmodule_iff (X : Fin 3 → ℝ) : X ∈ isotropicSubmodule ↔ X 0 = 0 :=
  Iff.rfl

/-- Membership in `PaperLib.GalileanSpace.isotropicSubmodule` is equivalent to
`PaperLib.GalileanSpace.IsIsotropicVec`. -/
lemma mem_isotropicSubmodule_iff_isIsotropicVec (X : Fin 3 → ℝ) :
    X ∈ isotropicSubmodule ↔ IsIsotropicVec X :=
  Iff.rfl

/-- Canonical $\mathbb{R}$-linear equivalence identifying
`PaperLib.GalileanSpace.isotropicSubmodule` with `EuclideanSpace ℝ (Fin 2)` via
$(0, y, z) \mapsto (y, z)$. -/
@[expose] noncomputable def isotropicLinearEquivEuclidean2 :
    isotropicSubmodule ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun u := WithLp.toLp 2 ![u.1 1, u.1 2]
  map_add' u v := by
    ext i
    fin_cases i <;> rfl
  map_smul' c u := by
    ext i
    fin_cases i <;> rfl
  invFun w := ⟨vec3 0 (w 0) (w 1), rfl⟩
  left_inv u := by
    ext i
    fin_cases i
    · exact u.2.symm
    · rfl
    · rfl
  right_inv w := by
    ext i
    fin_cases i <;> rfl

/-- Definitional formula for `PaperLib.GalileanSpace.isotropicLinearEquivEuclidean2`. -/
lemma isotropicLinearEquivEuclidean2_def (u : isotropicSubmodule) :
    isotropicLinearEquivEuclidean2 u = WithLp.toLp 2 ![u.1 1, u.1 2] :=
  rfl

/-- Zeroth Euclidean coordinate under `PaperLib.GalileanSpace.isotropicLinearEquivEuclidean2`. -/
@[simp, grind =]
lemma isotropicLinearEquivEuclidean2_apply_zero (u : isotropicSubmodule) :
    isotropicLinearEquivEuclidean2 u 0 = u.1 1 :=
  rfl

/-- First Euclidean coordinate under `PaperLib.GalileanSpace.isotropicLinearEquivEuclidean2`. -/
@[simp, grind =]
lemma isotropicLinearEquivEuclidean2_apply_one (u : isotropicSubmodule) :
    isotropicLinearEquivEuclidean2 u 1 = u.1 2 :=
  rfl

/-- Underlying vector of the inverse equivalence
`PaperLib.GalileanSpace.isotropicLinearEquivEuclidean2.symm`. -/
@[simp, grind =]
lemma coe_isotropicLinearEquivEuclidean2_symm_apply (w : EuclideanSpace ℝ (Fin 2)) :
    (isotropicLinearEquivEuclidean2.symm w : Fin 3 → ℝ) = vec3 0 (w 0) (w 1) :=
  rfl

end IsotropicVectorsAndSubmodule

section PlaneDichotomy

/-- Coordinate locus $\{p \in \mathbb{G}_3 \mid a p_0 + b p_1 + c p_2 = d\}$ of a linear equation
in Galilean three-space. -/
@[expose] def affinePlane (a b c d : ℝ) : Set (Fin 3 → ℝ) :=
  {p : Fin 3 → ℝ | a * p 0 + b * p 1 + c * p 2 = d}

/-- Definitional equality for `PaperLib.GalileanSpace.affinePlane`. -/
lemma affinePlane_def (a b c d : ℝ) :
    affinePlane a b c d = {p : Fin 3 → ℝ | a * p 0 + b * p 1 + c * p 2 = d} :=
  rfl

/-- Membership characterization for `PaperLib.GalileanSpace.affinePlane`. -/
@[simp, grind =]
lemma mem_affinePlane_iff (a b c d : ℝ) (p : Fin 3 → ℝ) :
    p ∈ affinePlane a b c d ↔ a * p 0 + b * p 1 + c * p 2 = d :=
  Iff.rfl

/-- The Euclidean plane $\{p \in \mathbb{G}_3 \mid p_0 = x_0\}$ at temporal coordinate
$x_0 \in \mathbb{R}$. -/
@[expose] def euclideanPlaneAt (x₀ : ℝ) : Set (Fin 3 → ℝ) :=
  {p : Fin 3 → ℝ | p 0 = x₀}

/-- Definitional equality for `PaperLib.GalileanSpace.euclideanPlaneAt`. -/
lemma euclideanPlaneAt_def (x₀ : ℝ) :
    euclideanPlaneAt x₀ = {p : Fin 3 → ℝ | p 0 = x₀} :=
  rfl

/-- Membership characterization for `PaperLib.GalileanSpace.euclideanPlaneAt`. -/
@[simp, grind =]
lemma mem_euclideanPlaneAt_iff (x₀ : ℝ) (p : Fin 3 → ℝ) :
    p ∈ euclideanPlaneAt x₀ ↔ p 0 = x₀ :=
  Iff.rfl

/-- Any displacement $p - q$ between points in the same Euclidean plane $p_0 = x_0$ belongs to
`PaperLib.GalileanSpace.isotropicSubmodule`. -/
theorem sub_mem_isotropicSubmodule_of_mem_euclideanPlaneAt {x₀ : ℝ} {p q : Fin 3 → ℝ}
    (hp : p ∈ euclideanPlaneAt x₀) (hq : q ∈ euclideanPlaneAt x₀) :
    p - q ∈ isotropicSubmodule := by
  simp only [mem_euclideanPlaneAt_iff, mem_isotropicSubmodule_iff, Pi.sub_apply] at hp hq ⊢
  linarith

/-- A subset $P \subseteq \mathbb{G}_3$ is an *affine plane* if
$P = \{p \mid a p_0 + b p_1 + c p_2 = d\}$ for some $(a, b, c) \neq (0, 0, 0)$ and
$d \in \mathbb{R}$. -/
@[expose] def IsAffinePlane (P : Set (Fin 3 → ℝ)) : Prop :=
  ∃ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ P = affinePlane a b c d

/-- Definitional equality for `PaperLib.GalileanSpace.IsAffinePlane`. -/
lemma isAffinePlane_def (P : Set (Fin 3 → ℝ)) :
    IsAffinePlane P = (∃ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ P = affinePlane a b c d) :=
  rfl

/-- Unfolding equivalence for `PaperLib.GalileanSpace.IsAffinePlane`. -/
@[grind =]
lemma isAffinePlane_iff (P : Set (Fin 3 → ℝ)) :
    IsAffinePlane P ↔ ∃ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ P = affinePlane a b c d :=
  Iff.rfl

/-- A subset $P \subseteq \mathbb{G}_3$ is a *Euclidean plane* if $P = \{p \mid p_0 = x_0\}$ for
some $x_0 \in \mathbb{R}$. -/
@[expose] def IsEuclideanPlane (P : Set (Fin 3 → ℝ)) : Prop :=
  ∃ x₀ : ℝ, P = euclideanPlaneAt x₀

/-- Definitional equality for `PaperLib.GalileanSpace.IsEuclideanPlane`. -/
lemma isEuclideanPlane_def (P : Set (Fin 3 → ℝ)) :
    IsEuclideanPlane P = (∃ x₀ : ℝ, P = euclideanPlaneAt x₀) :=
  rfl

/-- Unfolding equivalence for `PaperLib.GalileanSpace.IsEuclideanPlane`. -/
@[grind =]
lemma isEuclideanPlane_iff (P : Set (Fin 3 → ℝ)) :
    IsEuclideanPlane P ↔ ∃ x₀ : ℝ, P = euclideanPlaneAt x₀ :=
  Iff.rfl

/-- A subset $P \subseteq \mathbb{G}_3$ is an *isotropic plane* if
$P = \{p \mid a p_0 + b p_1 + c p_2 = d\}$ with $(b, c) \neq (0, 0)$. -/
@[expose] def IsIsotropicPlane (P : Set (Fin 3 → ℝ)) : Prop :=
  ∃ a b c d : ℝ, (b ≠ 0 ∨ c ≠ 0) ∧ P = affinePlane a b c d

/-- Definitional equality for `PaperLib.GalileanSpace.IsIsotropicPlane`. -/
lemma isIsotropicPlane_def (P : Set (Fin 3 → ℝ)) :
    IsIsotropicPlane P = (∃ a b c d : ℝ, (b ≠ 0 ∨ c ≠ 0) ∧ P = affinePlane a b c d) :=
  rfl

/-- Unfolding equivalence for `PaperLib.GalileanSpace.IsIsotropicPlane`. -/
@[grind =]
lemma isIsotropicPlane_iff (P : Set (Fin 3 → ℝ)) :
    IsIsotropicPlane P ↔ ∃ a b c d : ℝ, (b ≠ 0 ∨ c ≠ 0) ∧ P = affinePlane a b c d :=
  Iff.rfl

/-- Every Euclidean plane $p_0 = x_0$ equals `affinePlane 1 0 0 x₀`. -/
lemma euclideanPlaneAt_eq_affinePlane (x₀ : ℝ) :
    euclideanPlaneAt x₀ = affinePlane 1 0 0 x₀ := by
  ext p
  simp

/-- When $b = c = 0$ and $a \neq 0$, `affinePlane a 0 0 d` coincides with
`euclideanPlaneAt (d / a)`. -/
lemma affinePlane_zero_zero_eq_euclideanPlaneAt {a d : ℝ} (ha : a ≠ 0) :
    affinePlane a 0 0 d = euclideanPlaneAt (d / a) := by
  ext p
  simp only [mem_affinePlane_iff, zero_mul, add_zero, mem_euclideanPlaneAt_iff]
  exact ⟨fun h ↦ eq_div_of_mul_eq ha (by linarith), fun h ↦ by rw [h, mul_div_cancel₀ _ ha]⟩

/-- For every $x_0 \in \mathbb{R}$, `euclideanPlaneAt x₀` is a Euclidean plane. -/
lemma isEuclideanPlane_euclideanPlaneAt (x₀ : ℝ) : IsEuclideanPlane (euclideanPlaneAt x₀) :=
  ⟨x₀, rfl⟩

/-- The coordinate plane $p_1 = 0$ (`affinePlane 0 1 0 0`) is an isotropic plane. -/
lemma isIsotropicPlane_affinePlane_one : IsIsotropicPlane (affinePlane 0 1 0 0) :=
  ⟨0, 1, 0, 0, Or.inl one_ne_zero, rfl⟩

/-- Every Euclidean plane in $\mathbb{G}_3$ is an affine plane. -/
lemma IsEuclideanPlane.isAffinePlane {P : Set (Fin 3 → ℝ)} (hP : IsEuclideanPlane P) :
    IsAffinePlane P := by
  rcases hP with ⟨x₀, rfl⟩
  exact ⟨1, 0, 0, x₀, Or.inl one_ne_zero, euclideanPlaneAt_eq_affinePlane x₀⟩

/-- Every isotropic plane in $\mathbb{G}_3$ is an affine plane. -/
lemma IsIsotropicPlane.isAffinePlane {P : Set (Fin 3 → ℝ)} (hP : IsIsotropicPlane P) :
    IsAffinePlane P := by
  rcases hP with ⟨a, b, c, d, hbc, rfl⟩
  exact ⟨a, b, c, d, Or.inr hbc, rfl⟩

/-- No subset of $\mathbb{G}_3$ is simultaneously a Euclidean plane and an isotropic plane. -/
theorem not_isEuclideanPlane_and_isIsotropicPlane (P : Set (Fin 3 → ℝ)) :
    ¬ (IsEuclideanPlane P ∧ IsIsotropicPlane P) := by
  rintro ⟨⟨x₀, rfl⟩, ⟨a, b, c, d, hbc, hEq⟩⟩
  have hmem : ∀ y z : ℝ, vec3 x₀ y z ∈ affinePlane a b c d := by
    intro y z
    rw [← hEq]
    simp
  have h00 := (mem_affinePlane_iff a b c d (vec3 x₀ 0 0)).mp (hmem 0 0)
  have h10 := (mem_affinePlane_iff a b c d (vec3 x₀ 1 0)).mp (hmem 1 0)
  have h01 := (mem_affinePlane_iff a b c d (vec3 x₀ 0 1)).mp (hmem 0 1)
  simp only [vec3_zero, vec3_one, vec3_two] at h00 h10 h01
  rcases hbc with hb | hc
  · exact hb (by linarith)
  · exact hc (by linarith)

/-- Dichotomy of planes in $\mathbb{G}_3$: a subset is an affine plane if and only if it is
either a Euclidean plane or an isotropic plane. -/
theorem isAffinePlane_iff_isEuclideanPlane_or_isIsotropicPlane (P : Set (Fin 3 → ℝ)) :
    IsAffinePlane P ↔ IsEuclideanPlane P ∨ IsIsotropicPlane P := by
  refine ⟨?_, fun h ↦ h.elim IsEuclideanPlane.isAffinePlane IsIsotropicPlane.isAffinePlane⟩
  rintro ⟨a, b, c, d, habc, rfl⟩
  by_cases hbc : b ≠ 0 ∨ c ≠ 0
  · exact Or.inr ⟨a, b, c, d, hbc, rfl⟩
  · push Not at hbc
    rcases hbc with ⟨rfl, rfl⟩
    have ha : a ≠ 0 := by
      rcases habc with ha | hb | hc
      · exact ha
      · exact absurd rfl hb
      · exact absurd rfl hc
    exact Or.inl ⟨d / a, affinePlane_zero_zero_eq_euclideanPlaneAt ha⟩

/-- The empty subset of $\mathbb{G}_3$ is not an affine plane. -/
lemma not_isAffinePlane_empty : ¬ IsAffinePlane (∅ : Set (Fin 3 → ℝ)) := by
  rintro ⟨a, b, c, d, habc, hEq⟩
  rcases habc with ha | hb | hc
  · have h : vec3 (d / a) 0 0 ∈ affinePlane a b c d := by simp [mul_div_cancel₀ _ ha]
    rw [← hEq] at h
    exact h
  · have h : vec3 0 (d / b) 0 ∈ affinePlane a b c d := by simp [mul_div_cancel₀ _ hb]
    rw [← hEq] at h
    exact h
  · have h : vec3 0 0 (d / c) ∈ affinePlane a b c d := by simp [mul_div_cancel₀ _ hc]
    rw [← hEq] at h
    exact h

/-- Positive witness for `PaperLib.GalileanSpace.IsAffinePlane`. -/
lemma exists_isAffinePlane : ∃ P : Set (Fin 3 → ℝ), IsAffinePlane P :=
  ⟨euclideanPlaneAt 0, (isEuclideanPlane_euclideanPlaneAt 0).isAffinePlane⟩

/-- Negative witness for `PaperLib.GalileanSpace.IsAffinePlane`. -/
lemma exists_not_isAffinePlane : ∃ P : Set (Fin 3 → ℝ), ¬ IsAffinePlane P :=
  ⟨∅, not_isAffinePlane_empty⟩

/-- Positive witness for `PaperLib.GalileanSpace.IsEuclideanPlane`. -/
lemma exists_isEuclideanPlane : ∃ P : Set (Fin 3 → ℝ), IsEuclideanPlane P :=
  ⟨euclideanPlaneAt 0, isEuclideanPlane_euclideanPlaneAt 0⟩

/-- Negative witness for `PaperLib.GalileanSpace.IsEuclideanPlane`. -/
lemma exists_not_isEuclideanPlane : ∃ P : Set (Fin 3 → ℝ), ¬ IsEuclideanPlane P :=
  ⟨affinePlane 0 1 0 0, fun h ↦
    not_isEuclideanPlane_and_isIsotropicPlane _ ⟨h, isIsotropicPlane_affinePlane_one⟩⟩

/-- Positive witness for `PaperLib.GalileanSpace.IsIsotropicPlane`. -/
lemma exists_isIsotropicPlane : ∃ P : Set (Fin 3 → ℝ), IsIsotropicPlane P :=
  ⟨affinePlane 0 1 0 0, isIsotropicPlane_affinePlane_one⟩

/-- Negative witness for `PaperLib.GalileanSpace.IsIsotropicPlane`. -/
lemma exists_not_isIsotropicPlane : ∃ P : Set (Fin 3 → ℝ), ¬ IsIsotropicPlane P :=
  ⟨euclideanPlaneAt 0, fun h ↦
    not_isEuclideanPlane_and_isIsotropicPlane _ ⟨isEuclideanPlane_euclideanPlaneAt 0, h⟩⟩

end PlaneDichotomy

end PaperLib.GalileanSpace
