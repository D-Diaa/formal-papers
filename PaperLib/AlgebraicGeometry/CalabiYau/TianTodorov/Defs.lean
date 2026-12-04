module

public import PaperLib.Algebra.DifferentialGraded.Commutative
public import PaperLib.Algebra.DifferentialGraded.Derivation.Basic
public import PaperLib.Algebra.DifferentialGraded.Derivation.Homotopy

/-!
# Batalin--Vilkovisky Operators, Tian--Todorov Brackets, and Differential BV Algebras

This module introduces the algebraic foundations of Batalin--Vilkovisky (BV) operators, the
Tian--Todorov bracket, differential Batalin--Vilkovisky (dBV) algebras, the degree-`4`
`d Δ`-condition, and formal Maurer--Cartan deformations over arbitrary commutative rings, and
proves the core Tian--Todorov identities:

1. **Tian--Todorov bracket, BV operators, dBV algebras, and formal Maurer--Cartan deformations**:
   `TauCeti.tianTodorovBracket`, `TauCeti.IsBVOperator`, `TauCeti.IsDiffBVAlgebra`,
   `TauCeti.HasDegreeFourDDelta`, and `TauCeti.IsFormalBTTDeformation`.
2. **Tian--Todorov identities, derivations over the bracket, and shifted graded Jacobi**:
   homogeneous bidegree `i + j - 1`, shifted Koszul skew-symmetry, degree-`2` symmetry, the
   Tian--Todorov formula `{α, β}_Δ = Δ (α * β)` on divergence-free degree-`2` classes, derivation
   compatibility of `Δ` and `d`, the shifted graded Jacobi identity, and the degree-`2` cyclic
   Jacobi identity.

## Main declarations

- `TauCeti.tianTodorovBracket`, `TauCeti.tianTodorovBracket_def`,
  `TauCeti.tianTodorovBracket_apply`, `TauCeti.tianTodorovBracket_apply_of_mem`.
- `TauCeti.IsBVOperator`, `TauCeti.isBVOperator_def`, `TauCeti.isBVOperator_iff`,
  `TauCeti.IsDiffBVAlgebra`, `TauCeti.isDiffBVAlgebra_def`, `TauCeti.isDiffBVAlgebra_iff`,
  `TauCeti.HasDegreeFourDDelta`, `TauCeti.hasDegreeFourDDelta_def`,
  `TauCeti.hasDegreeFourDDelta_iff`, `TauCeti.IsFormalBTTDeformation`,
  `TauCeti.isFormalBTTDeformation_def`, `TauCeti.isFormalBTTDeformation_iff`.
- `TauCeti.IsBVOperator.tianTodorovBracket_mem`, `TauCeti.IsBVOperator.tianTodorovBracket_skew`,
  `TauCeti.tianTodorovBracket_comm_of_mem_two`,
  `TauCeti.tianTodorovBracket_eq_map_mul_of_mem_two`,
  `TauCeti.IsBVOperator.map_tianTodorovBracket_eq_zero_of_mem_two`,
  `TauCeti.tianTodorovBracket_eq_zero_of_isGradedDerivation`,
  `TauCeti.IsBVOperator.map_tianTodorovBracket`,
  `TauCeti.IsDiffBVAlgebra.map_d_tianTodorovBracket`,
  `TauCeti.IsBVOperator.tianTodorovBracket_jacobi`,
  `TauCeti.IsBVOperator.cyclic_jacobi_of_mem_two`.
-/

@[expose] public section

namespace TauCeti

/-! ### 1. Tian--Todorov bracket, BV operators, dBV algebras, and formal Maurer--Cartan sequences -/

section Defs

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜]

/-- The `R`-bilinear **Tian--Todorov bracket** (or **Koszul--Batalin--Vilkovisky bracket**)
`{x, y}_Δ := Δ (σ x * y) - Δ (σ x) * y - x * Δ y` attached to an `R`-linear endomorphism `Δ` on an
internally `ℤ`-graded `R`-algebra `(A, 𝒜)`, where `σ = koszulTwist 1` scales `x ∈ 𝒜 i` by
`(-1)^i`. -/
noncomputable def tianTodorovBracket (Δ : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A where
  toFun x :=
    let σx := (InternalGrading.ofDecomposition 𝒜).koszulTwist 1 x
    Δ.comp (LinearMap.mulLeft R σx) - LinearMap.mulLeft R (Δ σx) - LinearMap.mulLeft R x ∘ₗ Δ
  map_add' _ _ := by ext; simp only [map_add, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.add_apply, add_mul]; abel
  map_smul' _ _ := by ext; simp [smul_sub]

/-- Explicit definition of `tianTodorovBracket` as an `R`-bilinear map. -/
theorem tianTodorovBracket_def (Δ : A →ₗ[R] A) (x : A) :
    tianTodorovBracket 𝒜 Δ x =
      let σx := (InternalGrading.ofDecomposition 𝒜).koszulTwist 1 x
      Δ.comp (LinearMap.mulLeft R σx) - LinearMap.mulLeft R (Δ σx) -
        LinearMap.mulLeft R x ∘ₗ Δ := rfl

/-- Pointwise evaluation of `tianTodorovBracket` via `koszulTwist 1`. -/
@[simp, grind =]
theorem tianTodorovBracket_apply (Δ : A →ₗ[R] A) (x y : A) :
    tianTodorovBracket 𝒜 Δ x y =
      Δ ((InternalGrading.ofDecomposition 𝒜).koszulTwist 1 x * y) -
        Δ ((InternalGrading.ofDecomposition 𝒜).koszulTwist 1 x) * y - x * Δ y := rfl

variable {𝒜} in
/-- On a homogeneous left factor `x ∈ 𝒜 i`, the Tian--Todorov bracket evaluates as
`{x, y}_Δ = (-1)^i • Δ (x * y) - (-1)^i • (Δ x * y) - x * Δ y`. -/
theorem tianTodorovBracket_apply_of_mem {Δ : A →ₗ[R] A} {i : ℤ} {x : A} (hx : x ∈ 𝒜 i) (y : A) :
    tianTodorovBracket 𝒜 Δ x y =
      i.negOnePow • Δ (x * y) - i.negOnePow • (Δ x * y) - x * Δ y := by
  rw [tianTodorovBracket_apply, InternalGrading.koszulTwist_ofDecomposition_apply_of_mem 𝒜 hx 1,
    one_mul, smul_mul_assoc, map_smul, map_smul, smul_mul_assoc]
  simp only [negOnePow_smul_eq_negOnePowCast_smul (R := R), negOnePowCast_eq_intCast]

/-- An `R`-linear endomorphism `Δ : A →ₗ[R] A` is a **Batalin--Vilkovisky (BV) operator**
on `(A, 𝒜)` if `Δ` is homogeneous of degree `-1`, satisfies `Δ 1 = 0` and `Δ ∘ₗ Δ = 0`, and its
Tian--Todorov bracket satisfies the graded Poisson derivation law in the second argument. -/
def IsBVOperator (Δ : A →ₗ[R] A) : Prop :=
  (∀ i : ℤ, ∀ x ∈ 𝒜 i, Δ x ∈ 𝒜 (i - 1)) ∧
    (Δ 1 = 0 ∧ Δ ∘ₗ Δ = 0) ∧
    ∀ (i j : ℤ) (x : A), x ∈ 𝒜 i → ∀ (y : A), y ∈ 𝒜 j → ∀ z : A,
      tianTodorovBracket 𝒜 Δ x (y * z) =
        tianTodorovBracket 𝒜 Δ x y * z +
          ((i - 1) * j).negOnePow • (y * tianTodorovBracket 𝒜 Δ x z)

/-- Explicit definition of `IsBVOperator`. -/
theorem isBVOperator_def (Δ : A →ₗ[R] A) :
    IsBVOperator 𝒜 Δ =
      ((∀ i : ℤ, ∀ x ∈ 𝒜 i, Δ x ∈ 𝒜 (i - 1)) ∧
        (Δ 1 = 0 ∧ Δ ∘ₗ Δ = 0) ∧
        ∀ (i j : ℤ) (x : A), x ∈ 𝒜 i → ∀ (y : A), y ∈ 𝒜 j → ∀ z : A,
          tianTodorovBracket 𝒜 Δ x (y * z) =
            tianTodorovBracket 𝒜 Δ x y * z +
              ((i - 1) * j).negOnePow • (y * tianTodorovBracket 𝒜 Δ x z)) := rfl

/-- Characterization of `IsBVOperator` by degree `-1`, `Δ 1 = 0`, `Δ² = 0`, and the graded Poisson
law. -/
@[grind =]
theorem isBVOperator_iff {Δ : A →ₗ[R] A} :
    IsBVOperator 𝒜 Δ ↔
      (∀ i : ℤ, ∀ x ∈ 𝒜 i, Δ x ∈ 𝒜 (i - 1)) ∧
        (Δ 1 = 0 ∧ Δ ∘ₗ Δ = 0) ∧
        ∀ (i j : ℤ) (x : A), x ∈ 𝒜 i → ∀ (y : A), y ∈ 𝒜 j → ∀ z : A,
          tianTodorovBracket 𝒜 Δ x (y * z) =
            tianTodorovBracket 𝒜 Δ x y * z +
              ((i - 1) * j).negOnePow • (y * tianTodorovBracket 𝒜 Δ x z) := Iff.rfl

/-- A **differential Batalin--Vilkovisky (dBV) algebra** consists of a commutative differential
graded `R`-algebra `(𝒜, d)` equipped with a BV operator `Δ` anticommuting with `d`
(`d ∘ₗ Δ + Δ ∘ₗ d = 0`). -/
def IsDiffBVAlgebra (d Δ : A →ₗ[R] A) : Prop :=
  IsCommDGAlgebra 𝒜 d ∧ IsBVOperator 𝒜 Δ ∧ d ∘ₗ Δ + Δ ∘ₗ d = 0

/-- Explicit definition of `IsDiffBVAlgebra`. -/
theorem isDiffBVAlgebra_def (d Δ : A →ₗ[R] A) :
    IsDiffBVAlgebra 𝒜 d Δ =
      (IsCommDGAlgebra 𝒜 d ∧ IsBVOperator 𝒜 Δ ∧ d ∘ₗ Δ + Δ ∘ₗ d = 0) := rfl

/-- Characterization of `IsDiffBVAlgebra`. -/
@[grind =]
theorem isDiffBVAlgebra_iff {d Δ : A →ₗ[R] A} :
    IsDiffBVAlgebra 𝒜 d Δ ↔
      IsCommDGAlgebra 𝒜 d ∧ IsBVOperator 𝒜 Δ ∧ d ∘ₗ Δ + Δ ∘ₗ d = 0 := Iff.rfl

end Defs

section DDeltaDefs

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (𝒜 : ℤ → Submodule R A)

/-- The **degree-`4` `d Δ`-condition** `ker d ∩ Δ(𝒜 4) ⊆ d(Δ(𝒜 3))` governing unobstructed
second-order and higher-order Maurer--Cartan deformations in `𝒜 2`. -/
def HasDegreeFourDDelta (d Δ : A →ₗ[R] A) : Prop :=
  ∀ w ∈ 𝒜 4, d (Δ w) = 0 → ∃ u ∈ 𝒜 3, Δ w = d (Δ u)

/-- Explicit definition of `HasDegreeFourDDelta`. -/
theorem hasDegreeFourDDelta_def (d Δ : A →ₗ[R] A) :
    HasDegreeFourDDelta 𝒜 d Δ = (∀ w ∈ 𝒜 4, d (Δ w) = 0 → ∃ u ∈ 𝒜 3, Δ w = d (Δ u)) := rfl

/-- Characterization of `HasDegreeFourDDelta`. -/
@[grind =]
theorem hasDegreeFourDDelta_iff {d Δ : A →ₗ[R] A} :
    HasDegreeFourDDelta 𝒜 d Δ ↔ ∀ w ∈ 𝒜 4, d (Δ w) = 0 → ∃ u ∈ 𝒜 3, Δ w = d (Δ u) := Iff.rfl

end DDeltaDefs

section BTTDefs

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜]

/-- Over a commutative ring in which `2` is invertible, a **formal Bogomolov--Tian--Todorov
Maurer--Cartan deformation** extending `γ₁ : A` is a sequence `γ : ℕ → A` normalized by `γ 0 = 0`
and `γ 1 = γ₁` such that every `γ m` (`m ≥ 1`) lies in `𝒜 2`, is divergence-free (`Δ (γ m) = 0`),
and satisfies the all-order Maurer--Cartan recursion
`d (γ m) + ⅟2 • ∑ j ∈ Ico 1 m, {γ j, γ (m - j)}_Δ = 0`. -/
def IsFormalBTTDeformation [Invertible (2 : R)] (d Δ : A →ₗ[R] A) (γ₁ : A) (γ : ℕ → A) : Prop :=
  γ 0 = 0 ∧ γ 1 = γ₁ ∧ ∀ m : ℕ, 1 ≤ m →
    γ m ∈ 𝒜 2 ∧ Δ (γ m) = 0 ∧
      d (γ m) + ⅟(2 : R) • ∑ j ∈ Finset.Ico 1 m, tianTodorovBracket 𝒜 Δ (γ j) (γ (m - j)) = 0

/-- Explicit definition of `IsFormalBTTDeformation`. -/
theorem isFormalBTTDeformation_def [Invertible (2 : R)] (d Δ : A →ₗ[R] A) (γ₁ : A) (γ : ℕ → A) :
    IsFormalBTTDeformation 𝒜 d Δ γ₁ γ =
      (γ 0 = 0 ∧ γ 1 = γ₁ ∧ ∀ m : ℕ, 1 ≤ m →
        γ m ∈ 𝒜 2 ∧ Δ (γ m) = 0 ∧
          d (γ m) + ⅟(2 : R) •
            ∑ j ∈ Finset.Ico 1 m, tianTodorovBracket 𝒜 Δ (γ j) (γ (m - j)) = 0) := rfl

/-- Characterization of `IsFormalBTTDeformation`. -/
@[grind =]
theorem isFormalBTTDeformation_iff [Invertible (2 : R)] {d Δ : A →ₗ[R] A} {γ₁ : A} {γ : ℕ → A} :
    IsFormalBTTDeformation 𝒜 d Δ γ₁ γ ↔
      γ 0 = 0 ∧ γ 1 = γ₁ ∧ ∀ m : ℕ, 1 ≤ m →
        γ m ∈ 𝒜 2 ∧ Δ (γ m) = 0 ∧
          d (γ m) + ⅟(2 : R) •
            ∑ j ∈ Finset.Ico 1 m, tianTodorovBracket 𝒜 Δ (γ j) (γ (m - j)) = 0 := Iff.rfl

end BTTDefs

/-! ### 2. Tian--Todorov identities, derivations over the bracket, and graded Jacobi -/

private lemma units_smul_mul_assoc {B : Type*} [Ring B] (u : ℤˣ) (x y : B) :
    (u • x) * y = u • (x * y) := by rcases Int.units_eq_one_or u with h | h <;> simp [h]

private lemma mul_units_smul_comm {B : Type*} [Ring B] (u : ℤˣ) (x y : B) :
    x * (u • y) = u • (x * y) := by rcases Int.units_eq_one_or u with h | h <;> simp [h]

section Identities

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]

/-- Underlying degree-`(-1)` homogeneity of a Batalin--Vilkovisky operator. -/
theorem IsBVOperator.map_mem {Δ : A →ₗ[R] A} (hΔ : IsBVOperator 𝒜 Δ) {i : ℤ} {x : A}
    (hx : x ∈ 𝒜 i) : Δ x ∈ 𝒜 (i - 1) := hΔ.1 i x hx

/-- A Batalin--Vilkovisky operator annihilates `1`. -/
theorem IsBVOperator.map_one {Δ : A →ₗ[R] A} (hΔ : IsBVOperator 𝒜 Δ) : Δ 1 = 0 := hΔ.2.1.1

/-- Composition form `Δ ∘ₗ Δ = 0` of a Batalin--Vilkovisky operator. -/
theorem IsBVOperator.comp_self {Δ : A →ₗ[R] A} (hΔ : IsBVOperator 𝒜 Δ) : Δ ∘ₗ Δ = 0 := hΔ.2.1.2

/-- Pointwise square-zero identity `Δ (Δ x) = 0` of a Batalin--Vilkovisky operator. -/
theorem IsBVOperator.sq_zero {Δ : A →ₗ[R] A} (hΔ : IsBVOperator 𝒜 Δ) (x : A) : Δ (Δ x) = 0 := by
  simpa using LinearMap.congr_fun hΔ.comp_self x

/-- Graded Poisson derivation law for `{x, y * z}_Δ` when `x ∈ 𝒜 i` and `y ∈ 𝒜 j`. -/
theorem IsBVOperator.tianTodorovBracket_mul {Δ : A →ₗ[R] A} (hΔ : IsBVOperator 𝒜 Δ)
    {i j : ℤ} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (z : A) :
    tianTodorovBracket 𝒜 Δ x (y * z) =
      tianTodorovBracket 𝒜 Δ x y * z +
        ((i - 1) * j).negOnePow • (y * tianTodorovBracket 𝒜 Δ x z) :=
  hΔ.2.2 i j x hx y hy z

/-- Global graded Poisson derivation law for `{x, y * z}_Δ` with inhomogeneous `x : A`,
homogeneous `y ∈ 𝒜 j`, and arbitrary `z : A`. -/
theorem IsBVOperator.tianTodorovBracket_mul_of_mem_right {Δ : A →ₗ[R] A} (hΔ : IsBVOperator 𝒜 Δ)
    (x : A) {j : ℤ} {y : A} (hy : y ∈ 𝒜 j) (z : A) :
    tianTodorovBracket 𝒜 Δ x (y * z) =
      tianTodorovBracket 𝒜 Δ x y * z +
        (-j).negOnePow • (y *
          tianTodorovBracket 𝒜 Δ ((InternalGrading.ofDecomposition 𝒜).koszulTwist j x) z) := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, add_mul, mul_add, smul_add, hx₁, hx₂]
    abel
  | @homogeneous i x =>
    obtain ⟨x, hx⟩ := x
    rw [hΔ.tianTodorovBracket_mul hx hy z,
      InternalGrading.koszulTwist_ofDecomposition_apply_of_mem 𝒜 hx j,
      map_smul, LinearMap.smul_apply, mul_smul_comm,
      negOnePow_smul_eq_negOnePowCast_smul (R := R) (-j),
      negOnePow_smul_eq_negOnePowCast_smul (R := R) ((i - 1) * j),
      smul_smul, ← negOnePowCast_eq_intCast (R := R) (j * i),
      ← negOnePowCast_add, show -j + j * i = (i - 1) * j by ring]

/-- Every Batalin--Vilkovisky operator defines a graded derivation `{x, -}_Δ` of degree `i - 1`
for every homogeneous left argument `x ∈ 𝒜 i`. -/
theorem IsBVOperator.isGradedDerivation_tianTodorovBracket {Δ : A →ₗ[R] A}
    (hΔ : IsBVOperator 𝒜 Δ) {i : ℤ} {x : A} (hx : x ∈ 𝒜 i) :
    IsGradedDerivation 𝒜 (i - 1) (tianTodorovBracket 𝒜 Δ x) where
  map_mem {j y} hy := by
    rw [tianTodorovBracket_apply_of_mem hx, Units.smul_def, Units.smul_def]
    have h1 : Δ (x * y) ∈ 𝒜 (j + (i - 1)) := by
      simpa only [show i + j - 1 = j + (i - 1) by ring] using
        hΔ.map_mem (SetLike.mul_mem_graded hx hy)
    have h2 : Δ x * y ∈ 𝒜 (j + (i - 1)) := by
      simpa only [show i - 1 + j = j + (i - 1) by ring] using
        SetLike.mul_mem_graded (hΔ.map_mem hx) hy
    have h3 : x * Δ y ∈ 𝒜 (j + (i - 1)) := by
      simpa only [show i + (j - 1) = j + (i - 1) by ring] using
        SetLike.mul_mem_graded hx (hΔ.map_mem hy)
    exact sub_mem (sub_mem (zsmul_mem h1 _) (zsmul_mem h2 _)) h3
  leibniz {_ _} hy z := hΔ.tianTodorovBracket_mul hx hy z

/-- **Homogeneous bidegree of the Tian--Todorov bracket**: if `x ∈ 𝒜 i` and `y ∈ 𝒜 j`, then
`{x, y}_Δ ∈ 𝒜 (i + j - 1)`. -/
theorem IsBVOperator.tianTodorovBracket_mem {Δ : A →ₗ[R] A} (hΔ : IsBVOperator 𝒜 Δ)
    {i j : ℤ} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    tianTodorovBracket 𝒜 Δ x y ∈ 𝒜 (i + j - 1) := by
  simpa only [show j + (i - 1) = i + j - 1 by ring] using
    (hΔ.isGradedDerivation_tianTodorovBracket hx).map_mem hy

/-- If `Δ` is a graded derivation of degree `-1`, its Tian--Todorov bracket vanishes identically on
all elements `x, y : A`. -/
theorem tianTodorovBracket_eq_zero_of_isGradedDerivation {Δ : A →ₗ[R] A}
    (hΔ : IsGradedDerivation 𝒜 (-1) Δ) (x y : A) :
    tianTodorovBracket 𝒜 Δ x y = 0 := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => rw [map_add, LinearMap.add_apply, hx₁, hx₂, add_zero]
  | @homogeneous i x =>
    obtain ⟨x, hx⟩ := x
    rw [tianTodorovBracket_apply_of_mem hx, hΔ.leibniz hx y, smul_add, smul_smul,
      show (-1 : ℤ) * i = -i by ring, Int.negOnePow_neg, Int.units_mul_self, one_smul]
    abel

/-- On degree-`2` homogeneous elements `α ∈ 𝒜 2` and arbitrary `y : A`, `{α, y}_Δ` simplifies to
`Δ (α * y) - Δ α * y - α * Δ y`. -/
theorem tianTodorovBracket_apply_of_mem_two {Δ : A →ₗ[R] A} {α : A} (hα : α ∈ 𝒜 2) (y : A) :
    tianTodorovBracket 𝒜 Δ α y = Δ (α * y) - Δ α * y - α * Δ y := by
  rw [tianTodorovBracket_apply_of_mem hα, show (2 : ℤ).negOnePow = 1 by decide, one_smul, one_smul]

/-- **Tian--Todorov formula on divergence-free degree-`2` classes**: if `α ∈ 𝒜 2` and
`Δ α = 0 = Δ β`, then `{α, β}_Δ = Δ (α * β)`. -/
theorem tianTodorovBracket_eq_map_mul_of_mem_two {Δ : A →ₗ[R] A} {α β : A}
    (hα : α ∈ 𝒜 2) (hΔα : Δ α = 0) (hΔβ : Δ β = 0) :
    tianTodorovBracket 𝒜 Δ α β = Δ (α * β) := by
  rw [tianTodorovBracket_apply_of_mem_two hα, hΔα, hΔβ, zero_mul, mul_zero, sub_zero, sub_zero]

/-- **Derivation of `Δ` over the Tian--Todorov bracket**: for `x ∈ 𝒜 i` and `y : A`,
`Δ {x, y}_Δ = {Δ x, y}_Δ + (-1)^(i - 1) • {x, Δ y}_Δ`. -/
theorem IsBVOperator.map_tianTodorovBracket {Δ : A →ₗ[R] A} (hΔ : IsBVOperator 𝒜 Δ)
    {i : ℤ} {x : A} (hx : x ∈ 𝒜 i) (y : A) :
    Δ (tianTodorovBracket 𝒜 Δ x y) =
      tianTodorovBracket 𝒜 Δ (Δ x) y + (i - 1).negOnePow • tianTodorovBracket 𝒜 Δ x (Δ y) := by
  have hlhs : Δ (tianTodorovBracket 𝒜 Δ x y) =
      -(i.negOnePow • Δ (Δ x * y)) - Δ (x * Δ y) := by
    rw [tianTodorovBracket_apply_of_mem hx, map_sub, map_sub,
      LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, hΔ.sq_zero, smul_zero, zero_sub]
  have hrhs1 : tianTodorovBracket 𝒜 Δ (Δ x) y =
      -(i.negOnePow • Δ (Δ x * y)) - Δ x * Δ y := by
    have hs1 : (i - 1).negOnePow = -i.negOnePow := by
      rw [sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_one, mul_neg_one]
    rw [tianTodorovBracket_apply_of_mem (hΔ.map_mem hx), hΔ.sq_zero, zero_mul, smul_zero,
      sub_zero, hs1, Units.neg_smul]
  have hrhs2 : (i - 1).negOnePow • tianTodorovBracket 𝒜 Δ x (Δ y) =
      -Δ (x * Δ y) + Δ x * Δ y := by
    have hs2 : (i - 1).negOnePow * i.negOnePow = -1 := by
      rw [sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_one, mul_neg_one,
        neg_mul, Int.units_mul_self]
    rw [tianTodorovBracket_apply_of_mem hx (Δ y), hΔ.sq_zero, mul_zero, sub_zero, smul_sub,
      smul_smul, smul_smul, hs2, Units.neg_smul, Units.neg_smul, one_smul, one_smul, sub_neg_eq_add]
  rw [hlhs, hrhs1, hrhs2]
  abel

/-- On divergence-free degree-`2` classes `α, β`, the Tian--Todorov bracket `{α, β}_Δ` is again
divergence-free (`Δ {α, β}_Δ = 0`). -/
theorem IsBVOperator.map_tianTodorovBracket_eq_zero_of_mem_two {Δ : A →ₗ[R] A}
    (hΔ : IsBVOperator 𝒜 Δ) {α β : A} (hα : α ∈ 𝒜 2) (hΔα : Δ α = 0) (hΔβ : Δ β = 0) :
    Δ (tianTodorovBracket 𝒜 Δ α β) = 0 := by
  rw [tianTodorovBracket_eq_map_mul_of_mem_two hα hΔα hΔβ, hΔ.sq_zero]

/-- **Shifted graded Jacobi identity (Leibniz form)** for a Batalin--Vilkovisky operator: for
`x ∈ 𝒜 i`, `y ∈ 𝒜 j`, and arbitrary `z : A`,
`{x, {y, z}_Δ}_Δ = {{x, y}_Δ, z}_Δ + (-1)^((i - 1) * (j - 1)) • {y, {x, z}_Δ}_Δ`. -/
theorem IsBVOperator.tianTodorovBracket_jacobi {Δ : A →ₗ[R] A} (hΔ : IsBVOperator 𝒜 Δ)
    {i j : ℤ} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (z : A) :
    tianTodorovBracket 𝒜 Δ x (tianTodorovBracket 𝒜 Δ y z) =
      tianTodorovBracket 𝒜 Δ (tianTodorovBracket 𝒜 Δ x y) z +
        ((i - 1) * (j - 1)).negOnePow • tianTodorovBracket 𝒜 Δ y (tianTodorovBracket 𝒜 Δ x z) := by
  have hswap : ∀ u : A, tianTodorovBracket 𝒜 Δ x (Δ u) =
      (i - 1).negOnePow • Δ (tianTodorovBracket 𝒜 Δ x u) -
        (i - 1).negOnePow • tianTodorovBracket 𝒜 Δ (Δ x) u := fun u ↦ by
    have hm := congrArg ((i - 1).negOnePow • ·) (hΔ.map_tianTodorovBracket hx u)
    rw [smul_add, negOnePow_smul_negOnePow_smul] at hm
    exact eq_sub_of_add_eq' hm.symm
  have hlhs : tianTodorovBracket 𝒜 Δ x (tianTodorovBracket 𝒜 Δ y z) =
      j.negOnePow • tianTodorovBracket 𝒜 Δ x (Δ (y * z)) -
        j.negOnePow • (tianTodorovBracket 𝒜 Δ x (Δ y) * z +
          ((i - 1) * (j - 1)).negOnePow • (Δ y * tianTodorovBracket 𝒜 Δ x z)) -
        (tianTodorovBracket 𝒜 Δ x y * Δ z +
          ((i - 1) * j).negOnePow • (y * tianTodorovBracket 𝒜 Δ x (Δ z))) := by
    rw [tianTodorovBracket_apply_of_mem hy z, map_sub, map_sub,
      LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
      hΔ.tianTodorovBracket_mul hx (hΔ.map_mem hy) z, hΔ.tianTodorovBracket_mul hx hy (Δ z)]
  rw [hlhs, hswap (y * z), hswap y, hswap z, hΔ.tianTodorovBracket_mul hx hy z,
    hΔ.tianTodorovBracket_mul (hΔ.map_mem hx) hy z, map_add, LinearMap.map_smul_of_tower,
    tianTodorovBracket_apply_of_mem (hΔ.tianTodorovBracket_mem hx hy) z,
    tianTodorovBracket_apply_of_mem hy (tianTodorovBracket 𝒜 Δ x z)]
  set e₁ : ℤ := (i - 1) * j
  set e₂ : ℤ := (i - 1) * (j - 1)
  set e₃ : ℤ := (i - 1 - 1) * j
  simp only [sub_mul, mul_sub, units_smul_mul_assoc, mul_units_smul_comm, smul_add, smul_sub,
    smul_smul, ← Int.negOnePow_add]
  have hs1 : (j + (i - 1)).negOnePow = (i + j - 1).negOnePow := by congr 1; ring
  have hs2 : (j + (i - 1 + e₁)).negOnePow = (e₂ + j).negOnePow :=
    (Int.negOnePow_eq_iff _ _).mpr ⟨i - 1, by dsimp [e₁, e₂]; ring⟩
  have hs3 : (j + e₂).negOnePow = (e₂ + j).negOnePow := add_comm j e₂ ▸ rfl
  have hs4 : (e₁ + (i - 1)).negOnePow = e₂.negOnePow :=
    (Int.negOnePow_eq_iff _ _).mpr ⟨i - 1, by dsimp [e₁, e₂]; ring⟩
  have hs5 : (j + (i - 1 + e₃)).negOnePow = (e₁ + (i - 1)).negOnePow :=
    (Int.negOnePow_eq_iff _ _).mpr ⟨0, by dsimp [e₁, e₃]; ring⟩
  rw [hs1, hs2, hs3, hs5, hs4]
  abel

section GradedCommutativeIdentities

variable [IsGradedCommutative 𝒜]

/-- **Shifted Koszul skew-symmetry of the Tian--Todorov bracket**: for `x ∈ 𝒜 i` and `y ∈ 𝒜 j`,
`{x, y}_Δ = -((-1)^((i - 1) * (j - 1)) • {y, x}_Δ)`. -/
theorem IsBVOperator.tianTodorovBracket_skew {Δ : A →ₗ[R] A} (hΔ : IsBVOperator 𝒜 Δ)
    {i j : ℤ} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    tianTodorovBracket 𝒜 Δ x y =
      -(((i - 1) * (j - 1)).negOnePow • tianTodorovBracket 𝒜 Δ y x) := by
  have hlhs : tianTodorovBracket 𝒜 Δ x y =
      -(((i - 1) * (j - 1)).negOnePow • j.negOnePow • Δ (y * x)) +
        ((i - 1) * (j - 1)).negOnePow • (y * Δ x) +
        ((i - 1) * (j - 1)).negOnePow • j.negOnePow • (Δ y * x) := by
    rw [tianTodorovBracket_apply_of_mem hx,
      IsGradedCommutative.mul_comm_koszul hx hy,
      IsGradedCommutative.mul_comm_koszul (hΔ.map_mem hx) hy,
      IsGradedCommutative.mul_comm_koszul hx (hΔ.map_mem hy),
      LinearMap.map_smul_of_tower, smul_smul, smul_smul]
    have hs1 : i.negOnePow * (i * j).negOnePow =
        -(((i - 1) * (j - 1)).negOnePow * j.negOnePow) := by
      rw [← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_neg_of_odd_sub]
      exact ⟨i - 1, by ring⟩
    have hs2 : i.negOnePow * ((i - 1) * j).negOnePow = -((i - 1) * (j - 1)).negOnePow := by
      rw [← Int.negOnePow_add, Int.negOnePow_eq_neg_of_odd_sub]
      exact ⟨i - 1, by ring⟩
    have hs3 : (i * (j - 1)).negOnePow = -(((i - 1) * (j - 1)).negOnePow * j.negOnePow) := by
      rw [← Int.negOnePow_add, Int.negOnePow_eq_neg_of_odd_sub]
      exact ⟨-1, by ring⟩
    rw [hs1, hs2, hs3, Units.neg_smul, Units.neg_smul, Units.neg_smul, smul_smul, smul_smul]
    abel
  have hrhs : -(((i - 1) * (j - 1)).negOnePow • tianTodorovBracket 𝒜 Δ y x) =
      -(((i - 1) * (j - 1)).negOnePow • (j.negOnePow • Δ (y * x))) +
        ((i - 1) * (j - 1)).negOnePow • (j.negOnePow • (Δ y * x)) +
        ((i - 1) * (j - 1)).negOnePow • (y * Δ x) := by
    rw [tianTodorovBracket_apply_of_mem hy, smul_sub, smul_sub]
    abel
  rw [hlhs, hrhs, smul_smul, smul_smul]
  abel

/-- **Symmetry of the Tian--Todorov bracket on `𝒜 2`**: for `α, β ∈ 𝒜 2`, `{α, β}_Δ = {β, α}_Δ`. -/
theorem tianTodorovBracket_comm_of_mem_two {Δ : A →ₗ[R] A} (hΔ : IsBVOperator 𝒜 Δ)
    {α β : A} (hα : α ∈ 𝒜 2) (hβ : β ∈ 𝒜 2) :
    tianTodorovBracket 𝒜 Δ α β = tianTodorovBracket 𝒜 Δ β α := by
  rw [hΔ.tianTodorovBracket_skew hα hβ]
  have h1 : ((2 - 1 : ℤ) * (2 - 1)).negOnePow = -1 := by decide
  rw [h1, Units.neg_smul, one_smul, neg_neg]

/-- **Cyclic Jacobi identity on `𝒜 2`**: for any `α, β, γ ∈ 𝒜 2`,
`{{α, β}_Δ, γ}_Δ + {{β, γ}_Δ, α}_Δ + {{γ, α}_Δ, β}_Δ = 0`. -/
theorem IsBVOperator.cyclic_jacobi_of_mem_two {Δ : A →ₗ[R] A} (hΔ : IsBVOperator 𝒜 Δ)
    {α β γ : A} (hα : α ∈ 𝒜 2) (hβ : β ∈ 𝒜 2) (hγ : γ ∈ 𝒜 2) :
    tianTodorovBracket 𝒜 Δ (tianTodorovBracket 𝒜 Δ α β) γ +
      tianTodorovBracket 𝒜 Δ (tianTodorovBracket 𝒜 Δ β γ) α +
      tianTodorovBracket 𝒜 Δ (tianTodorovBracket 𝒜 Δ γ α) β = 0 := by
  have hjac := hΔ.tianTodorovBracket_jacobi hα hβ γ
  have h1 : ((2 - 1 : ℤ) * (2 - 1)).negOnePow = -1 := by decide
  have hbc : tianTodorovBracket 𝒜 Δ β γ ∈ 𝒜 3 := by
    simpa using hΔ.tianTodorovBracket_mem hβ hγ
  have hca : tianTodorovBracket 𝒜 Δ γ α ∈ 𝒜 3 := by
    simpa using hΔ.tianTodorovBracket_mem hγ hα
  have hskew1 : tianTodorovBracket 𝒜 Δ α (tianTodorovBracket 𝒜 Δ β γ) =
      -tianTodorovBracket 𝒜 Δ (tianTodorovBracket 𝒜 Δ β γ) α := by
    rw [hΔ.tianTodorovBracket_skew hα hbc]
    have hs : ((2 - 1 : ℤ) * (3 - 1)).negOnePow = 1 := by decide
    rw [hs, one_smul]
  have hskew2 : tianTodorovBracket 𝒜 Δ β (tianTodorovBracket 𝒜 Δ α γ) =
      -tianTodorovBracket 𝒜 Δ (tianTodorovBracket 𝒜 Δ γ α) β := by
    rw [tianTodorovBracket_comm_of_mem_two hΔ hα hγ, hΔ.tianTodorovBracket_skew hβ hca]
    have hs : ((2 - 1 : ℤ) * (3 - 1)).negOnePow = 1 := by decide
    rw [hs, one_smul]
  rw [h1, Units.neg_smul, one_smul, hskew1, hskew2, neg_neg] at hjac
  calc
    tianTodorovBracket 𝒜 Δ (tianTodorovBracket 𝒜 Δ α β) γ +
        tianTodorovBracket 𝒜 Δ (tianTodorovBracket 𝒜 Δ β γ) α +
        tianTodorovBracket 𝒜 Δ (tianTodorovBracket 𝒜 Δ γ α) β
      = (tianTodorovBracket 𝒜 Δ (tianTodorovBracket 𝒜 Δ α β) γ +
          tianTodorovBracket 𝒜 Δ (tianTodorovBracket 𝒜 Δ γ α) β) +
          tianTodorovBracket 𝒜 Δ (tianTodorovBracket 𝒜 Δ β γ) α := by abel
    _ = -tianTodorovBracket 𝒜 Δ (tianTodorovBracket 𝒜 Δ β γ) α +
          tianTodorovBracket 𝒜 Δ (tianTodorovBracket 𝒜 Δ β γ) α := by rw [← hjac]
    _ = 0 := neg_add_cancel _

end GradedCommutativeIdentities

/-- Underlying `IsCommDGAlgebra` of a differential Batalin--Vilkovisky algebra. -/
theorem IsDiffBVAlgebra.isCommDGAlgebra {d Δ : A →ₗ[R] A} (h : IsDiffBVAlgebra 𝒜 d Δ) :
    IsCommDGAlgebra 𝒜 d := h.1

/-- Underlying `IsDGAlgebra` of a differential Batalin--Vilkovisky algebra. -/
theorem IsDiffBVAlgebra.isDGAlgebra {d Δ : A →ₗ[R] A} (h : IsDiffBVAlgebra 𝒜 d Δ) :
    IsDGAlgebra 𝒜 d := h.1.isDGAlgebra

/-- Underlying `IsBVOperator` of a differential Batalin--Vilkovisky algebra. -/
theorem IsDiffBVAlgebra.isBVOperator {d Δ : A →ₗ[R] A} (h : IsDiffBVAlgebra 𝒜 d Δ) :
    IsBVOperator 𝒜 Δ := h.2.1

/-- Pointwise anticommutation `d (Δ x) = -Δ (d x)` in a differential BV algebra. -/
theorem IsDiffBVAlgebra.map_d_map_bv {d Δ : A →ₗ[R] A} (h : IsDiffBVAlgebra 𝒜 d Δ) (x : A) :
    d (Δ x) = -Δ (d x) := by
  have h0 := LinearMap.congr_fun h.2.2 x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- **Derivation of `d` over the Tian--Todorov bracket**: in a differential BV algebra,
`d {x, y}_Δ = {d x, y}_Δ + (-1)^(i - 1) • {x, d y}_Δ` for all `x ∈ 𝒜 i` and `y : A`. -/
theorem IsDiffBVAlgebra.map_d_tianTodorovBracket {d Δ : A →ₗ[R] A} (h : IsDiffBVAlgebra 𝒜 d Δ)
    {i : ℤ} {x : A} (hx : x ∈ 𝒜 i) (y : A) :
    d (tianTodorovBracket 𝒜 Δ x y) =
      tianTodorovBracket 𝒜 Δ (d x) y + (i - 1).negOnePow • tianTodorovBracket 𝒜 Δ x (d y) := by
  have hA := h.isDGAlgebra
  have hΔ := h.isBVOperator
  have hlhs : d (tianTodorovBracket 𝒜 Δ x y) =
      i.negOnePow • (-Δ (d x * y + i.negOnePow • (x * d y))) -
        i.negOnePow • (-Δ (d x) * y + (i - 1).negOnePow • (Δ x * d y)) -
        (d x * Δ y + i.negOnePow • (x * -Δ (d y))) := by
    rw [tianTodorovBracket_apply_of_mem hx, map_sub, map_sub,
      LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
      h.map_d_map_bv (x * y), hA.leibniz hx y, hA.leibniz (hΔ.map_mem hx) y,
      hA.leibniz hx (Δ y), h.map_d_map_bv x, h.map_d_map_bv y]
  rw [hlhs, tianTodorovBracket_apply_of_mem (hA.map_mem hx),
    tianTodorovBracket_apply_of_mem hx (d y), map_add, LinearMap.map_smul_of_tower]
  simp only [smul_neg, smul_add, smul_sub, neg_mul, mul_neg, smul_smul]
  have hs1 : (i + 1).negOnePow = -i.negOnePow := by
    rw [Int.negOnePow_add, Int.negOnePow_one, mul_neg_one]
  have hs2 : (i - 1).negOnePow = -i.negOnePow := by
    rw [sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_one, mul_neg_one]
  have hs3 : i.negOnePow * i.negOnePow = 1 := Int.units_mul_self _
  have hs4 : i.negOnePow * (i - 1).negOnePow = -1 := by
    rw [hs2, mul_neg, Int.units_mul_self]
  have hs5 : (i - 1).negOnePow * i.negOnePow = -1 := by
    rw [hs2, neg_mul, Int.units_mul_self]
  rw [hs1, hs3, hs4, hs5, hs2]
  simp only [one_smul, Units.neg_smul]
  abel

end Identities

end TauCeti
