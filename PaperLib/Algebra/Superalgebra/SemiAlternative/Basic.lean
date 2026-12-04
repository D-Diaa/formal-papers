module

public import PaperLib.Algebra.Superalgebra.SemiAlternative.Operators
public import PaperLib.Algebra.NonAssoc.LeftSymmetric

/-!
# Semi-Alternative, Assosymmetric, Perm, and Lie-Admissible Superalgebras

Variety predicates, Lie-admissible superalgebra bridges, the structural inclusion chain, and
characteristic-sharp characterization theorems for non-associative superalgebras `(M, ℳ, mul)`
over an arbitrary commutative ring `R`:

1. Core variety predicates: `IsAssociativeSuper`, `IsSuperCommutativeMul`,
   `IsSemiAlternativeSuper`, `IsAssosymmetricSuper`, `IsPermSuper`, and `IsLieAdmissibleSuper`,
   together with reductions to `LinearMap.IsAssociative`, `LinearMap.IsLieAdmissible`, and
   `Superalgebra.IsSuperCommutative`, and the Lie superalgebra constructions
   `IsLieAdmissibleSuper.toLieSuperalgebra` and `IsLieAdmissibleSuper.toNormLieSuperalgebra`.
2. Characteristic-free inclusion chain:
   `IsAssociativeSuper ∧ IsSuperCommutativeMul → IsPermSuper → IsAssociativeSuper →
   IsAssosymmetricSuper → IsSemiAlternativeSuper`, together with `IsAssosymmetricSuper →
   IsLieAdmissibleSuper`.
3. General expansion `superJacobiatorHom_unnormSuperComm` of the graded Jacobiator into six
   Koszul-signed associators, and the sharp `[Invertible (3 : R)]` characterizations:
   - `isAssociativeSuper_of_isSemiAlternativeSuper_of_isSuperCommutativeMul`
   - `isAssosymmetricSuper_iff_isSemiAlternativeSuper_and_isLieAdmissibleSuper`

## Main declarations

- `Superalgebra.unnormSuperComm_purelyEvenGrading`: `unnormSuperComm` agrees with
  `LinearMap.commBracket` on `purelyEvenGrading`.
- `Superalgebra.IsAssociativeSuper`, `Superalgebra.IsSuperCommutativeMul`,
  `Superalgebra.IsSemiAlternativeSuper`, `Superalgebra.IsAssosymmetricSuper`,
  `Superalgebra.IsPermSuper`, `Superalgebra.IsLieAdmissibleSuper`,
  `Superalgebra.IsLieAdmissibleSuper.toLieSuperalgebra`,
  `Superalgebra.IsLieAdmissibleSuper.toNormLieSuperalgebra`: superalgebra variety predicates and
  Lie bridges.
- `Superalgebra.IsPermSuper.of_isAssociativeSuper_of_isSuperCommutativeMul`,
  `Superalgebra.IsPermSuper.isAssociativeSuper`,
  `Superalgebra.IsAssociativeSuper.isAssosymmetricSuper`,
  `Superalgebra.IsAssosymmetricSuper.isSemiAlternativeSuper`,
  `Superalgebra.IsAssosymmetricSuper.isLieAdmissibleSuper`: characteristic-free inclusions.
- `Superalgebra.superJacobiatorHom_unnormSuperComm`,
  `Superalgebra.isAssociativeSuper_of_isSemiAlternativeSuper_of_isSuperCommutativeMul`,
  `Superalgebra.isAssosymmetricSuper_iff_isSemiAlternativeSuper_and_isLieAdmissibleSuper`,
  `Superalgebra.isAssosymmetricSuper_iff_isSemiAlternativeSuper_and_superComm_jacobi`:
  six-associator expansion and `[Invertible (3 : R)]` characterizations.
-/

@[expose] public section

namespace Superalgebra

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_linearMap_apply {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommGroup N] [Module R N] (u : ℤˣ) (f : M →ₗ[R] N) (x : M) :
    (u • f) x = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_nat_cancel {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} [Invertible (n : R)] {x : M} (h : (n : R) • x = 0) : x = 0 := by
  calc
    x = (1 : R) • x := (one_smul R x).symm
    _ = (⅟(n : R) * (n : R)) • x := by rw [invOf_mul_self]
    _ = ⅟(n : R) • ((n : R) • x) := mul_smul _ _ _
    _ = 0 := by rw [h, smul_zero]

section PurelyEvenBracket
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- On a purely even superspace, `unnormSuperComm` agrees with `LinearMap.commBracket`. -/
theorem unnormSuperComm_purelyEvenGrading (mul : M →ₗ[R] M →ₗ[R] M) :
    unnormSuperComm (purelyEvenGrading R M) mul = LinearMap.commBracket mul :=
  bilinearMap_ext_of_mem (purelyEvenGrading R M) fun i j x hx y hy ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [unnormSuperComm_apply_of_mem _ mul hx hy, LinearMap.commBracket_apply,
        koszulSign_zero_left, one_smul]
    · rw [(mem_purelyEvenGrading_one_iff R M).mp hy]; simp
    · rw [(mem_purelyEvenGrading_one_iff R M).mp hx]; simp
    · rw [(mem_purelyEvenGrading_one_iff R M).mp hx]; simp

end PurelyEvenBracket

/-! ### 2. Core superalgebra variety predicates and Lie-admissibility bridge -/

section VarietyPredicates
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M)

/-- An even bilinear multiplication `mul` on `(M, ℳ)` is *associative* if
`(x · y) · z = x · (y · z)` for all `x, y, z : M`. -/
def IsAssociativeSuper (mul : M →ₗ[R] M →ₗ[R] M) : Prop :=
  IsHomogeneousBilinearMap ℳ 0 mul ∧ LinearMap.IsAssociative mul

theorem isAssociativeSuper_def (mul : M →ₗ[R] M →ₗ[R] M) :
    IsAssociativeSuper ℳ mul =
      (IsHomogeneousBilinearMap ℳ 0 mul ∧ LinearMap.IsAssociative mul) := rfl

@[simp, grind =] theorem isAssociativeSuper_iff {mul : M →ₗ[R] M →ₗ[R] M} :
    IsAssociativeSuper ℳ mul ↔
      IsHomogeneousBilinearMap ℳ 0 mul ∧ ∀ x y z : M, mul (mul x y) z = mul x (mul y z) := Iff.rfl

/-- Associativity of a superalgebra multiplication in terms of vanishing of `mulAssociator`. -/
theorem isAssociativeSuper_iff_mulAssociator_eq_zero {mul : M →ₗ[R] M →ₗ[R] M} :
    IsAssociativeSuper ℳ mul ↔
      IsHomogeneousBilinearMap ℳ 0 mul ∧ ∀ x y z : M, LinearMap.mulAssociator mul x y z = 0 := by
  rw [isAssociativeSuper_def, LinearMap.isAssociative_iff_mulAssociator_eq_zero]

/-- On the purely even grading, `IsAssociativeSuper` reduces to `LinearMap.IsAssociative`. -/
theorem isAssociativeSuper_purelyEvenGrading_iff (mul : M →ₗ[R] M →ₗ[R] M) :
    IsAssociativeSuper (purelyEvenGrading R M) mul ↔ LinearMap.IsAssociative mul :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨isHomogeneousBilinearMap_zero_purelyEvenGrading mul, h⟩⟩

/-- An even bilinear multiplication `mul` on `(M, ℳ)` is *supercommutative* if it is
super-symmetric on homogeneous elements. -/
def IsSuperCommutativeMul (mul : M →ₗ[R] M →ₗ[R] M) : Prop :=
  IsHomogeneousBilinearMap ℳ 0 mul ∧ IsSuperSymmBilin ℳ mul

theorem isSuperCommutativeMul_def (mul : M →ₗ[R] M →ₗ[R] M) :
    IsSuperCommutativeMul ℳ mul =
      (IsHomogeneousBilinearMap ℳ 0 mul ∧ IsSuperSymmBilin ℳ mul) := rfl

@[simp, grind =] theorem isSuperCommutativeMul_iff {mul : M →ₗ[R] M →ₗ[R] M} :
    IsSuperCommutativeMul ℳ mul ↔
      IsHomogeneousBilinearMap ℳ 0 mul ∧
        ∀ (i j : ZMod 2) (x y : M), x ∈ ℳ i → y ∈ ℳ j → mul x y = koszulSign i j • mul y x := by
  rw [isSuperCommutativeMul_def, isSuperSymmBilin_iff]

/-- On a graded associative `R`-algebra, `IsSuperCommutativeMul 𝒜 (LinearMap.mul R A)` coincides
with `Superalgebra.IsSuperCommutative 𝒜`. -/
theorem isSuperCommutativeMul_iff_isSuperCommutative {A : Type*} [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMul 𝒜] :
    IsSuperCommutativeMul 𝒜 (LinearMap.mul R A) ↔ IsSuperCommutative 𝒜 := by
  rw [isSuperCommutativeMul_iff, isSuperCommutative_iff]
  refine ⟨fun h i j a b ha hb ↦ h.2 i j a b ha hb, fun h ↦ ⟨fun i j a b ha hb ↦ ?_, h⟩⟩
  rw [add_zero]; exact SetLike.mul_mem_graded ha hb

/-- An even bilinear multiplication `mul` on `(M, ℳ)` is *semi-alternative* if for all homogeneous
`x ∈ ℳ i`, `y ∈ ℳ j`, `z ∈ ℳ k`,
`mulAssociator mul x y z = koszulSign i (j + k) • mulAssociator mul y z x`. -/
def IsSemiAlternativeSuper (mul : M →ₗ[R] M →ₗ[R] M) : Prop :=
  IsHomogeneousBilinearMap ℳ 0 mul ∧
    ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : M⦄, x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
      LinearMap.mulAssociator mul x y z =
        koszulSign i (j + k) • LinearMap.mulAssociator mul y z x

theorem isSemiAlternativeSuper_def (mul : M →ₗ[R] M →ₗ[R] M) :
    IsSemiAlternativeSuper ℳ mul =
      (IsHomogeneousBilinearMap ℳ 0 mul ∧
        ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : M⦄, x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
          LinearMap.mulAssociator mul x y z =
            koszulSign i (j + k) • LinearMap.mulAssociator mul y z x) := rfl

@[simp, grind =] theorem isSemiAlternativeSuper_iff {mul : M →ₗ[R] M →ₗ[R] M} :
    IsSemiAlternativeSuper ℳ mul ↔
      IsHomogeneousBilinearMap ℳ 0 mul ∧
        ∀ (i j k : ZMod 2) (x y z : M), x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
          LinearMap.mulAssociator mul x y z =
            koszulSign i (j + k) • LinearMap.mulAssociator mul y z x :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ _ _ hx hy hz ↦ h2 hx hy hz⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ _ _ hx hy hz ↦ h2 _ _ _ _ _ _ hx hy hz⟩⟩

/-- An even bilinear multiplication `mul` on `(M, ℳ)` is *assosymmetric* if for all homogeneous
`x ∈ ℳ i`, `y ∈ ℳ j`, `z ∈ ℳ k`,
`(x, y, z) = (-1)^(ij) (y, x, z)` and `(x, y, z) = (-1)^(jk) (x, z, y)`. -/
def IsAssosymmetricSuper (mul : M →ₗ[R] M →ₗ[R] M) : Prop :=
  IsHomogeneousBilinearMap ℳ 0 mul ∧
    ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : M⦄, x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
      LinearMap.mulAssociator mul x y z =
          koszulSign i j • LinearMap.mulAssociator mul y x z ∧
        LinearMap.mulAssociator mul x y z =
          koszulSign j k • LinearMap.mulAssociator mul x z y

theorem isAssosymmetricSuper_def (mul : M →ₗ[R] M →ₗ[R] M) :
    IsAssosymmetricSuper ℳ mul =
      (IsHomogeneousBilinearMap ℳ 0 mul ∧
        ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : M⦄, x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
          LinearMap.mulAssociator mul x y z =
              koszulSign i j • LinearMap.mulAssociator mul y x z ∧
            LinearMap.mulAssociator mul x y z =
              koszulSign j k • LinearMap.mulAssociator mul x z y) := rfl

@[simp, grind =] theorem isAssosymmetricSuper_iff {mul : M →ₗ[R] M →ₗ[R] M} :
    IsAssosymmetricSuper ℳ mul ↔
      IsHomogeneousBilinearMap ℳ 0 mul ∧
        ∀ (i j k : ZMod 2) (x y z : M), x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
          LinearMap.mulAssociator mul x y z =
              koszulSign i j • LinearMap.mulAssociator mul y x z ∧
            LinearMap.mulAssociator mul x y z =
              koszulSign j k • LinearMap.mulAssociator mul x z y :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ _ _ hx hy hz ↦ h2 hx hy hz⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ _ _ hx hy hz ↦ h2 _ _ _ _ _ _ hx hy hz⟩⟩

/-- An even associative bilinear multiplication `mul` on `(M, ℳ)` is a *perm superalgebra* if
`(x · y) · z = koszulSign i j • (y · x) · z` for all homogeneous `x ∈ ℳ i`, `y ∈ ℳ j`, and
`z : M`. -/
def IsPermSuper (mul : M →ₗ[R] M →ₗ[R] M) : Prop :=
  IsAssociativeSuper ℳ mul ∧
    ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄ (z : M), x ∈ ℳ i → y ∈ ℳ j →
      mul (mul x y) z = koszulSign i j • mul (mul y x) z

theorem isPermSuper_def (mul : M →ₗ[R] M →ₗ[R] M) :
    IsPermSuper ℳ mul =
      (IsAssociativeSuper ℳ mul ∧
        ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄ (z : M), x ∈ ℳ i → y ∈ ℳ j →
          mul (mul x y) z = koszulSign i j • mul (mul y x) z) := rfl

@[simp, grind =] theorem isPermSuper_iff {mul : M →ₗ[R] M →ₗ[R] M} :
    IsPermSuper ℳ mul ↔
      IsAssociativeSuper ℳ mul ∧
        ∀ (i j : ZMod 2) (x y z : M), x ∈ ℳ i → y ∈ ℳ j →
          mul (mul x y) z = koszulSign i j • mul (mul y x) z :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ z hx hy ↦ h2 z hx hy⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ z hx hy ↦ h2 _ _ _ _ z hx hy⟩⟩

section DecompositionVarieties
variable [DirectSum.Decomposition ℳ]

/-- Characterization of `IsPermSuper` testing the third factor on homogeneous elements. -/
theorem isPermSuper_iff_mem {mul : M →ₗ[R] M →ₗ[R] M} :
    IsPermSuper ℳ mul ↔
      IsAssociativeSuper ℳ mul ∧
        ∀ (i j k : ZMod 2) (x y z : M), x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
          mul (mul x y) z = koszulSign i j • mul (mul y x) z := by
  rw [isPermSuper_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i j _ x y z hx hy _ ↦ h i j x y z hx hy,
    fun h i j x y z hx hy ↦ ?_⟩
  rw [← proj_zero_add_proj_one ℳ z, map_add, map_add, smul_add,
    h i j 0 x y _ hx hy (proj_mem ℳ 0 z), h i j 1 x y _ hx hy (proj_mem ℳ 1 z)]

/-- Supercommutativity characterizes triviality of `unnormSuperComm ℳ mul` for even `mul`. -/
theorem isSuperCommutativeMul_iff_unnormSuperComm_eq_zero {mul : M →ₗ[R] M →ₗ[R] M} :
    IsSuperCommutativeMul ℳ mul ↔
      IsHomogeneousBilinearMap ℳ 0 mul ∧ unnormSuperComm ℳ mul = 0 := by
  rw [isSuperCommutativeMul_def, unnormSuperComm_eq_zero_iff_isSuperSymmBilin]

/-- Supercommutativity characterizes triviality of `superComm ℳ mul` when `2` is invertible. -/
theorem isSuperCommutativeMul_iff_superComm_eq_zero [Invertible (2 : R)]
    {mul : M →ₗ[R] M →ₗ[R] M} :
    IsSuperCommutativeMul ℳ mul ↔
      IsHomogeneousBilinearMap ℳ 0 mul ∧ superComm ℳ mul = 0 := by
  rw [isSuperCommutativeMul_def, superComm_eq_zero_iff_isSuperSymmBilin]

/-- An even bilinear multiplication `mul` on `(M, ℳ)` is *Lie-admissible* if its unnormalized
supercommutator `unnormSuperComm ℳ mul` satisfies the homogeneous super-Jacobi identity. -/
def IsLieAdmissibleSuper (mul : M →ₗ[R] M →ₗ[R] M) : Prop :=
  IsHomogeneousBilinearMap ℳ 0 mul ∧
    ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : M⦄, x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
      superJacobiatorHom i j k (unnormSuperComm ℳ mul) x y z = 0

theorem isLieAdmissibleSuper_def (mul : M →ₗ[R] M →ₗ[R] M) :
    IsLieAdmissibleSuper ℳ mul =
      (IsHomogeneousBilinearMap ℳ 0 mul ∧
        ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : M⦄, x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
          superJacobiatorHom i j k (unnormSuperComm ℳ mul) x y z = 0) := rfl

@[simp, grind =] theorem isLieAdmissibleSuper_iff {mul : M →ₗ[R] M →ₗ[R] M} :
    IsLieAdmissibleSuper ℳ mul ↔
      IsHomogeneousBilinearMap ℳ 0 mul ∧
        ∀ (i j k : ZMod 2) (x y z : M), x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
          superJacobiatorHom i j k (unnormSuperComm ℳ mul) x y z = 0 :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ _ _ hx hy hz ↦ h2 hx hy hz⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ _ _ hx hy hz ↦ h2 _ _ _ _ _ _ hx hy hz⟩⟩

/-- When `2` is invertible in `R`, `IsLieAdmissibleSuper` is equivalent to the super-Jacobi
identity for the normalized supercommutator `superComm ℳ mul`. -/
theorem isLieAdmissibleSuper_iff_superComm [Invertible (2 : R)] {mul : M →ₗ[R] M →ₗ[R] M} :
    IsLieAdmissibleSuper ℳ mul ↔
      IsHomogeneousBilinearMap ℳ 0 mul ∧
        ∀ (i j k : ZMod 2) (x y z : M), x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
          superJacobiatorHom i j k (superComm ℳ mul) x y z = 0 := by
  rw [isLieAdmissibleSuper_iff]
  refine and_congr_right fun _ ↦
    ⟨fun h i j k x y z hx hy hz ↦ by
        rw [superComm_def, superJacobiatorHom_smul_bilinear, h i j k x y z hx hy hz, smul_zero],
      fun h i j k x y z hx hy hz ↦ ?_⟩
  have h1 := h i j k x y z hx hy hz
  rw [superComm_def, superJacobiatorHom_smul_bilinear] at h1
  have h4 := congrArg ((4 : R) • ·) h1
  have hmul : (4 : R) * (⅟(2 : R) * ⅟(2 : R)) = 1 := by
    calc (4 : R) * (⅟(2 : R) * ⅟(2 : R))
        = (2 * ⅟(2 : R)) * (2 * ⅟(2 : R)) := by ring
      _ = 1 * 1 := by rw [mul_invOf_self]
      _ = 1 := one_mul 1
  simpa only [smul_smul, hmul, one_smul, smul_zero] using h4

/-- On the purely even grading, `IsLieAdmissibleSuper` reduces to `LinearMap.IsLieAdmissible`. -/
theorem isLieAdmissibleSuper_purelyEvenGrading_iff (mul : M →ₗ[R] M →ₗ[R] M) :
    IsLieAdmissibleSuper (purelyEvenGrading R M) mul ↔ LinearMap.IsLieAdmissible mul := by
  rw [isLieAdmissibleSuper_iff, LinearMap.isLieAdmissible_iff]
  refine ⟨fun ⟨_, h⟩ u v w ↦ ?_,
    fun h ↦ ⟨isHomogeneousBilinearMap_zero_purelyEvenGrading mul,
      fun i j k x y z hx hy hz ↦ ?_⟩⟩
  · have h0 := h 0 0 0 u v w (mem_purelyEvenGrading_zero R M u)
      (mem_purelyEvenGrading_zero R M v) (mem_purelyEvenGrading_zero R M w)
    simp only [superJacobiatorHom_apply, koszulSign_zero_right, one_smul,
      unnormSuperComm_purelyEvenGrading] at h0
    have hswap : ∀ a b : M, LinearMap.commBracket mul a b = -LinearMap.commBracket mul b a :=
      LinearMap.commBracket_swap mul
    rw [hswap (LinearMap.commBracket mul u v) w, hswap (LinearMap.commBracket mul v w) u,
      hswap (LinearMap.commBracket mul w u) v] at h0
    rw [← neg_zero, ← h0]; abel
  · rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl
    · simp only [superJacobiatorHom_apply, koszulSign_zero_right, one_smul,
        unnormSuperComm_purelyEvenGrading]
      have hswap : ∀ a b : M, LinearMap.commBracket mul a b = -LinearMap.commBracket mul b a :=
        LinearMap.commBracket_swap mul
      rw [hswap (LinearMap.commBracket mul x y) z, hswap (LinearMap.commBracket mul y z) x,
        hswap (LinearMap.commBracket mul z x) y]
      rw [← neg_zero, ← h x y z]; abel
    all_goals
      simp_all only [mem_purelyEvenGrading_one_iff, LinearMap.zero_apply, map_zero, smul_zero,
        add_zero, superJacobiatorHom_apply]

variable {ℳ} in
/-- A Lie-admissible superalgebra multiplication induces a `LieSuperalgebra R ℳ` structure via
`unnormSuperComm ℳ mul`, without requiring `2` to be invertible. -/
@[instance_reducible] def IsLieAdmissibleSuper.toLieSuperalgebra {mul : M →ₗ[R] M →ₗ[R] M}
    (hmul : IsLieAdmissibleSuper ℳ mul) : LieSuperalgebra R ℳ where
  bracket := unnormSuperComm ℳ mul
  bracket_mem_grading {i j x y} hx hy := by
    simpa only [add_zero] using isHomogeneousBilinearMap_unnormSuperComm ℳ hmul.1 hx hy
  bracket_skew {i j x y} hx hy := isSuperSkewBilin_unnormSuperComm ℳ mul hx hy
  bracket_jacobi {i j x y} z hx hy := by
    have hhom : ∀ {k : ZMod 2} {w : M}, w ∈ ℳ k →
        unnormSuperComm ℳ mul x (unnormSuperComm ℳ mul y w) =
          unnormSuperComm ℳ mul (unnormSuperComm ℳ mul x y) w +
            koszulSign i j • unnormSuperComm ℳ mul y (unnormSuperComm ℳ mul x w) :=
      fun {k w} hw ↦ by
        have hj := congrArg (koszulSign i k • ·)
          (superJacobiatorHom_eq_jacobi_diff_of_isSuperSkew
            (isHomogeneousBilinearMap_unnormSuperComm ℳ hmul.1)
            (isSuperSkewBilin_unnormSuperComm ℳ mul) hx hy hw)
        rw [hmul.2 hx hy hw, smul_zero, smul_smul, koszulSign_mul_self, one_smul] at hj
        calc unnormSuperComm ℳ mul x (unnormSuperComm ℳ mul y w)
            = unnormSuperComm ℳ mul x (unnormSuperComm ℳ mul y w) + 0 := (add_zero _).symm
          _ = unnormSuperComm ℳ mul (unnormSuperComm ℳ mul x y) w +
                koszulSign i j • unnormSuperComm ℳ mul y (unnormSuperComm ℳ mul x w) := by
              rw [hj]; abel
    rw [← proj_zero_add_proj_one ℳ z]
    simp only [map_add, smul_add, hhom (proj_mem ℳ 0 z), hhom (proj_mem ℳ 1 z)]
    abel

variable {ℳ} in
/-- Over a ring with `[Invertible (2 : R)]`, a Lie-admissible superalgebra multiplication induces a
`LieSuperalgebra R ℳ` structure with bracket `superComm ℳ mul`. -/
@[instance_reducible] def IsLieAdmissibleSuper.toNormLieSuperalgebra [Invertible (2 : R)]
    {mul : M →ₗ[R] M →ₗ[R] M} (hmul : IsLieAdmissibleSuper ℳ mul) : LieSuperalgebra R ℳ where
  bracket := superComm ℳ mul
  bracket_mem_grading {i j x y} hx hy := by
    simpa only [add_zero] using isHomogeneousBilinearMap_superComm ℳ hmul.1 hx hy
  bracket_skew {i j x y} hx hy := isSuperSkewBilin_superComm ℳ mul hx hy
  bracket_jacobi {i j x y} z hx hy := by
    have hnorm := (isLieAdmissibleSuper_iff_superComm ℳ).mp hmul
    have hhom : ∀ {k : ZMod 2} {w : M}, w ∈ ℳ k →
        superComm ℳ mul x (superComm ℳ mul y w) =
          superComm ℳ mul (superComm ℳ mul x y) w +
            koszulSign i j • superComm ℳ mul y (superComm ℳ mul x w) := fun {k w} hw ↦ by
      have hj := congrArg (koszulSign i k • ·)
        (superJacobiatorHom_eq_jacobi_diff_of_isSuperSkew
          (isHomogeneousBilinearMap_superComm ℳ hmul.1)
          (isSuperSkewBilin_superComm ℳ mul) hx hy hw)
      rw [hnorm.2 i j k x y w hx hy hw, smul_zero, smul_smul, koszulSign_mul_self, one_smul] at hj
      calc superComm ℳ mul x (superComm ℳ mul y w)
          = superComm ℳ mul x (superComm ℳ mul y w) + 0 := (add_zero _).symm
        _ = superComm ℳ mul (superComm ℳ mul x y) w +
              koszulSign i j • superComm ℳ mul y (superComm ℳ mul x w) := by rw [hj]; abel
    rw [← proj_zero_add_proj_one ℳ z]
    simp only [map_add, smul_add, hhom (proj_mem ℳ 0 z), hhom (proj_mem ℳ 1 z)]
    abel

/-- Characterization of Lie-admissibility from the graded Leibniz form of the super-Jacobi
identity on `unnormSuperComm ℳ mul`. -/
theorem isLieAdmissibleSuper_of_lieSuperalgebra_unnormSuperComm {mul : M →ₗ[R] M →ₗ[R] M}
    (hmul : IsHomogeneousBilinearMap ℳ 0 mul)
    (hjac : ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄ (z : M), x ∈ ℳ i → y ∈ ℳ j →
      unnormSuperComm ℳ mul x (unnormSuperComm ℳ mul y z) =
        unnormSuperComm ℳ mul (unnormSuperComm ℳ mul x y) z +
          koszulSign i j • unnormSuperComm ℳ mul y (unnormSuperComm ℳ mul x z)) :
    IsLieAdmissibleSuper ℳ mul := by
  refine ⟨hmul, fun i j k x y z hx hy hz ↦ ?_⟩
  rw [superJacobiatorHom_eq_jacobi_diff_of_isSuperSkew
      (isHomogeneousBilinearMap_unnormSuperComm ℳ hmul)
      (isSuperSkewBilin_unnormSuperComm ℳ mul) hx hy hz,
    hjac z hx hy]
  simp

end DecompositionVarieties
end VarietyPredicates

/-! ### 3. Inclusion chain and structural characterization theorems -/

section Theorems
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {ℳ : ZMod 2 → Submodule R M}

/-- Every associative and supercommutative multiplication is a perm superalgebra. -/
theorem IsPermSuper.of_isAssociativeSuper_of_isSuperCommutativeMul {mul : M →ₗ[R] M →ₗ[R] M}
    (hass : IsAssociativeSuper ℳ mul) (hcomm : IsSuperCommutativeMul ℳ mul) :
    IsPermSuper ℳ mul :=
  ⟨hass, fun _ _ _ _ z hx hy ↦ by rw [hcomm.2 hx hy, map_units_smul, units_smul_linearMap_apply]⟩

/-- Every perm superalgebra is associative. -/
theorem IsPermSuper.isAssociativeSuper {mul : M →ₗ[R] M →ₗ[R] M} (hperm : IsPermSuper ℳ mul) :
    IsAssociativeSuper ℳ mul := hperm.1

/-- Every associative superalgebra is assosymmetric. -/
theorem IsAssociativeSuper.isAssosymmetricSuper {mul : M →ₗ[R] M →ₗ[R] M}
    (hass : IsAssociativeSuper ℳ mul) : IsAssosymmetricSuper ℳ mul := by
  have haz : ∀ a b c : M, LinearMap.mulAssociator mul a b c = 0 :=
    (isAssociativeSuper_iff_mulAssociator_eq_zero ℳ).mp hass |>.2
  refine ⟨hass.1, fun _ _ _ _ _ _ _ _ _ ↦ ⟨?_, ?_⟩⟩
  · rw [haz, haz, smul_zero]
  · rw [haz, haz, smul_zero]

/-- Every assosymmetric superalgebra is semi-alternative. -/
theorem IsAssosymmetricSuper.isSemiAlternativeSuper {mul : M →ₗ[R] M →ₗ[R] M}
    (hasym : IsAssosymmetricSuper ℳ mul) : IsSemiAlternativeSuper ℳ mul :=
  ⟨hasym.1, fun i j k x y z hx hy hz ↦ by
    have h1 := (hasym.2 hx hy hz).1
    have h2 := (hasym.2 hy hx hz).2
    rw [h1, h2, smul_smul, ← koszulSign_add_right]⟩

/-- Every associative superalgebra is semi-alternative. -/
theorem IsAssociativeSuper.isSemiAlternativeSuper {mul : M →ₗ[R] M →ₗ[R] M}
    (hass : IsAssociativeSuper ℳ mul) : IsSemiAlternativeSuper ℳ mul :=
  hass.isAssosymmetricSuper.isSemiAlternativeSuper

/-- Cyclic semi-alternativity step: `(x, y, z) = koszulSign (i + j) k • (z, x, y)`. -/
theorem IsSemiAlternativeSuper.cycle_right {mul : M →ₗ[R] M →ₗ[R] M}
    (hsa : IsSemiAlternativeSuper ℳ mul) {i j k : ZMod 2} {x y z : M}
    (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    LinearMap.mulAssociator mul x y z =
      koszulSign (i + j) k • LinearMap.mulAssociator mul z x y := by
  rw [hsa.2 hx hy hz, hsa.2 hy hz hx, smul_smul, koszulSign_add_right, koszulSign_add_right,
    koszulSign_comm j i, koszulSign_add_left]
  calc (koszulSign i j * koszulSign i k * (koszulSign j k * koszulSign i j)) •
        LinearMap.mulAssociator mul z x y
      = ((koszulSign i j * koszulSign i j) * (koszulSign i k * koszulSign j k)) •
          LinearMap.mulAssociator mul z x y := by ac_rfl
    _ = (koszulSign i k * koszulSign j k) • LinearMap.mulAssociator mul z x y := by
          rw [koszulSign_mul_self, one_mul]

section DecomposedTheorems
variable [DirectSum.Decomposition ℳ]

/-- Expansion of `superJacobiatorHom i j k (unnormSuperComm ℳ mul)` in terms of the six
Koszul-signed associators of `mul`. -/
theorem superJacobiatorHom_unnormSuperComm {mul : M →ₗ[R] M →ₗ[R] M}
    (heven : IsHomogeneousBilinearMap ℳ 0 mul) {i j k : ZMod 2} {x y z : M}
    (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    superJacobiatorHom i j k (unnormSuperComm ℳ mul) x y z =
      koszulSign i k • LinearMap.mulAssociator mul x y z -
        (koszulSign i k * koszulSign i j) • LinearMap.mulAssociator mul y x z +
        koszulSign i j • LinearMap.mulAssociator mul y z x -
        (koszulSign i j * koszulSign j k) • LinearMap.mulAssociator mul z y x +
        koszulSign j k • LinearMap.mulAssociator mul z x y -
        (koszulSign j k * koszulSign i k) • LinearMap.mulAssociator mul x z y := by
  have hterm : ∀ {p q r : ZMod 2} {a b c : M}, a ∈ ℳ p → b ∈ ℳ q → c ∈ ℳ r →
      koszulSign p r • unnormSuperComm ℳ mul (unnormSuperComm ℳ mul a b) c =
        koszulSign p r • mul (mul a b) c - (koszulSign p r * koszulSign p q) • mul (mul b a) c -
          koszulSign q r • mul c (mul a b) + (koszulSign p q * koszulSign q r) • mul c (mul b a) :=
    fun {p q r a b c} ha hb hc ↦ by
      have hbr : unnormSuperComm ℳ mul a b ∈ ℳ (p + q) := by
        simpa only [add_zero] using isHomogeneousBilinearMap_unnormSuperComm ℳ heven ha hb
      rw [unnormSuperComm_apply_of_mem ℳ mul hbr hc, unnormSuperComm_apply_of_mem ℳ mul ha hb,
        map_sub, LinearMap.sub_apply, map_units_smul, units_smul_linearMap_apply, map_sub,
        map_units_smul]
      simp only [smul_sub, smul_smul]
      have hs1 : koszulSign p r * koszulSign (p + q) r = koszulSign q r := by
        rw [koszulSign_add_left, ← mul_assoc, koszulSign_mul_self, one_mul]
      have hs2 : koszulSign p r * (koszulSign (p + q) r * koszulSign p q) =
          koszulSign p q * koszulSign q r := by
        rw [← mul_assoc, hs1, mul_comm]
      rw [hs1, hs2]; abel
  rw [superJacobiatorHom_apply, koszulSign_comm i j, koszulSign_comm j k,
    hterm hx hy hz, hterm hy hz hx, hterm hz hx hy]
  simp only [LinearMap.mulAssociator_apply, smul_sub, koszulSign_comm k i, koszulSign_comm j i,
    koszulSign_comm k j]
  abel

/-- Every assosymmetric superalgebra is Lie-admissible over any commutative ring `R`. -/
theorem IsAssosymmetricSuper.isLieAdmissibleSuper {mul : M →ₗ[R] M →ₗ[R] M}
    (hasym : IsAssosymmetricSuper ℳ mul) : IsLieAdmissibleSuper ℳ mul := by
  refine ⟨hasym.1, fun i j k x y z hx hy hz ↦ ?_⟩
  rw [superJacobiatorHom_unnormSuperComm hasym.1 hx hy hz]
  have h1 := (hasym.2 hx hy hz).1
  have h2 := (hasym.2 hy hz hx).1
  have h3 := (hasym.2 hz hx hy).1
  rw [h1, h2, h3, smul_smul, smul_smul, smul_smul, koszulSign_comm k i]
  abel

/-- Every associative superalgebra is Lie-admissible over any commutative ring `R`. -/
theorem IsAssociativeSuper.isLieAdmissibleSuper {mul : M →ₗ[R] M →ₗ[R] M}
    (hass : IsAssociativeSuper ℳ mul) : IsLieAdmissibleSuper ℳ mul :=
  hass.isAssosymmetricSuper.isLieAdmissibleSuper

/-- Over any commutative ring in which `3` is invertible, every supercommutative semi-alternative
superalgebra is associative. -/
theorem isAssociativeSuper_of_isSemiAlternativeSuper_of_isSuperCommutativeMul
    [Invertible (3 : R)] {mul : M →ₗ[R] M →ₗ[R] M}
    (hsa : IsSemiAlternativeSuper ℳ mul) (hcomm : IsSuperCommutativeMul ℳ mul) :
    IsAssociativeSuper ℳ mul := by
  refine (isAssociativeSuper_iff_mulAssociator_eq_zero ℳ).mpr ⟨hsa.1, fun x y z ↦ ?_⟩
  have hhom : ∀ {i j k : ZMod 2} {a b c : M}, a ∈ ℳ i → b ∈ ℳ j → c ∈ ℳ k →
      LinearMap.mulAssociator mul a b c = 0 := fun {i j k a b c} ha hb hc ↦ by
    have hab : mul a b ∈ ℳ (i + j) := by simpa only [add_zero] using hsa.1 ha hb
    have hbc : mul b c ∈ ℳ (j + k) := by simpa only [add_zero] using hsa.1 hb hc
    have hca : mul c a ∈ ℳ (k + i) := by simpa only [add_zero] using hsa.1 hc ha
    have e1 : mul (mul a b) c = koszulSign (i + j) k • mul c (mul a b) := hcomm.2 hab hc
    have e2 : mul a (mul b c) = koszulSign i (j + k) • mul (mul b c) a := hcomm.2 ha hbc
    have e3 : koszulSign (i + j) k • mul (mul c a) b = koszulSign i (j + k) • mul b (mul c a) := by
      rw [hcomm.2 hca hb, smul_smul, koszulSign_add_left, koszulSign_add_left,
        koszulSign_add_right, koszulSign_comm k j]
      congr 1
      calc (koszulSign i k * koszulSign j k) * (koszulSign j k * koszulSign i j)
          = (koszulSign i j * koszulSign i k) * (koszulSign j k * koszulSign j k) := by ac_rfl
        _ = koszulSign i j * koszulSign i k := by rw [koszulSign_mul_self, mul_one]
    have hsum : LinearMap.mulAssociator mul a b c +
        koszulSign i (j + k) • LinearMap.mulAssociator mul b c a +
        koszulSign (i + j) k • LinearMap.mulAssociator mul c a b = 0 := by
      simp only [LinearMap.mulAssociator_apply, smul_sub]
      rw [e1, e2, e3]; abel
    rw [← hsa.2 ha hb hc, ← hsa.cycle_right ha hb hc] at hsum
    have h3 : (3 : R) • LinearMap.mulAssociator mul a b c = 0 := by
      rw [show (3 : R) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
      exact hsum
    exact units_smul_nat_cancel h3
  have hassoc_add_1 : ∀ u₁ u₂ v w : M,
      LinearMap.mulAssociator mul (u₁ + u₂) v w =
        LinearMap.mulAssociator mul u₁ v w + LinearMap.mulAssociator mul u₂ v w := fun _ _ _ _ ↦ by
    simp only [LinearMap.mulAssociator_apply, map_add, LinearMap.add_apply]; abel
  have hassoc_add_2 : ∀ u v₁ v₂ w : M,
      LinearMap.mulAssociator mul u (v₁ + v₂) w =
        LinearMap.mulAssociator mul u v₁ w + LinearMap.mulAssociator mul u v₂ w := fun _ _ _ _ ↦ by
    simp only [LinearMap.mulAssociator_apply, map_add, LinearMap.add_apply]; abel
  have hassoc_add_3 : ∀ u v w₁ w₂ : M,
      LinearMap.mulAssociator mul u v (w₁ + w₂) =
        LinearMap.mulAssociator mul u v w₁ + LinearMap.mulAssociator mul u v w₂ := fun _ _ _ _ ↦ by
    simp only [LinearMap.mulAssociator_apply, map_add]; abel
  rw [← proj_zero_add_proj_one ℳ x, ← proj_zero_add_proj_one ℳ y, ← proj_zero_add_proj_one ℳ z]
  simp only [hassoc_add_1, hassoc_add_2, hassoc_add_3,
    hhom (proj_mem ℳ _ _) (proj_mem ℳ _ _) (proj_mem ℳ _ _), add_zero]

/-- Over any commutative ring in which `3` is invertible, every semi-alternative Lie-admissible
superalgebra is assosymmetric. -/
theorem isAssosymmetricSuper_of_isSemiAlternativeSuper_of_isLieAdmissibleSuper
    [Invertible (3 : R)] {mul : M →ₗ[R] M →ₗ[R] M}
    (hsa : IsSemiAlternativeSuper ℳ mul) (hla : IsLieAdmissibleSuper ℳ mul) :
    IsAssosymmetricSuper ℳ mul := by
  refine ⟨hsa.1, fun i j k x y z hx hy hz ↦ ?_⟩
  have hJ := hla.2 hx hy hz
  rw [superJacobiatorHom_unnormSuperComm hsa.1 hx hy hz] at hJ
  have hr2 : LinearMap.mulAssociator mul y z x =
      koszulSign i (j + k) • LinearMap.mulAssociator mul x y z := by
    have h := congrArg (koszulSign i (j + k) • ·) (hsa.2 hx hy hz)
    rwa [smul_smul, koszulSign_mul_self, one_smul, eq_comm] at h
  have hr3 : LinearMap.mulAssociator mul z x y =
      koszulSign (i + j) k • LinearMap.mulAssociator mul x y z := by
    have h := congrArg (koszulSign (i + j) k • ·) (hsa.cycle_right hx hy hz)
    rwa [smul_smul, koszulSign_mul_self, one_smul, eq_comm] at h
  have hr4 : LinearMap.mulAssociator mul x z y =
      koszulSign j (i + k) • LinearMap.mulAssociator mul y x z := by
    have h := congrArg (koszulSign j (i + k) • ·) (hsa.2 hy hx hz)
    rwa [smul_smul, koszulSign_mul_self, one_smul, eq_comm] at h
  have hr5 : LinearMap.mulAssociator mul z y x =
      koszulSign (i + j) k • LinearMap.mulAssociator mul y x z := by
    have h := congrArg (koszulSign (j + i) k • ·) (hsa.cycle_right hy hx hz)
    rw [smul_smul, koszulSign_mul_self, one_smul, add_comm j i, eq_comm] at h
    exact h
  rw [hr2, hr3, hr4, hr5, smul_smul, smul_smul, smul_smul, smul_smul] at hJ
  have hs2 : koszulSign i j * koszulSign i (j + k) = koszulSign i k := by
    rw [koszulSign_add_right, ← mul_assoc, koszulSign_mul_self, one_mul]
  have hs3 : koszulSign j k * koszulSign (i + j) k = koszulSign i k := by
    rw [koszulSign_add_left]
    calc koszulSign j k * (koszulSign i k * koszulSign j k)
        = koszulSign i k * (koszulSign j k * koszulSign j k) := by ac_rfl
      _ = koszulSign i k := by rw [koszulSign_mul_self, mul_one]
  have hs4 : koszulSign i j * koszulSign j k * koszulSign (i + j) k =
      koszulSign i k * koszulSign i j := by
    rw [koszulSign_add_left]
    calc koszulSign i j * koszulSign j k * (koszulSign i k * koszulSign j k)
        = koszulSign i k * koszulSign i j * (koszulSign j k * koszulSign j k) := by ac_rfl
      _ = koszulSign i k * koszulSign i j := by rw [koszulSign_mul_self, mul_one]
  have hs5 : koszulSign j k * koszulSign i k * koszulSign j (i + k) =
      koszulSign i k * koszulSign i j := by
    rw [koszulSign_add_right, koszulSign_comm j i]
    calc koszulSign j k * koszulSign i k * (koszulSign i j * koszulSign j k)
        = koszulSign i k * koszulSign i j * (koszulSign j k * koszulSign j k) := by ac_rfl
      _ = koszulSign i k * koszulSign i j := by rw [koszulSign_mul_self, mul_one]
  rw [hs2, hs3, hs4, hs5] at hJ
  have hdiff : koszulSign i k • (3 : R) •
      (LinearMap.mulAssociator mul x y z - koszulSign i j • LinearMap.mulAssociator mul y x z) =
      0 := by
    rw [show (3 : R) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
    simp only [smul_add, smul_sub, smul_smul]
    rw [← hJ]; abel
  have hstep : (3 : R) •
      (LinearMap.mulAssociator mul x y z - koszulSign i j • LinearMap.mulAssociator mul y x z) =
      0 := by
    have h' := congrArg (koszulSign i k • ·) hdiff
    rwa [smul_smul, koszulSign_mul_self, one_smul, smul_zero] at h'
  have hfirst : LinearMap.mulAssociator mul x y z =
      koszulSign i j • LinearMap.mulAssociator mul y x z :=
    sub_eq_zero.mp (units_smul_nat_cancel hstep)
  refine ⟨hfirst, hfirst.trans ?_⟩
  rw [hsa.2 hy hx hz, smul_smul, koszulSign_add_right, koszulSign_comm j i, ← mul_assoc,
    koszulSign_mul_self, one_mul]

/-- Characterization of assosymmetric superalgebras over commutative rings with `3` invertible:
assosymmetric iff semi-alternative and Lie-admissible. -/
theorem isAssosymmetricSuper_iff_isSemiAlternativeSuper_and_isLieAdmissibleSuper
    [Invertible (3 : R)] (mul : M →ₗ[R] M →ₗ[R] M) :
    IsAssosymmetricSuper ℳ mul ↔ IsSemiAlternativeSuper ℳ mul ∧ IsLieAdmissibleSuper ℳ mul :=
  ⟨fun h ↦ ⟨h.isSemiAlternativeSuper, h.isLieAdmissibleSuper⟩,
   fun ⟨h1, h2⟩ ↦ isAssosymmetricSuper_of_isSemiAlternativeSuper_of_isLieAdmissibleSuper h1 h2⟩

/-- Normalized supercommutator form of the assosymmetric characterization when `2` and `3` are
invertible in `R`. -/
theorem isAssosymmetricSuper_iff_isSemiAlternativeSuper_and_superComm_jacobi
    [Invertible (2 : R)] [Invertible (3 : R)] (mul : M →ₗ[R] M →ₗ[R] M) :
    IsAssosymmetricSuper ℳ mul ↔
      IsSemiAlternativeSuper ℳ mul ∧
        ∀ (i j k : ZMod 2) (x y z : M), x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
          superJacobiatorHom i j k (superComm ℳ mul) x y z = 0 := by
  rw [isAssosymmetricSuper_iff_isSemiAlternativeSuper_and_isLieAdmissibleSuper,
    isLieAdmissibleSuper_iff_superComm]
  exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, h1.1, h3⟩⟩

end DecomposedTheorems
end Theorems

end Superalgebra
