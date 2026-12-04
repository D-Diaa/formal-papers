module

public import PaperLib.Algebra.LieSuperalgebra.Basic

/-!
# Super-Symmetry, Supercommutators, Jordan Superproducts, and Graded Sagle Identity

Foundational bilinear operators and Koszul-signed defect expressions on an arbitrary `R`-superspace
`ℳ : ZMod 2 → Submodule R M` over a commutative ring `R`:

1. Super-symmetric (`IsSuperSymmBilin`) and super-skew-symmetric (`IsSuperSkewBilin`) bilinear
   maps, with closure rules and reductions on `purelyEvenGrading`.
2. Unnormalized supercommutator (`unnormSuperComm`) and Jordan superproduct
   (`unnormJordanSuperProd`) over any `[CommRing R]`, together with their normalized counterparts
   `superComm` and `jordanSuperProd` and the decomposition `superComm + jordanSuperProd = mul`
   when `[Invertible (2 : R)]`.
3. Homogeneous and projected graded Jacobiators (`superJacobiatorHom`, `superJacobiator`), the
   Koszul-signed four-variable Sagle defect (`superSagleDefectHom`, `superSagleDefect`), Malcev
   superbrackets (`IsMalcevSuperBracket`), and the characteristic-free embedding from super-Jacobi
   and `LieSuperalgebra R ℒ` into Malcev superbrackets
   (`superSagleDefectHom_eq_zero_of_superJacobi`, `LieSuperalgebra.isMalcevSuperBracket`).

## Main declarations

- `Superalgebra.isHomogeneousBilinearMap_zero_purelyEvenGrading`: every `R`-bilinear map on
  `purelyEvenGrading R M` is even.
- `Superalgebra.IsSuperSymmBilin`, `Superalgebra.IsSuperSkewBilin`,
  `Superalgebra.unnormSuperComm`, `Superalgebra.unnormJordanSuperProd`,
  `Superalgebra.superComm`, `Superalgebra.jordanSuperProd`: bilinear supercommutator and Jordan
  superproduct decompositions.
- `Superalgebra.superJacobiatorHom`, `Superalgebra.superJacobiator`,
  `Superalgebra.superSagleDefectHom`, `Superalgebra.superSagleDefect`,
  `Superalgebra.IsMalcevSuperBracket`, `Superalgebra.superSagleDefectHom_eq_zero_of_superJacobi`,
  `Superalgebra.isMalcevSuperBracket_of_superJacobi`, `LieSuperalgebra.isMalcevSuperBracket`:
  graded Jacobiator, graded Sagle identity, and Lie embedding into Malcev superbrackets.
-/

@[expose] public section

namespace Superalgebra

private lemma zmod2_ne_add_one (i : ZMod 2) : i ≠ i + 1 := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> decide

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

/-! ### 1. Super-symmetry, supercommutators, Jordan superproducts, and graded Sagle identity -/

section SuperSymmAndSkew
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every `R`-bilinear map on `purelyEvenGrading R M` is homogeneous of degree `0`. -/
theorem isHomogeneousBilinearMap_zero_purelyEvenGrading (mul : M →ₗ[R] M →ₗ[R] M) :
    IsHomogeneousBilinearMap (purelyEvenGrading R M) 0 mul := by
  intro i j x y hx hy
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · exact mem_purelyEvenGrading_zero R M _
  · rw [(mem_purelyEvenGrading_one_iff R M).mp hy]; simp
  · rw [(mem_purelyEvenGrading_one_iff R M).mp hx]; simp
  · rw [(mem_purelyEvenGrading_one_iff R M).mp hx]; simp

variable (ℳ : ZMod 2 → Submodule R M)

/-- An `R`-bilinear map `θ : M →ₗ[R] M →ₗ[R] M` is *super-symmetric* on `(M, ℳ)` if
`θ x y = koszulSign i j • θ y x` for all homogeneous elements `x ∈ ℳ i` and `y ∈ ℳ j`. -/
def IsSuperSymmBilin (θ : M →ₗ[R] M →ₗ[R] M) : Prop :=
  ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j → θ x y = koszulSign i j • θ y x

theorem isSuperSymmBilin_def (θ : M →ₗ[R] M →ₗ[R] M) :
    IsSuperSymmBilin ℳ θ =
      (∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j → θ x y = koszulSign i j • θ y x) := rfl

@[simp, grind =] theorem isSuperSymmBilin_iff {θ : M →ₗ[R] M →ₗ[R] M} :
    IsSuperSymmBilin ℳ θ ↔
      ∀ (i j : ZMod 2) (x y : M), x ∈ ℳ i → y ∈ ℳ j → θ x y = koszulSign i j • θ y x :=
  ⟨fun h _ _ _ _ hx hy ↦ h hx hy, fun h _ _ _ _ hx hy ↦ h _ _ _ _ hx hy⟩

/-- An `R`-bilinear map `θ : M →ₗ[R] M →ₗ[R] M` is *super-skew-symmetric* on `(M, ℳ)` if
`θ x y = -(koszulSign i j • θ y x)` for all homogeneous elements `x ∈ ℳ i` and `y ∈ ℳ j`. -/
def IsSuperSkewBilin (θ : M →ₗ[R] M →ₗ[R] M) : Prop :=
  ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j → θ x y = -(koszulSign i j • θ y x)

theorem isSuperSkewBilin_def (θ : M →ₗ[R] M →ₗ[R] M) :
    IsSuperSkewBilin ℳ θ =
      (∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j → θ x y = -(koszulSign i j • θ y x)) := rfl

@[simp, grind =] theorem isSuperSkewBilin_iff {θ : M →ₗ[R] M →ₗ[R] M} :
    IsSuperSkewBilin ℳ θ ↔
      ∀ (i j : ZMod 2) (x y : M), x ∈ ℳ i → y ∈ ℳ j → θ x y = -(koszulSign i j • θ y x) :=
  ⟨fun h _ _ _ _ hx hy ↦ h hx hy, fun h _ _ _ _ hx hy ↦ h _ _ _ _ hx hy⟩

/-- The zero bilinear map is super-symmetric. -/
theorem isSuperSymmBilin_zero : IsSuperSymmBilin ℳ (0 : M →ₗ[R] M →ₗ[R] M) :=
  fun _ _ _ _ _ _ ↦ by simp

/-- The zero bilinear map is super-skew-symmetric. -/
theorem isSuperSkewBilin_zero : IsSuperSkewBilin ℳ (0 : M →ₗ[R] M →ₗ[R] M) :=
  fun _ _ _ _ _ _ ↦ by simp

variable {ℳ} in
/-- Evaluating a super-symmetric bilinear map with swapped homogeneous arguments. -/
theorem IsSuperSymmBilin.swap {θ : M →ₗ[R] M →ₗ[R] M} (hθ : IsSuperSymmBilin ℳ θ)
    {i j : ZMod 2} {x y : M} (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) :
    θ x y = koszulSign i j • θ y x := hθ hx hy

variable {ℳ} in
/-- Sum of two super-symmetric bilinear maps. -/
theorem IsSuperSymmBilin.add {θ₁ θ₂ : M →ₗ[R] M →ₗ[R] M} (h₁ : IsSuperSymmBilin ℳ θ₁)
    (h₂ : IsSuperSymmBilin ℳ θ₂) : IsSuperSymmBilin ℳ (θ₁ + θ₂) :=
  fun _ _ _ _ hx hy ↦ by simp only [LinearMap.add_apply, smul_add, h₁ hx hy, h₂ hx hy]

variable {ℳ} in
/-- Negation of a super-symmetric bilinear map. -/
theorem IsSuperSymmBilin.neg {θ : M →ₗ[R] M →ₗ[R] M} (hθ : IsSuperSymmBilin ℳ θ) :
    IsSuperSymmBilin ℳ (-θ) :=
  fun _ _ _ _ hx hy ↦ by simp only [LinearMap.neg_apply, smul_neg, hθ hx hy]

variable {ℳ} in
/-- Difference of two super-symmetric bilinear maps. -/
theorem IsSuperSymmBilin.sub {θ₁ θ₂ : M →ₗ[R] M →ₗ[R] M} (h₁ : IsSuperSymmBilin ℳ θ₁)
    (h₂ : IsSuperSymmBilin ℳ θ₂) : IsSuperSymmBilin ℳ (θ₁ - θ₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

variable {ℳ} in
/-- Scalar multiple of a super-symmetric bilinear map. -/
theorem IsSuperSymmBilin.smul {θ : M →ₗ[R] M →ₗ[R] M} (hθ : IsSuperSymmBilin ℳ θ) (r : R) :
    IsSuperSymmBilin ℳ (r • θ) :=
  fun i j x y hx hy ↦ by
    simp only [LinearMap.smul_apply]
    rcases Int.units_eq_one_or (koszulSign i j) with h | h
    · have h' := hθ hx hy; rw [h, one_smul] at h' ⊢; rw [h']
    · have h' := hθ hx hy; rw [h, Units.neg_smul, one_smul] at h' ⊢; rw [h', smul_neg]

variable {ℳ} in
/-- Evaluating a super-skew-symmetric bilinear map with swapped homogeneous arguments. -/
theorem IsSuperSkewBilin.swap {θ : M →ₗ[R] M →ₗ[R] M} (hθ : IsSuperSkewBilin ℳ θ)
    {i j : ZMod 2} {x y : M} (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) :
    θ x y = -(koszulSign i j • θ y x) := hθ hx hy

variable {ℳ} in
/-- Sum of two super-skew-symmetric bilinear maps. -/
theorem IsSuperSkewBilin.add {θ₁ θ₂ : M →ₗ[R] M →ₗ[R] M} (h₁ : IsSuperSkewBilin ℳ θ₁)
    (h₂ : IsSuperSkewBilin ℳ θ₂) : IsSuperSkewBilin ℳ (θ₁ + θ₂) :=
  fun _ _ _ _ hx hy ↦ by
    simp only [LinearMap.add_apply, smul_add, neg_add, h₁ hx hy, h₂ hx hy]

variable {ℳ} in
/-- Negation of a super-skew-symmetric bilinear map. -/
theorem IsSuperSkewBilin.neg {θ : M →ₗ[R] M →ₗ[R] M} (hθ : IsSuperSkewBilin ℳ θ) :
    IsSuperSkewBilin ℳ (-θ) :=
  fun _ _ _ _ hx hy ↦ by simp only [LinearMap.neg_apply, smul_neg, neg_neg, hθ hx hy]

variable {ℳ} in
/-- Difference of two super-skew-symmetric bilinear maps. -/
theorem IsSuperSkewBilin.sub {θ₁ θ₂ : M →ₗ[R] M →ₗ[R] M} (h₁ : IsSuperSkewBilin ℳ θ₁)
    (h₂ : IsSuperSkewBilin ℳ θ₂) : IsSuperSkewBilin ℳ (θ₁ - θ₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

variable {ℳ} in
/-- Scalar multiple of a super-skew-symmetric bilinear map. -/
theorem IsSuperSkewBilin.smul {θ : M →ₗ[R] M →ₗ[R] M} (hθ : IsSuperSkewBilin ℳ θ) (r : R) :
    IsSuperSkewBilin ℳ (r • θ) :=
  fun i j x y hx hy ↦ by
    simp only [LinearMap.smul_apply]
    rcases Int.units_eq_one_or (koszulSign i j) with h | h
    · have h' := hθ hx hy; rw [h, one_smul] at h' ⊢; rw [h', smul_neg]
    · have h' := hθ hx hy; rw [h, Units.neg_smul, one_smul, neg_neg] at h' ⊢; rw [h']

/-- On the purely even grading, super-symmetry reduces to ordinary symmetry. -/
theorem isSuperSymmBilin_purelyEvenGrading_iff (θ : M →ₗ[R] M →ₗ[R] M) :
    IsSuperSymmBilin (purelyEvenGrading R M) θ ↔ ∀ x y : M, θ x y = θ y x := by
  rw [isSuperSymmBilin_iff]
  refine ⟨fun h x y ↦ ?_, fun h i j x y hx hy ↦ ?_⟩
  · simpa using h 0 0 x y (mem_purelyEvenGrading_zero R M x) (mem_purelyEvenGrading_zero R M y)
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simpa using h x y
    · rw [(mem_purelyEvenGrading_one_iff R M).mp hy]; simp
    · rw [(mem_purelyEvenGrading_one_iff R M).mp hx]; simp
    · rw [(mem_purelyEvenGrading_one_iff R M).mp hx]; simp

/-- On the purely even grading, super-skew-symmetry reduces to ordinary skew-symmetry. -/
theorem isSuperSkewBilin_purelyEvenGrading_iff (θ : M →ₗ[R] M →ₗ[R] M) :
    IsSuperSkewBilin (purelyEvenGrading R M) θ ↔ ∀ x y : M, θ x y = -θ y x := by
  rw [isSuperSkewBilin_iff]
  refine ⟨fun h x y ↦ ?_, fun h i j x y hx hy ↦ ?_⟩
  · simpa using h 0 0 x y (mem_purelyEvenGrading_zero R M x) (mem_purelyEvenGrading_zero R M y)
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simpa using h x y
    · rw [(mem_purelyEvenGrading_one_iff R M).mp hy]; simp
    · rw [(mem_purelyEvenGrading_one_iff R M).mp hx]; simp
    · rw [(mem_purelyEvenGrading_one_iff R M).mp hx]; simp

end SuperSymmAndSkew

section SuperCommAndJordan
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]

private lemma koszulSwap_apply_of_mem (mul : M →ₗ[R] M →ₗ[R] M)
    {i j : ZMod 2} {x y : M} (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) :
    mul y (proj ℳ 0 x) + mul (proj ℳ 0 y - proj ℳ 1 y) (proj ℳ 1 x) = koszulSign i j • mul y x := by
  have hx' : proj ℳ (i + 1) x = 0 := proj_of_mem_ne ℳ hx (zmod2_ne_add_one i)
  have hy' : proj ℳ (j + 1) y = 0 := proj_of_mem_ne ℳ hy (zmod2_ne_add_one j)
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · rw [zero_add] at hx'
    simp [proj_of_mem_same ℳ hx, hx']
  · rw [zero_add] at hx'
    simp [proj_of_mem_same ℳ hx, hx']
  · rw [show (1 : ZMod 2) + 1 = 0 by decide] at hx'
    rw [zero_add] at hy'
    simp [proj_of_mem_same ℳ hx, hx', proj_of_mem_same ℳ hy, hy']
  · rw [show (1 : ZMod 2) + 1 = 0 by decide] at hx' hy'
    simp [proj_of_mem_same ℳ hx, hx', proj_of_mem_same ℳ hy, hy']

private lemma koszulSwap_map_smul (mul : M →ₗ[R] M →ₗ[R] M) (r : R) (x y : M) :
    mul (r • y) (proj ℳ 0 x) + mul (proj ℳ 0 (r • y) - proj ℳ 1 (r • y)) (proj ℳ 1 x) =
      r • (mul y (proj ℳ 0 x) + mul (proj ℳ 0 y - proj ℳ 1 y) (proj ℳ 1 x)) := by
  have hsub : proj ℳ 0 (r • y) - proj ℳ 1 (r • y) = r • (proj ℳ 0 y - proj ℳ 1 y) := by
    simp only [map_smul, smul_sub]
  rw [hsub]
  simp only [map_smul, LinearMap.smul_apply, smul_add]

/-- The unnormalized Koszul supercommutator `(x, y) ↦ mul x y - koszulSign i j • mul y x`
extended `R`-bilinearly via the homogeneous projections `proj ℳ 0` and `proj ℳ 1`. -/
def unnormSuperComm (mul : M →ₗ[R] M →ₗ[R] M) : M →ₗ[R] M →ₗ[R] M :=
  LinearMap.mk₂ R
    (fun x y ↦ mul x y - (mul y (proj ℳ 0 x) + mul (proj ℳ 0 y - proj ℳ 1 y) (proj ℳ 1 x)))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub, smul_add])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, add_sub_add_comm]; abel)
    (fun r x y ↦ by rw [map_smul, koszulSwap_map_smul ℳ mul r x y, smul_sub])

theorem unnormSuperComm_def (mul : M →ₗ[R] M →ₗ[R] M) :
    unnormSuperComm ℳ mul =
      LinearMap.mk₂ R
        (fun x y ↦ mul x y - (mul y (proj ℳ 0 x) + mul (proj ℳ 0 y - proj ℳ 1 y) (proj ℳ 1 x)))
        (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
        (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub, smul_add])
        (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, add_sub_add_comm]; abel)
        (fun r x y ↦ by rw [map_smul, koszulSwap_map_smul ℳ mul r x y, smul_sub]) := rfl

@[simp, grind =] theorem unnormSuperComm_apply (mul : M →ₗ[R] M →ₗ[R] M) (x y : M) :
    unnormSuperComm ℳ mul x y =
      mul x y - (mul y (proj ℳ 0 x) + mul (proj ℳ 0 y - proj ℳ 1 y) (proj ℳ 1 x)) := rfl

/-- Evaluation of `unnormSuperComm ℳ mul` on homogeneous inputs `x ∈ ℳ i` and `y ∈ ℳ j`. -/
theorem unnormSuperComm_apply_of_mem (mul : M →ₗ[R] M →ₗ[R] M)
    {i j : ZMod 2} {x y : M} (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) :
    unnormSuperComm ℳ mul x y = mul x y - koszulSign i j • mul y x := by
  rw [unnormSuperComm_apply, koszulSwap_apply_of_mem ℳ mul hx hy]

/-- The unnormalized Jordan superproduct `(x, y) ↦ mul x y + koszulSign i j • mul y x`
extended `R`-bilinearly via the homogeneous projections `proj ℳ 0` and `proj ℳ 1`. -/
def unnormJordanSuperProd (mul : M →ₗ[R] M →ₗ[R] M) : M →ₗ[R] M →ₗ[R] M :=
  LinearMap.mk₂ R
    (fun x y ↦ mul x y + (mul y (proj ℳ 0 x) + mul (proj ℳ 0 y - proj ℳ 1 y) (proj ℳ 1 x)))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, add_sub_add_comm]; abel)
    (fun r x y ↦ by rw [map_smul, koszulSwap_map_smul ℳ mul r x y, ← smul_add])

theorem unnormJordanSuperProd_def (mul : M →ₗ[R] M →ₗ[R] M) :
    unnormJordanSuperProd ℳ mul =
      LinearMap.mk₂ R
        (fun x y ↦ mul x y + (mul y (proj ℳ 0 x) + mul (proj ℳ 0 y - proj ℳ 1 y) (proj ℳ 1 x)))
        (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
        (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add])
        (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, add_sub_add_comm]; abel)
        (fun r x y ↦ by rw [map_smul, koszulSwap_map_smul ℳ mul r x y, ← smul_add]) := rfl

@[simp, grind =] theorem unnormJordanSuperProd_apply (mul : M →ₗ[R] M →ₗ[R] M) (x y : M) :
    unnormJordanSuperProd ℳ mul x y =
      mul x y + (mul y (proj ℳ 0 x) + mul (proj ℳ 0 y - proj ℳ 1 y) (proj ℳ 1 x)) := rfl

/-- Evaluation of `unnormJordanSuperProd ℳ mul` on homogeneous inputs `x ∈ ℳ i` and `y ∈ ℳ j`. -/
theorem unnormJordanSuperProd_apply_of_mem (mul : M →ₗ[R] M →ₗ[R] M)
    {i j : ZMod 2} {x y : M} (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) :
    unnormJordanSuperProd ℳ mul x y = mul x y + koszulSign i j • mul y x := by
  rw [unnormJordanSuperProd_apply, koszulSwap_apply_of_mem ℳ mul hx hy]

@[simp, grind =] theorem unnormSuperComm_zero :
    unnormSuperComm ℳ (0 : M →ₗ[R] M →ₗ[R] M) = 0 :=
  bilinearMap_ext_of_mem ℳ fun _ _ _ hx _ hy ↦ by
    rw [unnormSuperComm_apply_of_mem ℳ _ hx hy]; simp

theorem unnormSuperComm_add (mul₁ mul₂ : M →ₗ[R] M →ₗ[R] M) :
    unnormSuperComm ℳ (mul₁ + mul₂) = unnormSuperComm ℳ mul₁ + unnormSuperComm ℳ mul₂ :=
  bilinearMap_ext_of_mem ℳ fun _ _ _ hx _ hy ↦ by
    simp only [LinearMap.add_apply, unnormSuperComm_apply_of_mem ℳ _ hx hy, smul_add]; abel

theorem unnormSuperComm_smul (r : R) (mul : M →ₗ[R] M →ₗ[R] M) :
    unnormSuperComm ℳ (r • mul) = r • unnormSuperComm ℳ mul :=
  bilinearMap_ext_of_mem ℳ fun i j _ hx _ hy ↦ by
    simp only [LinearMap.smul_apply, unnormSuperComm_apply_of_mem ℳ _ hx hy]
    rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h, smul_sub]

@[simp, grind =] theorem unnormJordanSuperProd_zero :
    unnormJordanSuperProd ℳ (0 : M →ₗ[R] M →ₗ[R] M) = 0 :=
  bilinearMap_ext_of_mem ℳ fun _ _ _ hx _ hy ↦ by
    rw [unnormJordanSuperProd_apply_of_mem ℳ _ hx hy]; simp

theorem unnormJordanSuperProd_add (mul₁ mul₂ : M →ₗ[R] M →ₗ[R] M) :
    unnormJordanSuperProd ℳ (mul₁ + mul₂) =
      unnormJordanSuperProd ℳ mul₁ + unnormJordanSuperProd ℳ mul₂ :=
  bilinearMap_ext_of_mem ℳ fun _ _ _ hx _ hy ↦ by
    simp only [LinearMap.add_apply, unnormJordanSuperProd_apply_of_mem ℳ _ hx hy, smul_add]; abel

theorem unnormJordanSuperProd_smul (r : R) (mul : M →ₗ[R] M →ₗ[R] M) :
    unnormJordanSuperProd ℳ (r • mul) = r • unnormJordanSuperProd ℳ mul :=
  bilinearMap_ext_of_mem ℳ fun i j _ hx _ hy ↦ by
    simp only [LinearMap.smul_apply, unnormJordanSuperProd_apply_of_mem ℳ _ hx hy]
    rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h, smul_add]

/-- The unnormalized supercommutator is super-skew-symmetric. -/
theorem isSuperSkewBilin_unnormSuperComm (mul : M →ₗ[R] M →ₗ[R] M) :
    IsSuperSkewBilin ℳ (unnormSuperComm ℳ mul) := fun i j x y hx hy ↦ by
  rw [unnormSuperComm_apply_of_mem ℳ mul hx hy, unnormSuperComm_apply_of_mem ℳ mul hy hx,
    smul_sub, smul_smul, koszulSign_comm i j, koszulSign_mul_self, one_smul, neg_sub]

/-- The unnormalized Jordan superproduct is super-symmetric. -/
theorem isSuperSymmBilin_unnormJordanSuperProd (mul : M →ₗ[R] M →ₗ[R] M) :
    IsSuperSymmBilin ℳ (unnormJordanSuperProd ℳ mul) := fun i j x y hx hy ↦ by
  rw [unnormJordanSuperProd_apply_of_mem ℳ mul hx hy,
    unnormJordanSuperProd_apply_of_mem ℳ mul hy hx,
    smul_add, smul_smul, koszulSign_comm i j, koszulSign_mul_self, one_smul, add_comm]

/-- If `mul` is even, so is `unnormSuperComm ℳ mul`. -/
theorem isHomogeneousBilinearMap_unnormSuperComm {mul : M →ₗ[R] M →ₗ[R] M}
    (hmul : IsHomogeneousBilinearMap ℳ 0 mul) :
    IsHomogeneousBilinearMap ℳ 0 (unnormSuperComm ℳ mul) := fun i j x y hx hy ↦ by
  rw [unnormSuperComm_apply_of_mem ℳ mul hx hy, add_zero]
  have hxy : mul x y ∈ ℳ (i + j) := by simpa only [add_zero] using hmul hx hy
  have hyx : mul y x ∈ ℳ (i + j) := by simpa only [add_zero, add_comm j i] using hmul hy hx
  rcases Int.units_eq_one_or (koszulSign i j) with h | h
  · rw [h, one_smul]; exact sub_mem hxy hyx
  · rw [h, Units.neg_smul, one_smul, sub_neg_eq_add]; exact add_mem hxy hyx

/-- If `mul` is even, so is `unnormJordanSuperProd ℳ mul`. -/
theorem isHomogeneousBilinearMap_unnormJordanSuperProd {mul : M →ₗ[R] M →ₗ[R] M}
    (hmul : IsHomogeneousBilinearMap ℳ 0 mul) :
    IsHomogeneousBilinearMap ℳ 0 (unnormJordanSuperProd ℳ mul) := fun i j x y hx hy ↦ by
  rw [unnormJordanSuperProd_apply_of_mem ℳ mul hx hy, add_zero]
  have hxy : mul x y ∈ ℳ (i + j) := by simpa only [add_zero] using hmul hx hy
  have hyx : mul y x ∈ ℳ (i + j) := by simpa only [add_zero, add_comm j i] using hmul hy hx
  rcases Int.units_eq_one_or (koszulSign i j) with h | h
  · rw [h, one_smul]; exact add_mem hxy hyx
  · rw [h, Units.neg_smul, one_smul, ← sub_eq_add_neg]; exact sub_mem hxy hyx

/-- Sum of the unnormalized supercommutator and Jordan superproduct equals `2 • mul`. -/
theorem unnormSuperComm_add_unnormJordanSuperProd (mul : M →ₗ[R] M →ₗ[R] M) :
    unnormSuperComm ℳ mul + unnormJordanSuperProd ℳ mul = (2 : R) • mul :=
  bilinearMap_ext_of_mem ℳ fun _ _ _ hx _ hy ↦ by
    simp only [LinearMap.add_apply, unnormSuperComm_apply_of_mem ℳ _ hx hy,
      unnormJordanSuperProd_apply_of_mem ℳ _ hx hy, two_smul]
    abel

/-- Vanishing of `unnormSuperComm ℳ mul` characterizes super-symmetry of `mul`. -/
theorem unnormSuperComm_eq_zero_iff_isSuperSymmBilin (mul : M →ₗ[R] M →ₗ[R] M) :
    unnormSuperComm ℳ mul = 0 ↔ IsSuperSymmBilin ℳ mul := by
  refine ⟨fun h i j x y hx hy ↦ ?_, fun h ↦ bilinearMap_ext_of_mem ℳ fun i j x hx y hy ↦ ?_⟩
  · have hxy := LinearMap.congr_fun (LinearMap.congr_fun h x) y
    rw [unnormSuperComm_apply_of_mem ℳ mul hx hy, LinearMap.zero_apply,
      LinearMap.zero_apply] at hxy
    exact sub_eq_zero.mp hxy
  · rw [unnormSuperComm_apply_of_mem ℳ mul hx hy, h hx hy, sub_self, LinearMap.zero_apply,
      LinearMap.zero_apply]

/-- Vanishing of `unnormJordanSuperProd ℳ mul` characterizes super-skew-symmetry of `mul`. -/
theorem unnormJordanSuperProd_eq_zero_iff_isSuperSkewBilin (mul : M →ₗ[R] M →ₗ[R] M) :
    unnormJordanSuperProd ℳ mul = 0 ↔ IsSuperSkewBilin ℳ mul := by
  refine ⟨fun h i j x y hx hy ↦ ?_, fun h ↦ bilinearMap_ext_of_mem ℳ fun i j x hx y hy ↦ ?_⟩
  · have hxy := LinearMap.congr_fun (LinearMap.congr_fun h x) y
    rw [unnormJordanSuperProd_apply_of_mem ℳ mul hx hy, LinearMap.zero_apply,
      LinearMap.zero_apply] at hxy
    exact eq_neg_of_add_eq_zero_left hxy
  · rw [unnormJordanSuperProd_apply_of_mem ℳ mul hx hy, h hx hy, neg_add_cancel,
      LinearMap.zero_apply, LinearMap.zero_apply]

/-- A super-skew-symmetric map satisfies `unnormSuperComm ℳ br = (2 : R) • br`. -/
theorem unnormSuperComm_eq_of_isSuperSkewBilin {br : M →ₗ[R] M →ₗ[R] M}
    (hbr : IsSuperSkewBilin ℳ br) : unnormSuperComm ℳ br = (2 : R) • br := by
  have h := unnormSuperComm_add_unnormJordanSuperProd ℳ br
  rw [(unnormJordanSuperProd_eq_zero_iff_isSuperSkewBilin ℳ br).mpr hbr, add_zero] at h
  exact h

/-- A super-symmetric map satisfies `unnormJordanSuperProd ℳ θ = (2 : R) • θ`. -/
theorem unnormJordanSuperProd_eq_of_isSuperSymmBilin {θ : M →ₗ[R] M →ₗ[R] M}
    (hθ : IsSuperSymmBilin ℳ θ) : unnormJordanSuperProd ℳ θ = (2 : R) • θ := by
  have h := unnormSuperComm_add_unnormJordanSuperProd ℳ θ
  rw [(unnormSuperComm_eq_zero_iff_isSuperSymmBilin ℳ θ).mpr hθ, zero_add] at h
  exact h

section InvertibleTwo
variable [Invertible (2 : R)]

/-- When `2` is invertible in `R`, a bilinear map that is both super-symmetric and
super-skew-symmetric vanishes identically. -/
theorem eq_zero_of_isSuperSymmBilin_of_isSuperSkewBilin {θ : M →ₗ[R] M →ₗ[R] M}
    (hsym : IsSuperSymmBilin ℳ θ) (hskew : IsSuperSkewBilin ℳ θ) : θ = 0 := by
  have h2 : (2 : R) • θ = 0 := by
    rw [← unnormJordanSuperProd_eq_of_isSuperSymmBilin ℳ hsym,
      (unnormJordanSuperProd_eq_zero_iff_isSuperSkewBilin ℳ θ).mpr hskew]
  exact units_smul_nat_cancel h2

/-- Normalized supercommutator `⅟(2 : R) • unnormSuperComm ℳ mul` when `2` is invertible. -/
def superComm (mul : M →ₗ[R] M →ₗ[R] M) : M →ₗ[R] M →ₗ[R] M :=
  ⅟(2 : R) • unnormSuperComm ℳ mul

theorem superComm_def (mul : M →ₗ[R] M →ₗ[R] M) :
    superComm ℳ mul = ⅟(2 : R) • unnormSuperComm ℳ mul := rfl

@[simp, grind =] theorem superComm_apply (mul : M →ₗ[R] M →ₗ[R] M) (x y : M) :
    superComm ℳ mul x y = ⅟(2 : R) • unnormSuperComm ℳ mul x y := rfl

/-- Evaluation of `superComm ℳ mul` on homogeneous inputs `x ∈ ℳ i` and `y ∈ ℳ j`. -/
theorem superComm_apply_of_mem (mul : M →ₗ[R] M →ₗ[R] M)
    {i j : ZMod 2} {x y : M} (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) :
    superComm ℳ mul x y = ⅟(2 : R) • (mul x y - koszulSign i j • mul y x) := by
  rw [superComm_apply, unnormSuperComm_apply_of_mem ℳ mul hx hy]

/-- Normalized Jordan superproduct `⅟(2 : R) • unnormJordanSuperProd ℳ mul` when `2` is
invertible. -/
def jordanSuperProd (mul : M →ₗ[R] M →ₗ[R] M) : M →ₗ[R] M →ₗ[R] M :=
  ⅟(2 : R) • unnormJordanSuperProd ℳ mul

theorem jordanSuperProd_def (mul : M →ₗ[R] M →ₗ[R] M) :
    jordanSuperProd ℳ mul = ⅟(2 : R) • unnormJordanSuperProd ℳ mul := rfl

@[simp, grind =] theorem jordanSuperProd_apply (mul : M →ₗ[R] M →ₗ[R] M) (x y : M) :
    jordanSuperProd ℳ mul x y = ⅟(2 : R) • unnormJordanSuperProd ℳ mul x y := rfl

/-- Evaluation of `jordanSuperProd ℳ mul` on homogeneous inputs `x ∈ ℳ i` and `y ∈ ℳ j`. -/
theorem jordanSuperProd_apply_of_mem (mul : M →ₗ[R] M →ₗ[R] M)
    {i j : ZMod 2} {x y : M} (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) :
    jordanSuperProd ℳ mul x y = ⅟(2 : R) • (mul x y + koszulSign i j • mul y x) := by
  rw [jordanSuperProd_apply, unnormJordanSuperProd_apply_of_mem ℳ mul hx hy]

theorem isSuperSkewBilin_superComm (mul : M →ₗ[R] M →ₗ[R] M) :
    IsSuperSkewBilin ℳ (superComm ℳ mul) :=
  (isSuperSkewBilin_unnormSuperComm ℳ mul).smul (⅟(2 : R))

theorem isSuperSymmBilin_jordanSuperProd (mul : M →ₗ[R] M →ₗ[R] M) :
    IsSuperSymmBilin ℳ (jordanSuperProd ℳ mul) :=
  (isSuperSymmBilin_unnormJordanSuperProd ℳ mul).smul (⅟(2 : R))

theorem isHomogeneousBilinearMap_superComm {mul : M →ₗ[R] M →ₗ[R] M}
    (hmul : IsHomogeneousBilinearMap ℳ 0 mul) :
    IsHomogeneousBilinearMap ℳ 0 (superComm ℳ mul) :=
  (isHomogeneousBilinearMap_unnormSuperComm ℳ hmul).smul (⅟(2 : R))

theorem isHomogeneousBilinearMap_jordanSuperProd {mul : M →ₗ[R] M →ₗ[R] M}
    (hmul : IsHomogeneousBilinearMap ℳ 0 mul) :
    IsHomogeneousBilinearMap ℳ 0 (jordanSuperProd ℳ mul) :=
  (isHomogeneousBilinearMap_unnormJordanSuperProd ℳ hmul).smul (⅟(2 : R))

/-- Decomposition `superComm ℳ mul + jordanSuperProd ℳ mul = mul` when `2` is invertible. -/
theorem superComm_add_jordanSuperProd (mul : M →ₗ[R] M →ₗ[R] M) :
    superComm ℳ mul + jordanSuperProd ℳ mul = mul := by
  rw [superComm_def, jordanSuperProd_def, ← smul_add,
    unnormSuperComm_add_unnormJordanSuperProd, smul_smul, invOf_mul_self, one_smul]

theorem superComm_eq_zero_iff_isSuperSymmBilin (mul : M →ₗ[R] M →ₗ[R] M) :
    superComm ℳ mul = 0 ↔ IsSuperSymmBilin ℳ mul := by
  rw [← unnormSuperComm_eq_zero_iff_isSuperSymmBilin ℳ mul]
  exact ⟨fun h ↦ by simpa [superComm_def, smul_smul] using congrArg ((2 : R) • ·) h,
    fun h ↦ by rw [superComm_def, h, smul_zero]⟩

theorem jordanSuperProd_eq_zero_iff_isSuperSkewBilin (mul : M →ₗ[R] M →ₗ[R] M) :
    jordanSuperProd ℳ mul = 0 ↔ IsSuperSkewBilin ℳ mul := by
  rw [← unnormJordanSuperProd_eq_zero_iff_isSuperSkewBilin ℳ mul]
  exact ⟨fun h ↦ by simpa [jordanSuperProd_def, smul_smul] using congrArg ((2 : R) • ·) h,
    fun h ↦ by rw [jordanSuperProd_def, h, smul_zero]⟩

theorem superComm_eq_of_isSuperSkewBilin {br : M →ₗ[R] M →ₗ[R] M} (hbr : IsSuperSkewBilin ℳ br) :
    superComm ℳ br = br := by
  rw [superComm_def, unnormSuperComm_eq_of_isSuperSkewBilin ℳ hbr, smul_smul, invOf_mul_self,
    one_smul]

theorem jordanSuperProd_eq_of_isSuperSymmBilin {θ : M →ₗ[R] M →ₗ[R] M}
    (hθ : IsSuperSymmBilin ℳ θ) : jordanSuperProd ℳ θ = θ := by
  rw [jordanSuperProd_def, unnormJordanSuperProd_eq_of_isSuperSymmBilin ℳ hθ, smul_smul,
    invOf_mul_self, one_smul]

/-- Recovering the super-skew part `br` from `br + θ` when `θ` is super-symmetric. -/
theorem superComm_add_of_isSuperSkew_of_isSuperSymm {br θ : M →ₗ[R] M →ₗ[R] M}
    (hbr : IsSuperSkewBilin ℳ br) (hθ : IsSuperSymmBilin ℳ θ) :
    superComm ℳ (br + θ) = br := by
  have hθ0 : superComm ℳ θ = 0 := (superComm_eq_zero_iff_isSuperSymmBilin ℳ θ).mpr hθ
  rw [superComm_def, unnormSuperComm_add, smul_add, ← superComm_def, ← superComm_def, hθ0,
    add_zero, superComm_eq_of_isSuperSkewBilin ℳ hbr]

/-- Recovering the super-symmetric part `θ` from `br + θ` when `br` is super-skew-symmetric. -/
theorem jordanSuperProd_add_of_isSuperSkew_of_isSuperSymm {br θ : M →ₗ[R] M →ₗ[R] M}
    (hbr : IsSuperSkewBilin ℳ br) (hθ : IsSuperSymmBilin ℳ θ) :
    jordanSuperProd ℳ (br + θ) = θ := by
  have hbr0 : jordanSuperProd ℳ br = 0 :=
    (jordanSuperProd_eq_zero_iff_isSuperSkewBilin ℳ br).mpr hbr
  rw [jordanSuperProd_def, unnormJordanSuperProd_add, smul_add, ← jordanSuperProd_def,
    ← jordanSuperProd_def, hbr0, zero_add, jordanSuperProd_eq_of_isSuperSymmBilin ℳ hθ]

end InvertibleTwo
end SuperCommAndJordan

section JacobiatorAndSagle
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Homogeneous super-Jacobiator of a bilinear bracket `br` on arguments of parities `i, j, k`:
`(-1)^(ik) [[x, y], z] + (-1)^(ij) [[y, z], x] + (-1)^(jk) [[z, x], y]`. -/
def superJacobiatorHom (i j k : ZMod 2) (br : M →ₗ[R] M →ₗ[R] M) (x y z : M) : M :=
  koszulSign i k • br (br x y) z + koszulSign i j • br (br y z) x +
    koszulSign j k • br (br z x) y

theorem superJacobiatorHom_def (i j k : ZMod 2) (br : M →ₗ[R] M →ₗ[R] M) (x y z : M) :
    superJacobiatorHom i j k br x y z =
      koszulSign i k • br (br x y) z + koszulSign i j • br (br y z) x +
        koszulSign j k • br (br z x) y := rfl

@[simp, grind =]
theorem superJacobiatorHom_apply (i j k : ZMod 2) (br : M →ₗ[R] M →ₗ[R] M) (x y z : M) :
    superJacobiatorHom i j k br x y z =
      koszulSign i k • br (br x y) z + koszulSign i j • br (br y z) x +
        koszulSign j k • br (br z x) y := rfl

/-- Scaling a bilinear bracket by `r : R` scales `superJacobiatorHom` by `r * r`. -/
theorem superJacobiatorHom_smul_bilinear (i j k : ZMod 2) (r : R) (br : M →ₗ[R] M →ₗ[R] M)
    (x y z : M) :
    superJacobiatorHom i j k (r • br) x y z = (r * r) • superJacobiatorHom i j k br x y z := by
  simp only [superJacobiatorHom_apply, LinearMap.smul_apply, map_smul]
  rcases Int.units_eq_one_or (koszulSign i k) with h1 | h1 <;>
    rcases Int.units_eq_one_or (koszulSign i j) with h2 | h2 <;>
    rcases Int.units_eq_one_or (koszulSign j k) with h3 | h3 <;>
    simp [h1, h2, h3, mul_smul, smul_add]

/-- For an even super-skew-symmetric bracket `br`, `superJacobiatorHom` equals
`koszulSign i k • (br (br x y) z - br x (br y z) + koszulSign i j • br y (br x z))`. -/
theorem superJacobiatorHom_eq_jacobi_diff_of_isSuperSkew {ℳ : ZMod 2 → Submodule R M}
    {br : M →ₗ[R] M →ₗ[R] M} (heven : IsHomogeneousBilinearMap ℳ 0 br)
    (hskew : IsSuperSkewBilin ℳ br) {i j k : ZMod 2} {x y z : M}
    (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    superJacobiatorHom i j k br x y z =
      koszulSign i k • (br (br x y) z - br x (br y z) + koszulSign i j • br y (br x z)) := by
  have hyz : br y z ∈ ℳ (j + k) := by simpa only [add_zero] using heven hy hz
  have hxz : br x z ∈ ℳ (i + k) := by simpa only [add_zero] using heven hx hz
  have ht2 : koszulSign i j • br (br y z) x = -(koszulSign i k • br x (br y z)) := by
    rw [hskew hyz hx, smul_neg, smul_smul, koszulSign_add_left, koszulSign_comm j i,
      ← mul_assoc, koszulSign_mul_self, one_mul, koszulSign_comm k i]
  have ht3 : koszulSign j k • br (br z x) y =
      (koszulSign i k * koszulSign i j) • br y (br x z) := by
    rw [hskew hz hx, map_neg, LinearMap.neg_apply, map_units_smul, units_smul_linearMap_apply,
      hskew hxz hy]
    simp only [smul_neg, neg_neg, smul_smul]
    congr 1
    rw [koszulSign_add_left, koszulSign_comm k i, koszulSign_comm j k]
    have hsq := koszulSign_mul_self k j
    calc koszulSign k j * (koszulSign i k * (koszulSign i j * koszulSign k j))
        = koszulSign i k * koszulSign i j * (koszulSign k j * koszulSign k j) := by ac_rfl
      _ = koszulSign i k * koszulSign i j := by rw [hsq, mul_one]
  rw [superJacobiatorHom_apply, ht2, ht3, smul_add, smul_sub, smul_smul]; abel

section ProjectedJacobiator
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]

/-- Trilinear graded super-Jacobiator extending `superJacobiatorHom` via homogeneous projections
`proj ℳ`. -/
def superJacobiator (br : M →ₗ[R] M →ₗ[R] M) (x y z : M) : M :=
  ∑ i : ZMod 2, ∑ j : ZMod 2, ∑ k : ZMod 2,
    superJacobiatorHom i j k br (proj ℳ i x) (proj ℳ j y) (proj ℳ k z)

theorem superJacobiator_def (br : M →ₗ[R] M →ₗ[R] M) (x y z : M) :
    superJacobiator ℳ br x y z =
      ∑ i : ZMod 2, ∑ j : ZMod 2, ∑ k : ZMod 2,
        superJacobiatorHom i j k br (proj ℳ i x) (proj ℳ j y) (proj ℳ k z) := rfl

/-- Evaluation of `superJacobiator ℳ br` on homogeneous arguments `x ∈ ℳ i`, `y ∈ ℳ j`,
`z ∈ ℳ k`. -/
theorem superJacobiator_apply_of_mem (br : M →ₗ[R] M →ₗ[R] M) {i j k : ZMod 2} {x y z : M}
    (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    superJacobiator ℳ br x y z = superJacobiatorHom i j k br x y z := by
  rw [superJacobiator_def]
  rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [proj_of_mem_ne ℳ hx hi'.symm]) (by simp),
    Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [proj_of_mem_ne ℳ hy hj'.symm]) (by simp),
    Finset.sum_eq_single k (fun k' _ hk' ↦ by simp [proj_of_mem_ne ℳ hz hk'.symm]) (by simp),
    proj_of_mem_same ℳ hx, proj_of_mem_same ℳ hy, proj_of_mem_same ℳ hz]

private lemma superJacobiatorHom_add_left (i j k : ZMod 2) (br : M →ₗ[R] M →ₗ[R] M)
    (x₁ x₂ y z : M) :
    superJacobiatorHom i j k br (x₁ + x₂) y z =
      superJacobiatorHom i j k br x₁ y z + superJacobiatorHom i j k br x₂ y z := by
  simp only [superJacobiatorHom_apply, map_add, LinearMap.add_apply, smul_add]; abel

private lemma superJacobiatorHom_add_middle (i j k : ZMod 2) (br : M →ₗ[R] M →ₗ[R] M)
    (x y₁ y₂ z : M) :
    superJacobiatorHom i j k br x (y₁ + y₂) z =
      superJacobiatorHom i j k br x y₁ z + superJacobiatorHom i j k br x y₂ z := by
  simp only [superJacobiatorHom_apply, map_add, LinearMap.add_apply, smul_add]; abel

private lemma superJacobiatorHom_add_right (i j k : ZMod 2) (br : M →ₗ[R] M →ₗ[R] M)
    (x y z₁ z₂ : M) :
    superJacobiatorHom i j k br x y (z₁ + z₂) =
      superJacobiatorHom i j k br x y z₁ + superJacobiatorHom i j k br x y z₂ := by
  simp only [superJacobiatorHom_apply, map_add, LinearMap.add_apply, smul_add]; abel

private lemma superJacobiator_add_left (br : M →ₗ[R] M →ₗ[R] M) (x₁ x₂ y z : M) :
    superJacobiator ℳ br (x₁ + x₂) y z =
      superJacobiator ℳ br x₁ y z + superJacobiator ℳ br x₂ y z := by
  simp only [superJacobiator_def, map_add, superJacobiatorHom_add_left, Finset.sum_add_distrib]

private lemma superJacobiator_add_middle (br : M →ₗ[R] M →ₗ[R] M) (x y₁ y₂ z : M) :
    superJacobiator ℳ br x (y₁ + y₂) z =
      superJacobiator ℳ br x y₁ z + superJacobiator ℳ br x y₂ z := by
  simp only [superJacobiator_def, map_add, superJacobiatorHom_add_middle, Finset.sum_add_distrib]

private lemma superJacobiator_add_right (br : M →ₗ[R] M →ₗ[R] M) (x y z₁ z₂ : M) :
    superJacobiator ℳ br x y (z₁ + z₂) =
      superJacobiator ℳ br x y z₁ + superJacobiator ℳ br x y z₂ := by
  simp only [superJacobiator_def, map_add, superJacobiatorHom_add_right, Finset.sum_add_distrib]

/-- Pointwise vanishing of `superJacobiator ℳ br` is equivalent to vanishing of `superJacobiatorHom`
on all homogeneous triples. -/
theorem superJacobiator_eq_zero_iff (br : M →ₗ[R] M →ₗ[R] M) :
    (∀ x y z : M, superJacobiator ℳ br x y z = 0) ↔
      ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : M⦄,
        x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k → superJacobiatorHom i j k br x y z = 0 := by
  refine ⟨fun h i j k x y z hx hy hz ↦ ?_, fun h x y z ↦ ?_⟩
  · rw [← superJacobiator_apply_of_mem ℳ br hx hy hz]; exact h x y z
  · rw [← proj_zero_add_proj_one ℳ x, ← proj_zero_add_proj_one ℳ y,
      ← proj_zero_add_proj_one ℳ z]
    simp only [superJacobiator_add_left, superJacobiator_add_middle, superJacobiator_add_right,
      superJacobiator_apply_of_mem ℳ br (proj_mem ℳ _ _) (proj_mem ℳ _ _) (proj_mem ℳ _ _),
      h (proj_mem ℳ _ _) (proj_mem ℳ _ _) (proj_mem ℳ _ _), add_zero]

end ProjectedJacobiator

/-- Homogeneous Koszul-signed Sagle four-variable defect of a bilinear bracket `br` on elements
of parities `i, j, k, l`:
`(-1)^(jk) [[x, z], [y, t]] - ([[[x, y], z], t] + (-1)^(i(j+k+l)) [[[y, z], t], x]
  + (-1)^((i+j)(k+l)) [[[z, t], x], y] + (-1)^((i+j+k)l) [[[t, x], y], z])`. -/
def superSagleDefectHom (i j k l : ZMod 2) (br : M →ₗ[R] M →ₗ[R] M) (x y z t : M) : M :=
  koszulSign j k • br (br x z) (br y t) -
    (br (br (br x y) z) t + koszulSign i (j + k + l) • br (br (br y z) t) x +
      koszulSign (i + j) (k + l) • br (br (br z t) x) y +
      koszulSign (i + j + k) l • br (br (br t x) y) z)

theorem superSagleDefectHom_def (i j k l : ZMod 2) (br : M →ₗ[R] M →ₗ[R] M) (x y z t : M) :
    superSagleDefectHom i j k l br x y z t =
      koszulSign j k • br (br x z) (br y t) -
        (br (br (br x y) z) t + koszulSign i (j + k + l) • br (br (br y z) t) x +
          koszulSign (i + j) (k + l) • br (br (br z t) x) y +
          koszulSign (i + j + k) l • br (br (br t x) y) z) := rfl

@[simp, grind =]
theorem superSagleDefectHom_apply (i j k l : ZMod 2) (br : M →ₗ[R] M →ₗ[R] M) (x y z t : M) :
    superSagleDefectHom i j k l br x y z t =
      koszulSign j k • br (br x z) (br y t) -
        (br (br (br x y) z) t + koszulSign i (j + k + l) • br (br (br y z) t) x +
          koszulSign (i + j) (k + l) • br (br (br z t) x) y +
          koszulSign (i + j + k) l • br (br (br t x) y) z) := rfl

/-- Graded four-variable Sagle defect extending `superSagleDefectHom` via homogeneous projections
`proj ℳ`. -/
def superSagleDefect (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]
    (br : M →ₗ[R] M →ₗ[R] M) (x y z t : M) : M :=
  ∑ i : ZMod 2, ∑ j : ZMod 2, ∑ k : ZMod 2, ∑ l : ZMod 2,
    superSagleDefectHom i j k l br (proj ℳ i x) (proj ℳ j y) (proj ℳ k z) (proj ℳ l t)

theorem superSagleDefect_def (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]
    (br : M →ₗ[R] M →ₗ[R] M) (x y z t : M) :
    superSagleDefect ℳ br x y z t =
      ∑ i : ZMod 2, ∑ j : ZMod 2, ∑ k : ZMod 2, ∑ l : ZMod 2,
        superSagleDefectHom i j k l br (proj ℳ i x) (proj ℳ j y) (proj ℳ k z) (proj ℳ l t) := rfl

/-- Evaluation of `superSagleDefect ℳ br` on homogeneous arguments. -/
theorem superSagleDefect_apply_of_mem (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]
    (br : M →ₗ[R] M →ₗ[R] M) {i j k l : ZMod 2} {x y z t : M}
    (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) (ht : t ∈ ℳ l) :
    superSagleDefect ℳ br x y z t = superSagleDefectHom i j k l br x y z t := by
  rw [superSagleDefect_def]
  rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [proj_of_mem_ne ℳ hx hi'.symm]) (by simp),
    Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [proj_of_mem_ne ℳ hy hj'.symm]) (by simp),
    Finset.sum_eq_single k (fun k' _ hk' ↦ by simp [proj_of_mem_ne ℳ hz hk'.symm]) (by simp),
    Finset.sum_eq_single l (fun l' _ hl' ↦ by simp [proj_of_mem_ne ℳ ht hl'.symm]) (by simp),
    proj_of_mem_same ℳ hx, proj_of_mem_same ℳ hy, proj_of_mem_same ℳ hz, proj_of_mem_same ℳ ht]

/-- A bilinear map `br : M →ₗ[R] M →ₗ[R] M` is a *Malcev superbracket* on `(M, ℳ)` if it is even,
super-skew-symmetric, and satisfies the Koszul-signed Sagle four-variable identity on homogeneous
elements. -/
def IsMalcevSuperBracket (ℳ : ZMod 2 → Submodule R M) (br : M →ₗ[R] M →ₗ[R] M) : Prop :=
  IsHomogeneousBilinearMap ℳ 0 br ∧ IsSuperSkewBilin ℳ br ∧
    ∀ ⦃i j k l : ZMod 2⦄ ⦃x y z t : M⦄,
      x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k → t ∈ ℳ l → superSagleDefectHom i j k l br x y z t = 0

theorem isMalcevSuperBracket_def (ℳ : ZMod 2 → Submodule R M) (br : M →ₗ[R] M →ₗ[R] M) :
    IsMalcevSuperBracket ℳ br =
      (IsHomogeneousBilinearMap ℳ 0 br ∧ IsSuperSkewBilin ℳ br ∧
        ∀ ⦃i j k l : ZMod 2⦄ ⦃x y z t : M⦄,
          x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k → t ∈ ℳ l →
            superSagleDefectHom i j k l br x y z t = 0) := rfl

@[simp, grind =] theorem isMalcevSuperBracket_iff {ℳ : ZMod 2 → Submodule R M}
    {br : M →ₗ[R] M →ₗ[R] M} :
    IsMalcevSuperBracket ℳ br ↔
      IsHomogeneousBilinearMap ℳ 0 br ∧ IsSuperSkewBilin ℳ br ∧
        ∀ (i j k l : ZMod 2) (x y z t : M),
          x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k → t ∈ ℳ l →
            superSagleDefectHom i j k l br x y z t = 0 :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun _ _ _ _ _ _ _ _ hx hy hz ht ↦ h3 hx hy hz ht⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun _ _ _ _ _ _ _ _ hx hy hz ht ↦ h3 _ _ _ _ _ _ _ _ hx hy hz ht⟩⟩

private lemma superSagleDefectHom_add_1 (i j k l : ZMod 2) (br : M →ₗ[R] M →ₗ[R] M)
    (x₁ x₂ y z t : M) :
    superSagleDefectHom i j k l br (x₁ + x₂) y z t =
      superSagleDefectHom i j k l br x₁ y z t + superSagleDefectHom i j k l br x₂ y z t := by
  simp only [superSagleDefectHom_apply, map_add, LinearMap.add_apply, smul_add]; abel

private lemma superSagleDefectHom_add_2 (i j k l : ZMod 2) (br : M →ₗ[R] M →ₗ[R] M)
    (x y₁ y₂ z t : M) :
    superSagleDefectHom i j k l br x (y₁ + y₂) z t =
      superSagleDefectHom i j k l br x y₁ z t + superSagleDefectHom i j k l br x y₂ z t := by
  simp only [superSagleDefectHom_apply, map_add, LinearMap.add_apply, smul_add]; abel

private lemma superSagleDefectHom_add_3 (i j k l : ZMod 2) (br : M →ₗ[R] M →ₗ[R] M)
    (x y z₁ z₂ t : M) :
    superSagleDefectHom i j k l br x y (z₁ + z₂) t =
      superSagleDefectHom i j k l br x y z₁ t + superSagleDefectHom i j k l br x y z₂ t := by
  simp only [superSagleDefectHom_apply, map_add, LinearMap.add_apply, smul_add]; abel

private lemma superSagleDefectHom_add_4 (i j k l : ZMod 2) (br : M →ₗ[R] M →ₗ[R] M)
    (x y z t₁ t₂ : M) :
    superSagleDefectHom i j k l br x y z (t₁ + t₂) =
      superSagleDefectHom i j k l br x y z t₁ + superSagleDefectHom i j k l br x y z t₂ := by
  simp only [superSagleDefectHom_apply, map_add, LinearMap.add_apply, smul_add]; abel

/-- When `ℳ` has a `DirectSum.Decomposition`, `IsMalcevSuperBracket` is equivalent to evenness,
super-skew-symmetry, and global vanishing of `superSagleDefect ℳ br`. -/
theorem isMalcevSuperBracket_iff_superSagleDefect_eq_zero (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℳ] {br : M →ₗ[R] M →ₗ[R] M} :
    IsMalcevSuperBracket ℳ br ↔
      IsHomogeneousBilinearMap ℳ 0 br ∧ IsSuperSkewBilin ℳ br ∧
        ∀ x y z t : M, superSagleDefect ℳ br x y z t = 0 := by
  rw [isMalcevSuperBracket_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h x y z t ↦ ?_, fun h i j k l x y z t hx hy hz ht ↦ ?_⟩
  · rw [← proj_zero_add_proj_one ℳ x, ← proj_zero_add_proj_one ℳ y,
      ← proj_zero_add_proj_one ℳ z, ← proj_zero_add_proj_one ℳ t]
    simp only [superSagleDefect_def, map_add, superSagleDefectHom_add_1, superSagleDefectHom_add_2,
      superSagleDefectHom_add_3, superSagleDefectHom_add_4, Finset.sum_add_distrib]
    have hzero : ∀ (a b c d : ZMod 2),
        (∑ i : ZMod 2, ∑ j : ZMod 2, ∑ k : ZMod 2, ∑ l : ZMod 2,
          superSagleDefectHom i j k l br (proj ℳ i (proj ℳ a x)) (proj ℳ j (proj ℳ b y))
            (proj ℳ k (proj ℳ c z)) (proj ℳ l (proj ℳ d t))) = 0 := fun a b c d ↦ by
      rw [← superSagleDefect_def,
        superSagleDefect_apply_of_mem ℳ br (proj_mem ℳ a x) (proj_mem ℳ b y) (proj_mem ℳ c z)
          (proj_mem ℳ d t)]
      exact h a b c d _ _ _ _ (proj_mem ℳ a x) (proj_mem ℳ b y) (proj_mem ℳ c z) (proj_mem ℳ d t)
    simp only [hzero, add_zero]
  · rw [← superSagleDefect_apply_of_mem ℳ br hx hy hz ht]; exact h x y z t

/-- Every even, super-skew-symmetric bracket satisfying the homogeneous super-Jacobi identity
satisfies the Koszul-signed Sagle identity over any commutative ring `R`. -/
theorem superSagleDefectHom_eq_zero_of_superJacobi {ℳ : ZMod 2 → Submodule R M}
    {br : M →ₗ[R] M →ₗ[R] M} (heven : IsHomogeneousBilinearMap ℳ 0 br)
    (hskew : IsSuperSkewBilin ℳ br)
    (hjac : ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : M⦄,
      x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k → superJacobiatorHom i j k br x y z = 0)
    {i j k l : ZMod 2} {x y z t : M}
    (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) (ht : t ∈ ℳ l) :
    superSagleDefectHom i j k l br x y z t = 0 := by
  have hxz : br x z ∈ ℳ (i + k) := by simpa only [add_zero] using heven hx hz
  have hyz : br y z ∈ ℳ (j + k) := by simpa only [add_zero] using heven hy hz
  have htx : br t x ∈ ℳ (l + i) := by simpa only [add_zero] using heven ht hx
  have hleib : ∀ {p q r : ZMod 2} {a b c : M}, a ∈ ℳ p → b ∈ ℳ q → c ∈ ℳ r →
      br a (br b c) = br (br a b) c + koszulSign p q • br b (br a c) :=
    fun {p q r a b c} ha hb hc ↦ by
      have hj := congrArg (koszulSign p r • ·)
        (superJacobiatorHom_eq_jacobi_diff_of_isSuperSkew heven hskew ha hb hc)
      rw [hjac ha hb hc, smul_zero, smul_smul, koszulSign_mul_self, one_smul] at hj
      calc br a (br b c) = br a (br b c) + 0 := (add_zero _).symm
        _ = br (br a b) c + koszulSign p q • br b (br a c) := by rw [hj]; abel
  have hL : koszulSign j k • br (br x z) (br y t) =
      koszulSign j k • br (br (br x z) y) t - koszulSign j (k + l) • br (br (br x z) t) y := by
    rw [hleib hxz hy ht,
      hskew hy (by simpa only [add_zero] using heven hxz ht : br (br x z) t ∈ ℳ (i + k + l))]
    simp only [smul_add, smul_neg, smul_smul]
    have hs : koszulSign j k * (koszulSign (i + k) j * koszulSign j (i + k + l)) =
        koszulSign j (k + l) := by
      simp only [koszulSign_add_left, koszulSign_add_right, koszulSign_comm i j,
        koszulSign_comm k j]
      have hsq1 : koszulSign j i * koszulSign j i = 1 := koszulSign_mul_self j i
      have hsq2 : koszulSign j k * koszulSign j k = 1 := koszulSign_mul_self j k
      calc koszulSign j k * ((koszulSign j i * koszulSign j k) *
            (koszulSign j i * koszulSign j k * koszulSign j l))
          = (koszulSign j i * koszulSign j i) * (koszulSign j k * koszulSign j k) *
              (koszulSign j k * koszulSign j l) := by ac_rfl
        _ = koszulSign j k * koszulSign j l := by rw [hsq1, hsq2, one_mul, one_mul]
    rw [hs, sub_eq_add_neg]
  have h12_inner : br (br x y) z - koszulSign j k • br (br x z) y =
      -(koszulSign i (j + k) • br (br y z) x) := by
    have hj := congrArg (koszulSign i k • ·) (hjac hx hy hz)
    rw [smul_zero, superJacobiatorHom_apply, smul_add, smul_add, hskew hz hx, map_neg,
      LinearMap.neg_apply, map_units_smul, units_smul_linearMap_apply] at hj
    simp only [smul_neg, smul_smul, koszulSign_mul_self, one_smul] at hj
    rw [koszulSign_comm k i, mul_left_comm (koszulSign i k), koszulSign_mul_self, mul_one,
      ← koszulSign_add_right] at hj
    exact eq_of_sub_eq_zero (by rw [← hj]; abel_nf)
  have h12 : br (br (br x y) z) t - koszulSign j k • br (br (br x z) y) t +
      koszulSign i (j + k + l) • br (br (br y z) t) x =
      -(koszulSign (i + j + k) l • br (br t x) (br y z)) := by
    have hstep1 : br (br (br x y) z) t - koszulSign j k • br (br (br x z) y) t =
        -(koszulSign i (j + k) • br (br (br y z) x) t) := by
      have hmap := congrArg (fun u ↦ br u t) h12_inner
      simpa only [map_sub, LinearMap.sub_apply, map_neg, LinearMap.neg_apply, map_units_smul,
        units_smul_linearMap_apply] using hmap
    have hj := congrArg ((koszulSign (j + k) i * koszulSign i l) • ·) (hjac hyz ht hx)
    rw [smul_zero, superJacobiatorHom_apply, smul_add, smul_add, hskew hx hyz, map_neg,
      LinearMap.neg_apply, map_units_smul, units_smul_linearMap_apply] at hj
    simp only [smul_neg, smul_smul] at hj
    have hs_a : koszulSign (j + k) i * koszulSign i l * koszulSign (j + k) i = koszulSign i l := by
      rw [mul_right_comm, koszulSign_mul_self, one_mul]
    have hs_b :
        koszulSign (j + k) i * koszulSign i l * (koszulSign l i * koszulSign i (j + k)) = 1 := by
      rw [koszulSign_comm l i, koszulSign_comm i (j + k)]
      calc koszulSign (j + k) i * koszulSign i l * (koszulSign i l * koszulSign (j + k) i)
          = (koszulSign (j + k) i * koszulSign (j + k) i) * (koszulSign i l * koszulSign i l) := by
              ac_rfl
        _ = 1 := by rw [koszulSign_mul_self, koszulSign_mul_self, mul_one]
    rw [hs_a, hs_b, one_smul] at hj
    have hj' : koszulSign i l • br (br (br y z) t) x - br (br (br y z) x) t =
        -((koszulSign (j + k) i * koszulSign i l * koszulSign (j + k) l) •
          br (br t x) (br y z)) :=
      eq_of_sub_eq_zero (by rw [← hj]; abel)
    have hmul := congrArg (koszulSign i (j + k) • ·) hj'
    have hs_c :
        koszulSign i (j + k) * (koszulSign (j + k) i * koszulSign i l * koszulSign (j + k) l) =
          koszulSign (i + j + k) l := by
      simp only [koszulSign_add_left, koszulSign_add_right]
      rw [koszulSign_comm j i, koszulSign_comm k i]
      calc (koszulSign i j * koszulSign i k) *
            ((koszulSign i j * koszulSign i k) * koszulSign i l * (koszulSign j l * koszulSign k l))
          = (koszulSign i j * koszulSign i j) * (koszulSign i k * koszulSign i k) *
              (koszulSign i l * koszulSign j l * koszulSign k l) := by ac_rfl
        _ = koszulSign i l * koszulSign j l * koszulSign k l := by
            rw [koszulSign_mul_self, koszulSign_mul_self, one_mul, one_mul]
    rw [smul_sub, smul_neg, smul_smul, smul_smul, ← koszulSign_add_right i (j + k) l, hs_c]
      at hmul
    rw [hstep1, ← hmul]; abel
  have h34_inner : koszulSign i (k + l) • br (br z t) x + br (br x z) t =
      -((koszulSign k l * koszulSign l i) • br (br t x) z) := by
    have hj := congrArg (koszulSign l i • ·) (hjac hz ht hx)
    rw [smul_zero, superJacobiatorHom_apply, smul_add, smul_add] at hj
    simp only [smul_smul, koszulSign_mul_self, one_smul] at hj
    rw [koszulSign_comm l i, koszulSign_comm k i, ← koszulSign_add_right, add_comm l k,
      mul_comm (koszulSign i l), koszulSign_comm i l] at hj
    exact eq_of_sub_eq_zero (by rw [← hj]; abel)
  have h34 : koszulSign (i + j) (k + l) • br (br (br z t) x) y +
      koszulSign j (k + l) • br (br (br x z) t) y +
      koszulSign (i + j + k) l • br (br (br t x) y) z =
      koszulSign (i + j + k) l • br (br t x) (br y z) := by
    have hmap := congrArg (fun u ↦ koszulSign j (k + l) • br u y) h34_inner
    simp only [map_add, LinearMap.add_apply, map_neg, LinearMap.neg_apply, map_units_smul,
      units_smul_linearMap_apply, smul_add, smul_neg, smul_smul] at hmap
    rw [← koszulSign_add_left j i (k + l), add_comm j i] at hmap
    have hj := congrArg (koszulSign (l + i) k • ·) (hjac htx hy hz)
    rw [smul_zero, superJacobiatorHom_apply, smul_add, smul_add, hskew hyz htx, hskew hz htx,
      map_neg, LinearMap.neg_apply, map_units_smul, units_smul_linearMap_apply] at hj
    simp only [smul_neg, smul_smul, koszulSign_mul_self, one_smul] at hj
    have hs1 : koszulSign (l + i) k * (koszulSign (l + i) j * koszulSign (j + k) (l + i)) = 1 := by
      rw [koszulSign_add_left j k (l + i), koszulSign_comm j (l + i), koszulSign_comm k (l + i)]
      calc koszulSign (l + i) k * (koszulSign (l + i) j *
            (koszulSign (l + i) j * koszulSign (l + i) k))
          = (koszulSign (l + i) k * koszulSign (l + i) k) *
              (koszulSign (l + i) j * koszulSign (l + i) j) := by ac_rfl
        _ = 1 := by rw [koszulSign_mul_self, koszulSign_mul_self, mul_one]
    have hs2 : koszulSign (l + i) k * (koszulSign j k * koszulSign k (l + i)) = koszulSign j k := by
      rw [← mul_assoc, mul_right_comm, koszulSign_comm k (l + i), koszulSign_mul_self, one_mul]
    rw [hs1, hs2, one_smul] at hj
    have hj' : br (br (br t x) y) z - koszulSign j k • br (br (br t x) z) y =
        br (br t x) (br y z) := eq_of_sub_eq_zero (by rw [← hj]; abel)
    have hmul := congrArg (koszulSign (i + j + k) l • ·) hj'
    have hs3 : koszulSign (i + j + k) l * koszulSign j k =
        koszulSign j (k + l) * (koszulSign k l * koszulSign l i) := by
      simp only [koszulSign_add_left, koszulSign_add_right]
      rw [koszulSign_comm l i]
      ac_rfl
    rw [smul_sub, smul_smul, hs3, sub_eq_add_neg, ← hmap] at hmul
    rw [← hmul]; abel
  have hcomb := congrArg₂ (· + ·) h12 h34
  rw [neg_add_cancel] at hcomb
  rw [superSagleDefectHom_apply, hL]
  calc koszulSign j k • br (br (br x z) y) t - koszulSign j (k + l) • br (br (br x z) t) y -
        (br (br (br x y) z) t + koszulSign i (j + k + l) • br (br (br y z) t) x +
          koszulSign (i + j) (k + l) • br (br (br z t) x) y +
          koszulSign (i + j + k) l • br (br (br t x) y) z)
      = (koszulSign j k • br (br (br x z) y) t - koszulSign j (k + l) • br (br (br x z) t) y -
          (br (br (br x y) z) t + koszulSign i (j + k + l) • br (br (br y z) t) x +
            koszulSign (i + j) (k + l) • br (br (br z t) x) y +
            koszulSign (i + j + k) l • br (br (br t x) y) z)) +
          ((br (br (br x y) z) t - koszulSign j k • br (br (br x z) y) t +
              koszulSign i (j + k + l) • br (br (br y z) t) x) +
            (koszulSign (i + j) (k + l) • br (br (br z t) x) y +
              koszulSign j (k + l) • br (br (br x z) t) y +
              koszulSign (i + j + k) l • br (br (br t x) y) z)) := by rw [hcomb, add_zero]
    _ = 0 := by abel

/-- Every even, super-skew-symmetric bracket satisfying the super-Jacobi identity is a Malcev
superbracket over any commutative ring `R`. -/
theorem isMalcevSuperBracket_of_superJacobi {ℳ : ZMod 2 → Submodule R M}
    {br : M →ₗ[R] M →ₗ[R] M} (heven : IsHomogeneousBilinearMap ℳ 0 br)
    (hskew : IsSuperSkewBilin ℳ br)
    (hjac : ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : M⦄,
      x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k → superJacobiatorHom i j k br x y z = 0) :
    IsMalcevSuperBracket ℳ br :=
  ⟨heven, hskew, fun _ _ _ _ _ _ _ _ hx hy hz ht ↦
    superSagleDefectHom_eq_zero_of_superJacobi heven hskew hjac hx hy hz ht⟩

end JacobiatorAndSagle

/-- Every `LieSuperalgebra R ℒ` bracket is a Malcev superbracket. -/
theorem _root_.LieSuperalgebra.isMalcevSuperBracket {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ] :
    IsMalcevSuperBracket ℒ (LieSuperalgebra.bracket ℒ) :=
  isMalcevSuperBracket_of_superJacobi
    (LieSuperalgebra.isHomogeneousBilinearMap_zero_bracket ℒ)
    (fun _ _ _ _ hx hy ↦ LieSuperalgebra.bracket_skew hx hy)
    fun i j k x y z hx hy hz ↦ by
      rw [superJacobiatorHom_eq_jacobi_diff_of_isSuperSkew
          (LieSuperalgebra.isHomogeneousBilinearMap_zero_bracket ℒ)
          (fun _ _ _ _ hx' hy' ↦ LieSuperalgebra.bracket_skew hx' hy') hx hy hz,
        LieSuperalgebra.bracket_jacobi z hx hy]
      simp

end Superalgebra
