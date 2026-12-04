module

public import PaperLib.Algebra.Superalgebra.SemiAlternative.Cocycle

/-!
# Separation, Non-Vacuity, and Characteristic-`3` Sharpness Witnesses

Concrete `Nontrivial` families separating every step of the superalgebra inclusion chain and
witnessing characteristic sharpness and cocycle reconstruction:

1. `dualGrassmannMul R`: associative, supercommutative, and nonzero `IsPermSuper` on `R × R`.
2. `rightDropMul R`: `IsAssociativeSuper` yet neither `IsPermSuper` nor `IsSuperCommutativeMul`.
3. `s14Mul R`: `IsAssosymmetricSuper` yet non-associative, plus a nonzero `SuperSemiAltCocycle`
   witness over any nontrivial commutative ring `R` in which `2` is invertible via
   `jordanSuperProd_mem_superSemiAltCocycle`.
4. `cyclicFiveMul R`: `IsSemiAlternativeSuper` everywhere, non-assosymmetric when `Nontrivial R`,
   non-Lie-admissible when `(3 : R) ≠ 0`, and Lie-admissible over `ZMod 3`.
5. `charThreeSuperCommMul`: `IsSuperCommutativeMul ∧ IsSemiAlternativeSuper ∧ ¬ IsAssociativeSuper`
   over `ZMod 3`.
6. `a05Bracket R`: `(1, 2)`-graded `IsMalcevSuperBracket` everywhere, non-Lie when `(2 : R) ≠ 0`.
7. `nonMalcevSkewBracket R`: even super-skew bracket failing Sagle's identity when `Nontrivial R`.

## Main declarations

- `Superalgebra.dualGrassmannMul`, `Superalgebra.dualGrassmannMul_isPermSuper`
- `Superalgebra.rightDropMul`, `Superalgebra.rightDropMul_isAssociativeSuper_not_isPermSuper`
- `Superalgebra.s14Mul`, `Superalgebra.s14Mul_isAssosymmetricSuper_not_isAssociativeSuper`,
  `Superalgebra.s14Mul_jordanSuperProd_mem_superSemiAltCocycle`
- `Superalgebra.cyclicFiveMul`,
  `Superalgebra.cyclicFiveMul_isSemiAlternativeSuper_not_isAssosymmetricSuper`,
  `Superalgebra.cyclicFiveMul_not_isLieAdmissibleSuper`,
  `Superalgebra.cyclicFiveMul_zmod3_sharpness`
- `Superalgebra.charThreeSuperCommMul`, `Superalgebra.charThreeSuperCommMul_sharpness`
- `Superalgebra.a05Bracket`, `Superalgebra.a05Bracket_isMalcevSuperBracket`
- `Superalgebra.nonMalcevSkewBracket`, `Superalgebra.nonMalcevSkewBracket_not_isMalcevSuperBracket`
-/

@[expose] public section

namespace Superalgebra

/-! ### 5. Non-vacuity, separation, and characteristic-`3` sharpness witnesses -/

section Witnesses

private lemma isHomogeneous_prodGrading_zero {R A : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] (mul : (R × A) →ₗ[R] (R × A) →ₗ[R] (R × A))
    (h00 : ∀ a₁ a₂ : R, (mul (a₁, 0) (a₂, 0)).2 = 0)
    (h01 : ∀ (a₁ : R) (b₂ : A), (mul (a₁, 0) (0, b₂)).1 = 0)
    (h10 : ∀ (b₁ : A) (a₂ : R), (mul (0, b₁) (a₂, 0)).1 = 0)
    (h11 : ∀ b₁ b₂ : A, (mul (0, b₁) (0, b₂)).2 = 0) :
    IsHomogeneousBilinearMap (prodGrading R R A) 0 mul := by
  intro i j x y hx hy
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · rw [show (0 : ZMod 2) + 0 + 0 = 0 by decide, mem_prodGrading_zero_iff]
    rw [mem_prodGrading_zero_iff] at hx hy
    rw [show x = (x.1, 0) from Prod.ext rfl hx, show y = (y.1, 0) from Prod.ext rfl hy]
    exact h00 _ _
  · rw [show (0 : ZMod 2) + 1 + 0 = 1 by decide, mem_prodGrading_one_iff]
    rw [mem_prodGrading_zero_iff] at hx
    rw [mem_prodGrading_one_iff] at hy
    rw [show x = (x.1, 0) from Prod.ext rfl hx, show y = (0, y.2) from Prod.ext hy rfl]
    exact h01 _ _
  · rw [show (1 : ZMod 2) + 0 + 0 = 1 by decide, mem_prodGrading_one_iff]
    rw [mem_prodGrading_one_iff] at hx
    rw [mem_prodGrading_zero_iff] at hy
    rw [show x = (0, x.2) from Prod.ext hx rfl, show y = (y.1, 0) from Prod.ext rfl hy]
    exact h10 _ _
  · rw [show (1 : ZMod 2) + 1 + 0 = 0 by decide, mem_prodGrading_zero_iff]
    rw [mem_prodGrading_one_iff] at hx hy
    rw [show x = (0, x.2) from Prod.ext hx rfl, show y = (0, y.2) from Prod.ext hy rfl]
    exact h11 _ _

/-- Dual Grassmann product on `R × R` (graded by `prodGrading R R R`):
`(a₁, b₁) * (a₂, b₂) = (a₁ * a₂, a₁ * b₂ + b₁ * a₂)`, associative and supercommutative. -/
def dualGrassmannMul (R : Type*) [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y ↦ (x.1 * y.1, x.1 * y.2 + x.2 * y.1))
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)

@[simp, grind =] theorem dualGrassmannMul_apply (R : Type*) [CommRing R] (x y : R × R) :
    dualGrassmannMul R x y = (x.1 * y.1, x.1 * y.2 + x.2 * y.1) := rfl

/-- Over any commutative ring `R`, `dualGrassmannMul R` is associative, supercommutative, and a
nonzero (when `R` is nontrivial) perm superalgebra. -/
theorem dualGrassmannMul_isPermSuper (R : Type*) [CommRing R] [Nontrivial R] :
    IsPermSuper (prodGrading R R R) (dualGrassmannMul R) ∧
      IsSuperCommutativeMul (prodGrading R R R) (dualGrassmannMul R) ∧
      dualGrassmannMul R (1, 0) (0, 1) ≠ 0 := by
  have heven : IsHomogeneousBilinearMap (prodGrading R R R) 0 (dualGrassmannMul R) :=
    isHomogeneous_prodGrading_zero (dualGrassmannMul R)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hass : IsAssociativeSuper (prodGrading R R R) (dualGrassmannMul R) :=
    ⟨heven, fun x y z ↦ Prod.ext (by simp; ring) (by simp; ring)⟩
  have hcomm : IsSuperCommutativeMul (prodGrading R R R) (dualGrassmannMul R) := by
    refine ⟨heven, fun i j x y hx hy ↦ ?_⟩
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp [mul_comm, add_comm]
    · simp [mul_comm, add_comm]
    · simp [mul_comm, add_comm]
    · simp only [mem_prodGrading_one_iff] at hx hy
      simp [hx, hy]
  refine ⟨IsPermSuper.of_isAssociativeSuper_of_isSuperCommutativeMul hass hcomm, hcomm, ?_⟩
  intro h
  have h10 : (1 : R) = 0 := by simpa using congrArg Prod.snd h
  exact one_ne_zero h10

/-- Left-first projection product `(a₁, b₁) * (a₂, b₂) = (a₁ * a₂, b₁ * a₂)` on
`(R × R, prodGrading R R R)`: associative yet not a perm superalgebra. -/
def rightDropMul (R : Type*) [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y ↦ (x.1 * y.1, x.2 * y.1))
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)

@[simp, grind =] theorem rightDropMul_apply (R : Type*) [CommRing R] (x y : R × R) :
    rightDropMul R x y = (x.1 * y.1, x.2 * y.1) := rfl

/-- Over any nontrivial commutative ring `R`, `rightDropMul R` is associative (hence assosymmetric,
semi-alternative, and Lie-admissible) yet neither a perm superalgebra nor supercommutative. -/
theorem rightDropMul_isAssociativeSuper_not_isPermSuper (R : Type*) [CommRing R] [Nontrivial R] :
    IsAssociativeSuper (prodGrading R R R) (rightDropMul R) ∧
      ¬ IsPermSuper (prodGrading R R R) (rightDropMul R) ∧
      ¬ IsSuperCommutativeMul (prodGrading R R R) (rightDropMul R) := by
  have heven : IsHomogeneousBilinearMap (prodGrading R R R) 0 (rightDropMul R) :=
    isHomogeneous_prodGrading_zero (rightDropMul R)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  refine ⟨⟨heven, fun x y z ↦ Prod.ext (by simp; ring) (by simp; ring)⟩, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm := h.2 (1, 0) (by simp : ((1 : R), (0 : R)) ∈ prodGrading R R R 0)
      (by simp : ((0 : R), (1 : R)) ∈ prodGrading R R R 1)
    have h01 : (0 : R) = 1 := by simpa using congrArg Prod.snd hm
    exact zero_ne_one h01
  · have hm := h.2 (by simp : ((0 : R), (1 : R)) ∈ prodGrading R R R 1)
      (by simp : ((1 : R), (0 : R)) ∈ prodGrading R R R 0)
    have h10 : (1 : R) = 0 := by simpa using congrArg Prod.snd hm
    exact one_ne_zero h10

/-- Non-associative assosymmetric product `(a₁, b₁) * (a₂, b₂) = (a₁ * b₂ + b₁ * b₂, b₁ * b₂)` on
`(R × R, purelyEvenGrading R (R × R))`, modeled on `S₁₄` of type `(2, 1)`. -/
def s14Mul (R : Type*) [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y ↦ (x.1 * y.2 + x.2 * y.2, x.2 * y.2))
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)

@[simp, grind =] theorem s14Mul_apply (R : Type*) [CommRing R] (x y : R × R) :
    s14Mul R x y = (x.1 * y.2 + x.2 * y.2, x.2 * y.2) := rfl

/-- Over any nontrivial commutative ring `R`, `s14Mul R` is assosymmetric (hence semi-alternative
and Lie-admissible) yet not associative. -/
theorem s14Mul_isAssosymmetricSuper_not_isAssociativeSuper (R : Type*) [CommRing R] [Nontrivial R] :
    IsAssosymmetricSuper (purelyEvenGrading R (R × R)) (s14Mul R) ∧
      ¬ IsAssociativeSuper (purelyEvenGrading R (R × R)) (s14Mul R) := by
  have hassoc : ∀ x y z : R × R,
      LinearMap.mulAssociator (s14Mul R) x y z = (x.2 * y.2 * z.2, 0) := fun x y z ↦ by
    ext <;> simp [LinearMap.mulAssociator_apply] <;> ring
  refine ⟨⟨isHomogeneousBilinearMap_zero_purelyEvenGrading _, fun i j k x y z hx hy hz ↦ ?_⟩,
      fun h ↦ ?_⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl
    · simp only [hassoc, koszulSign_zero_left, one_smul]; constructor <;> ext <;> simp <;> ring
    all_goals simp_all
  · have h10 : (1 : R) = 0 := by simpa using congrArg Prod.fst (h.2 (0, 1) (0, 1) (0, 1))
    exact one_ne_zero h10

/-- Non-vacuity witness for `SuperSemiAltCocycle`: over any nontrivial commutative ring `R` in
which `2` is invertible, the Jordan superproduct of `s14Mul R` is a nonzero element of
`SuperSemiAltCocycle (purelyEvenGrading R _) (superComm _ (s14Mul R))`. -/
theorem s14Mul_jordanSuperProd_mem_superSemiAltCocycle (R : Type*) [CommRing R] [Nontrivial R]
    [Invertible (2 : R)] :
    jordanSuperProd (purelyEvenGrading R (R × R)) (s14Mul R) ∈
        SuperSemiAltCocycle (purelyEvenGrading R (R × R))
          (superComm (purelyEvenGrading R (R × R)) (s14Mul R)) ∧
      jordanSuperProd (purelyEvenGrading R (R × R)) (s14Mul R) ≠ 0 := by
  have hmem : jordanSuperProd (purelyEvenGrading R (R × R)) (s14Mul R) ∈
      SuperSemiAltCocycle (purelyEvenGrading R (R × R))
        (superComm (purelyEvenGrading R (R × R)) (s14Mul R)) :=
    jordanSuperProd_mem_superSemiAltCocycle _
      (s14Mul_isAssosymmetricSuper_not_isAssociativeSuper R).1.isSemiAlternativeSuper
  refine ⟨hmem, fun h0 ↦ ?_⟩
  have hev := LinearMap.congr_fun (LinearMap.congr_fun h0 (0, 1)) (0, 1)
  rw [jordanSuperProd_apply_of_mem _ _ (mem_purelyEvenGrading_zero R (R × R) (0, 1))
    (mem_purelyEvenGrading_zero R (R × R) (0, 1)), koszulSign_zero_left, one_smul,
    LinearMap.zero_apply, LinearMap.zero_apply] at hev
  have h11 : s14Mul R (0, 1) (0, 1) = ((1 : R), (1 : R)) := by
    ext <;> simp [s14Mul_apply]
  rw [h11, ← two_smul R ((1 : R), (1 : R)), smul_smul, invOf_mul_self, one_smul] at hev
  exact one_ne_zero (congrArg Prod.fst hev)

/-- Five-step cyclic multiplication on `(Fin 3 → R) × (Fin 3 → R) × R` (purely even):
`(v₁, u₁, w₁) * (v₂, u₂, w₂) = (0, ![v₁ 1 * v₂ 2, v₁ 2 * v₂ 0, v₁ 0 * v₂ 1], ∑ i, u₁ i * v₂ i)`.
Over any commutative ring `R`, its associator is `(0, 0, v₁ 1 * v₂ 2 * v₃ 0 + v₁ 2 * v₂ 0 * v₃ 1 +
v₁ 0 * v₂ 1 * v₃ 2)`, making it semi-alternative everywhere, non-assosymmetric when `R` is
nontrivial, non-Lie-admissible when `(3 : R) ≠ 0`, and Lie-admissible over `ZMod 3` (witnessing
sharpness of `[Invertible (3 : R)]`). -/
def cyclicFiveMul (R : Type*) [CommRing R] :
    ((Fin 3 → R) × (Fin 3 → R) × R) →ₗ[R]
      ((Fin 3 → R) × (Fin 3 → R) × R) →ₗ[R]
      ((Fin 3 → R) × (Fin 3 → R) × R) :=
  LinearMap.mk₂ R
    (fun x y ↦
      (0, ![x.1 1 * y.1 2, x.1 2 * y.1 0, x.1 0 * y.1 1],
        x.2.1 0 * y.1 0 + x.2.1 1 * y.1 1 + x.2.1 2 * y.1 2))
    (fun _ _ _ ↦ Prod.ext (by simp)
      (Prod.ext (by ext i; fin_cases i <;> simp <;> ring) (by simp; ring)))
    (fun _ _ _ ↦ Prod.ext (by simp)
      (Prod.ext (by ext i; fin_cases i <;> simp <;> ring) (by simp; ring)))
    (fun _ _ _ ↦ Prod.ext (by simp)
      (Prod.ext (by ext i; fin_cases i <;> simp <;> ring) (by simp; ring)))
    (fun _ _ _ ↦ Prod.ext (by simp)
      (Prod.ext (by ext i; fin_cases i <;> simp <;> ring) (by simp; ring)))

@[simp, grind =] theorem cyclicFiveMul_apply (R : Type*) [CommRing R]
    (x y : (Fin 3 → R) × (Fin 3 → R) × R) :
    cyclicFiveMul R x y =
      (0, ![x.1 1 * y.1 2, x.1 2 * y.1 0, x.1 0 * y.1 1],
        x.2.1 0 * y.1 0 + x.2.1 1 * y.1 1 + x.2.1 2 * y.1 2) := rfl

private lemma mulAssociator_cyclicFiveMul (R : Type*) [CommRing R]
    (x y z : (Fin 3 → R) × (Fin 3 → R) × R) :
    LinearMap.mulAssociator (cyclicFiveMul R) x y z =
      (0, 0, x.1 1 * y.1 2 * z.1 0 + x.1 2 * y.1 0 * z.1 1 + x.1 0 * y.1 1 * z.1 2) := by
  refine Prod.ext (by simp [LinearMap.mulAssociator_apply])
    (Prod.ext (by ext i; fin_cases i <;> simp [LinearMap.mulAssociator_apply]) ?_)
  simp [LinearMap.mulAssociator_apply]

/-- `cyclicFiveMul R` is semi-alternative over every commutative ring `R`, and not assosymmetric
whenever `R` is nontrivial. -/
theorem cyclicFiveMul_isSemiAlternativeSuper_not_isAssosymmetricSuper (R : Type*) [CommRing R]
    [Nontrivial R] :
    IsSemiAlternativeSuper (purelyEvenGrading R _) (cyclicFiveMul R) ∧
      ¬ IsAssosymmetricSuper (purelyEvenGrading R _) (cyclicFiveMul R) := by
  refine ⟨⟨isHomogeneousBilinearMap_zero_purelyEvenGrading _, fun i j k x y z hx hy hz ↦ ?_⟩,
      fun h ↦ ?_⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl
    · rw [mulAssociator_cyclicFiveMul, mulAssociator_cyclicFiveMul, koszulSign_zero_left, one_smul]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      dsimp only; ring
    all_goals simp_all
  · let e₀ : (Fin 3 → R) × (Fin 3 → R) × R := (![1, 0, 0], 0, 0)
    let e₁ : (Fin 3 → R) × (Fin 3 → R) × R := (![0, 1, 0], 0, 0)
    let e₂ : (Fin 3 → R) × (Fin 3 → R) × R := (![0, 0, 1], 0, 0)
    have h1 := (h.2 (mem_purelyEvenGrading_zero R _ e₁) (mem_purelyEvenGrading_zero R _ e₂)
      (mem_purelyEvenGrading_zero R _ e₀)).1
    rw [mulAssociator_cyclicFiveMul, mulAssociator_cyclicFiveMul,
      koszulSign_zero_left, one_smul] at h1
    have h10 : (1 : R) = 0 := by simpa [e₀, e₁, e₂] using congrArg (fun p ↦ p.2.2) h1
    exact one_ne_zero h10

/-- When `(3 : R) ≠ 0`, `cyclicFiveMul R` is not Lie-admissible. -/
theorem cyclicFiveMul_not_isLieAdmissibleSuper (R : Type*) [CommRing R] (h3 : (3 : R) ≠ 0) :
    ¬ IsLieAdmissibleSuper (purelyEvenGrading R _) (cyclicFiveMul R) := by
  intro h
  let e₀ : (Fin 3 → R) × (Fin 3 → R) × R := (![1, 0, 0], 0, 0)
  let e₁ : (Fin 3 → R) × (Fin 3 → R) × R := (![0, 1, 0], 0, 0)
  let e₂ : (Fin 3 → R) × (Fin 3 → R) × R := (![0, 0, 1], 0, 0)
  have hJ := h.2 (mem_purelyEvenGrading_zero R _ e₁) (mem_purelyEvenGrading_zero R _ e₂)
    (mem_purelyEvenGrading_zero R _ e₀)
  rw [superJacobiatorHom_unnormSuperComm h.1 (mem_purelyEvenGrading_zero R _ e₁)
    (mem_purelyEvenGrading_zero R _ e₂) (mem_purelyEvenGrading_zero R _ e₀)] at hJ
  simp only [koszulSign_zero_right, one_smul, mul_one, mulAssociator_cyclicFiveMul] at hJ
  have hval := congrArg (fun p ↦ p.2.2) hJ
  have h3zero : (3 : R) = 0 := by
    rw [show (3 : R) = 1 + 1 + 1 by norm_num]
    simpa [e₀, e₁, e₂] using hval
  exact h3 h3zero

/-- Characteristic-`3` sharpness for the assosymmetric characterization: over `ZMod 3`,
`cyclicFiveMul (ZMod 3)` is both semi-alternative and Lie-admissible, yet not assosymmetric. -/
theorem cyclicFiveMul_zmod3_sharpness :
    IsSemiAlternativeSuper (purelyEvenGrading (ZMod 3) _) (cyclicFiveMul (ZMod 3)) ∧
      IsLieAdmissibleSuper (purelyEvenGrading (ZMod 3) _) (cyclicFiveMul (ZMod 3)) ∧
      ¬ IsAssosymmetricSuper (purelyEvenGrading (ZMod 3) _) (cyclicFiveMul (ZMod 3)) := by
  have hpair := cyclicFiveMul_isSemiAlternativeSuper_not_isAssosymmetricSuper (ZMod 3)
  refine ⟨hpair.1, ⟨hpair.1.1, fun i j k x y z hx hy hz ↦ ?_⟩, hpair.2⟩
  rcases eq_zero_or_eq_one i with rfl | rfl <;>
    rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl
  · rw [superJacobiatorHom_unnormSuperComm hpair.1.1 hx hy hz]
    simp only [koszulSign_zero_right, one_smul, mul_one, mulAssociator_cyclicFiveMul]
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    simp only [Prod.snd_sub, Prod.snd_add, Prod.snd_zero]
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [show (x.1 1 * y.1 2 * z.1 0 + x.1 2 * y.1 0 * z.1 1 + x.1 0 * y.1 1 * z.1 2) -
          (y.1 1 * x.1 2 * z.1 0 + y.1 2 * x.1 0 * z.1 1 + y.1 0 * x.1 1 * z.1 2) +
          (y.1 1 * z.1 2 * x.1 0 + y.1 2 * z.1 0 * x.1 1 + y.1 0 * z.1 1 * x.1 2) -
          (z.1 1 * y.1 2 * x.1 0 + z.1 2 * y.1 0 * x.1 1 + z.1 0 * y.1 1 * x.1 2) +
          (z.1 1 * x.1 2 * y.1 0 + z.1 2 * x.1 0 * y.1 1 + z.1 0 * x.1 1 * y.1 2) -
          (x.1 1 * z.1 2 * y.1 0 + x.1 2 * z.1 0 * y.1 1 + x.1 0 * z.1 1 * y.1 2) =
          (3 : ZMod 3) * (x.1 1 * y.1 2 * z.1 0 + x.1 2 * y.1 0 * z.1 1 +
            x.1 0 * y.1 1 * z.1 2 -
            (y.1 1 * x.1 2 * z.1 0 + y.1 2 * x.1 0 * z.1 1 + y.1 0 * x.1 1 * z.1 2)) by ring,
      h3, zero_mul]
  all_goals
    first
    | (rw [mem_purelyEvenGrading_one_iff] at hx; subst hx)
    | (rw [mem_purelyEvenGrading_one_iff] at hy; subst hy)
    | (rw [mem_purelyEvenGrading_one_iff] at hz; subst hz)
    simp only [superJacobiatorHom_apply, map_zero, LinearMap.zero_apply, smul_zero, add_zero]

/-- Characteristic-`3` sharpness witness on `(ZMod 3) × (ZMod 3 × ZMod 3)` (graded by
`prodGrading (ZMod 3) (ZMod 3) (ZMod 3 × ZMod 3)`):
`(a₁, (b₁, c₁)) * (a₂, (b₂, c₂)) = (a₁ * a₂ + b₁ * c₂ - c₁ * b₂, (a₁ * b₂ + b₁ * a₂,
a₁ * c₂ + c₁ * a₂))`. -/
def charThreeSuperCommMul :
    (ZMod 3 × (ZMod 3 × ZMod 3)) →ₗ[ZMod 3]
      (ZMod 3 × (ZMod 3 × ZMod 3)) →ₗ[ZMod 3]
      (ZMod 3 × (ZMod 3 × ZMod 3)) :=
  LinearMap.mk₂ (ZMod 3)
    (fun x y ↦ (x.1 * y.1 + x.2.1 * y.2.2 - x.2.2 * y.2.1,
      (x.1 * y.2.1 + x.2.1 * y.1, x.1 * y.2.2 + x.2.2 * y.1)))
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)

@[simp, grind =] theorem charThreeSuperCommMul_apply (x y : ZMod 3 × (ZMod 3 × ZMod 3)) :
    charThreeSuperCommMul x y =
      (x.1 * y.1 + x.2.1 * y.2.2 - x.2.2 * y.2.1,
        (x.1 * y.2.1 + x.2.1 * y.1, x.1 * y.2.2 + x.2.2 * y.1)) := rfl

/-- Over `ZMod 3`, `charThreeSuperCommMul` is supercommutative and semi-alternative, yet not
associative, proving `[Invertible (3 : R)]` cannot be dropped from
`isAssociativeSuper_of_isSemiAlternativeSuper_of_isSuperCommutativeMul`. -/
theorem charThreeSuperCommMul_sharpness :
    IsSuperCommutativeMul (prodGrading (ZMod 3) (ZMod 3) (ZMod 3 × ZMod 3)) charThreeSuperCommMul ∧
      IsSemiAlternativeSuper (prodGrading (ZMod 3) (ZMod 3) (ZMod 3 × ZMod 3))
        charThreeSuperCommMul ∧
      ¬ IsAssociativeSuper (prodGrading (ZMod 3) (ZMod 3) (ZMod 3 × ZMod 3))
        charThreeSuperCommMul := by
  have heven : IsHomogeneousBilinearMap (prodGrading (ZMod 3) (ZMod 3) (ZMod 3 × ZMod 3)) 0
      charThreeSuperCommMul :=
    isHomogeneous_prodGrading_zero charThreeSuperCommMul
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hcomm : IsSuperCommutativeMul (prodGrading (ZMod 3) (ZMod 3) (ZMod 3 × ZMod 3))
      charThreeSuperCommMul := by
    refine ⟨heven, fun i j x y hx hy ↦ ?_⟩
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp only [mem_prodGrading_zero_iff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hx hy
      ext <;> simp [hx.1, hx.2, hy.1, hy.2, mul_comm]
    · simp only [mem_prodGrading_zero_iff, mem_prodGrading_one_iff, Prod.ext_iff,
        Prod.fst_zero, Prod.snd_zero] at hx hy
      ext <;> simp [hx.1, hx.2, hy, mul_comm]
    · simp only [mem_prodGrading_one_iff, mem_prodGrading_zero_iff, Prod.ext_iff,
        Prod.fst_zero, Prod.snd_zero] at hx hy
      ext <;> simp [hx, hy.1, hy.2, mul_comm]
    · simp only [mem_prodGrading_one_iff] at hx hy
      ext <;> simp [hx, hy]; ring
  have hsa : IsSemiAlternativeSuper (prodGrading (ZMod 3) (ZMod 3) (ZMod 3 × ZMod 3))
      charThreeSuperCommMul := by
    refine ⟨heven, fun i j k x y z hx hy hz ↦ ?_⟩
    have hassoc : ∀ a b c : ZMod 3 × (ZMod 3 × ZMod 3),
        LinearMap.mulAssociator charThreeSuperCommMul a b c =
          (0, (2 * a.2.1 * b.2.2 * c.2.1 - a.2.2 * b.2.1 * c.2.1 - a.2.1 * b.2.1 * c.2.2,
               a.2.1 * b.2.2 * c.2.2 - 2 * a.2.2 * b.2.1 * c.2.2 + a.2.2 * b.2.2 * c.2.1)) :=
      fun a b c ↦ Prod.ext (by simp [LinearMap.mulAssociator_apply]; ring)
        (Prod.ext (by simp [LinearMap.mulAssociator_apply]; ring)
          (by simp [LinearMap.mulAssociator_apply]; ring))
    have h2 : (2 : ZMod 3) = -1 := rfl
    have hcyc : ∀ a b c : ZMod 3 × (ZMod 3 × ZMod 3),
        LinearMap.mulAssociator charThreeSuperCommMul a b c =
          LinearMap.mulAssociator charThreeSuperCommMul b c a := fun a b c ↦ by
      simp only [hassoc, h2]; ext <;> ring
    have hzero1 : ∀ {a b c : ZMod 3 × (ZMod 3 × ZMod 3)},
        a.2 = 0 → LinearMap.mulAssociator charThreeSuperCommMul a b c = 0 :=
      fun ha ↦ by rw [hassoc, ha]; simp
    have hzero2 : ∀ {a b c : ZMod 3 × (ZMod 3 × ZMod 3)},
        b.2 = 0 → LinearMap.mulAssociator charThreeSuperCommMul a b c = 0 :=
      fun hb ↦ by rw [hassoc, hb]; simp
    have hzero3 : ∀ {a b c : ZMod 3 × (ZMod 3 × ZMod 3)},
        c.2 = 0 → LinearMap.mulAssociator charThreeSuperCommMul a b c = 0 :=
      fun hc ↦ by rw [hassoc, hc]; simp
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl
    · rw [mem_prodGrading_zero_iff] at hx; rw [hzero1 hx, hzero3 hx, smul_zero]
    · rw [mem_prodGrading_zero_iff] at hx; rw [hzero1 hx, hzero3 hx, smul_zero]
    · rw [mem_prodGrading_zero_iff] at hx; rw [hzero1 hx, hzero3 hx, smul_zero]
    · rw [mem_prodGrading_zero_iff] at hx; rw [hzero1 hx, hzero3 hx, smul_zero]
    · rw [mem_prodGrading_zero_iff] at hy; rw [hzero2 hy, hzero1 hy, smul_zero]
    · rw [mem_prodGrading_zero_iff] at hy; rw [hzero2 hy, hzero1 hy, smul_zero]
    · rw [mem_prodGrading_zero_iff] at hz; rw [hzero3 hz, hzero2 hz, smul_zero]
    · rw [show (1 : ZMod 2) + 1 = 0 by decide, koszulSign_zero_right, one_smul]; exact hcyc x y z
  refine ⟨hcomm, hsa, fun h ↦ ?_⟩
  have heq := congrArg (fun p ↦ p.2.1) (h.2 (0, (1, 0)) (0, (1, 0)) (0, (0, 1)))
  revert heq; decide

/-- Three-dimensional `(1, 2)` Malcev superbracket `a05Bracket R` on `R × (R × R)` (graded by
`prodGrading R R (R × R)`, with `[e₁, f₂] = f₁`, `[f₁, f₂] = e₁`):
`(a₁, b₁, c₁) * (a₂, b₂, c₂) = (b₁ * c₂ + c₁ * b₂, a₁ * c₂ - c₁ * a₂, 0)`. -/
def a05Bracket (R : Type*) [CommRing R] :
    (R × (R × R)) →ₗ[R] (R × (R × R)) →ₗ[R] (R × (R × R)) :=
  LinearMap.mk₂ R
    (fun x y ↦ (x.2.1 * y.2.2 + x.2.2 * y.2.1, (x.1 * y.2.2 - x.2.2 * y.1, 0)))
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)

@[simp, grind =] theorem a05Bracket_apply (R : Type*) [CommRing R] (x y : R × (R × R)) :
    a05Bracket R x y = (x.2.1 * y.2.2 + x.2.2 * y.2.1, (x.1 * y.2.2 - x.2.2 * y.1, 0)) := rfl

private lemma a05Bracket_mem_zero_snd2 {R : Type*} [CommRing R] {u : R × (R × R)}
    (hu : u ∈ prodGrading R R (R × R) 0) : u.2.1 = 0 ∧ u.2.2 = 0 := by
  simpa only [mem_prodGrading_zero_iff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] using hu

/-- Over any commutative ring `R`, `a05Bracket R` is a Malcev superbracket, and whenever
`(2 : R) ≠ 0` it fails the super-Jacobi identity (giving a non-Lie Malcev superbracket). -/
theorem a05Bracket_isMalcevSuperBracket (R : Type*) [CommRing R] :
    IsMalcevSuperBracket (prodGrading R R (R × R)) (a05Bracket R) ∧
      ((2 : R) ≠ 0 →
        superJacobiatorHom 0 1 1 (a05Bracket R) (1, (0, 0)) (0, (0, 1)) (0, (0, 1)) ≠ 0) := by
  have heven : IsHomogeneousBilinearMap (prodGrading R R (R × R)) 0 (a05Bracket R) :=
    isHomogeneous_prodGrading_zero (a05Bracket R)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hskew : IsSuperSkewBilin (prodGrading R R (R × R)) (a05Bracket R) := by
    intro i j x y hx hy
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · have hx0 := a05Bracket_mem_zero_snd2 hx
      have hy0 := a05Bracket_mem_zero_snd2 hy
      ext <;> simp [hx0.1, hx0.2, hy0.1, hy0.2]
    · have hx0 := a05Bracket_mem_zero_snd2 hx
      simp only [mem_prodGrading_one_iff] at hy
      ext <;> simp [hx0.1, hx0.2, hy, mul_comm]
    · have hy0 := a05Bracket_mem_zero_snd2 hy
      simp only [mem_prodGrading_one_iff] at hx
      ext <;> simp [hx, hy0.1, hy0.2, mul_comm]
    · simp only [mem_prodGrading_one_iff] at hx hy
      ext <;> simp [hx, hy]; ring
  refine ⟨⟨heven, hskew, fun i j k l x y z t hx hy hz ht ↦ ?_⟩, fun h2 hJ ↦ ?_⟩
  · have hleft : ∀ a b c d : R × (R × R),
        a05Bracket R (a05Bracket R a c) (a05Bracket R b d) = 0 := fun _ _ _ _ ↦ by ext <;> simp
    have hnest : ∀ a b c d : R × (R × R),
        a05Bracket R (a05Bracket R (a05Bracket R a b) c) d =
          ((a.2.1 * b.2.2 + a.2.2 * b.2.1) * c.2.2 * d.2.2,
            ((a.1 * b.2.2 - a.2.2 * b.1) * c.2.2 * d.2.2, 0)) := fun _ _ _ _ ↦ by
      ext <;> simp
    have hzero_kill : ∀ a b c d : R × (R × R),
        (a.2.2 = 0 ∧ b.2.2 = 0) ∨ c.2.2 = 0 ∨ d.2.2 = 0 →
        a05Bracket R (a05Bracket R (a05Bracket R a b) c) d = 0 := by
      intro a b c d h
      rcases h with ⟨ha, hb⟩ | hc | hd
      · rw [hnest, ha, hb]; simp
      · rw [hnest, hc]; simp
      · rw [hnest, hd]; simp
    have hkill_pair : x.2.2 = 0 ∧ y.2.2 = 0 ∨ x.2.2 = 0 ∧ z.2.2 = 0 ∨
        x.2.2 = 0 ∧ t.2.2 = 0 ∨ y.2.2 = 0 ∧ z.2.2 = 0 ∨
        y.2.2 = 0 ∧ t.2.2 = 0 ∨ z.2.2 = 0 ∧ t.2.2 = 0 →
        superSagleDefectHom i j k l (a05Bracket R) x y z t = 0 := by
      intro hpair
      rw [superSagleDefectHom_apply, hleft]
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hzero_kill x y z t (Or.inl ⟨h1, h2⟩), hzero_kill y z t x (Or.inr (Or.inr h1)),
          hzero_kill z t x y (Or.inr (Or.inl h1)), hzero_kill t x y z (Or.inr (Or.inl h2))]
        simp
      · rw [hzero_kill x y z t (Or.inr (Or.inl h2)), hzero_kill y z t x (Or.inr (Or.inr h1)),
          hzero_kill z t x y (Or.inr (Or.inl h1)), hzero_kill t x y z (Or.inr (Or.inr h2))]
        simp
      · rw [hzero_kill x y z t (Or.inr (Or.inr h2)), hzero_kill y z t x (Or.inr (Or.inl h2)),
          hzero_kill z t x y (Or.inr (Or.inl h1)), hzero_kill t x y z (Or.inl ⟨h2, h1⟩)]
        simp
      · rw [hzero_kill x y z t (Or.inr (Or.inl h2)), hzero_kill y z t x (Or.inl ⟨h1, h2⟩),
          hzero_kill z t x y (Or.inr (Or.inr h1)), hzero_kill t x y z (Or.inr (Or.inr h2))]
        simp
      · rw [hzero_kill x y z t (Or.inr (Or.inr h2)), hzero_kill y z t x (Or.inr (Or.inl h2)),
          hzero_kill z t x y (Or.inr (Or.inr h1)), hzero_kill t x y z (Or.inr (Or.inl h1))]
        simp
      · rw [hzero_kill x y z t (Or.inr (Or.inl h1)), hzero_kill y z t x (Or.inr (Or.inl h2)),
          hzero_kill z t x y (Or.inl ⟨h1, h2⟩), hzero_kill t x y z (Or.inr (Or.inr h1))]
        simp
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl <;>
      rcases eq_zero_or_eq_one l with rfl | rfl
    · exact hkill_pair (Or.inl ⟨(a05Bracket_mem_zero_snd2 hx).2, (a05Bracket_mem_zero_snd2 hy).2⟩)
    · exact hkill_pair (Or.inl ⟨(a05Bracket_mem_zero_snd2 hx).2, (a05Bracket_mem_zero_snd2 hy).2⟩)
    · exact hkill_pair (Or.inl ⟨(a05Bracket_mem_zero_snd2 hx).2, (a05Bracket_mem_zero_snd2 hy).2⟩)
    · exact hkill_pair (Or.inl ⟨(a05Bracket_mem_zero_snd2 hx).2, (a05Bracket_mem_zero_snd2 hy).2⟩)
    · exact hkill_pair (Or.inr (Or.inl
        ⟨(a05Bracket_mem_zero_snd2 hx).2, (a05Bracket_mem_zero_snd2 hz).2⟩))
    · exact hkill_pair (Or.inr (Or.inl
        ⟨(a05Bracket_mem_zero_snd2 hx).2, (a05Bracket_mem_zero_snd2 hz).2⟩))
    · exact hkill_pair (Or.inr (Or.inr (Or.inl
        ⟨(a05Bracket_mem_zero_snd2 hx).2, (a05Bracket_mem_zero_snd2 ht).2⟩)))
    · have hx0 := a05Bracket_mem_zero_snd2 hx
      rw [mem_prodGrading_one_iff] at hy hz ht
      rw [superSagleDefectHom_apply, hleft, hnest, hnest, hnest, hnest, hx0.1, hx0.2, hy, hz, ht,
        show koszulSign (0 : ZMod 2) (1 + 1 + 1) = 1 by decide,
        show koszulSign ((0 : ZMod 2) + 1) (1 + 1) = 1 by decide,
        show koszulSign ((0 : ZMod 2) + 1 + 1) 1 = 1 by decide]
      refine Prod.ext (by simp) (Prod.ext (by simp; ring) (by simp))
    · exact hkill_pair (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨(a05Bracket_mem_zero_snd2 hy).2, (a05Bracket_mem_zero_snd2 hz).2⟩))))
    · exact hkill_pair (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨(a05Bracket_mem_zero_snd2 hy).2, (a05Bracket_mem_zero_snd2 hz).2⟩))))
    · exact hkill_pair (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨(a05Bracket_mem_zero_snd2 hy).2, (a05Bracket_mem_zero_snd2 ht).2⟩)))))
    · have hy0 := a05Bracket_mem_zero_snd2 hy
      rw [mem_prodGrading_one_iff] at hx hz ht
      rw [superSagleDefectHom_apply, hleft, hnest, hnest, hnest, hnest, hy0.1, hy0.2, hx, hz, ht,
        show koszulSign (1 : ZMod 2) (0 + 1 + 1) = 1 by decide,
        show koszulSign ((1 : ZMod 2) + 0) (1 + 1) = 1 by decide,
        show koszulSign ((1 : ZMod 2) + 0 + 1) 1 = 1 by decide]
      refine Prod.ext (by simp) (Prod.ext (by simp; ring) (by simp))
    · exact hkill_pair (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨(a05Bracket_mem_zero_snd2 hz).2, (a05Bracket_mem_zero_snd2 ht).2⟩)))))
    · have hz0 := a05Bracket_mem_zero_snd2 hz
      rw [mem_prodGrading_one_iff] at hx hy ht
      rw [superSagleDefectHom_apply, hleft, hnest, hnest, hnest, hnest, hz0.1, hz0.2, hx, hy, ht,
        show koszulSign (1 : ZMod 2) (1 + 0 + 1) = 1 by decide,
        show koszulSign ((1 : ZMod 2) + 1) (0 + 1) = 1 by decide,
        show koszulSign ((1 : ZMod 2) + 1 + 0) 1 = 1 by decide]
      refine Prod.ext (by simp) (Prod.ext (by simp; ring) (by simp))
    · have ht0 := a05Bracket_mem_zero_snd2 ht
      rw [mem_prodGrading_one_iff] at hx hy hz
      rw [superSagleDefectHom_apply, hleft, hnest, hnest, hnest, hnest, ht0.1, ht0.2, hx, hy, hz,
        show koszulSign (1 : ZMod 2) (1 + 1 + 0) = 1 by decide,
        show koszulSign ((1 : ZMod 2) + 1) (1 + 0) = 1 by decide,
        show koszulSign ((1 : ZMod 2) + 1 + 1) 0 = 1 by decide]
      refine Prod.ext (by simp) (Prod.ext (by simp; ring) (by simp))
    · rw [mem_prodGrading_one_iff] at hx hy hz ht
      rw [superSagleDefectHom_apply, hleft, hnest, hnest, hnest, hnest, hx, hy, hz, ht,
        show koszulSign (1 : ZMod 2) (1 + 1 + 1) = -1 by decide,
        show koszulSign ((1 : ZMod 2) + 1) (1 + 1) = 1 by decide,
        show koszulSign ((1 : ZMod 2) + 1 + 1) 1 = -1 by decide]
      refine Prod.ext (by simp; ring) (Prod.ext (by simp) (by simp))
  · have h20 : (2 : R) = 0 := by
      simpa [show (1 : R) + 1 = 2 by norm_num] using congrArg Prod.fst hJ
    exact h2 h20

/-- Purely even skew-symmetric bilinear bracket on `Fin 3 → R` with `[e₀, e₁] = e₁`,
`[e₁, e₂] = e₀`, `[e₀, e₂] = 0`, violating Sagle's identity over every nontrivial ring `R`. -/
def nonMalcevSkewBracket (R : Type*) [CommRing R] :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  LinearMap.mk₂ R
    (fun x y ↦ ![x 1 * y 2 - x 2 * y 1, x 0 * y 1 - x 1 * y 0, 0])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

@[simp, grind =] theorem nonMalcevSkewBracket_apply (R : Type*) [CommRing R] (x y : Fin 3 → R) :
    nonMalcevSkewBracket R x y = ![x 1 * y 2 - x 2 * y 1, x 0 * y 1 - x 1 * y 0, 0] := rfl

/-- Over any nontrivial commutative ring `R`, `nonMalcevSkewBracket R` is an even
super-skew-symmetric bilinear map that is not a Malcev superbracket. -/
theorem nonMalcevSkewBracket_not_isMalcevSuperBracket (R : Type*) [CommRing R] [Nontrivial R] :
    IsHomogeneousBilinearMap (purelyEvenGrading R (Fin 3 → R)) 0 (nonMalcevSkewBracket R) ∧
      IsSuperSkewBilin (purelyEvenGrading R (Fin 3 → R)) (nonMalcevSkewBracket R) ∧
      ¬ IsMalcevSuperBracket (purelyEvenGrading R (Fin 3 → R)) (nonMalcevSkewBracket R) := by
  have heven := isHomogeneousBilinearMap_zero_purelyEvenGrading (nonMalcevSkewBracket R)
  have hskew : IsSuperSkewBilin (purelyEvenGrading R (Fin 3 → R)) (nonMalcevSkewBracket R) := by
    rw [isSuperSkewBilin_purelyEvenGrading_iff]
    intro x y; ext i; fin_cases i <;> simp <;> ring
  refine ⟨heven, hskew, fun h ↦ ?_⟩
  let e₀ : Fin 3 → R := ![1, 0, 0]
  let e₁ : Fin 3 → R := ![0, 1, 0]
  let e₂ : Fin 3 → R := ![0, 0, 1]
  have hs := h.2.2 (mem_purelyEvenGrading_zero R _ e₀) (mem_purelyEvenGrading_zero R _ e₁)
    (mem_purelyEvenGrading_zero R _ e₀) (mem_purelyEvenGrading_zero R _ e₂)
  have h10 : (1 : R) = 0 := by simpa [e₀, e₁, e₂] using congrArg (fun f : Fin 3 → R ↦ f 0) hs
  exact one_ne_zero h10

end Witnesses

end Superalgebra
