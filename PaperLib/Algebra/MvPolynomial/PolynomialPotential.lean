module

public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Polynomial Lagrangian Fields and the Algebraic Poincaré Lemma

This module develops the formal calculus of polynomial vector fields `F : σ → MvPolynomial σ R`,
their formal gradients, Lagrangian (closed `1`-form) symmetry, polynomial potentials, the explicit
Euler–Poincaré radial potential operator over `ℚ`-algebras, and obstructions over `ℤ`
and in positive characteristic.

## Main declarations

- `PaperLib.MvPolynomial.gradient`: the `R`-linear formal gradient `MvPolynomial σ R →ₗ[R] (σ →
  MvPolynomial σ R)` sending `Φ` to `i ↦ pderiv i Φ`.
- `PaperLib.MvPolynomial.IsPotentialFor`, `PaperLib.MvPolynomial.IsLagrangianField`,
  `PaperLib.MvPolynomial.IsPotentialLagrangianField`: predicates for polynomial potentials, formal
  Jacobian symmetry `∂_j (F i) = ∂_i (F j)`, and existence of a polynomial potential.
- `PaperLib.MvPolynomial.lagrangianFieldSubmodule`,
  `PaperLib.MvPolynomial.potentialLagrangianFieldSubmodule`: `R`-submodules of Lagrangian and
  potential Lagrangian polynomial vector fields, with
  `potentialLagrangianFieldSubmodule R σ ≤ lagrangianFieldSubmodule R σ`.
- `PaperLib.MvPolynomial.gradient_eq_zero_iff`,
  `PaperLib.MvPolynomial.IsPotentialFor.sub_eq_C_constantCoeff`,
  `PaperLib.MvPolynomial.IsPotentialFor.eq_of_constantCoeff_eq`: characterization of
  `ker(gradient)` as constant polynomials and uniqueness of potentials up to constants under
  `[NoZeroSMulDivisors ℕ R]`.
- `PaperLib.MvPolynomial.poincarePotential`: the `R`-linear Euler–Poincaré radial potential
  operator over `ℚ`-algebras for `[Fintype σ]`, satisfying `poincarePotential_gradient`,
  `IsLagrangianField.isPotentialFor_poincarePotential`,
  `isPotentialLagrangianField_iff_isLagrangianField`, and
  `existsUnique_isPotentialFor_and_constantCoeff_eq_zero`.
- `PaperLib.MvPolynomial.not_isPotentialLagrangianField_piSingle_X_int`,
  `PaperLib.MvPolynomial.gradient_X_pow_char_eq_zero_and_ne_C_constantCoeff`,
  `PaperLib.MvPolynomial.not_isPotentialLagrangianField_piSingle_X_pow_char_sub_one`,
  `PaperLib.MvPolynomial.not_isLagrangianField_vecCons_X_one_zero`: integral,
  positive-characteristic, and non-Lagrangian obstruction and separation witnesses.

## Source correspondence

- `sec:polynomial_potential` (`subsec:formal_gradients_integrability`,
  `subsec:euler_poincare_obstructions`): module overview and submodule inclusions.
- `def:polynomial_potential_lagrangian`:
  `PaperLib.MvPolynomial.gradient`,
  `PaperLib.MvPolynomial.IsPotentialFor`,
  `PaperLib.MvPolynomial.IsLagrangianField`,
  `PaperLib.MvPolynomial.IsPotentialLagrangianField`,
  `PaperLib.MvPolynomial.lagrangianFieldSubmodule`,
  `PaperLib.MvPolynomial.potentialLagrangianFieldSubmodule`.
- `prop:polynomial_gradient_properties`:
  `PaperLib.MvPolynomial.gradient_C`,
  `PaperLib.MvPolynomial.gradient_one`,
  `PaperLib.MvPolynomial.gradient_X`,
  `PaperLib.MvPolynomial.gradient_X_self`,
  `PaperLib.MvPolynomial.gradient_X_of_ne`,
  `PaperLib.MvPolynomial.gradient_mul`,
  `PaperLib.MvPolynomial.IsPotentialFor.isLagrangianField`,
  `PaperLib.MvPolynomial.IsPotentialLagrangianField.isLagrangianField`,
  `PaperLib.MvPolynomial.potentialLagrangianFieldSubmodule_eq_range_gradient`,
  `PaperLib.MvPolynomial.potentialLagrangianFieldSubmodule_le_lagrangianFieldSubmodule`,
  `PaperLib.MvPolynomial.gradient_eq_zero_iff`,
  `PaperLib.MvPolynomial.IsPotentialFor.sub_eq_C_constantCoeff`,
  `PaperLib.MvPolynomial.IsPotentialFor.eq_of_constantCoeff_eq`.
- `thm:algebraic_poincare_potential`:
  `PaperLib.MvPolynomial.poincarePotential`,
  `PaperLib.MvPolynomial.poincarePotential_def`,
  `PaperLib.MvPolynomial.constantCoeff_poincarePotential`,
  `PaperLib.MvPolynomial.poincarePotential_gradient`,
  `PaperLib.MvPolynomial.IsLagrangianField.isPotentialFor_poincarePotential`,
  `PaperLib.MvPolynomial.gradient_poincarePotential_of_isLagrangianField`,
  `PaperLib.MvPolynomial.isPotentialLagrangianField_iff_isLagrangianField`,
  `PaperLib.MvPolynomial.potentialLagrangianFieldSubmodule_eq_lagrangianFieldSubmodule`,
  `PaperLib.MvPolynomial.existsUnique_isPotentialFor_and_constantCoeff_eq_zero`.
- `prop:polynomial_potential_obstructions`:
  `PaperLib.MvPolynomial.isLagrangianField_piSingle_X`,
  `PaperLib.MvPolynomial.not_isPotentialLagrangianField_piSingle_X_int`,
  `PaperLib.MvPolynomial.isLagrangianField_and_not_isPotentialLagrangianField_fin_two_int`,
  `PaperLib.MvPolynomial.exists_isLagrangianField_and_not_isPotentialLagrangianField_int`,
  `PaperLib.MvPolynomial.gradient_X_pow_char`,
  `PaperLib.MvPolynomial.gradient_X_pow_char_eq_zero_and_ne_C_constantCoeff`,
  `PaperLib.MvPolynomial.isLagrangianField_piSingle_X_pow`,
  `PaperLib.MvPolynomial.not_isPotentialLagrangianField_piSingle_X_pow_char_sub_one`,
  `PaperLib.MvPolynomial.isLagrangianField_and_not_isPotentialLagrangianField_piSingle_char`,
  `PaperLib.MvPolynomial.exists_isLagrangianField_and_not_isPotentialLagrangianField_char`,
  `PaperLib.MvPolynomial.not_isLagrangianField_vecCons_X_one_zero`,
  `PaperLib.MvPolynomial.not_isPotentialLagrangianField_vecCons_X_one_zero`.
-/

public section

noncomputable section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### Formal gradient, Lagrangian fields, and potential Lagrangians -/

section Semiring

variable {R σ : Type*} [CommSemiring R]

/-- The formal polynomial gradient `MvPolynomial σ R →ₗ[R] (σ → MvPolynomial σ R)` sending
`Φ` to its coordinate tuple of formal partial derivatives `i ↦ pderiv i Φ`. -/
@[expose] def gradient : MvPolynomial σ R →ₗ[R] σ → MvPolynomial σ R :=
  LinearMap.pi fun i ↦ (pderiv i).toLinearMap

/-- Definitional unfolding of `PaperLib.MvPolynomial.gradient` as the product of coordinate partial
derivations. -/
lemma gradient_def :
    gradient (R := R) (σ := σ) = LinearMap.pi fun i ↦ (pderiv i).toLinearMap :=
  rfl

/-- Coordinate evaluation of `PaperLib.MvPolynomial.gradient` via `MvPolynomial.pderiv`. -/
@[simp, grind =]
lemma gradient_apply (Φ : MvPolynomial σ R) (i : σ) : gradient Φ i = pderiv i Φ :=
  rfl

/-- The formal gradient of any constant polynomial `C a` vanishes. -/
@[simp]
lemma gradient_C (a : R) : gradient (C a : MvPolynomial σ R) = 0 := by
  funext i
  simp

/-- The formal gradient of `1` vanishes. -/
@[simp]
lemma gradient_one : gradient (1 : MvPolynomial σ R) = 0 := by
  simpa using gradient_C (1 : R)

/-- Over a variable index type with decidable equality, the formal gradient of `X i` is the
standard basis vector `Pi.single i 1`. -/
@[simp]
lemma gradient_X [DecidableEq σ] (i : σ) :
    gradient (X i : MvPolynomial σ R) = Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- The `i`-th component of `gradient (X i)` is `1`. -/
@[grind =]
lemma gradient_X_self (i : σ) : gradient (X i : MvPolynomial σ R) i = 1 := by
  simp

/-- For `j ≠ i`, the `i`-th component of `gradient (X j)` vanishes. -/
@[grind =]
lemma gradient_X_of_ne {i j : σ} (h : j ≠ i) : gradient (X j : MvPolynomial σ R) i = 0 := by
  simp [h]

/-- Coordinatewise Leibniz rule for `PaperLib.MvPolynomial.gradient` on a product `Φ * Ψ`. -/
lemma gradient_mul (Φ Ψ : MvPolynomial σ R) (i : σ) :
    gradient (Φ * Ψ) i = gradient Φ i * Ψ + Φ * gradient Ψ i := by
  rw [gradient_apply, gradient_apply, gradient_apply, pderiv_mul]

/-- A multivariate polynomial `Φ` is a potential for a polynomial vector field `F` if every
coordinate partial derivative `pderiv i Φ` equals `F i`. -/
@[expose] def IsPotentialFor (Φ : MvPolynomial σ R) (F : σ → MvPolynomial σ R) : Prop :=
  ∀ i : σ, pderiv i Φ = F i

/-- Definitional unfolding of `PaperLib.MvPolynomial.IsPotentialFor`. -/
lemma isPotentialFor_def (Φ : MvPolynomial σ R) (F : σ → MvPolynomial σ R) :
    IsPotentialFor Φ F = ∀ i : σ, pderiv i Φ = F i :=
  rfl

/-- Normal-form characterization of `PaperLib.MvPolynomial.IsPotentialFor` via coordinate partial
derivatives. -/
@[grind =]
lemma isPotentialFor_iff {Φ : MvPolynomial σ R} {F : σ → MvPolynomial σ R} :
    IsPotentialFor Φ F ↔ ∀ i : σ, pderiv i Φ = F i :=
  Iff.rfl

/-- `Φ` is a potential for `F` if and only if `gradient Φ = F`. -/
lemma isPotentialFor_iff_gradient_eq {Φ : MvPolynomial σ R} {F : σ → MvPolynomial σ R} :
    IsPotentialFor Φ F ↔ gradient Φ = F := by
  simp [isPotentialFor_iff, funext_iff]

/-- If `Φ` is a potential for `F`, then its `i`-th formal partial derivative equals `F i`. -/
lemma IsPotentialFor.pderiv_eq {Φ : MvPolynomial σ R} {F : σ → MvPolynomial σ R}
    (h : IsPotentialFor Φ F) (i : σ) : pderiv i Φ = F i :=
  h i

/-- If `Φ` is a potential for `F`, then `gradient Φ = F`. -/
lemma IsPotentialFor.gradient_eq {Φ : MvPolynomial σ R} {F : σ → MvPolynomial σ R}
    (h : IsPotentialFor Φ F) : gradient Φ = F :=
  isPotentialFor_iff_gradient_eq.mp h

/-- Every polynomial `Φ` is a potential for its own formal gradient `gradient Φ`. -/
lemma isPotentialFor_gradient (Φ : MvPolynomial σ R) : IsPotentialFor Φ (gradient Φ) :=
  fun _ ↦ rfl

/-- The zero polynomial is a potential for the zero polynomial vector field. -/
lemma isPotentialFor_zero : IsPotentialFor (0 : MvPolynomial σ R) 0 := by
  simp [isPotentialFor_iff]

/-- Any constant polynomial `C a` is a potential for the zero polynomial vector field. -/
lemma isPotentialFor_C (a : R) : IsPotentialFor (C a : MvPolynomial σ R) 0 := by
  simp [isPotentialFor_iff]

/-- Sums of polynomial potentials are potentials for the sum of the corresponding vector fields. -/
lemma IsPotentialFor.add {Φ Ψ : MvPolynomial σ R} {F G : σ → MvPolynomial σ R}
    (hΦ : IsPotentialFor Φ F) (hΨ : IsPotentialFor Ψ G) :
    IsPotentialFor (Φ + Ψ) (F + G) := by
  intro i
  simp [hΦ i, hΨ i]

/-- Scalar multiples of polynomial potentials are potentials for the scaled vector field. -/
lemma IsPotentialFor.smul {Φ : MvPolynomial σ R} {F : σ → MvPolynomial σ R}
    (c : R) (hΦ : IsPotentialFor Φ F) :
    IsPotentialFor (c • Φ) (c • F) := by
  intro i
  simp [hΦ i]

/-- A polynomial vector field `F : σ → MvPolynomial σ R` is a Lagrangian field (closed formal
`1`-form) if its formal Jacobian is symmetric: `pderiv j (F i) = pderiv i (F j)` for all `i, j`. -/
@[expose] def IsLagrangianField (F : σ → MvPolynomial σ R) : Prop :=
  ∀ i j : σ, pderiv j (F i) = pderiv i (F j)

/-- Definitional unfolding of `PaperLib.MvPolynomial.IsLagrangianField`. -/
lemma isLagrangianField_def (F : σ → MvPolynomial σ R) :
    IsLagrangianField F = ∀ i j : σ, pderiv j (F i) = pderiv i (F j) :=
  rfl

/-- Normal-form characterization of `PaperLib.MvPolynomial.IsLagrangianField` via symmetry of mixed
partial derivatives. -/
@[grind =]
lemma isLagrangianField_iff {F : σ → MvPolynomial σ R} :
    IsLagrangianField F ↔ ∀ i j : σ, pderiv j (F i) = pderiv i (F j) :=
  Iff.rfl

/-- Any polynomial vector field admitting a polynomial potential is a Lagrangian field, by
commutativity of formal partial derivatives (`pderiv_comm`). -/
theorem IsPotentialFor.isLagrangianField {Φ : MvPolynomial σ R} {F : σ → MvPolynomial σ R}
    (h : IsPotentialFor Φ F) : IsLagrangianField F := by
  intro i j
  rw [← h i, ← h j, pderiv_comm]

/-- The formal gradient of any polynomial `Φ` is a Lagrangian polynomial vector field. -/
lemma isLagrangianField_gradient (Φ : MvPolynomial σ R) : IsLagrangianField (gradient Φ) :=
  (isPotentialFor_gradient Φ).isLagrangianField

/-- The zero polynomial vector field is a Lagrangian field. -/
lemma isLagrangianField_zero : IsLagrangianField (0 : σ → MvPolynomial σ R) := by
  simp [isLagrangianField_iff]

/-- Lagrangian polynomial vector fields are closed under addition. -/
lemma IsLagrangianField.add {F G : σ → MvPolynomial σ R}
    (hF : IsLagrangianField F) (hG : IsLagrangianField G) :
    IsLagrangianField (F + G) := by
  intro i j
  simp [hF i j, hG i j]

/-- Lagrangian polynomial vector fields are closed under `R`-scalar multiplication. -/
lemma IsLagrangianField.smul {F : σ → MvPolynomial σ R} (c : R) (hF : IsLagrangianField F) :
    IsLagrangianField (c • F) := by
  intro i j
  simp [hF i j]

/-- A polynomial vector field `F : σ → MvPolynomial σ R` is a potential Lagrangian field (exact
formal `1`-form) if there exists `Φ : MvPolynomial σ R` with `IsPotentialFor Φ F`. -/
@[expose] def IsPotentialLagrangianField (F : σ → MvPolynomial σ R) : Prop :=
  ∃ Φ : MvPolynomial σ R, IsPotentialFor Φ F

/-- Definitional unfolding of `PaperLib.MvPolynomial.IsPotentialLagrangianField`. -/
lemma isPotentialLagrangianField_def (F : σ → MvPolynomial σ R) :
    IsPotentialLagrangianField F = ∃ Φ : MvPolynomial σ R, IsPotentialFor Φ F :=
  rfl

/-- Normal-form characterization of `PaperLib.MvPolynomial.IsPotentialLagrangianField` via existence
of a polynomial potential. -/
@[grind =]
lemma isPotentialLagrangianField_iff {F : σ → MvPolynomial σ R} :
    IsPotentialLagrangianField F ↔ ∃ Φ : MvPolynomial σ R, IsPotentialFor Φ F :=
  Iff.rfl

/-- A polynomial vector field is a potential Lagrangian field if and only if it belongs to the
range of `PaperLib.MvPolynomial.gradient`. -/
lemma isPotentialLagrangianField_iff_mem_range_gradient {F : σ → MvPolynomial σ R} :
    IsPotentialLagrangianField F ↔ F ∈ LinearMap.range (gradient (R := R) (σ := σ)) := by
  simp_rw [isPotentialLagrangianField_iff, isPotentialFor_iff_gradient_eq, LinearMap.mem_range]

/-- Any polynomial vector field admitting a polynomial potential is a potential Lagrangian field. -/
lemma IsPotentialFor.isPotentialLagrangianField {Φ : MvPolynomial σ R}
    {F : σ → MvPolynomial σ R} (h : IsPotentialFor Φ F) :
    IsPotentialLagrangianField F :=
  ⟨Φ, h⟩

/-- The formal gradient of any polynomial `Φ` is a potential Lagrangian polynomial vector field. -/
lemma isPotentialLagrangianField_gradient (Φ : MvPolynomial σ R) :
    IsPotentialLagrangianField (gradient Φ) :=
  ⟨Φ, isPotentialFor_gradient Φ⟩

/-- Every potential Lagrangian polynomial vector field is a Lagrangian field. -/
theorem IsPotentialLagrangianField.isLagrangianField {F : σ → MvPolynomial σ R}
    (h : IsPotentialLagrangianField F) : IsLagrangianField F := by
  rcases h with ⟨Φ, hΦ⟩
  exact hΦ.isLagrangianField

/-- The zero polynomial vector field is a potential Lagrangian field. -/
lemma isPotentialLagrangianField_zero :
    IsPotentialLagrangianField (0 : σ → MvPolynomial σ R) :=
  ⟨0, isPotentialFor_zero⟩

/-- Potential Lagrangian polynomial vector fields are closed under addition. -/
lemma IsPotentialLagrangianField.add {F G : σ → MvPolynomial σ R}
    (hF : IsPotentialLagrangianField F) (hG : IsPotentialLagrangianField G) :
    IsPotentialLagrangianField (F + G) := by
  rcases hF with ⟨Φ, hΦ⟩
  rcases hG with ⟨Ψ, hΨ⟩
  exact ⟨Φ + Ψ, hΦ.add hΨ⟩

/-- Potential Lagrangian polynomial vector fields are closed under `R`-scalar multiplication. -/
lemma IsPotentialLagrangianField.smul {F : σ → MvPolynomial σ R}
    (c : R) (hF : IsPotentialLagrangianField F) :
    IsPotentialLagrangianField (c • F) := by
  rcases hF with ⟨Φ, hΦ⟩
  exact ⟨c • Φ, hΦ.smul c⟩

variable (R σ) in
/-- The `R`-submodule of Lagrangian polynomial vector fields in `σ → MvPolynomial σ R`. -/
@[expose] def lagrangianFieldSubmodule : Submodule R (σ → MvPolynomial σ R) where
  carrier := {F | IsLagrangianField F}
  zero_mem' := isLagrangianField_zero
  add_mem' := IsLagrangianField.add
  smul_mem' c _ hF := hF.smul c

/-- Membership in `PaperLib.MvPolynomial.lagrangianFieldSubmodule` unfolds to
`IsLagrangianField`. -/
@[simp]
lemma mem_lagrangianFieldSubmodule {F : σ → MvPolynomial σ R} :
    F ∈ lagrangianFieldSubmodule R σ ↔ IsLagrangianField F :=
  Iff.rfl

variable (R σ) in
/-- The `R`-submodule of potential Lagrangian polynomial fields in `σ → MvPolynomial σ R`. -/
@[expose] def potentialLagrangianFieldSubmodule : Submodule R (σ → MvPolynomial σ R) where
  carrier := {F | IsPotentialLagrangianField F}
  zero_mem' := isPotentialLagrangianField_zero
  add_mem' := IsPotentialLagrangianField.add
  smul_mem' c _ hF := hF.smul c

/-- Membership in `PaperLib.MvPolynomial.potentialLagrangianFieldSubmodule` unfolds to
`IsPotentialLagrangianField`. -/
@[simp]
lemma mem_potentialLagrangianFieldSubmodule {F : σ → MvPolynomial σ R} :
    F ∈ potentialLagrangianFieldSubmodule R σ ↔ IsPotentialLagrangianField F :=
  Iff.rfl

/-- The submodule of potential Lagrangian fields equals the range of
`PaperLib.MvPolynomial.gradient`. -/
theorem potentialLagrangianFieldSubmodule_eq_range_gradient :
    potentialLagrangianFieldSubmodule R σ = LinearMap.range (gradient (R := R) (σ := σ)) := by
  ext F
  exact isPotentialLagrangianField_iff_mem_range_gradient

/-- Every potential Lagrangian field lies in the submodule of Lagrangian fields. -/
theorem potentialLagrangianFieldSubmodule_le_lagrangianFieldSubmodule :
    potentialLagrangianFieldSubmodule R σ ≤ lagrangianFieldSubmodule R σ :=
  fun _ hF ↦ hF.isLagrangianField

/-- When `R` has no nonzero `ℕ`-torsion, the formal gradient of `Φ` vanishes iff `Φ` equals its
constant term `C (constantCoeff Φ)`. -/
theorem gradient_eq_zero_iff [NoZeroSMulDivisors ℕ R] {Φ : MvPolynomial σ R} :
    gradient Φ = 0 ↔ Φ = C (constantCoeff Φ) := by
  classical
  constructor
  · intro h
    ext m
    by_cases hm : m = 0
    · subst hm
      simp [constantCoeff_eq]
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm
      have hmi : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
      have hp : pderiv i Φ = 0 := by simpa using congr_fun h i
      have hc : (pderiv i Φ).coeff (m - Finsupp.single i 1) = 0 := by simp [hp]
      rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel hmi, mul_comm,
        ← Nat.cast_add_one, ← nsmul_eq_mul] at hc
      have hm0 : Φ.coeff m = 0 :=
        (eq_zero_or_eq_zero_of_smul_eq_zero hc).resolve_left (Nat.succ_ne_zero _)
      simp [hm0, coeff_C, Ne.symm hm]
  · rintro h
    rw [h, gradient_C]

end Semiring

section Ring

variable {R σ : Type*} [CommRing R]

/-- Over a commutative ring, negation of a potential is a potential for the negated field. -/
lemma IsPotentialFor.neg {Φ : MvPolynomial σ R} {F : σ → MvPolynomial σ R}
    (hΦ : IsPotentialFor Φ F) : IsPotentialFor (-Φ) (-F) := by
  intro i
  simp [hΦ i]

/-- Over a commutative ring, differences of potentials are potentials for the difference field. -/
lemma IsPotentialFor.sub {Φ Ψ : MvPolynomial σ R} {F G : σ → MvPolynomial σ R}
    (hΦ : IsPotentialFor Φ F) (hΨ : IsPotentialFor Ψ G) :
    IsPotentialFor (Φ - Ψ) (F - G) := by
  intro i
  simp [hΦ i, hΨ i]

/-- Over a commutative ring, Lagrangian polynomial vector fields are closed under negation. -/
lemma IsLagrangianField.neg {F : σ → MvPolynomial σ R} (hF : IsLagrangianField F) :
    IsLagrangianField (-F) := by
  intro i j
  simp [hF i j]

/-- Over a commutative ring, Lagrangian polynomial vector fields are closed under subtraction. -/
lemma IsLagrangianField.sub {F G : σ → MvPolynomial σ R}
    (hF : IsLagrangianField F) (hG : IsLagrangianField G) :
    IsLagrangianField (F - G) := by
  intro i j
  simp [hF i j, hG i j]

/-- Over a commutative ring, potential Lagrangian fields are closed under negation. -/
lemma IsPotentialLagrangianField.neg {F : σ → MvPolynomial σ R}
    (hF : IsPotentialLagrangianField F) : IsPotentialLagrangianField (-F) := by
  rcases hF with ⟨Φ, hΦ⟩
  exact ⟨-Φ, hΦ.neg⟩

/-- Over a commutative ring, potential Lagrangian fields are closed under subtraction. -/
lemma IsPotentialLagrangianField.sub {F G : σ → MvPolynomial σ R}
    (hF : IsPotentialLagrangianField F) (hG : IsPotentialLagrangianField G) :
    IsPotentialLagrangianField (F - G) := by
  rcases hF with ⟨Φ, hΦ⟩
  rcases hG with ⟨Ψ, hΨ⟩
  exact ⟨Φ - Ψ, hΦ.sub hΨ⟩

/-- Over a commutative ring without nonzero `ℕ`-torsion, any two potentials `Φ` and `Ψ` for the
same polynomial vector field `F` differ by the constant polynomial `C (constantCoeff (Φ - Ψ))`. -/
theorem IsPotentialFor.sub_eq_C_constantCoeff [NoZeroSMulDivisors ℕ R]
    {Φ Ψ : MvPolynomial σ R} {F : σ → MvPolynomial σ R}
    (hΦ : IsPotentialFor Φ F) (hΨ : IsPotentialFor Ψ F) :
    Φ - Ψ = C (constantCoeff (Φ - Ψ)) := by
  apply gradient_eq_zero_iff.mp
  simpa using (hΦ.sub hΨ).gradient_eq

/-- Over a commutative ring without nonzero `ℕ`-torsion, two potentials `Φ` and `Ψ` for the same
polynomial vector field `F` with equal constant coefficients coincide. -/
theorem IsPotentialFor.eq_of_constantCoeff_eq [NoZeroSMulDivisors ℕ R]
    {Φ Ψ : MvPolynomial σ R} {F : σ → MvPolynomial σ R}
    (hΦ : IsPotentialFor Φ F) (hΨ : IsPotentialFor Ψ F)
    (hc : constantCoeff Φ = constantCoeff Ψ) : Φ = Ψ := by
  have hsub := hΦ.sub_eq_C_constantCoeff hΨ
  rw [map_sub, hc, sub_self, C_0] at hsub
  exact sub_eq_zero.mp hsub

end Ring

/-! ### Euler–Poincaré potential operator and the algebraic Poincaré equivalence -/

section EulerHelpers

variable {R σ : Type*} [CommSemiring R]

private def multiDeg (m : σ →₀ ℕ) : ℕ :=
  m.sum fun _ k ↦ k

private lemma multiDeg_eq_zero_iff {m : σ →₀ ℕ} : multiDeg m = 0 ↔ m = 0 := by
  constructor
  · intro h
    by_contra hm
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm
    have hmi : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hle : m i ≤ multiDeg m :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    omega
  · rintro rfl
    exact Finsupp.sum_zero_index

private lemma sum_X_mul_pderiv_monomial [Fintype σ] (m : σ →₀ ℕ) (c : R) :
    ∑ j : σ, X j * pderiv j (monomial m c) = monomial m (multiDeg m • c) := by
  have hdeg : ∑ j : σ, m j = multiDeg m :=
    (Finsupp.sum_fintype m (fun _ k ↦ k) (fun _ ↦ rfl)).symm
  simp_rw [X_mul_pderiv_monomial, ← Finset.sum_smul, hdeg, smul_monomial]

private lemma sum_X_mul_pderiv_add [Fintype σ] (p q : MvPolynomial σ R) :
    (∑ j : σ, X j * pderiv j (p + q)) =
      (∑ j : σ, X j * pderiv j p) + ∑ j : σ, X j * pderiv j q := by
  simp_rw [map_add, mul_add, Finset.sum_add_distrib]

end EulerHelpers

section Poincare

variable {R σ : Type*} [CommRing R] [Algebra ℚ R]

private def coeffLinearMap : MvPolynomial σ R →ₗ[R] (σ →₀ ℕ) →₀ R where
  toFun := AddMonoidAlgebra.coeff
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def ratScaleLinearMap (q : ℚ) : R →ₗ[R] R where
  toFun c := q • c
  map_add' x y := smul_add q x y
  map_smul' r x := smul_comm q r x

private def monomialScaleLinearMap (w : (σ →₀ ℕ) → ℚ) :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  (Finsupp.lsum R fun m ↦ (monomial m).comp (ratScaleLinearMap (w m))).comp coeffLinearMap

private lemma monomialScaleLinearMap_monomial (w : (σ →₀ ℕ) → ℚ)
    (m : σ →₀ ℕ) (c : R) :
    monomialScaleLinearMap w (monomial m c) = monomial m (w m • c) := by
  change Finsupp.lsum R _ (Finsupp.single m c) = _
  rw [Finsupp.lsum_single]
  rfl

private lemma coeff_monomialScaleLinearMap (w : (σ →₀ ℕ) → ℚ)
    (G : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (monomialScaleLinearMap w G).coeff m = w m • G.coeff m := by
  classical
  induction G using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, smul_add]
  | monomial n c =>
    rw [monomialScaleLinearMap_monomial, coeff_monomial, coeff_monomial]
    split_ifs with hnm
    · subst hnm
      rfl
    · simp

private def invDegreeTransform : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  monomialScaleLinearMap fun m ↦ if multiDeg m = 0 then 0 else (multiDeg m : ℚ)⁻¹

private def invSuccDegreeTransform : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  monomialScaleLinearMap fun n ↦ ((multiDeg n + 1 : ℕ) : ℚ)⁻¹

private lemma invDegreeTransform_monomial (m : σ →₀ ℕ) (c : R) :
    invDegreeTransform (monomial m c) =
      if multiDeg m = 0 then 0 else monomial m ((multiDeg m : ℚ)⁻¹ • c) := by
  rw [invDegreeTransform, monomialScaleLinearMap_monomial]
  split_ifs <;> simp

private lemma invSuccDegreeTransform_monomial (n : σ →₀ ℕ) (d : R) :
    invSuccDegreeTransform (monomial n d) =
      monomial n (((multiDeg n + 1 : ℕ) : ℚ)⁻¹ • d) :=
  monomialScaleLinearMap_monomial _ n d

private lemma pderiv_invDegreeTransform (i : σ) (G : MvPolynomial σ R) :
    pderiv i (invDegreeTransform G) = invSuccDegreeTransform (pderiv i G) := by
  induction G using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m c =>
    rw [invDegreeTransform_monomial, pderiv_monomial]
    by_cases hmi : m i = 0
    · split_ifs <;> simp [hmi]
    · have hm : multiDeg m ≠ 0 :=
        mt multiDeg_eq_zero_iff.mp fun h0 ↦ hmi (by simp [h0])
      have hdeg : multiDeg (m - Finsupp.single i 1) + 1 = multiDeg m := by
        have h1 : multiDeg (Finsupp.single i 1) = 1 :=
          Finsupp.sum_single_index (h := fun _ k ↦ k) rfl
        have hadd : multiDeg (m - Finsupp.single i 1 + Finsupp.single i 1) =
            multiDeg (m - Finsupp.single i 1) + multiDeg (Finsupp.single i 1) :=
          Finsupp.sum_add_index' (h := fun _ k ↦ k) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
        rw [Finsupp.sub_add_single_one_cancel hmi, h1] at hadd
        exact hadd.symm
      simp only [hm, ↓reduceIte, pderiv_monomial, invSuccDegreeTransform_monomial, hdeg,
        smul_mul_assoc]

private lemma inv_natCast_smul_nsmul {n : ℕ} (hn : n ≠ 0) (c : R) :
    ((n : ℚ)⁻¹) • (n • c) = c := by
  rw [← Nat.cast_smul_eq_nsmul ℚ n c, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]

private lemma invSuccDegreeTransform_add_sum_X_mul_pderiv [Fintype σ] (H : MvPolynomial σ R) :
    invSuccDegreeTransform (H + ∑ j : σ, X j * pderiv j H) = H := by
  induction H using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [sum_X_mul_pderiv_add, add_add_add_comm, map_add, hp, hq]
  | monomial m c =>
    rw [sum_X_mul_pderiv_monomial, ← map_add, invSuccDegreeTransform_monomial]
    have hc : c + multiDeg m • c = (multiDeg m + 1) • c := by
      rw [succ_nsmul, add_comm]
    rw [hc, inv_natCast_smul_nsmul (Nat.succ_ne_zero _)]

private lemma invDegreeTransform_sum_X_mul_pderiv [Fintype σ] (H : MvPolynomial σ R) :
    invDegreeTransform (∑ j : σ, X j * pderiv j H) = H - C (constantCoeff H) := by
  induction H using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [sum_X_mul_pderiv_add, map_add, hp, hq, map_add, map_add]
    abel
  | monomial m c =>
    classical
    rw [sum_X_mul_pderiv_monomial, invDegreeTransform_monomial]
    by_cases hm : multiDeg m = 0
    · have hm0 : m = 0 := multiDeg_eq_zero_iff.mp hm
      subst hm0
      simp [hm]
    · have hm0 : m ≠ 0 := mt multiDeg_eq_zero_iff.mpr hm
      simp only [hm, ↓reduceIte, inv_natCast_smul_nsmul hm, constantCoeff_monomial, hm0, C_0,
        sub_zero]

private lemma poincarePotentialAux_eq (P : MvPolynomial σ R) :
    (P.coeff.sum fun m c ↦
      if (m.sum fun _ k ↦ k) = 0 then (0 : MvPolynomial σ R)
      else monomial m (((m.sum fun _ k ↦ k : ℕ) : ℚ)⁻¹ • c)) =
      invDegreeTransform P := by
  rw [invDegreeTransform, monomialScaleLinearMap, LinearMap.comp_apply, Finsupp.lsum_apply]
  refine Finsupp.sum_congr fun m _ ↦ ?_
  dsimp [coeffLinearMap, ratScaleLinearMap, multiDeg]
  by_cases hm : (m.sum fun _ k ↦ k) = 0 <;> simp [hm]

section Fintype

variable [Fintype σ]

/-- The `R`-linear Euler–Poincaré radial potential operator
`(σ → MvPolynomial σ R) →ₗ[R] MvPolynomial σ R` over `ℚ`-algebras with `[Fintype σ]`,
scaling each nonconstant homogeneous monomial of `∑ j, X j * F j` by the reciprocal of its total
degree and annihilating the constant term. -/
@[expose] def poincarePotential : (σ → MvPolynomial σ R) →ₗ[R] MvPolynomial σ R where
  toFun F :=
    (∑ j : σ, X j * F j).coeff.sum fun m c ↦
      if (m.sum fun _ k ↦ k) = 0 then 0
      else monomial m (((m.sum fun _ k ↦ k : ℕ) : ℚ)⁻¹ • c)
  map_add' F G := by
    have hsum : (∑ j : σ, X j * (F + G) j) =
        (∑ j : σ, X j * F j) + ∑ j : σ, X j * G j := by
      simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    simp_rw [poincarePotentialAux_eq, hsum, map_add]
  map_smul' r F := by
    have hsum : (∑ j : σ, X j * (r • F) j) = r • ∑ j : σ, X j * F j := by
      simp_rw [Pi.smul_apply, mul_smul_comm, Finset.smul_sum]
    simp_rw [poincarePotentialAux_eq, hsum, map_smul, RingHom.id_apply]

/-- Explicit monomial-sum formula for `PaperLib.MvPolynomial.poincarePotential` applied to a
polynomial vector field `F`. -/
lemma poincarePotential_def (F : σ → MvPolynomial σ R) :
    poincarePotential F =
      (∑ j : σ, X j * F j).coeff.sum fun m c ↦
        if (m.sum fun _ k ↦ k) = 0 then 0
        else monomial m (((m.sum fun _ k ↦ k : ℕ) : ℚ)⁻¹ • c) :=
  rfl

private lemma poincarePotential_eq_invDegreeTransform (F : σ → MvPolynomial σ R) :
    poincarePotential F = invDegreeTransform (∑ j : σ, X j * F j) :=
  poincarePotentialAux_eq _

/-- Coefficient formula for `PaperLib.MvPolynomial.poincarePotential F` at `m : σ →₀ ℕ`. -/
lemma coeff_poincarePotential (F : σ → MvPolynomial σ R) (m : σ →₀ ℕ) :
    (poincarePotential F).coeff m =
      if (m.sum fun _ k ↦ k) = 0 then 0
      else ((m.sum fun _ k ↦ k : ℕ) : ℚ)⁻¹ • (∑ j : σ, X j * F j).coeff m := by
  rw [poincarePotential_eq_invDegreeTransform, invDegreeTransform, coeff_monomialScaleLinearMap]
  dsimp [multiDeg]
  by_cases hm : (m.sum fun _ k ↦ k) = 0 <;> simp [hm]

/-- The Euler–Poincaré potential of any polynomial vector field `F` has zero constant term. -/
@[simp]
lemma constantCoeff_poincarePotential (F : σ → MvPolynomial σ R) :
    constantCoeff (poincarePotential F) = 0 := by
  rw [constantCoeff_eq, coeff_poincarePotential]
  simp

/-- On the formal gradient of any polynomial `Φ`, `poincarePotential` recovers `Φ` minus its
constant term `C (constantCoeff Φ)`. -/
@[simp]
theorem poincarePotential_gradient (Φ : MvPolynomial σ R) :
    poincarePotential (gradient Φ) = Φ - C (constantCoeff Φ) := by
  rw [poincarePotential_eq_invDegreeTransform]
  exact invDegreeTransform_sum_X_mul_pderiv Φ

/-- Algebraic Poincaré lemma (right-inverse form): over a `ℚ`-algebra `R` with `[Fintype σ]`, if
`F` is a Lagrangian polynomial vector field, then `poincarePotential F` is a polynomial potential
for `F`. -/
theorem IsLagrangianField.isPotentialFor_poincarePotential {F : σ → MvPolynomial σ R}
    (hF : IsLagrangianField F) : IsPotentialFor (poincarePotential F) F := by
  intro i
  rw [poincarePotential_eq_invDegreeTransform, pderiv_invDegreeTransform, map_sum]
  have hderiv : (∑ j : σ, pderiv i (X j * F j)) =
      (∑ j : σ, pderiv i (X j) * F j) + ∑ j : σ, X j * pderiv i (F j) := by
    simp_rw [pderiv_mul]
    exact Finset.sum_add_distrib
  have hfirst : ∑ j : σ, pderiv i (X j) * F j = F i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      simp [hne]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  have hsecond : (∑ j : σ, X j * pderiv i (F j)) = ∑ j : σ, X j * pderiv j (F i) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hF i j]
  rw [hderiv, hfirst, hsecond]
  exact invSuccDegreeTransform_add_sum_X_mul_pderiv (F i)

/-- Over a `ℚ`-algebra `R` with `[Fintype σ]`, `gradient (poincarePotential F) = F` for every
Lagrangian polynomial vector field `F`. -/
@[grind =]
lemma gradient_poincarePotential_of_isLagrangianField {F : σ → MvPolynomial σ R}
    (hF : IsLagrangianField F) : gradient (poincarePotential F) = F :=
  hF.isPotentialFor_poincarePotential.gradient_eq

end Fintype

section Finite

variable [Finite σ]

/-- Algebraic Poincaré equivalence: over a `ℚ`-algebra `R` on a finite variable type `σ`, a
polynomial field is a potential Lagrangian field if and only if it is a Lagrangian field. -/
theorem isPotentialLagrangianField_iff_isLagrangianField {F : σ → MvPolynomial σ R} :
    IsPotentialLagrangianField F ↔ IsLagrangianField F := by
  let _ : Fintype σ := Fintype.ofFinite σ
  exact ⟨IsPotentialLagrangianField.isLagrangianField,
    fun hF ↦ ⟨poincarePotential F, hF.isPotentialFor_poincarePotential⟩⟩

variable (R σ) in
/-- Over a `ℚ`-algebra `R` on a finite variable type `σ`, the `R`-submodules of potential
Lagrangian fields and Lagrangian fields coincide. -/
theorem potentialLagrangianFieldSubmodule_eq_lagrangianFieldSubmodule :
    potentialLagrangianFieldSubmodule R σ = lagrangianFieldSubmodule R σ := by
  ext F
  exact isPotentialLagrangianField_iff_isLagrangianField

/-- Over a `ℚ`-algebra `R` on a finite variable type `σ`, every Lagrangian polynomial field `F`
admits a unique polynomial potential with zero constant term. -/
theorem existsUnique_isPotentialFor_and_constantCoeff_eq_zero {F : σ → MvPolynomial σ R}
    (hF : IsLagrangianField F) :
    ∃! Φ : MvPolynomial σ R, IsPotentialFor Φ F ∧ constantCoeff Φ = 0 := by
  let _ : Fintype σ := Fintype.ofFinite σ
  refine ⟨poincarePotential F,
    ⟨hF.isPotentialFor_poincarePotential, constantCoeff_poincarePotential F⟩, ?_⟩
  rintro Ψ ⟨hΨ, hΨ0⟩
  have hgrad : poincarePotential F = poincarePotential (gradient Ψ) := by
    rw [hΨ.gradient_eq]
  rw [poincarePotential_gradient, hΨ0, C_0, sub_zero] at hgrad
  exact hgrad.symm

end Finite

end Poincare

/-! ### Integral, positive-characteristic, and non-Lagrangian obstructions -/

section Obstructions

/-- If `Φ : MvPolynomial σ R` has vanishing partial derivatives in all directions `j ≠ i`, then
the single-coordinate vector field `Pi.single i Φ` is a Lagrangian field. -/
lemma isLagrangianField_piSingle_of_pderiv_eq_zero {R σ : Type*} [CommSemiring R] [DecidableEq σ]
    {i : σ} {Φ : MvPolynomial σ R} (hΦ : ∀ j : σ, j ≠ i → pderiv j Φ = 0) :
    IsLagrangianField (Pi.single i Φ) := by
  intro j k
  by_cases hj : j = i <;> by_cases hk : k = i
  · subst hj hk
    rfl
  · subst hj
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hk, map_zero, hΦ k hk]
  · subst hk
    rw [Pi.single_eq_of_ne hj, Pi.single_eq_same, map_zero, hΦ j hj]
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hk, map_zero, map_zero]

/-- For any variable index `i : σ` and exponent `m : ℕ`, the single-coordinate polynomial field
`Pi.single i (X i ^ m)` is a Lagrangian field. -/
theorem isLagrangianField_piSingle_X_pow {R σ : Type*} [CommSemiring R] [DecidableEq σ]
    (i : σ) (m : ℕ) : IsLagrangianField (Pi.single i (X i ^ m : MvPolynomial σ R)) := by
  refine isLagrangianField_piSingle_of_pderiv_eq_zero fun j hj ↦ ?_
  rw [pderiv_pow, pderiv_X_of_ne hj.symm, mul_zero]

/-- For any variable index `i : σ`, the single-coordinate polynomial field `Pi.single i (X i)` is
a Lagrangian field. -/
theorem isLagrangianField_piSingle_X {R σ : Type*} [CommSemiring R] [DecidableEq σ] (i : σ) :
    IsLagrangianField (Pi.single i (X i : MvPolynomial σ R)) := by
  simpa using isLagrangianField_piSingle_X_pow (R := R) i 1

/-- Integral obstruction: over `ℤ`, the Lagrangian polynomial field `Pi.single i (X i)` admits no
polynomial potential in `MvPolynomial σ ℤ` because `2` is not invertible in `ℤ`. -/
theorem not_isPotentialLagrangianField_piSingle_X_int {σ : Type*} [DecidableEq σ] (i : σ) :
    ¬ IsPotentialLagrangianField (Pi.single i (X i : MvPolynomial σ ℤ)) := by
  rintro ⟨Φ, hΦ⟩
  have hi := congr_arg (fun p ↦ p.coeff (Finsupp.single i 1)) (hΦ i)
  rw [Pi.single_eq_same, coeff_pderiv, Finsupp.single_eq_same, X, coeff_monomial] at hi
  simp only [↓reduceIte] at hi
  norm_num at hi
  omega

/-- Concrete `Fin 2` specialization over `ℤ`: `Pi.single 0 (X 0)` is Lagrangian yet not a
potential Lagrangian field, without requiring external `[DecidableEq]` assumptions. -/
theorem isLagrangianField_and_not_isPotentialLagrangianField_fin_two_int :
    IsLagrangianField (Pi.single (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) ℤ)) ∧
      ¬ IsPotentialLagrangianField (Pi.single (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) ℤ)) :=
  ⟨isLagrangianField_piSingle_X 0, not_isPotentialLagrangianField_piSingle_X_int 0⟩

/-- Over `ℤ` in two variables, there exists a Lagrangian polynomial vector field that is not a
potential Lagrangian field. -/
theorem exists_isLagrangianField_and_not_isPotentialLagrangianField_int :
    ∃ F : Fin 2 → MvPolynomial (Fin 2) ℤ,
      IsLagrangianField F ∧ ¬ IsPotentialLagrangianField F :=
  ⟨Pi.single 0 (X 0), isLagrangianField_and_not_isPotentialLagrangianField_fin_two_int⟩

/-- In characteristic `p`, the formal gradient of `X i ^ p` vanishes identically. -/
theorem gradient_X_pow_char {R σ : Type*} [CommSemiring R] (p : ℕ) [CharP R p] (i : σ) :
    gradient (X i ^ p : MvPolynomial σ R) = 0 := by
  funext j
  rw [gradient_apply, pderiv_pow, ← C_eq_natCast, CharP.cast_eq_zero R p, C_0, zero_mul, zero_mul]
  rfl

private lemma X_pow_ne_C_constantCoeff {R σ : Type*} [CommSemiring R] [Nontrivial R]
    {n : ℕ} (hn : n ≠ 0) (i : σ) :
    (X i ^ n : MvPolynomial σ R) ≠ C (constantCoeff (X i ^ n)) := by
  classical
  intro h
  have hsingle : (Finsupp.single i n : σ →₀ ℕ) ≠ 0 := by
    intro hs
    have := congr_arg (fun f : σ →₀ ℕ ↦ f i) hs
    simp [hn] at this
  have hc := congr_arg (fun q ↦ q.coeff (Finsupp.single i n)) h
  rw [X_pow_eq_monomial, coeff_monomial, constantCoeff_monomial] at hc
  simp [hsingle] at hc

/-- Positive-characteristic kernel obstruction: in characteristic `p ≥ 2` over a nontrivial
commutative semiring `R`, `X i ^ p` has zero formal gradient yet is not equal to the constant
polynomial of its constant term. -/
theorem gradient_X_pow_char_eq_zero_and_ne_C_constantCoeff {R σ : Type*} [CommSemiring R]
    [Nontrivial R] {p : ℕ} [CharP R p] (hp : 2 ≤ p) (i : σ) :
    gradient (X i ^ p : MvPolynomial σ R) = 0 ∧
      (X i ^ p : MvPolynomial σ R) ≠ C (constantCoeff (X i ^ p)) :=
  ⟨gradient_X_pow_char p i, X_pow_ne_C_constantCoeff (by omega) i⟩

/-- Positive-characteristic Poincaré obstruction: in characteristic `p ≥ 2` over a nontrivial
commutative semiring `R`, the Lagrangian field `Pi.single i (X i ^ (p - 1))` admits no polynomial
potential. -/
theorem not_isPotentialLagrangianField_piSingle_X_pow_char_sub_one {R σ : Type*} [CommSemiring R]
    [Nontrivial R] {p : ℕ} [CharP R p] [DecidableEq σ] (hp : 2 ≤ p) (i : σ) :
    ¬ IsPotentialLagrangianField (Pi.single i (X i ^ (p - 1) : MvPolynomial σ R)) := by
  rintro ⟨Φ, hΦ⟩
  have hi := congr_arg (fun q ↦ q.coeff (Finsupp.single i (p - 1))) (hΦ i)
  have hcast : (((Finsupp.single i (p - 1) : σ →₀ ℕ) i : R) + 1) = 0 := by
    rw [Finsupp.single_eq_same, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
    exact CharP.cast_eq_zero R p
  rw [Pi.single_eq_same, coeff_pderiv, hcast, mul_zero, X_pow_eq_monomial, coeff_monomial] at hi
  simp only [↓reduceIte] at hi
  exact zero_ne_one hi

/-- Combined positive-characteristic obstruction: for `p ≥ 2` and `[CharP R p]` over a nontrivial
commutative semiring `R`, `Pi.single i (X i ^ (p - 1))` is Lagrangian yet not a potential field. -/
theorem isLagrangianField_and_not_isPotentialLagrangianField_piSingle_char {R σ : Type*}
    [CommSemiring R] [Nontrivial R] {p : ℕ} [CharP R p] [DecidableEq σ] (hp : 2 ≤ p) (i : σ) :
    IsLagrangianField (Pi.single i (X i ^ (p - 1) : MvPolynomial σ R)) ∧
      ¬ IsPotentialLagrangianField (Pi.single i (X i ^ (p - 1) : MvPolynomial σ R)) :=
  ⟨isLagrangianField_piSingle_X_pow i (p - 1),
    not_isPotentialLagrangianField_piSingle_X_pow_char_sub_one hp i⟩

/-- In characteristic `p ≥ 2` over a nontrivial commutative semiring `R`, there exists a
two-variable Lagrangian polynomial vector field that admits no polynomial potential. -/
theorem exists_isLagrangianField_and_not_isPotentialLagrangianField_char {R : Type*}
    [CommSemiring R] [Nontrivial R] {p : ℕ} [CharP R p] (hp : 2 ≤ p) :
    ∃ F : Fin 2 → MvPolynomial (Fin 2) R,
      IsLagrangianField F ∧ ¬ IsPotentialLagrangianField F :=
  ⟨Pi.single 0 (X 0 ^ (p - 1)),
    isLagrangianField_and_not_isPotentialLagrangianField_piSingle_char hp 0⟩

/-- Non-Lagrangian shear witness: over any nontrivial commutative semiring `R`, the two-variable
polynomial vector field `![X 1, 0]` is not a Lagrangian field. -/
theorem not_isLagrangianField_vecCons_X_one_zero {R : Type*} [CommSemiring R] [Nontrivial R] :
    ¬ IsLagrangianField ![(X 1 : MvPolynomial (Fin 2) R), 0] := by
  intro h
  have h01 := h 0 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    pderiv_X_self, map_zero] at h01
  exact one_ne_zero h01

/-- Over any nontrivial commutative semiring `R`, the two-variable polynomial vector field
`![X 1, 0]` is not a potential Lagrangian field. -/
theorem not_isPotentialLagrangianField_vecCons_X_one_zero {R : Type*}
    [CommSemiring R] [Nontrivial R] :
    ¬ IsPotentialLagrangianField ![(X 1 : MvPolynomial (Fin 2) R), 0] :=
  fun h ↦ not_isLagrangianField_vecCons_X_one_zero h.isLagrangianField

/-- Non-vacuity witness: over any nontrivial commutative semiring `R`, there exists a nonzero
two-variable potential Lagrangian polynomial vector field. -/
theorem exists_isPotentialLagrangianField_ne_zero {R : Type*} [CommSemiring R] [Nontrivial R] :
    ∃ F : Fin 2 → MvPolynomial (Fin 2) R, F ≠ 0 ∧ IsPotentialLagrangianField F := by
  refine ⟨gradient (X 0 : MvPolynomial (Fin 2) R), ?_, isPotentialLagrangianField_gradient _⟩
  intro h
  have h0 := congr_fun h 0
  simp at h0

/-- Non-vacuity witness: over any nontrivial commutative semiring `R`, there exists a nonzero
two-variable Lagrangian polynomial vector field. -/
theorem exists_isLagrangianField_ne_zero {R : Type*} [CommSemiring R] [Nontrivial R] :
    ∃ F : Fin 2 → MvPolynomial (Fin 2) R, F ≠ 0 ∧ IsLagrangianField F := by
  obtain ⟨F, hne, hF⟩ := exists_isPotentialLagrangianField_ne_zero (R := R)
  exact ⟨F, hne, hF.isLagrangianField⟩

/-- Non-tautology witness: over any nontrivial commutative semiring `R`, there exists a two-variable
polynomial vector field that is not a Lagrangian field. -/
theorem exists_not_isLagrangianField {R : Type*} [CommSemiring R] [Nontrivial R] :
    ∃ F : Fin 2 → MvPolynomial (Fin 2) R, ¬ IsLagrangianField F :=
  ⟨![X 1, 0], not_isLagrangianField_vecCons_X_one_zero⟩

/-- Non-tautology witness: over any nontrivial commutative semiring `R`, there exists a two-variable
polynomial vector field that is not a potential Lagrangian field. -/
theorem exists_not_isPotentialLagrangianField {R : Type*} [CommSemiring R] [Nontrivial R] :
    ∃ F : Fin 2 → MvPolynomial (Fin 2) R, ¬ IsPotentialLagrangianField F :=
  ⟨![X 1, 0], not_isPotentialLagrangianField_vecCons_X_one_zero⟩

end Obstructions

end PaperLib.MvPolynomial

end
