module

public import PaperLib.Algebra.OreExtension.SigmaDerivation
public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Algebra.OreExtension.Degree

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Abel

/-!
# Module Structure, Inner Derivations, and Power-Commutation Calculus for Skew Derivations

This module develops the algebraic calculus, inner derivation theory, affine variable-translation
isomorphisms, and power-commutation operators for `σ`-derivations (`TauCeti.SigmaDerivation`) and
their associated Ore extensions (`TauCeti.OreExtension`), building on and re-exporting the module
structure, linear embeddings, constants subalgebra, scalar/unit-inverse identities, inner
derivation foundation, and matrix witness from `PaperLib.Algebra.OreExtension.SigmaDerivation`:

1. **Module structure and calculus on `TauCeti.SigmaDerivation σ`**:
   pointwise `AddCommMonoid`, `Module k`, `AddCommGroup`, and the `k`-linear embedding
   `toLinearMapLinear` (re-exported from `PaperLib.Algebra.OreExtension.SigmaDerivation`),
   natural and integer scalar-cast lemmas `coe_nsmul` and `coe_zsmul`, and division-ring
   inversion `δ a⁻¹ = -σ a⁻¹ * δ a * a⁻¹` (`map_inv`).
2. **Constant and `(σ, δ)`-fixed subobjects**:
   `constantSubsemiring`, `constantSubring`, and `constantSubfield` alongside the re-exported
   `k`-subalgebra `constants` (`{a | δ a = 0}`), together with `fixedSubalgebra`
   (`{a | σ a = a ∧ δ a = 0}`), `fixedSubalgebra_le_constants`, and the commutation
   characterization for `X` and `C a` (`PaperLib.OreExtension.commute_X_C_iff`).
3. **Inner `σ`-derivations and affine variable translation**:
   inner skew derivations `inner σ c` (`a ↦ c * a - σ a * c`), `innerLinear`, `IsInner`, and
   `innerSubmodule` (re-exported from `PaperLib.Algebra.OreExtension.SigmaDerivation`),
   commutative untwisted vanishing (`inner_id_eq_zero`, `isInner_id_iff_eq_zero`), explicit
   `k`-algebra equivalences `PaperLib.OreExtension.translateXAlgEquiv` and
   `PaperLib.OreExtension.innerAlgEquiv`, and
   `PaperLib.OreExtension.exists_X_sub_C_mul_C_eq_iff_isInner`.
4. **Power-commutation operators (`skewPowMap`)**:
   `skewPowMap δ n j : R →ₗ[k] R` governing `X ^ n * C a = ∑ j ∈ range (n + 1), monomial j
   (skewPowMap δ n j a)`, diagonal/boundary/vanishing rules, pure-twist and pure-derivation
   binomial formulas, `PaperLib.OreExtension.coeff_mul_C`, and the generalized `(σ, δ)`-Leibniz
   rule `skewPowMap_mul`.
5. **Non-vacuity and non-tautology witnesses**:
   a nonzero inner derivation on `Matrix (Fin 2) (Fin 2) ℤ`
   (`exists_isInner_and_ne_zero_matrix_int`, re-exported from
   `PaperLib.Algebra.OreExtension.SigmaDerivation`) and an outer derivation on `Polynomial ℚ`
   via formal differentiation (`exists_not_isInner_polynomial_rat`).

## Main declarations

* `PaperLib.SigmaDerivation.coe_nsmul`, `PaperLib.SigmaDerivation.coe_zsmul` (alongside
  re-exported `instAddCommMonoid`, `instModule`, `instAddCommGroup`, `toLinearMapLinear` from
  `PaperLib.Algebra.OreExtension.SigmaDerivation`): natural and integer scalar-cast coercion
  lemmas on `SigmaDerivation σ`.
* `PaperLib.SigmaDerivation.map_inv` (alongside re-exported `map_natCast`, `map_intCast`,
  `map_algebraMap`, `map_pow_two`, `map_units_inv`): division-ring inverse rule.
* `PaperLib.SigmaDerivation.constantSubsemiring`, `PaperLib.SigmaDerivation.constantSubring`,
  `PaperLib.SigmaDerivation.constantSubfield`, `PaperLib.SigmaDerivation.fixedSubalgebra`,
  `PaperLib.SigmaDerivation.fixedSubalgebra_le_constants`, `PaperLib.OreExtension.commute_X_C_iff`
  (alongside re-exported `constants` from `PaperLib.Algebra.OreExtension.SigmaDerivation`):
  constant subobjects and the commutation characterization for `X` and `C a`.
* `PaperLib.SigmaDerivation.inner_id_eq_zero`, `PaperLib.SigmaDerivation.isInner_id_iff_eq_zero`
  (alongside re-exported `inner`, `innerLinear`, `IsInner`, `innerSubmodule` from
  `PaperLib.Algebra.OreExtension.SigmaDerivation`): commutative untwisted triviality of inner
  `σ`-derivations.
* `PaperLib.OreExtension.translateXAlgEquiv`, `PaperLib.OreExtension.innerAlgEquiv`,
  `PaperLib.OreExtension.forall_X_sub_C_mul_C_eq_iff_eq_inner`,
  `PaperLib.OreExtension.exists_X_sub_C_mul_C_eq_iff_isInner`:
  affine variable translation and reduction of inner `σ`-derivations to pure twists.
* `PaperLib.SigmaDerivation.skewPowMap`, `PaperLib.SigmaDerivation.skewPowMap_zero_derivation`,
  `PaperLib.SigmaDerivation.skewPowMap_id`, `PaperLib.SigmaDerivation.skewPowMap_mul`,
  `PaperLib.OreExtension.X_pow_mul_C`, `PaperLib.OreExtension.coeff_X_pow_mul_C`,
  `PaperLib.OreExtension.coeff_mul_C`:
  `(σ, δ)` power-commutation operators and right-constant multiplication expansions.
* `PaperLib.SigmaDerivation.exists_not_isInner_polynomial_rat` (alongside re-exported
  `exists_isInner_and_ne_zero_matrix_int` from `PaperLib.Algebra.OreExtension.SigmaDerivation`):
  domain-authentic `[Nontrivial]` witnesses for `¬ IsInner` and `IsInner`.
-/

public section

open TauCeti

namespace PaperLib.SigmaDerivation

/-! ### 1. Module structure, algebraic calculus, and constant subalgebras -/

section Semiring

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R] {σ : R →ₐ[k] R}

/-- Coercion of `n • δ` to a function is `n • ⇑δ`. -/
@[norm_cast] theorem coe_nsmul (n : ℕ) (δ : TauCeti.SigmaDerivation σ) :
    ⇑(n • δ) = n • ⇑δ := rfl

/-- The subsemiring `{a : R | δ a = 0}` of constants of a `σ`-derivation `δ`. -/
@[expose] def constantSubsemiring (δ : TauCeti.SigmaDerivation σ) : Subsemiring R where
  carrier := {a : R | δ a = 0}
  zero_mem' := map_zero δ
  one_mem' := δ.map_one
  add_mem' {a b} ha hb := by
    change δ (a + b) = 0; change δ a = 0 at ha; change δ b = 0 at hb
    rw [map_add, ha, hb, add_zero]
  mul_mem' {a b} ha hb := by
    change δ (a * b) = 0; change δ a = 0 at ha; change δ b = 0 at hb
    rw [δ.leibniz, ha, hb, mul_zero, zero_mul, add_zero]

/-- Carrier description of `constantSubsemiring`. -/
theorem constantSubsemiring_def (δ : TauCeti.SigmaDerivation σ) :
    (constantSubsemiring δ : Set R) = {a : R | δ a = 0} := rfl

/-- Membership in `constantSubsemiring δ` holds if and only if `δ a = 0`. -/
@[simp, grind =] theorem mem_constantSubsemiring_iff {δ : TauCeti.SigmaDerivation σ} {a : R} :
    a ∈ constantSubsemiring δ ↔ δ a = 0 := Iff.rfl

/-- The `k`-subalgebra `{a : R | σ a = a ∧ δ a = 0}` of elements simultaneously fixed by `σ`
and annihilated by `δ`. -/
@[expose] def fixedSubalgebra (δ : TauCeti.SigmaDerivation σ) : Subalgebra k R where
  carrier := {a : R | σ a = a ∧ δ a = 0}
  zero_mem' := ⟨map_zero σ, map_zero δ⟩
  one_mem' := ⟨_root_.map_one σ, δ.map_one⟩
  add_mem' ha hb := ⟨by rw [map_add, ha.1, hb.1], by rw [map_add, ha.2, hb.2, add_zero]⟩
  mul_mem' ha hb :=
    ⟨by rw [map_mul, ha.1, hb.1], by rw [δ.leibniz, ha.2, hb.2, mul_zero, zero_mul, add_zero]⟩
  algebraMap_mem' c := ⟨σ.commutes c, δ.map_algebraMap c⟩

/-- Carrier description of `fixedSubalgebra`. -/
theorem fixedSubalgebra_def (δ : TauCeti.SigmaDerivation σ) :
    (fixedSubalgebra δ : Set R) = {a : R | σ a = a ∧ δ a = 0} := rfl

/-- Membership in `fixedSubalgebra δ` holds if and only if `σ a = a` and `δ a = 0`. -/
@[simp, grind =] theorem mem_fixedSubalgebra_iff {δ : TauCeti.SigmaDerivation σ} {a : R} :
    a ∈ fixedSubalgebra δ ↔ σ a = a ∧ δ a = 0 := Iff.rfl

/-- Every element of `fixedSubalgebra δ` lies in `δ.constants`. -/
theorem fixedSubalgebra_le_constants (δ : TauCeti.SigmaDerivation σ) :
    fixedSubalgebra δ ≤ δ.constants := fun _ ha ↦ ha.2

end Semiring

section Ring

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R] {σ : R →ₐ[k] R}

/-- Coercion of `(n : ℤ) • δ` to a function is `n • ⇑δ`. -/
@[norm_cast] theorem coe_zsmul (n : ℤ) (δ : TauCeti.SigmaDerivation σ) :
    ⇑(n • δ) = n • ⇑δ := rfl

/-- The subring `{a : R | δ a = 0}` of constants of a `σ`-derivation `δ` over a ring. -/
@[expose] def constantSubring (δ : TauCeti.SigmaDerivation σ) : Subring R where
  __ := constantSubsemiring δ
  neg_mem' {a} ha := by change δ (-a) = 0; change δ a = 0 at ha; rw [map_neg, ha, neg_zero]

/-- Carrier description of `constantSubring`. -/
theorem constantSubring_def (δ : TauCeti.SigmaDerivation σ) :
    (constantSubring δ : Set R) = {a : R | δ a = 0} := rfl

/-- Membership in `constantSubring δ` holds if and only if `δ a = 0`. -/
@[simp, grind =] theorem mem_constantSubring_iff {δ : TauCeti.SigmaDerivation σ} {a : R} :
    a ∈ constantSubring δ ↔ δ a = 0 := Iff.rfl

end Ring

section DivisionRing

variable {k K : Type*} [CommSemiring k] [DivisionRing K] [Algebra k K] {σ : K →ₐ[k] K}

/-- Skew-Leibniz rule for multiplicative inversion in a division ring:
`δ a⁻¹ = -σ a⁻¹ * δ a * a⁻¹` for all `a : K` (including `a = 0`, where `0⁻¹ = 0`). -/
theorem map_inv (δ : TauCeti.SigmaDerivation σ) (a : K) : δ a⁻¹ = -σ a⁻¹ * δ a * a⁻¹ := by
  by_cases ha : a = 0
  · subst ha; simp
  · have h1 : σ a⁻¹ * δ a + δ a⁻¹ * a = 0 := by
      rw [← δ.leibniz a⁻¹ a, inv_mul_cancel₀ ha, δ.map_one]
    have h2 : δ a⁻¹ * a = -σ a⁻¹ * δ a := by
      rw [neg_mul]; exact eq_neg_of_add_eq_zero_right h1
    rw [← mul_inv_cancel_right₀ ha (δ a⁻¹), h2]

/-- The constant subring of a `σ`-derivation on a division ring is closed under inversion. -/
theorem inv_mem_constantSubring {δ : TauCeti.SigmaDerivation σ} {a : K}
    (ha : a ∈ constantSubring δ) : a⁻¹ ∈ constantSubring δ := by
  rw [mem_constantSubring_iff] at ha ⊢; rw [map_inv δ, ha, mul_zero, zero_mul]

/-- The subfield (sub-division-ring) `{a : K | δ a = 0}` of constants of a `σ`-derivation on a
division ring `K` (in particular, on any field). -/
@[expose] def constantSubfield (δ : TauCeti.SigmaDerivation σ) : Subfield K where
  __ := constantSubring δ
  inv_mem' _ ha := inv_mem_constantSubring ha

/-- Carrier description of `constantSubfield`. -/
theorem constantSubfield_def (δ : TauCeti.SigmaDerivation σ) :
    (constantSubfield δ : Set K) = {a : K | δ a = 0} := rfl

/-- Membership in `constantSubfield δ` holds if and only if `δ a = 0`. -/
@[simp, grind =] theorem mem_constantSubfield_iff {δ : TauCeti.SigmaDerivation σ} {a : K} :
    a ∈ constantSubfield δ ↔ δ a = 0 := Iff.rfl

end DivisionRing

end PaperLib.SigmaDerivation

namespace PaperLib.OreExtension

open TauCeti.OreExtension

section CommuteConstant

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : TauCeti.SigmaDerivation σ}

/-- A constant `C a` commutes with the Ore indeterminate `X` in `OreExtension σ δ` if and only if
`a` belongs to `PaperLib.SigmaDerivation.fixedSubalgebra δ` (that is, `σ a = a` and `δ a = 0`). -/
theorem commute_X_C_iff {a : R} :
    Commute (X (σ := σ) (δ := δ)) (C a) ↔ a ∈ PaperLib.SigmaDerivation.fixedSubalgebra δ := by
  rw [Commute, SemiconjBy, PaperLib.SigmaDerivation.mem_fixedSubalgebra_iff]
  constructor
  · intro h
    have h1 := congrArg (fun p ↦ coeff p 1) h
    have h0 := congrArg (fun p ↦ coeff p 0) h
    simp only [coeff_X_mul_succ, coeff_X_mul_zero, coeff_C_mul, coeff_C, coeff_X, ↓reduceIte,
      Nat.add_eq_zero_iff, one_ne_zero, zero_ne_one, and_false, map_zero, add_zero, mul_one,
      mul_zero] at h1 h0
    exact ⟨h1, h0⟩
  · rintro ⟨hσ, hδ⟩; rw [X_mul_C, hσ, hδ, map_zero, add_zero]

end CommuteConstant

end PaperLib.OreExtension

/-! ### 2. Inner `σ`-derivations and affine variable-translation isomorphisms -/

namespace PaperLib.SigmaDerivation

open TauCeti.SigmaDerivation

section InnerCommRing

variable {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R]

/-- On a commutative ring with identity twist `AlgHom.id k R`, every inner derivation vanishes. -/
@[simp, grind =]
theorem inner_id_eq_zero (c : R) : inner (AlgHom.id k R) c = 0 := by ext a; simp [mul_comm]

/-- On a commutative ring with identity twist `AlgHom.id k R`, a derivation is inner if and only
if it is zero. -/
theorem isInner_id_iff_eq_zero {δ : TauCeti.SigmaDerivation (AlgHom.id k R)} :
    δ.IsInner ↔ δ = 0 :=
  ⟨eq_zero_of_isInner_id, fun h ↦ h ▸ isInner_zero⟩

end InnerCommRing

end PaperLib.SigmaDerivation

namespace PaperLib.OreExtension

open TauCeti.OreExtension

section TranslateVariable

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R] {σ : R →ₐ[k] R}

/-- Explicit `k`-algebra isomorphism `OreExtension σ (δ + inner σ c) ≃ₐ[k] OreExtension σ δ`
fixing constants `C a` and translating the Ore variable via `X ↦ X + C c` (with inverse
`X ↦ X - C c`). -/
noncomputable def translateXAlgEquiv (δ : TauCeti.SigmaDerivation σ) (c : R) :
    TauCeti.OreExtension σ (δ + TauCeti.SigmaDerivation.inner σ c) ≃ₐ[k]
      TauCeti.OreExtension σ δ :=
  AlgEquiv.ofAlgHom
    (liftAlgHom CAlgHom (X + C c) fun a ↦ by
      rw [CAlgHom_eq_C, CAlgHom_eq_C, CAlgHom_eq_C, TauCeti.SigmaDerivation.add_apply,
        TauCeti.SigmaDerivation.inner_apply, map_add, map_sub, add_mul, X_mul_C, mul_add,
        ← C_mul, ← C_mul]
      abel)
    (liftAlgHom CAlgHom (X - C c) fun a ↦ by
      rw [CAlgHom_eq_C, CAlgHom_eq_C, CAlgHom_eq_C, sub_mul, X_mul_C,
        TauCeti.SigmaDerivation.add_apply, TauCeti.SigmaDerivation.inner_apply, map_add, map_sub,
        mul_sub, ← C_mul, ← C_mul]
      abel)
    (algHom_ext (fun a ↦ by simp) (by simp))
    (algHom_ext (fun a ↦ by simp) (by simp))

/-- `translateXAlgEquiv δ c` fixes every constant Ore polynomial `C a`. -/
@[simp] theorem translateXAlgEquiv_C (δ : TauCeti.SigmaDerivation σ) (c a : R) :
    translateXAlgEquiv δ c (C a) = C a := by simp [translateXAlgEquiv]

/-- `translateXAlgEquiv δ c` sends the Ore indeterminate `X` to `X + C c`. -/
@[simp] theorem translateXAlgEquiv_X (δ : TauCeti.SigmaDerivation σ) (c : R) :
    translateXAlgEquiv δ c X = X + C c := by simp [translateXAlgEquiv]

/-- The inverse of `translateXAlgEquiv δ c` fixes every constant Ore polynomial `C a`. -/
@[simp] theorem translateXAlgEquiv_symm_C (δ : TauCeti.SigmaDerivation σ) (c a : R) :
    (translateXAlgEquiv δ c).symm (C a) = C a := by simp [translateXAlgEquiv]

/-- The inverse of `translateXAlgEquiv δ c` sends the Ore indeterminate `X` to `X - C c`. -/
@[simp] theorem translateXAlgEquiv_symm_X (δ : TauCeti.SigmaDerivation σ) (c : R) :
    (translateXAlgEquiv δ c).symm X = X - C c := by simp [translateXAlgEquiv]

/-- Under `translateXAlgEquiv δ c`, the shifted generator `X - C c` maps to `X`. -/
theorem translateXAlgEquiv_X_sub_C (δ : TauCeti.SigmaDerivation σ) (c : R) :
    translateXAlgEquiv δ c (X - C c) = X := by simp

/-- Explicit `k`-algebra isomorphism reducing an inner `σ`-derivation to the pure-twist Ore
extension `OreExtension σ 0`: constants `C a` are fixed, `X` maps to `X + C c` (so the pure-twist
generator `X - C c` maps to `X`), and the inverse maps `X` to `X - C c`. -/
noncomputable def innerAlgEquiv (σ : R →ₐ[k] R) (c : R) :
    TauCeti.OreExtension σ (TauCeti.SigmaDerivation.inner σ c) ≃ₐ[k]
      TauCeti.OreExtension σ 0 :=
  AlgEquiv.ofAlgHom
    (liftAlgHom CAlgHom (X + C c) fun a ↦ by
      rw [CAlgHom_eq_C, CAlgHom_eq_C, CAlgHom_eq_C, TauCeti.SigmaDerivation.inner_apply, map_sub,
        add_mul, X_mul_C, TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero,
        mul_add, ← C_mul, ← C_mul]
      abel)
    (liftAlgHom CAlgHom (X - C c) fun a ↦ by
      rw [CAlgHom_eq_C, CAlgHom_eq_C, CAlgHom_eq_C, sub_mul, X_mul_C,
        TauCeti.SigmaDerivation.inner_apply, map_sub, mul_sub, ← C_mul, ← C_mul,
        TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
      abel)
    (algHom_ext (fun a ↦ by simp) (by simp))
    (algHom_ext (fun a ↦ by simp) (by simp))

/-- `innerAlgEquiv σ c` fixes every constant Ore polynomial `C a`. -/
@[simp] theorem innerAlgEquiv_C (σ : R →ₐ[k] R) (c a : R) :
    innerAlgEquiv σ c (C a) = C a := by simp [innerAlgEquiv]

/-- `innerAlgEquiv σ c` sends the Ore indeterminate `X` to `X + C c`. -/
@[simp] theorem innerAlgEquiv_X (σ : R →ₐ[k] R) (c : R) :
    innerAlgEquiv σ c X = X + C c := by simp [innerAlgEquiv]

/-- The inverse of `innerAlgEquiv σ c` fixes every constant Ore polynomial `C a`. -/
@[simp] theorem innerAlgEquiv_symm_C (σ : R →ₐ[k] R) (c a : R) :
    (innerAlgEquiv σ c).symm (C a) = C a := by simp [innerAlgEquiv]

/-- The inverse of `innerAlgEquiv σ c` sends the Ore indeterminate `X` to `X - C c`. -/
@[simp] theorem innerAlgEquiv_symm_X (σ : R →ₐ[k] R) (c : R) :
    (innerAlgEquiv σ c).symm X = X - C c := by simp [innerAlgEquiv]

/-- Under `innerAlgEquiv σ c`, the untwisted generator `X - C c` maps to `X`. -/
theorem innerAlgEquiv_X_sub_C (σ : R →ₐ[k] R) (c : R) :
    innerAlgEquiv σ c (X - C c) = X := by simp

/-- For a fixed `c : R`, the shifted element `X - C c` satisfies the pure `σ`-commutation rule
`(X - C c) * C a = C (σ a) * (X - C c)` for all `a : R` if and only if `δ = inner σ c`. -/
theorem forall_X_sub_C_mul_C_eq_iff_eq_inner {δ : TauCeti.SigmaDerivation σ} {c : R} :
    (∀ a : R, (X (σ := σ) (δ := δ) - C c) * C a = C (σ a) * (X - C c)) ↔
      δ = TauCeti.SigmaDerivation.inner σ c := by
  constructor
  · intro h
    ext a
    have ha := congrArg (fun p ↦ coeff p 0) (h a)
    simp only [sub_mul, mul_sub, X_mul_C, ← C_mul, coeff_sub, coeff_add, coeff_C_mul, coeff_X,
      coeff_C, ↓reduceIte, zero_ne_one, mul_zero, zero_add, zero_sub] at ha
    rw [TauCeti.SigmaDerivation.inner_apply, sub_eq_add_neg, ← ha]; abel
  · rintro rfl a
    rw [sub_mul, mul_sub, X_mul_C, TauCeti.SigmaDerivation.inner_apply, map_sub, ← C_mul, ← C_mul]
    abel

/-- There exists a constant shift `X - C c` satisfying `(X - C c) * C a = C (σ a) * (X - C c)`
for all `a : R` if and only if `δ` is an inner `σ`-derivation. -/
theorem exists_X_sub_C_mul_C_eq_iff_isInner {δ : TauCeti.SigmaDerivation σ} :
    (∃ c : R, ∀ a : R, (X (σ := σ) (δ := δ) - C c) * C a = C (σ a) * (X - C c)) ↔ δ.IsInner := by
  simp_rw [forall_X_sub_C_mul_C_eq_iff_eq_inner, TauCeti.SigmaDerivation.isInner_iff, eq_comm]

end TranslateVariable

end PaperLib.OreExtension

/-! ### 3. `(σ, δ)` power-commutation operators (`skewPowMap`) -/

namespace PaperLib.SigmaDerivation

open TauCeti.SigmaDerivation

section SkewPowMap

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R] {σ : R →ₐ[k] R}

/-- The `k`-linear `(σ, δ)` power-commutation operator `f_{n, j} : R →ₗ[k] R` recording the sum of
all length-`n` words in `σ` and `δ` containing `j` occurrences of `σ` and `n - j` occurrences of
`δ`, so that `X ^ n * C a = ∑ j ∈ range (n + 1), monomial j (skewPowMap δ n j a)`. -/
@[expose] def skewPowMap (δ : TauCeti.SigmaDerivation σ) : ℕ → ℕ → (R →ₗ[k] R)
  | 0, 0 => LinearMap.id
  | 0, _ + 1 => 0
  | n + 1, 0 => δ.toLinearMap ∘ₗ skewPowMap δ n 0
  | n + 1, j + 1 => σ.toLinearMap ∘ₗ skewPowMap δ n j + δ.toLinearMap ∘ₗ skewPowMap δ n (j + 1)

/-- Base case `(0, 0)` of `skewPowMap`: `skewPowMap δ 0 0` is the identity `k`-linear map. -/
@[simp, grind =]
theorem skewPowMap_zero_zero (δ : TauCeti.SigmaDerivation σ) :
    skewPowMap δ 0 0 = LinearMap.id := rfl

/-- Base case `(0, j + 1)` of `skewPowMap`: `skewPowMap δ 0 (j + 1)` vanishes. -/
@[simp, grind =]
theorem skewPowMap_zero_succ (δ : TauCeti.SigmaDerivation σ) (j : ℕ) :
    skewPowMap δ 0 (j + 1) = 0 := rfl

/-- Boundary recurrence `(n + 1, 0)` of `skewPowMap`: left composition by `δ.toLinearMap`. -/
@[simp, grind =] theorem skewPowMap_succ_zero (δ : TauCeti.SigmaDerivation σ) (n : ℕ) :
    skewPowMap δ (n + 1) 0 = δ.toLinearMap ∘ₗ skewPowMap δ n 0 := rfl

/-- Pascal-type recurrence `(n + 1, j + 1)` of `skewPowMap`:
`skewPowMap δ (n + 1) (j + 1) = σ ∘ skewPowMap δ n j + δ ∘ skewPowMap δ n (j + 1)`. -/
@[simp, grind =] theorem skewPowMap_succ_succ (δ : TauCeti.SigmaDerivation σ) (n j : ℕ) :
    skewPowMap δ (n + 1) (j + 1) =
      σ.toLinearMap ∘ₗ skewPowMap δ n j + δ.toLinearMap ∘ₗ skewPowMap δ n (j + 1) := rfl

/-- The `(σ, δ)` power-commutation operator vanishes strictly above the diagonal (`n < j`). -/
theorem skewPowMap_eq_zero_of_lt {δ : TauCeti.SigmaDerivation σ} {n j : ℕ} (h : n < j) :
    skewPowMap δ n j = 0 := by
  induction n generalizing j with
  | zero => cases j with | zero => omega | succ j => rfl
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [skewPowMap_succ_succ, ih (by omega), ih (by omega), LinearMap.comp_zero,
        LinearMap.comp_zero, add_zero]

/-- On the main diagonal `j = n`, `skewPowMap δ n n` acts as the `n`-th iterate `σ^[n]`. -/
@[simp, grind =] theorem skewPowMap_self (δ : TauCeti.SigmaDerivation σ) (n : ℕ) (a : R) :
    skewPowMap δ n n a = (σ : R → R)^[n] a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [skewPowMap_succ_succ, skewPowMap_eq_zero_of_lt (Nat.lt_succ_self n)]
    simp [ih, Function.iterate_succ_apply']

/-- At `j = 0`, `skewPowMap δ n 0` acts as the `n`-th iterate `δ^[n]`. -/
@[simp, grind =] theorem skewPowMap_zero_right (δ : TauCeti.SigmaDerivation σ) (n : ℕ) (a : R) :
    skewPowMap δ n 0 a = (δ : R → R)^[n] a := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, Function.iterate_succ_apply']

/-- For the zero `σ`-derivation, `skewPowMap 0 n j a` equals `σ^[n] a` on the diagonal `j = n`
and `0` everywhere else. -/
theorem skewPowMap_zero_derivation (σ : R →ₐ[k] R) (n j : ℕ) (a : R) :
    skewPowMap (0 : TauCeti.SigmaDerivation σ) n j a =
      if j = n then (σ : R → R)^[n] a else 0 := by
  induction n generalizing j with
  | zero => cases j <;> simp
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [skewPowMap_succ_succ, toLinearMap_zero, LinearMap.zero_comp, add_zero,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply, ih j, Nat.succ_inj]
      split_ifs with h
      · subst h; rw [Function.iterate_succ_apply']
      · exact map_zero σ

/-- Binomial Leibniz formula for an untwisted derivation (`σ = AlgHom.id k R`):
`skewPowMap δ n j a = n.choose j • δ^[n - j] a` for all `n, j : ℕ` (vanishing when `n < j`). -/
theorem skewPowMap_id (δ : TauCeti.SigmaDerivation (AlgHom.id k R)) (n j : ℕ) (a : R) :
    skewPowMap δ n j a = n.choose j • (δ : R → R)^[n - j] a := by
  induction n generalizing j with
  | zero => cases j <;> simp
  | succ n ih =>
    cases j with
    | zero => simp [ih 0, Function.iterate_succ_apply']
    | succ j =>
      simp only [skewPowMap_succ_succ, LinearMap.add_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, AlgHom.id_apply, coe_toLinearMap, ih j, ih (j + 1)]
      by_cases h : j + 1 ≤ n
      · have hsub : (n - (j + 1)).succ = n - j := by omega
        rw [map_nsmul, ← Function.iterate_succ_apply' (δ : R → R), hsub, ← add_nsmul,
          ← Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub]
      · by_cases hjn : j = n
        · subst hjn; simp
        · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
            Nat.choose_eq_zero_of_lt (by omega)]
          simp

end SkewPowMap

end PaperLib.SigmaDerivation

namespace PaperLib.OreExtension

open TauCeti.OreExtension

section PowerCommutation

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : TauCeti.SigmaDerivation σ}

/-- The `j`-th left coefficient of `X ^ n * C a` in `OreExtension σ δ` is
`PaperLib.SigmaDerivation.skewPowMap δ n j a`. -/
@[simp] theorem coeff_X_pow_mul_C (n j : ℕ) (a : R) :
    coeff (X (σ := σ) (δ := δ) ^ n * C a) j = PaperLib.SigmaDerivation.skewPowMap δ n j a := by
  induction n generalizing j with
  | zero => cases j <;> simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    cases j with
    | zero => rw [coeff_X_mul_zero, ih 0]; simp
    | succ j => rw [coeff_X_mul_succ, ih j, ih (j + 1)]; simp

/-- Power-commutation expansion in `OreExtension σ δ`:
`X ^ n * C a = ∑ j ∈ Finset.range (n + 1), monomial j (skewPowMap δ n j a)`. -/
theorem X_pow_mul_C (n : ℕ) (a : R) :
    X (σ := σ) (δ := δ) ^ n * C a =
      ∑ j ∈ Finset.range (n + 1), monomial j (PaperLib.SigmaDerivation.skewPowMap δ n j a) := by
  ext m
  rw [coeff_X_pow_mul_C, finsetSum_coeff]
  by_cases hm : m < n + 1
  · rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hjm; simp [hjm]
    · intro hm'; exact absurd (Finset.mem_range.mpr hm) hm'
  · rw [Finset.sum_eq_zero, PaperLib.SigmaDerivation.skewPowMap_eq_zero_of_lt (by omega),
      LinearMap.zero_apply]
    intro j hj
    have hjm : j ≠ m := by have := Finset.mem_range.mp hj; omega
    simp [hjm]

/-- Every Ore polynomial of natural degree at most `N` equals the range-`(N + 1)` sum of its left
monomials. -/
theorem sum_range_monomial_eq_of_natDegree_le {p : TauCeti.OreExtension σ δ} {N : ℕ}
    (hp : p.natDegree ≤ N) :
    ∑ i ∈ Finset.range (N + 1), monomial i (coeff p i) = p := by
  conv_rhs => rw [← sum_monomial_eq p]
  symm
  refine Finset.sum_subset (fun i hi ↦ ?_) (fun i _ hi ↦ ?_)
  · have hi' : i ≤ N :=
      (le_natDegree_of_ne_zero
        (by simpa only [coeff_def] using Finsupp.mem_support_iff.mp hi)).trans hp
    exact Finset.mem_range.mpr (by omega)
  · have h0 : coeff p i = 0 := by simpa only [coeff_def] using Finsupp.notMem_support_iff.mp hi
    rw [h0, (monomial i).map_zero]

/-- Every Ore polynomial equals the sum of its left monomials over `Finset.range (p.natDegree + 1)`.
-/
theorem sum_range_natDegree_monomial_eq (p : TauCeti.OreExtension σ δ) :
    ∑ i ∈ Finset.range (p.natDegree + 1), monomial i (coeff p i) = p :=
  sum_range_monomial_eq_of_natDegree_le le_rfl

/-- Right-constant multiplication coefficient formula for an Ore polynomial of natural degree at
most `N`. -/
theorem coeff_mul_C_of_natDegree_le {p : TauCeti.OreExtension σ δ} {N : ℕ} (hp : p.natDegree ≤ N)
    (a : R) (j : ℕ) :
    coeff (p * C a) j =
      ∑ i ∈ Finset.range (N + 1), coeff p i * PaperLib.SigmaDerivation.skewPowMap δ i j a := by
  conv_lhs => rw [← sum_range_monomial_eq_of_natDegree_le hp]
  rw [Finset.sum_mul, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul_C]

/-- Right-constant multiplication coefficient formula in `OreExtension σ δ`:
`coeff (p * C a) j = ∑ i ∈ Finset.range (p.natDegree + 1), coeff p i * skewPowMap δ i j a`. -/
theorem coeff_mul_C (p : TauCeti.OreExtension σ δ) (a : R) (j : ℕ) :
    coeff (p * C a) j =
      ∑ i ∈ Finset.range (p.natDegree + 1),
        coeff p i * PaperLib.SigmaDerivation.skewPowMap δ i j a :=
  coeff_mul_C_of_natDegree_le le_rfl a j

end PowerCommutation

end PaperLib.OreExtension

namespace PaperLib.SigmaDerivation

section GeneralizedLeibniz

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R] {σ : R →ₐ[k] R}

/-- Generalized `(σ, δ)`-Leibniz rule for the power-commutation operators:
`skewPowMap δ n j (a * b) = ∑ i ∈ Finset.range (n + 1), skewPowMap δ n i a * skewPowMap δ i j b`. -/
theorem skewPowMap_mul (δ : TauCeti.SigmaDerivation σ) (n j : ℕ) (a b : R) :
    skewPowMap δ n j (a * b) =
      ∑ i ∈ Finset.range (n + 1), skewPowMap δ n i a * skewPowMap δ i j b := by
  have h :
      TauCeti.OreExtension.coeff
        (TauCeti.OreExtension.X (σ := σ) (δ := δ) ^ n * TauCeti.OreExtension.C (a * b)) j =
        TauCeti.OreExtension.coeff
          ((TauCeti.OreExtension.X (σ := σ) (δ := δ) ^ n * TauCeti.OreExtension.C a) *
            TauCeti.OreExtension.C b) j := by
    rw [TauCeti.OreExtension.C_mul, mul_assoc]
  rw [PaperLib.OreExtension.coeff_X_pow_mul_C,
    PaperLib.OreExtension.coeff_mul_C_of_natDegree_le
      (TauCeti.OreExtension.natDegree_X_pow_mul_C_le n a)] at h
  simpa only [PaperLib.OreExtension.coeff_X_pow_mul_C] using h

/-- Iterated `(σ, δ)`-Leibniz formula for `δ^[n] (a * b)`. -/
theorem iterate_leibniz (δ : TauCeti.SigmaDerivation σ) (n : ℕ) (a b : R) :
    (δ : R → R)^[n] (a * b) =
      ∑ i ∈ Finset.range (n + 1), skewPowMap δ n i a * (δ : R → R)^[i] b := by
  simpa only [skewPowMap_zero_right] using skewPowMap_mul δ n 0 a b

end GeneralizedLeibniz

/-! ### 4. Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Concrete negative non-tautology witness on `Polynomial ℚ`: formal differentiation defines a
`ℚ`-linear `SigmaDerivation` for the identity twist that is outer (`¬ δ.IsInner`). -/
theorem exists_not_isInner_polynomial_rat :
    ∃ δ : TauCeti.SigmaDerivation (AlgHom.id ℚ (Polynomial ℚ)), ¬ δ.IsInner := by
  let δ : TauCeti.SigmaDerivation (AlgHom.id ℚ (Polynomial ℚ)) :=
    { toLinearMap := Polynomial.derivative
      leibniz' p q := by simp [Polynomial.derivative_mul, add_comm]
      map_one' := Polynomial.derivative_one }
  refine ⟨δ, fun hInner ↦ ?_⟩
  have h0 : δ = 0 := isInner_id_iff_eq_zero.mp hInner
  have hX0 : δ Polynomial.X = 0 := by rw [h0]; rfl
  have hX1 : δ Polynomial.X = 1 := Polynomial.derivative_X
  exact one_ne_zero (hX1.symm.trans hX0)

end Witnesses

end PaperLib.SigmaDerivation
