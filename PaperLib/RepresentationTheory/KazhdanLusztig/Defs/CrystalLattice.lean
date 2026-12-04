module

public import Mathlib.Algebra.Polynomial.Laurent

/-!
# Balanced Crystal Degree Lattices and Laurent Inversion Duality

This module develops Kashiwara--Lusztig balanced crystal degree lattices in `LaurentPolynomial R`,
crystal transversality, and duality under the bar involution `LaurentPolynomial.invert`:

1. **Balanced crystal degree predicates and submodules (`IsNonposLaurentDeg`,
   `IsNonnegLaurentDeg`, `HasStrictNegLaurentDeg`, `HasStrictPosLaurentDeg`,
   `nonposLaurentSubmodule`, `nonnegLaurentSubmodule`, `strictNegLaurentSubmodule`,
   `strictPosLaurentSubmodule`)**: degree-support predicates and `R`-submodules for `R[v⁻¹]`,
   `R[v]`, `v⁻¹ R[v⁻¹]`, and `v R[v]`.
2. **Crystal transversality (`isNonposLaurentDeg_and_isNonnegLaurentDeg_iff`,
   `isNonposLaurentDeg_and_hasStrictPosLaurentDeg_iff`,
   `hasStrictNegLaurentDeg_and_isNonnegLaurentDeg_iff`)**: intersection characterizations in both
   predicate and submodule lattice forms.
3. **Inversion duality and bar-invariant transversality (`isNonnegLaurentDeg_invert_iff`,
   `hasStrictPosLaurentDeg_invert_iff`, `hasStrictNegLaurentDeg_and_invert_eq_self`,
   `hasStrictPosLaurentDeg_and_invert_eq_self`)**: exchange of positive and negative degree
   lattices under `LaurentPolynomial.invert` and vanishing of strictly positive/negative
   bar-invariant Laurent polynomials.

## Main declarations

* `IsNonposLaurentDeg`, `IsNonnegLaurentDeg`, `HasStrictNegLaurentDeg`, `HasStrictPosLaurentDeg`,
  `nonposLaurentSubmodule`, `nonnegLaurentSubmodule`, `strictNegLaurentSubmodule`,
  `strictPosLaurentSubmodule`: balanced crystal degree predicates and submodules.
* `isNonposLaurentDeg_and_isNonnegLaurentDeg_iff`,
  `isNonposLaurentDeg_and_hasStrictPosLaurentDeg_iff`,
  `hasStrictNegLaurentDeg_and_isNonnegLaurentDeg_iff`,
  `hasStrictNegLaurentDeg_and_hasStrictPosLaurentDeg_iff`: crystal transversality theorems.
* `isNonnegLaurentDeg_invert_iff`, `isNonposLaurentDeg_invert_iff`,
  `hasStrictPosLaurentDeg_invert_iff`, `hasStrictNegLaurentDeg_invert_iff`,
  `hasStrictNegLaurentDeg_and_invert_eq_self`, `hasStrictPosLaurentDeg_and_invert_eq_self`:
  bar-involution duality and transversality.
-/

@[expose] public section

section CrystalLattices

open LaurentPolynomial

variable {R : Type*} [Semiring R]

/-- A Laurent polynomial `f ∈ R[v, v⁻¹]` has nonpositive degree (`f ∈ R[v⁻¹]`) if all coefficients
at strictly positive exponents vanish (`∀ d : ℤ, 0 < d → f.coeff d = 0`). -/
def IsNonposLaurentDeg (f : LaurentPolynomial R) : Prop := ∀ d : ℤ, 0 < d → f.coeff d = 0

/-- Definitional characterization of `IsNonposLaurentDeg f`. -/
@[simp, grind =]
theorem isNonposLaurentDeg_iff (f : LaurentPolynomial R) :
    IsNonposLaurentDeg f ↔ ∀ d : ℤ, 0 < d → f.coeff d = 0 := Iff.rfl

/-- A Laurent polynomial `f ∈ R[v, v⁻¹]` has nonnegative degree (`f ∈ R[v]`) if all coefficients at
strictly negative exponents vanish (`∀ d : ℤ, d < 0 → f.coeff d = 0`). -/
def IsNonnegLaurentDeg (f : LaurentPolynomial R) : Prop := ∀ d : ℤ, d < 0 → f.coeff d = 0

/-- Definitional characterization of `IsNonnegLaurentDeg f`. -/
@[simp, grind =]
theorem isNonnegLaurentDeg_iff (f : LaurentPolynomial R) :
    IsNonnegLaurentDeg f ↔ ∀ d : ℤ, d < 0 → f.coeff d = 0 := Iff.rfl

/-- A Laurent polynomial `f ∈ R[v, v⁻¹]` has strictly negative degree (`f ∈ v⁻¹ R[v⁻¹]`) if all
coefficients at nonnegative exponents vanish (`∀ d : ℤ, 0 ≤ d → f.coeff d = 0`). -/
def HasStrictNegLaurentDeg (f : LaurentPolynomial R) : Prop := ∀ d : ℤ, 0 ≤ d → f.coeff d = 0

/-- Definitional characterization of `HasStrictNegLaurentDeg f`. -/
@[simp, grind =]
theorem hasStrictNegLaurentDeg_iff (f : LaurentPolynomial R) :
    HasStrictNegLaurentDeg f ↔ ∀ d : ℤ, 0 ≤ d → f.coeff d = 0 := Iff.rfl

/-- A Laurent polynomial `f ∈ R[v, v⁻¹]` has strictly positive degree (`f ∈ v R[v]`) if all
coefficients at nonpositive exponents vanish (`∀ d : ℤ, d ≤ 0 → f.coeff d = 0`). -/
def HasStrictPosLaurentDeg (f : LaurentPolynomial R) : Prop := ∀ d : ℤ, d ≤ 0 → f.coeff d = 0

/-- Definitional characterization of `HasStrictPosLaurentDeg f`. -/
@[simp, grind =]
theorem hasStrictPosLaurentDeg_iff (f : LaurentPolynomial R) :
    HasStrictPosLaurentDeg f ↔ ∀ d : ℤ, d ≤ 0 → f.coeff d = 0 := Iff.rfl

/-- Strictly negative degree implies nonpositive degree (`v⁻¹ R[v⁻¹] ⊆ R[v⁻¹]`). -/
theorem HasStrictNegLaurentDeg.isNonposLaurentDeg {f : LaurentPolynomial R}
    (hf : HasStrictNegLaurentDeg f) : IsNonposLaurentDeg f :=
  fun d hd ↦ hf d hd.le

/-- Strictly positive degree implies nonnegative degree (`v R[v] ⊆ R[v]`). -/
theorem HasStrictPosLaurentDeg.isNonnegLaurentDeg {f : LaurentPolynomial R}
    (hf : HasStrictPosLaurentDeg f) : IsNonnegLaurentDeg f :=
  fun d hd ↦ hf d hd.le

/-- Characterization of strictly negative degree inside `R[v⁻¹]` by vanishing of the constant
coefficient `f.coeff 0 = 0`. -/
theorem hasStrictNegLaurentDeg_iff_isNonpos_and_coeff_zero (f : LaurentPolynomial R) :
    HasStrictNegLaurentDeg f ↔ IsNonposLaurentDeg f ∧ f.coeff 0 = 0 := by
  refine ⟨fun hf ↦ ⟨hf.isNonposLaurentDeg, hf 0 le_rfl⟩, fun ⟨hnp, h0⟩ d hd ↦ ?_⟩
  rcases eq_or_lt_of_le hd with rfl | hlt
  · exact h0
  · exact hnp d hlt

/-- Characterization of strictly positive degree inside `R[v]` by vanishing of the constant
coefficient `f.coeff 0 = 0`. -/
theorem hasStrictPosLaurentDeg_iff_isNonneg_and_coeff_zero (f : LaurentPolynomial R) :
    HasStrictPosLaurentDeg f ↔ IsNonnegLaurentDeg f ∧ f.coeff 0 = 0 := by
  refine ⟨fun hf ↦ ⟨hf.isNonnegLaurentDeg, hf 0 le_rfl⟩, fun ⟨hnn, h0⟩ d hd ↦ ?_⟩
  rcases eq_or_lt_of_le hd with rfl | hlt
  · exact h0
  · exact hnn d hlt

/-- The zero Laurent polynomial has nonpositive degree. -/
theorem isNonposLaurentDeg_zero : IsNonposLaurentDeg (0 : LaurentPolynomial R) :=
  fun _ _ ↦ rfl

/-- The zero Laurent polynomial has nonnegative degree. -/
theorem isNonnegLaurentDeg_zero : IsNonnegLaurentDeg (0 : LaurentPolynomial R) :=
  fun _ _ ↦ rfl

/-- The zero Laurent polynomial has strictly negative degree. -/
theorem hasStrictNegLaurentDeg_zero : HasStrictNegLaurentDeg (0 : LaurentPolynomial R) :=
  fun _ _ ↦ rfl

/-- The zero Laurent polynomial has strictly positive degree. -/
theorem hasStrictPosLaurentDeg_zero : HasStrictPosLaurentDeg (0 : LaurentPolynomial R) :=
  fun _ _ ↦ rfl

/-- Every constant Laurent polynomial `C r` has nonpositive degree. -/
theorem isNonposLaurentDeg_C (r : R) : IsNonposLaurentDeg (C r) := by
  intro d hd
  rw [C_apply, ite_eq_right hd.ne']

/-- Every constant Laurent polynomial `C r` has nonnegative degree. -/
theorem isNonnegLaurentDeg_C (r : R) : IsNonnegLaurentDeg (C r) := by
  intro d hd
  rw [C_apply, ite_eq_right hd.ne]

/-- The unit Laurent polynomial `1` has nonpositive degree. -/
theorem isNonposLaurentDeg_one : IsNonposLaurentDeg (1 : LaurentPolynomial R) := by
  simpa using isNonposLaurentDeg_C (1 : R)

/-- The unit Laurent polynomial `1` has nonnegative degree. -/
theorem isNonnegLaurentDeg_one : IsNonnegLaurentDeg (1 : LaurentPolynomial R) := by
  simpa using isNonnegLaurentDeg_C (1 : R)

/-- A constant Laurent polynomial `C r` has strictly negative degree if and only if `r = 0`. -/
theorem hasStrictNegLaurentDeg_C_iff (r : R) :
    HasStrictNegLaurentDeg (C r) ↔ r = 0 := by
  rw [hasStrictNegLaurentDeg_iff_isNonpos_and_coeff_zero]
  exact ⟨fun h ↦ by simpa using h.2, fun hr ↦ ⟨isNonposLaurentDeg_C r, by simp [hr]⟩⟩

/-- A constant Laurent polynomial `C r` has strictly positive degree if and only if `r = 0`. -/
theorem hasStrictPosLaurentDeg_C_iff (r : R) :
    HasStrictPosLaurentDeg (C r) ↔ r = 0 := by
  rw [hasStrictPosLaurentDeg_iff_isNonneg_and_coeff_zero]
  exact ⟨fun h ↦ by simpa using h.2, fun hr ↦ ⟨isNonnegLaurentDeg_C r, by simp [hr]⟩⟩

/-- Monomial criterion for `IsNonposLaurentDeg`: for `n ≤ 0`, `C r * T n` has nonpositive
degree. -/
theorem isNonposLaurentDeg_C_mul_T_of_nonpos {n : ℤ} (hn : n ≤ 0) (r : R) :
    IsNonposLaurentDeg (C r * T n) := by
  intro d hd
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    ite_eq_right (by omega)]

/-- Monomial criterion for `IsNonnegLaurentDeg`: for `0 ≤ n`, `C r * T n` has nonnegative
degree. -/
theorem isNonnegLaurentDeg_C_mul_T_of_nonneg {n : ℤ} (hn : 0 ≤ n) (r : R) :
    IsNonnegLaurentDeg (C r * T n) := by
  intro d hd
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    ite_eq_right (by omega)]

/-- Monomial criterion for `HasStrictNegLaurentDeg`: for `n < 0`, `C r * T n` has strictly negative
degree. -/
theorem hasStrictNegLaurentDeg_C_mul_T_of_neg {n : ℤ} (hn : n < 0) (r : R) :
    HasStrictNegLaurentDeg (C r * T n) := by
  intro d hd
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    ite_eq_right (by omega)]

/-- Monomial criterion for `HasStrictPosLaurentDeg`: for `0 < n`, `C r * T n` has strictly positive
degree. -/
theorem hasStrictPosLaurentDeg_C_mul_T_of_pos {n : ℤ} (hn : 0 < n) (r : R) :
    HasStrictPosLaurentDeg (C r * T n) := by
  intro d hd
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    ite_eq_right (by omega)]

/-- Exact monomial characterization of `IsNonposLaurentDeg (T n)` over a nontrivial semiring. -/
theorem isNonposLaurentDeg_T_iff [Nontrivial R] (n : ℤ) :
    IsNonposLaurentDeg (T n : LaurentPolynomial R) ↔ n ≤ 0 := by
  refine ⟨fun h ↦ not_lt.mp fun hn ↦ ?_, fun hn ↦ ?_⟩
  · have h1 := h n hn
    simp only [T_apply, ite_true] at h1
    exact one_ne_zero h1
  · simpa using isNonposLaurentDeg_C_mul_T_of_nonpos hn (1 : R)

/-- Exact monomial characterization of `IsNonnegLaurentDeg (T n)` over a nontrivial semiring. -/
theorem isNonnegLaurentDeg_T_iff [Nontrivial R] (n : ℤ) :
    IsNonnegLaurentDeg (T n : LaurentPolynomial R) ↔ 0 ≤ n := by
  refine ⟨fun h ↦ not_lt.mp fun hn ↦ ?_, fun hn ↦ ?_⟩
  · have h1 := h n hn
    simp only [T_apply, ite_true] at h1
    exact one_ne_zero h1
  · simpa using isNonnegLaurentDeg_C_mul_T_of_nonneg hn (1 : R)

/-- Exact monomial characterization of `HasStrictNegLaurentDeg (T n)` over a nontrivial
semiring. -/
theorem hasStrictNegLaurentDeg_T_iff [Nontrivial R] (n : ℤ) :
    HasStrictNegLaurentDeg (T n : LaurentPolynomial R) ↔ n < 0 := by
  refine ⟨fun h ↦ not_le.mp fun hn ↦ ?_, fun hn ↦ ?_⟩
  · have h1 := h n hn
    simp only [T_apply, ite_true] at h1
    exact one_ne_zero h1
  · simpa using hasStrictNegLaurentDeg_C_mul_T_of_neg hn (1 : R)

/-- Exact monomial characterization of `HasStrictPosLaurentDeg (T n)` over a nontrivial
semiring. -/
theorem hasStrictPosLaurentDeg_T_iff [Nontrivial R] (n : ℤ) :
    HasStrictPosLaurentDeg (T n : LaurentPolynomial R) ↔ 0 < n := by
  refine ⟨fun h ↦ not_le.mp fun hn ↦ ?_, fun hn ↦ ?_⟩
  · have h1 := h n hn
    simp only [T_apply, ite_true] at h1
    exact one_ne_zero h1
  · simpa using hasStrictPosLaurentDeg_C_mul_T_of_pos hn (1 : R)

/-- Closure of `IsNonposLaurentDeg` under addition. -/
theorem IsNonposLaurentDeg.add {f g : LaurentPolynomial R}
    (hf : IsNonposLaurentDeg f) (hg : IsNonposLaurentDeg g) :
    IsNonposLaurentDeg (f + g) := by intro d hd; simp [hf d hd, hg d hd]

/-- Closure of `IsNonnegLaurentDeg` under addition. -/
theorem IsNonnegLaurentDeg.add {f g : LaurentPolynomial R}
    (hf : IsNonnegLaurentDeg f) (hg : IsNonnegLaurentDeg g) :
    IsNonnegLaurentDeg (f + g) := by intro d hd; simp [hf d hd, hg d hd]

/-- Closure of `HasStrictNegLaurentDeg` under addition. -/
theorem HasStrictNegLaurentDeg.add {f g : LaurentPolynomial R}
    (hf : HasStrictNegLaurentDeg f) (hg : HasStrictNegLaurentDeg g) :
    HasStrictNegLaurentDeg (f + g) := by intro d hd; simp [hf d hd, hg d hd]

/-- Closure of `HasStrictPosLaurentDeg` under addition. -/
theorem HasStrictPosLaurentDeg.add {f g : LaurentPolynomial R}
    (hf : HasStrictPosLaurentDeg f) (hg : HasStrictPosLaurentDeg g) :
    HasStrictPosLaurentDeg (f + g) := by intro d hd; simp [hf d hd, hg d hd]

/-- Closure of `IsNonposLaurentDeg` under scalar multiplication by `R`. -/
theorem IsNonposLaurentDeg.smul {f : LaurentPolynomial R} (r : R)
    (hf : IsNonposLaurentDeg f) : IsNonposLaurentDeg (r • f) := by intro d hd; simp [hf d hd]

/-- Closure of `IsNonnegLaurentDeg` under scalar multiplication by `R`. -/
theorem IsNonnegLaurentDeg.smul {f : LaurentPolynomial R} (r : R)
    (hf : IsNonnegLaurentDeg f) : IsNonnegLaurentDeg (r • f) := by intro d hd; simp [hf d hd]

/-- Closure of `HasStrictNegLaurentDeg` under scalar multiplication by `R`. -/
theorem HasStrictNegLaurentDeg.smul {f : LaurentPolynomial R} (r : R)
    (hf : HasStrictNegLaurentDeg f) : HasStrictNegLaurentDeg (r • f) := by
  intro d hd
  simp [hf d hd]

/-- Closure of `HasStrictPosLaurentDeg` under scalar multiplication by `R`. -/
theorem HasStrictPosLaurentDeg.smul {f : LaurentPolynomial R} (r : R)
    (hf : HasStrictPosLaurentDeg f) : HasStrictPosLaurentDeg (r • f) := by
  intro d hd
  simp [hf d hd]

variable (R) in
/-- The `R`-submodule `R[v⁻¹]` of Laurent polynomials of nonpositive degree. -/
def nonposLaurentSubmodule : Submodule R (LaurentPolynomial R) where
  carrier := {f | IsNonposLaurentDeg f}
  zero_mem' := isNonposLaurentDeg_zero
  add_mem' hf hg := hf.add hg
  smul_mem' r _ hf := hf.smul r

/-- Membership in `nonposLaurentSubmodule R` is equivalent to `IsNonposLaurentDeg`. -/
@[simp, grind =]
theorem mem_nonposLaurentSubmodule_iff (f : LaurentPolynomial R) :
    f ∈ nonposLaurentSubmodule R ↔ IsNonposLaurentDeg f := Iff.rfl

variable (R) in
/-- The `R`-submodule `R[v]` of Laurent polynomials of nonnegative degree. -/
def nonnegLaurentSubmodule : Submodule R (LaurentPolynomial R) where
  carrier := {f | IsNonnegLaurentDeg f}
  zero_mem' := isNonnegLaurentDeg_zero
  add_mem' hf hg := hf.add hg
  smul_mem' r _ hf := hf.smul r

/-- Membership in `nonnegLaurentSubmodule R` is equivalent to `IsNonnegLaurentDeg`. -/
@[simp, grind =]
theorem mem_nonnegLaurentSubmodule_iff (f : LaurentPolynomial R) :
    f ∈ nonnegLaurentSubmodule R ↔ IsNonnegLaurentDeg f := Iff.rfl

variable (R) in
/-- The `R`-submodule `v⁻¹ R[v⁻¹]` of Laurent polynomials of strictly negative degree. -/
def strictNegLaurentSubmodule : Submodule R (LaurentPolynomial R) where
  carrier := {f | HasStrictNegLaurentDeg f}
  zero_mem' := hasStrictNegLaurentDeg_zero
  add_mem' hf hg := hf.add hg
  smul_mem' r _ hf := hf.smul r

/-- Membership in `strictNegLaurentSubmodule R` is equivalent to `HasStrictNegLaurentDeg`. -/
@[simp, grind =]
theorem mem_strictNegLaurentSubmodule_iff (f : LaurentPolynomial R) :
    f ∈ strictNegLaurentSubmodule R ↔ HasStrictNegLaurentDeg f := Iff.rfl

variable (R) in
/-- The `R`-submodule `v R[v]` of Laurent polynomials of strictly positive degree. -/
def strictPosLaurentSubmodule : Submodule R (LaurentPolynomial R) where
  carrier := {f | HasStrictPosLaurentDeg f}
  zero_mem' := hasStrictPosLaurentDeg_zero
  add_mem' hf hg := hf.add hg
  smul_mem' r _ hf := hf.smul r

/-- Membership in `strictPosLaurentSubmodule R` is equivalent to `HasStrictPosLaurentDeg`. -/
@[simp, grind =]
theorem mem_strictPosLaurentSubmodule_iff (f : LaurentPolynomial R) :
    f ∈ strictPosLaurentSubmodule R ↔ HasStrictPosLaurentDeg f := Iff.rfl

/-- Inclusion of `strictNegLaurentSubmodule R` into `nonposLaurentSubmodule R`. -/
theorem strictNegLaurentSubmodule_le_nonposLaurentSubmodule :
    strictNegLaurentSubmodule R ≤ nonposLaurentSubmodule R :=
  fun _ hf ↦ hf.isNonposLaurentDeg

/-- Inclusion of `strictPosLaurentSubmodule R` into `nonnegLaurentSubmodule R`. -/
theorem strictPosLaurentSubmodule_le_nonnegLaurentSubmodule :
    strictPosLaurentSubmodule R ≤ nonnegLaurentSubmodule R :=
  fun _ hf ↦ hf.isNonnegLaurentDeg

/-! ### Crystal Transversality -/

/-- **Crystal transversality (`R[v⁻¹] ∩ R[v] = R`)**: a Laurent polynomial has both nonpositive and
nonnegative degree if and only if it is equal to the constant Laurent polynomial `C (f.coeff 0)`. -/
theorem isNonposLaurentDeg_and_isNonnegLaurentDeg_iff (f : LaurentPolynomial R) :
    IsNonposLaurentDeg f ∧ IsNonnegLaurentDeg f ↔ f = C (f.coeff 0) := by
  refine ⟨fun ⟨hnp, hnn⟩ ↦ LaurentPolynomial.ext fun d ↦ ?_, fun hf ↦ ?_⟩
  · rw [C_apply]
    rcases lt_trichotomy d 0 with hd | rfl | hd
    · rw [ite_eq_right hd.ne, hnn d hd]
    · simp
    · rw [ite_eq_right hd.ne', hnp d hd]
  · rw [hf]
    exact ⟨isNonposLaurentDeg_C _, isNonnegLaurentDeg_C _⟩

/-- **Crystal transversality (`R[v⁻¹] ∩ v R[v] = 0`)**: a Laurent polynomial has both nonpositive
and strictly positive degree if and only if it is zero. -/
theorem isNonposLaurentDeg_and_hasStrictPosLaurentDeg_iff (f : LaurentPolynomial R) :
    IsNonposLaurentDeg f ∧ HasStrictPosLaurentDeg f ↔ f = 0 := by
  refine ⟨fun ⟨hnp, hsp⟩ ↦ LaurentPolynomial.ext fun d ↦ ?_,
    fun hf ↦ hf ▸ ⟨isNonposLaurentDeg_zero, hasStrictPosLaurentDeg_zero⟩⟩
  rcases le_or_gt d 0 with hd | hd
  · exact hsp d hd
  · exact hnp d hd

/-- **Crystal transversality (`v⁻¹ R[v⁻¹] ∩ R[v] = 0`)**: a Laurent polynomial has both strictly
negative and nonnegative degree if and only if it is zero. -/
theorem hasStrictNegLaurentDeg_and_isNonnegLaurentDeg_iff (f : LaurentPolynomial R) :
    HasStrictNegLaurentDeg f ∧ IsNonnegLaurentDeg f ↔ f = 0 := by
  refine ⟨fun ⟨hsn, hnn⟩ ↦ LaurentPolynomial.ext fun d ↦ ?_,
    fun hf ↦ hf ▸ ⟨hasStrictNegLaurentDeg_zero, isNonnegLaurentDeg_zero⟩⟩
  rcases lt_or_ge d 0 with hd | hd
  · exact hnn d hd
  · exact hsn d hd

/-- **Crystal transversality (`v⁻¹ R[v⁻¹] ∩ v R[v] = 0`)**: a Laurent polynomial has both strictly
negative and strictly positive degree if and only if it is zero. -/
theorem hasStrictNegLaurentDeg_and_hasStrictPosLaurentDeg_iff (f : LaurentPolynomial R) :
    HasStrictNegLaurentDeg f ∧ HasStrictPosLaurentDeg f ↔ f = 0 := by
  refine ⟨fun ⟨hsn, hsp⟩ ↦
    (isNonposLaurentDeg_and_hasStrictPosLaurentDeg_iff f).mp ⟨hsn.isNonposLaurentDeg, hsp⟩,
    fun hf ↦ hf ▸ ⟨hasStrictNegLaurentDeg_zero, hasStrictPosLaurentDeg_zero⟩⟩

/-- Submodule lattice form of `v⁻¹ R[v⁻¹] ∩ R[v] = 0`. -/
@[simp]
theorem strictNegLaurentSubmodule_inf_nonnegLaurentSubmodule :
    strictNegLaurentSubmodule R ⊓ nonnegLaurentSubmodule R = ⊥ := by
  ext f
  rw [Submodule.mem_inf, mem_strictNegLaurentSubmodule_iff, mem_nonnegLaurentSubmodule_iff,
    Submodule.mem_bot, hasStrictNegLaurentDeg_and_isNonnegLaurentDeg_iff]

/-- Submodule lattice form of `R[v⁻¹] ∩ v R[v] = 0`. -/
@[simp]
theorem nonposLaurentSubmodule_inf_strictPosLaurentSubmodule :
    nonposLaurentSubmodule R ⊓ strictPosLaurentSubmodule R = ⊥ := by
  ext f
  rw [Submodule.mem_inf, mem_nonposLaurentSubmodule_iff, mem_strictPosLaurentSubmodule_iff,
    Submodule.mem_bot, isNonposLaurentDeg_and_hasStrictPosLaurentDeg_iff]

end CrystalLattices

section CrystalRingAndInversion

open LaurentPolynomial

section Ring

variable {R : Type*} [Ring R]

/-- Negation preserves `IsNonposLaurentDeg`. -/
theorem isNonposLaurentDeg_neg_iff (f : LaurentPolynomial R) :
    IsNonposLaurentDeg (-f) ↔ IsNonposLaurentDeg f := by simp [IsNonposLaurentDeg]

/-- Negation preserves `IsNonnegLaurentDeg`. -/
theorem isNonnegLaurentDeg_neg_iff (f : LaurentPolynomial R) :
    IsNonnegLaurentDeg (-f) ↔ IsNonnegLaurentDeg f := by simp [IsNonnegLaurentDeg]

/-- Negation preserves `HasStrictNegLaurentDeg`. -/
theorem hasStrictNegLaurentDeg_neg_iff (f : LaurentPolynomial R) :
    HasStrictNegLaurentDeg (-f) ↔ HasStrictNegLaurentDeg f := by simp [HasStrictNegLaurentDeg]

/-- Negation preserves `HasStrictPosLaurentDeg`. -/
theorem hasStrictPosLaurentDeg_neg_iff (f : LaurentPolynomial R) :
    HasStrictPosLaurentDeg (-f) ↔ HasStrictPosLaurentDeg f := by simp [HasStrictPosLaurentDeg]

/-- Closure of `IsNonposLaurentDeg` under subtraction. -/
theorem IsNonposLaurentDeg.sub {f g : LaurentPolynomial R}
    (hf : IsNonposLaurentDeg f) (hg : IsNonposLaurentDeg g) :
    IsNonposLaurentDeg (f - g) := (nonposLaurentSubmodule R).sub_mem hf hg

/-- Closure of `IsNonnegLaurentDeg` under subtraction. -/
theorem IsNonnegLaurentDeg.sub {f g : LaurentPolynomial R}
    (hf : IsNonnegLaurentDeg f) (hg : IsNonnegLaurentDeg g) :
    IsNonnegLaurentDeg (f - g) := (nonnegLaurentSubmodule R).sub_mem hf hg

/-- Closure of `HasStrictNegLaurentDeg` under subtraction. -/
theorem HasStrictNegLaurentDeg.sub {f g : LaurentPolynomial R}
    (hf : HasStrictNegLaurentDeg f) (hg : HasStrictNegLaurentDeg g) :
    HasStrictNegLaurentDeg (f - g) := (strictNegLaurentSubmodule R).sub_mem hf hg

/-- Closure of `HasStrictPosLaurentDeg` under subtraction. -/
theorem HasStrictPosLaurentDeg.sub {f g : LaurentPolynomial R}
    (hf : HasStrictPosLaurentDeg f) (hg : HasStrictPosLaurentDeg g) :
    HasStrictPosLaurentDeg (f - g) := (strictPosLaurentSubmodule R).sub_mem hf hg

end Ring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The bar involution `LaurentPolynomial.invert` exchanges `R[v⁻¹]` and `R[v]`:
`IsNonnegLaurentDeg (invert f) ↔ IsNonposLaurentDeg f`. -/
@[grind =]
theorem isNonnegLaurentDeg_invert_iff (f : LaurentPolynomial R) :
    IsNonnegLaurentDeg (invert f) ↔ IsNonposLaurentDeg f := by
  refine ⟨fun h d hd ↦ ?_, fun h d hd ↦ ?_⟩
  · simpa using h (-d) (neg_lt_zero.mpr hd)
  · rw [invert_apply]
    exact h (-d) (neg_pos.mpr hd)

/-- The bar involution `LaurentPolynomial.invert` exchanges `R[v]` and `R[v⁻¹]`:
`IsNonposLaurentDeg (invert f) ↔ IsNonnegLaurentDeg f`. -/
@[grind =]
theorem isNonposLaurentDeg_invert_iff (f : LaurentPolynomial R) :
    IsNonposLaurentDeg (invert f) ↔ IsNonnegLaurentDeg f := by
  refine ⟨fun h d hd ↦ ?_, fun h d hd ↦ ?_⟩
  · simpa using h (-d) (neg_pos.mpr hd)
  · rw [invert_apply]
    exact h (-d) (neg_lt_zero.mpr hd)

/-- The bar involution `LaurentPolynomial.invert` exchanges `v⁻¹ R[v⁻¹]` and `v R[v]`:
`HasStrictPosLaurentDeg (invert f) ↔ HasStrictNegLaurentDeg f`. -/
@[grind =]
theorem hasStrictPosLaurentDeg_invert_iff (f : LaurentPolynomial R) :
    HasStrictPosLaurentDeg (invert f) ↔ HasStrictNegLaurentDeg f := by
  refine ⟨fun h d hd ↦ ?_, fun h d hd ↦ ?_⟩
  · simpa using h (-d) (neg_nonpos.mpr hd)
  · rw [invert_apply]
    exact h (-d) (neg_nonneg.mpr hd)

/-- The bar involution `LaurentPolynomial.invert` exchanges `v R[v]` and `v⁻¹ R[v⁻¹]`:
`HasStrictNegLaurentDeg (invert f) ↔ HasStrictPosLaurentDeg f`. -/
@[grind =]
theorem hasStrictNegLaurentDeg_invert_iff (f : LaurentPolynomial R) :
    HasStrictNegLaurentDeg (invert f) ↔ HasStrictPosLaurentDeg f := by
  refine ⟨fun h d hd ↦ ?_, fun h d hd ↦ ?_⟩
  · simpa using h (-d) (neg_nonneg.mpr hd)
  · rw [invert_apply]
    exact h (-d) (neg_nonpos.mpr hd)

/-- A bar-invariant Laurent polynomial of nonpositive degree is a constant `C (f.coeff 0)`. -/
theorem eq_C_coeff_zero_of_isNonposLaurentDeg_of_invert_eq_self {f : LaurentPolynomial R}
    (hf : IsNonposLaurentDeg f) (hbar : invert f = f) :
    f = C (f.coeff 0) := by
  refine (isNonposLaurentDeg_and_isNonnegLaurentDeg_iff f).mp ⟨hf, ?_⟩
  rw [← hbar, isNonnegLaurentDeg_invert_iff]
  exact hf

/-- **Transversality of `v⁻¹ R[v⁻¹]` with bar-invariance**: any bar-invariant Laurent polynomial of
strictly negative degree vanishes (`HasStrictNegLaurentDeg f → invert f = f → f = 0`). -/
theorem hasStrictNegLaurentDeg_and_invert_eq_self {f : LaurentPolynomial R}
    (hf : HasStrictNegLaurentDeg f) (hbar : invert f = f) : f = 0 := by
  refine (isNonposLaurentDeg_and_hasStrictPosLaurentDeg_iff f).mp ⟨hf.isNonposLaurentDeg, ?_⟩
  rw [← hbar, hasStrictPosLaurentDeg_invert_iff]
  exact hf

/-- **Transversality of `v R[v]` with bar-invariance**: any bar-invariant Laurent polynomial of
strictly positive degree vanishes (`HasStrictPosLaurentDeg f → invert f = f → f = 0`). -/
theorem hasStrictPosLaurentDeg_and_invert_eq_self {f : LaurentPolynomial R}
    (hf : HasStrictPosLaurentDeg f) (hbar : invert f = f) : f = 0 := by
  refine (hasStrictNegLaurentDeg_and_isNonnegLaurentDeg_iff f).mp ⟨?_, hf.isNonnegLaurentDeg⟩
  rw [← hbar, hasStrictNegLaurentDeg_invert_iff]
  exact hf

end CommSemiring

end CrystalRingAndInversion
