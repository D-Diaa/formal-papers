module

public import PaperLib.Combinatorics.Enumerative.RiordanArray.Basic
public import PaperLib.RingTheory.PowerSeries.OddQuotient
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.PowerSeries.Coordinate.Basic

import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Order Filtrations, Coefficient Bisections, and Generalized Riordan Arrays

Formal power series and lower-triangular infinite matrix infrastructure underlying the Riordan and
Sprugnoli groups over a commutative ring `R`:
1. **Order filtrations and shifts**: `PowerSeries.orderSet R r` (`\mathcal{F}_r(R)`), `R`-linear
   shifts `PowerSeries.shiftBy k` (agreeing with `PaperLib.PowerSeries.shiftX` at `k = 1`), and
   monomial factorizations `PowerSeries.orderSetEquiv`.
2. **Formal substitution and `TauCeti.FormalCoordinate`**: substitution properties when `f(0) = 0`,
   compositional invertibility characterization of `PowerSeries.orderSet R 1`, and the equivalence
   `PowerSeries.formalCoordinateEquivOrderSetOne` with `TauCeti.FormalCoordinate R`.
3. **Coefficient bisections**: `PowerSeries.evenBisect`, `PowerSeries.oddBisect`,
   `PowerSeries.oddOrderOneSet R`, `PowerSeries.bisectLinearEquiv`, parity and product formulas via
   `PowerSeries.expand 2`, and `PowerSeries.rescale (-1)` Graeffe identities.
4. **Lower-triangular infinite matrices and Riordan arrays**: the `R`-algebra
   `Matrix.LowerTriangularInf R` with principal truncations `Matrix.LowerTriangularInf.truncAlgHom`,
   bivariate generating series `PowerSeries.bivGenFun`, generalized and stretched Riordan arrays via
   `PaperLib.PowerSeries.riordanCoeff`, and rational bivariate and row-sum generating function
   formulas.

## Main declarations

* `PowerSeries.orderSet`, `PowerSeries.shiftBy`, `PowerSeries.orderSetEquiv`,
  `PowerSeries.existsUnique_eq_X_pow_mul_of_mem_orderSet`,
  `TauCeti.FormalCoordinate.toPowerSeries_mem_orderSet_one`,
  `PowerSeries.formalCoordinateEquivOrderSetOne`.
* `PowerSeries.evenBisect`, `PowerSeries.oddBisect`, `PowerSeries.oddOrderOneSet`,
  `PowerSeries.bisectLinearEquiv`, `PowerSeries.evenBisect_mul`, `PowerSeries.oddBisect_mul`,
  `PowerSeries.mul_rescale_neg_one`.
* `Matrix.LowerTriangularInf`, `Matrix.LowerTriangularInf.truncAlgHom`,
  `Matrix.LowerTriangularInf.ext_of_trunc`.
* `PowerSeries.bivX`, `PowerSeries.bivY`, `PowerSeries.bivGenFun`, `PowerSeries.riordanTrunc`,
  `PowerSeries.IsProperRiordanPair`, `PowerSeries.IsStretchedRiordanPair`,
  `PowerSeries.bivGenFun_riordanCoeff`, `PowerSeries.riordanLowerTriangular`,
  `PowerSeries.rowSumSeries`, `PowerSeries.rowSumSeries_riordanCoeff`.
-/

public section
noncomputable section

namespace PowerSeries

open PaperLib.PowerSeries

/-! ### 1. Order Sets, Shift Operators, and Monomial Factorization -/

section OrderSet

/-- The set `\mathcal{F}_r(R)` of series with zero coefficients `< r` and unit `r`-th coeff. -/
def orderSet (R : Type*) [CommRing R] (r : ℕ) : Set R⟦X⟧ :=
  {h : R⟦X⟧ | (∀ n < r, coeff n h = 0) ∧ IsUnit (coeff r h)}

/-- Definitional expansion of `PowerSeries.orderSet`. -/
theorem orderSet_def (R : Type*) [CommRing R] (r : ℕ) :
    orderSet R r = {h : R⟦X⟧ | (∀ n < r, coeff n h = 0) ∧ IsUnit (coeff r h)} := by rfl

variable {R : Type*} [CommRing R]

@[grind =] theorem mem_orderSet_iff {h : R⟦X⟧} {r : ℕ} :
    h ∈ orderSet R r ↔ (∀ n < r, coeff n h = 0) ∧ IsUnit (coeff r h) := Iff.rfl

@[simp, grind =] theorem mem_orderSet_zero_iff {h : R⟦X⟧} :
    h ∈ orderSet R 0 ↔ IsUnit (constantCoeff h) := by simp [mem_orderSet_iff]

/-- A formal power series belongs to `orderSet R 0` iff it is a multiplicative unit in `R⟦X⟧`. -/
theorem mem_orderSet_zero_iff_isUnit {h : R⟦X⟧} : h ∈ orderSet R 0 ↔ IsUnit h := by
  rw [mem_orderSet_zero_iff, isUnit_iff_constantCoeff]

/-- Membership in `orderSet R 1`: zero constant term and unit linear coefficient. -/
theorem mem_orderSet_one_iff {f : R⟦X⟧} :
    f ∈ orderSet R 1 ↔ constantCoeff f = 0 ∧ IsUnit (coeff 1 f) := by
  rw [mem_orderSet_iff]
  refine and_congr_left' ⟨fun h ↦ coeff_zero_eq_constantCoeff_apply f ▸ h 0 zero_lt_one,
    fun h n hn ↦ ?_⟩
  obtain rfl : n = 0 := by omega
  rwa [coeff_zero_eq_constantCoeff_apply]

/-- Membership in `orderSet R 2`: zero constant and linear terms and unit quadratic coefficient. -/
theorem mem_orderSet_two_iff {f : R⟦X⟧} :
    f ∈ orderSet R 2 ↔ constantCoeff f = 0 ∧ coeff 1 f = 0 ∧ IsUnit (coeff 2 f) := by
  rw [mem_orderSet_iff, ← and_assoc]
  refine and_congr_left' ⟨fun h ↦ ⟨coeff_zero_eq_constantCoeff_apply f ▸ h 0 zero_lt_two,
    h 1 one_lt_two⟩, fun ⟨h0, h1⟩ n hn ↦ ?_⟩
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · rwa [coeff_zero_eq_constantCoeff_apply]
  · exact h1

/-- The identity series `1 : R⟦X⟧` belongs to `orderSet R 0`. -/
theorem one_mem_orderSet_zero : (1 : R⟦X⟧) ∈ orderSet R 0 := by
  rw [mem_orderSet_zero_iff, map_one]; exact isUnit_one

/-- The indeterminate `X : R⟦X⟧` belongs to `orderSet R 1`. -/
theorem X_mem_orderSet_one : (X : R⟦X⟧) ∈ orderSet R 1 := by
  rw [mem_orderSet_one_iff, constantCoeff_X, coeff_one_X]; exact ⟨rfl, isUnit_one⟩

/-- Every monomial power `X ^ r` belongs to `orderSet R r`. -/
theorem X_pow_mem_orderSet (r : ℕ) : (X ^ r : R⟦X⟧) ∈ orderSet R r :=
  mem_orderSet_iff.mpr ⟨fun n hn ↦ by rw [coeff_X_pow, ite_eq_right hn.ne],
    (coeff_X_pow_self (R := R) r).symm ▸ isUnit_one⟩

/-- Over a nontrivial commutative ring, the sets `orderSet R r` (`r : ℕ`) are pairwise disjoint. -/
theorem pairwise_disjoint_orderSet [Nontrivial R] :
    Pairwise (Function.onFun Disjoint (orderSet R)) := fun r s hrs ↦ by
  rw [Function.onFun, Set.disjoint_left]; intro h hr hs
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · exact hr.2.ne_zero (hs.1 r hlt)
  · exact hrs rfl
  · exact hs.2.ne_zero (hr.1 s hgt)

/-- Order additivity: `u ∈ orderSet R r` and `v ∈ orderSet R s` give
`u * v ∈ orderSet R (r + s)`. -/
theorem mul_mem_orderSet {u v : R⟦X⟧} {r s : ℕ}
    (hu : u ∈ orderSet R r) (hv : v ∈ orderSet R s) : u * v ∈ orderSet R (r + s) := by
  rw [mem_orderSet_iff] at hu hv ⊢
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · rw [coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
    have := Finset.mem_antidiagonal.mp hp
    rcases (by omega : p.1 < r ∨ p.2 < s) with h1 | h2
    · rw [hu.1 p.1 h1, zero_mul]
    · rw [hv.1 p.2 h2, mul_zero]
  · rw [coeff_mul, Finset.sum_eq_single (r, s)]
    · exact hu.2.mul hv.2
    · intro p hp hne; have := Finset.mem_antidiagonal.mp hp
      rcases (by by_contra! hge; exact hne (Prod.ext (by omega) (by omega)) :
          p.1 < r ∨ p.2 < s) with h1 | h2
      · rw [hu.1 p.1 h1, zero_mul]
      · rw [hv.1 p.2 h2, mul_zero]
    · exact fun habs ↦ absurd (Finset.mem_antidiagonal.mpr (rfl : r + s = r + s)) habs

/-- Multiplying by `X` shifts membership from `orderSet R r` to `orderSet R (r + 1)`. -/
theorem X_mul_mem_orderSet_succ {r : ℕ} {f : R⟦X⟧} (hf : f ∈ orderSet R r) :
    X * f ∈ orderSet R (r + 1) := by
  rw [add_comm]; simpa only [pow_one] using mul_mem_orderSet X_mem_orderSet_one hf

/-- Totalized multiplicative inversion preserves `orderSet R 0`. -/
theorem ringInverse_mem_orderSet_zero {g : R⟦X⟧} (hg : g ∈ orderSet R 0) :
    Ring.inverse g ∈ orderSet R 0 := by
  rw [mem_orderSet_zero_iff_isUnit] at hg ⊢; obtain ⟨u, rfl⟩ := hg; simp

end OrderSet

section Shift

variable {R : Type*} [Semiring R]

/-- The `k`-step `R`-linear shift operator `S_k : R⟦X⟧ →ₗ[R] R⟦X⟧` (`∑ h_n X^n ↦ ∑ h_{n+k} X^n`). -/
def shiftBy (k : ℕ) : R⟦X⟧ →ₗ[R] R⟦X⟧ where
  toFun h := mk fun n ↦ coeff (n + k) h
  map_add' _ _ := by ext n; simp
  map_smul' _ _ := by ext n; simp

/-- Definitional expansion of `PowerSeries.shiftBy`. -/
theorem shiftBy_def (k : ℕ) (h : R⟦X⟧) : shiftBy k h = mk fun n ↦ coeff (n + k) h := by rfl

@[simp, grind =] theorem coeff_shiftBy (k : ℕ) (h : R⟦X⟧) (n : ℕ) :
    coeff n (shiftBy k h) = coeff (n + k) h := coeff_mk n (fun m ↦ coeff (m + k) h)

@[simp] theorem constantCoeff_shiftBy (k : ℕ) (h : R⟦X⟧) :
    constantCoeff (shiftBy k h) = coeff k h := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_shiftBy, zero_add]

@[simp] theorem shiftBy_zero (h : R⟦X⟧) : shiftBy 0 h = h := by ext n; simp

/-- Iterated shifts add step counts: `shiftBy j (shiftBy k h) = shiftBy (j + k) h`. -/
theorem shiftBy_shiftBy (j k : ℕ) (h : R⟦X⟧) : shiftBy j (shiftBy k h) = shiftBy (j + k) h := by
  ext n; rw [coeff_shiftBy, coeff_shiftBy, coeff_shiftBy, add_assoc]

@[simp] theorem shiftBy_X_pow_mul (k : ℕ) (h : R⟦X⟧) : shiftBy k (X ^ k * h) = h := by
  ext n; rw [coeff_shiftBy, coeff_X_pow_mul]

/-- One-step shift `shiftBy 1` agrees with `PowerSeries.shiftX`. -/
theorem shiftBy_one_eq_shiftX (h : R⟦X⟧) : shiftBy 1 h = shiftX h := by
  ext n; rw [coeff_shiftBy, coeff_shiftX]

/-- Reconstructing a series vanishing below degree `r` from its `r`-step shift. -/
theorem X_pow_mul_shiftBy_of_coeff_eq_zero {r : ℕ} {h : R⟦X⟧} (hh : ∀ n < r, coeff n h = 0) :
    X ^ r * shiftBy r h = h := by
  ext n; rw [coeff_X_pow_mul']; split_ifs with hle
  · rw [coeff_shiftBy, Nat.sub_add_cancel hle]
  · exact (hh n (not_le.mp hle)).symm

/-- Uniqueness of division by `X`: if `X * q = h`, then `q = shiftX h`. -/
theorem eq_shiftX_of_X_mul_eq {h q : R⟦X⟧} (hq : X * q = h) : q = shiftX h := by
  rw [← hq, shiftX_X_mul]

end Shift

section OrderSetEquiv

/-- Monomial factorization bijection `orderSet R 0 ≃ orderSet R r` (`g ↦ X ^ r * g`). -/
def orderSetEquiv (R : Type*) [CommRing R] (r : ℕ) : orderSet R 0 ≃ orderSet R r where
  toFun g := ⟨X ^ r * g.1,
    by simpa only [add_zero] using mul_mem_orderSet (X_pow_mem_orderSet r) g.2⟩
  invFun f := ⟨shiftBy r f.1,
    mem_orderSet_zero_iff.mpr (by simpa only [constantCoeff_shiftBy] using f.2.2)⟩
  left_inv g := Subtype.ext (shiftBy_X_pow_mul r g.1)
  right_inv f := Subtype.ext (X_pow_mul_shiftBy_of_coeff_eq_zero f.2.1)

variable {R : Type*} [CommRing R]

@[simp] theorem orderSetEquiv_apply (r : ℕ) (g : orderSet R 0) :
    (orderSetEquiv R r g : R⟦X⟧) = X ^ r * (g : R⟦X⟧) := by rfl

@[simp] theorem orderSetEquiv_symm_apply (r : ℕ) (f : orderSet R r) :
    ((orderSetEquiv R r).symm f : R⟦X⟧) = shiftBy r (f : R⟦X⟧) := by rfl

/-- Every `f ∈ orderSet R r` factors uniquely as `f = X ^ r * g` with `g ∈ orderSet R 0`. -/
theorem existsUnique_eq_X_pow_mul_of_mem_orderSet {r : ℕ} {f : R⟦X⟧} (hf : f ∈ orderSet R r) :
    ∃! g : R⟦X⟧, g ∈ orderSet R 0 ∧ f = X ^ r * g :=
  ⟨shiftBy r f, ⟨mem_orderSet_zero_iff.mpr (by simpa using hf.2),
    (X_pow_mul_shiftBy_of_coeff_eq_zero hf.1).symm⟩,
    fun g ⟨_, hfg⟩ ↦ hfg ▸ (shiftBy_X_pow_mul r g).symm⟩

/-- Every `f ∈ orderSet R 1` factors uniquely as `f = X * g` with `g ∈ orderSet R 0`. -/
theorem existsUnique_eq_X_mul_of_mem_orderSet_one {f : R⟦X⟧} (hf : f ∈ orderSet R 1) :
    ∃! g : R⟦X⟧, g ∈ orderSet R 0 ∧ f = X * g := by
  simpa only [pow_one] using existsUnique_eq_X_pow_mul_of_mem_orderSet hf

end OrderSetEquiv

/-! ### 2. Formal Substitution and `TauCeti.FormalCoordinate` Bridge -/

section Substitution

variable {R : Type*} [CommRing R]

/-- Evaluating `u.subst f` at `0` recovers `constantCoeff u` when `constantCoeff f = 0`. -/
theorem constantCoeff_subst_of_constantCoeff_eq_zero {f : R⟦X⟧} (hf : constantCoeff f = 0)
    (u : R⟦X⟧) : constantCoeff (u.subst f) = constantCoeff u := by
  simpa only [constantCoeff_eq, Algebra.algebraMap_self_apply] using
    constantCoeff_subst_of_constantCoeff_zero (R := R) (S := R) hf u

/-- Substituting `f` with `constantCoeff f = 0` into `X` yields `f`. -/
theorem X_subst_of_constantCoeff_eq_zero {f : R⟦X⟧} (hf : constantCoeff f = 0) :
    (X : R⟦X⟧).subst f = f := subst_X (.of_constantCoeff_zero' hf)

/-- Associativity of formal substitution on series with zero constant coefficient. -/
theorem subst_subst_of_constantCoeff_eq_zero {f g : R⟦X⟧}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) (u : R⟦X⟧) :
    PowerSeries.subst g (u.subst f) = u.subst (f.subst g) :=
  subst_comp_subst_apply (.of_constantCoeff_zero' hf) (.of_constantCoeff_zero' hg) u

/-- Linear coefficient of a substituted series when `constantCoeff f = 0`. -/
theorem coeff_one_subst_of_constantCoeff_eq_zero {f : R⟦X⟧} (hf : constantCoeff f = 0)
    (u : R⟦X⟧) : coeff 1 (u.subst f) = coeff 1 u * coeff 1 f := by
  simpa only [Algebra.algebraMap_self_apply] using coeff_one_subst hf u

/-- Totalized inversion `Ring.inverse` commutes with formal substitution when `f(0) = 0`. -/
theorem subst_ringInverse_of_constantCoeff_eq_zero {f : R⟦X⟧} (hf : constantCoeff f = 0)
    (u : R⟦X⟧) : (Ring.inverse u).subst f = Ring.inverse (u.subst f : R⟦X⟧) := by
  have hsub : HasSubst f := .of_constantCoeff_zero' hf
  by_cases hu : IsUnit u
  · have huf : IsUnit (u.subst f : R⟦X⟧) := isUnit_iff_constantCoeff.mpr
      ((constantCoeff_subst_of_constantCoeff_eq_zero hf u).symm ▸ isUnit_iff_constantCoeff.mp hu)
    exact huf.mul_left_cancel (by
      rw [← subst_mul hsub, Ring.mul_inverse_cancel u hu, subst_one, Ring.mul_inverse_cancel _ huf])
  · have huf : ¬ IsUnit (u.subst f : R⟦X⟧) := by
      rwa [isUnit_iff_constantCoeff, constantCoeff_subst_of_constantCoeff_eq_zero hf,
        ← isUnit_iff_constantCoeff]
    rw [Ring.inverse_non_unit u hu, subst_zero, Ring.inverse_non_unit _ huf]

/-- Substituting a zero-constant series into `g ∈ orderSet R 0` preserves `orderSet R 0`. -/
theorem subst_mem_orderSet_zero {g f : R⟦X⟧} (hg : g ∈ orderSet R 0) (hf : constantCoeff f = 0) :
    (g.subst f : R⟦X⟧) ∈ orderSet R 0 := by
  rw [mem_orderSet_zero_iff] at hg ⊢; rwa [constantCoeff_subst_of_constantCoeff_eq_zero hf]

/-- Closure of `orderSet R 1` under formal composition. -/
theorem subst_mem_orderSet_one {u v : R⟦X⟧} (hu : u ∈ orderSet R 1) (hv : v ∈ orderSet R 1) :
    (u.subst v : R⟦X⟧) ∈ orderSet R 1 := by
  rw [mem_orderSet_one_iff] at hu hv ⊢
  rw [constantCoeff_subst_of_constantCoeff_eq_zero hv.1,
    coeff_one_subst_of_constantCoeff_eq_zero hv.1]
  exact ⟨hu.1, hu.2.mul hv.2⟩

/-- Left compositional invertibility forces membership in `orderSet R 1`. -/
theorem mem_orderSet_one_of_subst_eq_X {f v : R⟦X⟧} (hf : constantCoeff f = 0)
    (h : v.subst f = X) : f ∈ orderSet R 1 :=
  mem_orderSet_one_iff.mpr ⟨hf, isUnit_coeff_one_of_subst_eq_X (.of_constantCoeff_zero' hf) h⟩

/-- A series `f : R⟦X⟧` admits a two-sided compositional inverse `g` with `constantCoeff g = 0`
if and only if `f ∈ orderSet R 1`. -/
theorem exists_subst_eq_X_iff_mem_orderSet_one {f : R⟦X⟧} :
    (∃ g : R⟦X⟧, constantCoeff g = 0 ∧ f.subst g = X ∧ g.subst f = X) ↔ f ∈ orderSet R 1 := by
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨g, hg0, hfg, -⟩
    exact mem_orderSet_one_iff.mpr
      ⟨by simpa [constantCoeff_subst_of_constantCoeff_eq_zero hg0] using congrArg constantCoeff hfg,
       .of_mul_eq_one (coeff 1 g)
        (by simpa [coeff_one_subst_of_constantCoeff_eq_zero hg0] using congrArg (coeff 1) hfg)⟩
  · obtain ⟨hf0, hf1⟩ := mem_orderSet_one_iff.mp hf
    exact ⟨f.substInvOfIsUnit hf1, constantCoeff_substInvOfIsUnit f hf1,
      subst_substInvOfIsUnit_right f hf0 hf1, subst_substInvOfIsUnit_left f hf0 hf1⟩

/-- Every `f ∈ orderSet R 1` admits a unique two-sided compositional inverse with `g(0) = 0`. -/
theorem existsUnique_subst_inv_of_mem_orderSet_one {f : R⟦X⟧} (hf : f ∈ orderSet R 1) :
    ∃! g : R⟦X⟧, constantCoeff g = 0 ∧ f.subst g = X ∧ g.subst f = X := by
  obtain ⟨hf0, hf1⟩ := mem_orderSet_one_iff.mp hf
  exact ⟨f.substInvOfIsUnit hf1, ⟨constantCoeff_substInvOfIsUnit f hf1,
    subst_substInvOfIsUnit_right f hf0 hf1, subst_substInvOfIsUnit_left f hf0 hf1⟩,
    fun g ⟨hg0, hfg, _⟩ ↦
      eq_substInvOfIsUnit_of_subst_eq_X f hf0 hf1 (.of_constantCoeff_zero' hg0) hfg⟩

end Substitution

end PowerSeries

namespace TauCeti.FormalCoordinate

variable {R : Type*} [CommRing R]

/-- Every formal coordinate belongs to `PowerSeries.orderSet R 1`. -/
theorem toPowerSeries_mem_orderSet_one (φ : FormalCoordinate R) :
    φ.toPowerSeries ∈ PowerSeries.orderSet R 1 :=
  PowerSeries.mem_orderSet_one_iff.mpr ⟨φ.constantCoeff_toPowerSeries, φ.isUnit_coeff_one⟩

/-- Linear coefficient of the compositional inverse of a formal coordinate. -/
theorem coeff_one_inv_toPowerSeries (φ : FormalCoordinate R) :
    PowerSeries.coeff 1 φ⁻¹.toPowerSeries = Ring.inverse (PowerSeries.coeff 1 φ.toPowerSeries) := by
  refine φ.isUnit_coeff_one.mul_left_cancel ?_
  have hfg : PowerSeries.coeff 1 (φ * φ⁻¹).toPowerSeries = 1 := by
    rw [mul_inv_cancel, toPowerSeries_one, PowerSeries.coeff_one_X]
  rw [toPowerSeries_mul,
    PowerSeries.coeff_one_subst_of_constantCoeff_eq_zero φ⁻¹.constantCoeff_toPowerSeries] at hfg
  rw [hfg, Ring.mul_inverse_cancel _ φ.isUnit_coeff_one]

end TauCeti.FormalCoordinate

namespace PowerSeries

open PaperLib.PowerSeries

/-- Canonical bijection between `TauCeti.FormalCoordinate R` and `orderSet R 1`. -/
def formalCoordinateEquivOrderSetOne (R : Type*) [CommRing R] :
    TauCeti.FormalCoordinate R ≃ orderSet R 1 where
  toFun φ := ⟨φ.toPowerSeries, φ.toPowerSeries_mem_orderSet_one⟩
  invFun f := ⟨f.1, (mem_orderSet_one_iff.mp f.2).1, (mem_orderSet_one_iff.mp f.2).2⟩
  left_inv _ := TauCeti.FormalCoordinate.ext rfl
  right_inv _ := rfl

@[simp] theorem formalCoordinateEquivOrderSetOne_apply {R : Type*} [CommRing R]
    (φ : TauCeti.FormalCoordinate R) :
    (formalCoordinateEquivOrderSetOne R φ : R⟦X⟧) = φ.toPowerSeries := by rfl

@[simp] theorem formalCoordinateEquivOrderSetOne_symm_toPowerSeries {R : Type*} [CommRing R]
    (f : orderSet R 1) :
    ((formalCoordinateEquivOrderSetOne R).symm f).toPowerSeries = (f : R⟦X⟧) := by rfl

/-! ### 3. Even and Odd Coefficient Bisections -/

section SemiringBisect

variable {R : Type*} [Semiring R]

/-- Even coefficient bisection `h^{\mathrm{e}}(x) = ∑_{m ≥ 0} [x^{2m}]h(x) x^m`. -/
def evenBisect : R⟦X⟧ →ₗ[R] R⟦X⟧ where
  toFun h := mk fun m ↦ coeff (2 * m) h
  map_add' _ _ := by ext m; simp
  map_smul' _ _ := by ext m; simp

/-- Odd coefficient bisection `h^{\mathrm{o}}(x) = ∑_{m ≥ 0} [x^{2m+1}]h(x) x^m`. -/
def oddBisect : R⟦X⟧ →ₗ[R] R⟦X⟧ where
  toFun h := mk fun m ↦ coeff (2 * m + 1) h
  map_add' _ _ := by ext m; simp
  map_smul' _ _ := by ext m; simp

/-- Definitional expansion of `PowerSeries.evenBisect`. -/
theorem evenBisect_def (h : R⟦X⟧) : evenBisect h = mk fun m ↦ coeff (2 * m) h := by rfl

/-- Definitional expansion of `PowerSeries.oddBisect`. -/
theorem oddBisect_def (h : R⟦X⟧) : oddBisect h = mk fun m ↦ coeff (2 * m + 1) h := by rfl

@[simp, grind =] theorem coeff_evenBisect (h : R⟦X⟧) (m : ℕ) :
    coeff m (evenBisect h) = coeff (2 * m) h := coeff_mk m (fun k ↦ coeff (2 * k) h)

@[simp, grind =] theorem coeff_oddBisect (h : R⟦X⟧) (m : ℕ) :
    coeff m (oddBisect h) = coeff (2 * m + 1) h := coeff_mk m (fun k ↦ coeff (2 * k + 1) h)

@[simp] theorem constantCoeff_evenBisect (h : R⟦X⟧) :
    constantCoeff (evenBisect h) = constantCoeff h := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_evenBisect, mul_zero,
    coeff_zero_eq_constantCoeff_apply]

@[simp] theorem constantCoeff_oddBisect (h : R⟦X⟧) :
    constantCoeff (oddBisect h) = coeff 1 h := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_oddBisect, mul_zero, zero_add]

/-- Even bisection of `X * h`: `(X * h)^{\mathrm{e}} = X * h^{\mathrm{o}}`. -/
theorem evenBisect_X_mul (h : R⟦X⟧) : evenBisect (X * h) = X * oddBisect h := by
  ext (_ | m); · simp
  · rw [coeff_evenBisect, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      coeff_succ_X_mul, coeff_succ_X_mul, coeff_oddBisect]

/-- Odd bisection of `X * h`: `(X * h)^{\mathrm{o}} = h^{\mathrm{e}}`. -/
theorem oddBisect_X_mul (h : R⟦X⟧) : oddBisect (X * h) = evenBisect h := by
  ext m; rw [coeff_oddBisect, coeff_succ_X_mul, coeff_evenBisect]

/-- Even bisection of `shiftX h`: `(shiftX h)^{\mathrm{e}} = h^{\mathrm{o}}`. -/
theorem evenBisect_shiftX (h : R⟦X⟧) : evenBisect (shiftX h) = oddBisect h := by
  ext m; rw [coeff_evenBisect, coeff_shiftX, coeff_oddBisect]

/-- Odd bisection of `shiftX h`: `(shiftX h)^{\mathrm{o}} = shiftX (h^{\mathrm{e}})`. -/
theorem oddBisect_shiftX (h : R⟦X⟧) : oddBisect (shiftX h) = shiftX (evenBisect h) := by
  ext m; rw [coeff_oddBisect, coeff_shiftX, coeff_shiftX, coeff_evenBisect,
    show 2 * m + 1 + 1 = 2 * (m + 1) by omega]

@[simp] theorem evenBisect_C (r : R) : evenBisect (C r) = C r := by
  ext (_ | m); · simp
  · rw [coeff_evenBisect, coeff_C_of_ne_zero (by omega), coeff_succ_C]

@[simp] theorem oddBisect_C (r : R) : oddBisect (C r) = 0 := by
  ext m; rw [coeff_oddBisect, coeff_C_of_ne_zero (by omega), map_zero]

@[simp] theorem evenBisect_one : evenBisect (1 : R⟦X⟧) = 1 := by
  simpa only [map_one] using evenBisect_C (1 : R)

@[simp] theorem oddBisect_one : oddBisect (1 : R⟦X⟧) = 0 := by
  simpa only [map_one] using oddBisect_C (1 : R)

@[simp] theorem evenBisect_X : evenBisect (X : R⟦X⟧) = 0 := by
  ext m; rw [coeff_evenBisect, coeff_X, ite_eq_right (by omega), map_zero]

@[simp] theorem oddBisect_X : oddBisect (X : R⟦X⟧) = 1 := by
  ext (_ | m); · simp
  · rw [coeff_oddBisect, coeff_X, ite_eq_right (by omega), coeff_one, ite_eq_right m.succ_ne_zero]

/-- A formal power series is even iff its odd bisection vanishes. -/
theorem isEven_iff_oddBisect_eq_zero {h : R⟦X⟧} : h.IsEven ↔ oddBisect h = 0 := by
  rw [isEven_iff, ← forall_coeff_eq_zero]
  exact ⟨fun hh m ↦ coeff_oddBisect h m ▸ hh (2 * m + 1) ⟨m, rfl⟩,
    fun hh n ⟨m, hm⟩ ↦ hm ▸ coeff_oddBisect h m ▸ hh m⟩

/-- A formal power series is odd iff its even bisection vanishes. -/
theorem isOdd_iff_evenBisect_eq_zero {h : R⟦X⟧} : h.IsOdd ↔ evenBisect h = 0 := by
  rw [isOdd_iff, ← forall_coeff_eq_zero]
  exact ⟨fun hh m ↦ coeff_evenBisect h m ▸ hh (2 * m) (even_two_mul m),
    fun hh n ⟨m, hm⟩ ↦ (hm.trans (two_mul m).symm) ▸ coeff_evenBisect h m ▸ hh m⟩

end SemiringBisect

/-- `R`-linear equivalence `R⟦X⟧ ≃ₗ[R] R⟦X⟧ × R⟦X⟧` sending `h ↦ (evenBisect h, oddBisect h)`. -/
def bisectLinearEquiv (R : Type*) [Semiring R] : R⟦X⟧ ≃ₗ[R] R⟦X⟧ × R⟦X⟧ where
  toLinearMap := evenBisect.prod oddBisect
  invFun p := mk fun n ↦ if n % 2 = 0 then coeff (n / 2) p.1 else coeff (n / 2) p.2
  left_inv h := ext fun n ↦ by
    simp only [LinearMap.toFun_eq_coe, LinearMap.prod_apply, Function.prod_apply, coeff_mk]
    split_ifs with hn
    · rw [coeff_evenBisect, show 2 * (n / 2) = n by omega]
    · rw [coeff_oddBisect, show 2 * (n / 2) + 1 = n by omega]
  right_inv p := Prod.ext (ext fun m ↦ by simp [Nat.mul_mod_right]) (ext fun m ↦ by
    simp only [LinearMap.toFun_eq_coe, LinearMap.prod_apply, Function.prod_apply,
      coeff_oddBisect, coeff_mk, show (2 * m + 1) % 2 = 1 by omega, ite_eq_right one_ne_zero,
      show (2 * m + 1) / 2 = m by omega])

@[simp] theorem bisectLinearEquiv_apply {R : Type*} [Semiring R] (h : R⟦X⟧) :
    bisectLinearEquiv R h = (evenBisect h, oddBisect h) := by rfl

section CommRingBisect

/-- The set `\mathcal{F}_1^{\mathrm{odd}}(R)` of odd series in `orderSet R 1`. -/
def oddOrderOneSet (R : Type*) [CommRing R] : Set R⟦X⟧ := {f ∈ orderSet R 1 | f.IsOdd}

/-- Definitional expansion of `PowerSeries.oddOrderOneSet`. -/
theorem oddOrderOneSet_def (R : Type*) [CommRing R] :
    oddOrderOneSet R = {f ∈ orderSet R 1 | f.IsOdd} := by rfl

variable {R : Type*} [CommRing R]

@[simp, grind =] theorem mem_oddOrderOneSet_iff {f : R⟦X⟧} :
    f ∈ oddOrderOneSet R ↔ f ∈ orderSet R 1 ∧ f.IsOdd := Iff.rfl

/-- The indeterminate `X` belongs to `oddOrderOneSet R`. -/
theorem X_mem_oddOrderOneSet : (X : R⟦X⟧) ∈ oddOrderOneSet R := ⟨X_mem_orderSet_one, isOdd_X⟩

/-- Substituting `X ^ 2` into `a : R⟦X⟧` coincides with `expand 2 two_ne_zero a`. -/
theorem subst_X_sq_eq_expand_two (a : R⟦X⟧) :
    a.subst (X ^ 2) = expand 2 two_ne_zero a := (expand_apply 2 two_ne_zero a).symm

/-- Expanding `evenBisect h` by factor `2` recovers `h.evenPart`. -/
theorem expand_two_evenBisect (h : R⟦X⟧) : expand 2 two_ne_zero (evenBisect h) = h.evenPart := by
  ext n; rw [coeff_expand, coeff_evenPart]; by_cases hn : Even n
  · obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hn; simp [hn]
  · rw [ite_eq_right (mt even_iff_two_dvd.mpr hn), ite_eq_right hn]

/-- Multiplying `expand 2 two_ne_zero (oddBisect h)` by `X` recovers `h.oddPart`. -/
theorem X_mul_expand_two_oddBisect (h : R⟦X⟧) :
    X * expand 2 two_ne_zero (oddBisect h) = h.oddPart := by
  ext (_ | n)
  · rw [coeff_zero_X_mul, coeff_zero_eq_constantCoeff_apply, constantCoeff_oddPart]
  · rw [coeff_succ_X_mul, coeff_expand, coeff_oddPart]; by_cases hn : 2 ∣ n
    · obtain ⟨m, rfl⟩ := hn; simp [show Odd (2 * m + 1) from ⟨m, rfl⟩]
    · rw [ite_eq_right hn, ite_eq_right (fun ⟨m, hm⟩ ↦ hn ⟨m, by omega⟩)]

@[simp] theorem evenBisect_expand_two (a : R⟦X⟧) : evenBisect (expand 2 two_ne_zero a) = a := by
  ext m; rw [coeff_evenBisect, coeff_expand_mul]

@[simp] theorem oddBisect_expand_two (a : R⟦X⟧) : oddBisect (expand 2 two_ne_zero a) = 0 := by
  ext m; rw [coeff_oddBisect, map_zero, coeff_expand_of_not_dvd]; omega

@[simp] theorem evenBisect_X_mul_expand_two (b : R⟦X⟧) :
    evenBisect (X * expand 2 two_ne_zero b) = 0 := by
  rw [evenBisect_X_mul, oddBisect_expand_two, mul_zero]

@[simp] theorem oddBisect_X_mul_expand_two (b : R⟦X⟧) :
    oddBisect (X * expand 2 two_ne_zero b) = b := by rw [oddBisect_X_mul, evenBisect_expand_two]

/-- Exact bisection decomposition `h(X) = h^{\mathrm{e}}(X^2) + X h^{\mathrm{o}}(X^2)`. -/
theorem expand_two_evenBisect_add_X_mul_expand_two_oddBisect (h : R⟦X⟧) :
    expand 2 two_ne_zero (evenBisect h) + X * expand 2 two_ne_zero (oddBisect h) = h := by
  rw [expand_two_evenBisect, X_mul_expand_two_oddBisect, evenPart_add_oddPart]

/-- Uniqueness of bisection coordinates in `h = a(X^2) + X b(X^2)`. -/
theorem eq_evenBisect_and_eq_oddBisect_of_eq {h a b : R⟦X⟧}
    (hab : h = expand 2 two_ne_zero a + X * expand 2 two_ne_zero b) :
    a = evenBisect h ∧ b = oddBisect h :=
  ⟨by rw [hab, map_add, evenBisect_expand_two, evenBisect_X_mul_expand_two, add_zero],
    by rw [hab, map_add, oddBisect_expand_two, oddBisect_X_mul_expand_two, zero_add]⟩

@[simp] theorem bisectLinearEquiv_symm_apply (p : R⟦X⟧ × R⟦X⟧) :
    (bisectLinearEquiv R).symm p = expand 2 two_ne_zero p.1 + X * expand 2 two_ne_zero p.2 :=
  (bisectLinearEquiv R).injective <| by
    rw [LinearEquiv.apply_symm_apply, bisectLinearEquiv_apply]; ext1 <;> simp

/-- A series `h : R⟦X⟧` is even iff `h = expand 2 two_ne_zero (evenBisect h)`. -/
theorem isEven_iff_eq_expand_two_evenBisect {h : R⟦X⟧} :
    h.IsEven ↔ h = expand 2 two_ne_zero (evenBisect h) :=
  expand_two_evenBisect h ▸ ⟨fun hh ↦ hh.evenPart_eq.symm, fun hh ↦ hh.symm ▸ isEven_evenPart h⟩

/-- A series `h : R⟦X⟧` is even iff `h = expand 2 two_ne_zero a` for some `a : R⟦X⟧`. -/
theorem isEven_iff_exists_eq_expand_two {h : R⟦X⟧} :
    h.IsEven ↔ ∃ a : R⟦X⟧, h = expand 2 two_ne_zero a :=
  ⟨fun hh ↦ ⟨evenBisect h, isEven_iff_eq_expand_two_evenBisect.mp hh⟩,
    fun ⟨a, ha⟩ ↦ ha ▸ isEven_iff_oddBisect_eq_zero.mpr (oddBisect_expand_two a)⟩

/-- A series `h : R⟦X⟧` is odd iff `h = X * expand 2 two_ne_zero (oddBisect h)`. -/
theorem isOdd_iff_eq_X_mul_expand_two_oddBisect {h : R⟦X⟧} :
    h.IsOdd ↔ h = X * expand 2 two_ne_zero (oddBisect h) :=
  X_mul_expand_two_oddBisect h ▸
    ⟨fun hh ↦ hh.oddPart_eq.symm, fun hh ↦ hh.symm ▸ isOdd_oddPart h⟩

/-- A series `h : R⟦X⟧` is odd iff `h = X * expand 2 two_ne_zero b` for some `b : R⟦X⟧`. -/
theorem isOdd_iff_exists_eq_X_mul_expand_two {h : R⟦X⟧} :
    h.IsOdd ↔ ∃ b : R⟦X⟧, h = X * expand 2 two_ne_zero b :=
  ⟨fun hh ↦ ⟨oddBisect h, isOdd_iff_eq_X_mul_expand_two_oddBisect.mp hh⟩,
    fun ⟨b, hb⟩ ↦ hb ▸ isOdd_iff_evenBisect_eq_zero.mpr (evenBisect_X_mul_expand_two b)⟩

/-- `f ∈ oddOrderOneSet R` iff `f` is odd and `oddBisect f ∈ orderSet R 0`. -/
theorem mem_oddOrderOneSet_iff_oddBisect_mem_orderSet_zero {f : R⟦X⟧} :
    f ∈ oddOrderOneSet R ↔ f.IsOdd ∧ oddBisect f ∈ orderSet R 0 := by
  rw [mem_oddOrderOneSet_iff, mem_orderSet_one_iff, mem_orderSet_zero_iff, constantCoeff_oddBisect]
  exact ⟨fun ⟨⟨_, hu⟩, ho⟩ ↦ ⟨ho, hu⟩, fun ⟨ho, hu⟩ ↦ ⟨⟨ho.constantCoeff_eq_zero, hu⟩, ho⟩⟩

/-- If `q ∈ orderSet R 0`, then `X * expand 2 two_ne_zero q ∈ oddOrderOneSet R`. -/
theorem X_mul_expand_two_mem_oddOrderOneSet {q : R⟦X⟧} (hq : q ∈ orderSet R 0) :
    X * expand 2 two_ne_zero q ∈ oddOrderOneSet R := by
  rw [mem_oddOrderOneSet_iff_oddBisect_mem_orderSet_zero, oddBisect_X_mul_expand_two]
  exact ⟨isOdd_iff_exists_eq_X_mul_expand_two.mpr ⟨q, rfl⟩, hq⟩

/-- Expanding a series preserves and reflects membership in `orderSet R 0`. -/
theorem expand_two_mem_orderSet_zero_iff {h : R⟦X⟧} :
    expand 2 two_ne_zero h ∈ orderSet R 0 ↔ h ∈ orderSet R 0 := by
  rw [mem_orderSet_zero_iff, mem_orderSet_zero_iff, constantCoeff_expand]

/-- Expanding any `f ∈ orderSet R 1` by factor `2` yields a series in `orderSet R 2`. -/
theorem expand_two_mem_orderSet_two_of_mem_orderSet_one {f : R⟦X⟧} (hf : f ∈ orderSet R 1) :
    expand 2 two_ne_zero f ∈ orderSet R 2 := by
  obtain ⟨hf0, hf1⟩ := mem_orderSet_one_iff.mp hf
  have h2 := coeff_expand_mul 2 two_ne_zero f 1; rw [mul_one] at h2
  rw [mem_orderSet_two_iff, constantCoeff_expand,
    coeff_expand_of_not_dvd 2 two_ne_zero f (by omega), h2]
  exact ⟨hf0, rfl, hf1⟩

private lemma mul_eq_expand_two_bisect (u v : R⟦X⟧) :
    u * v = expand 2 two_ne_zero (evenBisect u * evenBisect v + X * oddBisect u * oddBisect v) +
      X * expand 2 two_ne_zero (evenBisect u * oddBisect v + oddBisect u * evenBisect v) := by
  conv_lhs =>
    rw [← expand_two_evenBisect_add_X_mul_expand_two_oddBisect u,
      ← expand_two_evenBisect_add_X_mul_expand_two_oddBisect v]
  simp only [map_add, map_mul, expand_X]; ring

/-- Multiplicative formula for `evenBisect (u * v)`. -/
theorem evenBisect_mul (u v : R⟦X⟧) :
    evenBisect (u * v) = evenBisect u * evenBisect v + X * oddBisect u * oddBisect v :=
  ((eq_evenBisect_and_eq_oddBisect_of_eq (mul_eq_expand_two_bisect u v)).1).symm

/-- Multiplicative formula for `oddBisect (u * v)`. -/
theorem oddBisect_mul (u v : R⟦X⟧) :
    oddBisect (u * v) = evenBisect u * oddBisect v + oddBisect u * evenBisect v :=
  ((eq_evenBisect_and_eq_oddBisect_of_eq (mul_eq_expand_two_bisect u v)).2).symm

/-- Even-multiplier rule `(u(X) a(X^2))^{\mathrm{e}} = u^{\mathrm{e}}(X) a(X)`. -/
theorem evenBisect_mul_expand_two (u a : R⟦X⟧) :
    evenBisect (u * expand 2 two_ne_zero a) = evenBisect u * a := by
  rw [evenBisect_mul, evenBisect_expand_two, oddBisect_expand_two, mul_zero, add_zero]

/-- Even-multiplier rule `(u(X) a(X^2))^{\mathrm{o}} = u^{\mathrm{o}}(X) a(X)`. -/
theorem oddBisect_mul_expand_two (u a : R⟦X⟧) :
    oddBisect (u * expand 2 two_ne_zero a) = oddBisect u * a := by
  rw [oddBisect_mul, evenBisect_expand_two, oddBisect_expand_two, mul_zero, zero_add]

private lemma rescale_neg_one_expand_two (a : R⟦X⟧) :
    rescale (-1 : R) (expand 2 two_ne_zero a) = expand 2 two_ne_zero a := by
  ext n; rw [coeff_rescale, coeff_expand]; split_ifs with hn
  · obtain ⟨m, rfl⟩ := hn; rw [pow_mul, neg_one_sq, one_pow, one_mul]
  · rw [mul_zero]

private lemma rescale_neg_one_eq_expand_sub (h : R⟦X⟧) :
    rescale (-1 : R) h =
      expand 2 two_ne_zero (evenBisect h) - X * expand 2 two_ne_zero (oddBisect h) := by
  conv_lhs => rw [← expand_two_evenBisect_add_X_mul_expand_two_oddBisect h]
  rw [map_add, map_mul, rescale_neg_one_expand_two, rescale_neg_one_expand_two, rescale_neg_one_X,
    neg_mul, sub_eq_add_neg]

/-- Sign-involution sum identity: `h(X) + h(-X) = 2 h^{\mathrm{e}}(X^2)`. -/
theorem add_rescale_neg_one (h : R⟦X⟧) :
    h + rescale (-1 : R) h = 2 * expand 2 two_ne_zero (evenBisect h) := by
  rw [rescale_neg_one_eq_expand_sub]
  nth_rw 1 [← expand_two_evenBisect_add_X_mul_expand_two_oddBisect h]; ring

/-- Sign-involution difference identity: `h(X) - h(-X) = 2 X h^{\mathrm{o}}(X^2)`. -/
theorem sub_rescale_neg_one (h : R⟦X⟧) :
    h - rescale (-1 : R) h = 2 * (X * expand 2 two_ne_zero (oddBisect h)) := by
  rw [rescale_neg_one_eq_expand_sub]
  nth_rw 1 [← expand_two_evenBisect_add_X_mul_expand_two_oddBisect h]; ring

/-- Graeffe sign-involution product identity:
`h(X) h(-X) = (h^{\mathrm{e}}(X)^2 - X h^{\mathrm{o}}(X)^2)(X^2)`. -/
theorem mul_rescale_neg_one (h : R⟦X⟧) :
    h * rescale (-1 : R) h = expand 2 two_ne_zero (evenBisect h ^ 2 - X * oddBisect h ^ 2) := by
  rw [rescale_neg_one_eq_expand_sub]
  nth_rw 1 [← expand_two_evenBisect_add_X_mul_expand_two_oddBisect h]
  rw [map_sub, map_pow, map_mul, expand_X, map_pow]; ring

/-- When `2` is invertible in `R`, `h^{\mathrm{e}}(X^2) = ⅟2 • (h(X) + h(-X))`. -/
theorem expand_two_evenBisect_eq_invOf_two [Invertible (2 : R)] (h : R⟦X⟧) :
    expand 2 two_ne_zero (evenBisect h) = ⅟(2 : R) • (h + rescale (-1 : R) h) := by
  rw [add_rescale_neg_one, smul_eq_C_mul, ← mul_assoc, ← map_ofNat C 2, ← map_mul,
    invOf_mul_self, map_one, one_mul]

/-- When `2` is invertible in `R`, `X h^{\mathrm{o}}(X^2) = ⅟2 • (h(X) - h(-X))`. -/
theorem X_mul_expand_two_oddBisect_eq_invOf_two [Invertible (2 : R)] (h : R⟦X⟧) :
    X * expand 2 two_ne_zero (oddBisect h) = ⅟(2 : R) • (h - rescale (-1 : R) h) := by
  rw [sub_rescale_neg_one, smul_eq_C_mul, ← mul_assoc, ← map_ofNat C 2, ← map_mul,
    invOf_mul_self, map_one, one_mul]

/-- When `2` is invertible in `R`, `h(-X) = h(X)` iff `h` is even. -/
theorem rescale_neg_one_eq_self_iff_isEven [Invertible (2 : R)] {h : R⟦X⟧} :
    rescale (-1 : R) h = h ↔ h.IsEven :=
  ⟨fun hh ↦ by
    rw [isEven_iff_oddPart_eq_zero, ← X_mul_expand_two_oddBisect,
      X_mul_expand_two_oddBisect_eq_invOf_two, hh, sub_self, smul_zero],
   fun hh ↦ by
    rw [rescale_neg_one_eq_expand_sub, isEven_iff_oddBisect_eq_zero.mp hh, map_zero, mul_zero,
      sub_zero, ← isEven_iff_eq_expand_two_evenBisect.mp hh]⟩

/-- When `2` is invertible in `R`, `h(-X) = -h(X)` iff `h` is odd. -/
theorem rescale_neg_one_eq_neg_self_iff_isOdd [Invertible (2 : R)] {h : R⟦X⟧} :
    rescale (-1 : R) h = -h ↔ h.IsOdd :=
  ⟨fun hh ↦ by
    rw [isOdd_iff_evenPart_eq_zero, ← expand_two_evenBisect,
      expand_two_evenBisect_eq_invOf_two, hh, add_neg_cancel, smul_zero],
   fun hh ↦ by
    rw [rescale_neg_one_eq_expand_sub, isOdd_iff_evenBisect_eq_zero.mp hh, map_zero, zero_sub,
      ← isOdd_iff_eq_X_mul_expand_two_oddBisect.mp hh]⟩

end CommRingBisect

end PowerSeries

/-! ### 4. Lower-Triangular Infinite Matrices and Generalized Riordan Arrays -/

namespace Matrix

/-- An `ℕ × ℕ` lower-triangular infinite matrix `A = (a_{n,k})` (`a_{n,k} = 0` for `n < k`). -/
structure LowerTriangularInf (R : Type*) [Zero R] where
  /-- Matrix entry at row `n` and column `k`. -/
  entry : ℕ → ℕ → R
  /-- Strict upper-triangular entries (`n < k`) vanish. -/
  entry_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → entry n k = 0

namespace LowerTriangularInf

@[ext] theorem ext {R : Type*} [Zero R] {A B : LowerTriangularInf R}
    (h : ∀ n k : ℕ, A.entry n k = B.entry n k) : A = B := by
  cases A; cases B; simp only [mk.injEq]; ext n k; exact h n k

section CommRing

variable {R : Type*} [CommRing R]

/-- Zero lower-triangular infinite matrix. -/
instance instZero : Zero (LowerTriangularInf R) := ⟨⟨fun _ _ ↦ 0, fun _ ↦ rfl⟩⟩

/-- Identity lower-triangular infinite matrix `I_∞ = (δ_{n,k})`. -/
instance instOne : One (LowerTriangularInf R) :=
  ⟨⟨fun n k ↦ if n = k then 1 else 0, fun h ↦ ite_eq_right h.ne⟩⟩

/-- Entrywise addition on `LowerTriangularInf R`. -/
instance instAdd : Add (LowerTriangularInf R) :=
  ⟨fun A B ↦ ⟨fun n k ↦ A.entry n k + B.entry n k,
    fun h ↦ by rw [A.entry_eq_zero_of_lt h, B.entry_eq_zero_of_lt h, add_zero]⟩⟩

/-- Entrywise negation on `LowerTriangularInf R`. -/
instance instNeg : Neg (LowerTriangularInf R) :=
  ⟨fun A ↦ ⟨fun n k ↦ -A.entry n k, fun h ↦ by rw [A.entry_eq_zero_of_lt h, neg_zero]⟩⟩

/-- Entrywise subtraction on `LowerTriangularInf R`. -/
instance instSub : Sub (LowerTriangularInf R) :=
  ⟨fun A B ↦ ⟨fun n k ↦ A.entry n k - B.entry n k,
    fun h ↦ by rw [A.entry_eq_zero_of_lt h, B.entry_eq_zero_of_lt h, sub_zero]⟩⟩

/-- Scalar multiplication on `LowerTriangularInf R`. -/
instance instSMul : SMul R (LowerTriangularInf R) :=
  ⟨fun r A ↦ ⟨fun n k ↦ r * A.entry n k, fun h ↦ by rw [A.entry_eq_zero_of_lt h, mul_zero]⟩⟩

/-- Row-finite matrix multiplication on `LowerTriangularInf R`. -/
instance instMul : Mul (LowerTriangularInf R) where
  mul A B :=
    { entry n k := ∑ j ∈ Finset.range (n + 1), A.entry n j * B.entry j k
      entry_eq_zero_of_lt hnk := Finset.sum_eq_zero fun j hj ↦ by
        rw [B.entry_eq_zero_of_lt (lt_of_le_of_lt (Finset.mem_range_succ_iff.mp hj) hnk),
          mul_zero] }

@[simp] theorem zero_entry (n k : ℕ) : (0 : LowerTriangularInf R).entry n k = 0 := rfl

@[simp] theorem one_entry (n k : ℕ) :
    (1 : LowerTriangularInf R).entry n k = if n = k then 1 else 0 := rfl

@[simp] theorem add_entry (A B : LowerTriangularInf R) (n k : ℕ) :
    (A + B).entry n k = A.entry n k + B.entry n k := rfl

@[simp] theorem neg_entry (A : LowerTriangularInf R) (n k : ℕ) :
    (-A).entry n k = -A.entry n k := rfl

@[simp] theorem sub_entry (A B : LowerTriangularInf R) (n k : ℕ) :
    (A - B).entry n k = A.entry n k - B.entry n k := rfl

@[simp] theorem smul_entry (r : R) (A : LowerTriangularInf R) (n k : ℕ) :
    (r • A).entry n k = r * A.entry n k := rfl

@[simp] theorem mul_entry (A B : LowerTriangularInf R) (n k : ℕ) :
    (A * B).entry n k = ∑ j ∈ Finset.range (n + 1), A.entry n j * B.entry j k := rfl

/-- Product entry `(A * B).entry n k` as the interval sum over `Finset.Icc k n`. -/
theorem mul_entry_eq_sum_Icc (A B : LowerTriangularInf R) (n k : ℕ) :
    (A * B).entry n k = ∑ j ∈ Finset.Icc k n, A.entry n j * B.entry j k := by
  rw [mul_entry]
  refine (Finset.sum_subset (fun j hj ↦ Finset.mem_range_succ_iff.mpr (Finset.mem_Icc.mp hj).2)
    fun j hj hnot ↦ ?_).symm
  have := Finset.mem_range_succ_iff.mp hj; rw [Finset.mem_Icc, not_and_or] at hnot
  rw [B.entry_eq_zero_of_lt (by omega), mul_zero]

/-- Unital associative ring structure on `LowerTriangularInf R`. -/
instance instRing : Ring (LowerTriangularInf R) where
  add_assoc A B C := by ext n k; exact add_assoc _ _ _
  zero_add A := by ext n k; exact zero_add _
  add_zero A := by ext n k; exact add_zero _
  add_comm A B := by ext n k; exact add_comm _ _
  nsmul m A := ⟨fun n k ↦ m • A.entry n k, fun h ↦ by rw [A.entry_eq_zero_of_lt h, smul_zero]⟩
  nsmul_zero A := by ext n k; exact zero_smul ℕ _
  nsmul_succ m A := by ext n k; exact succ_nsmul _ m
  zsmul z A := ⟨fun n k ↦ z • A.entry n k, fun h ↦ by rw [A.entry_eq_zero_of_lt h, smul_zero]⟩
  zsmul_zero' A := by ext n k; exact zero_smul ℤ _
  zsmul_succ' m A := by ext n k; exact SubNegMonoid.zsmul_succ' m _
  zsmul_neg' m A := by ext n k; exact SubNegMonoid.zsmul_neg' m _
  neg_add_cancel A := by ext n k; exact neg_add_cancel _
  sub_eq_add_neg A B := by ext n k; exact sub_eq_add_neg _ _
  mul_assoc A B C := by
    ext n k; simp only [mul_entry, Finset.sum_mul, Finset.mul_sum]
    have hsub (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
        ∑ j ∈ Finset.range (i + 1), A.entry n i * (B.entry i j * C.entry j k) =
          ∑ j ∈ Finset.range (n + 1), (A.entry n i * B.entry i j) * C.entry j k := by
      rw [Finset.sum_subset
        (Finset.range_mono (Nat.succ_le_succ (Finset.mem_range_succ_iff.mp hi)))]
      · exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
      · intro j _ hji
        rw [B.entry_eq_zero_of_lt (by simp only [Finset.mem_range] at hji; omega),
          zero_mul, mul_zero]
    rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
  one_mul A := by
    ext n k; rw [mul_entry, Finset.sum_eq_single n]
    · simp
    · intro j _ hjn; rw [one_entry, ite_eq_right hjn.symm, zero_mul]
    · exact fun hn ↦ absurd (Finset.mem_range_succ_iff.mpr le_rfl) hn
  mul_one A := by
    ext n k; rw [mul_entry]; by_cases hkn : k ≤ n
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; rw [one_entry, ite_eq_right hjk, mul_zero]
      · exact fun hk ↦ absurd (Finset.mem_range_succ_iff.mpr hkn) hk
    · rw [A.entry_eq_zero_of_lt (not_le.mp hkn)]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [one_entry, ite_eq_right (by have := Finset.mem_range_succ_iff.mp hj; omega), mul_zero]
  left_distrib A B C := by
    ext n k; simp only [mul_entry, add_entry, mul_add, Finset.sum_add_distrib]
  right_distrib A B C := by
    ext n k; simp only [mul_entry, add_entry, add_mul, Finset.sum_add_distrib]
  zero_mul A := by ext n k; simp
  mul_zero A := by ext n k; simp

/-- `R`-module structure on `LowerTriangularInf R`. -/
instance instModule : Module R (LowerTriangularInf R) where
  one_smul A := by ext n k; exact one_mul _
  mul_smul r s A := by ext n k; exact mul_assoc _ _ _
  smul_zero r := by ext n k; exact mul_zero _
  smul_add r A B := by ext n k; exact mul_add _ _ _
  add_smul r s A := by ext n k; exact add_mul _ _ _
  zero_smul A := by ext n k; exact zero_mul _

/-- Unital `R`-algebra structure on `LowerTriangularInf R`. -/
instance instAlgebra : Algebra R (LowerTriangularInf R) :=
  Algebra.ofModule (fun r A B ↦ by ext n k; simp [Finset.mul_sum, mul_assoc])
    (fun r A B ↦ by ext n k; simp [Finset.mul_sum, mul_left_comm])

end CommRing

/-- Principal `N × N` truncation `A ↦ A_N` as a unital `R`-algebra homomorphism. -/
def truncAlgHom (R : Type*) [CommRing R] (N : ℕ) :
    LowerTriangularInf R →ₐ[R] Matrix (Fin N) (Fin N) R where
  toFun A := Matrix.of fun i j ↦ A.entry i.1 j.1
  map_one' := by ext i j; simp [Matrix.one_apply, Fin.ext_iff]
  map_mul' A B := by
    ext i j; simp only [Matrix.mul_apply, Matrix.of_apply, mul_entry]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ A.entry i.1 m * B.entry m j.1) N]
    refine Finset.sum_subset (Finset.range_mono (by omega : i.1 + 1 ≤ N)) fun m _ hmi ↦ ?_
    rw [A.entry_eq_zero_of_lt (by simp only [Finset.mem_range] at hmi; omega), zero_mul]
  map_zero' := by ext i j; rfl
  map_add' _ _ := by ext i j; rfl
  commutes' r := by ext i j; simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, Fin.ext_iff]

@[simp] theorem truncAlgHom_apply {R : Type*} [CommRing R] (N : ℕ) (A : LowerTriangularInf R)
    (i j : Fin N) : truncAlgHom R N A i j = A.entry i.1 j.1 := by rfl

/-- Joint faithfulness of principal `N × N` truncations on `LowerTriangularInf R`. -/
theorem ext_of_trunc {R : Type*} [CommRing R] {A B : LowerTriangularInf R}
    (h : ∀ N : ℕ, truncAlgHom R N A = truncAlgHom R N B) : A = B := by
  ext n k; exact congrFun₂ (h (max n k + 1)) ⟨n, by omega⟩ ⟨k, by omega⟩

end LowerTriangularInf

end Matrix

namespace PowerSeries

open PaperLib.PowerSeries

section BivariateArray

/-- Bivariate generating series `\mathcal{B}_A(x, y) = ∑_{n,k ≥ 0} A n k x^n y^k`. -/
def bivGenFun {R : Type*} (A : ℕ → ℕ → R) : MvPowerSeries (Fin 2) R := fun d ↦ A (d 0) (d 1)

/-- Definitional expansion of `PowerSeries.bivGenFun`. -/
theorem bivGenFun_def {R : Type*} (A : ℕ → ℕ → R) : bivGenFun A = fun d ↦ A (d 0) (d 1) := by rfl

/-- Forming the bivariate generating series is injective on `ℕ × ℕ` arrays. -/
theorem bivGenFun_injective {R : Type*} : Function.Injective (bivGenFun (R := R)) := fun A B h ↦ by
  ext n k; let d : Fin 2 →₀ ℕ := Finsupp.single 0 n + Finsupp.single 1 k
  simpa [bivGenFun, d] using congrFun h d

end BivariateArray

section BivariateSemiring

variable {R : Type*} [Semiring R]

/-- Second bivariate indeterminate `y = MvPowerSeries.X 1` in `MvPowerSeries (Fin 2) R`. -/
def bivY : MvPowerSeries (Fin 2) R := MvPowerSeries.X 1

@[simp] theorem coeff_bivGenFun (A : ℕ → ℕ → R) (n k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 k) (bivGenFun A) = A n k := by
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 n + Finsupp.single 1 k
  change A (d 0) (d 1) = A n k; simp [d]

@[simp] theorem bivGenFun_add (A B : ℕ → ℕ → R) :
    bivGenFun (A + B) = bivGenFun A + bivGenFun B := by ext d; rfl

@[simp] theorem bivGenFun_zero : bivGenFun (0 : ℕ → ℕ → R) = 0 := by ext d; rfl

@[simp] theorem constantCoeff_bivY :
    MvPowerSeries.constantCoeff (bivY : MvPowerSeries (Fin 2) R) = 0 :=
  MvPowerSeries.constantCoeff_X 1

/-- Row-sum generating series `∑_{n ≥ 0} (∑_{k = 0}^n A n k) X^n` of an `ℕ × ℕ` array `A`. -/
def rowSumSeries (A : ℕ → ℕ → R) : R⟦X⟧ := mk fun n ↦ ∑ k ∈ Finset.range (n + 1), A n k

/-- Definitional expansion of `PowerSeries.rowSumSeries`. -/
theorem rowSumSeries_def (A : ℕ → ℕ → R) :
    rowSumSeries A = mk fun n ↦ ∑ k ∈ Finset.range (n + 1), A n k := by rfl

@[simp, grind =] theorem coeff_rowSumSeries (A : ℕ → ℕ → R) (n : ℕ) :
    coeff n (rowSumSeries A) = ∑ k ∈ Finset.range (n + 1), A n k := coeff_mk n _

end BivariateSemiring

section BivariateGF

variable {R : Type*} [CommRing R]

/-- Embedding `R⟦X⟧ →+* MvPowerSeries (Fin 2) R` sending `X` to `MvPowerSeries.X 0`. -/
def bivX : R⟦X⟧ →+* MvPowerSeries (Fin 2) R :=
  (substAlgHom (HasSubst.X (0 : Fin 2))).toRingHom

private lemma finsupp_fin_two_eq (d : Fin 2 →₀ ℕ) :
    Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) = d := by ext i; fin_cases i <;> simp

/-- Extensionality for `MvPowerSeries (Fin 2) R` on `x^n y^k` monomials. -/
theorem bivSeries_ext {φ ψ : MvPowerSeries (Fin 2) R}
    (h : ∀ n k : ℕ, MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 k) φ =
      MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 k) ψ) : φ = ψ := by
  ext d; rw [← finsupp_fin_two_eq d]; exact h (d 0) (d 1)

@[simp] theorem bivX_C (r : R) : bivX (C r) = MvPowerSeries.C r :=
  (substAlgHom (HasSubst.X (0 : Fin 2))).commutes r

@[simp] theorem bivX_X : bivX (X : R⟦X⟧) = MvPowerSeries.X 0 :=
  substAlgHom_X (HasSubst.X (0 : Fin 2))

private lemma coeff_bivX_finsupp (f : R⟦X⟧) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (bivX f) = if d 1 = 0 then coeff (d 0) f else 0 := by
  rw [bivX, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    congrFun (coe_substAlgHom (HasSubst.X (0 : Fin 2))) f, coeff_subst_single]
  have hd : (d = Finsupp.single 0 (d 0)) ↔ d 1 = 0 :=
    ⟨fun h ↦ by simpa using congrArg (fun e : Fin 2 →₀ ℕ ↦ e 1) h,
      fun h1 ↦ by conv_lhs => rw [← finsupp_fin_two_eq d, h1, Finsupp.single_zero, add_zero]⟩
  simp [hd]

@[simp] theorem coeff_bivX (f : R⟦X⟧) (n k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 k) (bivX f) =
      if k = 0 then coeff n f else 0 := by rw [coeff_bivX_finsupp]; simp

@[simp] theorem constantCoeff_bivX (f : R⟦X⟧) :
    MvPowerSeries.constantCoeff (bivX f) = constantCoeff f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_bivX_finsupp,
    ← coeff_zero_eq_constantCoeff_apply]; simp

@[simp] theorem coeff_bivY_pow_mul (m n k : ℕ) (φ : MvPowerSeries (Fin 2) R) :
    MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 k) (bivY ^ m * φ) =
      if m ≤ k then MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 (k - m)) φ
      else 0 := by
  rw [bivY, MvPowerSeries.X_pow_eq]; split_ifs with hmk
  · have heq : Finsupp.single (0 : Fin 2) n + Finsupp.single 1 k =
        Finsupp.single 1 m + (Finsupp.single 0 n + Finsupp.single 1 (k - m)) := by
      ext i; fin_cases i <;> simp; omega
    rw [heq, MvPowerSeries.coeff_add_monomial_mul, one_mul]
  · rw [MvPowerSeries.coeff_monomial_mul, ite_eq_right]
    exact fun hle ↦ hmk (by simpa using hle 1)

@[simp] theorem coeff_bivX_mul_bivGenFun (f : R⟦X⟧) (A : ℕ → ℕ → R) (n k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 k) (bivX f * bivGenFun A) =
      ∑ p ∈ Finset.antidiagonal n, coeff p.1 f * A p.2 k := by
  rw [MvPowerSeries.coeff_mul]
  let emb : ℕ × ℕ → (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) :=
    fun p ↦ (Finsupp.single 0 p.1, Finsupp.single 0 p.2 + Finsupp.single 1 k)
  have hemb_inj : Function.Injective emb := fun p q h ↦ Prod.ext
    (by simpa [emb] using congrArg (fun x ↦ x.1 0) h)
    (by simpa [emb] using congrArg (fun x ↦ x.2 0) h)
  have hsub : (Finset.antidiagonal n).image emb ⊆
      Finset.antidiagonal (Finsupp.single 0 n + Finsupp.single 1 k) := by
    intro uv huv; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp huv
    rw [Finset.mem_antidiagonal] at hp ⊢; ext i; fin_cases i <;> simp [emb, hp]
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [emb, coeff_bivX_finsupp]
  · intro uv huv hnot
    have huv1 : uv.1 1 ≠ 0 := fun h0 ↦ hnot <| by
      rw [Finset.mem_antidiagonal] at huv
      have hn : uv.1 0 + uv.2 0 = n := by simpa using congrArg (fun e : Fin 2 →₀ ℕ ↦ e 0) huv
      have hk : uv.2 1 = k := by simpa [h0] using congrArg (fun e : Fin 2 →₀ ℕ ↦ e 1) huv
      refine Finset.mem_image.mpr ⟨(uv.1 0, uv.2 0), Finset.mem_antidiagonal.mpr hn, ?_⟩
      ext i; · fin_cases i <;> simp [emb, h0]
      · fin_cases i <;> simp [emb, hk]
    rw [coeff_bivX_finsupp, ite_eq_right huv1, zero_mul]

/-- Principal `N × N` matrix truncation `T_N(g, f)` of a generalized Riordan array. -/
def riordanTrunc (N : ℕ) (g f : R⟦X⟧) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ riordanCoeff g f i.1 j.1

@[simp] theorem riordanTrunc_apply (N : ℕ) (g f : R⟦X⟧) (i j : Fin N) :
    riordanTrunc N g f i j = coeff i.1 (g * f ^ j.1) := by rfl

/-- Predicate that `(g, f)` is a proper Riordan pair in `orderSet R 0 × orderSet R 1`. -/
def IsProperRiordanPair (g f : R⟦X⟧) : Prop := g ∈ orderSet R 0 ∧ f ∈ orderSet R 1

/-- Definitional expansion of `PowerSeries.IsProperRiordanPair`. -/
theorem isProperRiordanPair_def (g f : R⟦X⟧) :
    IsProperRiordanPair g f ↔ g ∈ orderSet R 0 ∧ f ∈ orderSet R 1 := Iff.rfl

@[simp, grind =] theorem isProperRiordanPair_iff {g f : R⟦X⟧} :
    IsProperRiordanPair g f ↔ g ∈ orderSet R 0 ∧ f ∈ orderSet R 1 := Iff.rfl

/-- Predicate that `(g, f)` is a stretched Riordan pair in `orderSet R 0 × orderSet R 2`. -/
def IsStretchedRiordanPair (g f : R⟦X⟧) : Prop := g ∈ orderSet R 0 ∧ f ∈ orderSet R 2

/-- Definitional expansion of `PowerSeries.IsStretchedRiordanPair`. -/
theorem isStretchedRiordanPair_def (g f : R⟦X⟧) :
    IsStretchedRiordanPair g f ↔ g ∈ orderSet R 0 ∧ f ∈ orderSet R 2 := Iff.rfl

@[simp, grind =] theorem isStretchedRiordanPair_iff {g f : R⟦X⟧} :
    IsStretchedRiordanPair g f ↔ g ∈ orderSet R 0 ∧ f ∈ orderSet R 2 := Iff.rfl

/-- In `MvPowerSeries (Fin 2) R`, `1 - y f(x)` is unconditionally a multiplicative unit. -/
theorem isUnit_one_sub_bivY_mul_bivX (f : R⟦X⟧) : IsUnit (1 - bivY * bivX f) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_mul, constantCoeff_bivY,
    zero_mul, sub_zero]
  exact isUnit_one

/-- Denominator-cleared bivariate generating function identity:
`(1 - y f(x)) \mathcal{B}_{T(g,f)}(x, y) = g(x)`. -/
theorem one_sub_bivY_mul_bivX_mul_bivGenFun_riordanCoeff (g f : R⟦X⟧) :
    (1 - bivY * bivX f) * bivGenFun (riordanCoeff g f) = bivX g := by
  refine bivSeries_ext fun n k ↦ ?_
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_bivGenFun, coeff_bivX,
    ← pow_one bivY, coeff_bivY_pow_mul]
  rcases k with _ | m
  · simp
  · simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, coeff_bivX_mul_bivGenFun,
      riordanCoeff_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    rw [← coeff_mul, show g * f ^ (m + 1) = f * (g * f ^ m) by ring, sub_self]

/-- Rational bivariate generating function `\mathcal{B}_{T(g,f)}(x, y) = g(x) (1 - y f(x))⁻¹`. -/
theorem bivGenFun_riordanCoeff (g f : R⟦X⟧) :
    bivGenFun (riordanCoeff g f) = bivX g * Ring.inverse (1 - bivY * bivX f) := by
  have hu := isUnit_one_sub_bivY_mul_bivX f
  exact hu.mul_left_cancel (by
    rw [one_sub_bivY_mul_bivX_mul_bivGenFun_riordanCoeff, mul_left_comm,
      Ring.mul_inverse_cancel _ hu, mul_one])

/-- Support bound: if `[x^m]f = 0` for `m < r`, then `riordanCoeff g f n k = 0` for `n < r * k`. -/
theorem riordanCoeff_eq_zero_of_lt_mul (g : R⟦X⟧) {f : R⟦X⟧} {r : ℕ}
    (hf : ∀ m < r, coeff m f = 0) {n k : ℕ} (hnk : n < r * k) :
    riordanCoeff g f n k = 0 := by
  rw [riordanCoeff_eq, ← X_pow_mul_shiftBy_of_coeff_eq_zero hf, mul_pow, ← pow_mul,
    show g * (X ^ (r * k) * shiftBy r f ^ k) = X ^ (r * k) * (g * shiftBy r f ^ k) by ring,
    coeff_X_pow_mul', ite_eq_right (not_le.mpr hnk)]

/-- Leading `(r * k, k)`-entry formula when `[x^m]f = 0` for all `m < r`. -/
theorem riordanCoeff_mul_self_of_coeff_eq_zero (g : R⟦X⟧) {f : R⟦X⟧} {r : ℕ}
    (hf : ∀ m < r, coeff m f = 0) (k : ℕ) :
    riordanCoeff g f (r * k) k = constantCoeff g * coeff r f ^ k := by
  rw [riordanCoeff_eq, ← X_pow_mul_shiftBy_of_coeff_eq_zero hf, mul_pow, ← pow_mul,
    show g * (X ^ (r * k) * shiftBy r f ^ k) = X ^ (r * k) * (g * shiftBy r f ^ k) by ring,
    show coeff (r * k) (X ^ (r * k) * (g * shiftBy r f ^ k)) =
      coeff (0 + r * k) (X ^ (r * k) * (g * shiftBy r f ^ k)) by rw [zero_add],
    coeff_X_pow_mul, coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, constantCoeff_shiftBy,
    X_pow_mul_shiftBy_of_coeff_eq_zero hf]

/-- Stretched Riordan array vanishing: `riordanCoeff g f n k = 0` whenever `n < 2 * k`. -/
theorem riordanCoeff_stretched_vanish {g f : R⟦X⟧} (hgf : IsStretchedRiordanPair g f)
    {n k : ℕ} (hnk : n < 2 * k) : riordanCoeff g f n k = 0 :=
  riordanCoeff_eq_zero_of_lt_mul g hgf.2.1 hnk

/-- Stretched Riordan array subdiagonal (`n = 2 * k`) formula and unit property. -/
theorem riordanCoeff_stretched_diag {g f : R⟦X⟧} (hgf : IsStretchedRiordanPair g f) (k : ℕ) :
    riordanCoeff g f (2 * k) k = constantCoeff g * coeff 2 f ^ k ∧
      IsUnit (riordanCoeff g f (2 * k) k) := by
  have heq := riordanCoeff_mul_self_of_coeff_eq_zero g hgf.2.1 k
  exact ⟨heq, heq ▸ (mem_orderSet_zero_iff.mp hgf.1).mul (hgf.2.2.pow k)⟩

/-- Bundled infinite lower-triangular matrix `T(g, f)` when `constantCoeff f = 0`. -/
def riordanLowerTriangular (g f : R⟦X⟧) (hf : constantCoeff f = 0) :
    Matrix.LowerTriangularInf R where
  entry := riordanCoeff g f
  entry_eq_zero_of_lt hnk := riordanCoeff_eq_zero_of_lt hf hnk

@[simp] theorem riordanLowerTriangular_entry (g f : R⟦X⟧) (hf : constantCoeff f = 0) (n k : ℕ) :
    (riordanLowerTriangular g f hf).entry n k = coeff n (g * f ^ k) := by rfl

@[simp] theorem truncAlgHom_riordanLowerTriangular (N : ℕ) (g f : R⟦X⟧)
    (hf : constantCoeff f = 0) :
    Matrix.LowerTriangularInf.truncAlgHom R N (riordanLowerTriangular g f hf) =
      riordanTrunc N g f := by rfl

/-- Whenever `constantCoeff f = 0`, `1 - f` is a multiplicative unit in `R⟦X⟧`. -/
theorem isUnit_one_sub_of_constantCoeff_eq_zero {f : R⟦X⟧} (hf : constantCoeff f = 0) :
    IsUnit (1 - f) := by
  rw [isUnit_iff_constantCoeff, map_sub, map_one, hf, sub_zero]; exact isUnit_one

/-- Denominator-cleared row-sum generating function identity for `riordanCoeff g f`. -/
theorem one_sub_mul_rowSumSeries_riordanCoeff (g : R⟦X⟧) {f : R⟦X⟧} (hf : constantCoeff f = 0) :
    (1 - f) * rowSumSeries (riordanCoeff g f) = g := by
  ext n
  have hagree : ∀ m ≤ n, coeff m (rowSumSeries (riordanCoeff g f)) =
      coeff m (g * ∑ k ∈ Finset.range (n + 1), f ^ k) := fun m hm ↦ by
    rw [coeff_rowSumSeries, Finset.mul_sum, map_sum]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) fun k _ hkm ↦ ?_
    exact riordanCoeff_eq_zero_of_lt hf (by simp only [Finset.mem_range] at hkm; omega)
  have hmul : coeff n ((1 - f) * rowSumSeries (riordanCoeff g f)) =
      coeff n ((1 - f) * (g * ∑ k ∈ Finset.range (n + 1), f ^ k)) := by
    rw [coeff_mul, coeff_mul]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    have := Finset.mem_antidiagonal.mp hp; rw [hagree p.2 (by omega)]
  rw [hmul, show (1 - f) * (g * ∑ k ∈ Finset.range (n + 1), f ^ k) =
      g * ((1 - f) * ∑ k ∈ Finset.range (n + 1), f ^ k) by ring,
    mul_neg_geom_sum, mul_sub, mul_one, map_sub,
    show coeff n (g * f ^ (n + 1)) = riordanCoeff g f n (n + 1) from rfl,
    riordanCoeff_eq_zero_of_lt hf (Nat.lt_succ_self n), sub_zero]

/-- Rational row-sum generating function `rowSumSeries (riordanCoeff g f) = g (1 - f)⁻¹`. -/
theorem rowSumSeries_riordanCoeff (g : R⟦X⟧) {f : R⟦X⟧} (hf : constantCoeff f = 0) :
    rowSumSeries (riordanCoeff g f) = g * Ring.inverse (1 - f) := by
  have hu := isUnit_one_sub_of_constantCoeff_eq_zero hf
  exact hu.mul_left_cancel (by
    rw [one_sub_mul_rowSumSeries_riordanCoeff g hf, mul_left_comm,
      Ring.mul_inverse_cancel _ hu, mul_one])

end BivariateGF

/-! ### 5. Concrete Integer Sanity Benchmarks -/

section Benchmarks

/-- Proper Riordan pair `(1 + 2 X, X + X^2)` over `ℤ` with `T(1 + 2 X, X + X^2)_{2, 1} = 3`. -/
theorem isProperRiordanPair_and_entry_int :
    IsProperRiordanPair (1 + 2 * X : ℤ⟦X⟧) (X + X ^ 2 : ℤ⟦X⟧) ∧
      riordanCoeff (1 + 2 * X : ℤ⟦X⟧) (X + X ^ 2 : ℤ⟦X⟧) 2 1 = 3 := by
  refine ⟨⟨by rw [mem_orderSet_zero_iff]; simp, by rw [mem_orderSet_one_iff]; simp⟩, ?_⟩
  rw [riordanCoeff_eq, pow_one,
    show (1 + 2 * X) * (X + X ^ 2 : ℤ⟦X⟧) = X + 3 * X ^ 2 + 2 * X ^ 3 by ring]
  simp [coeff_X]

/-- Stretched Riordan pair `(1 + X, X^2 + 3 X^3)` over `ℤ`, verifying vanishing at `(3, 2)` and
subdiagonal entry `1` at `(4, 2)`. -/
theorem isStretchedRiordanPair_and_entries_int :
    IsStretchedRiordanPair (1 + X : ℤ⟦X⟧) (X ^ 2 + 3 * X ^ 3 : ℤ⟦X⟧) ∧
      riordanCoeff (1 + X : ℤ⟦X⟧) (X ^ 2 + 3 * X ^ 3 : ℤ⟦X⟧) 3 2 = 0 ∧
      riordanCoeff (1 + X : ℤ⟦X⟧) (X ^ 2 + 3 * X ^ 3 : ℤ⟦X⟧) 4 2 = 1 := by
  have hst : IsStretchedRiordanPair (1 + X : ℤ⟦X⟧) (X ^ 2 + 3 * X ^ 3 : ℤ⟦X⟧) := by
    rw [isStretchedRiordanPair_iff, mem_orderSet_zero_iff, mem_orderSet_two_iff]; simp
  exact ⟨hst, riordanCoeff_stretched_vanish hst (by omega),
    by simpa using (riordanCoeff_stretched_diag hst 2).1⟩

/-- The formal coordinate group `TauCeti.FormalCoordinate ℤ` is non-abelian
(`X + X^2` and `-X` do not commute). -/
theorem exists_mul_ne_comm_formalCoordinate_int :
    ∃ a b : TauCeti.FormalCoordinate ℤ, a * b ≠ b * a := by
  let a : TauCeti.FormalCoordinate ℤ := ⟨X + X ^ 2, by simp, by simp⟩
  let b : TauCeti.FormalCoordinate ℤ := ⟨-X, by simp, by simp⟩
  refine ⟨a, b, fun hab ↦ ?_⟩
  have hc := congrArg (fun c : TauCeti.FormalCoordinate ℤ ↦ coeff 2 c.toPowerSeries) hab
  have hb0 : HasSubst (-X : ℤ⟦X⟧) := .of_constantCoeff_zero' (by simp)
  have ha0 : HasSubst (X + X ^ 2 : ℤ⟦X⟧) := .of_constantCoeff_zero' (by simp)
  have hab_s : (a * b).toPowerSeries = -X + X ^ 2 := by
    rw [TauCeti.FormalCoordinate.toPowerSeries_mul]
    change (X + X ^ 2 : ℤ⟦X⟧).subst (-X) = -X + X ^ 2
    rw [subst_add hb0, subst_pow hb0, subst_X hb0, neg_sq]
  have hba_s : (b * a).toPowerSeries = -X - X ^ 2 := by
    rw [TauCeti.FormalCoordinate.toPowerSeries_mul]
    change (-X : ℤ⟦X⟧).subst (X + X ^ 2) = -X - X ^ 2
    rw [show (-X : ℤ⟦X⟧) = 0 - X by ring, subst_sub ha0, subst_zero, subst_X ha0]; ring
  rw [hab_s, hba_s] at hc; simp [coeff_X] at hc

end Benchmarks

end PowerSeries

end
