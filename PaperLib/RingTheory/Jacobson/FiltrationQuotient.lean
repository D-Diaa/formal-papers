module

public import PaperLib.RingTheory.Jacobson.Quotient
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Jacobson Filtration Quotients, Local Centers, and J-Dimension

This module develops quotient and dimension theory for the Jacobson radical filtration
`Ring.jacobson A ^ n` over (not necessarily commutative) rings and algebras:

* **Two-sided joins and radical powers in quotients**: the join `I ⊔ J` of two-sided ideals is
  two-sided (`Ideal.sup_isTwoSided`), surjective ring homomorphisms commute with ideal products
  and powers even in noncommutative rings (`Ideal.map_mul_of_surjective`,
  `Ideal.map_pow_of_surjective`), and for any two-sided ideal `I ≤ Ring.jacobson R` we obtain
  `Ring.jacobson (R ⧸ I) ^ n = Ideal.map (Ideal.Quotient.mk I) (Ring.jacobson R ^ n)` together
  with the canonical ring and algebra isomorphisms
  `(R ⧸ I) ⧸ Ring.jacobson (R ⧸ I) ^ n ≃+* R ⧸ (Ring.jacobson R ^ n ⊔ I)`
  (`Ring.quotientJacobsonPowEquiv`, `Algebra.quotientJacobsonPowAlgEquiv`, using the scoped
  instance `Ring.JacobsonFiltration` for `(I ⊔ J).IsTwoSided`).
* **Local-ring center under codimension-one Jacobson radical**: when a `K`-algebra `A` satisfies
  `∀ a : A, ∃ c : K, a - algebraMap K A c ∈ Ring.jacobson A`, the Jacobson radical of
  `Subalgebra.center K A` equals the pullback of `Ring.jacobson A`
  (`Ring.jacobson_center_eq_comap`). When `K` is a field and `A` is nontrivial, the center is a
  local ring (`Ring.isLocalRing_center_of_jacobson_codim_one`) with residue field isomorphic to
  `K`.
* **J-dimension**: for a `K`-algebra `A`, `Algebra.HasJPolyGrowth K A` holds when every filtration
  quotient `A ⧸ Ring.jacobson A ^ n` is finite-dimensional over `K` with polynomial dimension
  growth, and `Algebra.jdim K A : WithTop ℝ` is the infimum of admissible growth exponents (or
  `⊤`).
  We establish invariance under `K`-algebra isomorphism (`Algebra.jdim_congr`), upper and lower
  asymptotic bounds, vanishing for finite-dimensional algebras, the dichotomy
  `Algebra.jdim K A = 0 ∨ Algebra.jdim K A = 1` when `Algebra.jdim K A ≤ 1` under stabilization
  hypotheses (`Algebra.jdim_eq_zero_or_one_of_le_one`), and the characterization
  `Algebra.jdim K A = 0 ↔ FiniteDimensional K A`.
* **Concrete witnesses**: we compute `Algebra.jdim K K = 0`, `Algebra.jdim K K⟦X⟧ = 1`
  (together with the center/local-ring codimension-one check),
  `Algebra.jdim K (K[X] ⧸ Ideal.span {X ^ 3}) = 0` with nonvanishing Jacobson radical, and
  `Ring.jacobson K[X] = ⊥` yielding `Algebra.jdim K K[X] = ⊤`.

## Main declarations

* `Ideal.sup_isTwoSided`, `Ideal.map_mul_of_surjective`, `Ideal.map_pow_of_surjective`,
  `Ring.jacobson_isTwoSided`, `Ring.jacobson_quotient_pow_eq`,
  `Ring.quotientJacobsonPowEquiv`, `Algebra.quotientJacobsonPowAlgEquiv`.
* `Ring.isUnit_center_iff`, `Ring.jacobson_center_eq_comap`,
  `Ring.isLocalRing_center_of_jacobson_codim_one`,
  `Algebra.quotientJacobsonAlgEquivOfCodimOne`,
  `Algebra.centerQuotientJacobsonAlgEquivOfCodimOne`,
  `Algebra.centerResidueAlgEquivOfCodimOne`.
* `Algebra.HasJPolyGrowth`, `Algebra.jdim`, `Algebra.jdim_congr`,
  `Algebra.jdim_le_of_eventually_finrank_bound`, `Algebra.jdim_le_of_finrank_bound`,
  `Algebra.jdim_ge_of_eventually_lower_bound`, `Algebra.jdim_ge_of_lower_bound`,
  `Algebra.jdim_eq_of_finrank_bounds`, `Algebra.jdim_eq_one_of_linear_growth`,
  `Algebra.jdim_eq_zero_of_finiteDimensional`, `Algebra.finrank_quotient_jacobson_pow_ge`,
  `Algebra.one_le_jdim_of_strictAnti_pow`, `Algebra.jdim_eq_zero_or_one_of_le_one`,
  `Algebra.jdim_eq_zero_or_one_of_le_one_of_stabilizes`,
  `Algebra.jdim_eq_zero_iff_finiteDimensional`,
  `Algebra.jdim_eq_zero_iff_finiteDimensional_of_pow_eq_bot`.
* `Algebra.jdim_field_self`, `Ring.jacobson_powerSeries`, `Ring.jacobson_powerSeries_pow`,
  `PowerSeries.quotientJacobsonPowLinearEquiv`,
  `Algebra.finrank_quotient_jacobson_pow_powerSeries`, `Algebra.jdim_powerSeries`,
  `Polynomial.quotientSpanXPowLinearEquiv`, `Algebra.jdim_quotient_span_X_pow_three`,
  `Ring.jacobson_quotient_span_X_pow_three_ne_bot`, `Ring.jacobson_polynomial`,
  `Algebra.jdim_polynomial`.
-/

public section

/-! ### 1. Two-sided ideal joins, surjective ideal powers, and radical quotient filtration -/

namespace Ideal

/-- The join (sum) of two two-sided ideals in a ring is again a two-sided ideal. -/
theorem sup_isTwoSided {R : Type*} [Ring R] (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided] :
    (I ⊔ J).IsTwoSided where
  mul_mem_of_left b hx := by
    obtain ⟨x, hxI, y, hyJ, rfl⟩ := Submodule.mem_sup.mp hx
    rw [add_mul]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (I.mul_mem_right b hxI))
      (Submodule.mem_sup_right (J.mul_mem_right b hyJ))

scoped[Ring.JacobsonFiltration] attribute [instance] Ideal.sup_isTwoSided

/-- A surjective ring homomorphism between (not necessarily commutative) rings preserves products
of left ideals. -/
theorem map_mul_of_surjective {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (J K : Ideal R) :
    Ideal.map f (J * K) = Ideal.map f J * Ideal.map f K := by
  refine le_antisymm ?_ ?_
  · refine Ideal.map_le_iff_le_comap.mpr ?_
    refine Submodule.mul_le.mpr fun j hj k hk ↦ ?_
    change f (j * k) ∈ Ideal.map f J * Ideal.map f K
    rw [map_mul]
    exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem f hj) (Ideal.mem_map_of_mem f hk)
  · refine Submodule.mul_le.mpr fun u hu v hv ↦ ?_
    obtain ⟨j, hj, rfl⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hu
    obtain ⟨k, hk, rfl⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hv
    rw [← map_mul]
    exact Ideal.mem_map_of_mem f (Ideal.mul_mem_mul hj hk)

/-- A surjective ring homomorphism between (not necessarily commutative) rings preserves powers of
left ideals. -/
theorem map_pow_of_surjective {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (J : Ideal R) (n : ℕ) :
    Ideal.map f (J ^ n) = Ideal.map f J ^ n := by
  induction n with
  | zero =>
    rw [Submodule.pow_zero, Submodule.pow_zero, Ideal.one_eq_top, Ideal.one_eq_top]
    exact Ideal.map_top f
  | succ n ih =>
    rw [Submodule.pow_succ, Submodule.pow_succ, map_mul_of_surjective f hf, ih]

end Ideal

namespace Ring

section QuotientPow

/-- The Jacobson radical of any ring is a two-sided ideal. -/
theorem jacobson_isTwoSided (R : Type*) [Ring R] : (Ring.jacobson R).IsTwoSided :=
  inferInstance

private theorem jacobson_quotient_eq_map {R : Type*} [Ring R] {I : Ideal R} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) :
    Ring.jacobson (R ⧸ I) = Ideal.map (Ideal.Quotient.mk I) (Ring.jacobson R) := by
  rw [Ring.jacobson_quotient_of_le hI]
  ext x
  rw [Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective]
  rfl

/-- For a two-sided ideal `I ≤ Ring.jacobson R` in a (not necessarily commutative) ring `R`, the
`n`-th power of `Ring.jacobson (R ⧸ I)` is the pushforward of `Ring.jacobson R ^ n`. -/
theorem jacobson_quotient_pow_eq {R : Type*} [Ring R] {I : Ideal R} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) (n : ℕ) :
    Ring.jacobson (R ⧸ I) ^ n = Ideal.map (Ideal.Quotient.mk I) (Ring.jacobson R ^ n) := by
  rw [jacobson_quotient_eq_map hI,
    Ideal.map_pow_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective]

open scoped Ring.JacobsonFiltration in
/-- For a two-sided ideal `I ≤ Ring.jacobson R` in a (not necessarily commutative) ring `R`,
`(R ⧸ I) ⧸ Ring.jacobson (R ⧸ I) ^ n` is canonically ring-isomorphic to
`R ⧸ (Ring.jacobson R ^ n ⊔ I)`. -/
def quotientJacobsonPowEquiv {R : Type*} [Ring R] {I : Ideal R} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) (n : ℕ) :
    (R ⧸ I) ⧸ Ring.jacobson (R ⧸ I) ^ n ≃+* R ⧸ (Ring.jacobson R ^ n ⊔ I) :=
  let J : Ideal R := Ring.jacobson R ^ n ⊔ I
  have hto : ∀ y ∈ Ring.jacobson (R ⧸ I) ^ n,
      Ideal.Quotient.factor (le_sup_right : I ≤ J) y = 0 := by
    intro y hy
    rw [jacobson_quotient_pow_eq hI n,
      Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Submodule.mem_sup_left hx
  have hinv : ∀ x ∈ J,
      Ideal.Quotient.mk (Ring.jacobson (R ⧸ I) ^ n) (Ideal.Quotient.mk I x) = 0 := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero, add_zero,
      Ideal.Quotient.eq_zero_iff_mem, jacobson_quotient_pow_eq hI n]
    exact Ideal.mem_map_of_mem _ ha
  { toFun := Ideal.Quotient.lift (Ring.jacobson (R ⧸ I) ^ n)
      (Ideal.Quotient.factor (le_sup_right : I ≤ J)) hto
    invFun := Ideal.Quotient.lift J
      ((Ideal.Quotient.mk (Ring.jacobson (R ⧸ I) ^ n)).comp (Ideal.Quotient.mk I)) hinv
    left_inv := by
      rintro ⟨⟨x⟩⟩
      rfl
    right_inv := by
      rintro ⟨x⟩
      rfl
    map_add' := map_add _
    map_mul' := map_mul _ }

open scoped Ring.JacobsonFiltration in
@[simp]
theorem quotientJacobsonPowEquiv_mk_mk {R : Type*} [Ring R] {I : Ideal R} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) (n : ℕ) (x : R) :
    quotientJacobsonPowEquiv hI n
        (Ideal.Quotient.mk (Ring.jacobson (R ⧸ I) ^ n) (Ideal.Quotient.mk I x)) =
      Ideal.Quotient.mk (Ring.jacobson R ^ n ⊔ I) x :=
  (rfl)

open scoped Ring.JacobsonFiltration in
@[simp]
theorem quotientJacobsonPowEquiv_symm_mk {R : Type*} [Ring R] {I : Ideal R} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) (n : ℕ) (x : R) :
    (quotientJacobsonPowEquiv hI n).symm (Ideal.Quotient.mk (Ring.jacobson R ^ n ⊔ I) x) =
      Ideal.Quotient.mk (Ring.jacobson (R ⧸ I) ^ n) (Ideal.Quotient.mk I x) :=
  (rfl)

end QuotientPow

/-! ### 2. Local-ring center under codimension-one Jacobson radical -/

section CenterLocal

/-- An element of `Subalgebra.center K A` is a unit in the center if and only if its coercion to
`A` is a unit in `A`. -/
theorem isUnit_center_iff {K A : Type*} [CommSemiring K] [Ring A] [Algebra K A]
    (z : Subalgebra.center K A) :
    IsUnit z ↔ IsUnit (z : A) := by
  refine ⟨fun hz ↦ hz.map (Subalgebra.center K A).val.toRingHom, fun hz ↦ ?_⟩
  obtain ⟨u, hu⟩ := hz
  have hinv_mem : (↑u⁻¹ : A) ∈ Subalgebra.center K A := by
    rw [Subalgebra.mem_center_iff]
    intro b
    have hzb : (z : A) * b = b * (z : A) := (Subalgebra.mem_center_iff.mp z.2 b).symm
    calc
      b * (↑u⁻¹ : A) = (↑u⁻¹ * u) * b * ↑u⁻¹ := by simp
      _ = ↑u⁻¹ * ((z : A) * b) * ↑u⁻¹ := by rw [← hu]; simp
      _ = ↑u⁻¹ * (b * (z : A)) * ↑u⁻¹ := by rw [hzb]
      _ = ↑u⁻¹ * b * (u * ↑u⁻¹) := by rw [← hu]; simp [mul_assoc]
      _ = (↑u⁻¹ : A) * b := by simp
  refine isUnit_iff_exists.mpr ⟨⟨↑u⁻¹, hinv_mem⟩, Subtype.ext ?_, Subtype.ext ?_⟩
  · change (z : A) * ↑u⁻¹ = 1
    rw [← hu]
    simp
  · change (↑u⁻¹ : A) * (z : A) = 1
    rw [← hu]
    simp

private theorem isUnit_add_of_isUnit_of_mem_jacobson {A : Type*} [Ring A] {u r : A}
    (hu : IsUnit u) (hr : r ∈ Ring.jacobson A) : IsUnit (u + r) := by
  obtain ⟨u, rfl⟩ := hu
  have h1 : IsUnit (1 + (↑u⁻¹ : A) * r) := by
    have hmul : (↑u⁻¹ : A) * r ∈ Ring.jacobson A := (Ring.jacobson A).mul_mem_left _ hr
    simpa using (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hmul) 1
  have hEq : (u : A) + r = (u : A) * (1 + (↑u⁻¹ : A) * r) := by
    rw [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
  rw [hEq]
  exact u.isUnit.mul h1

/-- If every element of a `K`-algebra `A` agrees with a scalar modulo `Ring.jacobson A`, then the
Jacobson radical of `Subalgebra.center K A` equals `(Ring.jacobson A).comap Z.val.toRingHom`. -/
theorem jacobson_center_eq_comap {K A : Type*} [CommSemiring K] [Ring A] [Algebra K A]
    (hcodim : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ Ring.jacobson A) :
    Ring.jacobson (Subalgebra.center K A) =
      (Ring.jacobson A).comap (Subalgebra.center K A).val.toRingHom := by
  ext z
  rw [Ideal.mem_comap]
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun a ↦ ?_
    obtain ⟨c, hc⟩ := hcodim a
    have hu_center : IsUnit (1 + algebraMap K (Subalgebra.center K A) c * z) :=
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hz _
    have huA : IsUnit (1 + algebraMap K A c * (z : A)) :=
      (isUnit_center_iff _).mp hu_center
    have hrA : (a - algebraMap K A c) * (z : A) ∈ Ring.jacobson A :=
      (Ring.jacobson A).mul_mem_right _ hc
    have hsum : 1 + a * (z : A) =
        (1 + algebraMap K A c * (z : A)) + (a - algebraMap K A c) * (z : A) := by
      rw [sub_mul]
      abel
    change IsUnit (1 + a * (z : A))
    rw [hsum]
    exact isUnit_add_of_isUnit_of_mem_jacobson huA hrA
  · refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun w ↦ ?_
    rw [isUnit_center_iff]
    exact TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hz (w : A)

/-- If `K` is a field and `A` is a nontrivial `K`-algebra such that every element of `A` agrees
with a scalar modulo `Ring.jacobson A`, then `Subalgebra.center K A` is a local ring. -/
theorem isLocalRing_center_of_jacobson_codim_one {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [Nontrivial A] (hcodim : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ Ring.jacobson A) :
    IsLocalRing (Subalgebra.center K A) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun z ↦ ?_
  obtain ⟨c, hc⟩ := hcodim (z : A)
  by_cases hc0 : c = 0
  · right
    rw [hc0, map_zero, sub_zero] at hc
    rw [isUnit_center_iff]
    have h := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hc (-1)
    simpa [sub_eq_add_neg, neg_mul] using h
  · left
    rw [isUnit_center_iff]
    have hu : IsUnit (algebraMap K A c) := (Ne.isUnit hc0).map (algebraMap K A)
    have hz : (z : A) = algebraMap K A c + ((z : A) - algebraMap K A c) := by abel
    rw [hz]
    exact isUnit_add_of_isUnit_of_mem_jacobson hu hc

/-- Under the codimension-one Jacobson hypothesis over a field `K`, the maximal ideal of the
local ring `Subalgebra.center K A` equals `Ring.jacobson (Subalgebra.center K A)`. -/
theorem maximalIdeal_center_eq_jacobson {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [Nontrivial A] (hcodim : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ Ring.jacobson A) :
    @IsLocalRing.maximalIdeal (Subalgebra.center K A) _
        (isLocalRing_center_of_jacobson_codim_one hcodim) =
      Ring.jacobson (Subalgebra.center K A) :=
  (@IsLocalRing.ringJacobson_eq_maximalIdeal (Subalgebra.center K A) _
    (isLocalRing_center_of_jacobson_codim_one hcodim)).symm

end CenterLocal

end Ring

/-! ### 3. Algebra quotients, residue field equivalences, and J-dimension -/

namespace Algebra

section QuotientAndResidue

open scoped Ring.JacobsonFiltration in
/-- Algebra isomorphism version of `Ring.quotientJacobsonPowEquiv`: for a `K`-algebra `R` and
a two-sided ideal `I ≤ Ring.jacobson R`, `(R ⧸ I) ⧸ Ring.jacobson (R ⧸ I) ^ n` is `K`-algebra
isomorphic to `R ⧸ (Ring.jacobson R ^ n ⊔ I)`. -/
def quotientJacobsonPowAlgEquiv {K R : Type*} [CommSemiring K] [Ring R] [Algebra K R]
    {I : Ideal R} [I.IsTwoSided] (hI : I ≤ Ring.jacobson R) (n : ℕ) :
    ((R ⧸ I) ⧸ Ring.jacobson (R ⧸ I) ^ n) ≃ₐ[K] R ⧸ (Ring.jacobson R ^ n ⊔ I) :=
  AlgEquiv.ofRingEquiv (f := Ring.quotientJacobsonPowEquiv hI n) fun k ↦ by
    change Ring.quotientJacobsonPowEquiv hI n
        (Ideal.Quotient.mk (Ring.jacobson (R ⧸ I) ^ n) (Ideal.Quotient.mk I (algebraMap K R k))) =
      Ideal.Quotient.mk (Ring.jacobson R ^ n ⊔ I) (algebraMap K R k)
    exact Ring.quotientJacobsonPowEquiv_mk_mk hI n (algebraMap K R k)

open scoped Ring.JacobsonFiltration in
@[simp]
theorem quotientJacobsonPowAlgEquiv_mk_mk {K R : Type*} [CommSemiring K] [Ring R] [Algebra K R]
    {I : Ideal R} [I.IsTwoSided] (hI : I ≤ Ring.jacobson R) (n : ℕ) (x : R) :
    quotientJacobsonPowAlgEquiv (K := K) hI n
        (Ideal.Quotient.mk (Ring.jacobson (R ⧸ I) ^ n) (Ideal.Quotient.mk I x)) =
      Ideal.Quotient.mk (Ring.jacobson R ^ n ⊔ I) x :=
  (rfl)

open scoped Ring.JacobsonFiltration in
@[simp]
theorem quotientJacobsonPowAlgEquiv_symm_mk {K R : Type*} [CommSemiring K] [Ring R] [Algebra K R]
    {I : Ideal R} [I.IsTwoSided] (hI : I ≤ Ring.jacobson R) (n : ℕ) (x : R) :
    (quotientJacobsonPowAlgEquiv (K := K) hI n).symm
        (Ideal.Quotient.mk (Ring.jacobson R ^ n ⊔ I) x) =
      Ideal.Quotient.mk (Ring.jacobson (R ⧸ I) ^ n) (Ideal.Quotient.mk I x) :=
  (rfl)

open scoped Ring.JacobsonFiltration in
theorem toRingEquiv_quotientJacobsonPowAlgEquiv {K R : Type*} [CommSemiring K] [Ring R]
    [Algebra K R] {I : Ideal R} [I.IsTwoSided] (hI : I ≤ Ring.jacobson R) (n : ℕ) :
    (quotientJacobsonPowAlgEquiv (K := K) hI n).toRingEquiv =
      Ring.quotientJacobsonPowEquiv hI n :=
  by
    ext ⟨⟨x⟩⟩
    exact quotientJacobsonPowAlgEquiv_mk_mk (K := K) hI n x

/-- If `A` is a nontrivial `K`-algebra over a field `K` satisfying
`∀ a : A, ∃ c : K, a - algebraMap K A c ∈ Ring.jacobson A`, then `A ⧸ Ring.jacobson A ≃ₐ[K] K`. -/
noncomputable def quotientJacobsonAlgEquivOfCodimOne {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [Nontrivial A]
    (hcodim : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ Ring.jacobson A) :
    (A ⧸ Ring.jacobson A) ≃ₐ[K] K := by
  have : Nontrivial (A ⧸ Ring.jacobson A) := Ring.nontrivial_quotient_of_le_jacobson le_rfl
  let φ : K →ₐ[K] A ⧸ Ring.jacobson A := Algebra.ofId K (A ⧸ Ring.jacobson A)
  have hbij : Function.Bijective φ := by
    refine ⟨φ.toRingHom.injective, fun y ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨c, hc⟩ := hcodim a
    refine ⟨c, ?_⟩
    change Ideal.Quotient.mk (Ring.jacobson A) (algebraMap K A c) =
      Ideal.Quotient.mk (Ring.jacobson A) a
    rw [eq_comm, Ideal.Quotient.eq]
    exact hc
  exact (AlgEquiv.ofBijective φ hbij).symm

theorem quotientJacobsonAlgEquivOfCodimOne_def {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [Nontrivial A]
    (hcodim : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ Ring.jacobson A) :
    quotientJacobsonAlgEquivOfCodimOne hcodim =
      (AlgEquiv.ofBijective (Algebra.ofId K (A ⧸ Ring.jacobson A))
        ⟨(Algebra.ofId K (A ⧸ Ring.jacobson A)).toRingHom.injective, fun y ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
          obtain ⟨c, hc⟩ := hcodim a
          refine ⟨c, ?_⟩
          change Ideal.Quotient.mk (Ring.jacobson A) (algebraMap K A c) =
            Ideal.Quotient.mk (Ring.jacobson A) a
          rw [eq_comm, Ideal.Quotient.eq]
          exact hc⟩).symm := by
  unfold quotientJacobsonAlgEquivOfCodimOne; rfl

theorem quotientJacobsonAlgEquivOfCodimOne_algebraMap {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [Nontrivial A]
    (hcodim : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ Ring.jacobson A) (c : K) :
    quotientJacobsonAlgEquivOfCodimOne hcodim
        (Ideal.Quotient.mk (Ring.jacobson A) (algebraMap K A c)) = c :=
  AlgEquiv.commutes (quotientJacobsonAlgEquivOfCodimOne hcodim) c

theorem quotientJacobsonAlgEquivOfCodimOne_mk_of_sub_mem {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [Nontrivial A]
    (hcodim : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ Ring.jacobson A)
    {a : A} {c : K} (hc : a - algebraMap K A c ∈ Ring.jacobson A) :
    quotientJacobsonAlgEquivOfCodimOne hcodim (Ideal.Quotient.mk (Ring.jacobson A) a) = c := by
  rw [Ideal.Quotient.eq.mpr hc, quotientJacobsonAlgEquivOfCodimOne_algebraMap]

theorem quotientJacobsonAlgEquivOfCodimOne_symm_apply {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [Nontrivial A]
    (hcodim : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ Ring.jacobson A) (c : K) :
    (quotientJacobsonAlgEquivOfCodimOne hcodim).symm c =
      Ideal.Quotient.mk (Ring.jacobson A) (algebraMap K A c) :=
  (AlgEquiv.symm_apply_eq _).mpr (quotientJacobsonAlgEquivOfCodimOne_algebraMap hcodim c).symm

@[simp]
theorem quotientJacobsonAlgEquivOfCodimOne_symm_eq_algebraMap {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [Nontrivial A]
    (hcodim : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ Ring.jacobson A) (c : K) :
    (quotientJacobsonAlgEquivOfCodimOne hcodim).symm c =
      algebraMap K (A ⧸ Ring.jacobson A) c := by
  rw [quotientJacobsonAlgEquivOfCodimOne_symm_apply, Ideal.Quotient.mk_algebraMap]

/-- Under the codimension-one Jacobson hypothesis over a field `K`, the quotient of
`Subalgebra.center K A` by its Jacobson radical is `K`-algebra isomorphic to `K`. -/
noncomputable def centerQuotientJacobsonAlgEquivOfCodimOne {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [Nontrivial A]
    (hcodim : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ Ring.jacobson A) :
    (Subalgebra.center K A ⧸ Ring.jacobson (Subalgebra.center K A)) ≃ₐ[K] K := by
  let ψ : Subalgebra.center K A →ₐ[K] K :=
    (quotientJacobsonAlgEquivOfCodimOne hcodim).toAlgHom.comp
      ((Ideal.Quotient.mkₐ K (Ring.jacobson A)).comp (Subalgebra.center K A).val)
  have hsurj : Function.Surjective ψ := fun c ↦
    ⟨algebraMap K (Subalgebra.center K A) c, by
      change quotientJacobsonAlgEquivOfCodimOne hcodim
          (Ideal.Quotient.mk (Ring.jacobson A) (algebraMap K A c)) = c
      exact quotientJacobsonAlgEquivOfCodimOne_algebraMap hcodim c⟩
  have hker : RingHom.ker ψ = Ring.jacobson (Subalgebra.center K A) := by
    have hcomap : Ring.jacobson (Subalgebra.center K A) =
        (Ring.jacobson A).comap (Subalgebra.center K A).val.toRingHom :=
      Ring.jacobson_center_eq_comap hcodim
    rw [hcomap]
    ext z
    simp [ψ, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  exact (Ideal.quotientEquivAlgOfEq K hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj)

theorem centerQuotientJacobsonAlgEquivOfCodimOne_mk {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [Nontrivial A]
    (hcodim : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ Ring.jacobson A)
    (z : Subalgebra.center K A) :
    centerQuotientJacobsonAlgEquivOfCodimOne hcodim (Ideal.Quotient.mk _ z) =
      quotientJacobsonAlgEquivOfCodimOne hcodim (Ideal.Quotient.mk (Ring.jacobson A) z.1) := by
  unfold centerQuotientJacobsonAlgEquivOfCodimOne; rfl

theorem centerQuotientJacobsonAlgEquivOfCodimOne_algebraMap {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [Nontrivial A]
    (hcodim : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ Ring.jacobson A) (c : K) :
    centerQuotientJacobsonAlgEquivOfCodimOne hcodim
        (Ideal.Quotient.mk _ (algebraMap K (Subalgebra.center K A) c)) = c :=
  quotientJacobsonAlgEquivOfCodimOne_algebraMap hcodim c

theorem centerQuotientJacobsonAlgEquivOfCodimOne_mk_of_sub_mem {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [Nontrivial A]
    (hcodim : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ Ring.jacobson A)
    {z : Subalgebra.center K A} {c : K}
    (hc : z - algebraMap K (Subalgebra.center K A) c ∈ Ring.jacobson (Subalgebra.center K A)) :
    centerQuotientJacobsonAlgEquivOfCodimOne hcodim (Ideal.Quotient.mk _ z) = c := by
  have hmem : (z : A) - algebraMap K A c ∈ Ring.jacobson A := by
    have hcomap : Ring.jacobson (Subalgebra.center K A) =
        (Ring.jacobson A).comap (Subalgebra.center K A).val.toRingHom :=
      Ring.jacobson_center_eq_comap hcodim
    rw [hcomap, Ideal.mem_comap] at hc
    exact hc
  exact (centerQuotientJacobsonAlgEquivOfCodimOne_mk hcodim z).trans
    (quotientJacobsonAlgEquivOfCodimOne_mk_of_sub_mem hcodim hmem)

theorem centerQuotientJacobsonAlgEquivOfCodimOne_mk_of_coe_sub_mem {K A : Type*} [Field K]
    [Ring A] [Algebra K A] [Nontrivial A]
    (hcodim : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ Ring.jacobson A)
    {z : Subalgebra.center K A} {c : K} (hc : (z : A) - algebraMap K A c ∈ Ring.jacobson A) :
    centerQuotientJacobsonAlgEquivOfCodimOne hcodim (Ideal.Quotient.mk _ z) = c :=
  (centerQuotientJacobsonAlgEquivOfCodimOne_mk hcodim z).trans
    (quotientJacobsonAlgEquivOfCodimOne_mk_of_sub_mem hcodim hc)

theorem centerQuotientJacobsonAlgEquivOfCodimOne_symm_apply {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [Nontrivial A]
    (hcodim : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ Ring.jacobson A) (c : K) :
    (centerQuotientJacobsonAlgEquivOfCodimOne hcodim).symm c =
      Ideal.Quotient.mk _ (algebraMap K (Subalgebra.center K A) c) :=
  (AlgEquiv.symm_apply_eq _).mpr
    (centerQuotientJacobsonAlgEquivOfCodimOne_algebraMap hcodim c).symm

@[simp]
theorem centerQuotientJacobsonAlgEquivOfCodimOne_symm_eq_algebraMap {K A : Type*} [Field K]
    [Ring A] [Algebra K A] [Nontrivial A]
    (hcodim : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ Ring.jacobson A) (c : K) :
    (centerQuotientJacobsonAlgEquivOfCodimOne hcodim).symm c = algebraMap K _ c :=
  (AlgEquiv.symm_apply_eq _).mpr (by simp)

/-- Under the codimension-one Jacobson hypothesis over a field `K`, the residue field of the local
ring `Subalgebra.center K A` is `K`-algebra isomorphic to `K`. -/
noncomputable def centerResidueAlgEquivOfCodimOne {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [Nontrivial A]
    (hcodim : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ Ring.jacobson A) :
    (Subalgebra.center K A ⧸
        @IsLocalRing.maximalIdeal (Subalgebra.center K A) _
          (Ring.isLocalRing_center_of_jacobson_codim_one hcodim)) ≃ₐ[K] K :=
  (Ideal.quotientEquivAlgOfEq K (Ring.maximalIdeal_center_eq_jacobson hcodim)).trans
    (centerQuotientJacobsonAlgEquivOfCodimOne hcodim)

theorem centerResidueAlgEquivOfCodimOne_def {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [Nontrivial A]
    (hcodim : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ Ring.jacobson A) :
    centerResidueAlgEquivOfCodimOne hcodim =
      (Ideal.quotientEquivAlgOfEq K (Ring.maximalIdeal_center_eq_jacobson hcodim)).trans
        (centerQuotientJacobsonAlgEquivOfCodimOne hcodim) := by
  unfold centerResidueAlgEquivOfCodimOne; rfl

theorem centerResidueAlgEquivOfCodimOne_mk {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [Nontrivial A]
    (hcodim : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ Ring.jacobson A)
    (z : Subalgebra.center K A) :
    centerResidueAlgEquivOfCodimOne hcodim
        (Ideal.Quotient.mk
          (@IsLocalRing.maximalIdeal (Subalgebra.center K A) _
            (Ring.isLocalRing_center_of_jacobson_codim_one hcodim)) z) =
      quotientJacobsonAlgEquivOfCodimOne hcodim (Ideal.Quotient.mk (Ring.jacobson A) z.1) :=
  centerQuotientJacobsonAlgEquivOfCodimOne_mk hcodim z

theorem centerResidueAlgEquivOfCodimOne_algebraMap {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [Nontrivial A]
    (hcodim : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ Ring.jacobson A) (c : K) :
    centerResidueAlgEquivOfCodimOne hcodim
        (Ideal.Quotient.mk
          (@IsLocalRing.maximalIdeal (Subalgebra.center K A) _
            (Ring.isLocalRing_center_of_jacobson_codim_one hcodim))
          (algebraMap K (Subalgebra.center K A) c)) = c :=
  (centerResidueAlgEquivOfCodimOne_mk hcodim _).trans
    (quotientJacobsonAlgEquivOfCodimOne_algebraMap hcodim c)

theorem centerResidueAlgEquivOfCodimOne_symm_apply {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [Nontrivial A]
    (hcodim : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ Ring.jacobson A) (c : K) :
    (centerResidueAlgEquivOfCodimOne hcodim).symm c =
      Ideal.Quotient.mk
        (@IsLocalRing.maximalIdeal (Subalgebra.center K A) _
          (Ring.isLocalRing_center_of_jacobson_codim_one hcodim))
        (algebraMap K (Subalgebra.center K A) c) :=
  (AlgEquiv.symm_apply_eq _).mpr (centerResidueAlgEquivOfCodimOne_algebraMap hcodim c).symm

@[simp]
theorem centerResidueAlgEquivOfCodimOne_symm_eq_algebraMap {K A : Type*} [Field K]
    [Ring A] [Algebra K A] [Nontrivial A]
    (hcodim : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ Ring.jacobson A) (c : K) :
    (centerResidueAlgEquivOfCodimOne hcodim).symm c = algebraMap K _ c :=
  (AlgEquiv.symm_apply_eq _).mpr (by simp)

/-- Any `K`-algebra isomorphism `e : A ≃ₐ[K] B` induces a `K`-algebra isomorphism between the
Jacobson filtration quotients `A ⧸ Ring.jacobson A ^ n` and `B ⧸ Ring.jacobson B ^ n`. -/
noncomputable def quotientJacobsonPowCongr {K A B : Type*} [CommSemiring K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (n : ℕ) :
    (A ⧸ Ring.jacobson A ^ n) ≃ₐ[K] (B ⧸ Ring.jacobson B ^ n) := by
  have hker : RingHom.ker (e.toRingEquiv : A →+* B) ≤ Ring.jacobson A := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have hx0 : x = 0 := e.injective (by simpa using hx)
    simp [hx0]
  have hjac : Ideal.map (e.toRingEquiv : A →+* B) (Ring.jacobson A) = Ring.jacobson B := by
    have hsub := Ring.map_jacobson_of_ker_le hker
    ext b
    constructor
    · intro hb
      rw [Ideal.mem_map_iff_of_surjective (e.toRingEquiv : A →+* B) e.surjective] at hb
      obtain ⟨a, ha, rfl⟩ := hb
      rw [← hsub]
      exact ⟨a, ha, rfl⟩
    · intro hb
      rw [← hsub, Submodule.mem_map] at hb
      obtain ⟨a, ha, rfl⟩ := hb
      exact Ideal.mem_map_of_mem (e.toRingEquiv : A →+* B) ha
  have hpow :
      Ideal.map (e.toRingEquiv : A →+* B) (Ring.jacobson A ^ n) = Ring.jacobson B ^ n := by
    rw [Ideal.map_pow_of_surjective (e.toRingEquiv : A →+* B) e.surjective, hjac]
  have hpow_symm :
      Ideal.map (e.symm.toRingEquiv : B →+* A) (Ring.jacobson B ^ n) = Ring.jacobson A ^ n := by
    rw [← hpow]
    ext a
    rw [Ideal.mem_map_iff_of_surjective (e.symm.toRingEquiv : B →+* A) e.symm.surjective]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [Ideal.mem_map_iff_of_surjective (e.toRingEquiv : A →+* B) e.surjective] at hb
      obtain ⟨a', ha', rfl⟩ := hb
      simpa using ha'
    · intro ha
      exact ⟨e a, Ideal.mem_map_of_mem (e.toRingEquiv : A →+* B) ha, e.symm_apply_apply a⟩
  refine
    { toFun := Ideal.Quotient.liftₐ (Ring.jacobson A ^ n)
        ((Ideal.Quotient.mkₐ K (Ring.jacobson B ^ n)).comp e.toAlgHom) fun a ha ↦ by
          change Ideal.Quotient.mk (Ring.jacobson B ^ n) (e a) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, ← hpow]
          exact Ideal.mem_map_of_mem (e.toRingEquiv : A →+* B) ha
      invFun := Ideal.Quotient.liftₐ (Ring.jacobson B ^ n)
        ((Ideal.Quotient.mkₐ K (Ring.jacobson A ^ n)).comp e.symm.toAlgHom) fun b hb ↦ by
          change Ideal.Quotient.mk (Ring.jacobson A ^ n) (e.symm b) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, ← hpow_symm]
          exact Ideal.mem_map_of_mem (e.symm.toRingEquiv : B →+* A) hb
      left_inv := by
        rintro ⟨a⟩
        change Ideal.Quotient.mk (Ring.jacobson A ^ n) (e.symm (e a)) =
          Ideal.Quotient.mk (Ring.jacobson A ^ n) a
        simp
      right_inv := by
        rintro ⟨b⟩
        change Ideal.Quotient.mk (Ring.jacobson B ^ n) (e (e.symm b)) =
          Ideal.Quotient.mk (Ring.jacobson B ^ n) b
        simp
      map_mul' := fun x y ↦ map_mul _ x y
      map_add' := fun x y ↦ map_add _ x y
      commutes' := fun k ↦ AlgHom.commutes _ k }

@[simp]
theorem quotientJacobsonPowCongr_mk {K A B : Type*} [CommSemiring K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (n : ℕ) (a : A) :
    quotientJacobsonPowCongr e n (Ideal.Quotient.mk (Ring.jacobson A ^ n) a) =
      Ideal.Quotient.mk (Ring.jacobson B ^ n) (e a) :=
  (rfl)

@[simp]
theorem quotientJacobsonPowCongr_symm_mk {K A B : Type*} [CommSemiring K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (n : ℕ) (b : B) :
    (quotientJacobsonPowCongr e n).symm (Ideal.Quotient.mk (Ring.jacobson B ^ n) b) =
      Ideal.Quotient.mk (Ring.jacobson A ^ n) (e.symm b) :=
  (rfl)

end QuotientAndResidue

/-! ### 4. J-dimension (`HasJPolyGrowth` and `jdim`) -/

section JDim

/-- A `K`-algebra `A` has polynomial Jacobson-filtration growth if every quotient
`A ⧸ Ring.jacobson A ^ n` is finite-dimensional over `K` and its dimension grows at most as
`c * n ^ r` for some `r ≥ 0` and `c : ℝ`. -/
def HasJPolyGrowth (K A : Type*) [Field K] [Ring A] [Algebra K A] : Prop :=
  (∀ n : ℕ, FiniteDimensional K (A ⧸ (Ring.jacobson A ^ n))) ∧
    ∃ r c : ℝ, 0 ≤ r ∧
      ∀ n : ℕ, (Module.finrank K (A ⧸ (Ring.jacobson A ^ n)) : ℝ) ≤ c * (n : ℝ) ^ r

theorem hasJPolyGrowth_def (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    HasJPolyGrowth K A =
      ((∀ n : ℕ, FiniteDimensional K (A ⧸ (Ring.jacobson A ^ n))) ∧
        ∃ r c : ℝ, 0 ≤ r ∧
          ∀ n : ℕ, (Module.finrank K (A ⧸ (Ring.jacobson A ^ n)) : ℝ) ≤ c * (n : ℝ) ^ r) :=
  by rfl

@[simp, grind =]
theorem hasJPolyGrowth_iff (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    HasJPolyGrowth K A ↔
      ((∀ n : ℕ, FiniteDimensional K (A ⧸ (Ring.jacobson A ^ n))) ∧
        ∃ r c : ℝ, 0 ≤ r ∧
          ∀ n : ℕ, (Module.finrank K (A ⧸ (Ring.jacobson A ^ n)) : ℝ) ≤ c * (n : ℝ) ^ r) :=
  Iff.rfl

/-- If `A` is nontrivial and every `A ⧸ Ring.jacobson A ^ n` is finite-dimensional over `K`, any
exponent `r : ℝ` admitting a bound `finrank K (A ⧸ J^n) ≤ c * n ^ r` satisfies `0 ≤ r`. -/
theorem r_nonneg_of_nontrivial {K A : Type*} [Field K] [Ring A] [Algebra K A] [Nontrivial A]
    (hfin : ∀ n : ℕ, FiniteDimensional K (A ⧸ (Ring.jacobson A ^ n))) {r c : ℝ}
    (hbound : ∀ n : ℕ, (Module.finrank K (A ⧸ (Ring.jacobson A ^ n)) : ℝ) ≤ c * (n : ℝ) ^ r) :
    0 ≤ r := by
  by_contra hr
  have hrneg : r < 0 := lt_of_not_ge hr
  have hpos : 0 < -r := neg_pos.mpr hrneg
  have htend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-r)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := (htend.eventually_gt_atTop (max c 1)).exists_forall_of_atTop
  have hN1 : 1 ≤ max N 1 := le_max_right N 1
  have hNge : N ≤ max N 1 := le_max_left N 1
  let m : ℕ := max N 1
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hN1
  have hm_pow : max c 1 < (m : ℝ) ^ (-r) := hN m hNge
  have hpow_pos : 0 < (m : ℝ) ^ (-r) := Real.rpow_pos_of_pos hmpos _
  have hJac_lt : Ring.jacobson A ^ m < ⊤ :=
    lt_of_le_of_lt (Ideal.pow_le_self (Nat.pos_iff_ne_zero.mp hN1)) (Ring.jacobson_lt_top A)
  have : Nontrivial (A ⧸ Ring.jacobson A ^ m) :=
    Ideal.Quotient.nontrivial_iff.mpr hJac_lt.ne
  have : FiniteDimensional K (A ⧸ Ring.jacobson A ^ m) := hfin m
  have hfin_ge : (1 : ℝ) ≤ Module.finrank K (A ⧸ Ring.jacobson A ^ m) := by
    exact_mod_cast Nat.succ_le_of_lt Module.finrank_pos
  have hle : (1 : ℝ) ≤ c * (m : ℝ) ^ r := hfin_ge.trans (hbound m)
  have hmul : (m : ℝ) ^ (-r) ≤ c := by
    have h := mul_le_mul_of_nonneg_left hle hpow_pos.le
    rw [mul_one, ← mul_assoc, mul_comm ((m : ℝ) ^ (-r)) c, mul_assoc,
      ← Real.rpow_add hmpos, neg_add_cancel, Real.rpow_zero, mul_one] at h
    exact h
  exact (lt_of_le_of_lt (le_max_left c 1) hm_pow).not_ge hmul

theorem hasJPolyGrowth_congr {K A B : Type*} [Field K] [Ring A] [Ring B] [Algebra K A]
    [Algebra K B] (e : A ≃ₐ[K] B) :
    HasJPolyGrowth K A ↔ HasJPolyGrowth K B := by
  have hfin_iff : ∀ n : ℕ,
      FiniteDimensional K (A ⧸ Ring.jacobson A ^ n) ↔
        FiniteDimensional K (B ⧸ Ring.jacobson B ^ n) := fun n ↦
    ⟨fun _ ↦ (quotientJacobsonPowCongr e n).toLinearEquiv.finiteDimensional,
      fun _ ↦ (quotientJacobsonPowCongr e n).symm.toLinearEquiv.finiteDimensional⟩
  have hrank : ∀ n : ℕ,
      Module.finrank K (A ⧸ Ring.jacobson A ^ n) =
        Module.finrank K (B ⧸ Ring.jacobson B ^ n) := fun n ↦
    (quotientJacobsonPowCongr e n).toLinearEquiv.finrank_eq
  simp only [hasJPolyGrowth_iff, hfin_iff, hrank]

private noncomputable def jGrowthExponents (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ ∃ c : ℝ,
    ∀ n : ℕ, (Module.finrank K (A ⧸ (Ring.jacobson A ^ n)) : ℝ) ≤ c * (n : ℝ) ^ r}

/-- The `J`-dimension of a `K`-algebra `A` over a field `K`: the infimum of all `r ≥ 0` such that
`finrank K (A ⧸ Ring.jacobson A ^ n) ≤ c * n ^ r` for some `c : ℝ`, provided every quotient
`A ⧸ Ring.jacobson A ^ n` is finite-dimensional and such `r, c` exist; otherwise `⊤`. -/
noncomputable def jdim (K A : Type*) [Field K] [Ring A] [Algebra K A] : WithTop ℝ := by
  classical
  exact if HasJPolyGrowth K A then ((sInf (jGrowthExponents K A) : ℝ) : WithTop ℝ) else ⊤

theorem jdim_def (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    jdim K A = by
      classical
      exact if HasJPolyGrowth K A then
        ((sInf {r : ℝ | 0 ≤ r ∧ ∃ c : ℝ,
          ∀ n : ℕ, (Module.finrank K (A ⧸ (Ring.jacobson A ^ n)) : ℝ) ≤ c * (n : ℝ) ^ r} :
            ℝ) : WithTop ℝ)
      else ⊤ := by
  classical
  rfl

theorem jdim_of_hasJPolyGrowth {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (h : HasJPolyGrowth K A) :
    jdim K A =
      ((sInf {r : ℝ | 0 ≤ r ∧ ∃ c : ℝ,
        ∀ n : ℕ, (Module.finrank K (A ⧸ (Ring.jacobson A ^ n)) : ℝ) ≤ c * (n : ℝ) ^ r} :
          ℝ) : WithTop ℝ) := by
  classical
  rw [jdim_def]
  exact ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h)

theorem jdim_of_not_hasJPolyGrowth {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (h : ¬ HasJPolyGrowth K A) :
    jdim K A = ⊤ := by
  classical
  rw [jdim_def]
  exact ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')

@[simp, grind =]
theorem jdim_eq_top_iff {K A : Type*} [Field K] [Ring A] [Algebra K A] :
    jdim K A = ⊤ ↔ ¬ HasJPolyGrowth K A := by
  by_cases h : HasJPolyGrowth K A
  · refine ⟨fun hj ↦ ?_, fun hn ↦ False.elim (hn h)⟩
    rw [jdim_of_hasJPolyGrowth h] at hj
    exact absurd hj WithTop.coe_ne_top
  · exact ⟨fun _ ↦ h, fun _ ↦ jdim_of_not_hasJPolyGrowth h⟩

theorem jdim_ne_top_iff {K A : Type*} [Field K] [Ring A] [Algebra K A] :
    jdim K A ≠ ⊤ ↔ HasJPolyGrowth K A := by
  simp

theorem jdim_nonneg {K A : Type*} [Field K] [Ring A] [Algebra K A] :
    (0 : WithTop ℝ) ≤ jdim K A := by
  by_cases h : HasJPolyGrowth K A
  · rw [jdim_of_hasJPolyGrowth h]
    exact_mod_cast Real.sInf_nonneg fun r hr ↦ by
      rcases hr with ⟨hr0, _⟩
      exact hr0
  · rw [jdim_of_not_hasJPolyGrowth h]
    exact le_top

/-- `J`-dimension is invariant under `K`-algebra isomorphisms. -/
theorem jdim_congr {K A B : Type*} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    (e : A ≃ₐ[K] B) : jdim K A = jdim K B := by
  have hgrowth : HasJPolyGrowth K A ↔ HasJPolyGrowth K B := hasJPolyGrowth_congr e
  have hrank : ∀ n : ℕ,
      Module.finrank K (A ⧸ Ring.jacobson A ^ n) =
        Module.finrank K (B ⧸ Ring.jacobson B ^ n) := fun n ↦
    (quotientJacobsonPowCongr e n).toLinearEquiv.finrank_eq
  by_cases hA : HasJPolyGrowth K A
  · have hB : HasJPolyGrowth K B := hgrowth.mp hA
    rw [jdim_of_hasJPolyGrowth hA, jdim_of_hasJPolyGrowth hB]
    simp_rw [hrank]
  · rw [jdim_of_not_hasJPolyGrowth hA, jdim_of_not_hasJPolyGrowth (fun hB ↦ hA (hgrowth.mpr hB))]

private theorem finrank_quotient_jacobson_pow_zero {K A : Type*} [Field K] [Ring A]
    [Algebra K A] :
    Module.finrank K (A ⧸ Ring.jacobson A ^ 0) = 0 := by
  have : Subsingleton (A ⧸ Ring.jacobson A ^ 0) := by
    rw [Submodule.pow_zero, Ideal.one_eq_top]
    infer_instance
  exact Module.finrank_zero_of_subsingleton

/-- Upper bound on `jdim`: if every quotient `A ⧸ Ring.jacobson A ^ n` is finite-dimensional over
`K` and `finrank K (A ⧸ Ring.jacobson A ^ n) ≤ c * n ^ r` holds for all sufficiently large `n`
with `0 ≤ r`, then `jdim K A ≤ r`. -/
theorem jdim_le_of_eventually_finrank_bound {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (hfin : ∀ n : ℕ, FiniteDimensional K (A ⧸ Ring.jacobson A ^ n))
    {r c : ℝ} (hr : 0 ≤ r) (N : ℕ)
    (hbound : ∀ n : ℕ, N ≤ n →
      (Module.finrank K (A ⧸ Ring.jacobson A ^ n) : ℝ) ≤ c * (n : ℝ) ^ r) :
    jdim K A ≤ (r : WithTop ℝ) := by
  let M : ℕ := (Finset.range N).sup fun n ↦ Module.finrank K (A ⧸ Ring.jacobson A ^ n)
  let C : ℝ := max c (M : ℝ)
  have hC0 : 0 ≤ C := le_trans (Nat.cast_nonneg M) (le_max_right c (M : ℝ))
  have hcC : c ≤ C := le_max_left c (M : ℝ)
  have hC : ∀ n : ℕ, (Module.finrank K (A ⧸ Ring.jacobson A ^ n) : ℝ) ≤ C * (n : ℝ) ^ r := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [finrank_quotient_jacobson_pow_zero]
      simp only [Nat.cast_zero]
      exact mul_nonneg hC0 (Real.rpow_nonneg le_rfl r)
    · by_cases hnN : N ≤ n
      · exact (hbound n hnN).trans
          (mul_le_mul_of_nonneg_right hcC (Real.rpow_nonneg (Nat.cast_nonneg n) r))
      · have hnlt : n < N := lt_of_not_ge hnN
        have hfin_le : Module.finrank K (A ⧸ Ring.jacobson A ^ n) ≤ M :=
          Finset.le_sup (f := fun k ↦ Module.finrank K (A ⧸ Ring.jacobson A ^ k))
            (Finset.mem_range.mpr hnlt)
        have h1n : (1 : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero hn0
        have h1pow : (1 : ℝ) ≤ (n : ℝ) ^ r := Real.one_le_rpow h1n hr
        calc
          (Module.finrank K (A ⧸ Ring.jacobson A ^ n) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hfin_le
          _ ≤ C := le_max_right c (M : ℝ)
          _ = C * 1 := (mul_one C).symm
          _ ≤ C * (n : ℝ) ^ r := mul_le_mul_of_nonneg_left h1pow hC0
  have hgrowth : HasJPolyGrowth K A := ⟨hfin, r, C, hr, hC⟩
  rw [jdim_of_hasJPolyGrowth hgrowth]
  have hbdd : BddBelow {x : ℝ | 0 ≤ x ∧ ∃ c' : ℝ,
      ∀ n : ℕ, (Module.finrank K (A ⧸ Ring.jacobson A ^ n) : ℝ) ≤ c' * (n : ℝ) ^ x} :=
    ⟨0, fun _ hx ↦ hx.1⟩
  exact_mod_cast csInf_le hbdd ⟨hr, C, hC⟩

/-- Upper bound on `jdim`: if every quotient `A ⧸ Ring.jacobson A ^ n` is finite-dimensional over
`K` and `finrank K (A ⧸ Ring.jacobson A ^ n) ≤ c * n ^ r` holds for all `n ≥ 1` with `0 ≤ r`,
then `jdim K A ≤ r`. -/
theorem jdim_le_of_finrank_bound {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (hfin : ∀ n : ℕ, FiniteDimensional K (A ⧸ Ring.jacobson A ^ n))
    {r c : ℝ} (hr : 0 ≤ r)
    (hbound : ∀ n : ℕ, 1 ≤ n →
      (Module.finrank K (A ⧸ Ring.jacobson A ^ n) : ℝ) ≤ c * (n : ℝ) ^ r) :
    jdim K A ≤ (r : WithTop ℝ) :=
  jdim_le_of_eventually_finrank_bound hfin hr 1 hbound

/-- Lower bound on `jdim`: if `c₀ * n ^ k ≤ finrank K (A ⧸ Ring.jacobson A ^ n)` holds for all
sufficiently large `n` with `0 < c₀`, then `(k : WithTop ℝ) ≤ jdim K A`. -/
theorem jdim_ge_of_eventually_lower_bound {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {c₀ k : ℝ} (hc₀ : 0 < c₀) (N : ℕ)
    (hbound : ∀ n : ℕ, N ≤ n →
      c₀ * (n : ℝ) ^ k ≤ (Module.finrank K (A ⧸ Ring.jacobson A ^ n) : ℝ)) :
    (k : WithTop ℝ) ≤ jdim K A := by
  by_cases hgrowth : HasJPolyGrowth K A
  · by_cases hk : k ≤ 0
    · exact le_trans (by exact_mod_cast hk) jdim_nonneg
    · have hkpos : 0 < k := lt_of_not_ge hk
      rw [jdim_of_hasJPolyGrowth hgrowth]
      have hne : ({x : ℝ | 0 ≤ x ∧ ∃ c : ℝ,
          ∀ n : ℕ, (Module.finrank K (A ⧸ Ring.jacobson A ^ n) : ℝ) ≤
            c * (n : ℝ) ^ x}).Nonempty :=
        let ⟨r, c, hr, hc⟩ := hgrowth.2
        ⟨r, hr, c, hc⟩
      refine WithTop.coe_le_coe.mpr (le_csInf hne fun r hr ↦ ?_)
      rcases hr with ⟨hr0, c, hc⟩
      by_contra hrk
      have hrk' : r < k := lt_of_not_ge hrk
      have hdiff : 0 < k - r := sub_pos.mpr hrk'
      have htend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (k - r)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop hdiff).comp tendsto_natCast_atTop_atTop
      obtain ⟨M, hM⟩ := (htend.eventually_gt_atTop (max (c / c₀) 1)).exists_forall_of_atTop
      let m : ℕ := max (max M N) 1
      have hm1 : 1 ≤ m := le_max_right _ _
      have hmN : N ≤ m := (le_max_right M N).trans (le_max_left _ _)
      have hmM : M ≤ m := (le_max_left M N).trans (le_max_left _ _)
      have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hmpow_pos : 0 < (m : ℝ) ^ r := Real.rpow_pos_of_pos hmpos r
      have hfin_bound : c₀ * (m : ℝ) ^ k ≤ c * (m : ℝ) ^ r :=
        (hbound m hmN).trans (hc m)
      have hdiv : (m : ℝ) ^ (k - r) ≤ c / c₀ := by
        rw [Real.rpow_sub hmpos, div_le_iff₀ hmpow_pos, mul_comm (c / c₀),
          ← mul_div_assoc, le_div_iff₀ hc₀]
        linarith [hfin_bound]
      exact (lt_of_le_of_lt (le_max_left (c / c₀) 1) (hM m hmM)).not_ge hdiv
  · rw [jdim_of_not_hasJPolyGrowth hgrowth]
    exact le_top

/-- Lower bound on `jdim`: if `c₀ * n ^ k ≤ finrank K (A ⧸ Ring.jacobson A ^ n)` holds for all
`n ≥ 1` with `0 < c₀`, then `(k : WithTop ℝ) ≤ jdim K A`. -/
theorem jdim_ge_of_lower_bound {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {c₀ k : ℝ} (hc₀ : 0 < c₀)
    (hbound : ∀ n : ℕ, 1 ≤ n →
      c₀ * (n : ℝ) ^ k ≤ (Module.finrank K (A ⧸ Ring.jacobson A ^ n) : ℝ)) :
    (k : WithTop ℝ) ≤ jdim K A :=
  jdim_ge_of_eventually_lower_bound hc₀ 1 hbound

/-- Exact `jdim` from matching polynomial upper and lower bounds on `finrank K (A ⧸ J^n)`. -/
theorem jdim_eq_of_finrank_bounds {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (hfin : ∀ n : ℕ, FiniteDimensional K (A ⧸ Ring.jacobson A ^ n))
    {c₀ c k : ℝ} (hc₀ : 0 < c₀) (hk : 0 ≤ k)
    (hlo : ∀ n : ℕ, 1 ≤ n →
      c₀ * (n : ℝ) ^ k ≤ (Module.finrank K (A ⧸ Ring.jacobson A ^ n) : ℝ))
    (hhi : ∀ n : ℕ, 1 ≤ n →
      (Module.finrank K (A ⧸ Ring.jacobson A ^ n) : ℝ) ≤ c * (n : ℝ) ^ k) :
    jdim K A = (k : WithTop ℝ) :=
  le_antisymm (jdim_le_of_finrank_bound hfin hk hhi) (jdim_ge_of_lower_bound hc₀ hlo)

/-- If every quotient `A ⧸ Ring.jacobson A ^ n` is finite-dimensional and satisfies
`n ≤ finrank K (A ⧸ Ring.jacobson A ^ n) ≤ c * n` for all `n ≥ 1`, then `jdim K A = 1`. -/
theorem jdim_eq_one_of_linear_growth {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (hfin : ∀ n : ℕ, FiniteDimensional K (A ⧸ Ring.jacobson A ^ n)) {c : ℝ}
    (hlo : ∀ n : ℕ, 1 ≤ n → n ≤ Module.finrank K (A ⧸ Ring.jacobson A ^ n))
    (hhi : ∀ n : ℕ, 1 ≤ n → (Module.finrank K (A ⧸ Ring.jacobson A ^ n) : ℝ) ≤ c * n) :
    jdim K A = 1 := by
  have h := jdim_eq_of_finrank_bounds (k := 1) hfin one_pos zero_le_one
    (fun n hn ↦ by simpa using (show (n : ℝ) ≤ Module.finrank K (A ⧸ Ring.jacobson A ^ n) from by
      exact_mod_cast hlo n hn))
    (fun n hn ↦ by simpa using hhi n hn)
  simpa using h

/-- Every finite-dimensional `K`-algebra has `J`-dimension `0`. -/
theorem jdim_eq_zero_of_finiteDimensional {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] : jdim K A = 0 := by
  have hfin : ∀ n : ℕ, FiniteDimensional K (A ⧸ Ring.jacobson A ^ n) := fun n ↦
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ K (Ring.jacobson A ^ n)).toLinearMap
      (Ideal.Quotient.mkₐ_surjective K _)
  have hle : jdim K A ≤ (0 : WithTop ℝ) :=
    jdim_le_of_finrank_bound hfin le_rfl (c := (Module.finrank K A : ℝ)) fun n _ ↦ by
      rw [Real.rpow_zero, mul_one]
      exact_mod_cast LinearMap.finrank_le_finrank_of_surjective
        (f := (Ideal.Quotient.mkₐ K (Ring.jacobson A ^ n)).toLinearMap)
        (Ideal.Quotient.mkₐ_surjective K (Ring.jacobson A ^ n))
  exact le_antisymm hle jdim_nonneg

/-- If all Jacobson filtration quotients `A ⧸ Ring.jacobson A ^ n` are finite-dimensional and
`Ring.jacobson A ^ (n + 1) < Ring.jacobson A ^ n` for all `n ≥ 1`, then
`n ≤ finrank K (A ⧸ Ring.jacobson A ^ n)` for all `n : ℕ`. -/
theorem finrank_quotient_jacobson_pow_ge {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (hfin : ∀ n : ℕ, FiniteDimensional K (A ⧸ Ring.jacobson A ^ n))
    (hdec : ∀ n : ℕ, 1 ≤ n → Ring.jacobson A ^ (n + 1) < Ring.jacobson A ^ n) :
    ∀ n : ℕ, n ≤ Module.finrank K (A ⧸ Ring.jacobson A ^ n) := by
  intro n
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · have : Nontrivial A :=
        not_subsingleton_iff_nontrivial.mp fun _ ↦
          (hdec 1 le_rfl).ne (by ext x; simp [Subsingleton.elim x 0])
      have hjac : Ring.jacobson A ^ 1 < ⊤ := by
        rw [Submodule.pow_one]
        exact Ring.jacobson_lt_top A
      have : Nontrivial (A ⧸ Ring.jacobson A ^ 1) :=
        Ideal.Quotient.nontrivial_iff.mpr hjac.ne
      have : FiniteDimensional K (A ⧸ Ring.jacobson A ^ 1) := hfin 1
      exact Nat.succ_le_of_lt Module.finrank_pos
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have ih' : n ≤ Module.finrank K (A ⧸ Ring.jacobson A ^ n) := ih
      have : FiniteDimensional K (A ⧸ Ring.jacobson A ^ (n + 1)) := hfin (n + 1)
      let π : (A ⧸ Ring.jacobson A ^ (n + 1)) →ₗ[K] (A ⧸ Ring.jacobson A ^ n) :=
        (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right (Nat.le_succ n))).toLinearMap
      have hsurj : Function.Surjective π :=
        Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ n))
      have hker_ne : LinearMap.ker π ≠ ⊥ := by
        intro hker
        have hinj : Function.Injective π := LinearMap.ker_eq_bot.mp hker
        have hle : Ring.jacobson A ^ n ≤ Ring.jacobson A ^ (n + 1) := by
          intro x hx
          have hpx : π (Ideal.Quotient.mk (Ring.jacobson A ^ (n + 1)) x) = 0 := by
            change Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n))
              (Ideal.Quotient.mk (Ring.jacobson A ^ (n + 1)) x) = 0
            rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
            exact hx
          have h0 : Ideal.Quotient.mk (Ring.jacobson A ^ (n + 1)) x = 0 :=
            hinj (hpx.trans (map_zero π).symm)
          exact Ideal.Quotient.eq_zero_iff_mem.mp h0
        exact (hdec n hn1).not_ge hle
      have : Nontrivial (LinearMap.ker π) := Submodule.nontrivial_iff_ne_bot.mpr hker_ne
      have hker_pos : 1 ≤ Module.finrank K (LinearMap.ker π) :=
        Nat.succ_le_of_lt Module.finrank_pos
      have hrk := LinearMap.finrank_range_add_finrank_ker π
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrk
      omega

/-- If all Jacobson filtration quotients `A ⧸ Ring.jacobson A ^ n` are finite-dimensional and
`Ring.jacobson A ^ (n + 1) < Ring.jacobson A ^ n` for all `n ≥ 1`, then `1 ≤ Algebra.jdim K A`. -/
theorem one_le_jdim_of_strictAnti_pow {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (hfin : ∀ n : ℕ, FiniteDimensional K (A ⧸ Ring.jacobson A ^ n))
    (hdec : ∀ n : ℕ, 1 ≤ n → Ring.jacobson A ^ (n + 1) < Ring.jacobson A ^ n) :
    (1 : WithTop ℝ) ≤ jdim K A := by
  have h := jdim_ge_of_lower_bound (K := K) (A := A) (c₀ := 1) (k := 1) one_pos fun n hn ↦ by
    simpa using (show (n : ℝ) ≤ Module.finrank K (A ⧸ Ring.jacobson A ^ n) from by
      exact_mod_cast finrank_quotient_jacobson_pow_ge hfin hdec n)
  simpa using h

/-- **J-dimension dichotomy** (stabilization to finite dimension): if all quotients
`A ⧸ Ring.jacobson A ^ n` are finite-dimensional, stabilization `J ^ (n + 1) = J ^ n` (for
`n ≥ 1`) implies `FiniteDimensional K A`, and `Algebra.jdim K A ≤ 1`, then
`Algebra.jdim K A = 0 ∨ Algebra.jdim K A = 1`. -/
theorem jdim_eq_zero_or_one_of_le_one_of_stabilizes {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (hfin : ∀ n : ℕ, FiniteDimensional K (A ⧸ Ring.jacobson A ^ n))
    (hStab : ∀ n : ℕ, 1 ≤ n → Ring.jacobson A ^ (n + 1) = Ring.jacobson A ^ n →
      FiniteDimensional K A)
    (hle : jdim K A ≤ 1) : jdim K A = 0 ∨ jdim K A = 1 := by
  by_cases hex : ∃ n : ℕ, 1 ≤ n ∧ Ring.jacobson A ^ (n + 1) = Ring.jacobson A ^ n
  · obtain ⟨n, hn, heq⟩ := hex
    have : FiniteDimensional K A := hStab n hn heq
    exact Or.inl (jdim_eq_zero_of_finiteDimensional)
  · push Not at hex
    have hdec : ∀ n : ℕ, 1 ≤ n → Ring.jacobson A ^ (n + 1) < Ring.jacobson A ^ n := fun n hn ↦
      lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ n)) (hex n hn)
    exact Or.inr (le_antisymm hle (one_le_jdim_of_strictAnti_pow hfin hdec))

/-- **J-dimension dichotomy**: if all quotients `A ⧸ Ring.jacobson A ^ n` are finite-dimensional,
stabilization `J ^ (n + 1) = J ^ n` (for `n ≥ 1`) forces `J ^ n = ⊥`, and `Algebra.jdim K A ≤ 1`,
then `Algebra.jdim K A = 0 ∨ Algebra.jdim K A = 1`. -/
theorem jdim_eq_zero_or_one_of_le_one {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (hfin : ∀ n : ℕ, FiniteDimensional K (A ⧸ Ring.jacobson A ^ n))
    (hNak : ∀ n : ℕ, 1 ≤ n → Ring.jacobson A ^ (n + 1) = Ring.jacobson A ^ n →
      Ring.jacobson A ^ n = ⊥)
    (hle : jdim K A ≤ 1) : jdim K A = 0 ∨ jdim K A = 1 := by
  refine jdim_eq_zero_or_one_of_le_one_of_stabilizes hfin (fun n hn heq ↦ ?_) hle
  have hbot : Ring.jacobson A ^ n = ⊥ := hNak n hn heq
  have : FiniteDimensional K (A ⧸ Ring.jacobson A ^ n) := hfin n
  have hinj : Function.Injective
      (Ideal.Quotient.mkₐ K (Ring.jacobson A ^ n)).toLinearMap := by
    rw [← LinearMap.ker_eq_bot]
    ext x
    simp [Ideal.Quotient.eq_zero_iff_mem, hbot]
  have e := LinearEquiv.ofBijective
    (Ideal.Quotient.mkₐ K (Ring.jacobson A ^ n)).toLinearMap
    ⟨hinj, Ideal.Quotient.mk_surjective⟩
  exact e.symm.finiteDimensional

/-- Under finite-dimensionality of all `A ⧸ Ring.jacobson A ^ n` and the stabilization condition
`J ^ (n + 1) = J ^ n → FiniteDimensional K A` (`n ≥ 1`), `Algebra.jdim K A = 0` holds if and only
if `A` is finite-dimensional over `K`. -/
theorem jdim_eq_zero_iff_finiteDimensional {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (hfin : ∀ n : ℕ, FiniteDimensional K (A ⧸ Ring.jacobson A ^ n))
    (hStab : ∀ n : ℕ, 1 ≤ n → Ring.jacobson A ^ (n + 1) = Ring.jacobson A ^ n →
      FiniteDimensional K A) :
    jdim K A = 0 ↔ FiniteDimensional K A := by
  refine ⟨fun hj0 ↦ ?_, fun _ ↦ jdim_eq_zero_of_finiteDimensional⟩
  by_contra hnot
  have hdec : ∀ n : ℕ, 1 ≤ n → Ring.jacobson A ^ (n + 1) < Ring.jacobson A ^ n := fun n hn ↦
    lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ n)) fun heq ↦ hnot (hStab n hn heq)
  have h1 : (1 : WithTop ℝ) ≤ jdim K A := one_le_jdim_of_strictAnti_pow hfin hdec
  rw [hj0] at h1
  exact absurd (WithTop.coe_le_coe.mp h1) (by norm_num)

/-- Variant of `Algebra.jdim_eq_zero_iff_finiteDimensional` where stabilization implies
`Ring.jacobson A ^ n = ⊥`. -/
theorem jdim_eq_zero_iff_finiteDimensional_of_pow_eq_bot {K A : Type*} [Field K] [Ring A]
    [Algebra K A] (hfin : ∀ n : ℕ, FiniteDimensional K (A ⧸ Ring.jacobson A ^ n))
    (hNak : ∀ n : ℕ, 1 ≤ n → Ring.jacobson A ^ (n + 1) = Ring.jacobson A ^ n →
      Ring.jacobson A ^ n = ⊥) :
    jdim K A = 0 ↔ FiniteDimensional K A := by
  refine jdim_eq_zero_iff_finiteDimensional hfin fun n hn heq ↦ ?_
  have hbot : Ring.jacobson A ^ n = ⊥ := hNak n hn heq
  have hinj : Function.Injective
      (Ideal.Quotient.mkₐ K (Ring.jacobson A ^ n)).toLinearMap := by
    rw [← LinearMap.ker_eq_bot]
    ext x
    simp [Ideal.Quotient.eq_zero_iff_mem, hbot]
  have e := LinearEquiv.ofBijective
    (Ideal.Quotient.mkₐ K (Ring.jacobson A ^ n)).toLinearMap
    ⟨hinj, Ideal.Quotient.mk_surjective⟩
  exact e.symm.finiteDimensional

end JDim

end Algebra

/-! ### 5. Non-trivial witnesses and sharpness checks -/

section Witnesses

/-- Every field `K` viewed as a `K`-algebra has `J`-dimension `0`. -/
theorem Algebra.jdim_field_self (K : Type*) [Field K] : Algebra.jdim K K = 0 :=
  Algebra.jdim_eq_zero_of_finiteDimensional

/-- Over a field `K`, the Jacobson radical of `K⟦X⟧` is generated by `PowerSeries.X`. -/
theorem Ring.jacobson_powerSeries (K : Type*) [Field K] :
    Ring.jacobson (PowerSeries K) = Ideal.span {(PowerSeries.X : PowerSeries K)} :=
  (IsLocalRing.ringJacobson_eq_maximalIdeal (PowerSeries K)).trans
    PowerSeries.maximalIdeal_eq_span_X

/-- Over a field `K`, the `n`-th power of `Ring.jacobson K⟦X⟧` is generated by `X ^ n`. -/
theorem Ring.jacobson_powerSeries_pow (K : Type*) [Field K] (n : ℕ) :
    Ring.jacobson (PowerSeries K) ^ n = Ideal.span {(PowerSeries.X ^ n : PowerSeries K)} := by
  rw [Ring.jacobson_powerSeries, Ideal.span_singleton_pow]

/-- For a field `K` and `n : ℕ`, `K⟦X⟧ ⧸ Ring.jacobson K⟦X⟧ ^ n` is `K`-linearly isomorphic to
`Fin n → K`. -/
noncomputable def PowerSeries.quotientJacobsonPowLinearEquiv (K : Type*) [Field K] (n : ℕ) :
    (PowerSeries K ⧸ Ring.jacobson (PowerSeries K) ^ n) ≃ₗ[K] (Fin n → K) := by
  let f : PowerSeries K →ₗ[K] (Fin n → K) :=
    { toFun := fun φ i ↦ PowerSeries.coeff i.1 φ
      map_add' := fun φ ψ ↦ by ext i; simp
      map_smul' := fun c φ ↦ by ext i; simp }
  have hsurj : Function.Surjective f := fun v ↦
    ⟨PowerSeries.mk fun m ↦ if h : m < n then v ⟨m, h⟩ else 0, by
      ext i
      simp [f, i.2]⟩
  have hker : LinearMap.ker f = (Ring.jacobson (PowerSeries K) ^ n).restrictScalars K := by
    ext φ
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, Ring.jacobson_powerSeries_pow,
      Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    refine ⟨fun h m hm ↦ ?_, fun h ↦ by ext i; exact h i.1 i.2⟩
    simpa [f] using congr_fun h ⟨m, hm⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)

@[simp]
theorem PowerSeries.quotientJacobsonPowLinearEquiv_mk (K : Type*) [Field K] (n : ℕ)
    (φ : PowerSeries K) (i : Fin n) :
    PowerSeries.quotientJacobsonPowLinearEquiv K n (Ideal.Quotient.mk _ φ) i =
      PowerSeries.coeff i.1 φ := by
  unfold PowerSeries.quotientJacobsonPowLinearEquiv
  rfl

@[simp]
theorem PowerSeries.quotientJacobsonPowLinearEquiv_symm_apply (K : Type*) [Field K] (n : ℕ)
    (v : Fin n → K) :
    (PowerSeries.quotientJacobsonPowLinearEquiv K n).symm v =
      Ideal.Quotient.mk (Ring.jacobson (PowerSeries K) ^ n)
        (PowerSeries.mk fun m ↦ if h : m < n then v ⟨m, h⟩ else 0) := by
  apply (PowerSeries.quotientJacobsonPowLinearEquiv K n).injective
  ext i
  simp [i.2]

/-- Over a field `K`, `Module.finrank K (K⟦X⟧ ⧸ Ring.jacobson K⟦X⟧ ^ n) = n`. -/
theorem Algebra.finrank_quotient_jacobson_pow_powerSeries (K : Type*) [Field K] (n : ℕ) :
    Module.finrank K (PowerSeries K ⧸ Ring.jacobson (PowerSeries K) ^ n) = n := by
  rw [(PowerSeries.quotientJacobsonPowLinearEquiv K n).finrank_eq, Module.finrank_fin_fun]

/-- Over any field `K`, the formal power series algebra `K⟦X⟧` has `J`-dimension `1`. -/
theorem Algebra.jdim_powerSeries (K : Type*) [Field K] : Algebra.jdim K (PowerSeries K) = 1 := by
  have hfin : ∀ n : ℕ, FiniteDimensional K (PowerSeries K ⧸ Ring.jacobson (PowerSeries K) ^ n) :=
    fun n ↦ (PowerSeries.quotientJacobsonPowLinearEquiv K n).symm.finiteDimensional
  exact Algebra.jdim_eq_one_of_linear_growth hfin
    (fun n _ ↦ by rw [Algebra.finrank_quotient_jacobson_pow_powerSeries])
    (c := 1) fun n _ ↦ by
      rw [Algebra.finrank_quotient_jacobson_pow_powerSeries, one_mul]

/-- Every formal power series over a field `K` agrees with a scalar modulo `Ring.jacobson K⟦X⟧`,
witnessing the codimension-one Jacobson hypothesis. -/
theorem PowerSeries.codim_one_jacobson (K : Type*) [Field K] (φ : PowerSeries K) :
    ∃ c : K, φ - algebraMap K (PowerSeries K) c ∈ Ring.jacobson (PowerSeries K) := by
  refine ⟨PowerSeries.constantCoeff φ, ?_⟩
  rw [Ring.jacobson_powerSeries, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  simp

/-- Non-vacuity witness for `Ring.jacobson_center_eq_comap` and
`Ring.isLocalRing_center_of_jacobson_codim_one` on `PowerSeries K`. -/
theorem PowerSeries.center_local_witness (K : Type*) [Field K] :
    Ring.jacobson (Subalgebra.center K (PowerSeries K)) =
        (Ring.jacobson (PowerSeries K)).comap
          (Subalgebra.center K (PowerSeries K)).val.toRingHom ∧
      IsLocalRing (Subalgebra.center K (PowerSeries K)) :=
  ⟨Ring.jacobson_center_eq_comap (PowerSeries.codim_one_jacobson K),
    Ring.isLocalRing_center_of_jacobson_codim_one (PowerSeries.codim_one_jacobson K)⟩

/-- For a field `K` and `m : ℕ`, `K[X] ⧸ Ideal.span {X ^ m}` is `K`-linearly isomorphic to
`Fin m → K`. -/
noncomputable def Polynomial.quotientSpanXPowLinearEquiv (K : Type*) [Field K] (m : ℕ) :
    (Polynomial K ⧸ Ideal.span {(Polynomial.X ^ m : Polynomial K)}) ≃ₗ[K] (Fin m → K) := by
  let f : Polynomial K →ₗ[K] (Fin m → K) :=
    { toFun := fun p i ↦ p.coeff i.1
      map_add' := fun p q ↦ by ext i; simp
      map_smul' := fun c p ↦ by ext i; simp }
  have hsurj : Function.Surjective f := fun v ↦
    ⟨∑ j : Fin m, Polynomial.C (v j) * Polynomial.X ^ (j : ℕ), by
      ext i
      change (Polynomial.lcoeff K i.1)
          (∑ j : Fin m, Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)) = v i
      rw [map_sum]
      simp [Polynomial.lcoeff_apply, Fin.val_inj]⟩
  have hker : LinearMap.ker f =
      (Ideal.span {(Polynomial.X ^ m : Polynomial K)}).restrictScalars K := by
    ext p
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, Ideal.mem_span_singleton,
      Polynomial.X_pow_dvd_iff]
    refine ⟨fun h d hd ↦ ?_, fun h ↦ by ext i; exact h i.1 i.2⟩
    simpa [f] using congr_fun h ⟨d, hd⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)

@[simp]
theorem Polynomial.quotientSpanXPowLinearEquiv_mk (K : Type*) [Field K] (m : ℕ)
    (p : Polynomial K) (i : Fin m) :
    Polynomial.quotientSpanXPowLinearEquiv K m (Ideal.Quotient.mk _ p) i = p.coeff i.1 := by
  unfold Polynomial.quotientSpanXPowLinearEquiv
  rfl

@[simp]
theorem Polynomial.quotientSpanXPowLinearEquiv_symm_apply (K : Type*) [Field K] (m : ℕ)
    (v : Fin m → K) :
    (Polynomial.quotientSpanXPowLinearEquiv K m).symm v =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ m : Polynomial K)})
        (∑ j : Fin m, Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)) := by
  apply (Polynomial.quotientSpanXPowLinearEquiv K m).injective
  ext i
  rw [LinearEquiv.apply_symm_apply, Polynomial.quotientSpanXPowLinearEquiv_mk]
  symm
  change (Polynomial.lcoeff K i.1)
      (∑ j : Fin m, Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)) = v i
  rw [map_sum]
  simp [Polynomial.lcoeff_apply, Fin.val_inj]

/-- Over any field `K`, the finite-dimensional truncated polynomial algebra `K[X] ⧸ (X ^ 3)`
has `J`-dimension `0`. -/
theorem Algebra.jdim_quotient_span_X_pow_three (K : Type*) [Field K] :
    Algebra.jdim K (Polynomial K ⧸ Ideal.span {(Polynomial.X ^ 3 : Polynomial K)}) = 0 := by
  have : FiniteDimensional K (Polynomial K ⧸ Ideal.span {(Polynomial.X ^ 3 : Polynomial K)}) :=
    (Polynomial.quotientSpanXPowLinearEquiv K 3).symm.finiteDimensional
  exact Algebra.jdim_eq_zero_of_finiteDimensional

/-- Over any field `K`, the truncated polynomial algebra `K[X] ⧸ (X ^ 3)` has nontrivial
Jacobson radical (witnessed by the nonzero nilpotent residue class of `X`). -/
theorem Ring.jacobson_quotient_span_X_pow_three_ne_bot (K : Type*) [Field K] :
    Ring.jacobson (Polynomial K ⧸ Ideal.span {(Polynomial.X ^ 3 : Polynomial K)}) ≠ ⊥ := by
  let x : Polynomial K ⧸ Ideal.span {(Polynomial.X ^ 3 : Polynomial K)} :=
    Ideal.Quotient.mk _ Polynomial.X
  have hx0 : x ≠ 0 := by
    intro h0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at h0
    have h1 := h0 1 (by decide)
    simp at h1
  have hxjac : x ∈
      Ring.jacobson (Polynomial K ⧸ Ideal.span {(Polynomial.X ^ 3 : Polynomial K)}) := by
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    intro y
    have hx3 : x ^ 3 = 0 := by
      change Ideal.Quotient.mk _ Polynomial.X ^ 3 = 0
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    refine isUnit_iff_exists_inv.mpr ⟨1 - y * x + (y * x) ^ 2, ?_⟩
    ring_nf
    rw [hx3, mul_zero, add_zero]
  intro hbot
  rw [hbot, Ideal.mem_bot] at hxjac
  exact hx0 hxjac

/-- Over any field `K`, the polynomial ring `K[X]` has trivial Jacobson radical `⊥`. -/
theorem Ring.jacobson_polynomial (K : Type*) [Field K] :
    Ring.jacobson (Polynomial K) = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  rw [Ideal.mem_bot]
  by_contra hp0
  have hu : IsUnit (1 + Polynomial.X * p) :=
    (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hp) Polynomial.X
  have hdeg0 : (1 + Polynomial.X * p).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit hu
  have hmul : (Polynomial.X * p).natDegree = p.natDegree + 1 :=
    Polynomial.natDegree_X_mul hp0
  have hlt : (1 : Polynomial K).natDegree < (Polynomial.X * p).natDegree := by
    rw [Polynomial.natDegree_one, hmul]
    exact Nat.succ_pos _
  have hdeg : (1 + Polynomial.X * p).natDegree = p.natDegree + 1 := by
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, hmul]
  omega

/-- Over any field `K`, the polynomial algebra `K[X]` has `J`-dimension `⊤`. -/
theorem Algebra.jdim_polynomial (K : Type*) [Field K] :
    Algebra.jdim K (Polynomial K) = ⊤ := by
  rw [Algebra.jdim_eq_top_iff]
  rintro ⟨hfin, -⟩
  have hfin1 : FiniteDimensional K (Polynomial K ⧸ Ring.jacobson (Polynomial K) ^ 1) := hfin 1
  have hbot1 : Ring.jacobson (Polynomial K) ^ 1 = ⊥ := by
    rw [Submodule.pow_one, Ring.jacobson_polynomial]
  have hinj : Function.Injective
      (Ideal.Quotient.mkₐ K (Ring.jacobson (Polynomial K) ^ 1)).toLinearMap := by
    rw [← LinearMap.ker_eq_bot]
    ext p
    simp [Ideal.Quotient.eq_zero_iff_mem, hbot1]
  have e := LinearEquiv.ofBijective
    (Ideal.Quotient.mkₐ K (Ring.jacobson (Polynomial K) ^ 1)).toLinearMap
    ⟨hinj, Ideal.Quotient.mk_surjective⟩
  have hfinP : FiniteDimensional K (Polynomial K) := e.symm.finiteDimensional
  let N : ℕ := Module.finrank K (Polynomial K) + 1
  let g : Polynomial K →ₗ[K] (Fin N → K) :=
    { toFun := fun p i ↦ p.coeff i.1
      map_add' := fun p q ↦ by ext i; simp
      map_smul' := fun c p ↦ by ext i; simp }
  have hsurj : Function.Surjective g := fun v ↦
    ⟨∑ j : Fin N, Polynomial.C (v j) * Polynomial.X ^ (j : ℕ), by
      ext i
      change (Polynomial.lcoeff K i.1)
          (∑ j : Fin N, Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)) = v i
      rw [map_sum]
      simp [Polynomial.lcoeff_apply, Fin.val_inj]⟩
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_fin_fun] at hle
  omega

end Witnesses
