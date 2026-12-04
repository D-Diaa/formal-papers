/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Discriminant

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Galois.Basic
import PaperLib.Algebra.QuadraticAlgebra.Galois
import PaperLib.Algebra.QuadraticAlgebra.NormForm

/-!
# Additive and Multiplicative Hilbert's Theorem 90 and Cayley Parameterization

This module develops additive and multiplicative Hilbert's Theorem 90 and the characteristic-free
Cayley rational parameterization of the norm-one conic for `QuadraticAlgebra R a b`. All results
are proved unconditionally under standard Lean axioms.

1. **Additive Hilbert's Theorem 90**: over any commutative ring `R`, every coboundary `w - star w`
   has trace `0`, and when `discr a b` is regular two elements have the same coboundary iff they
   differ by a scalar. When `discr a b` is a unit in `R`, `trace z = 0 ↔ ∃ w, z = w - star w` with
   explicit witness `w = (discr a b)⁻¹ * (2 * a * z.im - b * z.re) • ω`,
   `ker trace = range (id - starAlgEquiv)`, and `trace` is surjective; likewise
   `trace z = 0 ↔ ∃ w, z = w - star w` holds whenever `Invertible (2 : R)` (even when
   `discr a b = 0`).
2. **Split-ring and field multiplicative Hilbert's Theorem 90**: given any splitting
   `e : QuadraticAlgebra R a b ≃ₐ[R] R × R` over an arbitrary commutative ring `R`,
   `norm z = 1 ↔ ∃ u : (QuadraticAlgebra R a b)ˣ, z * star u = u`. Over a quadratic field
   `QuadraticAlgebra K a b` (in arbitrary characteristic), `norm u = 1 ↔ ∃ v ≠ 0, u = v / star v`
   (equivalently `u ∈ unitary`), and when `discr a b ≠ 0` the witness `v` is unique up to nonzero
   scalars in `K`.
3. **Characteristic-free Cayley parameterization**: over a separable quadratic field
   `QuadraticAlgebra K a b` (`discr a b ≠ 0`),
   `PaperLib.QuadraticAlgebra.cayleyParam t = (algebraMap K _ t + ω) / star (algebraMap K _ t + ω)`
   gives an explicit bijection `PaperLib.QuadraticAlgebra.unitaryNeOneEquivBase` between
   `{z // norm z = 1 ∧ z ≠ 1}` and `K` with inverse `z ↦ ((ω - z * star ω) / (z - 1)).re`, valid
   in all characteristics including characteristic `2`.

## Main definitions

* `PaperLib.QuadraticAlgebra.cayleyParam`: characteristic-free Cayley rational parameterization of
  the norm-one locus of `QuadraticAlgebra K a b`.
* `PaperLib.QuadraticAlgebra.unitaryNeOneEquivBase`: explicit equivalence between
  `{z : QuadraticAlgebra K a b // norm z = 1 ∧ z ≠ 1}` and `K` over a separable quadratic field.

## Main results

* `PaperLib.QuadraticAlgebra.trace_sub_star`,
  `PaperLib.QuadraticAlgebra.sub_star_eq_sub_star_iff`,
  `PaperLib.QuadraticAlgebra.eq_sub_star_of_trace_eq_zero`,
  `PaperLib.QuadraticAlgebra.trace_eq_zero_iff_exists_sub_star`,
  `PaperLib.QuadraticAlgebra.ker_trace_eq_range_id_sub_star`,
  `PaperLib.QuadraticAlgebra.trace_eq_zero_iff_exists_sub_star_of_invertible_two`,
  `PaperLib.QuadraticAlgebra.trace_surjective_of_isUnit_discr`: additive Hilbert's Theorem 90,
  explicit witnesses, kernel-range identification, and trace surjectivity.
* `PaperLib.QuadraticAlgebra.norm_eq_one_iff_exists_unit_mul_star_eq_of_algEquiv_prod`,
  `PaperLib.QuadraticAlgebra.norm_div_star`,
  `PaperLib.QuadraticAlgebra.norm_eq_one_iff_exists_div_star`,
  `PaperLib.QuadraticAlgebra.mem_unitary_iff_exists_div_star`,
  `PaperLib.QuadraticAlgebra.div_star_eq_div_star_iff`: split-ring and field multiplicative
  Hilbert's Theorem 90 and uniqueness up to base scalars.
* `PaperLib.QuadraticAlgebra.norm_cayleyParam`, `PaperLib.QuadraticAlgebra.cayleyParam_ne_one`,
  `PaperLib.QuadraticAlgebra.cayleyParam_injective`,
  `PaperLib.QuadraticAlgebra.cayleyParam_cayleyInverse`,
  `PaperLib.QuadraticAlgebra.unitaryNeOneEquivBase_cayleyParam`,
  `PaperLib.QuadraticAlgebra.cayleyParam_unitaryNeOneEquivBase`: norm-one property, injectivity,
  and explicit two-sided inversion of the Cayley parameterization.

## References

* M.-A. Knus, *Quadratic and Hermitian Forms over Rings*, Grundlehren der mathematischen
  Wissenschaften 294, Springer-Verlag, Berlin, 1991, doi:10.1007/978-3-642-75401-2.
* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics 67,
  American Mathematical Society, Providence, RI, 2004, doi:10.1090/gsm/067.
* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge Studies in
  Advanced Mathematics 101, Cambridge University Press, Cambridge, 2006,
  doi:10.1017/cbo9780511607219.
* [S. Lang, *Algebra*][serge_lang_algebra], 3rd ed., Graduate Texts in Mathematics 211,
  Springer-Verlag, New York, 2002, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

quadratic algebra, Hilbert's Theorem 90, Cayley parameterization, norm-one torus, Galois theory
-/

public section

namespace PaperLib.QuadraticAlgebra

open _root_.QuadraticAlgebra

/-! ### 1. Additive Hilbert's Theorem 90 -/

section AdditiveHilbert90

variable {R : Type*} [CommRing R] {a b : R}

/-- Every coboundary `w - star w` has trace `0`. -/
theorem trace_sub_star (w : QuadraticAlgebra R a b) : trace (w - star w) = 0 := by
  rw [map_sub, trace_star, sub_self]

/-- When `discr a b` is regular in `R`, two elements have the same `w - star w` coboundary if and
only if they differ by a scalar in `R`. -/
theorem sub_star_eq_sub_star_iff (hΔ : IsRegular (discr a b))
    (w₁ w₂ : QuadraticAlgebra R a b) :
    w₁ - star w₁ = w₂ - star w₂ ↔ ∃ r : R, w₁ = w₂ + algebraMap R _ r := by
  have hstar : w₁ - star w₁ = w₂ - star w₂ ↔ star (w₁ - w₂) = w₁ - w₂ := by
    rw [star_sub]
    constructor <;> intro h <;> linear_combination -h
  rw [hstar, star_eq_self_iff_mem_range hΔ]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, eq_add_of_sub_eq' hr.symm⟩, fun ⟨r, hr⟩ ↦ ⟨r, by simp [hr]⟩⟩

/-- Explicit witness formula for additive Hilbert's Theorem 90: over any commutative ring `R` with
unit discriminant `hu : IsUnit (discr a b)`, every trace-zero element `z : QuadraticAlgebra R a b`
satisfies `z = w - star w` with `w = ((↑hu.unit⁻¹ : R) * (2 * a * z.im - b * z.re)) • ω`. -/
theorem eq_sub_star_of_trace_eq_zero (hu : IsUnit (discr a b)) {z : QuadraticAlgebra R a b}
    (hz : trace z = 0) :
    z = (((hu.unit⁻¹ : Rˣ) : R) * (2 * a * z.im - b * z.re)) • (ω : QuadraticAlgebra R a b) -
      star ((((hu.unit⁻¹ : Rˣ) : R) * (2 * a * z.im - b * z.re)) •
        (ω : QuadraticAlgebra R a b)) := by
  rw [trace_def] at hz
  set dInv : R := ↑hu.unit⁻¹
  have hinv : discr a b * dInv = 1 := hu.mul_val_inv
  have hdiscr : b ^ 2 + 4 * a = discr a b := (discr_def a b).symm
  ext
  · simp only [re_sub, re_star, re_smul, im_smul, re_omega, im_omega, smul_eq_mul, mul_zero,
      mul_one, zero_add, zero_sub]
    linear_combination (2 * a * dInv) * hz - (z.re * dInv) * hdiscr - z.re * hinv
  · simp only [im_sub, im_star, im_smul, im_omega, smul_eq_mul, mul_one, sub_neg_eq_add]
    linear_combination (b * dInv) * hz - (z.im * dInv) * hdiscr - z.im * hinv

/-- **Additive Hilbert's Theorem 90** for quadratic algebras over any commutative ring `R` with
unit discriminant: `trace z = 0` if and only if `z = w - star w` for some
`w : QuadraticAlgebra R a b` (explicitly constructed in `eq_sub_star_of_trace_eq_zero`). -/
theorem trace_eq_zero_iff_exists_sub_star (hu : IsUnit (discr a b))
    (z : QuadraticAlgebra R a b) :
    trace z = 0 ↔ ∃ w : QuadraticAlgebra R a b, z = w - star w :=
  ⟨fun hz ↦ ⟨_, eq_sub_star_of_trace_eq_zero hu hz⟩, fun ⟨w, hw⟩ ↦ hw ▸ trace_sub_star w⟩

/-- Linear-map formulation of additive Hilbert's Theorem 90: when `discr a b` is a unit,
`ker trace` equals `range (id - starAlgEquiv)`. -/
theorem ker_trace_eq_range_id_sub_star (hu : IsUnit (discr a b)) :
    LinearMap.ker (trace : QuadraticAlgebra R a b →ₗ[R] R) =
      LinearMap.range (LinearMap.id -
        (starAlgEquiv : QuadraticAlgebra R a b ≃ₐ[R] _).toLinearMap) := by
  ext z
  simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.sub_apply, LinearMap.id_apply,
    AlgEquiv.toLinearMap_apply, starAlgEquiv_apply, trace_eq_zero_iff_exists_sub_star hu]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, hw.symm⟩, fun ⟨w, hw⟩ ↦ ⟨w, hw.symm⟩⟩

/-- Additive Hilbert's Theorem 90 when `2` is invertible in `R` (without assuming `discr a b` is a
unit): `trace z = 0` if and only if `z = w - star w` for some `w`. -/
theorem trace_eq_zero_iff_exists_sub_star_of_invertible_two [Invertible (2 : R)]
    (z : QuadraticAlgebra R a b) :
    trace z = 0 ↔ ∃ w : QuadraticAlgebra R a b, z = w - star w := by
  refine ⟨fun htr ↦ ?_, fun ⟨w, hw⟩ ↦ hw ▸ trace_sub_star w⟩
  refine ⟨⅟(2 : R) • z, ?_⟩
  have hstar : star z = -z := by
    rw [star_eq, htr, map_zero, zero_sub]
  have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self 2
  ext <;> simp only [re_sub, im_sub, re_star, im_star, re_smul, im_smul, smul_eq_mul]
  · have hre := congrArg re hstar
    simp only [re_star, re_neg] at hre
    linear_combination -z.re * h2 + ⅟(2 : R) * hre
  · linear_combination -z.im * h2

/-- When `discr a b` is a unit in `R`, the trace map `QuadraticAlgebra R a b →ₗ[R] R` is
surjective. -/
theorem trace_surjective_of_isUnit_discr (hu : IsUnit (discr a b)) :
    Function.Surjective (trace : QuadraticAlgebra R a b →ₗ[R] R) := fun r ↦ by
  set dInv : R := ↑hu.unit⁻¹
  refine ⟨⟨dInv * (2 * a * r), dInv * (b * r)⟩, ?_⟩
  rw [trace_def]
  have hinv : discr a b * dInv = 1 := hu.mul_val_inv
  have hdiscr : b ^ 2 + 4 * a = discr a b := (discr_def a b).symm
  linear_combination (r * dInv) * hdiscr + r * hinv

end AdditiveHilbert90

/-! ### 2. Split-ring and field multiplicative Hilbert's Theorem 90 -/

section SplitMultiplicativeHilbert90

variable {R : Type*} [CommRing R] {a b : R}

/-- Split-ring multiplicative Hilbert's Theorem 90 over any commutative ring `R`: given any
splitting `e : QuadraticAlgebra R a b ≃ₐ[R] R × R`, an element `z : QuadraticAlgebra R a b` has
norm `1` if and only if there exists a unit `u : (QuadraticAlgebra R a b)ˣ` such that
`z * star (u : QuadraticAlgebra R a b) = u`. -/
theorem norm_eq_one_iff_exists_unit_mul_star_eq_of_algEquiv_prod
    (e : QuadraticAlgebra R a b ≃ₐ[R] R × R) (z : QuadraticAlgebra R a b) :
    norm z = 1 ↔
      ∃ u : (QuadraticAlgebra R a b)ˣ, z * star (u : QuadraticAlgebra R a b) = u := by
  constructor
  · intro hz
    have h1 : (e z).1 * (e z).2 = 1 := by
      rw [← norm_eq_fst_mul_snd_of_algEquiv_prod e z, hz]
    have h2 : (e z).2 * (e z).1 = 1 := by
      rw [mul_comm, h1]
    let uProd : (R × R)ˣ :=
      { val := ((e z).1, 1)
        inv := ((e z).2, 1)
        val_inv := Prod.ext h1 (mul_one 1)
        inv_val := Prod.ext h2 (mul_one 1) }
    let u : (QuadraticAlgebra R a b)ˣ := Units.map e.symm.toMonoidHom uProd
    refine ⟨u, ?_⟩
    apply e.injective
    rw [map_mul, algEquiv_prod_star e (u : QuadraticAlgebra R a b)]
    have hu : e (u : QuadraticAlgebra R a b) = ((e z).1, 1) := by
      change e (e.symm ((e z).1, 1)) = ((e z).1, 1)
      exact e.apply_symm_apply _
    rw [hu]
    ext
    · simp
    · simpa using h2
  · rintro ⟨u, hu⟩
    have hnm : norm z * norm (u : QuadraticAlgebra R a b) =
        1 * norm (u : QuadraticAlgebra R a b) := by
      rw [one_mul, ← norm_star (u : QuadraticAlgebra R a b), ← map_mul, hu, norm_star]
    exact (isUnit_iff_norm_isUnit.mp u.isUnit).mul_right_cancel hnm

end SplitMultiplicativeHilbert90

section FieldMultiplicativeHilbert90

variable {K : Type*} [Field K] {a b : K}

private theorem star_ne_zero_of_ne_zero {w : QuadraticAlgebra K a b} (hw : w ≠ 0) :
    star w ≠ 0 := fun h ↦ hw (by simpa using congrArg star h)

private theorem algebraMap_add_omega_ne_zero (t : K) :
    (algebraMap K (QuadraticAlgebra K a b) t + ω) ≠ 0 := by
  intro h
  have him := congrArg im h
  simp at him

private theorem star_algebraMap_add_omega_ne_zero (t : K) :
    star (algebraMap K (QuadraticAlgebra K a b) t + ω) ≠ 0 :=
  star_ne_zero_of_ne_zero (algebraMap_add_omega_ne_zero t)

variable [Fact (∀ r : K, r ^ 2 ≠ a + b * r)]

/-- For any nonzero element `v` in a quadratic field `QuadraticAlgebra K a b`, the quotient
`v / star v` has norm `1`. -/
theorem norm_div_star {v : QuadraticAlgebra K a b} (hv : v ≠ 0) :
    norm (v / star v) = 1 := by
  have hsv : star v ≠ 0 := star_ne_zero_of_ne_zero hv
  have hnv : norm v ≠ 0 := mt norm_eq_zero_iff_eq_zero.mp hv
  have hmul : norm (v / star v) * norm v = 1 * norm v := by
    rw [one_mul]
    conv_lhs => rw [← norm_star v]
    rw [← map_mul, div_mul_cancel₀ v hsv]
  exact mul_right_cancel₀ hnv hmul

/-- **Multiplicative Hilbert's Theorem 90** for quadratic field extensions
`QuadraticAlgebra K a b` (in arbitrary characteristic): `norm u = 1` if and only if
`u = v / star v` for some nonzero `v`. -/
theorem norm_eq_one_iff_exists_div_star (u : QuadraticAlgebra K a b) :
    norm u = 1 ↔ ∃ v : QuadraticAlgebra K a b, v ≠ 0 ∧ u = v / star v := by
  refine ⟨fun hu ↦ ?_, fun ⟨v, hv, h⟩ ↦ h ▸ norm_div_star hv⟩
  obtain ⟨v, hv, huv⟩ := exists_div_star_eq_of_norm_eq_one hu
  exact ⟨v, hv, huv.symm⟩

/-- Unitary formulation of multiplicative Hilbert's Theorem 90 for quadratic fields:
`z ∈ unitary (QuadraticAlgebra K a b)` if and only if `z = w / star w` for some nonzero `w`. -/
theorem mem_unitary_iff_exists_div_star (z : QuadraticAlgebra K a b) :
    z ∈ unitary (QuadraticAlgebra K a b) ↔
      ∃ w : QuadraticAlgebra K a b, w ≠ 0 ∧ z = w / star w := by
  rw [← norm_eq_one_iff_mem_unitary, norm_eq_one_iff_exists_div_star]

/-- Uniqueness up to nonzero base scalars in multiplicative Hilbert's Theorem 90: when
`discr a b ≠ 0`, nonzero elements `v₁, v₂` satisfy `v₁ / star v₁ = v₂ / star v₂` if and only if
`v₁ = c • v₂` for some nonzero `c : K`. -/
theorem div_star_eq_div_star_iff (hΔ : discr a b ≠ 0) {v₁ v₂ : QuadraticAlgebra K a b}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    v₁ / star v₁ = v₂ / star v₂ ↔ ∃ c : K, c ≠ 0 ∧ v₁ = c • v₂ := by
  have hsv₁ : star v₁ ≠ 0 := star_ne_zero_of_ne_zero hv₁
  have hsv₂ : star v₂ ≠ 0 := star_ne_zero_of_ne_zero hv₂
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hfix : star (v₁ / v₂) = v₁ / v₂ := by
      have hmul : v₁ * star v₂ = v₂ * star v₁ := by
        simpa [div_eq_div_iff hsv₁ hsv₂] using h
      have hstar_div : star (v₁ / v₂) = star v₁ / star v₂ := by
        rw [eq_div_iff hsv₂, ← star_mul, mul_comm v₂, div_mul_cancel₀ v₁ hv₂]
      rw [hstar_div, div_eq_div_iff hsv₂ hv₂]
      linear_combination -hmul
    obtain ⟨c, hc⟩ := (star_eq_self_iff_mem_range (IsRegular.of_ne_zero hΔ) (v₁ / v₂)).mp hfix
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact (div_ne_zero hv₁ hv₂) hc.symm
    refine ⟨c, hc0, ?_⟩
    rw [Algebra.smul_def, hc, div_mul_cancel₀ v₁ hv₂]
  · rintro ⟨c, hc0, rfl⟩
    have hc_alg : algebraMap K (QuadraticAlgebra K a b) c ≠ 0 := fun h ↦
      hc0 (algebraMap_injective (R := K) (a := a) (b := b) (by simpa using h))
    rw [Algebra.smul_def, star_mul,
      (star_eq_self_iff_mem_range (IsRegular.of_ne_zero hΔ) _).mpr ⟨c, rfl⟩,
      mul_comm (star v₂), mul_div_mul_left _ _ hc_alg]

end FieldMultiplicativeHilbert90

/-! ### 3. Characteristic-free Cayley parameterization of the norm-one conic -/

section Cayley

variable {K : Type*} [Field K] {a b : K}

/-- The characteristic-free Cayley rational parameterization
`t ↦ (algebraMap K _ t + ω) / star (algebraMap K _ t + ω)` of the norm-one conic of
`QuadraticAlgebra K a b` over a field `K`. Whenever `QuadraticAlgebra K a b` is a field (via
`[Fact (∀ r : K, r ^ 2 ≠ a + b * r)]`), the denominator `star (algebraMap K _ t + ω)` is nonzero
for every `t : K`, avoiding Mathlib's totalized zero inverse. -/
def cayleyParam (t : K) : QuadraticAlgebra K a b :=
  (algebraMap K (QuadraticAlgebra K a b) t + ω) /
    star (algebraMap K (QuadraticAlgebra K a b) t + ω)

/-- Definitional formula for `PaperLib.QuadraticAlgebra.cayleyParam`. -/
theorem cayleyParam_def (t : K) :
    cayleyParam (a := a) (b := b) t =
      (algebraMap K (QuadraticAlgebra K a b) t + ω) /
        star (algebraMap K (QuadraticAlgebra K a b) t + ω) := by
  rfl

variable [Fact (∀ r : K, r ^ 2 ≠ a + b * r)]

/-- Every value of `PaperLib.QuadraticAlgebra.cayleyParam` has norm `1`. -/
@[simp, grind =]
theorem norm_cayleyParam (t : K) :
    norm (cayleyParam (a := a) (b := b) t) = 1 :=
  norm_div_star (algebraMap_add_omega_ne_zero t)

/-- When `discr a b ≠ 0`, `cayleyParam t` never equals `1`. -/
theorem cayleyParam_ne_one (hd : discr a b ≠ 0) (t : K) :
    cayleyParam (a := a) (b := b) t ≠ 1 := by
  intro h
  rw [cayleyParam_def, div_eq_one_iff_eq (star_algebraMap_add_omega_ne_zero t)] at h
  have him := (star_eq_self_iff_im_eq_zero (IsRegular.of_ne_zero hd) _).mp h.symm
  simp at him

/-- When `discr a b ≠ 0`, `PaperLib.QuadraticAlgebra.cayleyParam` is injective. -/
theorem cayleyParam_injective (hd : discr a b ≠ 0) :
    Function.Injective (cayleyParam (a := a) (b := b)) := by
  intro s t hst
  rw [cayleyParam_def, cayleyParam_def,
    div_eq_div_iff (star_algebraMap_add_omega_ne_zero s) (star_algebraMap_add_omega_ne_zero t)]
    at hst
  have hre := congrArg re hst
  have him := congrArg im hst
  simp only [re_mul, im_mul, re_add, im_add, algebraMap_re, algebraMap_im, re_omega, im_omega,
    re_star, im_star, add_zero, zero_add, mul_one, mul_neg] at hre him
  have hb : b * (s - t) = 0 := by linear_combination hre
  have h2 : 2 * (s - t) = 0 := by linear_combination -him
  have hds : discr a b * (s - t) = 0 := by
    rw [discr_def]
    linear_combination b * hb + 2 * a * h2
  exact sub_eq_zero.mp (mul_left_cancel₀ hd (by simpa using hds))

/-- The Cayley parameterization recovers every norm-one element `z ≠ 1` in a separable quadratic
field from the explicit base-field coordinate `((ω - z * star ω) / (z - 1)).re`. -/
theorem cayleyParam_cayleyInverse (hd : discr a b ≠ 0) {z : QuadraticAlgebra K a b}
    (hz : norm z = 1) (hz1 : z ≠ 1) :
    cayleyParam (a := a) (b := b)
      (((ω : QuadraticAlgebra K a b) - z * star ω) / (z - 1)).re = z := by
  set u : QuadraticAlgebra K a b := ((ω : QuadraticAlgebra K a b) - z * star ω) / (z - 1)
  have hzmul : z * star z = 1 := by rw [← algebraMap_norm_eq_mul_star, hz, map_one]
  have hz0 : z ≠ 0 := left_ne_zero_of_mul_eq_one hzmul
  have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hssub : star z - 1 ≠ 0 := fun h ↦ hsub <| by simpa using congrArg star h
  have hu_star : star u = u := by
    have hstar_div :
        star (((ω : QuadraticAlgebra K a b) - z * star ω) / (z - 1)) =
          (star (ω : QuadraticAlgebra K a b) - star z * ω) / (star z - 1) := by
      simp [mul_comm]
    rw [show u = ((ω : QuadraticAlgebra K a b) - z * star ω) / (z - 1) from rfl, hstar_div,
      div_eq_div_iff hssub hsub]
    apply mul_left_cancel₀ hz0
    calc
      z * ((star (ω : QuadraticAlgebra K a b) - star z * ω) * (z - 1))
          = (z * star ω - (z * star z) * ω) * (z - 1) := by ring
      _ = (z * star ω - ω) * (z - 1) := by rw [hzmul, one_mul]
      _ = (ω - z * star ω) * (1 - z) := by ring
      _ = (ω - z * star ω) * (z * star z - z) := by rw [hzmul]
      _ = z * (((ω : QuadraticAlgebra K a b) - z * star ω) * (star z - 1)) := by ring
  have hu_im : u.im = 0 :=
    (star_eq_self_iff_im_eq_zero (IsRegular.of_ne_zero hd) u).mp hu_star
  have hu_alg : algebraMap K (QuadraticAlgebra K a b) u.re = u := by
    ext <;> simp [hu_im]
  have hu_mul : u * (z - 1) = ω - z * star ω := div_mul_cancel₀ _ hsub
  have hnum : (u + ω) * (z - 1) = z * (ω - star ω) := by linear_combination hu_mul
  have hden : (u + star ω) * (z - 1) = ω - star ω := by linear_combination hu_mul
  have hden0 : star (algebraMap K (QuadraticAlgebra K a b) u.re + ω) ≠ 0 :=
    star_algebraMap_add_omega_ne_zero u.re
  rw [cayleyParam_def, hu_alg, div_eq_iff (by rwa [← hu_alg]), star_add, hu_star]
  apply mul_right_cancel₀ hsub
  calc
    (u + ω) * (z - 1) = z * (ω - star ω) := hnum
    _ = z * ((u + star ω) * (z - 1)) := by rw [hden]
    _ = z * (u + star ω) * (z - 1) := by ring

/-- Characteristic-free explicit bijection between norm-one elements distinct from `1` in a
separable quadratic field `QuadraticAlgebra K a b` (`discr a b ≠ 0`) and the base field `K`,
sending `z` to `((ω - z * star ω) / (z - 1)).re` with inverse
`PaperLib.QuadraticAlgebra.cayleyParam`. -/
def unitaryNeOneEquivBase (hd : discr a b ≠ 0) :
    {z : QuadraticAlgebra K a b // norm z = 1 ∧ z ≠ 1} ≃ K where
  toFun z := (((ω : QuadraticAlgebra K a b) - z.1 * star ω) / (z.1 - 1)).re
  invFun t := ⟨cayleyParam t, norm_cayleyParam t, cayleyParam_ne_one hd t⟩
  left_inv z := Subtype.ext (cayleyParam_cayleyInverse hd z.2.1 z.2.2)
  right_inv t := cayleyParam_injective hd <|
    cayleyParam_cayleyInverse hd (norm_cayleyParam t) (cayleyParam_ne_one hd t)

/-- Definitional formula for `PaperLib.QuadraticAlgebra.unitaryNeOneEquivBase`. -/
theorem unitaryNeOneEquivBase_def (hd : discr a b ≠ 0)
    (z : {z : QuadraticAlgebra K a b // norm z = 1 ∧ z ≠ 1}) :
    unitaryNeOneEquivBase hd z =
      (((ω : QuadraticAlgebra K a b) - z.1 * star ω) / (z.1 - 1)).re := by
  rfl

/-- Explicit forward evaluation of `PaperLib.QuadraticAlgebra.unitaryNeOneEquivBase`. -/
@[grind =]
theorem unitaryNeOneEquivBase_apply (hd : discr a b ≠ 0)
    (z : {z : QuadraticAlgebra K a b // norm z = 1 ∧ z ≠ 1}) :
    unitaryNeOneEquivBase hd z =
      (((ω : QuadraticAlgebra K a b) - z.1 * star ω) / (z.1 - 1)).re := by
  rfl

/-- Definitional formula for the inverse of `PaperLib.QuadraticAlgebra.unitaryNeOneEquivBase`. -/
theorem unitaryNeOneEquivBase_symm_def (hd : discr a b ≠ 0) (t : K) :
    ((unitaryNeOneEquivBase (a := a) (b := b) hd).symm t : QuadraticAlgebra K a b) =
      cayleyParam t := by
  rfl

/-- Coercion of `(unitaryNeOneEquivBase hd).symm t` equals `cayleyParam t`. -/
@[simp, grind =]
theorem coe_unitaryNeOneEquivBase_symm (hd : discr a b ≠ 0) (t : K) :
    ((unitaryNeOneEquivBase (a := a) (b := b) hd).symm t : QuadraticAlgebra K a b) =
      cayleyParam t := by
  rfl

/-- `unitaryNeOneEquivBase` is a left inverse to `cayleyParam`. -/
@[simp, grind =]
theorem unitaryNeOneEquivBase_cayleyParam (hd : discr a b ≠ 0) (t : K) :
    unitaryNeOneEquivBase hd ⟨cayleyParam t, norm_cayleyParam t, cayleyParam_ne_one hd t⟩ = t :=
  (unitaryNeOneEquivBase hd).apply_symm_apply t

/-- `cayleyParam` is a left inverse to `unitaryNeOneEquivBase`. -/
@[simp, grind =]
theorem cayleyParam_unitaryNeOneEquivBase (hd : discr a b ≠ 0)
    (z : {z : QuadraticAlgebra K a b // norm z = 1 ∧ z ≠ 1}) :
    cayleyParam (unitaryNeOneEquivBase hd z) = z.1 :=
  congrArg Subtype.val ((unitaryNeOneEquivBase hd).symm_apply_apply z)

end Cayley

/-! ### 4. Concrete witnesses over `ℚ` and `ZMod 2` -/

section Examples

-- Concrete characteristic-zero witness over `ℚ`: `-1` is not a square in `ℚ`, and the resulting
-- Galois extension `QuadraticAlgebra ℚ (-1) 0` (`ℚ(i)`) has automorphism group of order `2`, fixes
-- `algebraMap ℚ _ 3` while moving `ω`, satisfies additive Hilbert 90 at `ω`, multiplicative
-- Hilbert 90 and Cayley parameterization at `⟨3 / 5, 4 / 5⟩`, while the split algebra
-- `QuadraticAlgebra ℚ 1 0` is not a field yet still has automorphism group of cardinality `2`.
private theorem galois_hilbert90_rat_witness :
    ¬ IsSquare (-1 : ℚ) ∧
      ∀ [Fact (¬ IsSquare (-1 : ℚ))],
        IsGalois ℚ (QuadraticAlgebra ℚ (-1) 0) ∧
        Nat.card (QuadraticAlgebra ℚ (-1) 0 ≃ₐ[ℚ] QuadraticAlgebra ℚ (-1) 0) = 2 ∧
        star (algebraMap ℚ (QuadraticAlgebra ℚ (-1) 0) 3) = algebraMap ℚ _ 3 ∧
        star (ω : QuadraticAlgebra ℚ (-1) 0) ≠ ω ∧
        (∃ w : QuadraticAlgebra ℚ (-1) 0, ω = w - star w) ∧
        (∃ v : QuadraticAlgebra ℚ (-1) 0, v ≠ 0 ∧
          (⟨3 / 5, 4 / 5⟩ : QuadraticAlgebra ℚ (-1) 0) = v / star v) ∧
        (∃ t : ℚ, cayleyParam (a := (-1 : ℚ)) (b := 0) t = ⟨3 / 5, 4 / 5⟩) ∧
        ¬ IsField (QuadraticAlgebra ℚ 1 0) ∧
        Nat.card (QuadraticAlgebra ℚ 1 0 ≃ₐ[ℚ] QuadraticAlgebra ℚ 1 0) = 2 := by
  refine ⟨fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r], ?_⟩
  intro _
  have hΔ : discr (-1 : ℚ) 0 ≠ 0 := by norm_num [discr_def]
  have hΔ1 : discr (1 : ℚ) 0 ≠ 0 := by norm_num [discr_def]
  have hnm : norm (⟨3 / 5, 4 / 5⟩ : QuadraticAlgebra ℚ (-1) 0) = 1 := by norm_num [norm_def]
  have hne1 : (⟨3 / 5, 4 / 5⟩ : QuadraticAlgebra ℚ (-1) 0) ≠ 1 := fun h ↦ by
    have := congrArg im h; norm_num at this
  refine ⟨isGalois_of_discr_ne_zero hΔ, natCard_aut_eq_two hΔ, ?_, ?_, ?_, ?_, ?_, ?_,
    natCard_aut_eq_two hΔ1⟩
  · exact (star_eq_self_iff_mem_range (IsRegular.of_ne_zero hΔ) _).mpr ⟨3, rfl⟩
  · intro h
    have h0 : (ω : QuadraticAlgebra ℚ (-1) 0).im = 0 :=
      (star_eq_self_iff_im_eq_zero (IsRegular.of_ne_zero hΔ) ω).mp h
    simp at h0
  · exact (trace_eq_zero_iff_exists_sub_star hΔ.isUnit (ω : QuadraticAlgebra ℚ (-1) 0)).mp (by simp)
  · exact (norm_eq_one_iff_exists_div_star ⟨3 / 5, 4 / 5⟩).mp hnm
  · exact ⟨_, cayleyParam_cayleyInverse hΔ hnm hne1⟩
  · rw [isField_iff_not_isSquare]
    exact not_not.mpr ⟨1, by norm_num⟩

-- Concrete characteristic-two Hilbert 90 and Cayley witness over `ZMod 2`: in the Artin–Schreier
-- field `QuadraticAlgebra (ZMod 2) 1 1 ≅ 𝔽₄`, `ω` has norm `1`, is distinct from `1`, admits a
-- multiplicative Hilbert 90 representation `ω = v / star v`, and lies in the image of
-- `cayleyParam`.
private theorem hilbert90_cayley_zmod2_witness :
    (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) ∧
      ∀ [Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r)],
        (∃ v : QuadraticAlgebra (ZMod 2) 1 1, v ≠ 0 ∧ ω = v / star v) ∧
        (∃ t : ZMod 2, cayleyParam (a := (1 : ZMod 2)) (b := 1) t = ω) := by
  refine ⟨by decide, ?_⟩
  intro _
  have hΔ : discr (1 : ZMod 2) 1 ≠ 0 := by rw [discr_def]; decide
  have hnm : norm (ω : QuadraticAlgebra (ZMod 2) 1 1) = 1 := by rw [norm_def]; decide
  have hne1 : (ω : QuadraticAlgebra (ZMod 2) 1 1) ≠ 1 := fun h ↦ by
    have := congrArg im h; simp at this
  exact ⟨(norm_eq_one_iff_exists_div_star (ω : QuadraticAlgebra (ZMod 2) 1 1)).mp hnm,
    ⟨_, cayleyParam_cayleyInverse hΔ hnm hne1⟩⟩

end Examples

end PaperLib.QuadraticAlgebra
