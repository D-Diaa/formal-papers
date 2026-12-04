/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Monotone.UnimodalSequence
public import PaperLib.RingTheory.GradedAlgebra.HilbertReduction
public import TauCeti.RingTheory.IwanagaGorenstein

import PaperLib.RingTheory.Gorenstein.IwanagaGorenstein

/-!
# The `h`-Polynomial of a Graded Algebra and the Stanley–Brenti Gorenstein Unimodality Conjecture

This module develops the intrinsic `h`-polynomial specification (`GradedAlgebra.HasHPolynomial`)
for `ℕ`-graded `k`-algebras via formal power series identities
`hilbertSeries k 𝒜 * (1 - X) ^ d = h` with reduced numerator condition `h.eval 1 ≠ 0`, proves
automatic finite-dimensionality of graded pieces of Noetherian connected/standard graded algebras
together with uniqueness and coefficient-positivity criteria for `h`-polynomials, and formulates
the open **Stanley–Brenti Gorenstein Unimodality Conjecture**
(`GradedAlgebra.StanleyGorensteinUnimodalityConjecture`, Stanley 1989; Brenti 1994) as a canonical
`Prop` predicate under standard Lean axioms, accompanied by conditional local and global
Gorenstein elimination lemmas, unconditional low-degree unimodality theorems, the concrete
standard graded Gorenstein domain witness `ℚ[X₀] = MvPolynomial (Fin 1) ℚ`, and the palindromic
nonnegative non-unimodal polynomial witness `1 + X ^ 2`.

## Main definitions

- `GradedAlgebra.HasHPolynomial`: intrinsic `h`-polynomial specification
  `hilbertSeries k 𝒜 * (1 - X) ^ d = h` with `h.eval 1 ≠ 0`.
- `GradedAlgebra.StanleyGorensteinUnimodalityConjecture`: canonical open conjecture predicate for
  unimodality of the `h`-vector of a Noetherian standard graded integral domain whose localization
  at `𝒜₊` is Iwanaga–Gorenstein.

## Main results

- `GradedAlgebra.moduleFinite_grade_of_grade_zero_le_bot`,
  `GradedAlgebra.IsStandardGraded.moduleFinite_grade`,
  `GradedAlgebra.IsStandardGraded.isMaximal_toIdeal_irrelevant`: automatic `k`-module finiteness
  of graded components and maximality of `𝒜₊` for Noetherian standard graded `k`-algebras.
- `GradedAlgebra.HasHPolynomial.unique`,
  `GradedAlgebra.eval_one_pos_of_coeff_nonneg_of_coeff_zero_pos`,
  `GradedAlgebra.hasHPolynomial_of_coeff_nonneg_of_coeff_zero_pos`,
  `GradedAlgebra.hasHPolynomial_of_coeff_nonneg_of_coeff_zero_eq_one`: uniqueness of `(d, h)` and
  coefficient nonnegativity/positivity criteria.
- `GradedAlgebra.StanleyGorensteinUnimodalityConjecture.isUnimodalFin`,
  `GradedAlgebra.StanleyGorensteinUnimodalityConjecture.isUnimodalFin_of_isIwanagaGorenstein`:
  conditional local and global Gorenstein elimination lemmas.
- `GradedAlgebra.isUnimodalFin_of_natDegree_le_one`,
  `GradedAlgebra.isModeOfFin_one_of_natDegree_eq_two_symm`,
  `GradedAlgebra.isUnimodalFin_of_natDegree_eq_two_symm`: unconditional unimodality in degree at
  most `1` and for symmetric degree-`2` integer polynomials with `h₀ ≤ h₁`.
- `GradedAlgebra.isIwanagaGorenstein_mvPolynomial_fin_one`,
  `GradedAlgebra.isIwanagaGorenstein_localization_mvPolynomial_fin_one_rat`,
  `GradedAlgebra.hasHPolynomial_mvPolynomial_fin_one_rat`,
  `GradedAlgebra.isUnimodalFin_hPoly_mvPolynomial_fin_one_rat`,
  `GradedAlgebra.not_isUnimodalFin_one_add_X_sq`,
  `GradedAlgebra.palindromic_nonneg_not_isUnimodalFin_one_add_X_sq`: unconditional Gorenstein
  domain witness on `MvPolynomial (Fin 1) ℚ` and palindromic nonnegative non-unimodal witness
  `1 + X ^ 2`.

## References

- R. P. Stanley, *Hilbert functions of graded algebras*, Adv. Math. **28** (1978), 57–83,
  `doi:10.1016/0001-8708(78)90045-2`.
- R. P. Stanley, *Log-concave and unimodal sequences in algebra, combinatorics, and geometry*,
  Ann. New York Acad. Sci. **576** (1989), 500–535,
  `doi:10.1111/j.1749-6632.1989.tb16434.x`.
- F. Brenti, *Log-concave and unimodal sequences in algebra, combinatorics, and geometry: an
  update*, Contemp. Math. **178** (1994), 71–89, `doi:10.1090/conm/178/01893`.
- W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Cambridge Studies in Advanced Mathematics **39**,
  Cambridge Univ. Press, 1998, `ISBN 0-521-56674-6`, `doi:10.1017/cbo9780511608681`.
- T. Harima, T. Maeno, H. Morita, Y. Numata, A. Wachi, and J. Watanabe, *The Lefschetz
  Properties*, Lecture Notes in Mathematics **2080**, Springer, 2013,
  `doi:10.1007/978-3-642-38206-2`.
-/

public section

open HomogeneousIdeal

namespace GradedAlgebra

/-! ### 1. Automatic local finiteness and irrelevant maximality for standard graded algebras -/

section LocalFiniteness

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- In a Noetherian connected `ℕ`-graded `k`-algebra (`𝒜 0 ⊆ k · 1`), every homogeneous component
`𝒜 n` (`n : ℕ`) is finite-dimensional over `k`. -/
theorem moduleFinite_grade_of_grade_zero_le_bot [IsNoetherianRing A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    (hconn : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k A)) (n : ℕ) :
    Module.Finite k (𝒜 n) := by
  have : Module.Finite (𝒜 0) (𝒜 n) := GradedRing.moduleFinite_grade_of_isNoetherianRing 𝒜 n
  have : Module.Finite k (𝒜 0) := Module.Finite.of_surjective
    ({ toFun := fun c ↦ ⟨algebraMap k A c, by
        simpa [Algebra.smul_def] using (𝒜 0).smul_mem c SetLike.GradedOne.one_mem⟩
       map_add' := fun a b ↦ Subtype.ext (map_add _ a b)
       map_smul' := fun c a ↦ Subtype.ext (by simp [Algebra.smul_def]) } : k →ₗ[k] 𝒜 0)
    fun ⟨z, hz⟩ ↦ let ⟨c, hc⟩ := Algebra.mem_bot.mp (hconn z hz); ⟨c, Subtype.ext hc⟩
  have : IsScalarTower k (𝒜 0) (𝒜 n) := ⟨fun c r x ↦ Subtype.ext (by
    change ((c • r : 𝒜 0) : A) * (x : A) = c • ((r : A) * (x : A))
    simp [Algebra.smul_def, mul_assoc])⟩
  exact Module.Finite.trans (𝒜 0) (𝒜 n)

/-- In a Noetherian standard graded `k`-algebra, every homogeneous component `𝒜 n` (`n : ℕ`) is
finite-dimensional over `k`. -/
theorem IsStandardGraded.moduleFinite_grade [IsNoetherianRing A]
    {𝒜 : ℕ → Submodule k A} [GradedAlgebra 𝒜] (hstd : IsStandardGraded k 𝒜) (n : ℕ) :
    Module.Finite k (𝒜 n) :=
  moduleFinite_grade_of_grade_zero_le_bot 𝒜 ((isStandardGraded_iff k 𝒜).mp hstd).1 n

/-- In a nontrivial standard graded `k`-algebra, the homogeneous irrelevant ideal
`(irrelevant 𝒜).toIdeal` is a maximal ideal of `A`. -/
theorem IsStandardGraded.isMaximal_toIdeal_irrelevant [Nontrivial A]
    {𝒜 : ℕ → Submodule k A} [GradedAlgebra 𝒜] (hstd : IsStandardGraded k 𝒜) :
    (irrelevant 𝒜).toIdeal.IsMaximal :=
  TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 ((isStandardGraded_iff k 𝒜).mp hstd).1

end LocalFiniteness

/-! ### 2. Intrinsic `h`-polynomial specification, uniqueness, and positivity criteria -/

section HasHPolynomial

/-- An `ℕ`-graded `k`-algebra `𝒜` admits `h`-polynomial `h : Polynomial ℤ` at pole order `d : ℕ`
if `hilbertSeries k 𝒜 * (1 - X) ^ d = h` as formal power series over `ℤ` and `h.eval 1 ≠ 0`. -/
def HasHPolynomial (k : Type*) [Field k] {A : Type*} [CommRing A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) (d : ℕ) (h : Polynomial ℤ) : Prop :=
  hilbertSeries k 𝒜 * (1 - PowerSeries.X) ^ d = (h : PowerSeries ℤ) ∧ h.eval 1 ≠ 0

/-- Definitional unfolding of `GradedAlgebra.HasHPolynomial`. -/
theorem hasHPolynomial_def (k : Type*) [Field k] {A : Type*} [CommRing A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) (d : ℕ) (h : Polynomial ℤ) :
    HasHPolynomial k 𝒜 d h =
      (hilbertSeries k 𝒜 * (1 - PowerSeries.X) ^ d = (h : PowerSeries ℤ) ∧ h.eval 1 ≠ 0) := by
  rfl

/-- Logical characterization of `GradedAlgebra.HasHPolynomial`. -/
@[simp, grind =]
theorem hasHPolynomial_iff {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {𝒜 : ℕ → Submodule k A} {d : ℕ} {h : Polynomial ℤ} :
    HasHPolynomial k 𝒜 d h ↔
      hilbertSeries k 𝒜 * (1 - PowerSeries.X) ^ d = (h : PowerSeries ℤ) ∧ h.eval 1 ≠ 0 :=
  Iff.rfl

section Properties

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {𝒜 : ℕ → Submodule k A}

/-- Power-series factorization `hilbertSeries k 𝒜 * (1 - X) ^ d = h` extracted from
`HasHPolynomial k 𝒜 d h`. -/
theorem HasHPolynomial.hilbertSeries_mul {d : ℕ} {h : Polynomial ℤ}
    (hh : HasHPolynomial k 𝒜 d h) :
    hilbertSeries k 𝒜 * (1 - PowerSeries.X) ^ d = (h : PowerSeries ℤ) :=
  hh.1

/-- Reduced-numerator condition `h.eval 1 ≠ 0` extracted from `HasHPolynomial k 𝒜 d h`. -/
theorem HasHPolynomial.eval_one_ne_zero {d : ℕ} {h : Polynomial ℤ}
    (hh : HasHPolynomial k 𝒜 d h) :
    h.eval 1 ≠ 0 :=
  hh.2

/-- Any `h`-polynomial satisfying `HasHPolynomial k 𝒜 d h` is nonzero. -/
theorem HasHPolynomial.ne_zero {d : ℕ} {h : Polynomial ℤ}
    (hh : HasHPolynomial k 𝒜 d h) :
    h ≠ 0 := by
  intro h0
  exact hh.2 (by simp [h0])

/-- If `𝒜` admits an `h`-polynomial, its Hilbert series is nonzero. -/
theorem HasHPolynomial.hilbertSeries_ne_zero {d : ℕ} {h : Polynomial ℤ}
    (hh : HasHPolynomial k 𝒜 d h) :
    hilbertSeries k 𝒜 ≠ 0 := by
  intro h0
  have hcoe : (h : PowerSeries ℤ) = 0 := by
    rw [← hh.1, h0, zero_mul]
  exact hh.ne_zero (Polynomial.coe_eq_zero_iff.mp hcoe)

private lemma not_lt_of_hasHPolynomial {d₁ d₂ : ℕ} {h₁ h₂ : Polynomial ℤ}
    (hh₁ : HasHPolynomial k 𝒜 d₁ h₁) (hh₂ : HasHPolynomial k 𝒜 d₂ h₂) :
    ¬ d₁ < d₂ := by
  intro hlt
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
  have hps : (h₂ : PowerSeries ℤ) =
      ((h₁ * (1 - Polynomial.X) ^ (m + 1) : Polynomial ℤ) : PowerSeries ℤ) := by
    calc (h₂ : PowerSeries ℤ)
        = hilbertSeries k 𝒜 * (1 - PowerSeries.X) ^ (d₁ + 1 + m) := hh₂.1.symm
      _ = hilbertSeries k 𝒜 * (1 - PowerSeries.X) ^ d₁ * (1 - PowerSeries.X) ^ (m + 1) := by
          rw [show d₁ + 1 + m = d₁ + (m + 1) by omega, pow_add, mul_assoc]
      _ = (h₁ : PowerSeries ℤ) * (1 - PowerSeries.X) ^ (m + 1) := by rw [hh₁.1]
      _ = ((h₁ * (1 - Polynomial.X) ^ (m + 1) : Polynomial ℤ) : PowerSeries ℤ) := by
          rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
            Polynomial.coe_one, Polynomial.coe_X]
  have hpoly : h₂ = h₁ * (1 - Polynomial.X) ^ (m + 1) := Polynomial.coe_inj.mp hps
  have hev : h₂.eval 1 = 0 := by
    rw [hpoly]
    simp
  exact hh₂.2 hev

/-- **Uniqueness of pole order and `h`-polynomial**: if `HasHPolynomial k 𝒜 d₁ h₁` and
`HasHPolynomial k 𝒜 d₂ h₂`, then `d₁ = d₂` and `h₁ = h₂`. -/
theorem HasHPolynomial.unique {d₁ d₂ : ℕ} {h₁ h₂ : Polynomial ℤ}
    (hh₁ : HasHPolynomial k 𝒜 d₁ h₁) (hh₂ : HasHPolynomial k 𝒜 d₂ h₂) :
    d₁ = d₂ ∧ h₁ = h₂ := by
  have hd : d₁ = d₂ := by
    rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
    · exact (not_lt_of_hasHPolynomial hh₁ hh₂ hlt).elim
    · rfl
    · exact (not_lt_of_hasHPolynomial hh₂ hh₁ hgt).elim
  subst hd
  exact ⟨rfl, Polynomial.coe_inj.mp (hh₁.1.symm.trans hh₂.1)⟩

/-- At a fixed pole order `d`, the `h`-polynomial of `𝒜` is uniquely determined. -/
theorem HasHPolynomial.eq_of_eq_left {d : ℕ} {h₁ h₂ : Polynomial ℤ}
    (hh₁ : HasHPolynomial k 𝒜 d h₁) (hh₂ : HasHPolynomial k 𝒜 d h₂) :
    h₁ = h₂ :=
  (hh₁.unique hh₂).2

/-- An integer polynomial `h : Polynomial ℤ` with nonnegative coefficients and strictly positive
constant term satisfies `0 < h.eval 1`. -/
theorem eval_one_pos_of_coeff_nonneg_of_coeff_zero_pos {h : Polynomial ℤ}
    (hnonneg : ∀ i, 0 ≤ h.coeff i) (hpos : 0 < h.coeff 0) :
    0 < h.eval 1 := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ']
  have hsum : 0 ≤ ∑ k ∈ Finset.range h.natDegree, h.coeff (k + 1) * 1 ^ (k + 1) :=
    Finset.sum_nonneg fun k _ ↦ by
      simpa using hnonneg (k + 1)
  simp only [pow_zero, mul_one]
  omega

/-- If `hilbertSeries k 𝒜 * (1 - X) ^ d = h` for `h : Polynomial ℤ` with nonnegative coefficients
and `0 < h.coeff 0`, then `HasHPolynomial k 𝒜 d h` holds. -/
theorem hasHPolynomial_of_coeff_nonneg_of_coeff_zero_pos {d : ℕ} {h : Polynomial ℤ}
    (hh : hilbertSeries k 𝒜 * (1 - PowerSeries.X) ^ d = (h : PowerSeries ℤ))
    (hnonneg : ∀ i, 0 ≤ h.coeff i) (hpos : 0 < h.coeff 0) :
    HasHPolynomial k 𝒜 d h :=
  ⟨hh, ne_of_gt (eval_one_pos_of_coeff_nonneg_of_coeff_zero_pos hnonneg hpos)⟩

/-- Specialization of `hasHPolynomial_of_coeff_nonneg_of_coeff_zero_pos` when `h.coeff 0 = 1`
(such as the `h`-polynomial of a standard graded Cohen–Macaulay algebra). -/
theorem hasHPolynomial_of_coeff_nonneg_of_coeff_zero_eq_one {d : ℕ} {h : Polynomial ℤ}
    (hh : hilbertSeries k 𝒜 * (1 - PowerSeries.X) ^ d = (h : PowerSeries ℤ))
    (hnonneg : ∀ i, 0 ≤ h.coeff i) (h0 : h.coeff 0 = 1) :
    HasHPolynomial k 𝒜 d h :=
  hasHPolynomial_of_coeff_nonneg_of_coeff_zero_pos hh hnonneg (by omega)

end Properties

end HasHPolynomial

/-! ### 3. The Stanley–Brenti Gorenstein Unimodality Conjecture -/

section Conjecture

universe u

/-- **Stanley–Brenti Gorenstein Unimodality Conjecture** (R. P. Stanley, *Log-concave and unimodal
sequences in algebra, combinatorics, and geometry*, Ann. New York Acad. Sci. **576** (1989),
500–535; F. Brenti, *Log-concave and unimodal sequences in algebra, combinatorics, and geometry:
an update*, Contemp. Math. **178** (1994), 71–89):

For every field `k : Type u`, every commutative Noetherian integral domain `A : Type u` over `k`,
and every standard `ℕ`-grading `𝒜 : ℕ → Submodule k A` whose localization
`Localization.AtPrime (irrelevant 𝒜).toIdeal` at the homogeneous maximal ideal `𝒜₊` is
Iwanaga–Gorenstein, if `𝒜` admits `h`-polynomial `h : Polynomial ℤ` at pole order `d : ℕ`
(`HasHPolynomial k 𝒜 d h`), then the coefficient sequence
`fun i : Fin (h.natDegree + 1) ↦ h.coeff i.val` is unimodal (`IsUnimodalFin`). -/
def StanleyGorensteinUnimodalityConjecture : Prop :=
  ∀ (k A : Type u) [Field k] [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (hstd : IsStandardGraded k 𝒜),
    (have : (irrelevant 𝒜).toIdeal.IsMaximal := hstd.isMaximal_toIdeal_irrelevant;
      TauCeti.IsIwanagaGorenstein (Localization.AtPrime (irrelevant 𝒜).toIdeal)) →
    ∀ (d : ℕ) (h : Polynomial ℤ), HasHPolynomial k 𝒜 d h →
      IsUnimodalFin (fun i : Fin (h.natDegree + 1) ↦ h.coeff i.val)

/-- Definitional unfolding of `GradedAlgebra.StanleyGorensteinUnimodalityConjecture`. -/
theorem stanleyGorensteinUnimodalityConjecture_def :
    StanleyGorensteinUnimodalityConjecture.{u} =
      ∀ (k A : Type u) [Field k] [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra k A]
        (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (hstd : IsStandardGraded k 𝒜),
        (have : (irrelevant 𝒜).toIdeal.IsMaximal := hstd.isMaximal_toIdeal_irrelevant;
          TauCeti.IsIwanagaGorenstein (Localization.AtPrime (irrelevant 𝒜).toIdeal)) →
        ∀ (d : ℕ) (h : Polynomial ℤ), HasHPolynomial k 𝒜 d h →
          IsUnimodalFin (fun i : Fin (h.natDegree + 1) ↦ h.coeff i.val) := by
  rfl

/-- Logical characterization of `GradedAlgebra.StanleyGorensteinUnimodalityConjecture`. -/
@[simp, grind =]
theorem stanleyGorensteinUnimodalityConjecture_iff :
    StanleyGorensteinUnimodalityConjecture.{u} ↔
      ∀ (k A : Type u) [Field k] [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra k A]
        (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (hstd : IsStandardGraded k 𝒜),
        (have : (irrelevant 𝒜).toIdeal.IsMaximal := hstd.isMaximal_toIdeal_irrelevant;
          TauCeti.IsIwanagaGorenstein (Localization.AtPrime (irrelevant 𝒜).toIdeal)) →
        ∀ (d : ℕ) (h : Polynomial ℤ), HasHPolynomial k 𝒜 d h →
          IsUnimodalFin (fun i : Fin (h.natDegree + 1) ↦ h.coeff i.val) :=
  Iff.rfl

/-- Conditional elimination of `StanleyGorensteinUnimodalityConjecture` for a Noetherian standard
graded integral domain whose localization at the homogeneous maximal ideal `(irrelevant 𝒜).toIdeal`
is Iwanaga–Gorenstein. -/
theorem StanleyGorensteinUnimodalityConjecture.isUnimodalFin
    (hconj : StanleyGorensteinUnimodalityConjecture.{u})
    {k A : Type u} [Field k] [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra k A]
    {𝒜 : ℕ → Submodule k A} [GradedAlgebra 𝒜] (hstd : IsStandardGraded k 𝒜)
    (hGor : have : (irrelevant 𝒜).toIdeal.IsMaximal := hstd.isMaximal_toIdeal_irrelevant;
      TauCeti.IsIwanagaGorenstein (Localization.AtPrime (irrelevant 𝒜).toIdeal))
    {d : ℕ} {h : Polynomial ℤ} (hh : HasHPolynomial k 𝒜 d h) :
    IsUnimodalFin (fun i : Fin (h.natDegree + 1) ↦ h.coeff i.val) :=
  hconj k A 𝒜 hstd hGor d h hh

/-- Conditional elimination of `StanleyGorensteinUnimodalityConjecture` for a standard graded
integral domain that is globally Iwanaga–Gorenstein (`[TauCeti.IsIwanagaGorenstein A]`), deducing
both `IsNoetherianRing A` and local Gorensteinness at `(irrelevant 𝒜).toIdeal` via
`TauCeti.IsIwanagaGorenstein.localization`. -/
theorem StanleyGorensteinUnimodalityConjecture.isUnimodalFin_of_isIwanagaGorenstein
    (hconj : StanleyGorensteinUnimodalityConjecture.{u})
    {k A : Type u} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [TauCeti.IsIwanagaGorenstein A]
    {𝒜 : ℕ → Submodule k A} [GradedAlgebra 𝒜] (hstd : IsStandardGraded k 𝒜)
    {d : ℕ} {h : Polynomial ℤ} (hh : HasHPolynomial k 𝒜 d h) :
    IsUnimodalFin (fun i : Fin (h.natDegree + 1) ↦ h.coeff i.val) := by
  have : (irrelevant 𝒜).toIdeal.IsMaximal := hstd.isMaximal_toIdeal_irrelevant
  exact hconj.isUnimodalFin hstd inferInstance hh

end Conjecture

/-! ### 4. Unconditional special cases and sharpness witnesses -/

section SpecialCasesAndWitnesses

/-- Every integer polynomial `h : Polynomial ℤ` of `natDegree ≤ 1` has a unimodal coefficient
sequence `fun i : Fin (h.natDegree + 1) ↦ h.coeff i.val`. -/
theorem isUnimodalFin_of_natDegree_le_one {h : Polynomial ℤ} (hdeg : h.natDegree ≤ 1) :
    IsUnimodalFin (fun i : Fin (h.natDegree + 1) ↦ h.coeff i.val) := by
  rcases le_total (h.coeff 0) (h.coeff 1) with hle | hge
  · refine ⟨⟨h.natDegree, Nat.lt_succ_self _⟩, isModeOfFin_iff.mpr ⟨?_, ?_⟩⟩
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij -
      rw [Fin.mk_le_mk] at hij
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · obtain rfl : i = 0 := by omega
        exact le_rfl
      · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact hle
        · exact le_rfl
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hki hij
      rw [Fin.mk_le_mk] at hki hij
      obtain rfl : i = h.natDegree := by omega
      obtain rfl : j = h.natDegree := by omega
      exact le_rfl
  · refine ⟨⟨0, Nat.succ_pos _⟩, isModeOfFin_iff.mpr ⟨?_, ?_⟩⟩
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij hjk
      rw [Fin.mk_le_mk] at hij hjk
      obtain rfl : j = 0 := by omega
      obtain rfl : i = 0 := by omega
      exact le_rfl
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ - hij
      rw [Fin.mk_le_mk] at hij
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · obtain rfl : i = 0 := by omega
        exact le_rfl
      · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact hge
        · exact le_rfl

/-- For a symmetric quadratic integer polynomial `h : Polynomial ℤ` (`h.natDegree = 2`,
`h.coeff 0 = h.coeff 2`, and `h.coeff 0 ≤ h.coeff 1`), the interior index `1` is a mode of its
coefficient sequence. -/
theorem isModeOfFin_one_of_natDegree_eq_two_symm {h : Polynomial ℤ}
    (hdeg : h.natDegree = 2) (hsym : h.coeff 0 = h.coeff 2) (hle : h.coeff 0 ≤ h.coeff 1) :
    IsModeOfFin (fun i : Fin (h.natDegree + 1) ↦ h.coeff i.val) ⟨1, by omega⟩ := by
  refine isModeOfFin_iff.mpr ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij hjk
    rw [Fin.mk_le_mk] at hij hjk
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · obtain rfl : i = 0 := by omega
      exact le_rfl
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact hle
      · exact le_rfl
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ hki hij
    rw [Fin.mk_le_mk] at hki hij
    obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    · obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
      · exact le_rfl
      · exact hsym ▸ hle
    · obtain rfl : j = 2 := by omega
      exact le_rfl

/-- Every symmetric quadratic integer polynomial `h : Polynomial ℤ` (`h.natDegree = 2`,
`h.coeff 0 = h.coeff 2`, and `h.coeff 0 ≤ h.coeff 1`) has a unimodal coefficient sequence. -/
theorem isUnimodalFin_of_natDegree_eq_two_symm {h : Polynomial ℤ}
    (hdeg : h.natDegree = 2) (hsym : h.coeff 0 = h.coeff 2) (hle : h.coeff 0 ≤ h.coeff 1) :
    IsUnimodalFin (fun i : Fin (h.natDegree + 1) ↦ h.coeff i.val) :=
  ⟨⟨1, by omega⟩, isModeOfFin_one_of_natDegree_eq_two_symm hdeg hsym hle⟩

/-- Over any field `k`, the univariate polynomial algebra `MvPolynomial (Fin 1) k` is globally
Iwanaga–Gorenstein (via its isomorphism with the principal ideal domain `Polynomial k`). -/
theorem isIwanagaGorenstein_mvPolynomial_fin_one (k : Type*) [Field k] :
    TauCeti.IsIwanagaGorenstein (MvPolynomial (Fin 1) k) := by
  have : TauCeti.IsIwanagaGorenstein (Polynomial k) :=
    TauCeti.IsIwanagaGorenstein.of_isPrincipalIdealRing (Polynomial k)
  exact (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.toRingEquiv.isIwanagaGorenstein

/-- The localization of `MvPolynomial (Fin 1) ℚ` at its standard homogeneous maximal ideal is
Iwanaga–Gorenstein. -/
theorem isIwanagaGorenstein_localization_mvPolynomial_fin_one_rat :
    let := MvPolynomial.gradedAlgebra (σ := Fin 1) (R := ℚ)
    have : (irrelevant (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ)).toIdeal.IsMaximal :=
      isStandardGraded_mvPolynomial_fin_one.isMaximal_toIdeal_irrelevant
    TauCeti.IsIwanagaGorenstein (Localization.AtPrime
      (irrelevant (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ)).toIdeal) := by
  let := MvPolynomial.gradedAlgebra (σ := Fin 1) (R := ℚ)
  have : (irrelevant (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ)).toIdeal.IsMaximal :=
    isStandardGraded_mvPolynomial_fin_one.isMaximal_toIdeal_irrelevant
  have := isIwanagaGorenstein_mvPolynomial_fin_one ℚ
  exact inferInstance

/-- The standard graded Gorenstein polynomial domain `MvPolynomial (Fin 1) ℚ` admits `h`-polynomial
`1` at pole order `1`. -/
theorem hasHPolynomial_mvPolynomial_fin_one_rat :
    HasHPolynomial ℚ (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) 1 1 := by
  refine ⟨?_, by simp⟩
  rw [pow_one, Polynomial.coe_one]
  exact hilbertSeries_mvPolynomial_fin_one_mul_one_sub_X

/-- Unconditional verification of `IsUnimodalFin` for the `h`-polynomial `1` of the standard
graded Gorenstein domain `MvPolynomial (Fin 1) ℚ`. -/
theorem isUnimodalFin_hPoly_mvPolynomial_fin_one_rat :
    IsUnimodalFin
      (fun i : Fin ((1 : Polynomial ℤ).natDegree + 1) ↦ (1 : Polynomial ℤ).coeff i.val) :=
  isUnimodalFin_of_natDegree_le_one (by simp)

private lemma natDegree_one_add_X_sq :
    (1 + Polynomial.X ^ 2 : Polynomial ℤ).natDegree = 2 := by
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow 2
  · simp

/-- Negative witness showing that palindromicity and coefficient nonnegativity alone (without a
standard graded Gorenstein domain realization) do not imply unimodality: the polynomial
`1 + X ^ 2 : Polynomial ℤ` with coefficient vector `[1, 0, 1]` is not unimodal. -/
theorem not_isUnimodalFin_one_add_X_sq :
    ¬ IsUnimodalFin
      (fun i : Fin ((1 + Polynomial.X ^ 2 : Polynomial ℤ).natDegree + 1) ↦
        (1 + Polynomial.X ^ 2 : Polynomial ℤ).coeff i.val) := by
  set p : Polynomial ℤ := 1 + Polynomial.X ^ 2
  have hdeg : p.natDegree = 2 := natDegree_one_add_X_sq
  have hp0 : p.coeff 0 = 1 := by simp [p]
  have hp1 : p.coeff 1 = 0 := by simp [p, Polynomial.coeff_one]
  have hp2 : p.coeff 2 = 1 := by simp [p, Polynomial.coeff_one]
  rintro ⟨k, hk⟩
  rw [isModeOfFin_iff] at hk
  let i₀ : Fin (p.natDegree + 1) := ⟨0, by omega⟩
  let i₁ : Fin (p.natDegree + 1) := ⟨1, by omega⟩
  let i₂ : Fin (p.natDegree + 1) := ⟨2, by omega⟩
  rcases le_or_gt i₁ k with h1k | hk1
  · have h01 := hk.1 i₀ i₁ (by simp [i₀, i₁]) h1k
    change p.coeff 0 ≤ p.coeff 1 at h01
    omega
  · have h21 := hk.2 i₁ i₂ (le_of_lt hk1) (by simp [i₁, i₂])
    change p.coeff 2 ≤ p.coeff 1 at h21
    omega

/-- Full sharpness bundle for `p = 1 + X ^ 2 : Polynomial ℤ`: `p` has nonnegative coefficients,
positive value `p.eval 1 = 2` at `1`, and palindromic coefficients across `Fin (p.natDegree + 1)`,
yet fails `IsUnimodalFin`. -/
theorem palindromic_nonneg_not_isUnimodalFin_one_add_X_sq :
    let p : Polynomial ℤ := 1 + Polynomial.X ^ 2
    (∀ n : ℕ, 0 ≤ p.coeff n) ∧
      0 < p.eval 1 ∧
      (∀ i : Fin (p.natDegree + 1), p.coeff i.rev.val = p.coeff i.val) ∧
      ¬ IsUnimodalFin (fun i : Fin (p.natDegree + 1) ↦ p.coeff i.val) := by
  set p : Polynomial ℤ := 1 + Polynomial.X ^ 2
  have hdeg : p.natDegree = 2 := natDegree_one_add_X_sq
  refine ⟨fun n ↦ ?_, by simp [p], fun ⟨i, hi⟩ ↦ ?_, not_isUnimodalFin_one_add_X_sq⟩
  · simp only [p, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow]
    split_ifs <;> omega
  · have hrev : (⟨i, hi⟩ : Fin (p.natDegree + 1)).rev.val = 2 - i := by
      simp only [Fin.val_rev]
      omega
    rw [hrev]
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals simp [p, Polynomial.coeff_one]

end SpecialCasesAndWitnesses

end GradedAlgebra
