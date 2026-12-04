/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.Star.BigOperators

/-!
# Complex Polarization Identities, Self-Adjoint Square Commutativity, and Subalgebra Adjoin

This module develops the four-term noncommutative complex polarization identities in non-unital and
unital complex `*`-algebras, commutativity criteria via normal polarization combinations and
commuting squares of self-adjoint elements, the polarization defect decomposition for complex-linear
maps, inductive containment of finite list products and `StarAlgebra.adjoin` inside complex
submodules, and `2 × 2` complex matrix separation witnesses. All results are proved unconditionally
under standard Lean axioms.

## Main definitions

* `PaperLib.StarAlgebra.hermitianSq`, `PaperLib.StarAlgebra.polarizationTerm`:
  Hermitian squares `a * star a` and complex polarization combinations
  `a + (Complex.I ^ m) • star b`.

## Main results

* `PaperLib.StarAlgebra.mul_eq_quarter_sum_polarizationTerm_hermitianSq`,
  `PaperLib.StarAlgebra.mul_eq_quarter_sum_polarizationTerm_mul_star`,
  `PaperLib.StarAlgebra.mul_comm_eq_quarter_sum_star_polarizationTerm_hermitianSq`:
  four-term noncommutative complex polarization identities in non-unital complex `*`-algebras.
* `PaperLib.StarAlgebra.commute_of_isStarNormal_polarizationTerm`,
  `PaperLib.StarAlgebra.commute_of_commute_sq_add_one`,
  `PaperLib.StarAlgebra.commute_of_commute_selfAdjoint_sq`:
  commutativity criteria via normal polarization combinations and commuting self-adjoint squares.
* `PaperLib.StarAlgebra.polarization_defect_eq`,
  `PaperLib.StarAlgebra.sub_map_mul_mem_of_hermitianSq_sub_map_mul_mem`,
  `PaperLib.StarAlgebra.list_prod_mem_of_hermitianSq_mem`,
  `PaperLib.StarAlgebra.adjoin_le_of_list_prod_mem`,
  `PaperLib.StarAlgebra.adjoin_le_of_hermitianSq_mem`:
  polarization defect formula and inductive containment of finite products and `StarAlgebra.adjoin`.
* `PaperLib.StarAlgebra.exists_commute_and_isStarNormal_polarizationTerm`,
  `PaperLib.StarAlgebra.exists_selfAdjoint_commute_sq_not_commute`,
  `PaperLib.StarAlgebra.exists_not_commute_and_not_isStarNormal_polarizationTerm`:
  `2 × 2` complex matrix separation and non-triviality witnesses.

## References

* [S. Sakai, *C⋆-algebras and W⋆-algebras*][sakai1971] (1971), Ergebnisse der Mathematik und ihrer
  Grenzgebiete 60, MR442701.
* [J. B. Conway, *A Course in Functional Analysis*][conway1990] (1990), Graduate Texts in
  Mathematics 96, ISBN 0-387-97245-5, Zbl 0706.46003.
* [W. Rudin, *Functional Analysis*][rudin1991] (1991), McGraw-Hill, New York, ISBN 0-07-054236-8,
  Zbl 0867.46001.
-/

public section

namespace PaperLib.StarAlgebra

section HermitianSq

variable {R : Type*}

/-- For an element `a` of a type equipped with multiplication and a star operation, the
*Hermitian square* is `a * star a`. -/
@[expose] def hermitianSq [Mul R] [Star R] (a : R) : R :=
  a * star a

/-- Explicit formula unfolding `PaperLib.StarAlgebra.hermitianSq` at `a` to `a * star a`. -/
lemma hermitianSq_def [Mul R] [Star R] (a : R) : hermitianSq a = a * star a :=
  rfl

/-- The Hermitian square of `0` is `0`. -/
@[simp, grind =]
lemma hermitianSq_zero [MulZeroClass R] [Star R] : hermitianSq (0 : R) = 0 :=
  zero_mul (star 0)

/-- The Hermitian square of `1` is `1`. -/
@[simp, grind =]
lemma hermitianSq_one [MulOneClass R] [StarMul R] : hermitianSq (1 : R) = 1 := by
  rw [hermitianSq_def, star_one, mul_one]

/-- In a non-unital star semiring with a proper star operation, the Hermitian square of `a`
vanishes if and only if `a = 0`. -/
@[simp]
lemma hermitianSq_eq_zero_iff [NonUnitalSemiring R] [StarRing R] [IsProperStar R] {a : R} :
    hermitianSq a = 0 ↔ a = 0 :=
  mul_star_self_eq_zero

/-- In any type with star-anti-multiplicative multiplication, the Hermitian square `a * star a` is
self-adjoint. -/
lemma isSelfAdjoint_hermitianSq [Mul R] [StarMul R] (a : R) :
    IsSelfAdjoint (hermitianSq a) :=
  IsSelfAdjoint.mul_star_self a

/-- If `a` is self-adjoint (`star a = a`), its Hermitian square equals `a * a`. -/
lemma hermitianSq_eq_mul_self_of_isSelfAdjoint [Mul R] [Star R] {a : R} (ha : IsSelfAdjoint a) :
    hermitianSq a = a * a := by
  rw [hermitianSq_def, ha.star_eq]

/-- In a type with multiplication and an involutive star operation, an element `a` is star-normal
(`star a * a = a * star a`) if and only if `hermitianSq (star a) = hermitianSq a`. -/
lemma isStarNormal_iff_hermitianSq_star_eq [Mul R] [InvolutiveStar R] {a : R} :
    IsStarNormal a ↔ hermitianSq (star a) = hermitianSq a := by
  rw [isStarNormal_iff, commute_iff_eq, hermitianSq_def, hermitianSq_def, star_star]

end HermitianSq

section PolarizationTerm

variable {R : Type*}

/-- For elements `a`, `b` of a type equipped with addition, a star operation, and complex scalar
multiplication, the `m`-th complex polarization combination is `a + (Complex.I ^ m) • star b`. -/
@[expose] def polarizationTerm [Add R] [Star R] [SMul ℂ R] (a b : R) (m : ℕ) : R :=
  a + (Complex.I ^ m) • star b

/-- Explicit formula unfolding `PaperLib.StarAlgebra.polarizationTerm` at `(a, b, m)`. -/
lemma polarizationTerm_def [Add R] [Star R] [SMul ℂ R] (a b : R) (m : ℕ) :
    polarizationTerm a b m = a + (Complex.I ^ m) • star b :=
  rfl

/-- At index `m = 0`, the polarization combination reduces to `a + star b`. -/
@[simp, grind =]
lemma polarizationTerm_zero_index [Add R] [Star R] [MulAction ℂ R] (a b : R) :
    polarizationTerm a b 0 = a + star b := by
  rw [polarizationTerm_def, pow_zero, one_smul]

/-- When the second argument is `0`, every polarization combination reduces to `a`. -/
@[simp, grind =]
lemma polarizationTerm_zero_right [AddMonoid R] [StarAddMonoid R] [DistribMulAction ℂ R]
    (a : R) (m : ℕ) :
    polarizationTerm a 0 m = a := by
  rw [polarizationTerm_def, star_zero, smul_zero, add_zero]

/-- If `T` is a star-invariant complex submodule of `R`, then for all `h₁, h₂ ∈ T` and `m : ℕ`,
the polarization combination `polarizationTerm h₁ h₂ m` belongs to `T`. -/
theorem polarizationTerm_mem [AddCommMonoid R] [Star R] [Module ℂ R] {T : Submodule ℂ R}
    (hT_star : ∀ h ∈ T, star h ∈ T) {h₁ h₂ : R} (hh₁ : h₁ ∈ T) (hh₂ : h₂ ∈ T) (m : ℕ) :
    polarizationTerm h₁ h₂ m ∈ T :=
  T.add_mem hh₁ (T.smul_mem _ (hT_star h₂ hh₂))

end PolarizationTerm

private lemma quarter_sum_four_terms {R : Type*} [AddCommGroup R] [Module ℂ R]
    (u₀ u₁ u₂ : R) :
    (4⁻¹ : ℂ) • ∑ m : Fin 4, (Complex.I ^ (m : ℕ)) •
      (u₀ + (Complex.I ^ (m : ℕ)) • u₁ + (star (Complex.I ^ (m : ℕ))) • u₂) = u₂ := by
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, h3]
  simp only [pow_zero, pow_one, Complex.I_sq, Complex.I_pow_three, Complex.star_def, map_one,
    Complex.conj_I, map_neg, one_smul, neg_smul, smul_add, smul_neg, smul_smul,
    Complex.I_mul_I, neg_mul, neg_neg]
  module

section NonUnitalPolarization

variable {R : Type*} [NonUnitalRing R] [StarRing R] [Module ℂ R]
  [IsScalarTower ℂ R R] [SMulCommClass ℂ R R] [StarModule ℂ R]

private lemma pow_I_mul_star_pow_I (m : ℕ) :
    Complex.I ^ m * star (Complex.I ^ m) = 1 := by
  rw [star_pow, ← mul_pow, Complex.star_def, Complex.conj_I]
  simp [mul_neg, Complex.I_mul_I]

private lemma hermitianSq_polarizationTerm_expand (a b : R) (m : ℕ) :
    hermitianSq (polarizationTerm a b m) =
      a * star a + star b * b + (Complex.I ^ m) • (star b * star a) +
        (star (Complex.I ^ m)) • (a * b) := by
  rw [hermitianSq_def, polarizationTerm_def, star_add, star_smul, star_star, mul_add, add_mul,
    add_mul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
    pow_I_mul_star_pow_I, one_smul]
  abel

private lemma hermitianSq_star_polarizationTerm_expand (a b : R) (m : ℕ) :
    hermitianSq (star (polarizationTerm a b m)) =
      star a * a + b * star b + (Complex.I ^ m) • (star a * star b) +
        (star (Complex.I ^ m)) • (b * a) := by
  rw [hermitianSq_def, star_star, polarizationTerm_def, star_add, star_smul, star_star, mul_add,
    add_mul, add_mul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_comm (star (Complex.I ^ m)), pow_I_mul_star_pow_I, one_smul]
  abel

/-- Four-term complex polarization identity in a non-unital complex star algebra `R`: every product
`a * b` equals
`(4⁻¹ : ℂ) • ∑ m : Fin 4, (Complex.I ^ (m : ℕ)) • hermitianSq (polarizationTerm a b m)`. -/
theorem mul_eq_quarter_sum_polarizationTerm_hermitianSq (a b : R) :
    a * b = (4⁻¹ : ℂ) • ∑ m : Fin 4,
      (Complex.I ^ (m : ℕ)) • hermitianSq (polarizationTerm a b m) := by
  simp_rw [hermitianSq_polarizationTerm_expand]
  exact (quarter_sum_four_terms (a * star a + star b * b) (star b * star a) (a * b)).symm

/-- Four-term complex polarization identity in a non-unital complex star algebra `R`, written
directly in terms of `polarizationTerm a b m * star (polarizationTerm a b m)`. -/
theorem mul_eq_quarter_sum_polarizationTerm_mul_star (a b : R) :
    a * b = (4⁻¹ : ℂ) • ∑ m : Fin 4,
      (Complex.I ^ (m : ℕ)) • (polarizationTerm a b m * star (polarizationTerm a b m)) :=
  mul_eq_quarter_sum_polarizationTerm_hermitianSq a b

/-- Dual four-term complex polarization identity in a non-unital complex star algebra `R`,
expressing the reversed product `b * a` via `hermitianSq (star (polarizationTerm a b m))`. -/
theorem mul_comm_eq_quarter_sum_star_polarizationTerm_hermitianSq (a b : R) :
    b * a = (4⁻¹ : ℂ) • ∑ m : Fin 4,
      (Complex.I ^ (m : ℕ)) • hermitianSq (star (polarizationTerm a b m)) := by
  simp_rw [hermitianSq_star_polarizationTerm_expand]
  exact (quarter_sum_four_terms (star a * a + b * star b) (star a * star b) (b * a)).symm

/-- In a non-unital complex star algebra `R`, if the four polarization combinations
`polarizationTerm a b m` (`m : Fin 4`) are star-normal, then `a` and `b` commute. -/
theorem commute_of_isStarNormal_polarizationTerm {a b : R}
    (hnorm : ∀ m : Fin 4, IsStarNormal (polarizationTerm a b m)) :
    Commute a b := by
  rw [commute_iff_eq, mul_eq_quarter_sum_polarizationTerm_hermitianSq a b,
    mul_comm_eq_quarter_sum_star_polarizationTerm_hermitianSq a b]
  refine congr_arg _ (Finset.sum_congr rfl fun m _ ↦ congr_arg _ ?_)
  exact (isStarNormal_iff_hermitianSq_star_eq.mp (hnorm m)).symm

/-- In a non-unital complex star algebra `R`, if `T` is a star-invariant complex submodule and `M`
is a complex submodule containing `hermitianSq h` for every `h ∈ T`, then `h₁ * h₂ ∈ M` for all
`h₁, h₂ ∈ T`. -/
theorem mul_mem_of_hermitianSq_mem {T M : Submodule ℂ R}
    (hT_star : ∀ h ∈ T, star h ∈ T)
    (hsq_mem : ∀ h ∈ T, hermitianSq h ∈ M)
    {h₁ h₂ : R} (hh₁ : h₁ ∈ T) (hh₂ : h₂ ∈ T) :
    h₁ * h₂ ∈ M := by
  rw [mul_eq_quarter_sum_polarizationTerm_hermitianSq h₁ h₂]
  exact M.smul_mem _ (M.sum_mem fun m _ ↦
    M.smul_mem _ (hsq_mem _ (polarizationTerm_mem hT_star hh₁ hh₂ m)))

/-- Polarization defect formula in a non-unital complex star algebra `R`: for any complex-linear
endomorphism `π : R →ₗ[ℂ] R` and `h₁, h₂ : R`, the multiplicative defect `π (h₁ * h₂) - h₁ * h₂`
decomposes as a linear combination of `π (hermitianSq gₘ) - hermitianSq gₘ` across the four
polarization combinations `gₘ = polarizationTerm h₁ h₂ m`. -/
theorem polarization_defect_eq (π : R →ₗ[ℂ] R) (h₁ h₂ : R) :
    π (h₁ * h₂) - h₁ * h₂ =
      (4⁻¹ : ℂ) • ∑ m : Fin 4, (Complex.I ^ (m : ℕ)) •
        (π (hermitianSq (polarizationTerm h₁ h₂ m)) -
          hermitianSq (polarizationTerm h₁ h₂ m)) := by
  conv_lhs => rw [mul_eq_quarter_sum_polarizationTerm_hermitianSq h₁ h₂]
  rw [map_smul, map_sum, ← smul_sub, ← Finset.sum_sub_distrib]
  refine congr_arg _ (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [map_smul, smul_sub]

/-- In a non-unital complex star algebra `R`, if `T` is a star-invariant complex submodule, `M₀` is
a complex submodule, and `π : R →ₗ[ℂ] R` satisfies `(hermitianSq h - π (hermitianSq h)) * f ∈ M₀`
for all `h ∈ T` and `f : R`, then `(h₁ * h₂ - π (h₁ * h₂)) * f ∈ M₀` for all `h₁, h₂ ∈ T` and
`f : R`. -/
theorem sub_map_mul_mem_of_hermitianSq_sub_map_mul_mem {T M₀ : Submodule ℂ R}
    (π : R →ₗ[ℂ] R) (hT_star : ∀ h ∈ T, star h ∈ T)
    (hsq_abs : ∀ h ∈ T, ∀ f : R, (hermitianSq h - π (hermitianSq h)) * f ∈ M₀)
    {h₁ h₂ : R} (hh₁ : h₁ ∈ T) (hh₂ : h₂ ∈ T) (f : R) :
    (h₁ * h₂ - π (h₁ * h₂)) * f ∈ M₀ := by
  have hneg : h₁ * h₂ - π (h₁ * h₂) = -(π (h₁ * h₂) - h₁ * h₂) := (neg_sub _ _).symm
  rw [hneg, neg_mul, M₀.neg_mem_iff, polarization_defect_eq π h₁ h₂, smul_mul_assoc,
    Finset.sum_mul]
  refine M₀.smul_mem _ (M₀.sum_mem fun m _ ↦ ?_)
  rw [smul_mul_assoc]
  refine M₀.smul_mem _ ?_
  have hsub :
      (π (hermitianSq (polarizationTerm h₁ h₂ m)) -
        hermitianSq (polarizationTerm h₁ h₂ m)) * f =
      -((hermitianSq (polarizationTerm h₁ h₂ m) -
        π (hermitianSq (polarizationTerm h₁ h₂ m))) * f) := by
    noncomm_ring
  rw [hsub, M₀.neg_mem_iff]
  exact hsq_abs _ (polarizationTerm_mem hT_star hh₁ hh₂ m) f

/-- In a non-unital complex star algebra `R`, if `T` is a star-invariant complex submodule and
`π : R →ₗ[ℂ] R` fixes `hermitianSq h` for every `h ∈ T`, then `π (h₁ * h₂) = h₁ * h₂` for all
`h₁, h₂ ∈ T`. -/
theorem map_mul_eq_mul_of_map_hermitianSq_eq {T : Submodule ℂ R} (π : R →ₗ[ℂ] R)
    (hT_star : ∀ h ∈ T, star h ∈ T)
    (hsq_fix : ∀ h ∈ T, π (hermitianSq h) = hermitianSq h)
    {h₁ h₂ : R} (hh₁ : h₁ ∈ T) (hh₂ : h₂ ∈ T) :
    π (h₁ * h₂) = h₁ * h₂ := by
  rw [← sub_eq_zero, polarization_defect_eq π h₁ h₂]
  have hsum :
      (∑ m : Fin 4, (Complex.I ^ (m : ℕ)) •
        (π (hermitianSq (polarizationTerm h₁ h₂ m)) -
          hermitianSq (polarizationTerm h₁ h₂ m))) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [sub_eq_zero.mpr (hsq_fix _ (polarizationTerm_mem hT_star hh₁ hh₂ m)), smul_zero]
  rw [hsum, smul_zero]

/-- In a non-unital complex star algebra `R`, if `T` is a star-invariant complex submodule, `M` is
a complex submodule mapped into `T` by `π : R →ₗ[ℂ] R`, and every `h ∈ T` satisfies
`hermitianSq h ∈ M` and `π (hermitianSq h) = hermitianSq h`, then `h₁ * h₂ ∈ T` for all
`h₁, h₂ ∈ T`. -/
theorem mul_mem_of_map_hermitianSq_eq {T M : Submodule ℂ R} (π : R →ₗ[ℂ] R)
    (hT_star : ∀ h ∈ T, star h ∈ T)
    (hπM : ∀ f ∈ M, π f ∈ T)
    (hsq_mem : ∀ h ∈ T, hermitianSq h ∈ M)
    (hsq_fix : ∀ h ∈ T, π (hermitianSq h) = hermitianSq h)
    {h₁ h₂ : R} (hh₁ : h₁ ∈ T) (hh₂ : h₂ ∈ T) :
    h₁ * h₂ ∈ T := by
  rw [← map_mul_eq_mul_of_map_hermitianSq_eq π hT_star hsq_fix hh₁ hh₂]
  exact hπM _ (mul_mem_of_hermitianSq_mem hT_star hsq_mem hh₁ hh₂)

end NonUnitalPolarization

section UnitalComplexAlgebra

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- In a unital complex algebra `R`, if `z` commutes with both `(u + 1) ^ 2` and `u ^ 2`, then `u`
and `z` commute. -/
theorem commute_of_commute_sq_add_one {u z : R}
    (h1 : Commute ((u + 1) ^ 2) z) (h0 : Commute (u ^ 2) z) :
    Commute u z := by
  have htwo : (u + 1) ^ 2 - u ^ 2 - 1 = (2 : ℂ) • u := by
    have hsq : (u + 1) ^ 2 = u ^ 2 + u + u + 1 := by noncomm_ring
    rw [hsq]
    module
  have hcomm2 : Commute ((2 : ℂ) • u) z := by
    rw [← htwo]
    exact (h1.sub_left h0).sub_left (Commute.one_left z)
  have hu : u = (2⁻¹ : ℂ) • ((2 : ℂ) • u) := by
    rw [smul_smul]
    norm_num
  rw [hu]
  exact hcomm2.smul_left (2⁻¹ : ℂ)

end UnitalComplexAlgebra

section UnitalStarAlgebra

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]

private lemma exists_isSelfAdjoint_decomp (a : R) :
    ∃ u v : R, IsSelfAdjoint u ∧ IsSelfAdjoint v ∧ a = u + Complex.I • v := by
  refine ⟨(2⁻¹ : ℂ) • (a + star a), (-(2⁻¹ * Complex.I) : ℂ) • (a - star a), ?_, ?_, ?_⟩
  · have hhalf : IsSelfAdjoint (2⁻¹ : ℂ) := by
      simp [IsSelfAdjoint]
    exact hhalf.smul (IsSelfAdjoint.add_star_self a)
  · rw [isSelfAdjoint_iff, star_smul, star_sub, star_star, star_neg, star_mul',
      Complex.star_def, Complex.conj_I, map_inv₀, map_ofNat]
    module
  · rw [smul_smul]
    have hI : Complex.I * -(2⁻¹ * Complex.I) = (2⁻¹ : ℂ) := by
      calc Complex.I * -(2⁻¹ * Complex.I) = -(2⁻¹ * (Complex.I * Complex.I)) := by ring
        _ = (2⁻¹ : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hI]
    module

/-- Commutativity criterion via self-adjoint squares: in a unital complex star algebra `R`, if the
squares `u ^ 2` and `v ^ 2` of any two self-adjoint elements `u, v : R` commute, then every pair of
elements `a, b : R` commutes. -/
theorem commute_of_commute_selfAdjoint_sq
    (hsq : ∀ u v : R, IsSelfAdjoint u → IsSelfAdjoint v → Commute (u ^ 2) (v ^ 2))
    (a b : R) : Commute a b := by
  have hsa_sq : ∀ u v : R, IsSelfAdjoint u → IsSelfAdjoint v → Commute u (v ^ 2) :=
    fun u v hu hv ↦ commute_of_commute_sq_add_one
      (hsq (u + 1) v (hu.add (.one R)) hv) (hsq u v hu hv)
  have hsa : ∀ u v : R, IsSelfAdjoint u → IsSelfAdjoint v → Commute u v :=
    fun u v hu hv ↦ commute_of_commute_sq_add_one
      (hsa_sq v (u + 1) hv (hu.add (.one R))).symm
      (hsa_sq v u hv hu).symm
  have ha_sa : ∀ v : R, IsSelfAdjoint v → Commute a v := fun v hv ↦ by
    obtain ⟨u₁, u₂, hu₁, hu₂, rfl⟩ := exists_isSelfAdjoint_decomp a
    exact (hsa u₁ v hu₁ hv).add_left ((hsa u₂ v hu₂ hv).smul_left Complex.I)
  obtain ⟨v₁, v₂, hv₁, hv₂, rfl⟩ := exists_isSelfAdjoint_decomp b
  exact (ha_sa v₁ hv₁).add_right ((ha_sa v₂ hv₂).smul_right Complex.I)

/-- Inductive product containment in a unital complex star algebra `R`: if `T, M, M₀` are complex
submodules of `R` with `T ≤ M`, `M₀ ≤ M`, `1 ∈ T`, and `T` star-invariant, and `π : R →ₗ[ℂ] R` maps
`M` into `T` such that `hermitianSq h ∈ M` and `(hermitianSq h - π (hermitianSq h)) * f ∈ M₀` for
all `h ∈ T` and `f : R`, then the product of every finite list of elements of `T` belongs to `M`. -/
theorem list_prod_mem_of_hermitianSq_mem {T M M₀ : Submodule ℂ R} (π : R →ₗ[ℂ] R)
    (hTM : T ≤ M) (hM₀M : M₀ ≤ M) (h1T : (1 : R) ∈ T)
    (hT_star : ∀ h ∈ T, star h ∈ T)
    (hπM : ∀ f ∈ M, π f ∈ T)
    (hsq_mem : ∀ h ∈ T, hermitianSq h ∈ M)
    (hsq_abs : ∀ h ∈ T, ∀ f : R, (hermitianSq h - π (hermitianSq h)) * f ∈ M₀) :
    ∀ l : List R, (∀ h ∈ l, h ∈ T) → l.prod ∈ M
  | [], _ => hTM h1T
  | [h], hl => by
    rw [List.prod_singleton]
    exact hTM (hl h (List.mem_singleton_self h))
  | h₁ :: h₂ :: tail, hl => by
    have hh₁ : h₁ ∈ T := hl h₁ List.mem_cons_self
    have hh₂ : h₂ ∈ T := hl h₂ (List.mem_cons_of_mem h₁ List.mem_cons_self)
    have htail : ∀ h ∈ tail, h ∈ T := fun h hh ↦
      hl h (List.mem_cons_of_mem h₁ (List.mem_cons_of_mem h₂ hh))
    have h12M : h₁ * h₂ ∈ M := mul_mem_of_hermitianSq_mem hT_star hsq_mem hh₁ hh₂
    have hπ12T : π (h₁ * h₂) ∈ T := hπM _ h12M
    have hdecomp :
        (h₁ :: h₂ :: tail).prod =
          (h₁ * h₂ - π (h₁ * h₂)) * tail.prod + (π (h₁ * h₂) :: tail).prod := by
      simp only [List.prod_cons]
      noncomm_ring
    rw [hdecomp]
    refine M.add_mem ?_ ?_
    · exact hM₀M (sub_map_mul_mem_of_hermitianSq_sub_map_mul_mem π hT_star hsq_abs hh₁ hh₂ _)
    · refine list_prod_mem_of_hermitianSq_mem π hTM hM₀M h1T hT_star hπM hsq_mem hsq_abs
        (π (h₁ * h₂) :: tail) ?_
      intro h hh
      rcases List.mem_cons.mp hh with rfl | hh'
      · exact hπ12T
      · exact htail h hh'

/-- In a unital complex star algebra `R`, if `T` is a star-invariant complex submodule and `M` is a
complex submodule containing the product of every finite list of elements of `T`, then the unital
star subalgebra `StarAlgebra.adjoin ℂ (T : Set R)` is contained in `M`. -/
theorem adjoin_le_of_list_prod_mem {T M : Submodule ℂ R}
    (hT_star : ∀ h ∈ T, star h ∈ T)
    (hprod : ∀ l : List R, (∀ h ∈ l, h ∈ T) → l.prod ∈ M) :
    (_root_.StarAlgebra.adjoin ℂ (T : Set R)).toSubmodule ≤ M := by
  let P : Set R := {x : R | ∃ l : List R, (∀ h ∈ l, h ∈ T) ∧ l.prod = x}
  -- Step 1: The complex span of finite list products from `T` is contained in `M`.
  have hPM : Submodule.span ℂ P ≤ M := by
    rw [Submodule.span_le]
    rintro x ⟨l, hl, rfl⟩
    exact hprod l hl
  -- Step 2: `Submodule.span ℂ P` contains `1` and is closed under multiplication.
  have h1 : (1 : R) ∈ Submodule.span ℂ P :=
    Submodule.subset_span ⟨[], by simp, List.prod_nil⟩
  have hmul : ∀ x ∈ Submodule.span ℂ P, ∀ y ∈ Submodule.span ℂ P,
      x * y ∈ Submodule.span ℂ P := by
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem a ha =>
      rcases ha with ⟨l₁, hl₁, rfl⟩
      induction hy using Submodule.span_induction with
      | mem b hb =>
        rcases hb with ⟨l₂, hl₂, rfl⟩
        refine Submodule.subset_span ⟨l₁ ++ l₂, ?_, List.prod_append⟩
        intro h hh
        rcases List.mem_append.mp hh with ha₁ | ha₂
        · exact hl₁ h ha₁
        · exact hl₂ h ha₂
      | zero => simp
      | add b₁ b₂ _ _ ih₁ ih₂ => rw [mul_add]; exact add_mem ih₁ ih₂
      | smul c b _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
    | zero => simp
    | add a₁ a₂ _ _ ih₁ ih₂ => rw [add_mul]; exact add_mem ih₁ ih₂
    | smul c a _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
  -- Step 3: `Submodule.span ℂ P` is closed under `star` via `TauCeti.star_list_prod`.
  have hstar : ∀ x ∈ Submodule.span ℂ P, star x ∈ Submodule.span ℂ P := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem a ha =>
      rcases ha with ⟨l, hl, rfl⟩
      refine Submodule.subset_span ⟨(l.map star).reverse, ?_, (TauCeti.star_list_prod l).symm⟩
      intro h hh
      rcases List.mem_map.mp (List.mem_reverse.mp hh) with ⟨g, hg, rfl⟩
      exact hT_star g (hl g hg)
    | zero => simp
    | add a b _ _ iha ihb => rw [star_add]; exact add_mem iha ihb
    | smul c a _ ih => rw [star_smul]; exact Submodule.smul_mem _ (star c) ih
  -- Step 4: Induct on `StarAlgebra.adjoin` into `Submodule.span ℂ P ≤ M`.
  intro x hx
  refine hPM ?_
  induction hx using _root_.StarAlgebra.adjoin_induction with
  | mem a ha =>
    refine Submodule.subset_span ⟨[a], ?_, List.prod_singleton⟩
    intro h hh
    rcases List.mem_singleton.mp hh with rfl
    exact ha
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c h1
  | add a b _ _ iha ihb => exact add_mem iha ihb
  | mul a b _ _ iha ihb => exact hmul a iha b ihb
  | star a _ iha => exact hstar a iha

/-- In a unital complex star algebra `R`, if `T, M, M₀` are complex submodules with `T ≤ M`,
`M₀ ≤ M`, `1 ∈ T`, and `T` star-invariant, and `π : R →ₗ[ℂ] R` maps `M` into `T` such that
`hermitianSq h ∈ M` and `(hermitianSq h - π (hermitianSq h)) * f ∈ M₀` for all `h ∈ T` and `f : R`,
then `StarAlgebra.adjoin ℂ (T : Set R)` is contained in `M`. -/
theorem adjoin_le_of_hermitianSq_mem {T M M₀ : Submodule ℂ R} (π : R →ₗ[ℂ] R)
    (hTM : T ≤ M) (hM₀M : M₀ ≤ M) (h1T : (1 : R) ∈ T)
    (hT_star : ∀ h ∈ T, star h ∈ T)
    (hπM : ∀ f ∈ M, π f ∈ T)
    (hsq_mem : ∀ h ∈ T, hermitianSq h ∈ M)
    (hsq_abs : ∀ h ∈ T, ∀ f : R, (hermitianSq h - π (hermitianSq h)) * f ∈ M₀) :
    (_root_.StarAlgebra.adjoin ℂ (T : Set R)).toSubmodule ≤ M :=
  adjoin_le_of_list_prod_mem hT_star
    (list_prod_mem_of_hermitianSq_mem π hTM hM₀M h1T hT_star hπM hsq_mem hsq_abs)

end UnitalStarAlgebra

section SeparationWitnesses

/-- Pair of self-adjoint `2 × 2` complex matrices `u, v` (the Pauli matrices `σ_z` and `σ_x`) whose
squares satisfy `u ^ 2 = 1` and `v ^ 2 = 1` (hence `Commute (u ^ 2) (v ^ 2)`), while `u` and `v` do
not commute, showing that `PaperLib.StarAlgebra.commute_of_commute_selfAdjoint_sq` genuinely
requires quantifying over all self-adjoint elements. -/
theorem exists_selfAdjoint_commute_sq_not_commute :
    ∃ u v : Matrix (Fin 2) (Fin 2) ℂ,
      IsSelfAdjoint u ∧ IsSelfAdjoint v ∧ u ^ 2 = 1 ∧ v ^ 2 = 1 ∧
        Commute (u ^ 2) (v ^ 2) ∧ ¬ Commute u v := by
  let u : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.single 0 0 1 - Matrix.single 1 1 1
  let v : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.single 0 1 1 + Matrix.single 1 0 1
  have hu_sa : IsSelfAdjoint u := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [u, Matrix.star_apply]
  have hv_sa : IsSelfAdjoint v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [v, Matrix.star_apply]
  have hu_sq : u ^ 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, u, Matrix.mul_apply, Fin.sum_univ_two]
  have hv_sq : v ^ 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, v, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨u, v, hu_sa, hv_sa, hu_sq, hv_sq, ?_, ?_⟩
  · rw [hu_sq, hv_sq]
  · intro hcomm
    have h01 : (1 : ℝ) = -1 := by
      simpa [u, v, Matrix.mul_apply, Fin.sum_univ_two] using
        congr_arg Complex.re (congr_fun (congr_fun hcomm.eq 0) 1)
    exact absurd h01 (ne_of_gt (lt_trans (neg_lt_zero.mpr zero_lt_one) zero_lt_one))

/-- Non-commuting `2 × 2` complex matrices `a, b` admitting an index `m : Fin 4` at which
`PaperLib.StarAlgebra.polarizationTerm a b m` is not star-normal, witnessing the contrapositive of
`PaperLib.StarAlgebra.commute_of_isStarNormal_polarizationTerm`. -/
theorem exists_not_commute_and_not_isStarNormal_polarizationTerm :
    ∃ a b : Matrix (Fin 2) (Fin 2) ℂ,
      ¬ Commute a b ∧ ∃ m : Fin 4, ¬ IsStarNormal (polarizationTerm a b m) := by
  let a : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  let b : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  refine ⟨a, b, ?_, 0, ?_⟩
  · intro hcomm
    have h01 := congr_fun (congr_fun hcomm.eq 0) 1
    simp [a, b, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · intro hnorm
    have h11 := congr_fun (congr_fun hnorm.star_comm_self.eq 1) 1
    simp [a, b, polarizationTerm_zero_index, Matrix.mul_apply, Matrix.star_apply,
      Fin.sum_univ_two] at h11

/-- Positive nontrivial witness in the noncommutative complex `*`-algebra
`Matrix (Fin 2) (Fin 2) ℂ`: distinct nonzero diagonal projections `a = E₀₀` and `b = E₁₁` have
star-normal polarization combinations `PaperLib.StarAlgebra.polarizationTerm a b m` for all
`m : Fin 4` and commute. -/
theorem exists_commute_and_isStarNormal_polarizationTerm :
    ∃ a b : Matrix (Fin 2) (Fin 2) ℂ,
      a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
        (∀ m : Fin 4, IsStarNormal (polarizationTerm a b m)) ∧ Commute a b := by
  let a : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  let b : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1
  have hnorm : ∀ m : Fin 4, IsStarNormal (polarizationTerm a b m) := fun m ↦ by
    refine ⟨?_⟩
    rw [commute_iff_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [a, b, polarizationTerm_def, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
        mul_comm]
  refine ⟨a, b, ?_, ?_, ?_, hnorm, commute_of_isStarNormal_polarizationTerm hnorm⟩
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [a] at h00
  · intro h
    have h11 := congr_fun (congr_fun h 1) 1
    simp [b] at h11
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [a, b] at h00

end SeparationWitnesses

end PaperLib.StarAlgebra
