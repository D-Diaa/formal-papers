/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.FieldTheory.RatFunc.Mobius

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Proper Rational Matrices, State-Space Realization, and Isospectral Reduction

Proper rational functions and matrices at infinity, `X⁻¹`-Laurent expansions, state-space
realization, proper-kernel Schur reductions, and Bunimovich--Webb isospectral reduction over
fields `K`.

## Main definitions

* `PaperLib.RatFunc.IsProper`, `PaperLib.RatFunc.IsStrictlyProper`: properness and strict
  properness of rational functions in `RatFunc K` via `intDegree`.
* `PaperLib.RatFunc.involutionInfty`, `PaperLib.RatFunc.toLaurentAtInfty`,
  `PaperLib.RatFunc.evalAtInfty`, `PaperLib.RatFunc.properSubalgebra`: inversion at infinity,
  `X⁻¹`-Laurent series embedding, evaluation at infinity, and the `K`-subalgebra of proper
  rational functions.
* `PaperLib.Matrix.isospectralReductionEval`, `PaperLib.Matrix.properKernelReduction`,
  `PaperLib.Matrix.isospectralReduction`, `PaperLib.Matrix.nestedSubtypeEquiv`: scalar
  isospectral reduction, proper-kernel subset Schur reduction, rational isospectral reduction,
  and nested-subset index equivalence.

## Main results

* `PaperLib.RatFunc.isProper_iff_exists_powerSeries`,
  `PaperLib.RatFunc.isProper_iff_coeff_neg_eq_zero`,
  `PaperLib.RatFunc.isStrictlyProper_iff_isProper_and_evalAtInfty_eq_zero`,
  `PaperLib.RatFunc.evalAtInfty_mul`: power-series and Laurent characterizations of properness and
  multiplicativity of evaluation at infinity.
* `PaperLib.Matrix.isUnit_X_smul_one_sub_of_isProper`,
  `PaperLib.Matrix.isStrictlyProper_inv_X_smul_one_sub_of_isProper`,
  `PaperLib.Matrix.X_smul_one_sub_inv_inv_of_isProper`,
  `PaperLib.Matrix.toLaurentAtInfty_inv_X_smul_one_sub_map_C_coeff_succ`: invertibility, strict
  properness, recovery, and Neumann-series Laurent coefficients of proper-matrix resolvents.
* `PaperLib.Matrix.isProper_entries_iff_exists_realization`,
  `PaperLib.Matrix.isProper_entries_iff_exists_fintype_realization`: state-space realization
  characterizations of proper rational matrices.
* `PaperLib.Matrix.properKernelReduction_resolvent`,
  `PaperLib.Matrix.isospectralReduction_resolvent`,
  `PaperLib.Matrix.properKernelReduction_eq_X_smul_one_sub_inv`,
  `PaperLib.Matrix.properKernelReduction_trans`, `PaperLib.Matrix.isospectralReduction_trans`:
  restricted resolvent identities and transitivity of successive reductions.
* `PaperLib.Matrix.det_X_smul_one_sub_eq_mul_det_isospectralReduction`,
  `PaperLib.Matrix.charpoly_eq_mul_det_isospectralReduction`,
  `PaperLib.Matrix.det_smul_one_sub_eq_mul_det_isospectralReductionEval`,
  `PaperLib.Matrix.isospectralReductionEval_mulVec_of_mulVec_eq`,
  `PaperLib.Matrix.mulVec_eq_smul_iff_isospectralReductionEval_mulVec_eq`,
  `PaperLib.Matrix.existsUnique_mulVec_eq_smul_of_isospectralReductionEval_mulVec_eq`: determinant
  and characteristic-polynomial Schur factorizations and nonlinear eigenvalue reduction.

## References

* L. Bunimovich and B. Webb, *Isospectral Transformations: A New Approach to Analyzing
  Multidimensional Systems and Networks*, Springer Monographs in Mathematics, 2014,
  DOI `10.1007/978-1-4939-1375-6`.
* L. Bunimovich and B. Webb, *Isospectral graph transformations, spectral equivalence, and global
  stability of dynamical networks*, Nonlinearity 25 (2011), no. 1, 211--254,
  DOI `10.1088/0951-7715/25/1/211`.
* T. Kailath, *Linear Systems*, Prentice-Hall, 1980.
* F. Zhang (ed.), *The Schur Complement and Its Applications*, Springer, 2005,
  DOI `10.1007/b105056`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  DOI `10.1017/cbo9781139020411`.
-/

public section

namespace PaperLib

namespace RatFunc

open _root_.RatFunc

section Proper
variable {K : Type*} [Field K]

/-- A rational function `f : RatFunc K` is **proper** (regular at infinity) if `f.intDegree ≤ 0`. -/
def IsProper (f : RatFunc K) : Prop := f.intDegree ≤ 0

theorem isProper_def (f : RatFunc K) : IsProper f ↔ f.intDegree ≤ 0 := by
  unfold IsProper; exact Iff.rfl

/-- Degree characterization of `PaperLib.RatFunc.IsProper`. -/
theorem isProper_iff_intDegree_le_zero (f : RatFunc K) : IsProper f ↔ f.intDegree ≤ 0 :=
  isProper_def f

/-- A rational function `f : RatFunc K` is **strictly proper** if `f = 0` or `f.intDegree < 0`. -/
def IsStrictlyProper (f : RatFunc K) : Prop := f = 0 ∨ f.intDegree < 0

theorem isStrictlyProper_def (f : RatFunc K) :
    IsStrictlyProper f ↔ f = 0 ∨ f.intDegree < 0 := by
  unfold IsStrictlyProper; exact Iff.rfl

theorem IsStrictlyProper.isProper {f : RatFunc K} (hf : IsStrictlyProper f) : IsProper f := by
  rw [isStrictlyProper_def] at hf; rw [isProper_def]
  exact hf.elim (fun h ↦ by simp [h]) le_of_lt

@[simp] theorem isProper_zero : IsProper (0 : RatFunc K) := by simp [isProper_def]

/-- Constant `1` is a proper rational function. -/
@[simp] theorem isProper_one : IsProper (1 : RatFunc K) := by simp [isProper_def]

@[simp] theorem isProper_C (c : K) : IsProper (C c) := by simp [isProper_def]

@[simp] theorem isStrictlyProper_zero : IsStrictlyProper (0 : RatFunc K) :=
  (isStrictlyProper_def _).mpr (Or.inl rfl)

/-- `X⁻¹` is strictly proper. -/
@[simp] theorem isStrictlyProper_X_inv : IsStrictlyProper (X⁻¹ : RatFunc K) :=
  (isStrictlyProper_def _).mpr (Or.inr (by simp))

/-- Indeterminate `X` is not proper. -/
@[simp] theorem not_isProper_X : ¬ IsProper (X : RatFunc K) := by simp [isProper_def]

/-- Constant `1` is proper but not strictly proper. -/
@[simp] theorem not_isStrictlyProper_one : ¬ IsStrictlyProper (1 : RatFunc K) := by
  simp [isStrictlyProper_def]

variable (K) in
/-- The `K`-algebra involution of `RatFunc K` sending `X` to `X⁻¹`. -/
noncomputable def involutionInfty : RatFunc K ≃ₐ[K] RatFunc K := branchPointAut K (Equiv.swap 0 2)

theorem involutionInfty_def : involutionInfty K = branchPointAut K (Equiv.swap 0 2) := by
  unfold involutionInfty; rfl

@[simp, grind =] theorem involutionInfty_X : involutionInfty K X = X⁻¹ := by
  rw [involutionInfty_def, branchPointAut_swap_zero_two_X]

@[simp, grind =] theorem involutionInfty_C (c : K) : involutionInfty K (C c) = C c :=
  algebraMap_eq_C (K := K) ▸ AlgEquiv.commutes (involutionInfty K) c

@[simp, grind =] theorem involutionInfty_involutionInfty (f : RatFunc K) :
    involutionInfty K (involutionInfty K f) = f := by
  rw [involutionInfty_def]
  exact DFunLike.congr_fun (show branchPointAut K (Equiv.swap 0 2) *
    branchPointAut K (Equiv.swap 0 2) = 1 by rw [← map_mul, Equiv.swap_mul_self, map_one]) f

@[simp] theorem involutionInfty_symm : (involutionInfty K).symm = involutionInfty K :=
  AlgEquiv.ext fun f ↦ (involutionInfty K).injective (by simp)

@[grind =] theorem involutionInfty_X_inv : involutionInfty K (X⁻¹) = X := by
  rw [map_inv₀, involutionInfty_X, inv_inv]

private theorem algebraMap_ratFunc_laurent_C (c : K) :
    algebraMap (RatFunc K) (LaurentSeries K) (C c) = HahnSeries.C c := by
  have h := (coe_coe (Polynomial.C c)).symm; rw [Polynomial.coe_C, PowerSeries.coe_C] at h
  simpa [coePolynomial, algebraMap_C] using h

variable (K) in
/-- Formal Laurent series expansion `RatFunc K →ₐ[K] LaurentSeries K` in `X⁻¹` at infinity. -/
noncomputable def toLaurentAtInfty : RatFunc K →ₐ[K] LaurentSeries K where
  toRingHom := (algebraMap (RatFunc K) (LaurentSeries K)).comp (involutionInfty K).toRingHom
  commutes' c := by
    change algebraMap _ _ (involutionInfty K (algebraMap K _ c)) = algebraMap K _ c
    rw [algebraMap_eq_C, involutionInfty_C, algebraMap_ratFunc_laurent_C]
    exact (HahnSeries.ofPowerSeries_C (Γ := ℤ) c).symm

theorem toLaurentAtInfty_def (f : RatFunc K) :
    toLaurentAtInfty K f = algebraMap (RatFunc K) (LaurentSeries K) (involutionInfty K f) := by
  unfold toLaurentAtInfty; rfl

theorem toLaurentAtInfty_injective : Function.Injective (toLaurentAtInfty K) := by
  intro f g h
  rw [toLaurentAtInfty_def, toLaurentAtInfty_def] at h
  exact (involutionInfty K).injective ((algebraMap (RatFunc K) (LaurentSeries K)).injective h)

@[simp, grind =] theorem toLaurentAtInfty_X :
    toLaurentAtInfty K X = HahnSeries.single (-1 : ℤ) (1 : K) := by
  rw [toLaurentAtInfty_def, involutionInfty_X, map_inv₀]
  change ((X : RatFunc K) : LaurentSeries K)⁻¹ = _; rw [coe_X, HahnSeries.inv_single, inv_one]

@[grind =] theorem toLaurentAtInfty_X_inv :
    toLaurentAtInfty K (X⁻¹) = HahnSeries.single (1 : ℤ) (1 : K) :=
  (toLaurentAtInfty_def _).trans (by rw [involutionInfty_X_inv]; exact coe_X)

@[simp, grind =] theorem toLaurentAtInfty_C (c : K) : toLaurentAtInfty K (C c) = HahnSeries.C c :=
  by rw [toLaurentAtInfty_def, involutionInfty_C, algebraMap_ratFunc_laurent_C]

/-- Evaluation at infinity, defined as `(toLaurentAtInfty K f).coeff 0`. -/
noncomputable def evalAtInfty (f : RatFunc K) : K := (toLaurentAtInfty K f).coeff 0

theorem evalAtInfty_def (f : RatFunc K) : evalAtInfty f = (toLaurentAtInfty K f).coeff 0 := by
  unfold evalAtInfty; rfl

@[simp, grind =] theorem evalAtInfty_zero : evalAtInfty (0 : RatFunc K) = 0 := by
  simp [evalAtInfty_def]

@[simp, grind =] theorem evalAtInfty_one : evalAtInfty (1 : RatFunc K) = 1 := by
  simp [evalAtInfty_def]

@[simp, grind =] theorem evalAtInfty_C (c : K) : evalAtInfty (C c) = c := by simp [evalAtInfty_def]

@[simp, grind =] theorem evalAtInfty_X_inv : evalAtInfty (X⁻¹ : RatFunc K) = 0 := by
  simp [evalAtInfty_def]

@[simp, grind =] theorem evalAtInfty_add (f g : RatFunc K) :
    evalAtInfty (f + g) = evalAtInfty f + evalAtInfty g := by simp [evalAtInfty_def]

@[simp, grind =] theorem evalAtInfty_neg (f : RatFunc K) : evalAtInfty (-f) = -evalAtInfty f := by
  simp [evalAtInfty_def]

@[simp, grind =] theorem evalAtInfty_sub (f g : RatFunc K) :
    evalAtInfty (f - g) = evalAtInfty f - evalAtInfty g := by simp [evalAtInfty_def]

@[simp, grind =] theorem evalAtInfty_smul (c : K) (f : RatFunc K) :
    evalAtInfty (c • f) = c * evalAtInfty f := by
  rw [evalAtInfty_def, smul_eq_C_mul, map_mul, toLaurentAtInfty_C, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, smul_eq_mul, evalAtInfty_def]

private theorem toLaurentAtInfty_eq_single_mul_unit {f : RatFunc K} (hf : f ≠ 0) :
    ∃ u : (PowerSeries K)ˣ, toLaurentAtInfty K f =
      HahnSeries.single (-f.intDegree) (1 : K) * HahnSeries.ofPowerSeries ℤ K (u : PowerSeries K) :=
  by
  have hpolyMap : ∀ p : Polynomial K, toLaurentAtInfty K (algebraMap (Polynomial K) (RatFunc K) p) =
      HahnSeries.single (-(p.natDegree : ℤ)) (1 : K) *
        HahnSeries.ofPowerSeries ℤ K (p.reverse : PowerSeries K) := fun p ↦ by
    have : Invertible (X : RatFunc K) := invertibleOfNonzero X_ne_zero
    let φ : Polynomial K →ₐ[K] RatFunc K := IsScalarTower.toAlgHom K (Polynomial K) (RatFunc K)
    have hrev := Polynomial.eval₂_reflect_mul_pow (algebraMap K (RatFunc K)) (X : RatFunc K)
      p.natDegree (p.reflect p.natDegree) (Polynomial.reverse_natDegree_le p)
    rw [invOf_eq_inv X, Polynomial.reflect_reflect,
      ← show ((involutionInfty K).toAlgHom.comp φ) Polynomial.X = X⁻¹ by simp [φ, algebraMap_X],
      Polynomial.eval₂_algebraMap_X p ((involutionInfty K).toAlgHom.comp φ),
      show Polynomial.eval₂ (algebraMap K (RatFunc K)) X (p.reflect p.natDegree) = φ p.reverse from
        (show φ Polynomial.X = X from algebraMap_X) ▸ Polynomial.eval₂_algebraMap_X p.reverse φ]
      at hrev
    have h := congrArg (algebraMap (RatFunc K) (LaurentSeries K)) hrev
    simp only [φ, map_mul, map_pow, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
      AlgEquiv.coe_toAlgHom] at h
    rw [show algebraMap (RatFunc K) (LaurentSeries K) (X : RatFunc K) =
        HahnSeries.single (1 : ℤ) (1 : K) from coe_X, show algebraMap (RatFunc K) (LaurentSeries K)
        (algebraMap (Polynomial K) (RatFunc K) p.reverse) =
        HahnSeries.ofPowerSeries ℤ K (p.reverse : PowerSeries K) from (coe_coe p.reverse).symm,
      show (HahnSeries.single (1 : ℤ) (1 : K)) ^ p.natDegree =
        HahnSeries.single (p.natDegree : ℤ) (1 : K) by simp] at h
    have hmul := congrArg (· * HahnSeries.single (-(p.natDegree : ℤ)) (1 : K)) h
    simp only [mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, mul_one] at hmul
    rw [← HahnSeries.C_apply, map_one, mul_one, mul_comm] at hmul; exact hmul
  have hrev : ∀ {p : Polynomial K}, p ≠ 0 → IsUnit (p.reverse : PowerSeries K) := fun hp ↦ by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
      Polynomial.coeff_coe, Polynomial.coeff_zero_reverse]
    exact isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
  obtain ⟨u₁, hu₁⟩ := hrev (num_ne_zero hf); obtain ⟨u₂, hu₂⟩ := hrev f.denom_ne_zero
  refine ⟨u₁ * u₂⁻¹, ?_⟩; nth_rw 1 [(num_div_denom f).symm]
  rw [map_div₀, hpolyMap, hpolyMap, ← hu₁, ← hu₂, Units.val_mul, map_mul, div_eq_mul_inv, mul_inv,
    HahnSeries.inv_single, inv_one, neg_neg, show (HahnSeries.ofPowerSeries ℤ K
      (u₂ : PowerSeries K))⁻¹ = HahnSeries.ofPowerSeries ℤ K ((u₂⁻¹ : (PowerSeries K)ˣ) : _) from
      inv_eq_of_mul_eq_one_right (by rw [← map_mul, Units.mul_inv, map_one]),
    ← show HahnSeries.single (-(f.num.natDegree : ℤ)) (1 : K) *
      HahnSeries.single (f.denom.natDegree : ℤ) (1 : K) = HahnSeries.single (-f.intDegree) (1 : K)
      by rw [HahnSeries.single_mul_single, mul_one, intDegree]
         exact congrArg (fun z ↦ HahnSeries.single z (1 : K)) (by ring)]; ring

/-- Proper rational functions are those whose Laurent series at infinity lies in `PowerSeries K`. -/
theorem isProper_iff_exists_powerSeries (f : RatFunc K) :
    IsProper f ↔ ∃ F : PowerSeries K, HahnSeries.ofPowerSeries ℤ K F = toLaurentAtInfty K f := by
  by_cases hf : f = 0
  · subst hf; exact ⟨fun _ ↦ ⟨0, by simp⟩, fun _ ↦ isProper_zero⟩
  obtain ⟨u, hu⟩ := toLaurentAtInfty_eq_single_mul_unit hf
  refine ⟨fun hprop ↦ ?_, fun ⟨F, hF⟩ ↦ ?_⟩
  · rw [isProper_def] at hprop
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hprop)
    exact ⟨PowerSeries.X ^ k * (u : PowerSeries K), by
      rw [map_mul, map_pow, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow, nsmul_eq_mul,
        mul_one, one_pow, ← hk, hu]⟩
  · by_contra hnot; rw [isProper_def] at hnot
    have hneg : -f.intDegree < 0 := neg_lt_zero.mpr (lt_of_not_ge hnot)
    have hc1 : (toLaurentAtInfty K f).coeff (-f.intDegree) = 0 := by
      rw [← hF, PowerSeries.coeff_coe, ite_eq_left_iff]; exact fun h ↦ absurd hneg h
    rw [hu] at hc1; nth_rw 2 [show (-f.intDegree : ℤ) = 0 + (-f.intDegree) by ring] at hc1
    rw [HahnSeries.coeff_single_mul_add, one_mul] at hc1
    change ((u : PowerSeries K) : LaurentSeries K).coeff (0 : ℕ) = 0 at hc1
    rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff] at hc1
    exact (PowerSeries.isUnit_iff_constantCoeff.mp u.isUnit).ne_zero hc1

/-- Properness is equivalent to vanishing of all negative-degree Laurent coefficients. -/
theorem isProper_iff_coeff_neg_eq_zero (f : RatFunc K) :
    IsProper f ↔ ∀ n : ℤ, n < 0 → (toLaurentAtInfty K f).coeff n = 0 := by
  rw [isProper_iff_exists_powerSeries]
  refine ⟨fun ⟨F, hF⟩ n hn ↦ by rw [← hF, PowerSeries.coeff_coe]; simp [hn],
    fun h ↦ ⟨PowerSeries.mk fun k ↦ (toLaurentAtInfty K f).coeff k, ?_⟩⟩
  ext n; rw [PowerSeries.coeff_coe]; split_ifs with hn
  · exact (h n hn).symm
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.mp hn)]

/-- Strict properness is equivalent to properness plus `evalAtInfty f = 0`. -/
theorem isStrictlyProper_iff_isProper_and_evalAtInfty_eq_zero (f : RatFunc K) :
    IsStrictlyProper f ↔ IsProper f ∧ evalAtInfty f = 0 := by
  by_cases hf : f = 0
  · subst hf; simp
  obtain ⟨u, hu⟩ := toLaurentAtInfty_eq_single_mul_unit hf
  have hu0 := (PowerSeries.isUnit_iff_constantCoeff.mp u.isUnit).ne_zero
  refine ⟨fun hsp ↦ ⟨hsp.isProper, ?_⟩, fun ⟨hprop, hev⟩ ↦ (isStrictlyProper_def _).mpr (Or.inr ?_)⟩
  · rw [isStrictlyProper_def] at hsp
    rw [evalAtInfty_def, hu, show (0 : ℤ) = f.intDegree + (-f.intDegree) by ring,
      HahnSeries.coeff_single_mul_add, one_mul]
    change ((u : PowerSeries K) : LaurentSeries K).coeff f.intDegree = 0
    rw [PowerSeries.coeff_coe]; simp [hsp.resolve_left hf]
  · rw [isProper_def] at hprop
    refine (lt_or_eq_of_le hprop).resolve_right fun heq ↦ hu0 ?_
    rw [evalAtInfty_def, hu, heq, neg_zero] at hev
    nth_rw 2 [show (0 : ℤ) = 0 + 0 from rfl] at hev
    rw [HahnSeries.coeff_single_mul_add, one_mul] at hev
    change ((u : PowerSeries K) : LaurentSeries K).coeff (0 : ℕ) = 0 at hev
    rwa [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff] at hev

/-- Strict properness is equivalent to vanishing of nonpositive-degree Laurent coefficients. -/
theorem isStrictlyProper_iff_coeff_nonpos_eq_zero (f : RatFunc K) :
    IsStrictlyProper f ↔ ∀ n : ℤ, n ≤ 0 → (toLaurentAtInfty K f).coeff n = 0 := by
  rw [isStrictlyProper_iff_isProper_and_evalAtInfty_eq_zero, isProper_iff_coeff_neg_eq_zero,
    evalAtInfty_def]
  exact ⟨fun ⟨hneg, h0⟩ n hn ↦ (lt_or_eq_of_le hn).elim (hneg n) (· ▸ h0),
    fun h ↦ ⟨fun n hn ↦ h n hn.le, h 0 le_rfl⟩⟩

theorem IsProper.add {f g : RatFunc K} (hf : IsProper f) (hg : IsProper g) :
    IsProper (f + g) := by
  by_cases h0 : f + g = 0
  · simp [h0]
  · rw [isProper_def] at hf hg ⊢; exact (intDegree_add_le h0).trans (max_le hf hg)

theorem IsProper.neg {f : RatFunc K} (hf : IsProper f) : IsProper (-f) := by
  simpa [isProper_def] using hf

theorem IsProper.sub {f g : RatFunc K} (hf : IsProper f) (hg : IsProper g) : IsProper (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem IsProper.mul {f g : RatFunc K} (hf : IsProper f) (hg : IsProper g) :
    IsProper (f * g) := by
  by_cases hf0 : f = 0
  · simp [hf0]
  · by_cases hg0 : g = 0
    · simp [hg0]
    · rw [isProper_def] at hf hg ⊢; rw [intDegree_mul hf0 hg0]; exact add_nonpos hf hg

theorem IsProper.smul (c : K) {f : RatFunc K} (hf : IsProper f) : IsProper (c • f) :=
  smul_eq_C_mul c f ▸ (isProper_C c).mul hf

/-- Multiplicativity of `evalAtInfty` on proper rational functions. -/
theorem evalAtInfty_mul {f g : RatFunc K} (hf : IsProper f) (hg : IsProper g) :
    evalAtInfty (f * g) = evalAtInfty f * evalAtInfty g := by
  rcases (isProper_iff_exists_powerSeries f).mp hf, (isProper_iff_exists_powerSeries g).mp hg with
    ⟨⟨F, hF⟩, ⟨G, hG⟩⟩
  rw [evalAtInfty_def, evalAtInfty_def, evalAtInfty_def, map_mul, ← hF, ← hG,
    ← (HahnSeries.ofPowerSeries ℤ K).map_mul]
  change ((F * G : PowerSeries K) : LaurentSeries K).coeff (0 : ℕ) =
    ((F : PowerSeries K) : LaurentSeries K).coeff (0 : ℕ) *
      ((G : PowerSeries K) : LaurentSeries K).coeff (0 : ℕ)
  simp only [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff]
  exact map_mul PowerSeries.constantCoeff F G

theorem IsProper.sub_C_evalAtInfty {f : RatFunc K} (hf : IsProper f) :
    IsStrictlyProper (f - C (evalAtInfty f)) :=
  (isStrictlyProper_iff_isProper_and_evalAtInfty_eq_zero _).mpr ⟨hf.sub (isProper_C _), by simp⟩

theorem IsStrictlyProper.add {f g : RatFunc K} (hf : IsStrictlyProper f)
    (hg : IsStrictlyProper g) : IsStrictlyProper (f + g) := by
  rw [isStrictlyProper_iff_isProper_and_evalAtInfty_eq_zero] at hf hg ⊢
  exact ⟨hf.1.add hg.1, by simp [hf.2, hg.2]⟩

theorem IsProper.mul_strictlyProper {f g : RatFunc K} (hf : IsProper f)
    (hg : IsStrictlyProper g) : IsStrictlyProper (f * g) := by
  rw [isStrictlyProper_iff_isProper_and_evalAtInfty_eq_zero] at hg ⊢
  exact ⟨hf.mul hg.1, by rw [evalAtInfty_mul hf hg.1, hg.2, mul_zero]⟩

theorem IsStrictlyProper.mul_proper {f g : RatFunc K} (hf : IsStrictlyProper f)
    (hg : IsProper g) : IsStrictlyProper (f * g) := mul_comm f g ▸ hg.mul_strictlyProper hf

variable (K) in
/-- The `K`-subalgebra of proper rational functions in `RatFunc K`. -/
noncomputable def properSubalgebra : Subalgebra K (RatFunc K) where
  carrier := {f : RatFunc K | IsProper f}
  mul_mem' hf hg := hf.mul hg
  one_mem' := isProper_one
  add_mem' hf hg := hf.add hg
  zero_mem' := isProper_zero
  algebraMap_mem' c := algebraMap_eq_C (K := K) ▸ isProper_C c

@[simp, grind =] theorem mem_properSubalgebra_iff (f : RatFunc K) :
    f ∈ properSubalgebra K ↔ IsProper f := by
  unfold properSubalgebra; exact Iff.rfl

theorem isProper_sum {α : Type*} (s : Finset α) (f : α → RatFunc K)
    (hf : ∀ a ∈ s, IsProper (f a)) : IsProper (∑ a ∈ s, f a) :=
  (properSubalgebra K).sum_mem hf

theorem isStrictlyProper_sum {α : Type*} (s : Finset α) (f : α → RatFunc K)
    (hf : ∀ a ∈ s, IsStrictlyProper (f a)) : IsStrictlyProper (∑ a ∈ s, f a) :=
  (isStrictlyProper_iff_isProper_and_evalAtInfty_eq_zero _).mpr
    ⟨isProper_sum s f fun a ha ↦ (hf a ha).isProper, by
      rw [evalAtInfty_def, map_sum, HahnSeries.coeff_sum]
      exact Finset.sum_eq_zero fun a ha ↦
        ((isStrictlyProper_iff_isProper_and_evalAtInfty_eq_zero _).mp (hf a ha)).2⟩
end Proper
end RatFunc

namespace Matrix
open _root_.Matrix
open _root_.RatFunc (X C)
open PaperLib.RatFunc
section ProperPencil
variable {K : Type*} [Field K]

theorem isProper_mul {ι κ μ : Type*} [Fintype κ] {A : Matrix ι κ (RatFunc K)}
    {B : Matrix κ μ (RatFunc K)} (hA : ∀ i k, RatFunc.IsProper (A i k))
    (hB : ∀ k j, RatFunc.IsProper (B k j)) (i : ι) (j : μ) :
    RatFunc.IsProper ((A * B) i j) :=
  RatFunc.isProper_sum Finset.univ _ fun k _ ↦ (hA i k).mul (hB k j)

theorem isStrictlyProper_mul_right {ι κ μ : Type*} [Fintype κ] {A : Matrix ι κ (RatFunc K)}
    {B : Matrix κ μ (RatFunc K)} (hA : ∀ i k, RatFunc.IsProper (A i k))
    (hB : ∀ k j, RatFunc.IsStrictlyProper (B k j)) (i : ι) (j : μ) :
    RatFunc.IsStrictlyProper ((A * B) i j) :=
  RatFunc.isStrictlyProper_sum Finset.univ _ fun k _ ↦ (hA i k).mul_strictlyProper (hB k j)

theorem isStrictlyProper_mul_left {ι κ μ : Type*} [Fintype κ] {A : Matrix ι κ (RatFunc K)}
    {B : Matrix κ μ (RatFunc K)} (hA : ∀ i k, RatFunc.IsStrictlyProper (A i k))
    (hB : ∀ k j, RatFunc.IsProper (B k j)) (i : ι) (j : μ) :
    RatFunc.IsStrictlyProper ((A * B) i j) :=
  RatFunc.isStrictlyProper_sum Finset.univ _ fun k _ ↦ (hA i k).mul_proper (hB k j)

section SquarePencil
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem isUnit_one_sub_X_smul_ps (Mps : Matrix ι ι (PowerSeries K)) :
    IsUnit (1 - (PowerSeries.X : PowerSeries K) • Mps) := by
  rw [isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det,
    show PowerSeries.constantCoeff.mapMatrix (1 - (PowerSeries.X : PowerSeries K) • Mps) = 1 by
      ext i j; by_cases h : i = j
      · subst h; simp
      · simp [one_apply_ne h], det_one]
  exact isUnit_one

private theorem map_inv_X_smul_one_sub_toLaurent (M : Matrix ι ι (RatFunc K))
    (Mps : Matrix ι ι (PowerSeries K))
    (hMps : ∀ i j, HahnSeries.ofPowerSeries ℤ K (Mps i j) = RatFunc.toLaurentAtInfty K (M i j)) :
    IsUnit ((X : RatFunc K) • (1 : Matrix ι ι (RatFunc K)) - M) ∧
      (((X : RatFunc K) • (1 : Matrix ι ι (RatFunc K)) - M)⁻¹).map (RatFunc.toLaurentAtInfty K) =
        ((PowerSeries.X : PowerSeries K) • (1 - (PowerSeries.X : PowerSeries K) • Mps)⁻¹).map
          (HahnSeries.ofPowerSeries ℤ K) := by
  set P : Matrix ι ι (RatFunc K) := (X : RatFunc K) • 1 - M
  set Q : Matrix ι ι (PowerSeries K) := 1 - (PowerSeries.X : PowerSeries K) • Mps
  have hQdet := (isUnit_iff_isUnit_det Q).mp (isUnit_one_sub_X_smul_ps Mps)
  have hsing : HahnSeries.single (-1 : ℤ) (1 : K) * HahnSeries.single (1 : ℤ) (1 : K) = 1 := by
    rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one, ← HahnSeries.C_apply,
      HahnSeries.C_one]
  have hPQ : P.map (RatFunc.toLaurentAtInfty K) =
      HahnSeries.single (-1 : ℤ) (1 : K) • Q.map (HahnSeries.ofPowerSeries ℤ K) := by
    ext i j; simp only [P, Q, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      map_sub, map_mul, RatFunc.toLaurentAtInfty_X, HahnSeries.ofPowerSeries_X, hMps]
    by_cases h : i = j
    · subst h; simp only [one_apply_eq, map_one, mul_one, mul_sub]; rw [← mul_assoc, hsing, one_mul]
    · simp only [one_apply_ne h, map_zero, mul_zero, zero_sub, mul_neg]
      rw [← mul_assoc, hsing, one_mul]
  have hPunit : IsUnit P := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet0
    have h0 : (P.map (RatFunc.toLaurentAtInfty K)).det = 0 := by
      change ((RatFunc.toLaurentAtInfty K).toRingHom.mapMatrix P).det = 0
      rw [← RingHom.map_det, hdet0, map_zero]
    rw [hPQ, det_smul, show (Q.map (HahnSeries.ofPowerSeries ℤ K)).det =
      HahnSeries.ofPowerSeries ℤ K Q.det from (RingHom.map_det _ Q).symm] at h0
    exact mul_ne_zero (pow_ne_zero _ (by simp))
      ((hQdet.map (HahnSeries.ofPowerSeries ℤ K)).ne_zero) h0
  have hPinv : P⁻¹.map (RatFunc.toLaurentAtInfty K) * P.map (RatFunc.toLaurentAtInfty K) = 1 := by
    rw [← Matrix.map_mul, nonsing_inv_mul P ((isUnit_iff_isUnit_det P).mp hPunit),
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hright : P.map (RatFunc.toLaurentAtInfty K) *
      ((PowerSeries.X : PowerSeries K) • Q⁻¹).map (HahnSeries.ofPowerSeries ℤ K) = 1 := by
    rw [hPQ, show ((PowerSeries.X : PowerSeries K) • Q⁻¹).map (HahnSeries.ofPowerSeries ℤ K) =
        HahnSeries.single (1 : ℤ) (1 : K) • Q⁻¹.map (HahnSeries.ofPowerSeries ℤ K) by
        ext; simp [HahnSeries.ofPowerSeries_X], Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsing,
      one_smul, ← Matrix.map_mul, mul_nonsing_inv Q hQdet,
      Matrix.map_one _ (map_zero _) (map_one _)]
  exact ⟨hPunit, by rw [← Matrix.mul_one (P⁻¹.map _), ← hright, ← Matrix.mul_assoc, hPinv,
    Matrix.one_mul]⟩

/-- For any proper square rational matrix `M`, `RatFunc.X • 1 - M` is invertible (`IsUnit`). -/
theorem isUnit_X_smul_one_sub_of_isProper {M : Matrix ι ι (RatFunc K)}
    (hM : ∀ i j, RatFunc.IsProper (M i j)) :
    IsUnit ((X : RatFunc K) • (1 : Matrix ι ι (RatFunc K)) - M) := by
  choose Mps hMps using fun i j ↦ (RatFunc.isProper_iff_exists_powerSeries (M i j)).mp (hM i j)
  exact (map_inv_X_smul_one_sub_toLaurent M Mps hMps).1

/-- Every entry of `(RatFunc.X • 1 - M)⁻¹` is strictly proper whenever `M` is proper. -/
theorem isStrictlyProper_inv_X_smul_one_sub_of_isProper {M : Matrix ι ι (RatFunc K)}
    (hM : ∀ i j, RatFunc.IsProper (M i j)) (i j : ι) :
    RatFunc.IsStrictlyProper ((((X : RatFunc K) • (1 : Matrix ι ι (RatFunc K)) - M)⁻¹) i j) := by
  choose Mps hMps using fun a b ↦ (RatFunc.isProper_iff_exists_powerSeries (M a b)).mp (hM a b)
  have hentry := congrArg (fun N ↦ N i j) (map_inv_X_smul_one_sub_toLaurent M Mps hMps).2
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hentry
  rw [RatFunc.isStrictlyProper_iff_isProper_and_evalAtInfty_eq_zero,
    RatFunc.isProper_iff_exists_powerSeries, RatFunc.evalAtInfty_def]
  refine ⟨⟨_, hentry.symm⟩, ?_⟩; rw [hentry]
  change ((PowerSeries.X * _ : PowerSeries K) : LaurentSeries K).coeff (0 : ℕ) = 0
  rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    PowerSeries.constantCoeff_X, zero_mul]

/-- Every entry of `(RatFunc.X • 1 - M)⁻¹` is proper whenever `M` is proper. -/
theorem isProper_inv_X_smul_one_sub_of_isProper {M : Matrix ι ι (RatFunc K)}
    (hM : ∀ i j, RatFunc.IsProper (M i j)) (i j : ι) :
    RatFunc.IsProper ((((X : RatFunc K) • (1 : Matrix ι ι (RatFunc K)) - M)⁻¹) i j) :=
  (isStrictlyProper_inv_X_smul_one_sub_of_isProper hM i j).isProper

/-- Recovering a proper rational matrix `M` from its resolvent `H = (RatFunc.X • 1 - M)⁻¹`. -/
theorem X_smul_one_sub_inv_inv_of_isProper {M : Matrix ι ι (RatFunc K)}
    (hM : ∀ i j, RatFunc.IsProper (M i j)) :
    (X : RatFunc K) • 1 - (((X : RatFunc K) • 1 - M)⁻¹)⁻¹ = M := by
  cases (isUnit_X_smul_one_sub_of_isProper hM).nonempty_invertible
  rw [inv_inv_of_invertible, sub_sub_cancel]

/-- Neumann-series Laurent coefficient expansion of `(RatFunc.X • 1 - D.map RatFunc.C)⁻¹`. -/
theorem toLaurentAtInfty_inv_X_smul_one_sub_map_C_coeff_succ (D : Matrix ι ι K) (i j : ι)
    (k : ℕ) : (RatFunc.toLaurentAtInfty K ((((X : RatFunc K) • 1 - D.map C)⁻¹) i j)).coeff
      ((k + 1 : ℕ) : ℤ) = (D ^ k) i j := by
  let Mps : Matrix ι ι (PowerSeries K) := D.map PowerSeries.C
  have hMps : ∀ a b, HahnSeries.ofPowerSeries ℤ K (Mps a b) =
      RatFunc.toLaurentAtInfty K ((D.map C) a b) := fun a b ↦ by
    simp [Mps, HahnSeries.ofPowerSeries_C]
  set Q : Matrix ι ι (PowerSeries K) := 1 - (PowerSeries.X : PowerSeries K) • Mps
  let S : Matrix ι ι (PowerSeries K) := of fun a b ↦ PowerSeries.mk fun n ↦ (D ^ n) a b
  have hQS : Q * S = 1 := by
    ext a b n; rw [Matrix.mul_apply, map_sum]; cases n with
    | zero =>
      simp only [Q, S, Mps, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, of_apply,
        smul_eq_mul, sub_mul, map_sub, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        PowerSeries.constantCoeff_X, zero_mul, sub_zero, PowerSeries.constantCoeff_mk]
      rw [Finset.sum_eq_single a (fun c _ hca ↦ by simp [one_apply_ne (Ne.symm hca)])
        (fun ha ↦ absurd (Finset.mem_univ a) ha)]
      by_cases hab : a = b
      · subst hab; simp [pow_zero]
      · simp [one_apply_ne hab, pow_zero]
    | succ m =>
      have h1 : PowerSeries.coeff (m + 1) ((1 : Matrix ι ι (PowerSeries K)) a b) = 0 := by
        by_cases hab : a = b
        · subst hab; simp
        · simp [one_apply_ne hab]
      have hterm : ∀ c, PowerSeries.coeff (m + 1) (Q a c * S c b) =
          (if a = c then (D ^ (m + 1)) c b else 0) - D a c * (D ^ m) c b := fun c ↦ by
        simp only [Q, S, Mps, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, of_apply,
          smul_eq_mul, sub_mul, map_sub, mul_assoc, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
        by_cases hac : a = c
        · subst hac; simp [PowerSeries.coeff_mk]
        · simp [one_apply_ne hac, hac]
      simp only [h1, hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [← Matrix.mul_apply, ← pow_succ', sub_self]
  have hentry := congrArg (fun N ↦ N i j) (map_inv_X_smul_one_sub_toLaurent (D.map C) Mps hMps).2
  have hQu := (isUnit_iff_isUnit_det Q).mp (isUnit_one_sub_X_smul_ps Mps)
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hentry
  rw [hentry, show (1 - (PowerSeries.X : PowerSeries K) • Mps) = Q from rfl,
    show Q⁻¹ = S by rw [← Matrix.mul_one Q⁻¹, ← hQS, ← Matrix.mul_assoc, nonsing_inv_mul Q hQu,
      Matrix.one_mul]]
  change ((PowerSeries.X * S i j : PowerSeries K) : LaurentSeries K).coeff (k + 1 : ℕ) = _
  rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_succ_X_mul]; simp [S]
end SquarePencil
end ProperPencil

section Realization
universe v
variable {K : Type*} [Field K]

/-- Every matrix in finite-dimensional state-space realization form has proper entries. -/
theorem isProper_entries_of_realization {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M₀ : Matrix ι ι K) (B : Matrix ι κ K) (C_mat : Matrix κ ι K) (D : Matrix κ κ K) (i j : ι) :
    RatFunc.IsProper
      ((M₀.map C + B.map C * ((X : RatFunc K) • 1 - D.map C)⁻¹ * C_mat.map C) i j) :=
  (RatFunc.isProper_C (M₀ i j)).add (isProper_mul (isProper_mul
    (fun a b ↦ RatFunc.isProper_C (B a b)) (isProper_inv_X_smul_one_sub_of_isProper
      fun c d ↦ RatFunc.isProper_C (D c d))) (fun a b ↦ RatFunc.isProper_C (C_mat a b)) i j)

private theorem realization_reindex {ι κ μ : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ]
    [DecidableEq μ] (e : κ ≃ μ) (M₀ : Matrix ι ι K) (B : Matrix ι κ K) (C_mat : Matrix κ ι K)
    (D : Matrix κ κ K) :
    M₀.map C + B.map C * ((X : RatFunc K) • 1 - D.map C)⁻¹ * C_mat.map C =
      M₀.map C + (B.submatrix id e.symm).map C *
        ((X : RatFunc K) • 1 - (D.submatrix e.symm e.symm).map C)⁻¹ *
        (C_mat.submatrix e.symm id).map C := by
  congr 1; rw [show ((X : RatFunc K) • (1 : Matrix μ μ _) - (D.submatrix e.symm e.symm).map C) =
      ((X : RatFunc K) • (1 : Matrix κ κ _) - D.map C).submatrix e.symm e.symm by
      ext a b; by_cases h : a = b
      · subst h; simp
      · simp [h, e.symm.injective.ne h], inv_submatrix_equiv _ e.symm e.symm]
  ext i j; simp only [Matrix.mul_apply, Matrix.map_apply, submatrix_apply, id_eq]
  rw [← e.symm.sum_comp]; exact Finset.sum_congr rfl fun a _ ↦ by rw [← e.symm.sum_comp]

/-- Reindexing an arbitrary finite-index state-space realization to `Fin (Fintype.card κ)`. -/
theorem exists_realization_fin_of_fintype {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M₀ : Matrix ι ι K) (B : Matrix ι κ K) (C_mat : Matrix κ ι K) (D : Matrix κ κ K) :
    ∃ (B' : Matrix ι (Fin (Fintype.card κ)) K) (C' : Matrix (Fin (Fintype.card κ)) ι K)
      (D' : Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card κ)) K),
      M₀.map C + B.map C * ((X : RatFunc K) • 1 - D.map C)⁻¹ * C_mat.map C =
        M₀.map C + B'.map C * ((X : RatFunc K) • 1 - D'.map C)⁻¹ * C'.map C :=
  ⟨_, _, _, realization_reindex (Fintype.equivFin κ) M₀ B C_mat D⟩

private def companionMat {d : ℕ} (q : Polynomial K) : Matrix (Fin d) (Fin d) K :=
  of fun a b ↦ if a.val + 1 < d then (if a.val + 1 = b.val then 1 else 0) else -q.coeff b.val

private theorem companion_single_realization {ι : Type*} [DecidableEq ι] (i₀ j₀ : ι)
    {d : ℕ} (hd : 0 < d) (p : Polynomial K) {q : Polynomial K} (hq : q.Monic)
    (hqdeg : q.natDegree = d) (hpdeg : p.natDegree < d) :
    single i₀ j₀ (algebraMap (Polynomial K) (RatFunc K) p /
        algebraMap (Polynomial K) (RatFunc K) q) =
      (of fun i (b : Fin d) ↦ if i = i₀ then p.coeff b.val else 0).map C *
        ((X : RatFunc K) • 1 - (companionMat (d := d) q).map C)⁻¹ *
        (of fun (a : Fin d) j ↦
          if a = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ ∧ j = j₀ then (1 : K) else 0).map C := by
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  let B : Matrix ι (Fin d) K := of fun i b ↦ if i = i₀ then p.coeff b.val else 0
  let C_mat : Matrix (Fin d) ι K := of fun a j ↦ if a = last ∧ j = j₀ then 1 else 0
  let v : Fin d → RatFunc K := fun k ↦ X ^ k.val / algebraMap (Polynomial K) (RatFunc K) q
  let eLast : Fin d → RatFunc K := fun a ↦ if a = last then 1 else 0
  set P := (X : RatFunc K) • (1 : Matrix (Fin d) (Fin d) (RatFunc K)) -
    (companionMat (d := d) q).map C
  have hPv : P *ᵥ v = eLast := by
    ext a; simp only [P, mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [one_apply_ne (Ne.symm hba)])
      (fun ha ↦ absurd (Finset.mem_univ a) ha), one_apply_eq, mul_one]
    by_cases ha : a.val + 1 < d
    · have hne : a ≠ last := fun heq ↦ by have h1 : a.val = d - 1 := congrArg Fin.val heq; omega
      let a' : Fin d := ⟨a.val + 1, ha⟩
      rw [Finset.sum_eq_single a' (fun b _ h ↦ by
          simp [companionMat, ha, show a.val + 1 ≠ b.val from fun e ↦ h (Fin.ext e.symm)])
        (fun ha' ↦ absurd (Finset.mem_univ a') ha')]
      simp [companionMat, eLast, hne, v, a', ha, pow_succ', mul_div_assoc']
    · have haval : a.val = d - 1 := by have := a.isLt; omega
      rw [show ∑ b : Fin d, C (companionMat (d := d) q a b) * v b = -((∑ b : Fin d,
            C (q.coeff b.val) * X ^ b.val) / algebraMap (Polynomial K) (RatFunc K) q) by
          simp [companionMat, ha, v, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul],
        show X * v a = X ^ d / algebraMap (Polynomial K) (RatFunc K) q by
          have hv : a.val + 1 = d := by omega
          simp [v, ← mul_div_assoc, ← pow_succ', hv], sub_neg_eq_add, ← add_div]
      have heq : a = last := Fin.ext haval; simp only [eLast, heq, ↓reduceIte]
      have hpoly : q = (∑ b : Fin d, Polynomial.C (q.coeff b.val) * Polynomial.X ^ b.val) +
          Polynomial.X ^ d := by
        have h1 := Polynomial.as_sum_range_C_mul_X_pow q
        rw [hqdeg, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range, ← hqdeg,
          show q.coeff q.natDegree = q.leadingCoeff from rfl, hq.leadingCoeff, map_one, one_mul,
          hqdeg] at h1; exact h1
      rw [show X ^ d + ∑ b : Fin d, C (q.coeff b.val) * X ^ b.val =
          algebraMap (Polynomial K) (RatFunc K) q by
          conv_rhs => rw [hpoly]
          simp only [map_add, map_sum, map_mul, map_pow, _root_.RatFunc.algebraMap_C,
            _root_.RatFunc.algebraMap_X]
          ring, div_self (_root_.RatFunc.algebraMap_ne_zero hq.ne_zero)]
  have hHvec : P⁻¹ *ᵥ eLast = v := by
    rw [← hPv, mulVec_mulVec, nonsing_inv_mul P ((isUnit_iff_isUnit_det P).mp
      (isUnit_X_smul_one_sub_of_isProper fun a b ↦ RatFunc.isProper_C (companionMat q a b))),
      one_mulVec]
  change single i₀ j₀ _ = B.map C * P⁻¹ * C_mat.map C
  rw [Matrix.mul_assoc]; ext i j; rw [Matrix.mul_apply]
  have hright : ∀ b : Fin d, (P⁻¹ * C_mat.map C) b j = if j = j₀ then v b else 0 := fun b ↦ by
    rw [Matrix.mul_apply]; by_cases hj : j = j₀
    · subst hj; simp only [↓reduceIte, Matrix.map_apply]
      rw [show ∑ a : Fin d, P⁻¹ b a * C (C_mat a j) = (P⁻¹ *ᵥ eLast) b by
          simp only [mulVec, dotProduct, C_mat, of_apply, eLast, and_true]
          exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp, hHvec]
    · simp only [hj, ↓reduceIte]; exact Finset.sum_eq_zero fun a _ ↦ by simp [C_mat, hj]
  rw [Finset.sum_congr rfl fun b _ ↦ by rw [hright b]]
  by_cases hi : i = i₀
  · subst hi; by_cases hj : j = j₀
    · subst hj
      simp only [single_apply_same, Matrix.map_apply, B, of_apply, ↓reduceIte, v, div_eq_mul_inv,
        ← mul_assoc, ← Finset.sum_mul]
      have hp' : p = ∑ b : Fin d, Polynomial.C (p.coeff b.val) * Polynomial.X ^ b.val := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ Polynomial.C (p.coeff k) * Polynomial.X ^ k)]
        simpa only [Polynomial.C_mul_X_pow_eq_monomial] using Polynomial.as_sum_range' p d hpdeg
      rw [show ∑ b : Fin d, C (p.coeff b.val) * X ^ b.val =
          algebraMap (Polynomial K) (RatFunc K) p by
          conv_rhs => rw [hp']
          simp [_root_.RatFunc.algebraMap_C, _root_.RatFunc.algebraMap_X]]
    · simp [hj, Ne.symm hj]
  · simp [hi, Ne.symm hi, B]

/-- **Polderman--Willems finite-dimensional state-space realization theorem** over an arbitrary
field `K`: `M` has proper entries iff `M = M₀.map C + B.map C * (X • 1 - D.map C)⁻¹ * C_mat.map C`.
-/
theorem isProper_entries_iff_exists_realization {ι : Type*} [Finite ι]
    (M : Matrix ι ι (RatFunc K)) :
    (∀ i j, RatFunc.IsProper (M i j)) ↔
      ∃ (m : ℕ) (M₀ : Matrix ι ι K) (B : Matrix ι (Fin m) K) (C_mat : Matrix (Fin m) ι K)
        (D : Matrix (Fin m) (Fin m) K),
        M = M₀.map C + B.map C * ((X : RatFunc K) • 1 - D.map C)⁻¹ * C_mat.map C := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun hM ↦ ?_, fun ⟨m, M₀, B, C_mat, D, h⟩ ↦ h ▸ isProper_entries_of_realization M₀ B
    C_mat D⟩
  let M₀ : Matrix ι ι K := of fun i j ↦ RatFunc.evalAtInfty (M i j)
  let R : Matrix ι ι (RatFunc K) := M - M₀.map C
  have hsingle : ∀ p : ι × ι, ∃ (m : ℕ) (B : Matrix ι (Fin m) K) (C_mat : Matrix (Fin m) ι K)
      (D : Matrix (Fin m) (Fin m) K), single p.1 p.2 (R p.1 p.2) =
        B.map C * ((X : RatFunc K) • 1 - D.map C)⁻¹ * C_mat.map C := fun p ↦ by
    have hr : RatFunc.IsStrictlyProper (R p.1 p.2) := (hM p.1 p.2).sub_C_evalAtInfty
    by_cases hr0 : R p.1 p.2 = 0
    · exact ⟨0, 0, 0, 0, by rw [hr0]; ext; simp⟩
    · have hpdeg : (R p.1 p.2).num.natDegree < (R p.1 p.2).denom.natDegree := by
        rw [RatFunc.isStrictlyProper_def] at hr
        have : ((R p.1 p.2).num.natDegree : ℤ) - ((R p.1 p.2).denom.natDegree : ℤ) < 0 :=
          hr.resolve_left hr0
        omega
      have hcomp := companion_single_realization p.1 p.2 (Nat.zero_lt_of_lt hpdeg) (R p.1 p.2).num
        (_root_.RatFunc.monic_denom (R p.1 p.2)) rfl hpdeg
      rw [_root_.RatFunc.num_div_denom] at hcomp; exact ⟨_, _, _, _, hcomp⟩
  have hsum : ∀ s : Finset (ι × ι), ∃ (m : ℕ) (B : Matrix ι (Fin m) K) (C_mat : Matrix (Fin m) ι K)
      (D : Matrix (Fin m) (Fin m) K), (∑ p ∈ s, single p.1 p.2 (R p.1 p.2)) =
        B.map C * ((X : RatFunc K) • 1 - D.map C)⁻¹ * C_mat.map C := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, 0, 0, 0, by ext; simp⟩
    | insert p s hp ih =>
      rw [Finset.sum_insert hp]
      rcases hsingle p with ⟨m₁, B₁, C₁, D₁, h₁⟩; rcases ih with ⟨m₂, B₂, C₂, D₂, h₂⟩
      let Bsum : Matrix ι (Fin m₁ ⊕ Fin m₂) K := of fun i ↦ Sum.elim (B₁ i) (B₂ i)
      let Csum : Matrix (Fin m₁ ⊕ Fin m₂) ι K :=
        of fun k j ↦ Sum.elim (fun a ↦ C₁ a j) (fun a ↦ C₂ a j) k
      let Dsum : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) K := fromBlocks D₁ 0 0 D₂
      set P₁ := (X : RatFunc K) • (1 : Matrix (Fin m₁) (Fin m₁) _) - D₁.map C
      set P₂ := (X : RatFunc K) • (1 : Matrix (Fin m₂) (Fin m₂) _) - D₂.map C
      have hinv : ((X : RatFunc K) • 1 - Dsum.map C)⁻¹ = fromBlocks P₁⁻¹ 0 0 P₂⁻¹ := by
        rw [show ((X : RatFunc K) • (1 : Matrix _ _ _) - Dsum.map C) = fromBlocks P₁ 0 0 P₂ by
            ext (a | a) (b | b)
            · by_cases h : a = b <;> simp [Dsum, P₁, h]
            · simp [Dsum]
            · simp [Dsum]
            · by_cases h : a = b <;> simp [Dsum, P₂, h],
          inv_fromBlocks_zero₂₁_of_isUnit_iff P₁ 0 P₂
            (iff_of_true (isUnit_X_smul_one_sub_of_isProper fun a b ↦ RatFunc.isProper_C (D₁ a b))
              (isUnit_X_smul_one_sub_of_isProper fun a b ↦ RatFunc.isProper_C (D₂ a b)))]
        simp
      have hsum' : Bsum.map C * ((X : RatFunc K) • 1 - Dsum.map C)⁻¹ * Csum.map C =
          B₁.map C * P₁⁻¹ * C₁.map C + B₂.map C * P₂⁻¹ * C₂.map C := by
        rw [hinv]; ext i j
        simp only [Bsum, Csum, Matrix.mul_apply, Matrix.add_apply, Fintype.sum_sum_type,
          Matrix.map_apply, of_apply, Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₁₁,
          fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
          Finset.sum_const_zero, add_zero, zero_add]
      obtain ⟨B', C', D', hfin⟩ := exists_realization_fin_of_fintype (0 : Matrix ι ι K) Bsum Csum
        Dsum
      exact ⟨_, B', C', D', by rw [h₁, h₂, ← hsum']; simpa [Matrix.map_zero] using hfin⟩
  obtain ⟨m, B, C_mat, D, hEq⟩ := hsum Finset.univ
  have hRsum : R = ∑ p : ι × ι, single p.1 p.2 (R p.1 p.2) := by
    ext i j; rw [Matrix.sum_apply, Finset.sum_eq_single (i, j) (fun ⟨a, b⟩ _ hp ↦ by
        simp [show ¬(a = i ∧ b = j) from fun ⟨ha, hb⟩ ↦ hp (by subst ha hb; rfl)])
      (fun hij ↦ absurd (Finset.mem_univ (i, j)) hij), single_apply_same]
  exact ⟨m, M₀, B, C_mat, D, by rw [← hEq, ← hRsum]; simp [R]⟩

/-- Universe-polymorphic finite-type state-space realization characterization over `Type v`. -/
theorem isProper_entries_iff_exists_fintype_realization {ι : Type*} [Finite ι]
    (M : Matrix ι ι (RatFunc K)) :
    (∀ i j, RatFunc.IsProper (M i j)) ↔
      ∃ (κ : Type v) (_ : Fintype κ) (_ : DecidableEq κ) (M₀ : Matrix ι ι K)
        (B : Matrix ι κ K) (C_mat : Matrix κ ι K) (D : Matrix κ κ K),
        M = M₀.map C + B.map C * ((X : RatFunc K) • 1 - D.map C)⁻¹ * C_mat.map C := by
  rw [isProper_entries_iff_exists_realization]
  refine ⟨fun ⟨m, M₀, B, C_mat, D, h⟩ ↦ ⟨ULift.{v} (Fin m), inferInstance, inferInstance, M₀,
      B.submatrix id Equiv.ulift, C_mat.submatrix Equiv.ulift id,
      D.submatrix Equiv.ulift Equiv.ulift, h.trans (realization_reindex Equiv.ulift.symm M₀ B
        C_mat D)⟩, fun ⟨κ, _, _, M₀, B, C_mat, D, h⟩ ↦ ?_⟩
  obtain ⟨B', C', D', hEq⟩ := exists_realization_fin_of_fintype M₀ B C_mat D
  exact ⟨Fintype.card κ, M₀, B', C', D', h.trans hEq⟩
end Realization

section IsospectralReduction

private theorem reindex_sumCompl_smul_one_sub {R ι : Type*} [CommRing R] [DecidableEq ι]
    (ζ : R) (A : Matrix ι ι R) (S : Set ι) [DecidablePred (· ∈ S)] :
    (ζ • (1 : Matrix ι ι R) - A).reindex (Equiv.Set.sumCompl S).symm (Equiv.Set.sumCompl S).symm =
      fromBlocks (ζ • 1 - A.submatrix Subtype.val Subtype.val)
        (-A.submatrix Subtype.val (Subtype.val : ↥Sᶜ → ι))
        (-A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val)
        (ζ • 1 - A.submatrix Subtype.val Subtype.val) := by
  ext (a | a) (b | b)
  · by_cases h : a = b
    · subst h; simp
    · simp [h, Subtype.val_injective.ne h]
  · simp [one_apply_ne (show a.1 ≠ b.1 from fun h ↦ b.2 (h ▸ a.2))]
  · simp [one_apply_ne (show a.1 ≠ b.1 from fun h ↦ a.2 (h ▸ b.2))]
  · by_cases h : a = b
    · subst h; simp
    · simp [h, Subtype.val_injective.ne h]

section CommRing
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Scalar evaluation of the Bunimovich--Webb isospectral reduction at `ζ : R`. -/
noncomputable def isospectralReductionEval (A : Matrix ι ι R) (S : Set ι) [DecidablePred (· ∈ S)]
    (ζ : R) : Matrix ↥S ↥S R :=
  A.submatrix Subtype.val Subtype.val + A.submatrix Subtype.val (Subtype.val : ↥Sᶜ → ι) *
    (ζ • 1 - A.submatrix Subtype.val Subtype.val)⁻¹ *
    A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val

theorem isospectralReductionEval_def (A : Matrix ι ι R) (S : Set ι) [DecidablePred (· ∈ S)]
    (ζ : R) : isospectralReductionEval A S ζ = A.submatrix Subtype.val Subtype.val +
      A.submatrix Subtype.val (Subtype.val : ↥Sᶜ → ι) *
        (ζ • 1 - A.submatrix Subtype.val Subtype.val)⁻¹ *
      A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val := by
  unfold isospectralReductionEval; rfl

@[grind =] theorem isospectralReductionEval_apply (A : Matrix ι ι R) (S : Set ι)
    [DecidablePred (· ∈ S)] (ζ : R) (i j : ↥S) :
    isospectralReductionEval A S ζ i j = A i.1 j.1 +
      (A.submatrix Subtype.val (Subtype.val : ↥Sᶜ → ι) *
        (ζ • 1 - A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι))⁻¹ *
        A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val) i j := by
  unfold isospectralReductionEval; rfl

private theorem schur_block₂₂_eq_smul_sub_eval (A : Matrix ι ι R) (S : Set ι)
    [DecidablePred (· ∈ S)] (ζ : R) :
    (ζ • 1 - A.submatrix Subtype.val Subtype.val) -
      (-A.submatrix Subtype.val (Subtype.val : ↥Sᶜ → ι)) *
        (ζ • 1 - A.submatrix Subtype.val Subtype.val)⁻¹ *
      (-A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val) =
      ζ • 1 - isospectralReductionEval A S ζ := by
  rw [isospectralReductionEval_def, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
    sub_sub]

/-- Commutative-ring Schur-complement determinant factorization when `IsUnit (ζ • 1 - A_WW)`. -/
theorem det_smul_one_sub_eq_mul_det_isospectralReductionEval (A : Matrix ι ι R) (S : Set ι)
    [DecidablePred (· ∈ S)] (ζ : R)
    (hWW : IsUnit (ζ • 1 - A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι))) :
    (ζ • 1 - A).det =
      (ζ • 1 - A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι)).det *
      (ζ • 1 - isospectralReductionEval A S ζ).det := by
  cases hWW.nonempty_invertible
  rw [← det_reindex_self (Equiv.Set.sumCompl S).symm (ζ • 1 - A),
    reindex_sumCompl_smul_one_sub, det_fromBlocks₂₂, invOf_eq_nonsing_inv,
    schur_block₂₂_eq_smul_sub_eval]

/-- Commutative-ring restricted resolvent identity when `ζ • 1 - A` and `ζ • 1 - A_WW` are units. -/
theorem inv_smul_one_sub_isospectralReductionEval (A : Matrix ι ι R) (S : Set ι)
    [DecidablePred (· ∈ S)] (ζ : R) (hP : IsUnit (ζ • (1 : Matrix ι ι R) - A))
    (hWW : IsUnit (ζ • 1 - A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι))) :
    IsUnit (((ζ • 1 - A)⁻¹).submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥S → ι)) ∧
      (ζ • 1 - isospectralReductionEval A S ζ)⁻¹ =
        ((ζ • 1 - A)⁻¹).submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥S → ι) := by
  cases hP.nonempty_invertible; cases hWW.nonempty_invertible
  set P := ζ • (1 : Matrix ι ι R) - A; set e := (Equiv.Set.sumCompl S).symm
  set B₁₁ := ζ • (1 : Matrix ↥S ↥S R) - A.submatrix Subtype.val Subtype.val
  set B₁₂ := -A.submatrix Subtype.val (Subtype.val : ↥Sᶜ → ι)
  set B₂₁ := -A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val
  set B₂₂ := ζ • 1 - A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι)
  have hfb : P.reindex e e = fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ := reindex_sumCompl_smul_one_sub ζ A S
  have hfbUnit : IsUnit (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂) := hfb ▸ (isUnit_iff_isUnit_det _).mpr
    ((det_reindex_self e P).symm ▸ (isUnit_iff_isUnit_det P).mp hP)
  cases hfbUnit.nonempty_invertible
  let _ := invertibleOfFromBlocks₂₂Invertible B₁₁ B₁₂ B₂₁ B₂₂
  have hSchurEq : B₁₁ - B₁₂ * ⅟B₂₂ * B₂₁ = ζ • 1 - isospectralReductionEval A S ζ := by
    rw [invOf_eq_nonsing_inv]; exact schur_block₂₂_eq_smul_sub_eval A S ζ
  have hinvBlock := congrArg toBlocks₁₁ (invOf_fromBlocks₂₂_eq B₁₁ B₁₂ B₂₁ B₂₂)
  rw [toBlocks_fromBlocks₁₁, invOf_eq_nonsing_inv, invOf_eq_nonsing_inv, hSchurEq, ← hfb,
    show (P.reindex e e)⁻¹ = P⁻¹.reindex e e from inv_submatrix_equiv P e.symm e.symm,
    show (P⁻¹.reindex e e).toBlocks₁₁ = P⁻¹.submatrix Subtype.val Subtype.val by ext; rfl]
    at hinvBlock
  have hSchurUnit : IsUnit (ζ • 1 - isospectralReductionEval A S ζ) :=
    hSchurEq ▸ isUnit_of_invertible _
  cases hSchurUnit.nonempty_invertible
  exact ⟨hinvBlock ▸ invOf_eq_nonsing_inv (ζ • 1 - isospectralReductionEval A S ζ) ▸
    isUnit_of_invertible _, hinvBlock.symm⟩

/-- **Nonlinear eigenvalue reduction**: if `A *ᵥ z = ζ • z` and `IsUnit (ζ • 1 - A_WW)`, then
`isospectralReductionEval A S ζ *ᵥ (z ∘ Subtype.val) = ζ • (z ∘ Subtype.val)`. -/
theorem isospectralReductionEval_mulVec_of_mulVec_eq {A : Matrix ι ι R} {z : ι → R} {ζ : R}
    (S : Set ι) [DecidablePred (· ∈ S)] (hz : A *ᵥ z = ζ • z)
    (hWW : IsUnit (ζ • 1 - A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι))) :
    isospectralReductionEval A S ζ *ᵥ (z ∘ (Subtype.val : ↥S → ι)) =
      ζ • (z ∘ (Subtype.val : ↥S → ι)) := by
  set zS : ↥S → R := z ∘ Subtype.val; set zW : ↥Sᶜ → R := z ∘ Subtype.val
  set A_WS : Matrix ↥Sᶜ ↥S R := A.submatrix Subtype.val Subtype.val
  set P_WW : Matrix ↥Sᶜ ↥Sᶜ R := ζ • 1 - A.submatrix Subtype.val Subtype.val
  have hsplit : ∀ i : ι, (A *ᵥ z) i =
      ∑ s : ↥S, A i s.1 * z s.1 + ∑ w : ↥Sᶜ, A i w.1 * z w.1 := fun i ↦ by
    simp only [mulVec, dotProduct]; rw [← (Equiv.Set.sumCompl S).sum_comp]; simp
  have hS : A.submatrix Subtype.val Subtype.val *ᵥ zS +
      A.submatrix Subtype.val (Subtype.val : ↥Sᶜ → ι) *ᵥ zW = ζ • zS := by
    ext s; have hi := congrFun hz s.1; rw [hsplit s.1] at hi
    simpa [mulVec, dotProduct, zS, zW] using hi
  have hW : A_WS *ᵥ zS = P_WW *ᵥ zW := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, eq_sub_iff_add_eq]
    ext w; have hi := congrFun hz w.1; rw [hsplit w.1] at hi
    simpa [mulVec, dotProduct, zS, zW, A_WS] using hi
  have hzW : zW = P_WW⁻¹ *ᵥ (A_WS *ᵥ zS) := by
    rw [hW, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hWW), one_mulVec]
  rw [isospectralReductionEval_def, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← hzW]; exact hS

/-- **Nonlinear eigenvalue reduction equivalence**: when `ζ • 1 - A_WW` is invertible, `A *ᵥ z =
ζ • z` holds iff the restriction `z ∘ Subtype.val` to `S` is a nonlinear eigenvector of
`isospectralReductionEval A S ζ` and the complement restriction `z|_W` is given by
`(ζ • 1 - A_WW)⁻¹ *ᵥ (A_WS *ᵥ z|_S)`. -/
theorem mulVec_eq_smul_iff_isospectralReductionEval_mulVec_eq {A : Matrix ι ι R} {z : ι → R}
    {ζ : R} (S : Set ι) [DecidablePred (· ∈ S)]
    (hWW : IsUnit (ζ • 1 - A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι))) :
    A *ᵥ z = ζ • z ↔
      isospectralReductionEval A S ζ *ᵥ (z ∘ (Subtype.val : ↥S → ι)) =
          ζ • (z ∘ (Subtype.val : ↥S → ι)) ∧
        z ∘ (Subtype.val : ↥Sᶜ → ι) =
          (ζ • 1 - A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι))⁻¹ *ᵥ
            (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥S → ι) *ᵥ
              (z ∘ (Subtype.val : ↥S → ι))) := by
  set zS : ↥S → R := z ∘ Subtype.val
  set zW : ↥Sᶜ → R := z ∘ Subtype.val
  set A_WS : Matrix ↥Sᶜ ↥S R := A.submatrix Subtype.val Subtype.val
  set A_WW : Matrix ↥Sᶜ ↥Sᶜ R := A.submatrix Subtype.val Subtype.val
  set P_WW : Matrix ↥Sᶜ ↥Sᶜ R := ζ • 1 - A_WW
  have hdet : IsUnit P_WW.det := (isUnit_iff_isUnit_det P_WW).mp hWW
  have hsplit : ∀ i : ι, (A *ᵥ z) i =
      ∑ s : ↥S, A i s.1 * z s.1 + ∑ w : ↥Sᶜ, A i w.1 * z w.1 := fun i ↦ by
    simp only [mulVec, dotProduct]; rw [← (Equiv.Set.sumCompl S).sum_comp]; simp
  refine ⟨fun hz ↦ ⟨isospectralReductionEval_mulVec_of_mulVec_eq S hz hWW, ?_⟩, fun ⟨hS, hzW⟩ ↦ ?_⟩
  · have hW : A_WS *ᵥ zS = P_WW *ᵥ zW := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, eq_sub_iff_add_eq]
      ext w; have hi := congrFun hz w.1; rw [hsplit w.1] at hi
      simpa [mulVec, dotProduct, zS, zW, A_WS, A_WW] using hi
    rw [hW, mulVec_mulVec, nonsing_inv_mul P_WW hdet, one_mulVec]
  · ext i; rw [hsplit i]
    by_cases hi : i ∈ S
    · have hS' := congrFun hS ⟨i, hi⟩
      rw [isospectralReductionEval_def, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← hzW] at hS'
      simpa [mulVec, dotProduct, zS, zW] using hS'
    · have hW : P_WW *ᵥ zW = A_WS *ᵥ zS := by
        rw [hzW, mulVec_mulVec, mul_nonsing_inv P_WW hdet, one_mulVec]
      rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_iff_eq_add] at hW
      have hW' := (congrFun hW ⟨i, hi⟩).symm
      simpa [mulVec, dotProduct, zS, zW, A_WS, A_WW, add_comm] using hW'

/-- **Unique lift of nonlinear eigenvectors**: when `ζ • 1 - A_WW` is invertible, every solution
`x : ↥S → R` of `isospectralReductionEval A S ζ *ᵥ x = ζ • x` extends uniquely to an eigenvector
`z : ι → R` of `A` for eigenvalue `ζ`. -/
theorem existsUnique_mulVec_eq_smul_of_isospectralReductionEval_mulVec_eq {A : Matrix ι ι R}
    {ζ : R} (S : Set ι) [DecidablePred (· ∈ S)]
    (hWW : IsUnit (ζ • 1 - A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι)))
    {x : ↥S → R} (hx : isospectralReductionEval A S ζ *ᵥ x = ζ • x) :
    ∃! z : ι → R, z ∘ (Subtype.val : ↥S → ι) = x ∧ A *ᵥ z = ζ • z := by
  let y : ↥Sᶜ → R := (ζ • 1 - A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι))⁻¹ *ᵥ
    (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥S → ι) *ᵥ x)
  let z₀ : ι → R := fun i ↦ if hi : i ∈ S then x ⟨i, hi⟩ else y ⟨i, hi⟩
  have hz₀S : z₀ ∘ (Subtype.val : ↥S → ι) = x := by
    ext s; simp [z₀, s.2]
  have hz₀W : z₀ ∘ (Subtype.val : ↥Sᶜ → ι) = y := by
    ext w; simp [z₀, show ¬ (w.1 ∈ S) from w.2]
  refine ⟨z₀, ⟨hz₀S, (mulVec_eq_smul_iff_isospectralReductionEval_mulVec_eq S hWW).mpr
    ⟨hz₀S.symm ▸ hx, by rw [hz₀W, hz₀S]⟩⟩, fun z ⟨hzS, hz⟩ ↦ ?_⟩
  have hzW := ((mulVec_eq_smul_iff_isospectralReductionEval_mulVec_eq S hWW).mp hz).2
  ext i; by_cases hi : i ∈ S
  · simpa [z₀, hi] using congrFun hzS ⟨i, hi⟩
  · have hW' := congrFun hzW ⟨i, hi⟩
    simpa [z₀, hi, y, hzS] using hW'
end CommRing

/-- Canonical equivalence `(Subtype.val ⁻¹' U : Set ↥S) ≃ ↥U` for nested subsets `U ⊆ S`. -/
def nestedSubtypeEquiv {ι : Type*} {U S : Set ι} (hUS : U ⊆ S) :
    ↥(Subtype.val ⁻¹' U : Set ↥S) ≃ ↥U where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, hUS y.2⟩, y.2⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

@[simp, grind =] theorem nestedSubtypeEquiv_apply_coe {ι : Type*} {U S : Set ι} (hUS : U ⊆ S)
    (x : ↥(Subtype.val ⁻¹' U : Set ↥S)) : (nestedSubtypeEquiv hUS x : ι) = x.1.1 := by
  unfold nestedSubtypeEquiv; rfl

@[simp, grind =] theorem nestedSubtypeEquiv_symm_apply_coe {ι : Type*} {U S : Set ι} (hUS : U ⊆ S)
    (y : ↥U) : ((nestedSubtypeEquiv hUS).symm y : ↥S).1 = y.1 := by
  unfold nestedSubtypeEquiv; rfl

section Field
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- General proper-kernel subset Schur reduction `M_SS + M_SW * (X • 1 - M_WW)⁻¹ * M_WS`. -/
noncomputable def properKernelReduction (M : Matrix ι ι (RatFunc K)) (S : Set ι)
    [DecidablePred (· ∈ S)] : Matrix ↥S ↥S (RatFunc K) :=
  M.submatrix Subtype.val Subtype.val + M.submatrix Subtype.val (Subtype.val : ↥Sᶜ → ι) *
    ((X : RatFunc K) • 1 - M.submatrix Subtype.val Subtype.val)⁻¹ *
    M.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val

theorem properKernelReduction_def (M : Matrix ι ι (RatFunc K)) (S : Set ι)
    [DecidablePred (· ∈ S)] : properKernelReduction M S = M.submatrix Subtype.val Subtype.val +
      M.submatrix Subtype.val (Subtype.val : ↥Sᶜ → ι) *
        ((X : RatFunc K) • 1 - M.submatrix Subtype.val Subtype.val)⁻¹ *
      M.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val := by
  unfold properKernelReduction; rfl

@[grind =] theorem properKernelReduction_apply (M : Matrix ι ι (RatFunc K)) (S : Set ι)
    [DecidablePred (· ∈ S)] (i j : ↥S) : properKernelReduction M S i j = M i.1 j.1 +
      (M.submatrix Subtype.val (Subtype.val : ↥Sᶜ → ι) *
        ((X : RatFunc K) • 1 - M.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι))⁻¹ *
        M.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val) i j := by
  unfold properKernelReduction; rfl

/-- Bunimovich--Webb rational isospectral reduction of `A : Matrix ι ι K` onto `S : Set ι`. -/
noncomputable def isospectralReduction (A : Matrix ι ι K) (S : Set ι) [DecidablePred (· ∈ S)] :
    Matrix ↥S ↥S (RatFunc K) :=
  (A.submatrix Subtype.val Subtype.val).map C +
    (A.submatrix Subtype.val (Subtype.val : ↥Sᶜ → ι)).map C *
      ((X : RatFunc K) • 1 - (A.submatrix Subtype.val Subtype.val).map C)⁻¹ *
      (A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val).map C

theorem isospectralReduction_def (A : Matrix ι ι K) (S : Set ι) [DecidablePred (· ∈ S)] :
    isospectralReduction A S = (A.submatrix Subtype.val Subtype.val).map C +
      (A.submatrix Subtype.val (Subtype.val : ↥Sᶜ → ι)).map C *
        ((X : RatFunc K) • 1 - (A.submatrix Subtype.val Subtype.val).map C)⁻¹ *
      (A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val).map C := by
  unfold isospectralReduction; rfl

@[grind =] theorem isospectralReduction_apply (A : Matrix ι ι K) (S : Set ι)
    [DecidablePred (· ∈ S)] (i j : ↥S) : isospectralReduction A S i j = C (A i.1 j.1) +
      ((A.submatrix Subtype.val (Subtype.val : ↥Sᶜ → ι)).map C * ((X : RatFunc K) • 1 -
        (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι)).map C)⁻¹ *
        (A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val).map C) i j := by
  unfold isospectralReduction; rfl

/-- `PaperLib.Matrix.isospectralReduction A S` coincides with
`PaperLib.Matrix.properKernelReduction (A.map C) S`. -/
theorem isospectralReduction_eq_properKernelReduction (A : Matrix ι ι K) (S : Set ι)
    [DecidablePred (· ∈ S)] : isospectralReduction A S = properKernelReduction (A.map C) S := by
  simp only [isospectralReduction_def, properKernelReduction_def, submatrix_map]

/-- Properness preservation under `PaperLib.Matrix.properKernelReduction`. -/
theorem isProper_properKernelReduction {M : Matrix ι ι (RatFunc K)}
    (hM : ∀ i j, RatFunc.IsProper (M i j)) (S : Set ι) [DecidablePred (· ∈ S)] (i j : ↥S) :
    RatFunc.IsProper (properKernelReduction M S i j) :=
  (hM i.1 j.1).add (isProper_mul (isProper_mul (fun (a : ↥S) (b : ↥Sᶜ) ↦ hM a.1 b.1)
    (isProper_inv_X_smul_one_sub_of_isProper fun (c d : ↥Sᶜ) ↦ hM c.1 d.1))
    (fun (a : ↥Sᶜ) (b : ↥S) ↦ hM a.1 b.1) i j)

/-- Every entry of `isospectralReduction A S` is a proper rational function. -/
theorem isProper_isospectralReduction (A : Matrix ι ι K) (S : Set ι) [DecidablePred (· ∈ S)]
    (i j : ↥S) : RatFunc.IsProper (isospectralReduction A S i j) :=
  isospectralReduction_eq_properKernelReduction A S ▸
    isProper_properKernelReduction (fun a b ↦ RatFunc.isProper_C (A a b)) S i j

/-- The `0`-th Laurent coefficient at infinity of `isospectralReduction A S` is `A_SS`. -/
theorem toLaurentAtInfty_isospectralReduction_coeff_zero (A : Matrix ι ι K) (S : Set ι)
    [DecidablePred (· ∈ S)] (i j : ↥S) :
    (RatFunc.toLaurentAtInfty K (isospectralReduction A S i j)).coeff 0 = A i.1 j.1 := by
  rw [← RatFunc.evalAtInfty_def, isospectralReduction_apply, RatFunc.evalAtInfty_add,
    RatFunc.evalAtInfty_C]
  set B_SW : Matrix ↥S ↥Sᶜ K := A.submatrix Subtype.val Subtype.val
  set B_WW : Matrix ↥Sᶜ ↥Sᶜ K := A.submatrix Subtype.val Subtype.val
  set B_WS : Matrix ↥Sᶜ ↥S K := A.submatrix Subtype.val Subtype.val
  have hsp : RatFunc.IsStrictlyProper
      ((B_SW.map C * ((X : RatFunc K) • 1 - B_WW.map C)⁻¹ * B_WS.map C) i j) :=
    isStrictlyProper_mul_left (isStrictlyProper_mul_right (fun a b ↦ RatFunc.isProper_C (B_SW a b))
      (isStrictlyProper_inv_X_smul_one_sub_of_isProper fun a b ↦ RatFunc.isProper_C (B_WW a b)))
      (fun a b ↦ RatFunc.isProper_C (B_WS a b)) i j
  rw [((RatFunc.isStrictlyProper_iff_isProper_and_evalAtInfty_eq_zero _).mp hsp).2, add_zero]

/-- The `(k + 1)`-th Laurent coefficient at infinity of `isospectralReduction A S` is
`A_SW * A_WW ^ k * A_WS`. -/
theorem toLaurentAtInfty_isospectralReduction_coeff_succ (A : Matrix ι ι K) (S : Set ι)
    [DecidablePred (· ∈ S)] (i j : ↥S) (k : ℕ) :
    (RatFunc.toLaurentAtInfty K (isospectralReduction A S i j)).coeff ((k + 1 : ℕ) : ℤ) =
      (A.submatrix Subtype.val (Subtype.val : ↥Sᶜ → ι) *
        (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι)) ^ k *
        A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val) i j := by
  rw [isospectralReduction_apply, map_add, HahnSeries.coeff_add, RatFunc.toLaurentAtInfty_C]
  set B_SW : Matrix ↥S ↥Sᶜ K := A.submatrix Subtype.val Subtype.val
  set B_WW : Matrix ↥Sᶜ ↥Sᶜ K := A.submatrix Subtype.val Subtype.val
  set B_WS : Matrix ↥Sᶜ ↥S K := A.submatrix Subtype.val Subtype.val
  rw [show (HahnSeries.C (A i.1 j.1) : LaurentSeries K).coeff ((k + 1 : ℕ) : ℤ) = 0 by
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)], zero_add]
  simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, map_mul, RatFunc.toLaurentAtInfty_C, RatFunc.toLaurentAtInfty_C,
    mul_comm _ (HahnSeries.C (B_WS b j)), ← mul_assoc, ← HahnSeries.C.map_mul,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    toLaurentAtInfty_inv_X_smul_one_sub_map_C_coeff_succ]; ring

/-- Positive-index Laurent coefficient formula (`m ≥ 1`) for `isospectralReduction A S`. -/
theorem toLaurentAtInfty_isospectralReduction_coeff_of_one_le (A : Matrix ι ι K) (S : Set ι)
    [DecidablePred (· ∈ S)] (i j : ↥S) {m : ℕ} (hm : 1 ≤ m) :
    (RatFunc.toLaurentAtInfty K (isospectralReduction A S i j)).coeff (m : ℤ) =
      (A.submatrix Subtype.val (Subtype.val : ↥Sᶜ → ι) *
        (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι)) ^ (m - 1) *
        A.submatrix (Subtype.val : ↥Sᶜ → ι) Subtype.val) i j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa using toLaurentAtInfty_isospectralReduction_coeff_succ A S i j k

/-- **Restricted resolvent identity for `properKernelReduction`**. -/
theorem properKernelReduction_resolvent {M : Matrix ι ι (RatFunc K)}
    (hM : ∀ i j, RatFunc.IsProper (M i j)) (S : Set ι) [DecidablePred (· ∈ S)] :
    IsUnit ((((X : RatFunc K) • 1 - M)⁻¹).submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥S → ι)) ∧
      ((X : RatFunc K) • 1 - properKernelReduction M S)⁻¹ =
        (((X : RatFunc K) • 1 - M)⁻¹).submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥S → ι) :=
  inv_smul_one_sub_isospectralReductionEval M S X (isUnit_X_smul_one_sub_of_isProper hM)
    (isUnit_X_smul_one_sub_of_isProper fun (a b : ↥Sᶜ) ↦ hM a.1 b.1)

/-- Resolvent submatrix formula `(X • 1 - properKernelReduction M S)⁻¹ = ((X • 1 - M)⁻¹)_SS`. -/
theorem inv_X_smul_one_sub_properKernelReduction {M : Matrix ι ι (RatFunc K)}
    (hM : ∀ i j, RatFunc.IsProper (M i j)) (S : Set ι) [DecidablePred (· ∈ S)] :
    ((X : RatFunc K) • 1 - properKernelReduction M S)⁻¹ =
      (((X : RatFunc K) • 1 - M)⁻¹).submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥S → ι) :=
  (properKernelReduction_resolvent hM S).2

/-- **Restricted resolvent identity for `isospectralReduction`**. -/
theorem isospectralReduction_resolvent (A : Matrix ι ι K) (S : Set ι) [DecidablePred (· ∈ S)] :
    ((X : RatFunc K) • 1 - isospectralReduction A S)⁻¹ =
      (((X : RatFunc K) • 1 - A.map C)⁻¹).submatrix (Subtype.val : ↥S → ι) (Subtype.val : ↥S → ι) :=
  isospectralReduction_eq_properKernelReduction A S ▸
    inv_X_smul_one_sub_properKernelReduction (fun i j ↦ RatFunc.isProper_C (A i j)) S

/-- **Inverse-response characterization** of `PaperLib.Matrix.properKernelReduction`. -/
theorem properKernelReduction_eq_X_smul_one_sub_inv {M : Matrix ι ι (RatFunc K)}
    (hM : ∀ i j, RatFunc.IsProper (M i j)) (S : Set ι) [DecidablePred (· ∈ S)] :
    properKernelReduction M S =
      (X : RatFunc K) • 1 - ((((X : RatFunc K) • 1 - M)⁻¹).submatrix Subtype.val Subtype.val)⁻¹ :=
  inv_X_smul_one_sub_properKernelReduction hM S ▸
    (X_smul_one_sub_inv_inv_of_isProper (isProper_properKernelReduction hM S)).symm

/-- **Transitivity of successive proper-kernel reductions** along `U ⊆ S`. -/
theorem properKernelReduction_trans {M : Matrix ι ι (RatFunc K)}
    (hM : ∀ i j, RatFunc.IsProper (M i j)) {U S : Set ι} [DecidablePred (· ∈ S)]
    [DecidablePred (· ∈ U)] [DecidablePred (· ∈ (Subtype.val ⁻¹' U : Set ↥S))] (hUS : U ⊆ S) :
    (properKernelReduction (properKernelReduction M S) (Subtype.val ⁻¹' U)).reindex
        (nestedSubtypeEquiv hUS) (nestedSubtypeEquiv hUS) = properKernelReduction M U := by
  set H := ((X : RatFunc K) • 1 - M)⁻¹; let e := nestedSubtypeEquiv hUS
  rw [properKernelReduction_eq_X_smul_one_sub_inv (isProper_properKernelReduction hM S)
      (Subtype.val ⁻¹' U), inv_X_smul_one_sub_properKernelReduction hM S,
    properKernelReduction_eq_X_smul_one_sub_inv hM U]
  change (X : RatFunc K) • (1 : Matrix _ _ _).submatrix e.symm e.symm -
    (((H.submatrix Subtype.val Subtype.val).submatrix
      (Subtype.val : ↥(Subtype.val ⁻¹' U : Set ↥S) → ↥S) Subtype.val)⁻¹).submatrix e.symm e.symm = _
  rw [← inv_submatrix_equiv _ e.symm e.symm,
    show (1 : Matrix ↥(Subtype.val ⁻¹' U : Set ↥S) _ (RatFunc K)).submatrix e.symm e.symm = 1 by
      ext a b; by_cases h : a = b
      · subst h; simp
      · simp [h, e.symm.injective.ne h],
    show ((H.submatrix Subtype.val Subtype.val).submatrix
      (Subtype.val : ↥(Subtype.val ⁻¹' U : Set ↥S) → ↥S) Subtype.val).submatrix e.symm e.symm =
      H.submatrix Subtype.val Subtype.val by ext; simp [e]]

/-- **Transitivity of successive Bunimovich--Webb isospectral reductions** along `U ⊆ S`. -/
theorem isospectralReduction_trans (A : Matrix ι ι K) {U S : Set ι} [DecidablePred (· ∈ S)]
    [DecidablePred (· ∈ U)] [DecidablePred (· ∈ (Subtype.val ⁻¹' U : Set ↥S))] (hUS : U ⊆ S) :
    (properKernelReduction (isospectralReduction A S) (Subtype.val ⁻¹' U)).reindex
        (nestedSubtypeEquiv hUS) (nestedSubtypeEquiv hUS) = isospectralReduction A U := by
  rw [isospectralReduction_eq_properKernelReduction, isospectralReduction_eq_properKernelReduction]
  exact properKernelReduction_trans (fun i j ↦ RatFunc.isProper_C (A i j)) hUS

/-- **Schur-complement rational determinant identity**:
`(X • 1 - A.map C).det = (X • 1 - A_WW.map C).det * (X • 1 - isospectralReduction A S).det`. -/
theorem det_X_smul_one_sub_eq_mul_det_isospectralReduction (A : Matrix ι ι K) (S : Set ι)
    [DecidablePred (· ∈ S)] :
    ((X : RatFunc K) • 1 - A.map C).det =
      ((X : RatFunc K) • 1 -
        (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι)).map C).det *
      ((X : RatFunc K) • 1 - isospectralReduction A S).det := by
  simpa only [submatrix_map, isospectralReductionEval_def, isospectralReduction_def] using
    det_smul_one_sub_eq_mul_det_isospectralReductionEval (A.map C) S X
      (isUnit_X_smul_one_sub_of_isProper fun (a b : ↥Sᶜ) ↦ RatFunc.isProper_C (A a.1 b.1))

private theorem algebraMap_charpoly_eq_det_X_smul_one_sub {μ : Type*} [Fintype μ] [DecidableEq μ]
    (B : Matrix μ μ K) :
    algebraMap (Polynomial K) (RatFunc K) B.charpoly = ((X : RatFunc K) • 1 - B.map C).det := by
  rw [charpoly, RingHom.map_det]; congr 1; ext a b; by_cases h : a = b
  · subst h; simp [charmatrix_apply_eq, _root_.RatFunc.algebraMap_X, _root_.RatFunc.algebraMap_C]
  · simp [charmatrix_apply_ne B a b h, one_apply_ne h, _root_.RatFunc.algebraMap_C]

/-- **Characteristic polynomial factorization via isospectral reduction**. -/
theorem charpoly_eq_mul_det_isospectralReduction (A : Matrix ι ι K) (S : Set ι)
    [DecidablePred (· ∈ S)] :
    algebraMap (Polynomial K) (RatFunc K) A.charpoly =
      algebraMap (Polynomial K) (RatFunc K)
        (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι)).charpoly *
      ((X : RatFunc K) • 1 - isospectralReduction A S).det := by
  rw [algebraMap_charpoly_eq_det_X_smul_one_sub A, algebraMap_charpoly_eq_det_X_smul_one_sub
    (A.submatrix (Subtype.val : ↥Sᶜ → ι) (Subtype.val : ↥Sᶜ → ι))]
  exact det_X_smul_one_sub_eq_mul_det_isospectralReduction A S
end Field
end IsospectralReduction

section Witnesses

/-- Concrete `3 × 3` path-matrix witness over `ℚ`: reducing `0 - 1 - 2` onto `S = {0, 2}` yields
`X⁻¹` in all four entries. -/
private theorem exists_isospectralReduction_fin_three_rat_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℚ) (S : Set (Fin 3)) (hS : DecidablePred (· ∈ S)),
      (∀ i j : ↥S, (@isospectralReduction ℚ (Fin 3) _ _ _ A S hS i j) = X⁻¹) ∧
      (∀ i j : ↥S,
        RatFunc.IsStrictlyProper (@isospectralReduction ℚ (Fin 3) _ _ _ A S hS i j)) := by
  let A : Matrix (Fin 3) (Fin 3) ℚ := of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
  let S : Set (Fin 3) := {i | i = 0 ∨ i = 2}
  let hS : DecidablePred (· ∈ S) := fun i ↦ inferInstanceAs (Decidable (i = 0 ∨ i = 2))
  have hentry : ∀ i j : ↥S, (@isospectralReduction ℚ (Fin 3) _ _ _ A S hS i j) = X⁻¹ := by
    intro i j; let w₀ : ↥Sᶜ := ⟨1, by simp [S]⟩
    have huniq : ∀ w : ↥Sᶜ, w = w₀ := fun ⟨w, hw⟩ ↦ by
      fin_cases w; exacts [absurd (Or.inl rfl) hw, rfl, absurd (Or.inr rfl) hw]
    have huniv : (Finset.univ : Finset ↥Sᶜ) = {w₀} := by ext w; simp [huniq w]
    have hWW0 : (A.submatrix (Subtype.val : ↥Sᶜ → Fin 3) Subtype.val).map C =
        (0 : Matrix ↥Sᶜ ↥Sᶜ (RatFunc ℚ)) := by ext a b; rw [huniq a, huniq b]; simp [A, w₀]
    set P0 : Matrix ↥Sᶜ ↥Sᶜ (RatFunc ℚ) := (X : RatFunc ℚ) • 1
    set Q0 : Matrix ↥Sᶜ ↥Sᶜ (RatFunc ℚ) := (X⁻¹ : RatFunc ℚ) • 1
    have hmul : P0 * Q0 = 1 := by
      ext a b; rw [huniq a, huniq b, Matrix.mul_apply, huniv, Finset.sum_singleton]
      simp [P0, Q0, mul_inv_cancel₀ (_root_.RatFunc.X_ne_zero (K := ℚ))]
    have hinv : ((X : RatFunc ℚ) • 1 -
        (A.submatrix (Subtype.val : ↥Sᶜ → Fin 3) Subtype.val).map C)⁻¹ w₀ w₀ = X⁻¹ := by
      rw [hWW0, sub_zero, show (X : RatFunc ℚ) • (1 : Matrix ↥Sᶜ ↥Sᶜ _) = P0 from rfl,
        show P0⁻¹ = Q0 by rw [← Matrix.mul_one P0⁻¹, ← hmul, ← Matrix.mul_assoc,
          nonsing_inv_mul _ (isUnit_det_of_right_inverse hmul), Matrix.one_mul]]
      simp [Q0]
    have hi : A i.1 1 = 1 := by rcases i with ⟨i, hi | hi⟩ <;> subst hi <;> decide
    have hj : A 1 j.1 = 1 := by rcases j with ⟨j, hj | hj⟩ <;> subst hj <;> decide
    have hij : A i.1 j.1 = 0 := by
      rcases i with ⟨i, hi' | hi'⟩ <;> rcases j with ⟨j, hj' | hj'⟩ <;>
        subst hi' <;> subst hj' <;> decide
    rw [isospectralReduction_apply, hij, map_zero, zero_add]
    simp only [Matrix.mul_apply, huniv, Finset.sum_singleton, Matrix.map_apply, submatrix_apply,
      hinv]
    change C (A i.1 1) * X⁻¹ * C (A 1 j.1) = X⁻¹; rw [hi, hj, map_one, one_mul, mul_one]
  exact ⟨A, S, hS, hentry, fun i j ↦ hentry i j ▸ RatFunc.isStrictlyProper_X_inv⟩

/-- Explicit `2 × 2` companion-matrix realization witness over `ℚ` for `(X ^ 2 - 1)⁻¹`. -/
private theorem exists_companion_realization_fin_two_rat_witness :
    ∃ (B C_mat D : Matrix (Fin 2) (Fin 2) ℚ), D 0 1 = 1 ∧ D 1 0 = 1 ∧
      single (0 : Fin 2) (1 : Fin 2) (((X : RatFunc ℚ) ^ 2 - 1)⁻¹) =
        B.map C * ((X : RatFunc ℚ) • 1 - D.map C)⁻¹ * C_mat.map C := by
  let q : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C 1
  have hcomp := companion_single_realization (0 : Fin 2) (1 : Fin 2) (by omega : 0 < 2) 1
    (Polynomial.monic_X_pow_sub_C (1 : ℚ) (by omega)) (Polynomial.natDegree_X_pow_sub_C (a := 1))
    (by simp)
  rw [show algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 / algebraMap (Polynomial ℚ) (RatFunc ℚ) q =
    ((X : RatFunc ℚ) ^ 2 - 1)⁻¹ by simp [q, _root_.RatFunc.algebraMap_X]] at hcomp
  exact ⟨_, _, companionMat (d := 2) q, rfl, by simp [companionMat, q], hcomp⟩

/-- Non-proper negative witness over `ℚ`: for `M = (X) ∈ M_1(ℚ(X))`, `X • 1 - M` is not a unit and
`M` admits no finite-dimensional state-space realization over `ℚ`. -/
private theorem not_isUnit_and_not_exists_realization_X_fin_one_witness :
    let M : Matrix (Fin 1) (Fin 1) (RatFunc ℚ) := of fun _ _ ↦ X
    ¬ IsUnit ((X : RatFunc ℚ) • 1 - M) ∧
      ¬ ∃ (m : ℕ) (M₀ : Matrix (Fin 1) (Fin 1) ℚ) (B : Matrix (Fin 1) (Fin m) ℚ)
        (C_mat : Matrix (Fin m) (Fin 1) ℚ) (D : Matrix (Fin m) (Fin m) ℚ),
        M = M₀.map C + B.map C * ((X : RatFunc ℚ) • 1 - D.map C)⁻¹ * C_mat.map C := by
  dsimp only
  refine ⟨fun hu ↦ ?_, fun hreal ↦ RatFunc.not_isProper_X (K := ℚ)
    (((isProper_entries_iff_exists_realization _).mpr hreal) 0 0)⟩
  have hzero : (X : RatFunc ℚ) • (1 : Matrix (Fin 1) (Fin 1) (RatFunc ℚ)) -
      (of fun _ _ ↦ X) = 0 := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hzero, isUnit_iff_isUnit_det, det_zero] at hu
  exact not_isUnit_zero hu
end Witnesses
end Matrix
end PaperLib
