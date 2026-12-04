module

public import PaperLib.Algebra.QuantizationMomentumMap.Basic
public import PaperLib.RingTheory.Noncommutative.MoyalDeformation.StarExponential

import Mathlib.Tactic.FieldSimp
import TauCeti.Algebra.Lie.AdjointAction.Basic

/-!
# Adjoint Exponentials, Derivation Exponentials, BCH Order-3, and Deformed Hamiltonian Flows

This module develops formal adjoint exponentials, derivation exponentials, the truncated order-3
Baker–Campbell–Hausdorff (BCH) identity, and deformed Hamiltonian flows in formal star-product
deformation algebras.

## Main declarations

* `PowerSeries.formalExpAd`, `PowerSeries.formalExp_mul_conj_formalExp_neg`,
  `PowerSeries.coeff_formalExpAd_X_mul_C_C`, `PowerSeries.formalExpAdAlgEquiv`: formal
  adjoint exponential and Hadamard conjugation identity over associative `ℚ`-algebras.
* `TauCeti.derivationLieAlgebra.pow_mul`: iterated Leibniz rule for derivations of
  non-associative algebras.
* `PowerSeries.formalExpDerivFun`, `PowerSeries.formalExpDeriv`,
  `PowerSeries.formalExpDeriv_innerDerivation`, `PowerSeries.map_formalExpDeriv`,
  `PowerSeries.map_formalExpDeriv_inner`: exponentiated derivations as `R`-algebra automorphisms,
  inner-derivation Hadamard law, and homomorphism intertwining.
* `PowerSeries.bchTruncThree`, `PowerSeries.coeff_le_three_formalExp_mul`: truncated order-3 BCH
  formula for formal exponentials over associative `ℚ`-algebras.
* `FormalStarSeries.starExpAd`, `FormalStarSeries.starExpAd_mul`,
  `FormalStarSeries.starExpAdAlgEquiv`, `FormalStarSeries.starExp_mul_conj_starExp_neg`:
  unconditionally convergent formal star adjoint exponential and Hadamard identity on
  `FormalStarSeries c`.
* `FormalStarSeries.deformedPoissonBracket`, `FormalStarSeries.deformedHamDeriv`,
  `FormalStarSeries.evalZero_deformedHamDeriv`,
  `FormalStarSeries.map_evalZero_formalExpDeriv_deformedHamDeriv`,
  `FormalStarSeries.map_formalExpDeriv_deformedHamDeriv_formalParam_mul`: deformed Poisson bracket
  `κ • δ_ħ`, deformed Hamiltonian derivations, semiclassical limit, and quantization intertwining.
* `PowerSeries.matrix_bchTruncThree_witness`,
  `PowerSeries.matrix_formalExpDeriv_innerDerivation_witness`,
  `FormalStarSeries.starExpAd_mvPolynomial_witness`: matrix and polynomial separation witnesses.
-/

open Finset

open scoped Nat

section SumHelpers

private theorem inv_factorial_mul_choose_eq {k i j : ℕ} (hij : i + j = k) :
    (k ! : ℚ)⁻¹ * (k.choose i : ℚ) = (i ! : ℚ)⁻¹ * (j ! : ℚ)⁻¹ := by
  subst hij
  have hfac : ((i + j).choose i * i ! * j ! : ℚ) = ((i + j)! : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
    rw [Nat.add_sub_cancel_left] at h; exact_mod_cast h
  have hpos : ((i + j).choose i : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right i j)).ne'
  rw [← hfac]; field_simp

private theorem sum_product_range_eq_sum_antidiagonal {M : Type*} [AddCommMonoid M]
    (n : ℕ) (F : ℕ → ℕ → M) (hvan : ∀ i j, n < i + j → F i j = 0) :
    (∑ ij ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), F ij.1 ij.2) =
      ∑ k ∈ Finset.range (n + 1), ∑ ij ∈ antidiagonal k, F ij.1 ij.2 := by
  rw [← Finset.sum_subset (Finset.filter_subset (fun ij : ℕ × ℕ ↦ ij.1 + ij.2 < n + 1)
      (Finset.range (n + 1) ×ˢ Finset.range (n + 1)))]
  · rw [Finset.sum_sigma']
    refine Finset.sum_nbij' (fun ij ↦ ⟨ij.1 + ij.2, ij⟩) (fun x ↦ x.2)
      (fun ⟨i, j⟩ hij ↦ by
        simp only [mem_filter, mem_product, mem_range, mem_sigma, mem_antidiagonal] at hij ⊢
        exact ⟨hij.2, trivial⟩)
      (fun ⟨k, ⟨i, j⟩⟩ hx ↦ by
        simp only [mem_sigma, mem_range, mem_antidiagonal, mem_filter, mem_product] at hx ⊢
        exact ⟨⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ ↦ rfl)
      (fun ⟨k, ⟨i, j⟩⟩ hx ↦ by
        simp only [mem_sigma, mem_antidiagonal] at hx; exact Sigma.ext hx.2 (heq_of_eq rfl))
      (fun _ _ ↦ rfl)
  · intro ij hij hnot
    refine hvan ij.1 ij.2 ?_
    rw [mem_filter, not_and, not_lt] at hnot; exact Nat.lt_of_succ_le (hnot hij)

end SumHelpers

@[expose] public section

namespace TauCeti.derivationLieAlgebra

section IteratedLeibniz

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- Iterated Leibniz rule for an associative or non-associative derivation
`D : TauCeti.derivationLieAlgebra R A`. -/
theorem pow_mul (D : TauCeti.derivationLieAlgebra R A) (k : ℕ) (a b : A) :
    ((D : Module.End R A) ^ k) (a * b) =
      ∑ ij ∈ Finset.antidiagonal k,
        k.choose ij.1 • (((D : Module.End R A) ^ ij.1) a * ((D : Module.End R A) ^ ij.2) b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul
      (fun i j ↦ (((D : Module.End R A) ^ i) a * ((D : Module.End R A) ^ j) b)) k]
    simp only [pow_succ', mul_apply_eq_comp, ih, map_sum, map_nsmul,
      TauCeti.derivationLieAlgebra.leibniz, nsmul_add, Finset.sum_add_distrib]
    rw [add_comm, add_left_cancel_iff]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [mem_antidiagonal] at hij; rw [Nat.choose_symm_of_eq_add hij.symm]

end IteratedLeibniz

end TauCeti.derivationLieAlgebra

namespace PowerSeries

section AdjointExp

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℚ A]

private theorem coeff_pow_eq_zero_of_lt {B : Type*} [Ring B] {f : PowerSeries B}
    (hf : constantCoeff f = 0) : ∀ {k n : ℕ}, n < k → coeff n (f ^ k) = 0
  | 0, _, hnk => (Nat.not_lt_zero _ hnk).elim
  | k + 1, n, hnk => by
    rw [pow_succ', coeff_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_; rw [mem_antidiagonal] at hij
    by_cases h0 : ij.1 = 0
    · rw [h0, coeff_zero_eq_constantCoeff, hf, zero_mul]
    · rw [coeff_pow_eq_zero_of_lt hf (k := k) (n := ij.2) (by omega), mul_zero]

private theorem coeff_mul_congr_of_le {B : Type*} [Ring B] {u₁ u₂ v₁ v₂ : PowerSeries B}
    {n : ℕ} (hu : ∀ m ≤ n, coeff m u₁ = coeff m u₂)
    (hv : ∀ m ≤ n, coeff m v₁ = coeff m v₂) : coeff n (u₁ * v₁) = coeff n (u₂ * v₂) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [mem_antidiagonal] at hij; rw [hu ij.1 (by omega), hv ij.2 (by omega)]

private theorem coeff_mul_eq_zero_of_lt {B : Type*} [Ring B] {u v : PowerSeries B} {i j : ℕ}
    (hu : ∀ a < i, coeff a u = 0) (hv : ∀ b < j, coeff b v = 0) :
    ∀ {n : ℕ}, n < i + j → coeff n (u * v) = 0 := by
  intro n hn; rw [coeff_mul]; refine Finset.sum_eq_zero fun ab hab ↦ ?_
  rw [mem_antidiagonal] at hab
  by_cases ha : ab.1 < i
  · rw [hu ab.1 ha, zero_mul]
  · rw [hv ab.2 (by omega), mul_zero]

/-- If `constantCoeff g = 0`, then `((LieAlgebra.ad ℚ (PowerSeries A) g) ^ k) f` has vanishing
coefficients in all degrees `n < k`. -/
theorem coeff_ad_pow_eq_zero_of_lt {g f : PowerSeries A} (hg : constantCoeff g = 0) :
    ∀ {k n : ℕ}, n < k → coeff n (((LieAlgebra.ad ℚ (PowerSeries A) g) ^ k) f) = 0
  | 0, _, hnk => (Nat.not_lt_zero _ hnk).elim
  | k + 1, n, hnk => by
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket,
      map_sub, coeff_mul, coeff_mul]
    have hL : (∑ ij ∈ antidiagonal n,
        coeff ij.1 g * coeff ij.2 (((LieAlgebra.ad ℚ (PowerSeries A) g) ^ k) f)) = 0 := by
      refine Finset.sum_eq_zero fun ij hij ↦ ?_; rw [mem_antidiagonal] at hij
      by_cases h0 : ij.1 = 0
      · rw [h0, coeff_zero_eq_constantCoeff, hg, zero_mul]
      · rw [coeff_ad_pow_eq_zero_of_lt hg (k := k) (n := ij.2) (by omega), mul_zero]
    have hR : (∑ ij ∈ antidiagonal n,
        coeff ij.1 (((LieAlgebra.ad ℚ (PowerSeries A) g) ^ k) f) * coeff ij.2 g) = 0 := by
      refine Finset.sum_eq_zero fun ij hij ↦ ?_; rw [mem_antidiagonal] at hij
      by_cases h0 : ij.2 = 0
      · rw [h0, coeff_zero_eq_constantCoeff, hg, mul_zero]
      · rw [coeff_ad_pow_eq_zero_of_lt hg (k := k) (n := ij.1) (by omega), zero_mul]
    rw [hL, hR, sub_zero]

/-- Formal adjoint exponential `exp(ad g) f = ∑_{k ≥ 0} (k!)⁻¹ (ad g)^k (f)` in `PowerSeries A`,
defined at degree `n` by the finite truncation `k ≤ n`. -/
noncomputable def formalExpAd (g f : PowerSeries A) : PowerSeries A :=
  mk fun n ↦ ∑ k ∈ Finset.range (n + 1),
    algebraMap ℚ A (k ! : ℚ)⁻¹ * coeff n (((LieAlgebra.ad ℚ (PowerSeries A) g) ^ k) f)

/-- Definitional unfolding of `PowerSeries.formalExpAd`. -/
theorem formalExpAd_def (g f : PowerSeries A) :
    formalExpAd g f = mk fun n ↦ ∑ k ∈ Finset.range (n + 1),
      algebraMap ℚ A (k ! : ℚ)⁻¹ * coeff n (((LieAlgebra.ad ℚ (PowerSeries A) g) ^ k) f) :=
  (rfl)

@[simp, grind =]
theorem coeff_formalExpAd (g f : PowerSeries A) (n : ℕ) :
    coeff n (formalExpAd g f) = ∑ k ∈ Finset.range (n + 1),
      algebraMap ℚ A (k ! : ℚ)⁻¹ * coeff n (((LieAlgebra.ad ℚ (PowerSeries A) g) ^ k) f) :=
  coeff_mk n _

/-- Truncated sum formula for `coeff n (formalExpAd g f)` at any upper bound `m ≥ n`, when
`constantCoeff g = 0`. -/
theorem coeff_formalExpAd_of_le {g f : PowerSeries A} (hg : constantCoeff g = 0)
    {n m : ℕ} (hm : n ≤ m) :
    coeff n (formalExpAd g f) = ∑ k ∈ Finset.range (m + 1),
      algebraMap ℚ A (k ! : ℚ)⁻¹ * coeff n (((LieAlgebra.ad ℚ (PowerSeries A) g) ^ k) f) := by
  rw [coeff_formalExpAd]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
  rw [mem_range, not_lt] at hk; rw [coeff_ad_pow_eq_zero_of_lt hg hk, mul_zero]

@[simp]
theorem formalExpAd_zero (f : PowerSeries A) : formalExpAd (0 : PowerSeries A) f = f := by
  ext n; rw [coeff_formalExpAd, Finset.sum_eq_single 0]
  · simp
  · rintro (_ | k) _ hk; · exact (hk rfl).elim
    · simp [pow_succ']
  · exact fun hn ↦ (hn (mem_range.mpr (Nat.zero_lt_succ n))).elim

@[simp]
theorem formalExpAd_zero_right (g : PowerSeries A) : formalExpAd g 0 = 0 := by
  ext n; simp [coeff_formalExpAd]

theorem formalExpAd_add (g f₁ f₂ : PowerSeries A) :
    formalExpAd g (f₁ + f₂) = formalExpAd g f₁ + formalExpAd g f₂ := by
  ext n; simp [coeff_formalExpAd, mul_add, Finset.sum_add_distrib]

/-- Hadamard conjugation identity in `PowerSeries A`: whenever `constantCoeff g = 0`,
`formalExp g * f * formalExp (-g) = formalExpAd g f`. -/
theorem formalExp_mul_conj_formalExp_neg {g : PowerSeries A} (hg : constantCoeff g = 0)
    (f : PowerSeries A) :
    formalExp g * f * formalExp (-g) = formalExpAd g f := by
  have hg_neg : constantCoeff (-g) = 0 := by rw [map_neg, hg, neg_zero]
  ext n
  let U : PowerSeries A := ∑ i ∈ Finset.range (n + 1), (i ! : ℚ)⁻¹ • g ^ i
  let W : PowerSeries A := ∑ j ∈ Finset.range (n + 1), (j ! : ℚ)⁻¹ • (-g) ^ j
  have hU : ∀ m ≤ n, coeff m (formalExp g) = coeff m U := fun m hm ↦ by
    rw [coeff_formalExp_of_le hg hm, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [coeff_smul, Algebra.smul_def]
  have hW : ∀ m ≤ n, coeff m (formalExp (-g)) = coeff m W := fun m hm ↦ by
    rw [coeff_formalExp_of_le hg_neg hm, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [coeff_smul, Algebra.smul_def]
  rw [coeff_mul_congr_of_le (fun m hm ↦
      coeff_mul_congr_of_le (fun k hk ↦ hU k (hk.trans hm)) (fun _ _ ↦ rfl)) hW]
  have hprod : U * f * W = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      ((i ! : ℚ)⁻¹ * (j ! : ℚ)⁻¹) • (g ^ i * f * (-g) ^ j) := by
    dsimp only [U, W]; rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (j ! : ℚ)⁻¹]
  rw [hprod, map_sum]; simp_rw [map_sum, coeff_smul]
  rw [← Finset.sum_product']
  rw [sum_product_range_eq_sum_antidiagonal (M := A) n
      (fun i j ↦ ((i ! : ℚ)⁻¹ * (j ! : ℚ)⁻¹) • coeff n (g ^ i * f * (-g) ^ j))
      fun i j hlt ↦ by
        have hgf : ∀ m < i, coeff m (g ^ i * f) = 0 := fun m hm ↦
          coeff_mul_eq_zero_of_lt (fun a ha ↦ coeff_pow_eq_zero_of_lt hg ha)
            (fun b hb ↦ (Nat.not_lt_zero _ hb).elim) (by omega)
        rw [coeff_mul_eq_zero_of_lt hgf (fun b hb ↦ coeff_pow_eq_zero_of_lt hg_neg hb)
          (by omega), smul_zero], coeff_formalExpAd]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have had : ((LieAlgebra.ad ℚ (PowerSeries A) g ^ k) f) =
      ∑ ij ∈ antidiagonal k, k.choose ij.1 • (g ^ ij.1 * f * (-g) ^ ij.2) := by
    rw [TauCeti.LieAlgebra.ad_pow_apply (R := ℚ) g f k,
      ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ k.choose i • (g ^ i * f * (-g) ^ j)) k]
  rw [had, map_sum, ← Algebra.smul_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [mem_antidiagonal] at hij
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ (k.choose ij.1), smul_smul,
    inv_factorial_mul_choose_eq hij]

private theorem ad_X_mul_C_pow (z a : A) (k : ℕ) :
    ((LieAlgebra.ad ℚ (PowerSeries A) (X * C z)) ^ k) (C a) =
      X ^ k * C (((LieAlgebra.ad ℚ A z) ^ k) a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket,
      pow_succ' (LieAlgebra.ad ℚ A z), mul_apply_eq_comp, LieAlgebra.ad_apply,
      LieRing.of_associative_ring_bracket]
    have h1 : (X * C z) * (X ^ k * C (((LieAlgebra.ad ℚ A z) ^ k) a)) =
        X ^ (k + 1) * (C z * C (((LieAlgebra.ad ℚ A z) ^ k) a)) := by
      calc (X * C z) * (X ^ k * C (((LieAlgebra.ad ℚ A z) ^ k) a))
          = X * (C z * X ^ k) * C (((LieAlgebra.ad ℚ A z) ^ k) a) := by simp only [mul_assoc]
        _ = (X * X ^ k) * (C z * C (((LieAlgebra.ad ℚ A z) ^ k) a)) := by
          rw [(commute_X_pow (C z) k).eq]; simp only [mul_assoc]
        _ = X ^ (k + 1) * (C z * C (((LieAlgebra.ad ℚ A z) ^ k) a)) := by rw [← pow_succ']
    have h2 : (X ^ k * C (((LieAlgebra.ad ℚ A z) ^ k) a)) * (X * C z) =
        X ^ (k + 1) * (C (((LieAlgebra.ad ℚ A z) ^ k) a) * C z) := by
      calc (X ^ k * C (((LieAlgebra.ad ℚ A z) ^ k) a)) * (X * C z)
          = X ^ k * (C (((LieAlgebra.ad ℚ A z) ^ k) a) * X) * C z := by simp only [mul_assoc]
        _ = (X ^ k * X) * (C (((LieAlgebra.ad ℚ A z) ^ k) a) * C z) := by
          rw [(commute_X (C (((LieAlgebra.ad ℚ A z) ^ k) a))).eq]; simp only [mul_assoc]
        _ = X ^ (k + 1) * (C (((LieAlgebra.ad ℚ A z) ^ k) a) * C z) := by rw [← pow_succ]
    rw [h1, h2, ← mul_sub, ← map_mul, ← map_mul, ← map_sub]

/-- Specialization of the Hadamard identity to `g = X * C z` and `f = C a`. -/
theorem coeff_formalExpAd_X_mul_C_C (z a : A) (n : ℕ) :
    coeff n (formalExp (X * C z) * C a * formalExp (-(X * C z))) =
      algebraMap ℚ A (n ! : ℚ)⁻¹ * ((LieAlgebra.ad ℚ A z) ^ n) a := by
  have hcz : constantCoeff (X * C z) = 0 := by simp
  rw [formalExp_mul_conj_formalExp_neg hcz (C a), coeff_formalExpAd]
  simp_rw [ad_X_mul_C_pow]; rw [Finset.sum_eq_single n]
  · rw [(commute_X_pow (C (((LieAlgebra.ad ℚ A z) ^ n) a)) n).symm.eq, coeff_C_mul_X_pow]; simp
  · intro k _ hkn
    rw [(commute_X_pow (C (((LieAlgebra.ad ℚ A z) ^ k) a)) k).symm.eq, coeff_C_mul_X_pow,
      ite_eq_right hkn.symm, mul_zero]
  · exact fun hn ↦ (hn (mem_range.mpr (Nat.lt_succ_self n))).elim

/-- Adjoint exponential `formalExpAd g` as an `R`-algebra automorphism of `PowerSeries A`,
whenever `constantCoeff g = 0`. -/
noncomputable def formalExpAdAlgEquiv (R : Type*) [CommRing R] [Algebra R A]
    {g : PowerSeries A} (hg : constantCoeff g = 0) :
    PowerSeries A ≃ₐ[R] PowerSeries A where
  toFun := formalExpAd g
  invFun := formalExpAd (-g)
  left_inv f := by
    have hg_neg : constantCoeff (-g) = 0 := by rw [map_neg, hg, neg_zero]
    rw [← formalExp_mul_conj_formalExp_neg hg, ← formalExp_mul_conj_formalExp_neg hg_neg, neg_neg]
    calc formalExp (-g) * (formalExp g * f * formalExp (-g)) * formalExp g
        = (formalExp (-g) * formalExp g) * f * (formalExp (-g) * formalExp g) := by
          simp only [mul_assoc]
      _ = f := by rw [formalExp_neg_mul hg, one_mul, mul_one]
  right_inv f := by
    have hg_neg : constantCoeff (-g) = 0 := by rw [map_neg, hg, neg_zero]
    rw [← formalExp_mul_conj_formalExp_neg hg, ← formalExp_mul_conj_formalExp_neg hg_neg, neg_neg]
    calc formalExp g * (formalExp (-g) * f * formalExp g) * formalExp (-g)
        = (formalExp g * formalExp (-g)) * f * (formalExp g * formalExp (-g)) := by
          simp only [mul_assoc]
      _ = f := by rw [formalExp_mul_neg hg, one_mul, mul_one]
  map_mul' f₁ f₂ := by
    rw [← formalExp_mul_conj_formalExp_neg hg, ← formalExp_mul_conj_formalExp_neg hg,
      ← formalExp_mul_conj_formalExp_neg hg]
    calc formalExp g * (f₁ * f₂) * formalExp (-g)
        = formalExp g * f₁ * (1 * f₂) * formalExp (-g) := by simp only [one_mul, mul_assoc]
      _ = formalExp g * f₁ * (formalExp (-g) * formalExp g * f₂) * formalExp (-g) := by
        rw [formalExp_neg_mul hg]
      _ = (formalExp g * f₁ * formalExp (-g)) * (formalExp g * f₂ * formalExp (-g)) := by
        simp only [mul_assoc]
  map_add' := formalExpAd_add g
  commutes' r := by
    rw [← formalExp_mul_conj_formalExp_neg hg, ← Algebra.commutes r (formalExp g), mul_assoc,
      formalExp_mul_neg hg, mul_one]

@[simp, grind =]
theorem formalExpAdAlgEquiv_apply (R : Type*) [CommRing R] [Algebra R A]
    {g : PowerSeries A} (hg : constantCoeff g = 0) (f : PowerSeries A) :
    formalExpAdAlgEquiv R hg f = formalExpAd g f :=
  (rfl)

@[simp, grind =]
theorem formalExpAdAlgEquiv_symm_apply (R : Type*) [CommRing R] [Algebra R A]
    {g : PowerSeries A} (hg : constantCoeff g = 0) (f : PowerSeries A) :
    (formalExpAdAlgEquiv R hg).symm f = formalExpAd (-g) f :=
  (rfl)

end AdjointExp

section DerivationExp

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]

/-- Exponential `exp(X D)` of a derivation `D : TauCeti.derivationLieAlgebra R A`, acting
as an `R`-linear endomorphism of `PowerSeries A`. -/
noncomputable def formalExpDerivFun (D : TauCeti.derivationLieAlgebra R A) :
    PowerSeries A →ₗ[R] PowerSeries A where
  toFun f := mk fun n ↦
    ∑ km ∈ antidiagonal n,
      algebraMap ℚ R (km.1 ! : ℚ)⁻¹ • ((D : Module.End R A) ^ km.1) (coeff km.2 f)
  map_add' f g := by ext n; simp [smul_add, Finset.sum_add_distrib]
  map_smul' r f := by ext n; simp [smul_comm _ r, Finset.smul_sum]

/-- Definitional characterization of `PowerSeries.formalExpDerivFun`. -/
theorem formalExpDerivFun_def (D : TauCeti.derivationLieAlgebra R A) (f : PowerSeries A) :
    formalExpDerivFun D f =
      mk fun n ↦
        ∑ km ∈ antidiagonal n,
          algebraMap ℚ R (km.1 ! : ℚ)⁻¹ • ((D : Module.End R A) ^ km.1) (coeff km.2 f) :=
  (rfl)

@[simp, grind =]
theorem coeff_formalExpDerivFun (D : TauCeti.derivationLieAlgebra R A) (f : PowerSeries A)
    (n : ℕ) :
    coeff n (formalExpDerivFun D f) =
      ∑ km ∈ antidiagonal n,
        algebraMap ℚ R (km.1 ! : ℚ)⁻¹ • ((D : Module.End R A) ^ km.1) (coeff km.2 f) := by
  dsimp only [formalExpDerivFun, LinearMap.coe_mk, AddHom.coe_mk]; exact coeff_mk n _

/-- Semigroup composition law `formalExpDerivFun D₂ ∘ formalExpDerivFun D₁ =
formalExpDerivFun (D₁ + D₂)` for commuting derivations `D₁, D₂`. -/
theorem formalExpDerivFun_comp {D₁ D₂ : TauCeti.derivationLieAlgebra R A}
    (hcomm : ⁅D₁, D₂⁆ = 0) :
    (formalExpDerivFun D₂).comp (formalExpDerivFun D₁) = formalExpDerivFun (D₁ + D₂) := by
  have hC : Commute (D₂ : Module.End R A) (D₁ : Module.End R A) := by
    refine LinearMap.ext fun a ↦ ?_
    have h0 := congrArg (fun D : TauCeti.derivationLieAlgebra R A ↦ (D : Module.End R A) a) hcomm
    simp only [LieSubalgebra.coe_bracket, Ring.lie_def, LinearMap.sub_apply,
      mul_apply_eq_comp, ZeroMemClass.coe_zero, LinearMap.zero_apply, sub_eq_zero] at h0
    exact h0.symm
  ext f n
  simp only [LinearMap.comp_apply, coeff_formalExpDerivFun, map_sum, map_smul, smul_sum,
    Finset.sum_sigma']
  have hbi :
      (∑ x ∈ (antidiagonal n).sigma fun km ↦ antidiagonal km.2,
        algebraMap ℚ R (x.1.1 ! : ℚ)⁻¹ • (algebraMap ℚ R (x.2.1 ! : ℚ)⁻¹ •
          ((D₂ : Module.End R A) ^ x.1.1) (((D₁ : Module.End R A) ^ x.2.1) (coeff x.2.2 f)))) =
      ∑ y ∈ (antidiagonal n).sigma fun pb ↦ antidiagonal pb.1,
        (algebraMap ℚ R (y.2.1 ! : ℚ)⁻¹ * algebraMap ℚ R (y.2.2 ! : ℚ)⁻¹) •
          (((D₂ : Module.End R A) ^ y.2.1 * (D₁ : Module.End R A) ^ y.2.2) (coeff y.1.2 f)) :=
    Finset.sum_nbij' (fun ⟨⟨k, m⟩, ⟨a, b⟩⟩ ↦ ⟨(k + a, b), (k, a)⟩)
      (fun ⟨⟨p, b⟩, ⟨k, a⟩⟩ ↦ ⟨(k, a + b), (a, b)⟩)
      (fun ⟨⟨k, m⟩, ⟨a, b⟩⟩ hx ↦ by
        simp only [mem_sigma, mem_antidiagonal] at hx ⊢; exact ⟨by omega, trivial⟩)
      (fun ⟨⟨p, b⟩, ⟨k, a⟩⟩ hy ↦ by
        simp only [mem_sigma, mem_antidiagonal] at hy ⊢; exact ⟨by omega, trivial⟩)
      (fun ⟨⟨k, m⟩, ⟨a, b⟩⟩ hx ↦ by
        simp only [mem_sigma, mem_antidiagonal] at hx
        exact Sigma.ext (Prod.ext rfl (by dsimp only; omega)) (heq_of_eq rfl))
      (fun ⟨⟨p, b⟩, ⟨k, a⟩⟩ hy ↦ by
        simp only [mem_sigma, mem_antidiagonal] at hy
        exact Sigma.ext (Prod.ext (by dsimp only; omega) rfl) (heq_of_eq rfl))
      (fun ⟨⟨k, m⟩, ⟨a, b⟩⟩ _ ↦ by dsimp only; rw [smul_smul, mul_apply_eq_comp])
  rw [hbi, Finset.sum_sigma (antidiagonal n) (fun pb ↦ antidiagonal pb.1)]
  refine Finset.sum_congr rfl fun pb _ ↦ ?_
  have hsum : ((D₁ + D₂ : TauCeti.derivationLieAlgebra R A) : Module.End R A) =
      (D₂ : Module.End R A) + (D₁ : Module.End R A) := by
    change (D₁ : Module.End R A) + (D₂ : Module.End R A) = _; exact add_comm _ _
  rw [hsum, hC.add_pow' pb.1, LinearMap.sum_apply, smul_sum]
  refine Finset.sum_congr rfl fun ka hka ↦ ?_
  rw [mem_antidiagonal] at hka
  rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul R (pb.1.choose ka.1), smul_smul,
    ← map_mul (algebraMap ℚ R) (ka.1 ! : ℚ)⁻¹ (ka.2 ! : ℚ)⁻¹,
    ← inv_factorial_mul_choose_eq hka, map_mul, map_natCast]

/-- Application form of `PowerSeries.formalExpDerivFun_comp`. -/
theorem formalExpDerivFun_comp_apply {D₁ D₂ : TauCeti.derivationLieAlgebra R A}
    (hcomm : ⁅D₁, D₂⁆ = 0) (f : PowerSeries A) :
    formalExpDerivFun D₂ (formalExpDerivFun D₁ f) = formalExpDerivFun (D₁ + D₂) f :=
  LinearMap.congr_fun (formalExpDerivFun_comp hcomm) f

@[simp]
theorem formalExpDerivFun_zero :
    formalExpDerivFun (0 : TauCeti.derivationLieAlgebra R A) = LinearMap.id := by
  ext f n; rw [coeff_formalExpDerivFun, LinearMap.id_apply, Finset.sum_eq_single (0, n)]
  · simp
  · rintro ⟨_ | k, m⟩ hmem hne
    · rw [mem_antidiagonal, zero_add] at hmem; exact (hne (Prod.ext rfl hmem)).elim
    · simp [pow_succ']
  · exact fun hnot ↦ (hnot (mem_antidiagonal.mpr (zero_add n))).elim

@[simp]
theorem formalExpDerivFun_one (D : TauCeti.derivationLieAlgebra R A) :
    formalExpDerivFun D (1 : PowerSeries A) = 1 := by
  ext n; rw [coeff_formalExpDerivFun]
  rcases n with _ | n
  · simp
  · rw [coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
    refine Finset.sum_eq_zero fun km hmem ↦ ?_
    rcases km with ⟨_ | k, _ | m⟩
    · simp at hmem
    · simp [coeff_one]
    · rw [coeff_zero_one, pow_succ, mul_apply_eq_comp,
        TauCeti.derivationLieAlgebra.apply_one_eq_zero, map_zero, smul_zero]
    · simp [coeff_one]

/-- Multiplicativity of `PowerSeries.formalExpDerivFun D` via the iterated Leibniz rule. -/
theorem formalExpDerivFun_mul (D : TauCeti.derivationLieAlgebra R A) (f g : PowerSeries A) :
    formalExpDerivFun D (f * g) = formalExpDerivFun D f * formalExpDerivFun D g := by
  ext n; rw [coeff_formalExpDerivFun, coeff_mul]
  have hLHS :
      (∑ km ∈ antidiagonal n,
        algebraMap ℚ R (km.1 ! : ℚ)⁻¹ • ((D : Module.End R A) ^ km.1) (coeff km.2 (f * g))) =
      ∑ x ∈ (antidiagonal n).sigma fun km ↦
          (antidiagonal km.2).sigma fun _ ↦ antidiagonal km.1,
        (algebraMap ℚ R (x.2.2.1 ! : ℚ)⁻¹ * algebraMap ℚ R (x.2.2.2 ! : ℚ)⁻¹) •
          (((D : Module.End R A) ^ x.2.2.1) (coeff x.2.1.1 f) *
            ((D : Module.End R A) ^ x.2.2.2) (coeff x.2.1.2 g)) := by
    simp only [coeff_mul, map_sum, TauCeti.derivationLieAlgebra.pow_mul, smul_sum,
      Finset.sum_sigma']
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp only [mem_sigma, mem_antidiagonal] at hx
    rw [← Nat.cast_smul_eq_nsmul R (x.1.1.choose x.2.2.1), smul_smul,
      ← map_natCast (algebraMap ℚ R), ← map_mul, inv_factorial_mul_choose_eq hx.2.2, map_mul]
  have hRHS :
      (∑ rs ∈ antidiagonal n,
        coeff rs.1 (formalExpDerivFun D f) * coeff rs.2 (formalExpDerivFun D g)) =
      ∑ y ∈ (antidiagonal n).sigma fun rs ↦
          (antidiagonal rs.2).sigma fun _ ↦ antidiagonal rs.1,
        (algebraMap ℚ R (y.2.2.1 ! : ℚ)⁻¹ * algebraMap ℚ R (y.2.1.1 ! : ℚ)⁻¹) •
          (((D : Module.End R A) ^ y.2.2.1) (coeff y.2.2.2 f) *
            ((D : Module.End R A) ^ y.2.1.1) (coeff y.2.1.2 g)) := by
    simp only [coeff_formalExpDerivFun, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum,
      smul_mul_assoc, mul_smul_comm, smul_smul, Finset.sum_sigma']
    exact Finset.sum_congr rfl fun y _ ↦ by rw [mul_comm (algebraMap ℚ R (y.2.1.1 ! : ℚ)⁻¹)]
  rw [hLHS, hRHS]
  refine Finset.sum_nbij'
    (fun ⟨⟨k, m⟩, ⟨a, b⟩, ⟨i, j⟩⟩ ↦ ⟨(i + a, j + b), (j, b), (i, a)⟩)
    (fun ⟨⟨r, s⟩, ⟨j, b⟩, ⟨i, a⟩⟩ ↦ ⟨(i + j, a + b), (a, b), (i, j)⟩)
    (fun ⟨⟨k, m⟩, ⟨a, b⟩, ⟨i, j⟩⟩ hx ↦ by
      simp only [mem_sigma, mem_antidiagonal] at hx ⊢; exact ⟨by omega, trivial, trivial⟩)
    (fun ⟨⟨r, s⟩, ⟨j, b⟩, ⟨i, a⟩⟩ hy ↦ by
      simp only [mem_sigma, mem_antidiagonal] at hy ⊢; exact ⟨by omega, trivial, trivial⟩)
    (fun ⟨⟨k, m⟩, ⟨a, b⟩, ⟨i, j⟩⟩ hx ↦ by
      simp only [mem_sigma, mem_antidiagonal] at hx
      exact Sigma.ext (Prod.ext (by dsimp only; omega) (by dsimp only; omega)) (heq_of_eq rfl))
    (fun ⟨⟨r, s⟩, ⟨j, b⟩, ⟨i, a⟩⟩ hy ↦ by
      simp only [mem_sigma, mem_antidiagonal] at hy
      exact Sigma.ext (Prod.ext (by dsimp only; omega) (by dsimp only; omega)) (heq_of_eq rfl))
    (fun _ _ ↦ rfl)

/-- Formal exponential `exp(X D) : PowerSeries A ≃ₐ[R] PowerSeries A` of a derivation
`D : TauCeti.derivationLieAlgebra R A`. -/
noncomputable def formalExpDeriv (D : TauCeti.derivationLieAlgebra R A) :
    PowerSeries A ≃ₐ[R] PowerSeries A where
  toFun := formalExpDerivFun D
  invFun := formalExpDerivFun (-D)
  left_inv f := by
    rw [formalExpDerivFun_comp_apply (by simp), add_neg_cancel, formalExpDerivFun_zero,
      LinearMap.id_apply]
  right_inv f := by
    rw [formalExpDerivFun_comp_apply (by simp), neg_add_cancel, formalExpDerivFun_zero,
      LinearMap.id_apply]
  map_mul' := formalExpDerivFun_mul D
  map_add' := (formalExpDerivFun D).map_add
  commutes' r := by rw [Algebra.algebraMap_eq_smul_one, map_smul, formalExpDerivFun_one]

/-- Definitional unfolding of `PowerSeries.formalExpDeriv`. -/
theorem formalExpDeriv_def (D : TauCeti.derivationLieAlgebra R A) (f : PowerSeries A) :
    formalExpDeriv D f = formalExpDerivFun D f :=
  (rfl)

@[simp, grind =]
theorem coeff_formalExpDeriv (D : TauCeti.derivationLieAlgebra R A) (f : PowerSeries A) (n : ℕ) :
    coeff n (formalExpDeriv D f) =
      ∑ km ∈ antidiagonal n,
        algebraMap ℚ R (km.1 ! : ℚ)⁻¹ • ((D : Module.End R A) ^ km.1) (coeff km.2 f) :=
  coeff_formalExpDerivFun D f n

@[simp]
theorem formalExpDeriv_symm (D : TauCeti.derivationLieAlgebra R A) :
    (formalExpDeriv D).symm = formalExpDeriv (-D) :=
  AlgEquiv.ext fun _ ↦ rfl

@[simp, grind =]
theorem formalExpDeriv_C (D : TauCeti.derivationLieAlgebra R A) (a : A) :
    formalExpDeriv D (C a) =
      mk fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ • ((D : Module.End R A) ^ n) a := by
  ext n; rw [coeff_formalExpDeriv, coeff_mk, Finset.sum_eq_single (n, 0)]
  · simp
  · rintro ⟨k, _ | m⟩ hmem hne
    · rw [mem_antidiagonal, add_zero] at hmem; exact (hne (Prod.ext hmem rfl)).elim
    · simp [coeff_succ_C]
  · exact fun hnot ↦ (hnot (mem_antidiagonal.mpr (add_zero n))).elim

@[simp, grind =]
theorem formalExpDeriv_X (D : TauCeti.derivationLieAlgebra R A) :
    formalExpDeriv D X = X := by
  ext n; rw [coeff_formalExpDeriv]
  rcases n with _ | _ | n
  · simp
  · have ha1 : antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [ha1, Finset.sum_pair (by decide)]; simp
  · rw [coeff_X, ite_eq_right (by omega)]
    refine Finset.sum_eq_zero fun km hmem ↦ ?_; rw [mem_antidiagonal] at hmem
    rcases km with ⟨_ | k, m⟩
    · rw [zero_add] at hmem; subst hmem; simp [coeff_X]
    · rw [coeff_X]; split_ifs
      · rw [pow_succ, mul_apply_eq_comp, TauCeti.derivationLieAlgebra.apply_one_eq_zero,
          map_zero, smul_zero]
      · simp

private theorem mul_X_mul_C_sub (z : A) (u : PowerSeries A) :
    (X * C z) * u - u * (X * C z) = X * (C z * u - u * C z) := by
  rw [mul_sub, mul_assoc, ← mul_assoc u X (C z), (commute_X u).eq, mul_assoc]

private theorem coeff_ad_X_mul_C_pow [Algebra ℚ A] (z : A) (f : PowerSeries A) :
    ∀ (k n : ℕ),
      coeff n (((LieAlgebra.ad ℚ (PowerSeries A) (X * C z)) ^ k) f) =
        if k ≤ n then ((LieAlgebra.ad ℚ A z) ^ k) (coeff (n - k) f) else 0
  | 0, n => by simp
  | k + 1, 0 => by
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket,
      mul_X_mul_C_sub, coeff_zero_X_mul]; simp
  | k + 1, n + 1 => by
    have ih := coeff_ad_X_mul_C_pow z f k n
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket,
      mul_X_mul_C_sub, coeff_succ_X_mul, map_sub, coeff_C_mul, coeff_mul_C, ih,
      pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket]
    split_ifs with hkn hkn'
    · rw [Nat.succ_sub_succ_eq_sub]
    · omega
    · omega
    · rw [mul_zero, zero_mul, sub_zero]

omit [Algebra ℚ R] in
private theorem innerDerivation_pow_eq_ad_pow [Algebra ℚ A] (z a : A) (k : ℕ) :
    ((TauCeti.innerDerivation R z : Module.End R A) ^ k) a = ((LieAlgebra.ad ℚ A z) ^ k) a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, TauCeti.coe_innerDerivation, LieAlgebra.ad_apply,
      LieRing.of_associative_ring_bracket, pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply,
      LieRing.of_associative_ring_bracket]

/-- Inner-derivation Hadamard law: `formalExpDeriv (TauCeti.innerDerivation R z) f` equals
conjugation `formalExp (X * C z) * f * formalExp (-(X * C z))`. -/
theorem formalExpDeriv_innerDerivation [Algebra ℚ A] [IsScalarTower ℚ R A]
    (z : A) (f : PowerSeries A) :
    formalExpDeriv (TauCeti.innerDerivation R z) f =
      formalExp (X * C z) * f * formalExp (-(X * C z)) := by
  have hcz : constantCoeff (X * C z) = 0 := by simp
  rw [formalExp_mul_conj_formalExp_neg hcz f]; ext n
  rw [coeff_formalExpDeriv, coeff_formalExpAd, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k m ↦ algebraMap ℚ R (k ! : ℚ)⁻¹ •
      (((TauCeti.innerDerivation R z : Module.End R A) ^ k) (coeff m f))) n]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [innerDerivation_pow_eq_ad_pow, coeff_ad_X_mul_C_pow, ite_eq_left hkn, Algebra.smul_def,
    ← IsScalarTower.algebraMap_apply ℚ R A]

/-- Homomorphism intertwining for `PowerSeries.formalExpDeriv`: if `Φ : A →ₐ[R] B` intertwines
derivations `D_A` and `D_B`, then `PowerSeries.map Φ` intertwines `formalExpDeriv D_A` and
`formalExpDeriv D_B`. -/
theorem map_formalExpDeriv {B : Type*} [Ring B] [Algebra R B] (Φ : A →ₐ[R] B)
    (D_A : TauCeti.derivationLieAlgebra R A) (D_B : TauCeti.derivationLieAlgebra R B)
    (hΦ : ∀ a : A, Φ ((D_A : Module.End R A) a) = (D_B : Module.End R B) (Φ a))
    (f : PowerSeries A) :
    PowerSeries.map (Φ : A →+* B) (formalExpDeriv D_A f) =
      formalExpDeriv D_B (PowerSeries.map (Φ : A →+* B) f) := by
  have hpow : ∀ (k : ℕ) (a : A),
      Φ (((D_A : Module.End R A) ^ k) a) = ((D_B : Module.End R B) ^ k) (Φ a) := fun k a ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, hΦ, ih]
  ext n
  simp only [coeff_map, coeff_formalExpDeriv, RingHom.coe_coe, map_sum, AlgHom.map_smul_of_tower,
    hpow]

/-- Inner-derivation corollary of `PowerSeries.map_formalExpDeriv`: when `Φ : A →ₐ[R] B`
intertwines `D_A` with `TauCeti.innerDerivation R (Φ z)`, `PowerSeries.map Φ (formalExpDeriv D_A f)`
equals Hadamard conjugation by `formalExp (X * C (Φ z))`. -/
theorem map_formalExpDeriv_inner {B : Type*} [Ring B] [Algebra R B] [Algebra ℚ B]
    [IsScalarTower ℚ R B] (Φ : A →ₐ[R] B) (D_A : TauCeti.derivationLieAlgebra R A) (z : A)
    (hΦ : ∀ a : A,
      Φ ((D_A : Module.End R A) a) = (TauCeti.innerDerivation R (Φ z) : Module.End R B) (Φ a))
    (f : PowerSeries A) :
    PowerSeries.map (Φ : A →+* B) (formalExpDeriv D_A f) =
      formalExp (X * C (Φ z)) * PowerSeries.map (Φ : A →+* B) f * formalExp (-(X * C (Φ z))) := by
  rw [map_formalExpDeriv Φ D_A (TauCeti.innerDerivation R (Φ z)) hΦ f,
    formalExpDeriv_innerDerivation]

/-- Direct inner-derivation specialization of `PowerSeries.map_formalExpDeriv_inner` for
`D_A = TauCeti.innerDerivation R z`. -/
theorem map_formalExpDeriv_innerDerivation {B : Type*} [Ring B] [Algebra R B] [Algebra ℚ B]
    [IsScalarTower ℚ R B] (Φ : A →ₐ[R] B) (z : A) (f : PowerSeries A) :
    PowerSeries.map (Φ : A →+* B) (formalExpDeriv (TauCeti.innerDerivation R z) f) =
      formalExp (X * C (Φ z)) * PowerSeries.map (Φ : A →+* B) f * formalExp (-(X * C (Φ z))) :=
  map_formalExpDeriv_inner Φ (TauCeti.innerDerivation R z) z (fun a ↦ by
    simp [TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket]) f

end DerivationExp

section BCH

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- Truncated order-3 Baker–Campbell–Hausdorff exponent
`Z = X c₁ + X² c₂ + X³ c₃ ∈ PowerSeries A` for formal exponents `X a₁ + X² a₂ + X³ a₃` and
`X b₁ + X² b₂ + X³ b₃`. -/
noncomputable def bchTruncThree (a₁ a₂ a₃ b₁ b₂ b₃ : A) : PowerSeries A :=
  X * C (a₁ + b₁) +
    X ^ 2 * C (a₂ + b₂ + algebraMap ℚ A (2 : ℚ)⁻¹ * ⁅a₁, b₁⁆) +
    X ^ 3 * C (a₃ + b₃ + algebraMap ℚ A (2 : ℚ)⁻¹ * (⁅a₁, b₂⁆ + ⁅a₂, b₁⁆) +
      algebraMap ℚ A (12 : ℚ)⁻¹ * (⁅a₁, ⁅a₁, b₁⁆⁆ + ⁅b₁, ⁅b₁, a₁⁆⁆))

/-- Definitional unfolding of `PowerSeries.bchTruncThree`. -/
theorem bchTruncThree_def (a₁ a₂ a₃ b₁ b₂ b₃ : A) :
    bchTruncThree a₁ a₂ a₃ b₁ b₂ b₃ =
      X * C (a₁ + b₁) +
        X ^ 2 * C (a₂ + b₂ + algebraMap ℚ A (2 : ℚ)⁻¹ * ⁅a₁, b₁⁆) +
        X ^ 3 * C (a₃ + b₃ + algebraMap ℚ A (2 : ℚ)⁻¹ * (⁅a₁, b₂⁆ + ⁅a₂, b₁⁆) +
          algebraMap ℚ A (12 : ℚ)⁻¹ * (⁅a₁, ⁅a₁, b₁⁆⁆ + ⁅b₁, ⁅b₁, a₁⁆⁆)) :=
  (rfl)

private theorem coeff_X_pow_mul_C {B : Type*} [Ring B] (n k : ℕ) (a : B) :
    coeff n ((X : PowerSeries B) ^ k * C a) = if n = k then a else 0 := by
  rw [(commute_X_pow (C a) k).symm.eq, coeff_C_mul_X_pow]

private theorem coeff_X_mul_C {B : Type*} [Ring B] (n : ℕ) (a : B) :
    coeff n ((X : PowerSeries B) * C a) = if n = 1 then a else 0 := by
  simpa only [pow_one] using coeff_X_pow_mul_C n 1 a

@[simp, grind =]
theorem coeff_zero_bchTruncThree (a₁ a₂ a₃ b₁ b₂ b₃ : A) :
    coeff 0 (bchTruncThree a₁ a₂ a₃ b₁ b₂ b₃) = 0 := by
  rw [bchTruncThree, map_add, map_add, coeff_X_mul_C, coeff_X_pow_mul_C, coeff_X_pow_mul_C]; simp

@[simp, grind =]
theorem coeff_one_bchTruncThree (a₁ a₂ a₃ b₁ b₂ b₃ : A) :
    coeff 1 (bchTruncThree a₁ a₂ a₃ b₁ b₂ b₃) = a₁ + b₁ := by
  rw [bchTruncThree, map_add, map_add, coeff_X_mul_C, coeff_X_pow_mul_C, coeff_X_pow_mul_C]; simp

@[simp, grind =]
theorem coeff_two_bchTruncThree (a₁ a₂ a₃ b₁ b₂ b₃ : A) :
    coeff 2 (bchTruncThree a₁ a₂ a₃ b₁ b₂ b₃) =
      a₂ + b₂ + algebraMap ℚ A (2 : ℚ)⁻¹ * ⁅a₁, b₁⁆ := by
  rw [bchTruncThree, map_add, map_add, coeff_X_mul_C, coeff_X_pow_mul_C, coeff_X_pow_mul_C]; simp

@[simp, grind =]
theorem coeff_three_bchTruncThree (a₁ a₂ a₃ b₁ b₂ b₃ : A) :
    coeff 3 (bchTruncThree a₁ a₂ a₃ b₁ b₂ b₃) =
      a₃ + b₃ + algebraMap ℚ A (2 : ℚ)⁻¹ * (⁅a₁, b₂⁆ + ⁅a₂, b₁⁆) +
        algebraMap ℚ A (12 : ℚ)⁻¹ * (⁅a₁, ⁅a₁, b₁⁆⁆ + ⁅b₁, ⁅b₁, a₁⁆⁆) := by
  rw [bchTruncThree, map_add, map_add, coeff_X_mul_C, coeff_X_pow_mul_C, coeff_X_pow_mul_C]; simp

private theorem coeff_le_three_formalExp_trunc (c₁ c₂ c₃ : A) :
    let F := X * C c₁ + X ^ 2 * C c₂ + X ^ 3 * C c₃
    coeff 0 (formalExp F) = 1 ∧ coeff 1 (formalExp F) = c₁ ∧
      coeff 2 (formalExp F) = c₂ + algebraMap ℚ A (2 : ℚ)⁻¹ * (c₁ * c₁) ∧
      coeff 3 (formalExp F) = c₃ + algebraMap ℚ A (2 : ℚ)⁻¹ * (c₁ * c₂ + c₂ * c₁) +
        algebraMap ℚ A (6 : ℚ)⁻¹ * (c₁ * c₁ * c₁) := by
  intro F
  have hc0 : constantCoeff F = 0 := by simp [F]
  have hc0' : coeff 0 F = 0 := by rw [coeff_zero_eq_constantCoeff, hc0]
  have hc1 : coeff 1 F = c₁ := by
    rw [map_add, map_add, coeff_X_mul_C, coeff_X_pow_mul_C, coeff_X_pow_mul_C]; simp
  have hc2 : coeff 2 F = c₂ := by
    rw [map_add, map_add, coeff_X_mul_C, coeff_X_pow_mul_C, coeff_X_pow_mul_C]; simp
  have hc3 : coeff 3 F = c₃ := by
    rw [map_add, map_add, coeff_X_mul_C, coeff_X_pow_mul_C, coeff_X_pow_mul_C]; simp
  have ha2 : antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have ha3 : antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  have hf2_0 : coeff 0 (F ^ 2) = 0 := coeff_pow_eq_zero_of_lt hc0 (by decide)
  have hf2_1 : coeff 1 (F ^ 2) = 0 := coeff_pow_eq_zero_of_lt hc0 (by decide)
  have hf2_2 : coeff 2 (F ^ 2) = c₁ * c₁ := by
    rw [pow_two, coeff_mul, ha2, sum_insert (by decide), sum_insert (by decide), sum_singleton]
    dsimp only; rw [hc0', hc1, hc2, zero_mul, mul_zero, zero_add, add_zero]
  have hf2_3 : coeff 3 (F ^ 2) = c₁ * c₂ + c₂ * c₁ := by
    rw [pow_two, coeff_mul, ha3, sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton]
    dsimp only; rw [hc0', hc1, hc2, hc3, zero_mul, mul_zero, zero_add, add_zero]
  have hf3_3 : coeff 3 (F ^ 3) = c₁ * c₁ * c₁ := by
    rw [pow_succ, coeff_mul, ha3, sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton]
    dsimp only
    rw [hf2_0, hf2_1, hf2_2, hc0', hc1, zero_mul, zero_mul, mul_zero, zero_add, zero_add, add_zero]
  refine ⟨by rw [coeff_zero_eq_constantCoeff, constantCoeff_formalExp],
    by rw [coeff_one_formalExp, hc1], ?_, ?_⟩
  · have hr3 : Finset.range 3 = {0, 1, 2} := by decide
    rw [coeff_formalExp, hr3, sum_insert (by decide), sum_insert (by decide), sum_singleton]
    have hf0 : (2 ! : ℚ) = 2 := by exact_mod_cast (by decide : 2 ! = 2)
    rw [pow_zero, pow_one, coeff_one, ite_eq_right (by decide), hc2, hf2_2, hf0]; simp
  · have hr4 : Finset.range 4 = {0, 1, 2, 3} := by decide
    rw [coeff_formalExp, hr4, sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton]
    have hf2 : (2 ! : ℚ) = 2 := by exact_mod_cast (by decide : 2 ! = 2)
    have hf3 : (3 ! : ℚ) = 6 := by exact_mod_cast (by decide : 3 ! = 6)
    rw [pow_zero, pow_one, coeff_one, ite_eq_right (by decide), hc3, hf2_3, hf3_3, hf2, hf3]
    simp [add_assoc]

/-- Truncated order-3 Baker–Campbell–Hausdorff identity: for every `k ≤ 3`, the `k`-th
coefficient of `formalExp (X * C a₁ + X² * C a₂ + X³ * C a₃) * formalExp (X * C b₁ + X² * C b₂ +
X³ * C b₃)` agrees with `coeff k (formalExp (bchTruncThree a₁ a₂ a₃ b₁ b₂ b₃))`. -/
theorem coeff_le_three_formalExp_mul (a₁ a₂ a₃ b₁ b₂ b₃ : A) {k : ℕ} (hk : k ≤ 3) :
    coeff k (formalExp (X * C a₁ + X ^ 2 * C a₂ + X ^ 3 * C a₃) *
        formalExp (X * C b₁ + X ^ 2 * C b₂ + X ^ 3 * C b₃)) =
      coeff k (formalExp (bchTruncThree a₁ a₂ a₃ b₁ b₂ b₃)) := by
  obtain ⟨hf0, hf1, hf2, hf3⟩ := coeff_le_three_formalExp_trunc a₁ a₂ a₃
  obtain ⟨hg0, hg1, hg2, hg3⟩ := coeff_le_three_formalExp_trunc b₁ b₂ b₃
  let c₁ := a₁ + b₁
  let c₂ := a₂ + b₂ + algebraMap ℚ A (2 : ℚ)⁻¹ * ⁅a₁, b₁⁆
  let c₃ := a₃ + b₃ + algebraMap ℚ A (2 : ℚ)⁻¹ * (⁅a₁, b₂⁆ + ⁅a₂, b₁⁆) +
    algebraMap ℚ A (12 : ℚ)⁻¹ * (⁅a₁, ⁅a₁, b₁⁆⁆ + ⁅b₁, ⁅b₁, a₁⁆⁆)
  have hbch : bchTruncThree a₁ a₂ a₃ b₁ b₂ b₃ = X * C c₁ + X ^ 2 * C c₂ + X ^ 3 * C c₃ := rfl
  obtain ⟨hz0, hz1, hz2, hz3⟩ := coeff_le_three_formalExp_trunc c₁ c₂ c₃
  rw [hbch]; rcases k with _ | _ | _ | _ | k
  · simp [coeff_mul, hf0, hg0, hz0]
  · have ha1 : antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [coeff_mul, ha1, sum_pair (by decide)]; dsimp only
    rw [hf0, hf1, hg0, hg1, hz1]; simp [c₁, add_comm]
  · have ha2 : antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
    rw [coeff_mul, ha2, sum_insert (by decide), sum_insert (by decide), sum_singleton]
    dsimp only; rw [hf0, hf1, hf2, hg0, hg1, hg2, hz2]; dsimp only [c₁, c₂]
    have h2_2 : (2 : A) * algebraMap ℚ A (2 : ℚ)⁻¹ = 1 := by
      rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul]; norm_num
    have h2_add : algebraMap ℚ A (2 : ℚ)⁻¹ * (a₁ * b₁) +
        algebraMap ℚ A (2 : ℚ)⁻¹ * (a₁ * b₁) = a₁ * b₁ := by
      rw [← add_mul, ← two_mul, h2_2, one_mul]
    simp only [LieRing.of_associative_ring_bracket, mul_add, add_mul, mul_one, one_mul]
    nth_rw 1 [← h2_add]; noncomm_ring
  · have ha3 : antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
    rw [coeff_mul, ha3, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_singleton]
    dsimp only; rw [hf0, hf1, hf2, hf3, hg0, hg1, hg2, hg3, hz3]; dsimp only [c₁, c₂, c₃]
    simp only [← Algebra.smul_def, LieRing.of_associative_ring_bracket, mul_add, add_mul,
      mul_sub, sub_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    have h4 : (2 : ℚ)⁻¹ * (2 : ℚ)⁻¹ = 3 * (12 : ℚ)⁻¹ := by norm_num
    have h2 : (2 : ℚ)⁻¹ = 6 * (12 : ℚ)⁻¹ := by norm_num
    have h6 : (6 : ℚ)⁻¹ = 2 * (12 : ℚ)⁻¹ := by norm_num
    have h12t : (12 : A) * algebraMap ℚ A (12 : ℚ)⁻¹ = 1 := by
      rw [← map_ofNat (algebraMap ℚ A) 12, ← map_mul]; norm_num
    have h6_add : ∀ x : A, (6 : A) * algebraMap ℚ A (12 : ℚ)⁻¹ * x +
        (6 : A) * algebraMap ℚ A (12 : ℚ)⁻¹ * x = x := fun x ↦ by
      rw [← add_mul, ← add_mul]; have h66 : (6 : A) + 6 = 12 := by norm_num
      rw [h66, h12t, one_mul]
    have hnorm : ∀ (q : ℚ) (x : A), q • x = algebraMap ℚ A q * x := Algebra.smul_def
    have h34 : algebraMap ℚ A (3 * (12 : ℚ)⁻¹) = 3 * algebraMap ℚ A (12 : ℚ)⁻¹ := by
      rw [map_mul, map_ofNat]
    rw [h4]; simp only [h2, h6, hnorm, h34, map_mul, map_ofNat]
    have hab12 := (h6_add (a₁ * b₂)).symm; have hab21 := (h6_add (a₂ * b₁)).symm
    nth_rw 1 [hab12]; nth_rw 1 [hab21]; noncomm_ring
  · omega

end BCH

end PowerSeries

namespace FormalStarSeries

section StarAdjointExp

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
  {c : ℕ → P →ₗ[R] P →ₗ[R] P} [Fact (LinearMap.IsStarProductCoeffs c)]

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (t : ι → FormalStarSeries c)
    (n : ℕ) : (∑ x ∈ s, t x).coeff n = ∑ x ∈ s, (t x).coeff n := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => rw [sum_cons, sum_cons, coeff_add, ih]

omit [Fact (LinearMap.IsStarProductCoeffs c)] in
private theorem coeff_mul_congr_of_le {u₁ u₂ v₁ v₂ : FormalStarSeries c} {n : ℕ}
    (hu : ∀ m ≤ n, u₁.coeff m = u₂.coeff m) (hv : ∀ m ≤ n, v₁.coeff m = v₂.coeff m) :
    (u₁ * v₁).coeff n = (u₂ * v₂).coeff n := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun d hd ↦ Finset.sum_congr rfl fun ab hab ↦ ?_
  rw [mem_antidiagonal] at hd hab; rw [hu ab.1 (by omega), hv ab.2 (by omega)]

omit [Fact (LinearMap.IsStarProductCoeffs c)] in
private theorem coeff_mul_eq_zero_of_lt {u v : FormalStarSeries c} {i j : ℕ}
    (hu : ∀ a < i, u.coeff a = 0) (hv : ∀ b < j, v.coeff b = 0) :
    ∀ {n : ℕ}, n < i + j → (u * v).coeff n = 0 := by
  intro n hn; rw [coeff_mul]
  refine Finset.sum_eq_zero fun d hd ↦ Finset.sum_eq_zero fun ab hab ↦ ?_
  rw [mem_antidiagonal] at hd hab
  by_cases ha : ab.1 < i
  · rw [hu ab.1 ha, map_zero, LinearMap.zero_apply]
  · rw [hv ab.2 (by omega), map_zero]

private theorem coeff_pow_eq_zero_of_lt {f : FormalStarSeries c} (hf : f.coeff 0 = 0) :
    ∀ {k n : ℕ}, n < k → (f ^ k).coeff n = 0
  | 0, _, hnk => (Nat.not_lt_zero _ hnk).elim
  | k + 1, n, hnk => by
    rw [pow_succ']
    exact coeff_mul_eq_zero_of_lt (i := 1) (j := k)
      (fun a ha ↦ by rw [Nat.lt_one_iff.mp ha]; exact hf)
      (fun b hb ↦ coeff_pow_eq_zero_of_lt hf hb) (by omega)

private theorem coeff_ad_lt_succ (g : FormalStarSeries c) :
    ∀ {h : FormalStarSeries c} {M : ℕ}, (∀ m < M, h.coeff m = 0) → ∀ {n : ℕ}, n < M + 1 →
      (LieAlgebra.ad R (FormalStarSeries c) g h).coeff n = 0 := by
  intro h M hh n hn
  have hc : LinearMap.IsStarProductCoeffs c := Fact.out
  rw [LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket, coeff_sub, coeff_mul, coeff_mul]
  have hL : (∑ d ∈ antidiagonal n, ∑ ab ∈ antidiagonal d.2, c d.1 (g.coeff ab.1) (h.coeff ab.2)) =
      g.coeff 0 * h.coeff n := by
    rw [sum_eq_single (0, n)]
    · rw [sum_eq_single (0, n)]
      · simp [hc.coeff_zero_apply]
      · rintro ⟨_ | a, b⟩ hab hne
        · rw [mem_antidiagonal, zero_add] at hab; exact (hne (Prod.ext rfl hab)).elim
        · rw [mem_antidiagonal] at hab; rw [hh b (by omega), map_zero]
      · exact fun hnot ↦ (hnot (mem_antidiagonal.mpr (zero_add n))).elim
    · rintro ⟨_ | d1, d2⟩ hd hne
      · rw [mem_antidiagonal, zero_add] at hd; exact (hne (Prod.ext rfl hd)).elim
      · exact sum_eq_zero fun ab hab ↦ by
          rw [mem_antidiagonal] at hd hab; rw [hh ab.2 (by omega), map_zero]
    · exact fun hnot ↦ (hnot (mem_antidiagonal.mpr (zero_add n))).elim
  have hR : (∑ d ∈ antidiagonal n, ∑ ab ∈ antidiagonal d.2, c d.1 (h.coeff ab.1) (g.coeff ab.2)) =
      h.coeff n * g.coeff 0 := by
    rw [sum_eq_single (0, n)]
    · rw [sum_eq_single (n, 0)]
      · simp [hc.coeff_zero_apply]
      · rintro ⟨a, _ | b⟩ hab hne
        · rw [mem_antidiagonal, add_zero] at hab; exact (hne (Prod.ext hab rfl)).elim
        · rw [mem_antidiagonal] at hab; rw [hh a (by omega), map_zero, LinearMap.zero_apply]
      · exact fun hnot ↦ (hnot (mem_antidiagonal.mpr (add_zero n))).elim
    · rintro ⟨_ | d1, d2⟩ hd hne
      · rw [mem_antidiagonal, zero_add] at hd; exact (hne (Prod.ext rfl hd)).elim
      · exact sum_eq_zero fun ab hab ↦ by
          rw [mem_antidiagonal] at hd hab; rw [hh ab.1 (by omega), map_zero, LinearMap.zero_apply]
    · exact fun hnot ↦ (hnot (mem_antidiagonal.mpr (zero_add n))).elim
  rw [hL, hR, mul_comm (g.coeff 0) (h.coeff n), sub_self]

/-- For every `g f : FormalStarSeries c` (without requiring `g.coeff 0 = 0`, because `P` is
commutative), `((LieAlgebra.ad R (FormalStarSeries c) g) ^ k) f` has vanishing coefficients in
all degrees `n < k`. -/
theorem coeff_ad_pow_eq_zero_of_lt (g f : FormalStarSeries c) :
    ∀ {k n : ℕ}, n < k → (((LieAlgebra.ad R (FormalStarSeries c) g) ^ k) f).coeff n = 0
  | 0, _, hnk => (Nat.not_lt_zero _ hnk).elim
  | k + 1, _, hnk => by
    rw [pow_succ', mul_apply_eq_comp]
    exact coeff_ad_lt_succ g (fun _ hm ↦ coeff_ad_pow_eq_zero_of_lt g f hm) hnk

private theorem coeff_ad_pow_eq_zero_of_lt_add (g : FormalStarSeries c) {u : FormalStarSeries c}
    {M : ℕ} (hu : ∀ m < M, u.coeff m = 0) :
    ∀ (i : ℕ) {n : ℕ}, n < i + M → (((LieAlgebra.ad R (FormalStarSeries c) g) ^ i) u).coeff n = 0
  | 0, _, hn => hu _ (by omega)
  | i + 1, n, hn => by
    rw [pow_succ', mul_apply_eq_comp]
    exact coeff_ad_lt_succ g (fun m hm ↦ coeff_ad_pow_eq_zero_of_lt_add g hu i hm) (by omega)

section StarExpAd

variable [Algebra ℚ R]

private theorem sum_antidiagonal_inv_factorial_smul_coeff (k n : ℕ)
    (T : ℕ → ℕ → FormalStarSeries c) :
    (∑ ij ∈ antidiagonal k,
        (algebraMap ℚ R (ij.1 ! : ℚ)⁻¹ * algebraMap ℚ R (ij.2 ! : ℚ)⁻¹) •
          (T ij.1 ij.2).coeff n) =
      algebraMap ℚ R (k ! : ℚ)⁻¹ •
        (∑ ij ∈ antidiagonal k, k.choose ij.1 • T ij.1 ij.2).coeff n := by
  rw [coeff_finset_sum, smul_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [mem_antidiagonal] at hij
  rw [← Nat.cast_smul_eq_nsmul R (k.choose ij.1) (T ij.1 ij.2), coeff_smul, smul_smul,
    ← map_mul (algebraMap ℚ R) (ij.1 ! : ℚ)⁻¹ (ij.2 ! : ℚ)⁻¹,
    ← inv_factorial_mul_choose_eq hij, map_mul, map_natCast]

/-- Formal star adjoint exponential `exp(ad_⋆ g) f = ∑_{k ≥ 0} (k!)⁻¹ (ad_⋆ g)^k (f)` in
`FormalStarSeries c`. -/
noncomputable def starExpAd (g f : FormalStarSeries c) : FormalStarSeries c :=
  ⟨PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1),
    algebraMap ℚ R (k ! : ℚ)⁻¹ • (((LieAlgebra.ad R (FormalStarSeries c) g) ^ k) f).coeff n⟩

/-- Definitional unfolding of `FormalStarSeries.starExpAd`. -/
theorem starExpAd_def (g f : FormalStarSeries c) :
    starExpAd g f = ⟨PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1),
      algebraMap ℚ R (k ! : ℚ)⁻¹ •
        (((LieAlgebra.ad R (FormalStarSeries c) g) ^ k) f).coeff n⟩ :=
  (rfl)

@[simp, grind =]
theorem coeff_starExpAd (g f : FormalStarSeries c) (n : ℕ) :
    (starExpAd g f).coeff n = ∑ k ∈ Finset.range (n + 1),
      algebraMap ℚ R (k ! : ℚ)⁻¹ • (((LieAlgebra.ad R (FormalStarSeries c) g) ^ k) f).coeff n :=
  (coeff_mk n _).trans (PowerSeries.coeff_mk n _)

/-- Truncated sum expansion for `(starExpAd g f).coeff n` at any upper bound `m ≥ n`, valid for
all `g f : FormalStarSeries c`. -/
theorem coeff_starExpAd_of_le (g f : FormalStarSeries c) {n m : ℕ} (hm : n ≤ m) :
    (starExpAd g f).coeff n = ∑ k ∈ Finset.range (m + 1),
      algebraMap ℚ R (k ! : ℚ)⁻¹ • (((LieAlgebra.ad R (FormalStarSeries c) g) ^ k) f).coeff n := by
  rw [coeff_starExpAd]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
  rw [mem_range, not_lt] at hk; rw [coeff_ad_pow_eq_zero_of_lt g f hk, smul_zero]

@[simp]
theorem starExpAd_zero (f : FormalStarSeries c) : starExpAd (0 : FormalStarSeries c) f = f := by
  refine ext_coeff fun n ↦ ?_; rw [coeff_starExpAd, Finset.sum_eq_single 0]
  · simp
  · rintro (_ | k) _ hk; · exact (hk rfl).elim
    · simp [pow_succ']
  · exact fun hn ↦ (hn (mem_range.mpr (Nat.zero_lt_succ n))).elim

@[simp]
theorem starExpAd_zero_right (g : FormalStarSeries c) : starExpAd g 0 = 0 := by
  refine ext_coeff fun n ↦ ?_; simp [coeff_starExpAd]

theorem starExpAd_add (g f₁ f₂ : FormalStarSeries c) :
    starExpAd g (f₁ + f₂) = starExpAd g f₁ + starExpAd g f₂ := by
  refine ext_coeff fun n ↦ ?_; simp [coeff_starExpAd, smul_add, Finset.sum_add_distrib]

theorem starExpAd_smul (g : FormalStarSeries c) (r : R) (f : FormalStarSeries c) :
    starExpAd g (r • f) = r • starExpAd g f := by
  refine ext_coeff fun n ↦ ?_; simp [coeff_starExpAd, smul_comm _ r, Finset.smul_sum]

@[simp]
theorem starExpAd_one (g : FormalStarSeries c) : starExpAd g 1 = 1 := by
  refine ext_coeff fun n ↦ ?_; rw [coeff_starExpAd, Finset.sum_eq_single 0]
  · simp
  · rintro (_ | k) _ hk; · exact (hk rfl).elim
    · simp [pow_succ, LieRing.of_associative_ring_bracket]
  · exact fun hn ↦ (hn (mem_range.mpr (Nat.zero_lt_succ n))).elim

/-- Composition law `starExpAd g₁ (starExpAd g₂ f) = starExpAd (g₁ + g₂) f` for star-commuting
exponents `g₁, g₂ : FormalStarSeries c`. -/
theorem starExpAd_comp_of_commute {g₁ g₂ : FormalStarSeries c} (hcomm : Commute g₁ g₂)
    (f : FormalStarSeries c) :
    starExpAd g₁ (starExpAd g₂ f) = starExpAd (g₁ + g₂) f := by
  let T₁ := LieAlgebra.ad R (FormalStarSeries c) g₁
  let T₂ := LieAlgebra.ad R (FormalStarSeries c) g₂
  have hT : Commute T₁ T₂ := LieAlgebra.commute_ad_of_commute hcomm
  refine ext_coeff fun n ↦ ?_; rw [coeff_starExpAd]
  let S : FormalStarSeries c :=
    ∑ j ∈ Finset.range (n + 1), algebraMap ℚ R (j ! : ℚ)⁻¹ • (T₂ ^ j) f
  have hS : ∀ m < n + 1, (starExpAd g₂ f - S).coeff m = 0 := fun m hm ↦ by
    rw [coeff_sub, coeff_starExpAd_of_le g₂ f (m := n) (by omega), sub_eq_zero]
    dsimp only [S]; rw [coeff_finset_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [coeff_smul]
  have heq : ∀ i ∈ Finset.range (n + 1),
      ((T₁ ^ i) (starExpAd g₂ f)).coeff n = ((T₁ ^ i) S).coeff n := fun i _ ↦ by
    rw [← sub_eq_zero, ← coeff_sub, ← map_sub]
    exact coeff_ad_pow_eq_zero_of_lt_add g₁ hS i (by omega)
  have hL :
      (∑ i ∈ Finset.range (n + 1),
        algebraMap ℚ R (i ! : ℚ)⁻¹ • ((T₁ ^ i) (starExpAd g₂ f)).coeff n) =
      ∑ ij ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        (algebraMap ℚ R (ij.1 ! : ℚ)⁻¹ * algebraMap ℚ R (ij.2 ! : ℚ)⁻¹) •
          ((T₁ ^ ij.1 * T₂ ^ ij.2) f).coeff n := by
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [heq i hi]]
    have hScoeff : ∀ i : ℕ, ((T₁ ^ i) S).coeff n = ∑ j ∈ Finset.range (n + 1),
        algebraMap ℚ R (j ! : ℚ)⁻¹ • ((T₁ ^ i * T₂ ^ j) f).coeff n := fun i ↦ by
      dsimp only [S]; rw [map_sum, coeff_finset_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, coeff_smul, mul_apply_eq_comp]
    simp_rw [hScoeff, smul_sum, smul_smul]; rw [← Finset.sum_product']
  rw [hL]
  rw [sum_product_range_eq_sum_antidiagonal (M := P) n
      (fun i j ↦ (algebraMap ℚ R (i ! : ℚ)⁻¹ * algebraMap ℚ R (j ! : ℚ)⁻¹) •
        ((T₁ ^ i * T₂ ^ j) f).coeff n)
      fun i j hlt ↦ by
        rw [mul_apply_eq_comp,
          coeff_ad_pow_eq_zero_of_lt_add g₁
            (fun m hm ↦ coeff_ad_pow_eq_zero_of_lt g₂ f hm) i (by omega),
          smul_zero], coeff_starExpAd]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_antidiagonal_inv_factorial_smul_coeff k n (fun i j ↦ (T₁ ^ i * T₂ ^ j) f)]
  have hadd : LieAlgebra.ad R (FormalStarSeries c) (g₁ + g₂) = T₁ + T₂ := map_add _ g₁ g₂
  rw [hadd, hT.add_pow' k, LinearMap.sum_apply]; simp_rw [LinearMap.smul_apply]

@[simp]
theorem starExpAd_neg_starExpAd (g f : FormalStarSeries c) :
    starExpAd (-g) (starExpAd g f) = f := by
  rw [starExpAd_comp_of_commute (Commute.neg_left (Commute.refl g)), neg_add_cancel, starExpAd_zero]

@[simp]
theorem starExpAd_starExpAd_neg (g f : FormalStarSeries c) :
    starExpAd g (starExpAd (-g) f) = f := by
  rw [starExpAd_comp_of_commute (Commute.neg_right (Commute.refl g)), add_neg_cancel,
    starExpAd_zero]

/-- Multiplicativity of `FormalStarSeries.starExpAd g` for **every** `g : FormalStarSeries c`,
proved via the iterated Leibniz rule on inner derivations. -/
theorem starExpAd_mul (g f₁ f₂ : FormalStarSeries c) :
    starExpAd g (f₁ * f₂) = starExpAd g f₁ * starExpAd g f₂ := by
  let T := LieAlgebra.ad R (FormalStarSeries c) g
  have hT_pow : ∀ k : ℕ, (T ^ k) (f₁ * f₂) =
      ∑ ij ∈ antidiagonal k, k.choose ij.1 • ((T ^ ij.1) f₁ * (T ^ ij.2) f₂) := fun k ↦ by
    simpa only [TauCeti.coe_innerDerivation] using
      TauCeti.derivationLieAlgebra.pow_mul (TauCeti.innerDerivation R g) k f₁ f₂
  refine ext_coeff fun n ↦ ?_
  let F₁ : FormalStarSeries c := ∑ i ∈ Finset.range (n + 1), algebraMap ℚ R (i ! : ℚ)⁻¹ • (T ^ i) f₁
  let F₂ : FormalStarSeries c := ∑ j ∈ Finset.range (n + 1), algebraMap ℚ R (j ! : ℚ)⁻¹ • (T ^ j) f₂
  have hF₁ : ∀ m ≤ n, (starExpAd g f₁).coeff m = F₁.coeff m := fun m hm ↦ by
    rw [coeff_starExpAd_of_le g f₁ hm, coeff_finset_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [coeff_smul]
  have hF₂ : ∀ m ≤ n, (starExpAd g f₂).coeff m = F₂.coeff m := fun m hm ↦ by
    rw [coeff_starExpAd_of_le g f₂ hm, coeff_finset_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [coeff_smul]
  rw [coeff_mul_congr_of_le hF₁ hF₂]
  have hprod : F₁ * F₂ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      (algebraMap ℚ R (i ! : ℚ)⁻¹ * algebraMap ℚ R (j ! : ℚ)⁻¹) • ((T ^ i) f₁ * (T ^ j) f₂) := by
    dsimp only [F₁, F₂]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (algebraMap ℚ R (j ! : ℚ)⁻¹)]
  rw [hprod, coeff_finset_sum]; simp_rw [coeff_finset_sum, coeff_smul]
  rw [← Finset.sum_product']
  rw [sum_product_range_eq_sum_antidiagonal (M := P) n
      (fun i j ↦ (algebraMap ℚ R (i ! : ℚ)⁻¹ * algebraMap ℚ R (j ! : ℚ)⁻¹) •
        ((T ^ i) f₁ * (T ^ j) f₂).coeff n)
      fun i j hlt ↦ by
        rw [coeff_mul_eq_zero_of_lt (fun a ha ↦ coeff_ad_pow_eq_zero_of_lt g f₁ ha)
          (fun b hb ↦ coeff_ad_pow_eq_zero_of_lt g f₂ hb) hlt, smul_zero], coeff_starExpAd]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_antidiagonal_inv_factorial_smul_coeff k n fun i j ↦ (T ^ i) f₁ * (T ^ j) f₂, hT_pow k]

/-- The formal star adjoint exponential `starExpAd g` as an `R`-algebra automorphism of
`FormalStarSeries c` for arbitrary `g : FormalStarSeries c`. -/
noncomputable def starExpAdAlgEquiv (g : FormalStarSeries c) :
    FormalStarSeries c ≃ₐ[R] FormalStarSeries c where
  toFun := starExpAd g
  invFun := starExpAd (-g)
  left_inv := starExpAd_neg_starExpAd g
  right_inv := starExpAd_starExpAd_neg g
  map_mul' := starExpAd_mul g
  map_add' := starExpAd_add g
  commutes' r := by rw [Algebra.algebraMap_eq_smul_one, starExpAd_smul, starExpAd_one]

@[simp, grind =]
theorem starExpAdAlgEquiv_apply (g f : FormalStarSeries c) :
    starExpAdAlgEquiv g f = starExpAd g f := (rfl)

@[simp, grind =]
theorem starExpAdAlgEquiv_symm_apply (g f : FormalStarSeries c) :
    (starExpAdAlgEquiv g).symm f = starExpAd (-g) f := (rfl)

/-- Hadamard conjugation identity in `FormalStarSeries c`: whenever `g.coeff 0 = 0`,
`starExp g * f * starExp (-g) = starExpAd g f`. -/
theorem starExp_mul_conj_starExp_neg {g : FormalStarSeries c} (hg : g.coeff 0 = 0)
    (f : FormalStarSeries c) :
    starExp g * f * starExp (-g) = starExpAd g f := by
  have hg_neg : (-g).coeff 0 = 0 := by rw [coeff_neg, hg, neg_zero]
  refine ext_coeff fun n ↦ ?_
  let U : FormalStarSeries c := ∑ i ∈ Finset.range (n + 1), algebraMap ℚ R (i ! : ℚ)⁻¹ • g ^ i
  let W : FormalStarSeries c := ∑ j ∈ Finset.range (n + 1), algebraMap ℚ R (j ! : ℚ)⁻¹ • (-g) ^ j
  have hU : ∀ m ≤ n, (starExp g).coeff m = U.coeff m := fun m hm ↦ by
    rw [coeff_starExp_of_le hg hm, coeff_finset_sum]; simp
  have hW : ∀ m ≤ n, (starExp (-g)).coeff m = W.coeff m := fun m hm ↦ by
    rw [coeff_starExp_of_le hg_neg hm, coeff_finset_sum]; simp
  rw [coeff_mul_congr_of_le (fun m hm ↦
      coeff_mul_congr_of_le (fun k hk ↦ hU k (hk.trans hm)) (fun _ _ ↦ rfl)) hW]
  have hprod : U * f * W = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      (algebraMap ℚ R (i ! : ℚ)⁻¹ * algebraMap ℚ R (j ! : ℚ)⁻¹) • (g ^ i * f * (-g) ^ j) := by
    dsimp only [U, W]; rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (algebraMap ℚ R (j ! : ℚ)⁻¹)]
  rw [hprod, coeff_finset_sum]; simp_rw [coeff_finset_sum, coeff_smul]
  rw [← Finset.sum_product']
  rw [sum_product_range_eq_sum_antidiagonal (M := P) n
      (fun i j ↦ (algebraMap ℚ R (i ! : ℚ)⁻¹ * algebraMap ℚ R (j ! : ℚ)⁻¹) •
        (g ^ i * f * (-g) ^ j).coeff n)
      fun i j hlt ↦ by
        have hgf : ∀ m < i, (g ^ i * f).coeff m = 0 := fun m hm ↦
          coeff_mul_eq_zero_of_lt (fun a ha ↦ coeff_pow_eq_zero_of_lt hg ha)
            (fun b hb ↦ (Nat.not_lt_zero _ hb).elim) (by omega)
        rw [coeff_mul_eq_zero_of_lt hgf (fun b hb ↦ coeff_pow_eq_zero_of_lt hg_neg hb) hlt,
          smul_zero], coeff_starExpAd]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_antidiagonal_inv_factorial_smul_coeff k n (fun i j ↦ g ^ i * f * (-g) ^ j),
    TauCeti.LieAlgebra.ad_pow_apply (R := R) g f k,
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ k.choose i • (g ^ i * f * (-g) ^ j)) k]

end StarExpAd

end StarAdjointExp

section DeformedHamiltonian

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
  (c : ℕ → P →ₗ[R] P →ₗ[R] P) [Fact (LinearMap.IsStarProductCoeffs c)]

/-- Scaled deformed Poisson bracket `{f, g}_{κ, ħ} = κ • ħ⁻¹ (f ⋆ g - g ⋆ f)` on
`FormalStarSeries c`. -/
noncomputable def deformedPoissonBracket (κ : R) :
    FormalStarSeries c →ₗ[R] FormalStarSeries c →ₗ[R] FormalStarSeries c :=
  κ • (isCentralRegularQuantization_evalZero c).commutatorDiv

variable {c}

/-- Definitional unfolding of `FormalStarSeries.deformedPoissonBracket`. -/
theorem deformedPoissonBracket_def (κ : R) (f g : FormalStarSeries c) :
    deformedPoissonBracket c κ f g =
      κ • (isCentralRegularQuantization_evalZero c).commutatorDiv f g := (rfl)

theorem formalParam_mul_deformedPoissonBracket (κ : R) (f g : FormalStarSeries c) :
    formalParam c * deformedPoissonBracket c κ f g = κ • (f * g - g * f) := by
  rw [deformedPoissonBracket_def, mul_smul_comm,
    (isCentralRegularQuantization_evalZero c).mul_commutatorDiv]

theorem evalZero_deformedPoissonBracket (κ : R) (f g : FormalStarSeries c) :
    evalZero c (deformedPoissonBracket c κ f g) =
      κ • starPoissonBracket c (evalZero c f) (evalZero c g) := by
  rw [deformedPoissonBracket_def, map_smul, starPoissonBracket_eq_semiclassicalPoissonBracket,
    ← (isCentralRegularQuantization_evalZero c).semiclassicalPoissonBracket_mk]

theorem evalZero_deformedPoissonBracket_constLinear (κ : R) (a b : P) :
    evalZero c (deformedPoissonBracket c κ (constLinear c a) (constLinear c b)) =
      κ • starPoissonBracket c a b := by
  rw [evalZero_deformedPoissonBracket, evalZero_constLinear, evalZero_constLinear]

@[simp, grind =]
theorem deformedPoissonBracket_self (κ : R) (f : FormalStarSeries c) :
    deformedPoissonBracket c κ f f = 0 := by
  rw [deformedPoissonBracket_def,
    (isCentralRegularQuantization_evalZero c).commutatorDiv_self, smul_zero]

theorem deformedPoissonBracket_skew (κ : R) (f g : FormalStarSeries c) :
    deformedPoissonBracket c κ f g = -deformedPoissonBracket c κ g f := by
  rw [deformedPoissonBracket_def, deformedPoissonBracket_def,
    (isCentralRegularQuantization_evalZero c).commutatorDiv_skew, smul_neg]

theorem deformedPoissonBracket_mul_right (κ : R) (f g h : FormalStarSeries c) :
    deformedPoissonBracket c κ f (g * h) =
      deformedPoissonBracket c κ f g * h + g * deformedPoissonBracket c κ f h := by
  simp only [deformedPoissonBracket_def,
    (isCentralRegularQuantization_evalZero c).commutatorDiv_mul_right, smul_add, smul_mul_assoc,
    mul_smul_comm]

theorem deformedPoissonBracket_mul_left (κ : R) (f g h : FormalStarSeries c) :
    deformedPoissonBracket c κ (f * g) h =
      f * deformedPoissonBracket c κ g h + deformedPoissonBracket c κ f h * g := by
  simp only [deformedPoissonBracket_def,
    (isCentralRegularQuantization_evalZero c).commutatorDiv_mul_left, smul_add, mul_smul_comm,
    smul_mul_assoc]

theorem deformedPoissonBracket_jacobi (κ : R) (f g h : FormalStarSeries c) :
    deformedPoissonBracket c κ f (deformedPoissonBracket c κ g h) +
        deformedPoissonBracket c κ g (deformedPoissonBracket c κ h f) +
        deformedPoissonBracket c κ h (deformedPoissonBracket c κ f g) = 0 := by
  simp only [deformedPoissonBracket_def, LinearMap.map_smul, smul_smul, ← smul_add]
  rw [(isCentralRegularQuantization_evalZero c).commutatorDiv_jacobi, smul_zero]

private theorem deformedPoissonBracket_leibniz_bracket (κ : R) (f g h : FormalStarSeries c) :
    deformedPoissonBracket c κ f (deformedPoissonBracket c κ g h) =
      deformedPoissonBracket c κ (deformedPoissonBracket c κ f g) h +
        deformedPoissonBracket c κ g (deformedPoissonBracket c κ f h) := by
  have hj := deformedPoissonBracket_jacobi κ f g h
  rw [deformedPoissonBracket_skew κ h f,
    deformedPoissonBracket_skew κ h (deformedPoissonBracket c κ f g), map_neg] at hj
  rw [← sub_eq_zero] at *; rw [← hj]; abel

theorem deformedPoissonBracket_formalParam_mul_left (κ : R) (f₀ g : FormalStarSeries c) :
    deformedPoissonBracket c κ (formalParam c * f₀) g = (κ • f₀) * g - g * (κ • f₀) := by
  refine formalParam_mul_injective ?_; dsimp only
  rw [formalParam_mul_deformedPoissonBracket (c := c), mul_assoc, ← mul_assoc g,
    ← formalParam_mul_comm g, mul_assoc (formalParam c), ← mul_sub, smul_mul_assoc,
    mul_smul_comm, ← smul_sub, ← mul_smul_comm]

variable (c)

/-- Deformed Hamiltonian derivation `g ↦ deformedPoissonBracket c κ f g` associated with
`f : FormalStarSeries c`. -/
noncomputable def deformedHamDeriv (κ : R) :
    FormalStarSeries c →ₗ[R] TauCeti.derivationLieAlgebra R (FormalStarSeries c) where
  toFun f := ⟨deformedPoissonBracket c κ f,
    TauCeti.mem_derivationLieAlgebra.mpr fun g h ↦ deformedPoissonBracket_mul_right κ f g h⟩
  map_add' _ _ := TauCeti.derivationLieAlgebra.ext fun _ ↦ by simp
  map_smul' _ _ := TauCeti.derivationLieAlgebra.ext fun _ ↦ by simp

variable {c}

@[simp, grind =]
theorem deformedHamDeriv_apply (κ : R) (f g : FormalStarSeries c) :
    (deformedHamDeriv c κ f : Module.End R (FormalStarSeries c)) g =
      deformedPoissonBracket c κ f g :=
  (rfl)

/-- Jacobi identity for deformed Hamiltonian derivations:
`⁅deformedHamDeriv c κ f, deformedHamDeriv c κ g⁆ = deformedHamDeriv c κ {f, g}_{κ, ħ}`. -/
theorem lie_deformedHamDeriv (κ : R) (f g : FormalStarSeries c) :
    ⁅deformedHamDeriv c κ f, deformedHamDeriv c κ g⁆ =
      deformedHamDeriv c κ (deformedPoissonBracket c κ f g) := by
  refine TauCeti.derivationLieAlgebra.ext fun h ↦ ?_
  simp only [LieSubalgebra.coe_bracket, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
    deformedHamDeriv_apply]
  rw [deformedPoissonBracket_leibniz_bracket]; abel

/-- On multiples of the deformation parameter `formalParam c * f₀`, the deformed Hamiltonian
derivation reduces to the inner derivation `TauCeti.innerDerivation R (κ • f₀)`. -/
@[simp, grind =]
theorem deformedHamDeriv_formalParam_mul (κ : R) (f₀ : FormalStarSeries c) :
    deformedHamDeriv c κ (formalParam c * f₀) = TauCeti.innerDerivation R (κ • f₀) := by
  refine TauCeti.derivationLieAlgebra.ext fun g ↦ ?_
  rw [deformedHamDeriv_apply, TauCeti.coe_innerDerivation, LieAlgebra.ad_apply,
    LieRing.of_associative_ring_bracket]
  exact deformedPoissonBracket_formalParam_mul_left κ f₀ g

/-- Classical `ħ = 0` specialization of `deformedHamDeriv`. -/
theorem evalZero_deformedHamDeriv (κ : R) (f g : FormalStarSeries c) :
    evalZero c ((deformedHamDeriv c κ f : Module.End R (FormalStarSeries c)) g) =
      κ • starPoissonBracket c (evalZero c f) (evalZero c g) :=
  evalZero_deformedPoissonBracket κ f g

/-- Classical limit of the exponentiated deformed Hamiltonian flow: `PowerSeries.map (evalZero c)`
intertwines `PowerSeries.formalExpDeriv (deformedHamDeriv c κ f)` with the exponentiated
classical Hamiltonian vector field of `evalZero c f`. -/
theorem map_evalZero_formalExpDeriv_deformedHamDeriv [Algebra ℚ R]
    (κ : R) (f : FormalStarSeries c) (ψ : PowerSeries (FormalStarSeries c)) :
    PowerSeries.map (evalZero c) (PowerSeries.formalExpDeriv (deformedHamDeriv c κ f) ψ) =
      PowerSeries.formalExpDeriv
        (κ • TauCeti.derivationEquivDerivationLieAlgebra
          ((isPoissonBracket_starPoissonBracket (c := c)).hamiltonianDerivation (evalZero c f)))
        (PowerSeries.map (evalZero c) ψ) := by
  refine PowerSeries.map_formalExpDeriv (evalZero c) (deformedHamDeriv c κ f) _ (fun g ↦ ?_) ψ
  change evalZero c ((deformedHamDeriv c κ f : Module.End R (FormalStarSeries c)) g) =
    κ • (TauCeti.derivationEquivDerivationLieAlgebra
      ((isPoissonBracket_starPoissonBracket (c := c)).hamiltonianDerivation (evalZero c f)) :
        Module.End R P) (evalZero c g)
  rw [evalZero_deformedHamDeriv, TauCeti.derivationEquivDerivationLieAlgebra_apply,
    LinearMap.IsPoissonBracket.hamiltonianDerivation_apply]

/-- Quantization intertwining for `formalParam c * f₀`: pushing `PowerSeries.formalExpDeriv
(deformedHamDeriv c κ (formalParam c * f₀)) ψ` forward along any `R`-algebra homomorphism `Q` into
an associative `ℚ`-algebra `B` yields Hadamard conjugation by `Q (κ • f₀)`. -/
theorem map_formalExpDeriv_deformedHamDeriv_formalParam_mul [Algebra ℚ R]
    {B : Type*} [Ring B] [Algebra R B] [Algebra ℚ B] [IsScalarTower ℚ R B]
    (Q : FormalStarSeries c →ₐ[R] B) (κ : R) (f₀ : FormalStarSeries c)
    (ψ : PowerSeries (FormalStarSeries c)) :
    PowerSeries.map (Q : FormalStarSeries c →+* B)
        (PowerSeries.formalExpDeriv (deformedHamDeriv c κ (formalParam c * f₀)) ψ) =
      PowerSeries.formalExp (PowerSeries.X * PowerSeries.C (Q (κ • f₀))) *
        PowerSeries.map (Q : FormalStarSeries c →+* B) ψ *
        PowerSeries.formalExp (-(PowerSeries.X * PowerSeries.C (Q (κ • f₀)))) := by
  rw [deformedHamDeriv_formalParam_mul]
  exact PowerSeries.map_formalExpDeriv_innerDerivation Q (κ • f₀) ψ

end DeformedHamiltonian

end FormalStarSeries

namespace PowerSeries

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

private def matE01 : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

private def matE10 : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

private def matH : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0

private theorem lie_matE01_matE10 : ⁅matE01, matE10⁆ = matH := by
  rw [LieRing.of_associative_ring_bracket]; ext i j
  fin_cases i <;> fin_cases j <;> simp [matE01, matE10, matH, Matrix.mul_apply]

private theorem lie_matH_matE01 : ⁅matH, matE01⁆ = (2 : ℚ) • matE01 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [LieRing.of_associative_ring_bracket, matH, matE01, Matrix.mul_apply]; norm_num

private theorem lie_matE01_matH : ⁅matE01, matH⁆ = (-2 : ℚ) • matE01 := by
  rw [← lie_skew, lie_matH_matE01]; ext i j; simp

private theorem lie_matE10_neg_matH : ⁅matE10, -matH⁆ = (-2 : ℚ) • matE10 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [LieRing.of_associative_ring_bracket, matH, matE10, Matrix.mul_apply]; norm_num

/-- Non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℚ`: the order-3 BCH nested commutator term
of `E01` and `E10` is nonzero at entry `(0, 1)`, and `formalExp (X * C E01) * formalExp (X * C E10)`
differs from `formalExp (X * C (E01 + E10))` at order `2`. -/
theorem matrix_bchTruncThree_witness :
    let E01 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let E10 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    PowerSeries.coeff 3 (PowerSeries.bchTruncThree E01 0 0 E10 0 0) 0 1 = -1 / 6 ∧
      PowerSeries.coeff 3 (PowerSeries.bchTruncThree E01 0 0 E10 0 0) ≠ 0 ∧
      PowerSeries.formalExp (PowerSeries.X * PowerSeries.C E01) *
          PowerSeries.formalExp (PowerSeries.X * PowerSeries.C E10) ≠
        PowerSeries.formalExp (PowerSeries.X * PowerSeries.C (E01 + E10)) := by
  intro E01 E10
  change PowerSeries.coeff 3 (PowerSeries.bchTruncThree matE01 0 0 matE10 0 0) 0 1 = -1 / 6 ∧
    PowerSeries.coeff 3 (PowerSeries.bchTruncThree matE01 0 0 matE10 0 0) ≠ 0 ∧
    PowerSeries.formalExp (PowerSeries.X * PowerSeries.C matE01) *
        PowerSeries.formalExp (PowerSeries.X * PowerSeries.C matE10) ≠
      PowerSeries.formalExp (PowerSeries.X * PowerSeries.C (matE01 + matE10))
  have hskew : ⁅matE10, matE01⁆ = -matH := by rw [← lie_matE01_matE10, lie_skew]
  have h3_01 :
      PowerSeries.coeff 3 (PowerSeries.bchTruncThree matE01 0 0 matE10 0 0) 0 1 = -1 / 6 := by
    rw [PowerSeries.coeff_three_bchTruncThree, lie_matE01_matE10, lie_matE01_matH, hskew,
      lie_matE10_neg_matH]
    simp [Algebra.algebraMap_eq_smul_one, matE01, matE10]; norm_num
  refine ⟨h3_01, fun h0 ↦ ?_, fun hcomm ↦ ?_⟩
  · have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 1) h0
    rw [h3_01, Matrix.zero_apply] at h; norm_num at h
  · have h2 := congrArg (fun ps : PowerSeries (Matrix (Fin 2) (Fin 2) ℚ) ↦
        PowerSeries.coeff 2 ps 0 0) hcomm
    have ha2 : antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
    have hr3 : Finset.range 3 = {0, 1, 2} := by decide
    have hcoeff1 : ∀ m : Matrix (Fin 2) (Fin 2) ℚ,
        PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C m) = m := fun m ↦ by
      rw [← pow_one (PowerSeries.X : PowerSeries (Matrix (Fin 2) (Fin 2) ℚ)),
        (PowerSeries.commute_X_pow (PowerSeries.C m) 1).symm.eq,
        PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl]
    have hpow2 : ∀ m : Matrix (Fin 2) (Fin 2) ℚ,
        PowerSeries.coeff 2 (PowerSeries.formalExp (PowerSeries.X * PowerSeries.C m)) =
          (2 : ℚ)⁻¹ • (m * m) := fun m ↦ by
      have hc2 : PowerSeries.coeff 2 (PowerSeries.X * PowerSeries.C m) = 0 := by
        rw [← pow_one (PowerSeries.X : PowerSeries (Matrix (Fin 2) (Fin 2) ℚ)),
          (PowerSeries.commute_X_pow (PowerSeries.C m) 1).symm.eq,
          PowerSeries.coeff_C_mul_X_pow, ite_eq_right (by decide)]
      have hsq : PowerSeries.coeff 2 ((PowerSeries.X * PowerSeries.C m) ^ 2) = m * m := by
        rw [pow_two, PowerSeries.coeff_mul, ha2, sum_insert (by decide), sum_insert (by decide),
          sum_singleton]; simp [hcoeff1]
      rw [PowerSeries.coeff_formalExp, hr3, sum_insert (by decide), sum_insert (by decide),
        sum_singleton]
      have hf0 : (2 ! : ℚ) = 2 := by norm_num
      rw [pow_zero, pow_one, PowerSeries.coeff_one, ite_eq_right (by decide), hc2, hsq, hf0,
        Algebra.smul_def]; simp
    rw [PowerSeries.coeff_mul, ha2, sum_insert (by decide), sum_insert (by decide),
      sum_singleton] at h2
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_formalExp,
      PowerSeries.coeff_one_formalExp, hpow2, hcoeff1, one_mul, mul_one, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, matE01, matE10] at h2
    norm_num at h2

/-- Nontriviality of `PowerSeries.formalExpDeriv_innerDerivation` at every order `n` on
`Matrix (Fin 2) (Fin 2) ℚ`: for `H = diag(1, -1)` and `E01`, `formalExpDeriv
(TauCeti.innerDerivation ℚ H) (C E01)` has `n`-th coefficient `(n!)⁻¹ * 2^n • E01`, nonzero at
entry `(0, 1)` for all `n`. -/
theorem matrix_formalExpDeriv_innerDerivation_witness (n : ℕ) :
    let H : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
    let E01 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    PowerSeries.coeff n
        (PowerSeries.formalExpDeriv (TauCeti.innerDerivation ℚ H) (PowerSeries.C E01)) 0 1 =
      (n ! : ℚ)⁻¹ * 2 ^ n ∧
      PowerSeries.formalExp (PowerSeries.X * PowerSeries.C H) * PowerSeries.C E01 *
          PowerSeries.formalExp (-(PowerSeries.X * PowerSeries.C H)) ≠
        PowerSeries.C E01 := by
  intro H E01
  change PowerSeries.coeff n
      (PowerSeries.formalExpDeriv (TauCeti.innerDerivation ℚ matH) (PowerSeries.C matE01)) 0 1 =
    (n ! : ℚ)⁻¹ * 2 ^ n ∧
    PowerSeries.formalExp (PowerSeries.X * PowerSeries.C matH) * PowerSeries.C matE01 *
        PowerSeries.formalExp (-(PowerSeries.X * PowerSeries.C matH)) ≠
      PowerSeries.C matE01
  have had : ∀ k : ℕ, ((LieAlgebra.ad ℚ (Matrix (Fin 2) (Fin 2) ℚ) matH) ^ k) matE01 =
      ((2 : ℚ) ^ k) • matE01 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LieAlgebra.ad_apply, lie_matH_matE01,
        smul_smul, pow_succ', mul_comm (2 : ℚ)]
  have hcoeff : PowerSeries.coeff n
      (PowerSeries.formalExpDeriv (TauCeti.innerDerivation ℚ matH) (PowerSeries.C matE01)) 0 1 =
      (n ! : ℚ)⁻¹ * 2 ^ n := by
    rw [PowerSeries.formalExpDeriv_innerDerivation, PowerSeries.coeff_formalExpAd_X_mul_C_C,
      had n, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul,
      Matrix.smul_apply, smul_eq_mul]; simp [matE01]
  refine ⟨hcoeff, fun heq ↦ ?_⟩
  have h1 := congrArg (fun ps : PowerSeries (Matrix (Fin 2) (Fin 2) ℚ) ↦
    PowerSeries.coeff 1 ps 0 1) heq
  rw [← PowerSeries.formalExpDeriv_innerDerivation (R := ℚ),
    PowerSeries.formalExpDeriv_innerDerivation, PowerSeries.coeff_formalExpAd_X_mul_C_C, had 1,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul, Matrix.smul_apply,
    smul_eq_mul, PowerSeries.coeff_succ_C, Matrix.zero_apply] at h1
  simp [matE01] at h1

end Witnesses

end PowerSeries

namespace FormalStarSeries

section MoyalWitness

open LinearMap MvPolynomial

/-- Separation witness for `starExpAd`, `deformedPoissonBracket`, and `deformedHamDeriv` on
`MvPolynomial (Fin 2) R`: even when `g = constLinear c (X 0)` has nonzero constant coefficient
`g.coeff 0 = X 0 ≠ 0`, `starExpAd g (constLinear c (X 1)) ≠ constLinear c (X 1)` and
`evalZero c (deformedPoissonBracket c 1 g (constLinear c (X 1))) ≠ 0` whenever `α ≠ β`. -/
theorem starExpAd_mvPolynomial_witness {R : Type*} [CommRing R] [Algebra ℚ R]
    {α β : R} (hαβ : α ≠ β) :
    let c := expBidiffCoeffs (pderiv (R := R) (0 : Fin 2)) (pderiv 1) α β
    let g := constLinear c (X 0)
    let f := constLinear c (X 1)
    g.coeff 0 ≠ 0 ∧ starExpAd g f ≠ f ∧ evalZero c (deformedPoissonBracket c 1 g f) ≠ 0 := by
  intro c g f
  have hnt : Nontrivial R := ⟨⟨α, β, hαβ⟩⟩
  have hg0 : g.coeff 0 ≠ 0 := by rw [coeff_zero_constLinear]; exact MvPolynomial.X_ne_zero 0
  have hbr : evalZero c (deformedPoissonBracket c 1 g f) = MvPolynomial.C (α - β) := by
    rw [evalZero_deformedPoissonBracket_constLinear, one_smul,
      starPoissonBracket_expBidiffCoeffs_mvPolynomial]
  have hCne : MvPolynomial.C (α - β : R) ≠ 0 := fun h ↦
    hαβ (sub_eq_zero.mp (MvPolynomial.C_injective (R := R) (σ := Fin 2)
      (h.trans (map_zero C).symm)))
  refine ⟨hg0, fun heq ↦ hCne ?_, hbr ▸ hCne⟩
  have h1 := congrArg (coeff 1) heq
  have hr2 : Finset.range 2 = {0, 1} := by decide
  rw [coeff_starExpAd, hr2, Finset.sum_pair (by decide), pow_zero, one_apply_eq_self,
    coeff_succ_constLinear, smul_zero, zero_add, pow_one, Nat.factorial_one, Nat.cast_one,
    inv_one, map_one, one_smul, LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket] at h1
  have hmul1 : ∀ a b : MvPolynomial (Fin 2) R,
      (constLinear c a * constLinear c b).coeff 1 = c 1 a b := fun a b ↦ by
    have ha1 : antidiagonal 1 = {(1, 0), (0, 1)} := by decide
    rw [coeff_mul, ha1, Finset.sum_pair (by decide)]; simp [ha1]
  rw [coeff_sub, hmul1, hmul1, ← starPoissonBracket_apply,
    starPoissonBracket_expBidiffCoeffs_mvPolynomial] at h1
  exact h1

end MoyalWitness

end FormalStarSeries

end
