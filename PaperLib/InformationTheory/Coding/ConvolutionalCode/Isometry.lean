module

public import PaperLib.InformationTheory.Coding.ConvolutionalCode.PolynomialVector
public import Mathlib.Algebra.Polynomial.Laurent

import PaperLib.InformationTheory.Coding.ConvolutionalCode.MacWilliamsExtension
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Convolutional Code Isometries and Gluesing-Luerssen Classification

This module defines isometries (`IsConvIsometry`) and strong isometries (`IsConvStrongIsometry`)
between finite-length convolutional codes `C₁ C₂ : Submodule F[X] (Fin n → F[X])` and proves
Gluesing-Luerssen's classification theorem over arbitrary fields
(`convIsometry_exists_perm_poly_shift`, `convIsometry_exists_perm_laurentDiag`), along with
delay-free and strong-isometry corollaries.

## Main declarations

* `PaperLib.InformationTheory.IsConvIsometry`, `PaperLib.InformationTheory.IsConvStrongIsometry`,
  `PaperLib.InformationTheory.isConvStrongIsometry_iff_natDegree`.
* `PaperLib.InformationTheory.isConvStrongIsometry_of_monomialEquiv`,
  `PaperLib.InformationTheory.isConvIsometry_of_exists_perm_poly_shift`,
  `PaperLib.InformationTheory.isConvIsometry_of_exists_perm_laurentDiag`.
* `PaperLib.InformationTheory.convIsometry_exists_perm_poly_shift`,
  `PaperLib.InformationTheory.convIsometry_exists_perm_laurentDiag`,
  `PaperLib.InformationTheory.convIsometry_iff_exists_perm_poly_shift`,
  `PaperLib.InformationTheory.convIsometry_iff_exists_perm_laurentDiag`.
* `PaperLib.InformationTheory.convIsometry_nonneg_shift_of_not_X_dvd`,
  `PaperLib.InformationTheory.convStrongIsometry_iff_monomialEquiv_of_forall_exists_natDegree_eq`.
-/

public section

noncomputable section

open Polynomial LaurentPolynomial Matrix TauCeti

namespace PaperLib.InformationTheory

/-! ### Convolutional code isometries and strong isometries -/

section Definitions

variable {F : Type*} [Semiring F] {n : ℕ}
  {C C₁ C₂ C₃ : Submodule F[X] (Fin n → F[X])}

/-- An `F[X]`-linear equivalence `φ : C₁ ≃ₗ[F[X]] C₂` between convolutional codes is an
isometry when it preserves `polyVecWeight` on every codeword. -/
@[expose] def IsConvIsometry (φ : C₁ ≃ₗ[F[X]] C₂) : Prop :=
  ∀ c : C₁, polyVecWeight (φ c : Fin n → F[X]) = polyVecWeight (c : Fin n → F[X])

/-- Definitional unfolding of `IsConvIsometry`. -/
theorem isConvIsometry_def (φ : C₁ ≃ₗ[F[X]] C₂) : IsConvIsometry φ ↔
    ∀ c : C₁, polyVecWeight (φ c : Fin n → F[X]) = polyVecWeight (c : Fin n → F[X]) := Iff.rfl

theorem IsConvIsometry.weight_eq {φ : C₁ ≃ₗ[F[X]] C₂} (hφ : IsConvIsometry φ) (c : C₁) :
    polyVecWeight (φ c : Fin n → F[X]) = polyVecWeight (c : Fin n → F[X]) := hφ c

theorem IsConvIsometry.refl (C : Submodule F[X] (Fin n → F[X])) :
    IsConvIsometry (LinearEquiv.refl F[X] C) := fun _ ↦ rfl

theorem IsConvIsometry.symm {φ : C₁ ≃ₗ[F[X]] C₂} (hφ : IsConvIsometry φ) : IsConvIsometry φ.symm :=
  fun c ↦ by have h := hφ (φ.symm c); rw [LinearEquiv.apply_symm_apply] at h; exact h.symm

theorem IsConvIsometry.trans {φ : C₁ ≃ₗ[F[X]] C₂} {ψ : C₂ ≃ₗ[F[X]] C₃}
    (hφ : IsConvIsometry φ) (hψ : IsConvIsometry ψ) : IsConvIsometry (φ.trans ψ) :=
  fun c ↦ (hψ (φ c)).trans (hφ c)

/-- An `F[X]`-linear equivalence `φ : C₁ ≃ₗ[F[X]] C₂` between convolutional codes is a strong
isometry when it is an isometry and preserves `polyVecDegree` on every codeword. -/
@[expose] def IsConvStrongIsometry (φ : C₁ ≃ₗ[F[X]] C₂) : Prop :=
  IsConvIsometry φ ∧
    ∀ c : C₁, polyVecDegree (φ c : Fin n → F[X]) = polyVecDegree (c : Fin n → F[X])

/-- Definitional unfolding of `IsConvStrongIsometry`. -/
theorem isConvStrongIsometry_def (φ : C₁ ≃ₗ[F[X]] C₂) : IsConvStrongIsometry φ ↔
    IsConvIsometry φ ∧
      ∀ c : C₁, polyVecDegree (φ c : Fin n → F[X]) = polyVecDegree (c : Fin n → F[X]) := Iff.rfl

theorem IsConvStrongIsometry.isConvIsometry {φ : C₁ ≃ₗ[F[X]] C₂}
    (hφ : IsConvStrongIsometry φ) : IsConvIsometry φ := hφ.1

theorem IsConvStrongIsometry.degree_eq {φ : C₁ ≃ₗ[F[X]] C₂}
    (hφ : IsConvStrongIsometry φ) (c : C₁) :
    polyVecDegree (φ c : Fin n → F[X]) = polyVecDegree (c : Fin n → F[X]) := hφ.2 c

theorem IsConvStrongIsometry.refl (C : Submodule F[X] (Fin n → F[X])) :
    IsConvStrongIsometry (LinearEquiv.refl F[X] C) := ⟨IsConvIsometry.refl C, fun _ ↦ rfl⟩

theorem IsConvStrongIsometry.symm {φ : C₁ ≃ₗ[F[X]] C₂} (hφ : IsConvStrongIsometry φ) :
    IsConvStrongIsometry φ.symm := ⟨hφ.1.symm, fun c ↦ by
  have h := hφ.2 (φ.symm c); rw [LinearEquiv.apply_symm_apply] at h; exact h.symm⟩

theorem IsConvStrongIsometry.trans {φ : C₁ ≃ₗ[F[X]] C₂} {ψ : C₂ ≃ₗ[F[X]] C₃}
    (hφ : IsConvStrongIsometry φ) (hψ : IsConvStrongIsometry ψ) :
    IsConvStrongIsometry (φ.trans ψ) := ⟨hφ.1.trans hψ.1, fun c ↦ (hψ.2 (φ c)).trans (hφ.2 c)⟩

/-- A convolutional code isomorphism `φ : C₁ ≃ₗ[F[X]] C₂` is a strong isometry if and only if
it is an isometry and preserves `polyVecNatDegree` on every codeword. -/
theorem isConvStrongIsometry_iff_natDegree (φ : C₁ ≃ₗ[F[X]] C₂) : IsConvStrongIsometry φ ↔
    IsConvIsometry φ ∧
      ∀ c : C₁, polyVecNatDegree (φ c : Fin n → F[X]) = polyVecNatDegree (c : Fin n → F[X]) := by
  rw [isConvStrongIsometry_def, and_congr_right_iff]; refine fun _ ↦ forall_congr' fun c ↦ ?_
  by_cases hc : (c : Fin n → F[X]) = 0
  · have : c = 0 := Subtype.ext hc; simp [this]
  · have hφc : (φ c : Fin n → F[X]) ≠ 0 :=
      fun h0 ↦ hc (congrArg Subtype.val (φ.map_eq_zero_iff.mp (Subtype.ext h0)))
    rw [polyVecDegree_eq_natCast_of_ne_zero hφc, polyVecDegree_eq_natCast_of_ne_zero hc,
      Nat.cast_inj]

theorem IsConvStrongIsometry.natDegree_eq {φ : C₁ ≃ₗ[F[X]] C₂}
    (hφ : IsConvStrongIsometry φ) (c : C₁) :
    polyVecNatDegree (φ c : Fin n → F[X]) = polyVecNatDegree (c : Fin n → F[X]) :=
  (isConvStrongIsometry_iff_natDegree φ).mp hφ |>.2 c

/-- An `F[X]`-linear equivalence preserving the Hamming weight of every degree-`j` coefficient
slice is a strong isometry. -/
theorem isConvStrongIsometry_of_forall_slice_hammingNorm_eq [DecidableEq F] (φ : C₁ ≃ₗ[F[X]] C₂)
    (hslice : ∀ (c : C₁) (j : ℕ),
      hammingNorm (polyVecCoeff (φ c : Fin n → F[X]) j) =
        hammingNorm (polyVecCoeff (c : Fin n → F[X]) j)) :
    IsConvStrongIsometry φ := by
  refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
  · rw [polyVecWeight_eq_sum_hammingNorm (fun ℓ ↦ Nat.lt_succ_of_le
        ((natDegree_le_polyVecNatDegree _ ℓ).trans (le_max_left _ _))),
      polyVecWeight_eq_sum_hammingNorm (fun ℓ ↦ Nat.lt_succ_of_le
        ((natDegree_le_polyVecNatDegree _ ℓ).trans (le_max_right _ _)))]
    exact Finset.sum_congr rfl fun j _ ↦ hslice c j
  · have hws : ∀ j, polyVecWeight (polyVecTrunc (φ c : Fin n → F[X]) j j) =
        polyVecWeight (polyVecTrunc (c : Fin n → F[X]) j j) := fun j ↦ by
      rw [polyVecWeight_polyVecTrunc_singleton, polyVecWeight_polyVecTrunc_singleton, hslice c j]
    by_cases hc : (c : Fin n → F[X]) = 0
    · have : c = 0 := Subtype.ext hc; simp [this]
    · have hφc : (φ c : Fin n → F[X]) ≠ 0 :=
        fun h0 ↦ hc (congrArg Subtype.val (φ.map_eq_zero_iff.mp (Subtype.ext h0)))
      rw [polyVecDegree_eq_natCast_of_ne_zero hφc, polyVecDegree_eq_natCast_of_ne_zero hc,
        Nat.cast_inj]
      have hd := (polyVecNatDegree_eq_iff_polyVecWeight_slice_of_ne_zero hc
        (polyVecNatDegree (c : Fin n → F[X]))).mp rfl
      exact (polyVecNatDegree_eq_iff_polyVecWeight_slice_of_ne_zero hφc _).mpr
        ⟨by simpa [hws] using hd.1, fun i hi ↦ by simpa [hws] using hd.2 i hi⟩

end Definitions

/-! ### Sufficient conditions for isometries and strong isometries -/

section Sufficient

private lemma card_support_X_pow_mul {F : Type*} [Field F] (k : ℕ) (p : F[X]) :
    (Polynomial.X ^ k * p).support.card = p.support.card := by
  classical
  simpa [polyVecWeight_eq_sum_card_support] using polyVecWeight_X_pow_mul k (fun _ : Fin 1 ↦ p)

private lemma card_support_C_mul {F : Type*} [Field F] (u : Fˣ) (p : F[X]) :
    (Polynomial.C (u : F) * p).support.card = p.support.card := by
  classical
  congr 1; ext k; simp [Polynomial.mem_support_iff, coeff_C_mul, u.ne_zero]

/-- A scalar monomial equivalence `monomialEquiv (Units.map C.toMonoidHom ∘ u) σ` induces a
strong isometry on any convolutional code it maps onto another. -/
theorem isConvStrongIsometry_of_monomialEquiv {F : Type*} [Field F] {n : ℕ}
    {C₁ C₂ : Submodule F[X] (Fin n → F[X])} (φ : C₁ ≃ₗ[F[X]] C₂)
    (u : Fin n → Fˣ) (σ : Equiv.Perm (Fin n))
    (hφ : ∀ c : C₁, (φ c : Fin n → F[X]) =
      monomialEquiv (Units.map Polynomial.C.toMonoidHom ∘ u) σ (c : Fin n → F[X])) :
    IsConvStrongIsometry φ := by
  refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
  · rw [hφ c, polyVecWeight_monomialEquiv_congr]
  · rw [hφ c, polyVecDegree_def, polyVecDegree_def]
    have hdeg : ∀ ℓ : Fin n,
        (monomialEquiv (Units.map Polynomial.C.toMonoidHom ∘ u) σ (c : Fin n → F[X]) ℓ).degree =
          ((c : Fin n → F[X]) (σ.symm ℓ)).degree := fun ℓ ↦ by
      simp [monomialEquiv_apply, Polynomial.degree_C_mul (u (σ.symm ℓ)).ne_zero]
    simp_rw [hdeg]
    refine le_antisymm (Finset.sup_le fun ℓ _ ↦ ?_) (Finset.sup_le fun ℓ _ ↦ ?_)
    · exact Finset.le_sup (f := fun j ↦ ((c : Fin n → F[X]) j).degree) (Finset.mem_univ (σ.symm ℓ))
    · simpa using Finset.le_sup (f := fun j ↦ ((c : Fin n → F[X]) (σ.symm j)).degree)
        (Finset.mem_univ (σ ℓ))

/-- Cleared-denominator polynomial shift and scalar monomial action implies `IsConvIsometry`. -/
theorem isConvIsometry_of_exists_perm_poly_shift {F : Type*} [Field F] {n : ℕ}
    {C₁ C₂ : Submodule F[X] (Fin n → F[X])} (φ : C₁ ≃ₗ[F[X]] C₂)
    (h : ∃ (σ : Equiv.Perm (Fin n)) (a : Fin n → Fˣ) (m : Fin n → ℤ),
      ∀ (c : C₁) (ℓ : Fin n),
        Polynomial.X ^ (-m ℓ).toNat * (φ c : Fin n → F[X]) ℓ =
          Polynomial.C (a ℓ : F) * Polynomial.X ^ (m ℓ).toNat * (c : Fin n → F[X]) (σ ℓ)) :
    IsConvIsometry φ := by
  obtain ⟨σ, a, m, h⟩ := h; intro c
  rw [polyVecWeight_eq_sum_card_support, polyVecWeight_eq_sum_card_support]
  have hcard : ∀ ℓ : Fin n,
      ((φ c : Fin n → F[X]) ℓ).support.card = ((c : Fin n → F[X]) (σ ℓ)).support.card := fun ℓ ↦ by
    have h1 := congrArg (fun p : F[X] ↦ p.support.card) (h c ℓ)
    rwa [card_support_X_pow_mul, mul_assoc, card_support_C_mul, card_support_X_pow_mul] at h1
  simp_rw [hcard]; exact Equiv.sum_comp σ fun ℓ ↦ ((c : Fin n → F[X]) ℓ).support.card

/-- Laurent-polynomial diagonal shift and permutation action implies `IsConvIsometry`. -/
theorem isConvIsometry_of_exists_perm_laurentDiag {F : Type*} [Field F] {n : ℕ}
    {C₁ C₂ : Submodule F[X] (Fin n → F[X])} (φ : C₁ ≃ₗ[F[X]] C₂)
    (h : ∃ (σ : Equiv.Perm (Fin n)) (a : Fin n → Fˣ) (m : Fin n → ℤ),
      ∀ (c : C₁) (ℓ : Fin n),
        Polynomial.toLaurentAlg ((φ c : Fin n → F[X]) ℓ) =
          LaurentPolynomial.C (a ℓ : F) * LaurentPolynomial.T (m ℓ) *
            Polynomial.toLaurentAlg ((c : Fin n → F[X]) (σ ℓ))) :
    IsConvIsometry φ := by
  obtain ⟨σ, a, m, h⟩ := h
  refine isConvIsometry_of_exists_perm_poly_shift φ ⟨σ, a, m, fun c ↦ ?_⟩; intro ℓ
  apply Polynomial.toLaurent_injective
  have hℓ := h c ℓ; simp only [Polynomial.coe_toLaurentAlg] at hℓ
  have hm : (m ℓ : ℤ) = ((m ℓ).toNat : ℤ) - ((-m ℓ).toNat : ℤ) := by omega
  have hT : LaurentPolynomial.T (m ℓ : ℤ) * LaurentPolynomial.T ((-m ℓ).toNat : ℤ) =
      (LaurentPolynomial.T ((m ℓ).toNat : ℤ) : LaurentPolynomial F) := by
    (conv_lhs => arg 1; rw [hm]); rw [LaurentPolynomial.T_sub, mul_assoc, LaurentPolynomial.T_mul,
      ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, one_mul]
  rw [map_mul, Polynomial.toLaurent_X_pow, mul_comm, hℓ]
  conv_rhs => rw [map_mul, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow]
  have h1 : LaurentPolynomial.C (a ℓ : F) * LaurentPolynomial.T (m ℓ) *
      Polynomial.toLaurent ((c : Fin n → F[X]) (σ ℓ)) *
      LaurentPolynomial.T ((-m ℓ).toNat : ℤ) =
      LaurentPolynomial.C (a ℓ : F) *
        (LaurentPolynomial.T (m ℓ) * LaurentPolynomial.T ((-m ℓ).toNat : ℤ)) *
        Polynomial.toLaurent ((c : Fin n → F[X]) (σ ℓ)) := by ring
  rw [h1, hT]

end Sufficient

/-! ### Dual-polynomial encoding and reciprocal-column orbit counting -/

section ClassificationHelpers

private lemma coeff_sum_range_succ_C_mul_X_pow {F : Type*} [Semiring F] (m : ℕ) (f : ℕ → F)
    (u : ℕ) : (∑ k ∈ Finset.range (m + 1), Polynomial.C (f k) * Polynomial.X ^ k).coeff u =
      if u ≤ m then f u else 0 := by
  rw [finsetSum_coeff]; simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hu
  · rw [Finset.sum_eq_single u]; · simp
    · intro k _ hku; simp [hku.symm]
    · intro hnu; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hu)) hnu
  · exact Finset.sum_eq_zero fun k hk ↦ by
      have hku : k ≠ u := fun h ↦ hu (h ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      simp [hku.symm]

private def truncPoly {F : Type*} [Semiring F] (s : ℕ) (p : F[X]) : F[X] :=
  ∑ k ∈ Finset.range (s + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ k

private lemma coeff_truncPoly {F : Type*} [Semiring F] (s : ℕ) (p : F[X]) (u : ℕ) :
    (truncPoly s p).coeff u = if u ≤ s then p.coeff u else 0 :=
  coeff_sum_range_succ_C_mul_X_pow s (fun k ↦ p.coeff k) u

private def truncVec {F : Type*} [Semiring F] {k : ℕ} (s : ℕ) (q : Fin k → F[X]) :
    Fin k → F[X] := fun i ↦ truncPoly s (q i)

private lemma truncVec_eq_self_of_natDegree_le {F : Type*} [Semiring F] {k s : ℕ}
    {q : Fin k → F[X]} (hq : polyVecNatDegree q ≤ s) : truncVec s q = q := by
  ext i u; rw [truncVec, coeff_truncPoly]; split_ifs with hu; · rfl
  · exact (coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt ((natDegree_le_polyVecNatDegree q i).trans hq) (not_le.mp hu))).symm

private def revPoly {F : Type*} [Semiring F] (m : ℕ) (p : F[X]) : F[X] :=
  ∑ r ∈ Finset.range (m + 1), Polynomial.C (p.coeff (m - r)) * Polynomial.X ^ r

private lemma coeff_revPoly {F : Type*} [Semiring F] (m : ℕ) (p : F[X]) (r : ℕ) :
    (revPoly m p).coeff r = if r ≤ m then p.coeff (m - r) else 0 :=
  coeff_sum_range_succ_C_mul_X_pow m (fun r ↦ p.coeff (m - r)) r

private lemma revPoly_C_mul {F : Type*} [CommSemiring F] (m : ℕ) (c : F) (p : F[X]) :
    revPoly m (Polynomial.C c * p) = Polynomial.C c * revPoly m p := by
  ext r; rw [coeff_revPoly]; simp only [coeff_C_mul]; rw [coeff_revPoly]; split_ifs <;> simp

private lemma poly_shift_of_X_pow_eq {F : Type*} [Field F] {a₁ a₂ : ℕ} {c : Fˣ} {p₁ p₂ : F[X]}
    (h : Polynomial.X ^ a₁ * p₂ = Polynomial.C (c : F) * Polynomial.X ^ a₂ * p₁) :
    let m : ℤ := (a₂ : ℤ) - (a₁ : ℤ)
    Polynomial.X ^ (-m).toNat * p₂ = Polynomial.C (c : F) * Polynomial.X ^ m.toNat * p₁ := by
  intro m; rcases le_total a₁ a₂ with hle | hle
  · have hm1 : (-m).toNat = 0 := by omega
    have hm2 : m.toNat = a₂ - a₁ := by omega
    rw [hm1, hm2, pow_zero, one_mul]; apply mul_left_cancel₀ (pow_ne_zero a₁ Polynomial.X_ne_zero)
    have ha : a₂ = a₁ + (a₂ - a₁) := (Nat.add_sub_of_le hle).symm
    calc Polynomial.X ^ a₁ * p₂ = Polynomial.C (c : F) * Polynomial.X ^ a₂ * p₁ := h
      _ = Polynomial.X ^ a₁ * (Polynomial.C (c : F) * Polynomial.X ^ (a₂ - a₁) * p₁) := by
          (conv_lhs => rw [ha, pow_add]); ring
  · have hm1 : (-m).toNat = a₁ - a₂ := by omega
    have hm2 : m.toNat = 0 := by omega
    rw [hm1, hm2, pow_zero, mul_one]; apply mul_left_cancel₀ (pow_ne_zero a₂ Polynomial.X_ne_zero)
    have ha : a₁ = a₂ + (a₁ - a₂) := (Nat.add_sub_of_le hle).symm
    calc Polynomial.X ^ a₂ * (Polynomial.X ^ (a₁ - a₂) * p₂) = Polynomial.X ^ a₁ * p₂ := by
          (conv_rhs => rw [ha, pow_add]); ring
      _ = Polynomial.C (c : F) * Polynomial.X ^ a₂ * p₁ := h
      _ = Polynomial.X ^ a₂ * (Polynomial.C (c : F) * p₁) := by ring

private def msgPoly {F : Type*} [Semiring F] {k : ℕ} (d : ℕ) (u : (Fin k × Fin (d + 1)) → F) :
    Fin k → F[X] := fun i ↦ ∑ s : Fin (d + 1), Polynomial.C (u (i, s)) * Polynomial.X ^ (s : ℕ)

private lemma msgPoly_single {F : Type*} [Semiring F] {k : ℕ} (d : ℕ) (i : Fin k)
    (s : Fin (d + 1)) :
    msgPoly d (Pi.single (i, s) (1 : F)) = Pi.single i (Polynomial.X ^ (s : ℕ)) := by
  classical
  funext i'; by_cases hi : i' = i
  · subst hi; simp only [msgPoly, Pi.single_eq_same]; rw [Finset.sum_eq_single s]; · simp
    · intro s' _ hs'
      rw [Pi.single_eq_of_ne (fun h ↦ hs' (Prod.ext_iff.mp h).2), Polynomial.C.map_zero, zero_mul]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  · simp only [msgPoly, Pi.single_eq_of_ne hi]; exact Finset.sum_eq_zero fun s' _ ↦ by
      rw [Pi.single_eq_of_ne (fun h ↦ hi (Prod.ext_iff.mp h).1), Polynomial.C.map_zero, zero_mul]

private def evalSlice {F : Type*} [CommSemiring F] (k n d : ℕ) (G : Matrix (Fin k) (Fin n) F[X]) :
    ((Fin k × Fin (d + 1)) → F) →ₗ[F] (Fin n × Fin (2 * d + 1) → F) where
  toFun u p := ((msgPoly d u ᵥ* G) p.1).coeff (p.2 : ℕ)
  map_add' u v := by
    have hadd : msgPoly d (u + v) = msgPoly d u + msgPoly d v := by
      ext i; simp [msgPoly, add_mul, Finset.sum_add_distrib]
    ext p; simp [hadd, add_vecMul]
  map_smul' r u := by
    have hsmul : msgPoly d (r • u) = Polynomial.C r • msgPoly d u := by
      ext i; simp [msgPoly, Finset.mul_sum, mul_assoc]
    ext p; simp [hsmul, smul_vecMul, smul_eq_mul, coeff_C_mul]

private lemma hammingNorm_evalSlice_eq_polyVecWeight {F : Type*} [CommSemiring F] [DecidableEq F]
    {k n d : ℕ} {G : Matrix (Fin k) (Fin n) F[X]} (hG : ∀ i ℓ, (G i ℓ).natDegree ≤ d)
    (u : (Fin k × Fin (d + 1)) → F) :
    hammingNorm (evalSlice k n d G u) = polyVecWeight (msgPoly d u ᵥ* G) := by
  let w := msgPoly d u ᵥ* G
  have hw : ∀ ℓ, (w ℓ).natDegree < 2 * d + 1 := fun ℓ ↦ Nat.lt_succ_of_le (by
    dsimp only [w]; rw [vecMul_eq_sum]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    have h1 : (msgPoly d u i).natDegree ≤ d := natDegree_sum_le_of_forall_le _ _ fun s _ ↦
      ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)).trans (Nat.lt_succ_iff.mp s.isLt)
    exact natDegree_mul_le.trans (by have := hG i ℓ; omega))
  rw [polyVecWeight_eq_sum_hammingNorm hw]
  have h1 : hammingNorm (evalSlice k n d G u) =
      ∑ p : Fin n × Fin (2 * d + 1), if (w p.1).coeff (p.2 : ℕ) ≠ 0 then 1 else 0 := by
    rw [hammingNorm, Finset.card_filter]; rfl
  rw [h1, Fintype.sum_prod_type]; dsimp only
  rw [Finset.sum_comm, Fin.sum_univ_eq_sum_range (f := fun j ↦
    ∑ x : Fin n, if (w x).coeff j ≠ 0 then 1 else 0)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hammingNorm, Finset.card_filter]; rfl

private def dualPoly {F : Type*} [Semiring F] (k n d : ℕ) (G : Matrix (Fin k) (Fin n) F[X])
    (p : Fin n × Fin (2 * d + 1)) : Fin k → F[X] :=
  fun i ↦ ∑ s ∈ Finset.range (d + 1),
    Polynomial.C (if s ≤ (p.2 : ℕ) then (G i p.1).coeff ((p.2 : ℕ) - s) else 0) * Polynomial.X ^ s

private lemma coeff_dualPoly {F : Type*} [Semiring F] (k n d : ℕ)
    (G : Matrix (Fin k) (Fin n) F[X]) (p : Fin n × Fin (2 * d + 1)) (i : Fin k) (s : ℕ) :
    (dualPoly k n d G p i).coeff s =
      if s ≤ d ∧ s ≤ (p.2 : ℕ) then (G i p.1).coeff ((p.2 : ℕ) - s) else 0 := by
  rw [dualPoly, coeff_sum_range_succ_C_mul_X_pow]
  by_cases h1 : s ≤ d <;> by_cases h2 : s ≤ (p.2 : ℕ) <;> simp [h1, h2]

private lemma dualPoly_perm_eq_of_monomialEquiv {F : Type*} [Field F] {k n d : ℕ}
    (G₁ G₂ : Matrix (Fin k) (Fin n) F[X])
    (α : (Fin n × Fin (2 * d + 1)) → Fˣ) (π : Equiv.Perm (Fin n × Fin (2 * d + 1)))
    (h : ∀ u, evalSlice k n d G₂ u = monomialEquiv α π (evalSlice k n d G₁ u))
    (p : Fin n × Fin (2 * d + 1)) (i : Fin k) :
    dualPoly k n d G₂ (π p) i = Polynomial.C (α p : F) * dualPoly k n d G₁ p i := by
  classical
  have heval : ∀ (G : Matrix (Fin k) (Fin n) F[X]) (s : Fin (d + 1)) (q : Fin n × Fin (2 * d + 1)),
      evalSlice k n d G (Pi.single (i, s) 1) q = (dualPoly k n d G q i).coeff (s : ℕ) :=
    fun G s q ↦ by
      rw [evalSlice, LinearMap.coe_mk, AddHom.coe_mk, msgPoly_single, single_vecMul,
        Pi.smul_apply, smul_eq_mul, coeff_X_pow_mul', coeff_dualPoly]
      simp [Nat.lt_succ_iff.mp s.isLt]
  ext r; by_cases hr : r ≤ d
  · let s : Fin (d + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
    have hp := congrFun (h (Pi.single (i, s) 1)) (π p)
    rw [monomialEquiv_apply, Equiv.symm_apply_apply, heval, heval] at hp
    simpa [s, coeff_C_mul] using hp
  · rw [coeff_dualPoly, coeff_C_mul, coeff_dualPoly]; simp [hr]

private abbrev colNonzero {F : Type*} [Semiring F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F[X]) (ℓ : Fin n) : Prop := ∃ i : Fin k, G i ℓ ≠ 0

private def colDegSet {F : Type*} [Semiring F] [DecidableEq F] {k n : ℕ} (d : ℕ)
    (G : Matrix (Fin k) (Fin n) F[X]) (ℓ : Fin n) : Finset ℕ :=
  (Finset.range (d + 1)).filter fun t ↦ ∃ i : Fin k, (G i ℓ).coeff t ≠ 0

private lemma colDegSet_nonempty {F : Type*} [Semiring F] [DecidableEq F] {k n d : ℕ}
    {G : Matrix (Fin k) (Fin n) F[X]} (hG : ∀ i ℓ, (G i ℓ).natDegree ≤ d)
    {ℓ : Fin n} (h : colNonzero G ℓ) : (colDegSet d G ℓ).Nonempty :=
  let ⟨i, hi⟩ := h; ⟨(G i ℓ).natDegree, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hG i ℓ)), ⟨i, leadingCoeff_ne_zero.mpr hi⟩⟩⟩

private def colMinDeg {F : Type*} [Semiring F] [DecidableEq F] {k n d : ℕ}
    (G : Matrix (Fin k) (Fin n) F[X]) (hG : ∀ i ℓ, (G i ℓ).natDegree ≤ d)
    {ℓ : Fin n} (h : colNonzero G ℓ) : ℕ := (colDegSet d G ℓ).min' (colDegSet_nonempty hG h)

private def colMaxDeg {F : Type*} [Semiring F] [DecidableEq F] {k n d : ℕ}
    (G : Matrix (Fin k) (Fin n) F[X]) (hG : ∀ i ℓ, (G i ℓ).natDegree ≤ d)
    {ℓ : Fin n} (h : colNonzero G ℓ) : ℕ := (colDegSet d G ℓ).max' (colDegSet_nonempty hG h)

private lemma colMinDeg_le_colMaxDeg {F : Type*} [Semiring F] [DecidableEq F] {k n d : ℕ}
    (G : Matrix (Fin k) (Fin n) F[X]) (hG : ∀ i ℓ, (G i ℓ).natDegree ≤ d)
    {ℓ : Fin n} (h : colNonzero G ℓ) : colMinDeg G hG h ≤ colMaxDeg G hG h :=
  Finset.min'_le _ _ (Finset.max'_mem (colDegSet d G ℓ) (colDegSet_nonempty hG h))

private lemma colMaxDeg_le {F : Type*} [Semiring F] [DecidableEq F] {k n d : ℕ}
    (G : Matrix (Fin k) (Fin n) F[X]) (hG : ∀ i ℓ, (G i ℓ).natDegree ≤ d)
    {ℓ : Fin n} (h : colNonzero G ℓ) : colMaxDeg G hG h ≤ d :=
  Nat.lt_succ_iff.mp (Finset.mem_range.mp
    (Finset.mem_filter.mp (Finset.max'_mem (colDegSet d G ℓ) (colDegSet_nonempty hG h))).1)

private lemma coeff_eq_zero_of_lt_colMinDeg {F : Type*} [Semiring F] [DecidableEq F] {k n d : ℕ}
    (G : Matrix (Fin k) (Fin n) F[X]) (hG : ∀ i ℓ, (G i ℓ).natDegree ≤ d)
    {ℓ : Fin n} (h : colNonzero G ℓ) (i : Fin k) {t : ℕ}
    (ht : t < colMinDeg G hG h) : (G i ℓ).coeff t = 0 := by
  by_contra hne; exact absurd (Finset.min'_le _ _ (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_ne_zero hne).trans (hG i ℓ))),
      ⟨i, hne⟩⟩)) (not_le.mpr ht)

private lemma coeff_eq_zero_of_colMaxDeg_lt {F : Type*} [Semiring F] [DecidableEq F] {k n d : ℕ}
    (G : Matrix (Fin k) (Fin n) F[X]) (hG : ∀ i ℓ, (G i ℓ).natDegree ≤ d)
    {ℓ : Fin n} (h : colNonzero G ℓ) (i : Fin k) {t : ℕ}
    (ht : colMaxDeg G hG h < t) : (G i ℓ).coeff t = 0 := by
  by_contra hne; exact absurd (Finset.le_max' _ _ (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_ne_zero hne).trans (hG i ℓ))),
      ⟨i, hne⟩⟩)) (not_le.mpr ht)

private def primRecipCol {F : Type*} [Semiring F] [DecidableEq F] {k n d : ℕ}
    (G : Matrix (Fin k) (Fin n) F[X]) (hG : ∀ i ℓ, (G i ℓ).natDegree ≤ d)
    {ℓ : Fin n} (h : colNonzero G ℓ) : Fin k → F[X] :=
  fun i ↦ ∑ u ∈ Finset.range (colMaxDeg G hG h - colMinDeg G hG h + 1),
    Polynomial.C ((G i ℓ).coeff (colMaxDeg G hG h - u)) * Polynomial.X ^ u

private lemma coeff_primRecipCol {F : Type*} [Semiring F] [DecidableEq F] {k n d : ℕ}
    (G : Matrix (Fin k) (Fin n) F[X]) (hG : ∀ i ℓ, (G i ℓ).natDegree ≤ d)
    {ℓ : Fin n} (h : colNonzero G ℓ) (i : Fin k) (u : ℕ) :
    (primRecipCol G hG h i).coeff u = if u ≤ colMaxDeg G hG h - colMinDeg G hG h then
      (G i ℓ).coeff (colMaxDeg G hG h - u) else 0 :=
  coeff_sum_range_succ_C_mul_X_pow (colMaxDeg G hG h - colMinDeg G hG h)
    (fun u ↦ (G i ℓ).coeff (colMaxDeg G hG h - u)) u

private lemma polyVecNatDegree_primRecipCol {F : Type*} [Semiring F] [DecidableEq F] {k n d : ℕ}
    (G : Matrix (Fin k) (Fin n) F[X]) (hG : ∀ i ℓ, (G i ℓ).natDegree ≤ d)
    {ℓ : Fin n} (h : colNonzero G ℓ) :
    polyVecNatDegree (primRecipCol G hG h) = colMaxDeg G hG h - colMinDeg G hG h := by
  have hab := colMinDeg_le_colMaxDeg G hG h; refine le_antisymm ?_ ?_
  · rw [polyVecNatDegree_le_iff]; exact fun i ↦ natDegree_le_iff_coeff_eq_zero.mpr fun u hu ↦ by
      rw [coeff_primRecipCol, ite_eq_right (not_le.mpr hu)]
  · obtain ⟨i, hi⟩ :=
      (Finset.mem_filter.mp (Finset.min'_mem (colDegSet d G ℓ) (colDegSet_nonempty hG h))).2
    refine le_trans (le_natDegree_of_ne_zero ?_)
      (natDegree_le_polyVecNatDegree (primRecipCol G hG h) i)
    rw [coeff_primRecipCol, ite_eq_left le_rfl, Nat.sub_sub_self hab]; exact hi

private lemma primRecipCol_spec {F : Type*} [Semiring F] [DecidableEq F] {k n d : ℕ}
    (G : Matrix (Fin k) (Fin n) F[X]) (hG : ∀ i ℓ, (G i ℓ).natDegree ≤ d)
    {ℓ : Fin n} (h : colNonzero G ℓ) :
    polyVecCoeff (primRecipCol G hG h) 0 ≠ 0 ∧ polyVecNatDegree (primRecipCol G hG h) ≤ d := by
  refine ⟨?_, (polyVecNatDegree_primRecipCol G hG h).le.trans
    ((Nat.sub_le _ _).trans (colMaxDeg_le G hG h))⟩
  obtain ⟨i, hi⟩ :=
    (Finset.mem_filter.mp (Finset.max'_mem (colDegSet d G ℓ) (colDegSet_nonempty hG h))).2
  intro h0; have hi0 := congrFun h0 i
  rw [polyVecCoeff_apply, coeff_primRecipCol, ite_eq_left (Nat.zero_le _), Nat.sub_zero] at hi0
  exact hi hi0

private lemma eq_X_pow_mul_revPoly_primRecipCol {F : Type*} [Semiring F] [DecidableEq F]
    {k n d : ℕ} (G : Matrix (Fin k) (Fin n) F[X]) (hG : ∀ i ℓ, (G i ℓ).natDegree ≤ d)
    {ℓ : Fin n} (h : colNonzero G ℓ) (i : Fin k) :
    G i ℓ = Polynomial.X ^ (colMinDeg G hG h) *
      revPoly (colMaxDeg G hG h - colMinDeg G hG h) (primRecipCol G hG h i) := by
  have hab := colMinDeg_le_colMaxDeg G hG h; ext t; rw [coeff_X_pow_mul']
  split_ifs with hat
  · rw [coeff_revPoly]; split_ifs with hta
    · rw [coeff_primRecipCol, ite_eq_left (Nat.sub_le _ _)]; congr 1; omega
    · exact coeff_eq_zero_of_colMaxDeg_lt G hG h i (by omega)
  · exact coeff_eq_zero_of_lt_colMinDeg G hG h i (not_le.mp hat)

private def polyVecRel (k : ℕ) (F : Type*) [Field F] (v₁ v₂ : Fin k → F[X]) : Prop :=
  ∃ c : Fˣ, ∀ i : Fin k, v₁ i = Polynomial.C (c : F) * v₂ i

private lemma polyVecRel_equivalence (k : ℕ) (F : Type*) [Field F] :
    Equivalence (polyVecRel k F) where
  refl v := ⟨1, fun i ↦ by simp⟩
  symm := fun ⟨c, hc⟩ ↦
    ⟨c⁻¹, fun i ↦ by rw [hc i, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]⟩
  trans := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦
    ⟨c₁ * c₂, fun i ↦ by rw [h₁ i, h₂ i, ← mul_assoc, ← map_mul, Units.val_mul]⟩

private def polyVecSetoid (k : ℕ) (F : Type*) [Field F] : Setoid (Fin k → F[X]) :=
  ⟨polyVecRel k F, polyVecRel_equivalence k F⟩

private lemma polyVecRel.polyVecNatDegree_eq {k : ℕ} {F : Type*} [Field F] {v₁ v₂ : Fin k → F[X]}
    (h : polyVecRel k F v₁ v₂) : polyVecNatDegree v₁ = polyVecNatDegree v₂ := by
  obtain ⟨c, hc⟩ := h; simp only [polyVecNatDegree_def]
  exact Finset.sup_congr rfl fun i _ ↦ by rw [hc i, Polynomial.natDegree_C_mul c.ne_zero]

private lemma polyVecRel.polyVecCoeff_zero_ne_zero_iff {k : ℕ} {F : Type*} [Field F]
    {v₁ v₂ : Fin k → F[X]} (h : polyVecRel k F v₁ v₂) :
    polyVecCoeff v₁ 0 ≠ 0 ↔ polyVecCoeff v₂ 0 ≠ 0 := by
  obtain ⟨c, hc⟩ := h; simp only [ne_eq, funext_iff, polyVecCoeff_apply]
  refine not_congr (forall_congr' fun i ↦ ?_)
  rw [hc i, coeff_C_mul, Pi.zero_apply, mul_eq_zero, or_iff_right c.ne_zero]

private lemma polyVecRel.truncVec {k s : ℕ} {F : Type*} [Field F] {v₁ v₂ : Fin k → F[X]}
    (h : polyVecRel k F v₁ v₂) :
    polyVecRel k F (PaperLib.InformationTheory.truncVec s v₁)
      (PaperLib.InformationTheory.truncVec s v₂) := by
  obtain ⟨c, hc⟩ := h; refine ⟨c, fun i ↦ ?_⟩; ext u
  rw [PaperLib.InformationTheory.truncVec, PaperLib.InformationTheory.truncVec, coeff_truncPoly,
    coeff_C_mul, coeff_truncPoly, hc i, coeff_C_mul]; split_ifs <;> simp

private def shiftVec {F : Type*} [Semiring F] {k : ℕ} (d : ℕ) (q₀ : Fin k → F[X]) :
    Fin k → F[X] := fun i ↦ Polynomial.X ^ (d - polyVecNatDegree q₀) * q₀ i

private lemma dualPoly_rel_shiftVec_iff {F : Type*} [Field F] [DecidableEq F] {k n d : ℕ}
    (G : Matrix (Fin k) (Fin n) F[X]) (hG : ∀ i ℓ, (G i ℓ).natDegree ≤ d)
    (q₀ : Fin k → F[X]) (hq₀_const : polyVecCoeff q₀ 0 ≠ 0) (hq₀_deg : polyVecNatDegree q₀ ≤ d)
    (ℓ : Fin n) (j : Fin (2 * d + 1)) :
    polyVecRel k F (dualPoly k n d G (ℓ, j)) (shiftVec d q₀) ↔
      ∃ h : colNonzero G ℓ, polyVecNatDegree q₀ ≤ polyVecNatDegree (primRecipCol G hG h) ∧
        (j : ℕ) = d + colMaxDeg G hG h - polyVecNatDegree q₀ ∧
        polyVecRel k F (truncVec (polyVecNatDegree q₀) (primRecipCol G hG h)) q₀ := by
  set s₀ := polyVecNatDegree q₀; have hq₀_ne : q₀ ≠ 0 := fun h0 ↦ hq₀_const (by simp [h0])
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, (q₀ i₀).coeff 0 ≠ 0 :=
    not_forall.mp fun h ↦ hq₀_const (funext h)
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin k, (q₀ i₁).coeff s₀ ≠ 0 :=
    not_forall.mp fun h ↦ (leadingCoeffVec_ne_zero_iff.mpr hq₀_ne) (funext h)
  constructor
  · rintro ⟨c, hc⟩
    have hd_ne : (dualPoly k n d G (ℓ, j) i₁).coeff d ≠ 0 := by
      rw [hc i₁, coeff_C_mul, shiftVec, coeff_X_pow_mul', ite_eq_left (Nat.sub_le d s₀),
        Nat.sub_sub_self hq₀_deg]; exact mul_ne_zero c.ne_zero hi₁
    have hcol : colNonzero G ℓ := by
      by_contra hzero; have hzero' : ∀ i, G i ℓ = 0 := fun i ↦ not_not.mp fun hi ↦ hzero ⟨i, hi⟩
      rw [coeff_dualPoly] at hd_ne; split_ifs at hd_ne <;> simp [hzero'] at hd_ne
    let a := colMinDeg G hG hcol; let b := colMaxDeg G hG hcol
    have hab := colMinDeg_le_colMaxDeg G hG hcol; have hbd := colMaxDeg_le G hG hcol
    have hd_le_j : d ≤ (j : ℕ) := by
      rw [coeff_dualPoly] at hd_ne; split_ifs at hd_ne with hle
      · exact hle.2
      · exact absurd rfl hd_ne
    have hda_le_j : d + a ≤ (j : ℕ) := by
      rw [coeff_dualPoly, ite_eq_left ⟨le_rfl, hd_le_j⟩] at hd_ne
      have hnotlt : ¬ ((j : ℕ) - d < a) :=
        fun hlt ↦ hd_ne (coeff_eq_zero_of_lt_colMinDeg G hG hcol i₁ hlt)
      change ¬ ((j : ℕ) - d < a) at hnotlt; omega
    have hj_le_db : (j : ℕ) ≤ d + b := by
      by_contra hgt; rw [coeff_dualPoly, ite_eq_left ⟨le_rfl, hd_le_j⟩] at hd_ne
      exact hd_ne (coeff_eq_zero_of_colMaxDeg_lt G hG hcol i₁ (by change b < (j : ℕ) - d; omega))
    obtain ⟨i₂, hi₂⟩ :=
      (Finset.mem_filter.mp (Finset.max'_mem (colDegSet d G ℓ) (colDegSet_nonempty hG hcol))).2
    have hr0_ne : (dualPoly k n d G (ℓ, j) i₂).coeff ((j : ℕ) - b) ≠ 0 := by
      rw [coeff_dualPoly, ite_eq_left ⟨by omega, Nat.sub_le _ _⟩]
      change (G i₂ ℓ).coeff ((j : ℕ) - ((j : ℕ) - b)) ≠ 0
      rw [Nat.sub_sub_self (le_trans hbd hd_le_j)]; exact hi₂
    have hds₀_le_jb : d - s₀ ≤ (j : ℕ) - b := by
      rw [hc i₂, coeff_C_mul, shiftVec, coeff_X_pow_mul'] at hr0_ne
      split_ifs at hr0_ne with hle
      · exact hle
      · simp at hr0_ne
    have hds₀_ne : (dualPoly k n d G (ℓ, j) i₀).coeff (d - s₀) ≠ 0 := by
      rw [hc i₀, coeff_C_mul, shiftVec, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
      exact mul_ne_zero c.ne_zero hi₀
    have hj_sub_ds₀_le_b : (j : ℕ) - (d - s₀) ≤ b := by
      rw [coeff_dualPoly, ite_eq_left ⟨Nat.sub_le d s₀, le_trans (Nat.sub_le d s₀) hd_le_j⟩]
        at hds₀_ne
      by_contra hlt; exact hds₀_ne (coeff_eq_zero_of_colMaxDeg_lt G hG hcol i₀ (not_le.mp hlt))
    have hj_eq : (j : ℕ) = d + b - s₀ := by omega
    have hs₀_le : s₀ ≤ polyVecNatDegree (primRecipCol G hG hcol) := by
      rw [polyVecNatDegree_primRecipCol]; omega
    refine ⟨hcol, hs₀_le, hj_eq, ⟨c, fun i ↦ ?_⟩⟩
    ext u; rw [truncVec, coeff_truncPoly, coeff_C_mul]; split_ifs with hu
    · have huba : u ≤ b - a := le_trans hu (by rwa [polyVecNatDegree_primRecipCol] at hs₀_le)
      rw [coeff_primRecipCol, ite_eq_left huba]; have hru : d - s₀ + u ≤ d := by omega
      have hci := congrArg (fun p : F[X] ↦ p.coeff (d - s₀ + u)) (hc i)
      rw [coeff_dualPoly, ite_eq_left ⟨hru, le_trans hru hd_le_j⟩, coeff_C_mul, shiftVec,
        coeff_X_pow_mul', ite_eq_left le_self_add, Nat.add_sub_cancel_left] at hci
      have hidx : (j : ℕ) - (d - s₀ + u) = b - u := by omega
      change (G i ℓ).coeff ((j : ℕ) - (d - s₀ + u)) = ↑c * (q₀ i).coeff u at hci; rwa [hidx] at hci
    · exact (mul_eq_zero_of_right _ (coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_le_polyVecNatDegree q₀ i) (not_le.mp hu)))).symm
  · rintro ⟨hcol, hs₀_le, hj_eq, ⟨c, hc⟩⟩
    let a := colMinDeg G hG hcol; let b := colMaxDeg G hG hcol
    have hab := colMinDeg_le_colMaxDeg G hG hcol; have hbd := colMaxDeg_le G hG hcol
    rw [polyVecNatDegree_primRecipCol] at hs₀_le; have hd_le_j : d ≤ (j : ℕ) := by omega
    refine ⟨c, fun i ↦ ?_⟩; ext r; rw [coeff_dualPoly, coeff_C_mul, shiftVec, coeff_X_pow_mul']
    by_cases hrd : r ≤ d
    · rw [ite_eq_left ⟨hrd, le_trans hrd hd_le_j⟩]; by_cases hds : d - s₀ ≤ r
      · rw [ite_eq_left hds]; let u := r - (d - s₀); have hus₀ : u ≤ s₀ := by omega
        have hidx : (j : ℕ) - r = b - u := by omega
        have hci := congrArg (fun p : F[X] ↦ p.coeff u) (hc i)
        rw [truncVec, coeff_truncPoly, ite_eq_left hus₀, coeff_primRecipCol,
          ite_eq_left (le_trans hus₀ hs₀_le), coeff_C_mul] at hci
        change (G i ℓ).coeff ((j : ℕ) - r) = ↑c * (q₀ i).coeff u; rw [hidx]; exact hci
      · rw [ite_eq_right hds, mul_zero]
        exact coeff_eq_zero_of_colMaxDeg_lt G hG hcol i (by change b < (j : ℕ) - r; omega)
    · rw [ite_eq_right (fun h ↦ hrd h.1), ite_eq_left (by omega), coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_le_polyVecNatDegree q₀ i) (by omega)), mul_zero]

private def colOrbit {F : Type*} [Field F] [DecidableEq F] {k n d : ℕ}
    (G : Matrix (Fin k) (Fin n) F[X]) (hG : ∀ i ℓ, (G i ℓ).natDegree ≤ d)
    (ℓ : Fin n) : Option (Quotient (polyVecSetoid k F)) :=
  if h : colNonzero G ℓ then some (Quotient.mk (polyVecSetoid k F) (primRecipCol G hG h)) else none

private def orbitFinset {F : Type*} [Field F] [DecidableEq F] {k n d : ℕ}
    [DecidableEq (Quotient (polyVecSetoid k F))]
    (G : Matrix (Fin k) (Fin n) F[X]) (hG : ∀ i ℓ, (G i ℓ).natDegree ≤ d) :
    Finset (Quotient (polyVecSetoid k F)) :=
  Finset.univ.biUnion fun ℓ ↦
    if h : colNonzero G ℓ then {Quotient.mk (polyVecSetoid k F) (primRecipCol G hG h)} else ∅

private lemma mem_orbitFinset {F : Type*} [Field F] [DecidableEq F] {k n d : ℕ}
    [DecidableEq (Quotient (polyVecSetoid k F))] (G : Matrix (Fin k) (Fin n) F[X])
    (hG : ∀ i ℓ, (G i ℓ).natDegree ≤ d) (c : Quotient (polyVecSetoid k F)) :
    c ∈ orbitFinset G hG ↔ ∃ (ℓ : Fin n) (h : colNonzero G ℓ),
      Quotient.mk (polyVecSetoid k F) (primRecipCol G hG h) = c := by
  rw [orbitFinset, Finset.mem_biUnion]
  refine ⟨fun ⟨ℓ, _, hmem⟩ ↦ ?_, fun ⟨ℓ, h, hmk⟩ ↦ ⟨ℓ, Finset.mem_univ ℓ, by simp [h, hmk]⟩⟩
  split_ifs at hmem with h
  · exact ⟨ℓ, h, (Finset.mem_singleton.mp hmem).symm⟩
  · simp at hmem

private lemma orbitFinset_spec {F : Type*} [Field F] [DecidableEq F] {k n d : ℕ}
    [DecidableEq (Quotient (polyVecSetoid k F))] {G₁ G₂ : Matrix (Fin k) (Fin n) F[X]}
    {hG₁ : ∀ i ℓ, (G₁ i ℓ).natDegree ≤ d} {hG₂ : ∀ i ℓ, (G₂ i ℓ).natDegree ≤ d}
    {c : Quotient (polyVecSetoid k F)} (hc : c ∈ orbitFinset G₁ hG₁ ∪ orbitFinset G₂ hG₂) :
    ∃ q : Fin k → F[X],
      Quotient.mk (polyVecSetoid k F) q = c ∧ polyVecCoeff q 0 ≠ 0 ∧ polyVecNatDegree q ≤ d := by
  rcases Finset.mem_union.mp hc with h1 | h2
  · obtain ⟨ℓ₁, hℓ₁, hmk⟩ := (mem_orbitFinset G₁ hG₁ _).mp h1
    exact ⟨primRecipCol G₁ hG₁ hℓ₁, hmk, primRecipCol_spec G₁ hG₁ hℓ₁⟩
  · obtain ⟨ℓ₂, hℓ₂, hmk⟩ := (mem_orbitFinset G₂ hG₂ _).mp h2
    exact ⟨primRecipCol G₂ hG₂ hℓ₂, hmk, primRecipCol_spec G₂ hG₂ hℓ₂⟩

private lemma card_fiberwise_colOrbit {F : Type*} [Field F] [DecidableEq F] {k n d : ℕ}
    (G : Matrix (Fin k) (Fin n) F[X]) (hG : ∀ i ℓ, (G i ℓ).natDegree ≤ d)
    (H : Finset (Fin n)) (T : Finset (Quotient (polyVecSetoid k F)))
    [DecidableEq (Quotient (polyVecSetoid k F))]
    (hH : ∀ ℓ ∈ H, ∃ h : colNonzero G ℓ,
      Quotient.mk (polyVecSetoid k F) (primRecipCol G hG h) ∈ T) :
    H.card = ∑ c ∈ T, (H.filter fun ℓ ↦ colOrbit G hG ℓ = some c).card := by
  classical
  let f : Fin n → Quotient (polyVecSetoid k F) := fun ℓ ↦
    if h : colNonzero G ℓ then Quotient.mk (polyVecSetoid k F) (primRecipCol G hG h)
    else Quotient.mk (polyVecSetoid k F) 0
  have hfT : ∀ ℓ ∈ H, f ℓ ∈ T := fun ℓ hℓ ↦ by
    obtain ⟨hcol, hc⟩ := hH ℓ hℓ; simpa [f, hcol] using hc
  rw [Finset.card_eq_sum_card_fiberwise hfT]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1; ext ℓ; simp only [Finset.mem_filter]; by_cases hcol : colNonzero G ℓ
  · simp [colOrbit, f, hcol]
  · exact ⟨fun ⟨hℓ, _⟩ ↦ absurd (hH ℓ hℓ).1 hcol, fun ⟨_, hc⟩ ↦ by simp [colOrbit, hcol] at hc⟩

private lemma colOrbit_fiber_card_eq {F : Type*} [Field F] [DecidableEq F] {k n d : ℕ}
    (G₁ G₂ : Matrix (Fin k) (Fin n) F[X])
    (hG₁ : ∀ i ℓ, (G₁ i ℓ).natDegree ≤ d) (hG₂ : ∀ i ℓ, (G₂ i ℓ).natDegree ≤ d)
    (hpair : ∀ q₀ : Fin k → F[X], polyVecCoeff q₀ 0 ≠ 0 → polyVecNatDegree q₀ ≤ d →
      Nat.card {p : Fin n × Fin (2 * d + 1) //
        polyVecRel k F (dualPoly k n d G₁ p) (shiftVec d q₀)} =
      Nat.card {p : Fin n × Fin (2 * d + 1) //
        polyVecRel k F (dualPoly k n d G₂ p) (shiftVec d q₀)}) :
    ∀ x : Option (Quotient (polyVecSetoid k F)),
      Nat.card {ℓ : Fin n // colOrbit G₁ hG₁ ℓ = x} =
      Nat.card {ℓ : Fin n // colOrbit G₂ hG₂ ℓ = x} := by
  classical
  let colCount : ∀ (G : Matrix (Fin k) (Fin n) F[X]),
      (∀ i ℓ, (G i ℓ).natDegree ≤ d) → (Fin k → F[X]) → ℕ := fun G hG q₀ ↦
    (Finset.univ.filter fun ℓ : Fin n ↦
      ∃ h : colNonzero G ℓ, polyVecRel k F (primRecipCol G hG h) q₀).card
  have hfilt_some : ∀ (G : Matrix (Fin k) (Fin n) F[X]) (hG : ∀ i ℓ, (G i ℓ).natDegree ≤ d)
      (q : Fin k → F[X]), (Finset.univ.filter fun ℓ : Fin n ↦
        colOrbit G hG ℓ = some (Quotient.mk (polyVecSetoid k F) q)) =
      Finset.univ.filter fun ℓ : Fin n ↦
        ∃ h : colNonzero G ℓ, polyVecRel k F (primRecipCol G hG h) q := fun G hG q ↦ by
    ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; dsimp only [colOrbit]
    split_ifs with h
    · simp only [Option.some.injEq, Quotient.eq]; exact ⟨fun hr ↦ ⟨h, hr⟩, fun ⟨_, hr⟩ ↦ hr⟩
    · simp [h]
  let Tall := orbitFinset G₁ hG₁ ∪ orbitFinset G₂ hG₂
  have hcolCount_eq : ∀ (r : ℕ) (hr : r ≤ d) (q₀ : Fin k → F[X]),
      polyVecCoeff q₀ 0 ≠ 0 → polyVecNatDegree q₀ = d - r →
      colCount G₁ hG₁ q₀ = colCount G₂ hG₂ q₀ := by
    intro r; induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr q₀ hq₀_const hq₀_deg
      set s₀ := d - r; have hq₀_le_d : polyVecNatDegree q₀ ≤ d := hq₀_deg ▸ Nat.sub_le d r
      have hdecomp : ∀ (G : Matrix (Fin k) (Fin n) F[X]) (hG : ∀ i ℓ, (G i ℓ).natDegree ≤ d),
          (Finset.univ.filter fun p : Fin n × Fin (2 * d + 1) ↦
            polyVecRel k F (dualPoly k n d G p) (shiftVec d q₀)).card = colCount G hG q₀ +
            (Finset.univ.filter fun ℓ : Fin n ↦ ∃ h : colNonzero G ℓ,
              s₀ < polyVecNatDegree (primRecipCol G hG h) ∧
                polyVecRel k F (truncVec s₀ (primRecipCol G hG h)) q₀).card := fun G hG ↦ by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        have hcol_split : ∀ ℓ : Fin n,
            (∑ j : Fin (2 * d + 1),
              if polyVecRel k F (dualPoly k n d G (ℓ, j)) (shiftVec d q₀) then 1 else 0) =
            (if ∃ h : colNonzero G ℓ, polyVecRel k F (primRecipCol G hG h) q₀ then 1 else 0) +
            (if ∃ h : colNonzero G ℓ, s₀ < polyVecNatDegree (primRecipCol G hG h) ∧
              polyVecRel k F (truncVec s₀ (primRecipCol G hG h)) q₀ then 1 else 0) := by
          intro ℓ; by_cases hcol : colNonzero G ℓ
          · let q := primRecipCol G hG hcol
            have hbd := colMaxDeg_le G hG hcol; have hab := colMinDeg_le_colMaxDeg G hG hcol
            have hqdeg := polyVecNatDegree_primRecipCol G hG hcol
            by_cases hs : s₀ ≤ polyVecNatDegree q
            · let j₀ : Fin (2 * d + 1) := ⟨d + colMaxDeg G hG hcol - s₀, by omega⟩
              have hj_iff : ∀ j : Fin (2 * d + 1),
                  polyVecRel k F (dualPoly k n d G (ℓ, j)) (shiftVec d q₀) ↔
                    j = j₀ ∧ polyVecRel k F (truncVec s₀ q) q₀ := fun j ↦ by
                rw [dualPoly_rel_shiftVec_iff G hG q₀ hq₀_const hq₀_le_d ℓ j]
                refine ⟨fun ⟨h', _, hj_eq, hr⟩ ↦ ?_, fun ⟨hj, hr⟩ ↦
                  ⟨hcol, by simpa [q, hq₀_deg] using hs, by rw [hj, hq₀_deg],
                    by simpa [q, hq₀_deg] using hr⟩⟩
                cases Subsingleton.elim h' hcol
                exact ⟨Fin.ext (by rw [hj_eq, hq₀_deg]), by simpa [q, hq₀_deg] using hr⟩
              simp_rw [hj_iff]
              have hsum : (∑ j : Fin (2 * d + 1),
                  if j = j₀ ∧ polyVecRel k F (truncVec s₀ q) q₀ then 1 else 0) =
                  if polyVecRel k F (truncVec s₀ q) q₀ then 1 else 0 := by
                by_cases hrel : polyVecRel k F (truncVec s₀ q) q₀ <;> simp [hrel]
              rw [hsum]; by_cases hrel : polyVecRel k F (truncVec s₀ q) q₀
              · rcases eq_or_lt_of_le hs with heq | hlt
                · have hrel' : polyVecRel k F q q₀ := by
                    simpa [truncVec_eq_self_of_natDegree_le (le_of_eq heq.symm)] using hrel
                  rw [ite_eq_left hrel, ite_eq_left ⟨hcol, hrel'⟩,
                    ite_eq_right fun ⟨_, hlt, _⟩ ↦ (not_lt.mpr (le_of_eq heq.symm)) hlt]
                · rw [ite_eq_left hrel, ite_eq_right fun ⟨_, hr'⟩ ↦
                      (ne_of_gt hlt) (hr'.polyVecNatDegree_eq.trans hq₀_deg),
                    ite_eq_left ⟨hcol, hlt, hrel⟩]
              · rw [ite_eq_right hrel, ite_eq_right fun ⟨_, hr'⟩ ↦ hrel (by
                    simpa [q, truncVec_eq_self_of_natDegree_le
                      (le_of_eq (hr'.polyVecNatDegree_eq.trans hq₀_deg))] using hr'),
                  ite_eq_right fun ⟨_, _, hr'⟩ ↦ hrel hr']
            · rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun hrel ↦
                  hs (by simpa [q, hq₀_deg] using
                    (dualPoly_rel_shiftVec_iff G hG q₀ hq₀_const hq₀_le_d ℓ j).mp hrel |>.2.1),
                ite_eq_right fun ⟨_, hr'⟩ ↦
                  hs (le_of_eq (hr'.polyVecNatDegree_eq.trans hq₀_deg).symm),
                ite_eq_right fun ⟨_, hlt, _⟩ ↦ hs (le_of_lt hlt)]; rfl
          · simp [Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun hrel ↦
              hcol ((dualPoly_rel_shiftVec_iff G hG q₀ hq₀_const hq₀_le_d ℓ j).mp hrel).1, hcol]
        simp_rw [hcol_split, Finset.sum_add_distrib, ← Finset.card_filter]; congr 1
      let T := Tall.filter fun c ↦ ∃ q : Fin k → F[X],
        Quotient.mk (polyVecSetoid k F) q = c ∧
        s₀ < polyVecNatDegree q ∧ polyVecRel k F (truncVec s₀ q) q₀
      have hT_fiber : ∀ c ∈ T,
          (Finset.univ.filter fun ℓ : Fin n ↦ colOrbit G₁ hG₁ ℓ = some c).card =
          (Finset.univ.filter fun ℓ : Fin n ↦ colOrbit G₂ hG₂ ℓ = some c).card := fun c hc ↦ by
        obtain ⟨q, rfl, hsq, _⟩ := (Finset.mem_filter.mp hc).2
        obtain ⟨q', hmk, hconst', hdeg'⟩ := orbitFinset_spec (Finset.mem_filter.mp hc).1
        have hrel : polyVecRel k F q' q := Quotient.exact hmk
        have hq_deg : polyVecNatDegree q ≤ d := hrel.polyVecNatDegree_eq ▸ hdeg'
        rw [hfilt_some G₁ hG₁ q, hfilt_some G₂ hG₂ q]
        exact ih (d - polyVecNatDegree q) (by omega) (Nat.sub_le _ _) q
          (hrel.polyVecCoeff_zero_ne_zero_iff.mp hconst') (by omega)
      have hhigher : ∀ (G : Matrix (Fin k) (Fin n) F[X])
          (hG : ∀ i ℓ, (G i ℓ).natDegree ≤ d) (hsub : orbitFinset G hG ⊆ Tall),
          (Finset.univ.filter fun ℓ : Fin n ↦
            ∃ h : colNonzero G ℓ, s₀ < polyVecNatDegree (primRecipCol G hG h) ∧
              polyVecRel k F (truncVec s₀ (primRecipCol G hG h)) q₀).card =
          ∑ c ∈ T, (Finset.univ.filter fun ℓ : Fin n ↦ colOrbit G hG ℓ = some c).card :=
        fun G hG hsub ↦ by
        let H := Finset.univ.filter fun ℓ : Fin n ↦
          ∃ h : colNonzero G ℓ, s₀ < polyVecNatDegree (primRecipCol G hG h) ∧
            polyVecRel k F (truncVec s₀ (primRecipCol G hG h)) q₀
        rw [card_fiberwise_colOrbit G hG H T fun ℓ hℓ ↦ by
          obtain ⟨hcol, hlt, hrel⟩ := (Finset.mem_filter.mp hℓ).2
          exact ⟨hcol, Finset.mem_filter.mpr ⟨hsub ((mem_orbitFinset G hG _).mpr ⟨ℓ, hcol, rfl⟩),
            primRecipCol G hG hcol, rfl, hlt, hrel⟩⟩]
        refine Finset.sum_congr rfl fun c hc ↦ ?_; congr 1; ext ℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, H]
        refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
        have hcol : colNonzero G ℓ := by by_contra hn; simp [colOrbit, hn] at h
        simp only [colOrbit, hcol, ↓reduceDIte, Option.some.injEq] at h
        obtain ⟨q, hmk, hlt, hrel⟩ := (Finset.mem_filter.mp hc).2
        have hqrel : polyVecRel k F (primRecipCol G hG hcol) q := Quotient.exact (h.trans hmk.symm)
        exact ⟨hcol, hqrel.polyVecNatDegree_eq ▸ hlt,
          (polyVecRel_equivalence k F).trans hqrel.truncVec hrel⟩
      have hd1 := hdecomp G₁ hG₁; have hd2 := hdecomp G₂ hG₂
      have hp := hpair q₀ hq₀_const hq₀_le_d
      simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hp
      erw [hhigher G₁ hG₁ Finset.subset_union_left] at hd1
      erw [hhigher G₂ hG₂ Finset.subset_union_right] at hd2
      rw [Finset.sum_congr rfl hT_fiber] at hd1; erw [hp] at hd1; omega
  have hsome : ∀ c : Quotient (polyVecSetoid k F),
      (Finset.univ.filter fun ℓ : Fin n ↦ colOrbit G₁ hG₁ ℓ = some c).card =
      (Finset.univ.filter fun ℓ : Fin n ↦ colOrbit G₂ hG₂ ℓ = some c).card := fun c ↦ by
    by_cases hc : c ∈ Tall
    · obtain ⟨q₀, rfl, hconst, hdeg⟩ := orbitFinset_spec hc
      rw [hfilt_some G₁ hG₁ q₀, hfilt_some G₂ hG₂ q₀]
      exact hcolCount_eq (d - polyVecNatDegree q₀) (Nat.sub_le _ _) q₀ hconst (by omega)
    · have hempty : ∀ (G : Matrix (Fin k) (Fin n) F[X])
          (hG : ∀ i ℓ, (G i ℓ).natDegree ≤ d) (hnot : c ∉ orbitFinset G hG),
          (Finset.univ.filter fun ℓ : Fin n ↦ colOrbit G hG ℓ = some c) = ∅ := fun G hG hnot ↦ by
        rw [Finset.filter_eq_empty_iff]; intro ℓ _ heq
        dsimp only [colOrbit] at heq; split_ifs at heq with h
        exact hnot ((mem_orbitFinset G hG _).mpr ⟨ℓ, h, Option.some.inj heq⟩)
      rw [hempty G₁ hG₁ fun h1 ↦ hc (Finset.mem_union_left _ h1),
        hempty G₂ hG₂ fun h2 ↦ hc (Finset.mem_union_right _ h2)]
  intro x; rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  rcases x with _ | c
  · have hnone : ∀ (G : Matrix (Fin k) (Fin n) F[X])
        (hG : ∀ i ℓ, (G i ℓ).natDegree ≤ d) (hsub : orbitFinset G hG ⊆ Tall),
        (Finset.univ.filter fun ℓ : Fin n ↦ colOrbit G hG ℓ = none).card +
          ∑ c ∈ Tall, (Finset.univ.filter fun ℓ : Fin n ↦ colOrbit G hG ℓ = some c).card = n :=
      fun G hG hsub ↦ by
      let S := Finset.univ.filter fun ℓ : Fin n ↦ colOrbit G hG ℓ ≠ none
      have hsplit :
          (Finset.univ.filter fun ℓ : Fin n ↦ colOrbit G hG ℓ = none).card + S.card = n := by
        simpa [S, Finset.card_univ, Fintype.card_fin] using
          Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
            (p := fun ℓ ↦ colOrbit G hG ℓ = none)
      have hS : S.card = ∑ c ∈ Tall,
          (Finset.univ.filter fun ℓ : Fin n ↦ colOrbit G hG ℓ = some c).card := by
        rw [card_fiberwise_colOrbit G hG S Tall fun ℓ hℓ ↦ by
          have hcol : colNonzero G ℓ := by
            by_contra hn; exact (Finset.mem_filter.mp hℓ).2 (by simp [colOrbit, hn])
          exact ⟨hcol, hsub ((mem_orbitFinset G hG _).mpr ⟨ℓ, hcol, rfl⟩)⟩]
        refine Finset.sum_congr rfl fun c _ ↦ ?_; congr 1; ext ℓ
        simp only [S, Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by simp [h2]⟩, h2⟩⟩
      omega
    have hn1 := hnone G₁ hG₁ Finset.subset_union_left
    have hn2 := hnone G₂ hG₂ Finset.subset_union_right
    have hsum := Finset.sum_congr rfl fun c (_ : c ∈ Tall) ↦ hsome c; omega
  · exact hsome c

end ClassificationHelpers

/-! ### Gluesing-Luerssen's Isometry Classification Theorem -/

section Classification

/-- **Gluesing-Luerssen's Isometry Classification Theorem (cleared-denominator polynomial form)**:
for any `F[X]`-linear isometry `φ : C₁ ≃ₗ[F[X]] C₂` between convolutional codes over a field `F`,
there exist a coordinate permutation `σ : Equiv.Perm (Fin n)`, nonzero scalars `a : Fin n → Fˣ`,
and integer delay shifts `m : Fin n → ℤ` such that
`X ^ (-m ℓ).toNat * (φ c) ℓ = C (a ℓ : F) * X ^ (m ℓ).toNat * c (σ ℓ)` for all `c ∈ C₁`
and `ℓ : Fin n`. -/
theorem convIsometry_exists_perm_poly_shift
    {F : Type*} [Field F] {n : ℕ}
    {C₁ C₂ : Submodule F[X] (Fin n → F[X])} (φ : C₁ ≃ₗ[F[X]] C₂) (hφ : IsConvIsometry φ) :
    ∃ (σ : Equiv.Perm (Fin n)) (a : Fin n → Fˣ) (m : Fin n → ℤ),
      ∀ (c : C₁) (ℓ : Fin n),
        Polynomial.X ^ (-m ℓ).toNat * (φ c : Fin n → F[X]) ℓ =
          Polynomial.C (a ℓ : F) * Polynomial.X ^ (m ℓ).toNat * (c : Fin n → F[X]) (σ ℓ) := by
  classical
  obtain ⟨G₁, hG₁⟩ := exists_isConvGenMatrix C₁; let k := convRank C₁
  let G₂ : Matrix (Fin k) (Fin n) F[X] :=
    Matrix.of fun i ↦ (φ ⟨G₁.row i, hG₁.row_mem i⟩ : Fin n → F[X])
  let d : ℕ := max (Finset.univ.sup fun p : Fin k × Fin n ↦ (G₁ p.1 p.2).natDegree)
    (Finset.univ.sup fun p : Fin k × Fin n ↦ (G₂ p.1 p.2).natDegree)
  have hG₁deg : ∀ i ℓ, (G₁ i ℓ).natDegree ≤ d := fun i ℓ ↦
    (Finset.le_sup (f := fun p : Fin k × Fin n ↦ (G₁ p.1 p.2).natDegree)
      (Finset.mem_univ (i, ℓ))).trans (le_max_left _ _)
  have hG₂deg : ∀ i ℓ, (G₂ i ℓ).natDegree ≤ d := fun i ℓ ↦
    (Finset.le_sup (f := fun p : Fin k × Fin n ↦ (G₂ p.1 p.2).natDegree)
      (Finset.mem_univ (i, ℓ))).trans (le_max_right _ _)
  have hφ_vecMul : ∀ u : Fin k → F[X],
      (φ ⟨u ᵥ* G₁, (hG₁.mem_iff_exists_vecMul (u ᵥ* G₁)).mpr ⟨u, rfl⟩⟩ : Fin n → F[X]) =
        u ᵥ* G₂ := fun u ↦ by
    have hc_eq : (⟨u ᵥ* G₁, (hG₁.mem_iff_exists_vecMul (u ᵥ* G₁)).mpr ⟨u, rfl⟩⟩ : C₁) =
        ∑ i : Fin k, u i • ⟨G₁.row i, hG₁.row_mem i⟩ := by ext ℓ; simp [vecMul_eq_sum]
    rw [hc_eq]; simp_rw [map_sum, map_smul]; ext ℓ; simp [G₂, vecMul_eq_sum]
  have hwt : ∀ u : (Fin k × Fin (d + 1)) → F,
      hammingNorm (evalSlice k n d G₁ u) = hammingNorm (evalSlice k n d G₂ u) := fun u ↦ by
    rw [hammingNorm_evalSlice_eq_polyVecWeight hG₁deg,
      hammingNorm_evalSlice_eq_polyVecWeight hG₂deg]
    have h1 := (hφ.weight_eq ⟨msgPoly d u ᵥ* G₁,
      (hG₁.mem_iff_exists_vecMul (msgPoly d u ᵥ* G₁)).mpr ⟨msgPoly d u, rfl⟩⟩).symm
    rwa [hφ_vecMul (msgPoly d u)] at h1
  obtain ⟨α, π, hmon⟩ := exists_monomialEquiv_of_forall_hammingNorm_eq_field
    (evalSlice k n d G₁) (evalSlice k n d G₂) hwt
  have hdual := dualPoly_perm_eq_of_monomialEquiv G₁ G₂ α π hmon
  have hpair : ∀ q₀ : Fin k → F[X], polyVecCoeff q₀ 0 ≠ 0 → polyVecNatDegree q₀ ≤ d →
      Nat.card {p : Fin n × Fin (2 * d + 1) //
        polyVecRel k F (dualPoly k n d G₁ p) (shiftVec d q₀)} =
      Nat.card {p : Fin n × Fin (2 * d + 1) //
        polyVecRel k F (dualPoly k n d G₂ p) (shiftVec d q₀)} := fun q₀ _ _ ↦
    Nat.card_congr (Equiv.subtypeEquiv π fun p ↦
      ⟨fun hp ↦ (polyVecRel_equivalence k F).trans ⟨α p, hdual p⟩ hp,
       fun hp' ↦ (polyVecRel_equivalence k F).trans
         ((polyVecRel_equivalence k F).symm ⟨α p, hdual p⟩) hp'⟩)
  have hfiber := colOrbit_fiber_card_eq G₁ G₂ hG₁deg hG₂deg hpair
  let ψ : ∀ x : Option (Quotient (polyVecSetoid k F)),
      {ℓ : Fin n // colOrbit G₂ hG₂deg ℓ = x} ≃ {ℓ' : Fin n // colOrbit G₁ hG₁deg ℓ' = x} :=
    fun x ↦ Fintype.equivOfCardEq (by
      rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]; exact (hfiber x).symm)
  let sigmaFiber : ∀ (f : Fin n → Option (Quotient (polyVecSetoid k F))),
      (Σ x, {ℓ : Fin n // f ℓ = x}) ≃ Fin n :=
    fun f ↦ ⟨fun x ↦ x.2.1, fun ℓ ↦ ⟨f ℓ, ⟨ℓ, rfl⟩⟩, fun ⟨_, _, rfl⟩ ↦ rfl, fun _ ↦ rfl⟩
  let σ : Equiv.Perm (Fin n) := (sigmaFiber (colOrbit G₂ hG₂deg)).symm.trans
    ((Equiv.sigmaCongrRight ψ).trans (sigmaFiber (colOrbit G₁ hG₁deg)))
  have hσ : ∀ ℓ : Fin n, colOrbit G₁ hG₁deg (σ ℓ) = colOrbit G₂ hG₂deg ℓ :=
    fun ℓ ↦ (ψ (colOrbit G₂ hG₂deg ℓ) ⟨ℓ, rfl⟩).2
  have hex : ∀ ℓ : Fin n, ∃ (u : Fˣ) (m : ℤ), ∀ i : Fin k,
      Polynomial.X ^ (-m).toNat * G₂ i ℓ =
        Polynomial.C (u : F) * Polynomial.X ^ m.toNat * G₁ i (σ ℓ) := fun ℓ ↦ by
    have hℓ := hσ ℓ; by_cases h2 : colNonzero G₂ ℓ
    · have h1 : colNonzero G₁ (σ ℓ) := by by_contra hn; simp [colOrbit, h2, hn] at hℓ
      simp only [colOrbit, h2, ↓reduceDIte, h1, Option.some.injEq] at hℓ
      obtain ⟨u, hu⟩ := Quotient.exact hℓ.symm
      have hdeg_eq : colMaxDeg G₂ hG₂deg h2 - colMinDeg G₂ hG₂deg h2 =
          colMaxDeg G₁ hG₁deg h1 - colMinDeg G₁ hG₁deg h1 := by
        have hd := polyVecRel.polyVecNatDegree_eq ⟨u, hu⟩
        rwa [polyVecNatDegree_primRecipCol, polyVecNatDegree_primRecipCol] at hd
      refine ⟨u, (colMinDeg G₂ hG₂deg h2 : ℤ) - (colMinDeg G₁ hG₁deg h1 : ℤ), fun i ↦
        poly_shift_of_X_pow_eq ?_⟩
      calc Polynomial.X ^ colMinDeg G₁ hG₁deg h1 * G₂ i ℓ
          = Polynomial.X ^ colMinDeg G₁ hG₁deg h1 *
              (Polynomial.X ^ colMinDeg G₂ hG₂deg h2 *
                revPoly (colMaxDeg G₂ hG₂deg h2 - colMinDeg G₂ hG₂deg h2)
                  (primRecipCol G₂ hG₂deg h2 i)) := by
              rw [← eq_X_pow_mul_revPoly_primRecipCol G₂ hG₂deg h2 i]
        _ = Polynomial.X ^ colMinDeg G₁ hG₁deg h1 *
              (Polynomial.X ^ colMinDeg G₂ hG₂deg h2 *
                (Polynomial.C (u : F) *
                  revPoly (colMaxDeg G₁ hG₁deg h1 - colMinDeg G₁ hG₁deg h1)
                    (primRecipCol G₁ hG₁deg h1 i))) := by rw [hu i, hdeg_eq, revPoly_C_mul]
        _ = Polynomial.C (u : F) * Polynomial.X ^ colMinDeg G₂ hG₂deg h2 *
              (Polynomial.X ^ colMinDeg G₁ hG₁deg h1 *
                revPoly (colMaxDeg G₁ hG₁deg h1 - colMinDeg G₁ hG₁deg h1)
                  (primRecipCol G₁ hG₁deg h1 i)) := by ring
        _ = Polynomial.C (u : F) * Polynomial.X ^ colMinDeg G₂ hG₂deg h2 * G₁ i (σ ℓ) := by
              rw [← eq_X_pow_mul_revPoly_primRecipCol G₁ hG₁deg h1 i]
    · have h1 : ¬ colNonzero G₁ (σ ℓ) := fun hc ↦ by simp [colOrbit, h2, hc] at hℓ
      refine ⟨1, 0, fun i ↦ ?_⟩
      simp [not_not.mp fun hn ↦ h2 ⟨i, hn⟩, not_not.mp fun hn ↦ h1 ⟨i, hn⟩]
  choose a m ham using hex; refine ⟨σ, a, m, fun c ℓ ↦ ?_⟩
  obtain ⟨u, hu⟩ := (hG₁.mem_iff_exists_vecMul (c : Fin n → F[X])).mp c.2
  have hc_sub : c = ⟨u ᵥ* G₁, (hG₁.mem_iff_exists_vecMul (u ᵥ* G₁)).mpr ⟨u, rfl⟩⟩ :=
    Subtype.ext hu.symm
  rw [hc_sub, hφ_vecMul u]
  simp only [vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc Polynomial.X ^ (-m ℓ).toNat * (u i * G₂ i ℓ)
      = u i * (Polynomial.X ^ (-m ℓ).toNat * G₂ i ℓ) := by ring
    _ = u i * (Polynomial.C (a ℓ : F) * Polynomial.X ^ (m ℓ).toNat * G₁ i (σ ℓ)) := by rw [ham ℓ i]
    _ = Polynomial.C (a ℓ : F) * Polynomial.X ^ (m ℓ).toNat * (u i * G₁ i (σ ℓ)) := by ring

/-- **Gluesing-Luerssen's Isometry Classification Theorem (Laurent-polynomial form)**:
for any `F[X]`-linear isometry `φ : C₁ ≃ₗ[F[X]] C₂` between convolutional codes over a field `F`,
there exist a coordinate permutation `σ : Equiv.Perm (Fin n)`, nonzero scalars `a : Fin n → Fˣ`,
and integer delay shifts `m : Fin n → ℤ` such that
`toLaurentAlg ((φ c) ℓ) = C (a ℓ : F) * T (m ℓ) * toLaurentAlg (c (σ ℓ))` for all `c ∈ C₁`
and `ℓ : Fin n`. -/
theorem convIsometry_exists_perm_laurentDiag
    {F : Type*} [Field F] {n : ℕ}
    {C₁ C₂ : Submodule F[X] (Fin n → F[X])} (φ : C₁ ≃ₗ[F[X]] C₂) (hφ : IsConvIsometry φ) :
    ∃ (σ : Equiv.Perm (Fin n)) (a : Fin n → Fˣ) (m : Fin n → ℤ),
      ∀ (c : C₁) (ℓ : Fin n),
        Polynomial.toLaurentAlg ((φ c : Fin n → F[X]) ℓ) =
          LaurentPolynomial.C (a ℓ : F) * LaurentPolynomial.T (m ℓ) *
            Polynomial.toLaurentAlg ((c : Fin n → F[X]) (σ ℓ)) := by
  obtain ⟨σ, a, m, h⟩ := convIsometry_exists_perm_poly_shift φ hφ
  refine ⟨σ, a, m, fun c ↦ ?_⟩; intro ℓ
  have hℓ := congrArg Polynomial.toLaurent (h c ℓ)
  simp only [map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C,
    Polynomial.coe_toLaurentAlg] at hℓ ⊢
  have hm : (m ℓ : ℤ) = ((m ℓ).toNat : ℤ) - ((-m ℓ).toNat : ℤ) := by omega
  have hT : LaurentPolynomial.T ((m ℓ).toNat : ℤ) * LaurentPolynomial.T (-((-m ℓ).toNat : ℤ)) =
      (LaurentPolynomial.T (m ℓ : ℤ) : LaurentPolynomial F) := by
    (conv_rhs => rw [hm]); rw [LaurentPolynomial.T_sub]
  have h1 : Polynomial.toLaurent ((φ c : Fin n → F[X]) ℓ) =
      (LaurentPolynomial.T ((-m ℓ).toNat : ℤ) * Polynomial.toLaurent ((φ c : Fin n → F[X]) ℓ)) *
        LaurentPolynomial.T (-((-m ℓ).toNat : ℤ)) := by
    rw [mul_comm (LaurentPolynomial.T ((-m ℓ).toNat : ℤ)), mul_assoc,
      ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
  rw [h1, hℓ]
  have h2 : (LaurentPolynomial.C (a ℓ : F) * LaurentPolynomial.T ((m ℓ).toNat : ℤ) *
      Polynomial.toLaurent ((c : Fin n → F[X]) (σ ℓ))) *
      LaurentPolynomial.T (-((-m ℓ).toNat : ℤ)) =
      LaurentPolynomial.C (a ℓ : F) *
        (LaurentPolynomial.T ((m ℓ).toNat : ℤ) * LaurentPolynomial.T (-((-m ℓ).toNat : ℤ))) *
        Polynomial.toLaurent ((c : Fin n → F[X]) (σ ℓ)) := by ring
  rw [h2, hT]

/-- Characterization of convolutional code isometries via cleared-denominator polynomial shifts. -/
theorem convIsometry_iff_exists_perm_poly_shift
    {F : Type*} [Field F] {n : ℕ}
    {C₁ C₂ : Submodule F[X] (Fin n → F[X])} (φ : C₁ ≃ₗ[F[X]] C₂) :
    IsConvIsometry φ ↔
      ∃ (σ : Equiv.Perm (Fin n)) (a : Fin n → Fˣ) (m : Fin n → ℤ),
        ∀ (c : C₁) (ℓ : Fin n),
          Polynomial.X ^ (-m ℓ).toNat * (φ c : Fin n → F[X]) ℓ =
            Polynomial.C (a ℓ : F) * Polynomial.X ^ (m ℓ).toNat * (c : Fin n → F[X]) (σ ℓ) :=
  ⟨convIsometry_exists_perm_poly_shift φ, isConvIsometry_of_exists_perm_poly_shift φ⟩

/-- Characterization of convolutional code isometries via Laurent-polynomial diagonal shifts. -/
theorem convIsometry_iff_exists_perm_laurentDiag
    {F : Type*} [Field F] {n : ℕ}
    {C₁ C₂ : Submodule F[X] (Fin n → F[X])} (φ : C₁ ≃ₗ[F[X]] C₂) :
    IsConvIsometry φ ↔
      ∃ (σ : Equiv.Perm (Fin n)) (a : Fin n → Fˣ) (m : Fin n → ℤ),
        ∀ (c : C₁) (ℓ : Fin n),
          Polynomial.toLaurentAlg ((φ c : Fin n → F[X]) ℓ) =
            LaurentPolynomial.C (a ℓ : F) * LaurentPolynomial.T (m ℓ) *
              Polynomial.toLaurentAlg ((c : Fin n → F[X]) (σ ℓ)) :=
  ⟨convIsometry_exists_perm_laurentDiag φ, isConvIsometry_of_exists_perm_laurentDiag φ⟩

/-- If every active coordinate projection of `C₁` contains a codeword not divisible by `X`, then
any isometry `φ : C₁ ≃ₗ[F[X]] C₂` is represented by nonnegative shifts `m : Fin n → ℕ`. -/
theorem convIsometry_nonneg_shift_of_not_X_dvd
    {F : Type*} [Field F] {n : ℕ}
    {C₁ C₂ : Submodule F[X] (Fin n → F[X])} (φ : C₁ ≃ₗ[F[X]] C₂) (hφ : IsConvIsometry φ)
    (hdelay : ∀ j : Fin n, (∃ c : C₁, (c : Fin n → F[X]) j ≠ 0) →
      ∃ c : C₁, ((c : Fin n → F[X]) j).coeff 0 ≠ 0) :
    ∃ (σ : Equiv.Perm (Fin n)) (a : Fin n → Fˣ) (m : Fin n → ℕ),
      ∀ (c : C₁) (ℓ : Fin n),
        (φ c : Fin n → F[X]) ℓ =
          Polynomial.C (a ℓ : F) * Polynomial.X ^ m ℓ * (c : Fin n → F[X]) (σ ℓ) := by
  obtain ⟨σ, a, m, h⟩ := convIsometry_exists_perm_poly_shift φ hφ
  let m' : Fin n → ℕ := fun ℓ ↦ if 0 ≤ m ℓ then (m ℓ).toNat else 0
  refine ⟨σ, a, m', fun c ℓ ↦ ?_⟩
  by_cases hm : 0 ≤ m ℓ
  · have hm1 : (-m ℓ).toNat = 0 := by omega
    have hm2 : m' ℓ = (m ℓ).toNat := ite_eq_left hm
    have hℓ := h c ℓ; rw [hm1, pow_zero, one_mul, ← hm2] at hℓ; exact hℓ
  · have hm1 : 0 < (-m ℓ).toNat := by omega
    have hm2 : m' ℓ = 0 := ite_eq_right hm
    have hzero : ∀ c₀ : C₁, (c₀ : Fin n → F[X]) (σ ℓ) = 0 := by
      by_contra hex; push Not at hex; obtain ⟨c₀, hc₀⟩ := hdelay (σ ℓ) hex
      have hℓ := congrArg (fun p : F[X] ↦ p.coeff 0) (h c₀ ℓ)
      have hlhs : (Polynomial.X ^ (-m ℓ).toNat * (φ c₀ : Fin n → F[X]) ℓ).coeff 0 = 0 := by
        rw [coeff_X_pow_mul', ite_eq_right (not_le.mpr hm1)]
      have hm0 : (m ℓ).toNat = 0 := by omega
      rw [hlhs, hm0, pow_zero, mul_one, coeff_C_mul] at hℓ
      exact hc₀ ((mul_eq_zero.mp hℓ.symm).resolve_left (a ℓ).ne_zero)
    have hφzero : (φ c : Fin n → F[X]) ℓ = 0 := by
      have hℓ := h c ℓ; rw [hzero c, mul_zero] at hℓ
      exact (mul_eq_zero.mp hℓ).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)
    rw [hφzero, hzero c, mul_zero]

/-- When every active coordinate of `C₁` and `C₂` admits a codeword whose entry at that coordinate
achieves `polyVecNatDegree`, an `F[X]`-linear equivalence `φ : C₁ ≃ₗ[F[X]] C₂` is a strong
isometry if and only if it is induced by a scalar monomial equivalence
`monomialEquiv (Units.map C.toMonoidHom ∘ u) σ`. -/
theorem convStrongIsometry_iff_monomialEquiv_of_forall_exists_natDegree_eq
    {F : Type*} [Field F] {n : ℕ}
    {C₁ C₂ : Submodule F[X] (Fin n → F[X])} (φ : C₁ ≃ₗ[F[X]] C₂)
    (hdom₁ : ∀ j : Fin n, (∃ c : C₁, (c : Fin n → F[X]) j ≠ 0) →
      ∃ c : C₁, (c : Fin n → F[X]) j ≠ 0 ∧
        ((c : Fin n → F[X]) j).natDegree = polyVecNatDegree (c : Fin n → F[X]))
    (hdom₂ : ∀ ℓ : Fin n, (∃ d : C₂, (d : Fin n → F[X]) ℓ ≠ 0) →
      ∃ d : C₂, (d : Fin n → F[X]) ℓ ≠ 0 ∧
        ((d : Fin n → F[X]) ℓ).natDegree = polyVecNatDegree (d : Fin n → F[X])) :
    IsConvStrongIsometry φ ↔
      ∃ (u : Fin n → Fˣ) (σ : Equiv.Perm (Fin n)),
        ∀ c : C₁, (φ c : Fin n → F[X]) =
          monomialEquiv (Units.map Polynomial.C.toMonoidHom ∘ u) σ (c : Fin n → F[X]) := by
  refine ⟨fun hstrong ↦ ?_, fun ⟨u, σ, h⟩ ↦ isConvStrongIsometry_of_monomialEquiv φ u σ h⟩
  obtain ⟨σ, a, m, h⟩ := convIsometry_exists_perm_poly_shift φ hstrong.1
  refine ⟨fun j ↦ a (σ.symm j), σ.symm, fun c ↦ ?_⟩; funext ℓ
  simp only [monomialEquiv_apply, Equiv.symm_symm, Function.comp_apply, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Equiv.symm_apply_apply]
  rcases lt_trichotomy (m ℓ) 0 with hm_neg | hm_zero | hm_pos
  · have hm1 : 0 < (-m ℓ).toNat := by omega
    have hm2 : (m ℓ).toNat = 0 := by omega
    have hφzero : ∀ c' : C₁, (φ c' : Fin n → F[X]) ℓ = 0 := by
      by_contra hex; push Not at hex; obtain ⟨c₀, hc₀⟩ := hex
      obtain ⟨d₀, hd₀_ne, hd₀_deg⟩ := hdom₂ ℓ ⟨φ c₀, hc₀⟩
      let c₁ := φ.symm d₀; have hφc₁ : φ c₁ = d₀ := φ.apply_symm_apply d₀
      have hℓ := h c₁ ℓ; rw [hφc₁, hm2, pow_zero, mul_one] at hℓ
      have hdeg_eq : ((c₁ : Fin n → F[X]) (σ ℓ)).natDegree =
          (-m ℓ).toNat + ((d₀ : Fin n → F[X]) ℓ).natDegree := by
        rw [← Polynomial.natDegree_C_mul (a ℓ).ne_zero, ← hℓ,
          Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hd₀_ne, natDegree_X_pow]
      have hle := natDegree_le_polyVecNatDegree (c₁ : Fin n → F[X]) (σ ℓ)
      have hstr := hstrong.natDegree_eq c₁; rw [hφc₁] at hstr; omega
    have hzero : (c : Fin n → F[X]) (σ ℓ) = 0 := by
      have hℓ := h c ℓ; rw [hφzero c, mul_zero, hm2, pow_zero, mul_one] at hℓ
      exact (mul_eq_zero.mp hℓ.symm).resolve_left (Polynomial.C_ne_zero.mpr (a ℓ).ne_zero)
    rw [hφzero c, hzero, mul_zero]
  · have hm1 : (-m ℓ).toNat = 0 := by omega
    have hm2 : (m ℓ).toNat = 0 := by omega
    simpa [hm1, hm2] using h c ℓ
  · have hm1 : (-m ℓ).toNat = 0 := by omega
    have hm2 : 0 < (m ℓ).toNat := by omega
    have hzero : ∀ c' : C₁, (c' : Fin n → F[X]) (σ ℓ) = 0 := by
      by_contra hex; push Not at hex; obtain ⟨c₀, hc₀_ne, hc₀_deg⟩ := hdom₁ (σ ℓ) hex
      have hℓ := h c₀ ℓ; rw [hm1, pow_zero, one_mul] at hℓ
      have hdeg_eq : ((φ c₀ : Fin n → F[X]) ℓ).natDegree =
          (m ℓ).toNat + ((c₀ : Fin n → F[X]) (σ ℓ)).natDegree := by
        rw [hℓ, mul_assoc, Polynomial.natDegree_C_mul (a ℓ).ne_zero,
          Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hc₀_ne, natDegree_X_pow]
      have hle := natDegree_le_polyVecNatDegree (φ c₀ : Fin n → F[X]) ℓ
      have hstr := hstrong.natDegree_eq c₀; omega
    have hφzero : (φ c : Fin n → F[X]) ℓ = 0 := by
      have hℓ := h c ℓ; rw [hm1, pow_zero, one_mul, hzero c, mul_zero] at hℓ; exact hℓ
    rw [hφzero, hzero c, mul_zero]

end Classification

/-! ### Non-vacuity and strong-isometry witnesses -/

section Witnesses

private def spanSingletonBasisEquiv {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (g : M) (hg : Function.Injective (fun u : R ↦ u • g)) :
    R ≃ₗ[R] Submodule.span R ({g} : Set M) :=
  LinearEquiv.ofBijective
    ((LinearMap.toSpanSingleton R M g).codRestrict (Submodule.span R ({g} : Set M))
      fun u ↦ Submodule.mem_span_singleton.mpr ⟨u, rfl⟩)
    ⟨fun _ _ h ↦ hg (congrArg Subtype.val h),
      fun ⟨_, hx⟩ ↦ by obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.mp hx; exact ⟨u, rfl⟩⟩

private def spanSingletonEquiv {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (g₁ g₂ : M) (hg₁ : Function.Injective (fun u : R ↦ u • g₁))
    (hg₂ : Function.Injective (fun u : R ↦ u • g₂)) :
    Submodule.span R ({g₁} : Set M) ≃ₗ[R] Submodule.span R ({g₂} : Set M) :=
  (spanSingletonBasisEquiv g₁ hg₁).symm.trans (spanSingletonBasisEquiv g₂ hg₂)

private lemma spanSingletonEquiv_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (g₁ g₂ : M) (hg₁ : Function.Injective (fun u : R ↦ u • g₁))
    (hg₂ : Function.Injective (fun u : R ↦ u • g₂)) (u : R) :
    (spanSingletonEquiv g₁ g₂ hg₁ hg₂
      ⟨u • g₁, Submodule.mem_span_singleton.mpr ⟨u, rfl⟩⟩ : M) = u • g₂ := by
  have h1 : spanSingletonBasisEquiv g₁ hg₁ u =
      ⟨u • g₁, Submodule.mem_span_singleton.mpr ⟨u, rfl⟩⟩ := rfl
  rw [spanSingletonEquiv, LinearEquiv.trans_apply, ← h1, LinearEquiv.symm_apply_apply]; rfl

/-- Non-vacuity and separation witness for `IsConvIsometry`: over `ℚ`, the shift map
`u • ![1, 1] ↦ u • ![1, X]` between `span{![1, 1]}` and `span{![1, X]}` is an isometry between
distinct rank-`1` convolutional codes with shift vector `m = ![0, 1]`, and is not a strong
isometry because it increases codeword degree from `0` to `1`. -/
private theorem convIsometry_witness :
    ∃ (C₁ C₂ : Submodule ℚ[X] (Fin 2 → ℚ[X])) (φ : C₁ ≃ₗ[ℚ[X]] C₂),
      C₁ ≠ C₂ ∧ IsConvIsometry φ ∧ ¬ IsConvStrongIsometry φ := by
  let g₁ : Fin 2 → ℚ[X] := ![1, 1]; let g₂ : Fin 2 → ℚ[X] := ![1, Polynomial.X]
  have hinj₁ : Function.Injective (fun u : ℚ[X] ↦ u • g₁) :=
    fun u v huv ↦ by simpa [g₁] using congrFun huv 0
  have hinj₂ : Function.Injective (fun u : ℚ[X] ↦ u • g₂) :=
    fun u v huv ↦ by simpa [g₂] using congrFun huv 0
  let φ := spanSingletonEquiv g₁ g₂ hinj₁ hinj₂
  have hne : Submodule.span ℚ[X] ({g₁} : Set (Fin 2 → ℚ[X])) ≠
      Submodule.span ℚ[X] ({g₂} : Set (Fin 2 → ℚ[X])) := by
    intro heq; obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp
      (heq ▸ Submodule.subset_span (Set.mem_singleton g₁))
    have h1 := congrArg (fun p : ℚ[X] ↦ p.coeff 0) (congrFun hu 1); simp [g₁, g₂] at h1
  have hiso : IsConvIsometry φ := by
    refine isConvIsometry_of_exists_perm_poly_shift φ
      ⟨Equiv.refl (Fin 2), fun _ ↦ 1, ![0, 1], fun c ℓ ↦ ?_⟩
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp c.2
    have hc : c = ⟨u • g₁, Submodule.mem_span_singleton.mpr ⟨u, rfl⟩⟩ := Subtype.ext hu.symm
    rw [hc, spanSingletonEquiv_apply]; fin_cases ℓ <;> simp [g₁, g₂, mul_comm]
  have hnstrong : ¬ IsConvStrongIsometry φ := by
    intro hstrong; let c₀ : Submodule.span ℚ[X] ({g₁} : Set (Fin 2 → ℚ[X])) :=
      ⟨(1 : ℚ[X]) • g₁, Submodule.mem_span_singleton.mpr ⟨1, rfl⟩⟩
    have hdeg := hstrong.natDegree_eq c₀; dsimp only [φ] at hdeg
    rw [spanSingletonEquiv_apply] at hdeg
    change polyVecNatDegree ((1 : ℚ[X]) • g₂) = polyVecNatDegree ((1 : ℚ[X]) • g₁) at hdeg
    have h0 : polyVecNatDegree ((1 : ℚ[X]) • g₁) = 0 := Nat.eq_zero_of_le_zero
      (polyVecNatDegree_le_iff.mpr fun i ↦ by fin_cases i <;> simp [g₁])
    have h1 : polyVecNatDegree ((1 : ℚ[X]) • g₂) = 1 :=
      le_antisymm (polyVecNatDegree_le_iff.mpr fun i ↦ by fin_cases i <;> simp [g₂])
        (le_trans (by simp [g₂]) (natDegree_le_polyVecNatDegree ((1 : ℚ[X]) • g₂) 1))
    rw [h0, h1] at hdeg; exact absurd hdeg (by decide)
  exact ⟨_, _, φ, hne, hiso, hnstrong⟩

/-- Non-vacuity witness for `IsConvStrongIsometry`: over `ℚ`, the monomial map
`u • ![1, 1 + X] ↦ u • ![2 * (1 + X), 3]` is a strong isometry between distinct rank-`1`
convolutional codes using both a nontrivial coordinate swap and nontrivial unit multipliers. -/
private theorem convStrongIsometry_witness :
    ∃ (C₁ C₂ : Submodule ℚ[X] (Fin 2 → ℚ[X])) (φ : C₁ ≃ₗ[ℚ[X]] C₂),
      C₁ ≠ C₂ ∧ IsConvStrongIsometry φ := by
  let g₁ : Fin 2 → ℚ[X] := ![1, 1 + Polynomial.X]
  let g₂ : Fin 2 → ℚ[X] := ![2 * (1 + Polynomial.X), 3]
  have hinj₁ : Function.Injective (fun u : ℚ[X] ↦ u • g₁) :=
    fun u v huv ↦ by simpa [g₁] using congrFun huv 0
  have hinj₂ : Function.Injective (fun u : ℚ[X] ↦ u • g₂) := fun u v huv ↦ by
    simpa [g₂] using mul_right_cancel₀ (by norm_num : (3 : ℚ[X]) ≠ 0) (congrFun huv 1)
  let φ := spanSingletonEquiv g₁ g₂ hinj₁ hinj₂
  have hne : Submodule.span ℚ[X] ({g₁} : Set (Fin 2 → ℚ[X])) ≠
      Submodule.span ℚ[X] ({g₂} : Set (Fin 2 → ℚ[X])) := by
    intro heq; obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp
      (heq ▸ Submodule.subset_span (Set.mem_singleton g₁))
    have h0 := congrArg (fun p : ℚ[X] ↦ p.eval (-1)) (congrFun hu 0); simp [g₁, g₂] at h0
  let u₀ : Fin 2 → ℚˣ := ![Units.mk0 3 (by norm_num), Units.mk0 2 (by norm_num)]
  refine ⟨_, _, φ, hne, isConvStrongIsometry_of_monomialEquiv φ u₀ (Equiv.swap 0 1) fun c ↦ ?_⟩
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp c.2
  have hc : c = ⟨u • g₁, Submodule.mem_span_singleton.mpr ⟨u, rfl⟩⟩ := Subtype.ext hu.symm
  rw [hc, spanSingletonEquiv_apply]; funext ℓ; fin_cases ℓ
  · simp [g₁, g₂, u₀, monomialEquiv_apply, map_ofNat]; ring
  · simp [g₁, g₂, u₀, monomialEquiv_apply, map_ofNat]; ring

end Witnesses

end PaperLib.InformationTheory
