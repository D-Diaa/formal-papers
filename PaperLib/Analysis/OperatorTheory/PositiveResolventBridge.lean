/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.KreinRutman.ResolventPositivity
public import PaperLib.Analysis.BanachAlgebra.RealSymmetricSpectrum
public import TauCeti.Analysis.Normed.Algebra.HochschildCohomology.Complex

import Mathlib.Analysis.Matrix.Normed

/-!
# Krein--Rutman Positive Resolvents, Hochschild Derivations, and Real-Symmetric Spectra

This module bridges three theories in real and normed Banach algebra analysis:

1. **Banach-algebra derivations and resolvent Leibniz identities**: continuous derivations on a
   unital normed algebra `A` over a nontrivially normed field `𝕜` coincide with continuous
   Hochschild `1`-cocycles for the regular `A`-bimodule, annihilate `1`, differentiate two-sided
   inverses via `D v = -(v * D u * v)`, and satisfy the resolvent Leibniz identity
   `D R = R * D a * R` (together with operator-norm bounds, iterated power derivatives, and
   commutation inheritance via inner derivations).
2. **Krein--Rutman positive resolvents, conjugation invariance, and Hochschild cocycles**: on a
   real Banach space `E` with a proper closed convex cone `K`, the positive resolvent of a
   cone-preserving operator `T` beyond `gelfandRadius T` is unique, monotone in the spectral
   parameter (`R₁ - R₂` preserves `K` for `gelfandRadius T < lam₁ ≤ lam₂`), equivariant under
   continuous linear conjugations `U : E ≃L[ℝ] E`, and satisfies `D R = R * D T * R` for every
   continuous Hochschild `1`-cocycle `D` on `E →L[ℝ] E` (preserving cone positivity whenever `D T`
   preserves `K`).
3. **Real-symmetric spectral-radius bounds and quadratic resolvent factorization**: in any unital
   real Banach algebra `R`, every point `z ∈ realSymmSpectrum x` satisfies
   `‖z‖ ≤ gelfandRadius x`. For real operators `T : E →L[ℝ] E`, `realSymmSpectrum T` coincides with
   `spectrum ℂ T.complexify`, and for finite real square matrices `M : Matrix n n ℝ`, the inverse
   of `realQuadPoly M z` factors over `ℂ` as `resolvent M_ℂ z * resolvent M_ℂ (star z)`.

## Main definitions

* `PaperLib.Analysis.BanachHochschildDiagInterop.innerDerivation`: the continuous inner derivation
  `x ↦ S * x - x * S` on a normed algebra.
* `PaperLib.Analysis.BanachHochschildDiagInterop.conjOp`: conjugation `T ↦ U ∘ T ∘ U⁻¹` of bounded
  operators by a continuous linear equivalence `U : E ≃L[ℝ] E`.
* `PaperLib.Analysis.BanachHochschildDiagInterop.matrixToCLMAlgEquiv`: the real algebra equivalence
  identifying `Matrix n n ℝ` with `(n → ℝ) →L[ℝ] (n → ℝ)`.

## Main results

* `PaperLib.Analysis.BanachHochschildDiagInterop.resolvent_derivation_leibnizIdentity`: resolvent
  Leibniz identity `D R = R * D a * R` for a continuous derivation `D` and two-sided inverse `R` of
  `lam • 1 - a`.
* `PaperLib.Analysis.BanachHochschildDiagInterop.kreinRutman_positiveResolvent_hochschildCocycle`:
  existence and uniqueness of the cone-preserving resolvent `R` beyond `gelfandRadius T` satisfying
  `D R = R * D T * R` and preserving cone positivity of `D R` whenever `D T` preserves `K`.
* `PaperLib.Analysis.BanachHochschildDiagInterop.realSymmSpectrum_gelfandRadius_bound`:
  spectral-radius bound `‖z‖ ≤ gelfandRadius x` for every `z ∈ realSymmSpectrum x` in any real
  Banach algebra.
* `PaperLib.Analysis.BanachHochschildDiagInterop.realQuadPoly_resolventFactorization`:
  complexification factorization `(Ring.inverse (realQuadPoly M z)).map (algebraMap ℝ ℂ) =
  resolvent M_ℂ z * resolvent M_ℂ (star z)` for finite real square matrices outside
  `realSymmSpectrum M`.

## References

* M. G. Krein and M. A. Rutman, *Linear operators leaving invariant a cone in a Banach space*,
  Uspekhi Mat. Nauk 3 (1948), no. 1(23), 3–95; Amer. Math. Soc. Transl. 26 (1950).
* I. Kaplansky, *Normed algebras*, Duke Math. J. 16 (1949), 399–418.
* F. F. Bonsall and J. Duncan, *Complete Normed Algebras*, Springer, 1973.
* B. E. Johnson, *Cohomology in Banach algebras*, Mem. Amer. Math. Soc. 127 (1972).

All results are proved under standard Lean axioms.
-/

public section

open Filter Set Topology

namespace PaperLib.Analysis.BanachHochschildDiagInterop

section DerivationsAndResolvents

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]

/-- A continuous linear map `D : A →L[𝕜] A` is a continuous Hochschild `1`-cocycle for the regular
`A`-bimodule if and only if it satisfies the Leibniz rule `D (x * y) = x * D y + D x * y`. -/
theorem mem_hochschildCocycles_self_iff (D : A →L[𝕜] A) :
    ContinuousMultilinearMap.ofSubsingleton 𝕜 A A 0 D ∈
        ContinuousLinearMap.hochschildBimoduleCocycles
          (ContinuousLinearMap.mul 𝕜 A) (ContinuousLinearMap.mul 𝕜 A).flip 1 ↔
      ∀ x y : A, D (x * y) = x * D y + D x * y := by
  rw [ContinuousLinearMap.mem_hochschildBimoduleCocycles_iff,
    ContinuousLinearMap.hochschildBimoduleCoboundary_ofSubsingleton_eq_zero_iff]
  simp [ContinuousLinearMap.mul_apply']

/-- Every continuous derivation on a unital normed algebra annihilates the multiplicative unit. -/
theorem derivation_one_eq_zero {D : A →L[𝕜] A} (hD : ∀ x y : A, D (x * y) = x * D y + D x * y) :
    D (1 : A) = 0 := by
  have h := hD 1 1
  simp only [mul_one, one_mul] at h
  exact left_eq_add.mp h

private lemma derivation_smul_one_eq_zero {D : A →L[𝕜] A}
    (hD : ∀ x y : A, D (x * y) = x * D y + D x * y) (lam : 𝕜) :
    D (lam • (1 : A)) = 0 := by
  rw [map_smul, derivation_one_eq_zero hD, smul_zero]

/-- Differentiation of a two-sided inverse under a continuous derivation: if `u * v = 1` and
`v * u = 1`, then `D v = -(v * D u * v)`. -/
theorem derivation_twoSidedInv_eq {D : A →L[𝕜] A}
    (hD : ∀ x y : A, D (x * y) = x * D y + D x * y) {u v : A}
    (huv : u * v = 1) (hvu : v * u = 1) :
    D v = -(v * D u * v) := by
  have h1 : u * D v + D u * v = 0 := by
    rw [← hD u v, huv, derivation_one_eq_zero hD]
  have h2 : u * D v = -(D u * v) := eq_neg_of_add_eq_zero_left h1
  calc D v = 1 * D v := (one_mul _).symm
    _ = (v * u) * D v := by rw [hvu]
    _ = v * (u * D v) := mul_assoc v u (D v)
    _ = v * (-(D u * v)) := by rw [h2]
    _ = -(v * D u * v) := by rw [mul_neg, mul_assoc]

/-- Differentiation of `Ring.inverse u` at a unit `u` under a continuous derivation. -/
theorem derivation_ringInverse_eq {D : A →L[𝕜] A}
    (hD : ∀ x y : A, D (x * y) = x * D y + D x * y) {u : A} (hu : IsUnit u) :
    D (Ring.inverse u) = -(Ring.inverse u * D u * Ring.inverse u) :=
  derivation_twoSidedInv_eq hD (Ring.mul_inverse_cancel u hu) (Ring.inverse_mul_cancel u hu)

/-- **Resolvent Leibniz identity**: if `D : A →L[𝕜] A` is a continuous derivation and `R` is the
two-sided inverse of `lam • 1 - a`, then `D R = R * D a * R`. -/
theorem resolvent_derivation_leibnizIdentity {D : A →L[𝕜] A}
    (hD : ∀ x y : A, D (x * y) = x * D y + D x * y) {lam : 𝕜} {a R : A}
    (hleft : R * (lam • (1 : A) - a) = 1) (hright : (lam • (1 : A) - a) * R = 1) :
    D R = R * D a * R := by
  have hinv := derivation_twoSidedInv_eq hD hright hleft
  have hsub : D (lam • (1 : A) - a) = -D a := by
    rw [map_sub, derivation_smul_one_eq_zero hD, zero_sub]
  rw [hinv, hsub, mul_neg, neg_mul, neg_neg]

/-- Resolvent Leibniz identity formulated directly for `resolvent a lam` on `resolventSet 𝕜 a`. -/
theorem resolvent_derivation_eq {D : A →L[𝕜] A}
    (hD : ∀ x y : A, D (x * y) = x * D y + D x * y) {a : A} {lam : 𝕜}
    (hlam : lam ∈ resolventSet 𝕜 a) :
    D (resolvent a lam) = resolvent a lam * D a * resolvent a lam := by
  have hu : IsUnit (lam • (1 : A) - a) := by
    simpa [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one] using hlam
  have hres : resolvent a lam = Ring.inverse (lam • (1 : A) - a) := by
    simp [resolvent, Algebra.algebraMap_eq_smul_one]
  rw [hres]
  exact resolvent_derivation_leibnizIdentity hD
    (Ring.inverse_mul_cancel _ hu) (Ring.mul_inverse_cancel _ hu)

/-- Norm bound `‖D R‖ ≤ ‖R‖ * ‖D a‖ * ‖R‖` derived from the resolvent Leibniz identity. -/
theorem norm_derivation_resolvent_le {D : A →L[𝕜] A}
    (hD : ∀ x y : A, D (x * y) = x * D y + D x * y) {lam : 𝕜} {a R : A}
    (hleft : R * (lam • (1 : A) - a) = 1) (hright : (lam • (1 : A) - a) * R = 1) :
    ‖D R‖ ≤ ‖R‖ * ‖D a‖ * ‖R‖ := by
  rw [resolvent_derivation_leibnizIdentity hD hleft hright]
  calc ‖R * D a * R‖ ≤ ‖R * D a‖ * ‖R‖ := norm_mul_le _ _
    _ ≤ (‖R‖ * ‖D a‖) * ‖R‖ := by
      gcongr
      exact norm_mul_le _ _

/-- Operator-norm bound `‖D R‖ ≤ ‖D‖ * ‖a‖ * ‖R‖ ^ 2` on the derivative of a resolvent. -/
theorem norm_derivation_resolvent_le_opNorm {D : A →L[𝕜] A}
    (hD : ∀ x y : A, D (x * y) = x * D y + D x * y) {lam : 𝕜} {a R : A}
    (hleft : R * (lam • (1 : A) - a) = 1) (hright : (lam • (1 : A) - a) * R = 1) :
    ‖D R‖ ≤ ‖D‖ * ‖a‖ * ‖R‖ ^ 2 := by
  calc ‖D R‖ ≤ ‖R‖ * ‖D a‖ * ‖R‖ := norm_derivation_resolvent_le hD hleft hright
    _ ≤ ‖R‖ * (‖D‖ * ‖a‖) * ‖R‖ := by
      gcongr
      exact D.le_opNorm a
    _ = ‖D‖ * ‖a‖ * ‖R‖ ^ 2 := by ring

/-- Iterated Leibniz formula for powers of an element under a continuous derivation. -/
theorem derivation_pow_eq_sum {D : A →L[𝕜] A}
    (hD : ∀ x y : A, D (x * y) = x * D y + D x * y) (a : A) :
    ∀ n : ℕ, D (a ^ n) = ∑ i ∈ Finset.range n, a ^ i * D a * a ^ (n - 1 - i)
  | 0 => by simp [derivation_one_eq_zero hD]
  | n + 1 => by
    rw [pow_succ, hD, derivation_pow_eq_sum hD a n, Finset.sum_mul, Finset.sum_range_succ,
      add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < n := Finset.mem_range.mp hi
      have hsub : n - i = n - 1 - i + 1 := by omega
      simp only [Nat.add_sub_cancel]
      rw [hsub, pow_succ, mul_assoc, mul_assoc]
    · simp

/-- Iterated derivation of powers of a resolvent `R`:
`D (R ^ n) = ∑ i ∈ Finset.range n, R ^ (i + 1) * D a * R ^ (n - i)`. -/
theorem derivation_resolvent_pow {D : A →L[𝕜] A}
    (hD : ∀ x y : A, D (x * y) = x * D y + D x * y) {lam : 𝕜} {a R : A}
    (hleft : R * (lam • (1 : A) - a) = 1) (hright : (lam • (1 : A) - a) * R = 1) (n : ℕ) :
    D (R ^ n) = ∑ i ∈ Finset.range n, R ^ (i + 1) * D a * R ^ (n - i) := by
  rw [derivation_pow_eq_sum hD R n, resolvent_derivation_leibnizIdentity hD hleft hright]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < n := Finset.mem_range.mp hi
  calc R ^ i * (R * D a * R) * R ^ (n - 1 - i)
      = (R ^ i * R) * D a * (R * R ^ (n - 1 - i)) := by simp only [mul_assoc]
    _ = R ^ (i + 1) * D a * R ^ (n - i) := by
      rw [← pow_succ, ← pow_succ', show n - 1 - i + 1 = n - i by omega]

end DerivationsAndResolvents

section InnerDerivations

/-- The continuous inner derivation `x ↦ S * x - x * S` associated with an element `S : A`. -/
@[expose] noncomputable def innerDerivation (𝕜 : Type*) {A : Type*} [NontriviallyNormedField 𝕜]
    [NormedRing A] [NormedAlgebra 𝕜 A] (S : A) : A →L[𝕜] A :=
  ContinuousLinearMap.mul 𝕜 A S - (ContinuousLinearMap.mul 𝕜 A).flip S

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]

/-- Unfolding identity for `innerDerivation`. -/
theorem innerDerivation_def (S : A) :
    innerDerivation 𝕜 S =
      ContinuousLinearMap.mul 𝕜 A S - (ContinuousLinearMap.mul 𝕜 A).flip S :=
  rfl

/-- Pointwise evaluation of `innerDerivation`. -/
@[simp, grind =]
theorem innerDerivation_apply (S x : A) :
    innerDerivation 𝕜 S x = S * x - x * S := by
  simp [innerDerivation_def, ContinuousLinearMap.mul_apply']

/-- Every inner derivation satisfies the Leibniz rule. -/
theorem innerDerivation_isDerivation (S x y : A) :
    innerDerivation 𝕜 S (x * y) =
      x * innerDerivation 𝕜 S y + innerDerivation 𝕜 S x * y := by
  simp only [innerDerivation_apply, mul_sub, sub_mul, mul_assoc]
  abel

/-- Every inner derivation defines a continuous Hochschild `1`-coboundary for the regular
bimodule. -/
theorem innerDerivation_mem_hochschildBimoduleCoboundaries (S : A) :
    ContinuousMultilinearMap.ofSubsingleton 𝕜 A A 0 (innerDerivation 𝕜 S) ∈
      ContinuousLinearMap.hochschildBimoduleCoboundaries
        (ContinuousLinearMap.mul 𝕜 A) (ContinuousLinearMap.mul 𝕜 A).flip 1 := by
  rw [ContinuousLinearMap.mem_hochschildBimoduleCoboundaries_one_iff]
  refine ⟨-S, fun a ↦ ?_⟩
  simp [ContinuousLinearMap.mul_apply', sub_eq_add_neg, add_comm]

/-- Every inner derivation defines a continuous Hochschild `1`-cocycle for the regular bimodule. -/
theorem innerDerivation_mem_hochschildCocycles (S : A) :
    ContinuousMultilinearMap.ofSubsingleton 𝕜 A A 0 (innerDerivation 𝕜 S) ∈
      ContinuousLinearMap.hochschildBimoduleCocycles
        (ContinuousLinearMap.mul 𝕜 A) (ContinuousLinearMap.mul 𝕜 A).flip 1 :=
  (mem_hochschildCocycles_self_iff (innerDerivation 𝕜 S)).mpr (innerDerivation_isDerivation S)

/-- Commutation inheritance for resolvents: if `S` commutes with `a`, then `S` commutes with every
two-sided inverse `R` of `lam • 1 - a`. -/
theorem commute_resolvent_of_commute {S a R : A} {lam : 𝕜}
    (hcomm : S * a = a * S)
    (hleft : R * (lam • (1 : A) - a) = 1) (hright : (lam • (1 : A) - a) * R = 1) :
    S * R = R * S := by
  have hD := resolvent_derivation_leibnizIdentity (innerDerivation_isDerivation (𝕜 := 𝕜) S)
    hleft hright
  have hDa : innerDerivation 𝕜 S a = 0 := by
    rw [innerDerivation_apply, hcomm, sub_self]
  rw [hDa, mul_zero, zero_mul, innerDerivation_apply] at hD
  exact sub_eq_zero.mp hD

end InnerDerivations

section KreinRutmanInterop

/-- Uniqueness of a two-sided inverse in a ring. -/
theorem resolvent_unique_of_twoSidedInv {R : Type*} [Ring R] {a r₁ r₂ : R}
    (hleft : r₁ * a = 1) (hright : a * r₂ = 1) :
    r₁ = r₂ := by
  calc r₁ = r₁ * 1 := (mul_one r₁).symm
    _ = r₁ * (a * r₂) := by rw [hright]
    _ = (r₁ * a) * r₂ := (mul_assoc r₁ a r₂).symm
    _ = 1 * r₂ := by rw [hleft]
    _ = r₂ := one_mul r₂

/-- **First resolvent identity**: if `R₁` and `R₂` are two-sided inverses of `lam₁ • 1 - a` and
`lam₂ • 1 - a`, then `R₁ - R₂ = (lam₂ - lam₁) • (R₁ * R₂)`. -/
theorem resolvent_sub_eq_mul {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]
    {a R₁ R₂ : A} {lam₁ lam₂ : 𝕜}
    (h₁L : R₁ * (lam₁ • (1 : A) - a) = 1)
    (h₂R : (lam₂ • (1 : A) - a) * R₂ = 1) :
    R₁ - R₂ = (lam₂ - lam₁) • (R₁ * R₂) := by
  have hdiff : (lam₂ • (1 : A) - a) - (lam₁ • (1 : A) - a) = (lam₂ - lam₁) • (1 : A) := by
    rw [sub_sub_sub_cancel_right, sub_smul]
  calc R₁ - R₂ = R₁ * ((lam₂ • (1 : A) - a) * R₂) - (R₁ * (lam₁ • (1 : A) - a)) * R₂ := by
        rw [h₂R, h₁L, mul_one, one_mul]
    _ = R₁ * (((lam₂ • (1 : A) - a) - (lam₁ • (1 : A) - a)) * R₂) := by
        rw [mul_assoc, ← mul_sub, ← sub_mul]
    _ = R₁ * (((lam₂ - lam₁) • (1 : A)) * R₂) := by rw [hdiff]
    _ = (lam₂ - lam₁) • (R₁ * R₂) := by
        rw [smul_mul_assoc, one_mul, mul_smul_comm]

/-- Resolvents of the same element at two parameters commute. -/
theorem commute_resolvent_of_twoSidedInv {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]
    {a R₁ R₂ : A} {lam₁ lam₂ : 𝕜}
    (h₁L : R₁ * (lam₁ • (1 : A) - a) = 1) (h₁R : (lam₁ • (1 : A) - a) * R₁ = 1)
    (h₂L : R₂ * (lam₂ • (1 : A) - a) = 1) (h₂R : (lam₂ • (1 : A) - a) * R₂ = 1) :
    Commute R₁ R₂ := by
  have hcomm_a : R₁ * a = a * R₁ := by
    have h1 : R₁ * (lam₁ • (1 : A) - a) = (lam₁ • (1 : A) - a) * R₁ := h₁L.trans h₁R.symm
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul] at h1
    exact sub_right_inj.mp h1
  have h2 : R₁ * (lam₂ • (1 : A) - a) = (lam₂ • (1 : A) - a) * R₁ := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hcomm_a]
  calc R₁ * R₂ = 1 * (R₁ * R₂) := (one_mul _).symm
    _ = (R₂ * (lam₂ • (1 : A) - a)) * (R₁ * R₂) := by rw [h₂L]
    _ = R₂ * (((lam₂ • (1 : A) - a) * R₁) * R₂) := by simp only [mul_assoc]
    _ = R₂ * ((R₁ * (lam₂ • (1 : A) - a)) * R₂) := by rw [← h2]
    _ = R₂ * (R₁ * ((lam₂ • (1 : A) - a) * R₂)) := by simp only [mul_assoc]
    _ = R₂ * R₁ := by rw [h₂R, mul_one]

section RealBanachCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Cone monotonicity of positive resolvents**: if `K` is a proper closed convex cone and
`R₁, R₂` are `K`-preserving resolvents of `T` at `lam₁ ≤ lam₂`, then `R₁ - R₂` preserves `K`. -/
theorem resolvent_sub_mapsTo_cone_of_le {K : Set E} (hK : IsProperConvexCone K)
    {T R₁ R₂ : E →L[ℝ] E} {lam₁ lam₂ : ℝ} (hle : lam₁ ≤ lam₂)
    (h₁L : R₁ * (lam₁ • (1 : E →L[ℝ] E) - T) = 1)
    (h₂R : (lam₂ • (1 : E →L[ℝ] E) - T) * R₂ = 1)
    (h₁K : MapsTo R₁ K K) (h₂K : MapsTo R₂ K K) :
    MapsTo (R₁ - R₂) K K := by
  intro x hx
  rw [resolvent_sub_eq_mul h₁L h₂R, smul_apply, mul_apply_eq_comp]
  exact hK.smul_mem (sub_nonneg.mpr hle) (h₁K (h₂K hx))

/-- Conjugation of a bounded linear operator `T : E →L[ℝ] E` by a continuous linear equivalence
`U : E ≃L[ℝ] E`: `conjOp U T = U * T * U⁻¹`. -/
@[expose] def conjOp (U : E ≃L[ℝ] E) (T : E →L[ℝ] E) : E →L[ℝ] E :=
  (U : E →L[ℝ] E) * T * (U.symm : E →L[ℝ] E)

/-- Unfolding identity for `conjOp`. -/
theorem conjOp_def (U : E ≃L[ℝ] E) (T : E →L[ℝ] E) :
    conjOp U T = (U : E →L[ℝ] E) * T * (U.symm : E →L[ℝ] E) :=
  rfl

/-- Pointwise evaluation of `conjOp`. -/
@[simp, grind =]
theorem conjOp_apply (U : E ≃L[ℝ] E) (T : E →L[ℝ] E) (x : E) :
    conjOp U T x = U (T (U.symm x)) :=
  rfl

/-- Conjugation preserves operator multiplication. -/
@[simp]
theorem conjOp_mul (U : E ≃L[ℝ] E) (S T : E →L[ℝ] E) :
    conjOp U (S * T) = conjOp U S * conjOp U T := by
  ext x
  simp [mul_apply_eq_comp]

/-- Conjugation fixes the identity operator. -/
@[simp]
theorem conjOp_one (U : E ≃L[ℝ] E) :
    conjOp U (1 : E →L[ℝ] E) = 1 := by
  ext x
  simp

/-- Conjugation preserves operator subtraction. -/
@[simp]
theorem conjOp_sub (U : E ≃L[ℝ] E) (S T : E →L[ℝ] E) :
    conjOp U (S - T) = conjOp U S - conjOp U T := by
  ext x
  simp

/-- Conjugation commutes with real scalar multiplication. -/
@[simp]
theorem conjOp_smul (U : E ≃L[ℝ] E) (c : ℝ) (T : E →L[ℝ] E) :
    conjOp U (c • T) = c • conjOp U T := by
  ext x
  simp

/-- Conjugation preserves nonnegative integer powers of an operator. -/
@[simp]
theorem conjOp_pow (U : E ≃L[ℝ] E) (T : E →L[ℝ] E) :
    ∀ n : ℕ, conjOp U (T ^ n) = (conjOp U T) ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, conjOp_mul, conjOp_pow U T n, ← pow_succ]

/-- Conjugating by `U.symm` inverts conjugation by `U`. -/
@[simp]
theorem conjOp_symm_conjOp (U : E ≃L[ℝ] E) (T : E →L[ℝ] E) :
    conjOp U.symm (conjOp U T) = T := by
  ext x
  simp

/-- Conjugating by `U` inverts conjugation by `U.symm`. -/
@[simp]
theorem conjOp_conjOp_symm (U : E ≃L[ℝ] E) (T : E →L[ℝ] E) :
    conjOp U (conjOp U.symm T) = T := by
  ext x
  simp

/-- The image of a proper closed convex cone under a continuous linear equivalence is again a
proper closed convex cone. -/
theorem isProperConvexCone_image_equiv (U : E ≃L[ℝ] E) {K : Set E}
    (hK : IsProperConvexCone K) :
    IsProperConvexCone (U '' K) := by
  rw [isProperConvexCone_iff]
  refine ⟨U.toHomeomorph.isClosed_image.mpr hK.isClosed, ?_, ?_, ?_, ?_⟩
  · exact hK.convex.linear_image U.toLinearMap
  · exact ⟨0, hK.zero_mem, map_zero U⟩
  · rintro c hc _ ⟨x, hx, rfl⟩
    exact ⟨c • x, hK.smul_mem hc hx, map_smul U c x⟩
  · rintro _ ⟨x, hx, rfl⟩ hneg
    obtain ⟨y, hy, hy_eq⟩ := hneg
    have hxy : y = -x := U.injective (by simpa [map_neg] using hy_eq)
    have hx0 : x = 0 := hK.eq_zero_of_neg_mem hx (hxy ▸ hy)
    simp [hx0]

/-- Similarity invariance of the Gelfand spectral radius under continuous linear conjugation. -/
theorem gelfandRadius_conjOp (U : E ≃L[ℝ] E) (T : E →L[ℝ] E) :
    gelfandRadius (conjOp U T) = gelfandRadius T := by
  have hle : ∀ (V : E ≃L[ℝ] E) (S : E →L[ℝ] E), gelfandRadius (conjOp V S) ≤ gelfandRadius S := by
    intro V S
    refine gelfandRadius_le_of_norm_pow_le (‖(V : E →L[ℝ] E)‖ * ‖(V.symm : E →L[ℝ] E)‖) fun n ↦ ?_
    rw [← conjOp_pow, conjOp_def]
    calc ‖(V : E →L[ℝ] E) * S ^ n * (V.symm : E →L[ℝ] E)‖
        ≤ ‖(V : E →L[ℝ] E) * S ^ n‖ * ‖(V.symm : E →L[ℝ] E)‖ := norm_mul_le _ _
      _ ≤ (‖(V : E →L[ℝ] E)‖ * ‖S ^ n‖) * ‖(V.symm : E →L[ℝ] E)‖ := by
          gcongr
          exact norm_mul_le _ _
      _ = ‖(V : E →L[ℝ] E)‖ * ‖(V.symm : E →L[ℝ] E)‖ * ‖S ^ n‖ := by ring
  refine le_antisymm (hle U T) ?_
  simpa only [conjOp_symm_conjOp] using hle U.symm (conjOp U T)

/-- Conjugation transports cone invariance from `K` to `U '' K`. -/
theorem mapsTo_conjOp_image (U : E ≃L[ℝ] E) {K : Set E} {T : E →L[ℝ] E}
    (hpos : MapsTo T K K) :
    MapsTo (conjOp U T) (U '' K) (U '' K) := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨T x, hpos hx, ?_⟩
  simp

/-- Conjugation equivariance of positive resolvents: if `R` is the `K`-preserving resolvent of `T`
at `lam`, then `conjOp U R` is the `(U '' K)`-preserving resolvent of `conjOp U T` at `lam`. -/
theorem positiveResolvent_conjOp_invariance (U : E ≃L[ℝ] E) {K : Set E} {T R : E →L[ℝ] E}
    {lam : ℝ}
    (hleft : R * (lam • (1 : E →L[ℝ] E) - T) = 1)
    (hright : (lam • (1 : E →L[ℝ] E) - T) * R = 1)
    (hRK : MapsTo R K K) :
    conjOp U R * (lam • (1 : E →L[ℝ] E) - conjOp U T) = 1 ∧
      (lam • (1 : E →L[ℝ] E) - conjOp U T) * conjOp U R = 1 ∧
      MapsTo (conjOp U R) (U '' K) (U '' K) := by
  refine ⟨?_, ?_, mapsTo_conjOp_image U hRK⟩
  · have h := congrArg (conjOp U) hleft
    simpa [conjOp_mul, conjOp_sub, conjOp_smul, conjOp_one] using h
  · have h := congrArg (conjOp U) hright
    simpa [conjOp_mul, conjOp_sub, conjOp_smul, conjOp_one] using h

/-- If `U` preserves `K` (`U '' K = K`), then conjugating a `K`-preserving resolvent yields a
`K`-preserving resolvent of `conjOp U T`. -/
theorem positiveResolvent_conjOp_mapsTo_self (U : E ≃L[ℝ] E) {K : Set E} (hUK : U '' K = K)
    {T R : E →L[ℝ] E} {lam : ℝ}
    (hleft : R * (lam • (1 : E →L[ℝ] E) - T) = 1)
    (hright : (lam • (1 : E →L[ℝ] E) - T) * R = 1)
    (hRK : MapsTo R K K) :
    conjOp U R * (lam • (1 : E →L[ℝ] E) - conjOp U T) = 1 ∧
      (lam • (1 : E →L[ℝ] E) - conjOp U T) * conjOp U R = 1 ∧
      MapsTo (conjOp U R) K K := by
  have h := positiveResolvent_conjOp_invariance U hleft hright hRK
  rwa [hUK] at h

/-- **Krein--Rutman positive resolvent and Hochschild cocycle theorem**: for a bounded operator `T`
preserving a proper closed convex cone `K` on a real Banach space, any `lam > gelfandRadius T`,
and any continuous Hochschild `1`-cocycle `D` on `E →L[ℝ] E`, there exists a unique operator `R`
that is the `K`-preserving two-sided inverse of `lam • 1 - T`, satisfies the Leibniz identity
`D R = R * D T * R`, and preserves `K` under `D R` whenever `D T` preserves `K`. -/
theorem kreinRutman_positiveResolvent_hochschildCocycle [CompleteSpace E]
    {K : Set E} (hK : IsProperConvexCone K) {T : E →L[ℝ] E} (hpos : MapsTo T K K)
    {lam : ℝ} (hlam : gelfandRadius T < lam)
    {D : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)}
    (hD : ContinuousMultilinearMap.ofSubsingleton ℝ (E →L[ℝ] E) (E →L[ℝ] E) 0 D ∈
      ContinuousLinearMap.hochschildBimoduleCocycles
        (ContinuousLinearMap.mul ℝ (E →L[ℝ] E))
        (ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).flip 1) :
    ∃! R : E →L[ℝ] E,
      R * (lam • (1 : E →L[ℝ] E) - T) = 1 ∧
      (lam • (1 : E →L[ℝ] E) - T) * R = 1 ∧
      MapsTo R K K ∧
      D R = R * D T * R ∧
      (MapsTo (D T) K K → MapsTo (D R) K K) := by
  have hderiv : ∀ X Y : E →L[ℝ] E, D (X * Y) = X * D Y + D X * Y :=
    (mem_hochschildCocycles_self_iff D).mp hD
  obtain ⟨R, hleft, hright, hRK⟩ :=
    ContinuousLinearMap.exists_positive_resolvent_of_gelfandRadius_lt hK hpos hlam
  have hDR : D R = R * D T * R :=
    resolvent_derivation_leibnizIdentity hderiv hleft hright
  refine ⟨R, ⟨hleft, hright, hRK, hDR, ?_⟩, ?_⟩
  · intro hDT x hx
    rw [hDR, mul_apply_eq_comp, mul_apply_eq_comp]
    exact hRK (hDT (hRK hx))
  · rintro R' ⟨hleft', -, -, -, -⟩
    exact resolvent_unique_of_twoSidedInv hleft' hright

/-- Contrapositive lower spectral-radius bound transported to a conjugate operator `conjOp U T`. -/
theorem le_gelfandRadius_conjOp_of_not_mapsTo_resolvent [CompleteSpace E] (U : E ≃L[ℝ] E)
    {K : Set E} (hK : IsProperConvexCone K) {T : E →L[ℝ] E} (hpos : MapsTo T K K) {lam : ℝ}
    (hnot : ¬ ∃ R : E →L[ℝ] E,
      R * (lam • (1 : E →L[ℝ] E) - T) = 1 ∧
      (lam • (1 : E →L[ℝ] E) - T) * R = 1 ∧
      MapsTo R K K) :
    lam ≤ gelfandRadius (conjOp U T) := by
  rw [gelfandRadius_conjOp]
  exact ContinuousLinearMap.le_gelfandRadius_of_not_mapsTo_resolvent hK hpos hnot

/-- Cone-boundary lower spectral-radius bound transported to a conjugate operator `conjOp U T`. -/
theorem le_gelfandRadius_conjOp_of_sub_apply_mem_cone_not_mem [CompleteSpace E] (U : E ≃L[ℝ] E)
    {K : Set E} (hK : IsProperConvexCone K) {T : E →L[ℝ] E} (hpos : MapsTo T K K) {lam : ℝ}
    {y : E} (hyK : y ∉ K) (hsub : lam • y - T y ∈ K) :
    lam ≤ gelfandRadius (conjOp U T) := by
  rw [gelfandRadius_conjOp]
  exact ContinuousLinearMap.le_gelfandRadius_of_sub_apply_mem_cone_not_mem hK hpos hyK hsub

end RealBanachCone

end KreinRutmanInterop

section RealSymmSpectrumAndFactorization

/-- Scaling covariance of `realQuadPoly` under real scalar multiplication. -/
theorem realQuadPoly_smul {R : Type*} [Ring R] [Algebra ℝ R] (c : ℝ) (x : R) (z : ℂ) :
    realQuadPoly (c • x) ((c : ℂ) * z) = c ^ 2 • realQuadPoly x z := by
  simp only [realQuadPoly_def, smul_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.normSq_mul, Complex.normSq_ofReal, smul_add, smul_sub, smul_smul]
  have h1 : 2 * (c * z.re) * c = c ^ 2 * (2 * z.re) := by ring
  have h2 : c * c * Complex.normSq z = c ^ 2 * Complex.normSq z := by ring
  rw [h1, h2]

/-- Iterated squaring spectral inclusion: if `z ∈ realSymmSpectrum x`, then
`z ^ (2 ^ k) ∈ realSymmSpectrum (x ^ (2 ^ k))` for every `k : ℕ`. -/
theorem pow_two_pow_mem_realSymmSpectrum {R : Type*} [Ring R] [Algebra ℝ R] {x : R} {z : ℂ}
    (hz : z ∈ realSymmSpectrum x) :
    ∀ k : ℕ, z ^ (2 ^ k) ∈ realSymmSpectrum (x ^ (2 ^ k))
  | 0 => by simpa using hz
  | k + 1 => by
    have ih := pow_two_pow_mem_realSymmSpectrum hz k
    have hsq := realSymmSpectrum_sq (x ^ (2 ^ k))
    have hmem : (z ^ (2 ^ k)) ^ 2 ∈ realSymmSpectrum ((x ^ (2 ^ k)) ^ 2) := by
      rw [hsq]
      exact ⟨z ^ (2 ^ k), ih, rfl⟩
    simpa [pow_succ, pow_mul] using hmem

/-- **Spectral-radius bound for the Kaplansky real-symmetric spectrum**: in any unital real Banach
algebra `R`, every point `z ∈ realSymmSpectrum x` satisfies `‖z‖ ≤ gelfandRadius x`. -/
theorem realSymmSpectrum_gelfandRadius_bound {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] (x : R) {z : ℂ} (hz : z ∈ realSymmSpectrum x) :
    ‖z‖ ≤ gelfandRadius x := by
  by_cases hz0 : z = 0
  · subst hz0
    simpa using gelfandRadius_nonneg x
  by_contra hgt
  push Not at hgt
  set r : ℝ := ‖z‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz0
  set y : R := r⁻¹ • x
  set w : ℂ := ((r⁻¹ : ℝ) : ℂ) * z
  have hw_norm : ‖w‖ = 1 := by
    simp [w, r, inv_mul_cancel₀ hr_pos.ne']
  have hw_mem : w ∈ realSymmSpectrum y := by
    rw [mem_realSymmSpectrum_iff]
    intro hu
    have hpoly : realQuadPoly y w = (r⁻¹) ^ 2 • realQuadPoly x z :=
      realQuadPoly_smul r⁻¹ x z
    rw [hpoly] at hu
    have hunit : IsUnit (r ^ 2 • ((r⁻¹) ^ 2 • realQuadPoly x z)) := by
      have hr2 : IsUnit (r ^ 2) := isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hr_pos.ne')
      exact IsUnit.smul hr2.unit hu
    have hcancel : r ^ 2 • ((r⁻¹) ^ 2 • realQuadPoly x z) = realQuadPoly x z := by
      rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow, one_smul]
    rw [hcancel] at hunit
    exact (mem_realSymmSpectrum_iff.mp hz) hunit
  have hy_gr : gelfandRadius y < 1 := by
    rw [gelfandRadius_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
    exact (inv_mul_lt_iff₀ hr_pos).mpr (by simpa [r] using hgt)
  set ρ : ℝ := (gelfandRadius y + 1) / 2 with hρ_def
  have hρ_nonneg : 0 ≤ ρ := by linarith [hρ_def, gelfandRadius_nonneg y]
  have hρ_lt : ρ < 1 := by linarith [hρ_def]
  have hy_lt_ρ : gelfandRadius y < ρ := by linarith [hρ_def]
  obtain ⟨C, -, hCpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt y hy_lt_ρ
  have htend : Tendsto (fun n : ℕ ↦ ‖y ^ n‖) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ norm_nonneg _) hCpow <| by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt).const_mul C
  have hlt_ev : ∀ᶠ n : ℕ in atTop, ‖y ^ n‖ < (1 / 4 : ℝ) :=
    (tendsto_order.mp htend).2 (1 / 4) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlt_ev
  have hNle : N ≤ 2 ^ N := Nat.le_of_lt Nat.lt_two_pow_self
  have hnorm_yk : ‖y ^ (2 ^ N)‖ < (1 / 4 : ℝ) := hN (2 ^ N) hNle
  set a : R := y ^ (2 ^ N)
  set u : ℂ := w ^ (2 ^ N)
  have hu_norm : ‖u‖ = 1 := by simp [u, hw_norm]
  have hu_re : |u.re| ≤ 1 := (Complex.abs_re_le_norm u).trans_eq hu_norm
  have hu_nsq : Complex.normSq u = 1 := by
    rw [Complex.normSq_eq_norm_sq, hu_norm, one_pow]
  set t : R := (2 * u.re) • a - a ^ 2
  have hpoly_t : realQuadPoly a u = 1 - t := by
    rw [realQuadPoly_def, hu_nsq, one_smul]
    simp only [t]
    abel
  have ht_norm : ‖t‖ < 1 := by
    have ha_nonneg : 0 ≤ ‖a‖ := norm_nonneg a
    have h1 : ‖(2 * u.re) • a‖ ≤ 2 * ‖a‖ := by
      calc ‖(2 * u.re) • a‖ ≤ ‖2 * u.re‖ * ‖a‖ := norm_smul_le _ _
        _ = 2 * |u.re| * ‖a‖ := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * 1 * ‖a‖ := by gcongr
        _ = 2 * ‖a‖ := by ring
    have h2 : ‖a ^ 2‖ ≤ ‖a‖ ^ 2 := by
      simpa [sq] using norm_mul_le a a
    have h3 : ‖t‖ ≤ 2 * ‖a‖ + ‖a‖ ^ 2 := by
      calc ‖t‖ ≤ ‖(2 * u.re) • a‖ + ‖a ^ 2‖ := norm_sub_le _ _
        _ ≤ 2 * ‖a‖ + ‖a‖ ^ 2 := add_le_add h1 h2
    nlinarith [hnorm_yk]
  have hu_unit : IsUnit (realQuadPoly a u) := by
    rw [hpoly_t]
    exact ⟨Units.oneSub t ht_norm, Units.val_oneSub t ht_norm⟩
  exact (mem_realSymmSpectrum_iff.mp (pow_two_pow_mem_realSymmSpectrum hw_mem N)) hu_unit

/-- Outside the closed disk of radius `gelfandRadius x`, `z` lies outside `realSymmSpectrum x`
and `realQuadPoly x z` is a unit. -/
theorem notMem_realSymmSpectrum_of_gelfandRadius_lt {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] {x : R} {z : ℂ} (hgt : gelfandRadius x < ‖z‖) :
    z ∉ realSymmSpectrum x ∧ IsUnit (realQuadPoly x z) := by
  have hnot : z ∉ realSymmSpectrum x := fun hz ↦
    not_lt_of_ge (realSymmSpectrum_gelfandRadius_bound x hz) hgt
  exact ⟨hnot, notMem_realSymmSpectrum_iff.mp hnot⟩

/-- `realSymmSpectrum x` is contained in the closed ball of radius `gelfandRadius x` around `0`. -/
theorem realSymmSpectrum_subset_closedBall_gelfandRadius {R : Type*} [NormedRing R]
    [NormedAlgebra ℝ R] [CompleteSpace R] (x : R) :
    realSymmSpectrum x ⊆ Metric.closedBall (0 : ℂ) (gelfandRadius x) := fun z hz ↦ by
  simpa [Metric.mem_closedBall, dist_zero_right] using realSymmSpectrum_gelfandRadius_bound x hz

/-- Any real scalar in `realSymmSpectrum x` has absolute value at most `gelfandRadius x`. -/
theorem abs_le_gelfandRadius_of_ofReal_mem_realSymmSpectrum {R : Type*} [NormedRing R]
    [NormedAlgebra ℝ R] [CompleteSpace R] {x : R} {lam : ℝ}
    (hlam : (lam : ℂ) ∈ realSymmSpectrum x) :
    |lam| ≤ gelfandRadius x := by
  simpa [Complex.norm_real, Real.norm_eq_abs] using realSymmSpectrum_gelfandRadius_bound x hlam

/-- Any real scalar in `realSymmSpectrum x` satisfies `lam ≤ gelfandRadius x`. -/
theorem ofReal_le_gelfandRadius_of_mem_realSymmSpectrum {R : Type*} [NormedRing R]
    [NormedAlgebra ℝ R] [CompleteSpace R] {x : R} {lam : ℝ}
    (hlam : (lam : ℂ) ∈ realSymmSpectrum x) :
    lam ≤ gelfandRadius x :=
  (le_abs_self lam).trans (abs_le_gelfandRadius_of_ofReal_mem_realSymmSpectrum hlam)

/-- Any unital `ℝ`-algebra isomorphism preserves `realSymmSpectrum`. -/
theorem realSymmSpectrum_map_algEquiv {R S : Type*} [Ring R] [Algebra ℝ R] [Ring S] [Algebra ℝ S]
    (e : R ≃ₐ[ℝ] S) (x : R) :
    realSymmSpectrum (e x) = realSymmSpectrum x := by
  ext z
  have hmap : e (realQuadPoly x z) = realQuadPoly (e x) z :=
    map_realQuadPoly_algHom e.toAlgHom x z
  rw [mem_realSymmSpectrum_iff, mem_realSymmSpectrum_iff, ← hmap]
  constructor
  · intro h hu
    exact h (hu.map e.toRingHom)
  · intro h hu
    have hinv : IsUnit (e.symm (e (realQuadPoly x z))) := hu.map e.symm.toRingHom
    rw [e.symm_apply_apply] at hinv
    exact h hinv

/-- Spectral-radius bound transported along any unital `ℝ`-algebra isomorphism into a real Banach
algebra. -/
theorem realSymmSpectrum_gelfandRadius_bound_of_algEquiv {R S : Type*} [Ring R] [Algebra ℝ R]
    [NormedRing S] [NormedAlgebra ℝ S] [CompleteSpace S]
    (e : R ≃ₐ[ℝ] S) (x : R) {z : ℂ} (hz : z ∈ realSymmSpectrum x) :
    ‖z‖ ≤ gelfandRadius (e x) :=
  realSymmSpectrum_gelfandRadius_bound (e x) (by rwa [realSymmSpectrum_map_algEquiv])

/-- Complexification factors `realQuadPoly T z` into
`(T.complexify - z • 1) * (T.complexify - starRingEnd ℂ z • 1)`. -/
theorem complexify_realQuadPoly {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (z : ℂ) :
    (realQuadPoly T z).complexify =
      (T.complexify - z • (1 : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E)) *
        (T.complexify -
          starRingEnd ℂ z • (1 : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E)) := by
  have h1 : (realQuadPoly T z).complexify =
      T.complexify ^ 2 - ((2 * z.re : ℝ) : ℂ) • T.complexify +
        ((Complex.normSq z : ℝ) : ℂ) •
          (1 : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E) := by
    rw [realQuadPoly_def, ContinuousLinearMap.complexify_add, ContinuousLinearMap.complexify_sub,
      ContinuousLinearMap.complexify_smul, ContinuousLinearMap.complexify_smul,
      sq, sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.complexify_comp,
      ContinuousLinearMap.one_def, ContinuousLinearMap.complexify_id,
      ← ContinuousLinearMap.one_def]
  rw [h1]
  have hadd : ((2 * z.re : ℝ) : ℂ) = z + starRingEnd ℂ z := by
    simpa using (Complex.add_conj z).symm
  have hmul : ((Complex.normSq z : ℝ) : ℂ) = z * starRingEnd ℂ z := by
    simpa using (Complex.mul_conj z).symm
  rw [hadd, hmul]
  simp only [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_sub, smul_smul]
  rw [← sq T.complexify, add_smul, mul_comm (starRingEnd ℂ z) z]
  abel

/-- For any bounded real linear operator `T : E →L[ℝ] E`, the Kaplansky real-symmetric spectrum
coincides with the complex spectrum of its complexification `T.complexify`. -/
theorem realSymmSpectrum_eq_spectrum_complexify {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (T : E →L[ℝ] E) :
    realSymmSpectrum T = spectrum ℂ T.complexify := by
  ext z
  have hcomm :
      Commute
        (T.complexify - z • (1 : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E))
        (T.complexify -
          starRingEnd ℂ z • (1 : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E)) := by
    simp only [Commute, SemiconjBy, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, mul_one,
      one_mul, smul_sub, smul_smul, mul_comm z (starRingEnd ℂ z)]
    abel
  have hiff : IsUnit (realQuadPoly T z) ↔
      z ∉ spectrum ℂ T.complexify ∧ starRingEnd ℂ z ∉ spectrum ℂ T.complexify := by
    rw [← ContinuousLinearMap.isUnit_complexify_iff, complexify_realQuadPoly,
      hcomm.isUnit_mul_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_not, ← IsUnit.neg_iff, neg_sub]
        exact h1
      · rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_not, ← IsUnit.neg_iff, neg_sub]
        exact h2
    · rintro ⟨h1, h2⟩
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_not, ← IsUnit.neg_iff,
        neg_sub] at h1 h2
      exact ⟨h1, h2⟩
  rw [mem_realSymmSpectrum_iff, hiff, ContinuousLinearMap.conj_mem_spectrum_complexify_iff,
    and_self, not_not]

/-- The canonical unital `ℝ`-algebra isomorphism identifying `Matrix n n ℝ` with bounded linear
operators `(n → ℝ) →L[ℝ] (n → ℝ)`. -/
noncomputable def matrixToCLMAlgEquiv (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix n n ℝ ≃ₐ[ℝ] ((n → ℝ) →L[ℝ] (n → ℝ)) :=
  AlgEquiv.ofLinearEquiv
    (Matrix.toLin'.trans LinearMap.toContinuousLinearMap)
    (by
      ext v i
      simp [Matrix.toLin'_one])
    (fun M N ↦ by
      ext v i
      simp [Matrix.toLin'_mul, mul_apply_eq_comp])

/-- Pointwise evaluation of `matrixToCLMAlgEquiv`. -/
@[simp, grind =]
theorem matrixToCLMAlgEquiv_apply {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (v : n → ℝ) :
    matrixToCLMAlgEquiv n M v = Matrix.mulVec M v := by
  change (LinearMap.toContinuousLinearMap (Matrix.toLin' M)) v = Matrix.mulVec M v
  simp

/-- Matrix real-symmetric spectral-radius bound via the canonical operator norm on
`(n → ℝ) →L[ℝ] (n → ℝ)`. -/
theorem matrix_realSymmSpectrum_gelfandRadius_bound {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) {z : ℂ} (hz : z ∈ realSymmSpectrum M) :
    ‖z‖ ≤ gelfandRadius (matrixToCLMAlgEquiv n M) :=
  realSymmSpectrum_gelfandRadius_bound_of_algEquiv (matrixToCLMAlgEquiv n) M hz

/-- Complex matrix spectrum bound in terms of the real operator Gelfand radius. -/
theorem matrix_spectrum_map_gelfandRadius_bound {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) {z : ℂ} (hz : z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ))) :
    ‖z‖ ≤ gelfandRadius (matrixToCLMAlgEquiv n M) :=
  matrix_realSymmSpectrum_gelfandRadius_bound M
    (by rwa [Matrix.realSymmSpectrum_eq_spectrum_map])

/-- Complex matrix spectrum bound under any unital `ℝ`-algebra isomorphism into a real Banach
algebra (in particular, under any Banach-algebra norm compatible with matrix multiplication). -/
theorem matrix_spectrum_map_gelfandRadius_bound_of_algEquiv {n S : Type*} [Fintype n]
    [DecidableEq n] [NormedRing S] [NormedAlgebra ℝ S] [CompleteSpace S]
    (e : Matrix n n ℝ ≃ₐ[ℝ] S) (M : Matrix n n ℝ) {z : ℂ}
    (hz : z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ))) :
    ‖z‖ ≤ gelfandRadius (e M) :=
  realSymmSpectrum_gelfandRadius_bound_of_algEquiv e M
    (by rwa [Matrix.realSymmSpectrum_eq_spectrum_map])

/-- **Quadratic resolvent factorization for real matrices**: for any finite real square matrix `M`
and `z ∉ realSymmSpectrum M`, mapping the inverse of `realQuadPoly M z` into `ℂ` factors as
`resolvent M_ℂ z * resolvent M_ℂ (star z)`. -/
theorem realQuadPoly_resolventFactorization {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) {z : ℂ} (hz : z ∉ realSymmSpectrum M) :
    (Ring.inverse (realQuadPoly M z)).map (algebraMap ℝ ℂ) =
      resolvent (M.map (algebraMap ℝ ℂ)) z *
        resolvent (M.map (algebraMap ℝ ℂ)) (star z) := by
  set Mc : Matrix n n ℂ := M.map (algebraMap ℝ ℂ)
  have hu_real : IsUnit (realQuadPoly M z) := notMem_realSymmSpectrum_iff.mp hz
  have hz_not : z ∉ spectrum ℂ Mc := by
    rwa [← Matrix.realSymmSpectrum_eq_spectrum_map M]
  have hstar_not : star z ∉ spectrum ℂ Mc := by
    rw [← Matrix.realSymmSpectrum_eq_spectrum_map M, star_mem_realSymmSpectrum_iff]
    exact hz
  have hu_z : IsUnit (z • (1 : Matrix n n ℂ) - Mc) := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hz_not
  have hu_star : IsUnit (star z • (1 : Matrix n n ℂ) - Mc) := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hstar_not
  have hres_z : resolvent Mc z = Ring.inverse (z • (1 : Matrix n n ℂ) - Mc) := by
    simp [resolvent, Algebra.algebraMap_eq_smul_one]
  have hres_star : resolvent Mc (star z) = Ring.inverse (star z • (1 : Matrix n n ℂ) - Mc) := by
    simp [resolvent, Algebra.algebraMap_eq_smul_one]
  have hmap_poly : (realQuadPoly M z).map (algebraMap ℝ ℂ) =
      (z • (1 : Matrix n n ℂ) - Mc) * (star z • (1 : Matrix n n ℂ) - Mc) := by
    rw [Matrix.map_realQuadPoly]
    have hneg : ∀ w : ℂ, Mc - w • (1 : Matrix n n ℂ) = -(w • (1 : Matrix n n ℂ) - Mc) :=
      fun w ↦ (neg_sub _ _).symm
    rw [hneg z, hneg (star z), neg_mul_neg]
  have hleft_inv : (Ring.inverse (realQuadPoly M z)).map (algebraMap ℝ ℂ) *
      (realQuadPoly M z).map (algebraMap ℝ ℂ) = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
      Ring.inverse_mul_cancel _ hu_real, map_one]
  have hcomm_res :
      Commute (star z • (1 : Matrix n n ℂ) - Mc) (resolvent Mc z) := by
    have hcomm_fac :
        Commute (star z • (1 : Matrix n n ℂ) - Mc) (z • (1 : Matrix n n ℂ) - Mc) := by
      simp only [Commute, SemiconjBy, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, mul_one,
        one_mul, smul_sub, smul_smul, mul_comm (star z) z]
      abel
    rw [hres_z]
    calc (star z • (1 : Matrix n n ℂ) - Mc) * Ring.inverse (z • (1 : Matrix n n ℂ) - Mc)
        = Ring.inverse (z • (1 : Matrix n n ℂ) - Mc) * (z • (1 : Matrix n n ℂ) - Mc) *
            ((star z • (1 : Matrix n n ℂ) - Mc) * Ring.inverse (z • (1 : Matrix n n ℂ) - Mc)) := by
            rw [Ring.inverse_mul_cancel _ hu_z, one_mul]
      _ = Ring.inverse (z • (1 : Matrix n n ℂ) - Mc) *
            (((z • (1 : Matrix n n ℂ) - Mc) * (star z • (1 : Matrix n n ℂ) - Mc)) *
              Ring.inverse (z • (1 : Matrix n n ℂ) - Mc)) := by
            simp only [mul_assoc]
      _ = Ring.inverse (z • (1 : Matrix n n ℂ) - Mc) *
            (((star z • (1 : Matrix n n ℂ) - Mc) * (z • (1 : Matrix n n ℂ) - Mc)) *
              Ring.inverse (z • (1 : Matrix n n ℂ) - Mc)) := by
            rw [hcomm_fac.eq]
      _ = Ring.inverse (z • (1 : Matrix n n ℂ) - Mc) * (star z • (1 : Matrix n n ℂ) - Mc) := by
            rw [mul_assoc, Ring.mul_inverse_cancel _ hu_z, mul_one]
  have hright_fac : (realQuadPoly M z).map (algebraMap ℝ ℂ) *
      (resolvent Mc z * resolvent Mc (star z)) = 1 := by
    rw [hmap_poly, mul_assoc, ← mul_assoc (star z • (1 : Matrix n n ℂ) - Mc) (resolvent Mc z),
      hcomm_res.eq, mul_assoc (resolvent Mc z), hres_star, Ring.mul_inverse_cancel _ hu_star,
      mul_one, hres_z, Ring.mul_inverse_cancel _ hu_z]
  exact resolvent_unique_of_twoSidedInv hleft_inv hright_fac

/-- At a real parameter `(s : ℂ) ∉ realSymmSpectrum x`, the inverse of `realQuadPoly x (s : ℂ)`
is the square of the real resolvent `Ring.inverse (s • 1 - x)`. -/
theorem realQuadPoly_ofReal_resolvent_sq {R : Type*} [Ring R] [Algebra ℝ R]
    (x : R) {s : ℝ} (hs : (s : ℂ) ∉ realSymmSpectrum x) :
    Ring.inverse (realQuadPoly x (s : ℂ)) = (Ring.inverse (s • (1 : R) - x)) ^ 2 := by
  have hu_poly : IsUnit (realQuadPoly x (s : ℂ)) := notMem_realSymmSpectrum_iff.mp hs
  have hu_sub : IsUnit (s • (1 : R) - x) := by
    have h1 : IsUnit (x - s • (1 : R)) := by
      simpa [ofReal_mem_realSymmSpectrum_iff] using hs
    simpa [neg_sub] using h1.neg
  have hpoly_eq : realQuadPoly x (s : ℂ) = (s • (1 : R) - x) ^ 2 := by
    rw [realQuadPoly_ofReal, ← neg_sq, neg_sub]
  have hleft : Ring.inverse (realQuadPoly x (s : ℂ)) * realQuadPoly x (s : ℂ) = 1 :=
    Ring.inverse_mul_cancel _ hu_poly
  have hright : realQuadPoly x (s : ℂ) * (Ring.inverse (s • (1 : R) - x)) ^ 2 = 1 := by
    rw [hpoly_eq, sq, sq, mul_assoc, ← mul_assoc (s • (1 : R) - x) (Ring.inverse _),
      Ring.mul_inverse_cancel _ hu_sub, one_mul, Ring.mul_inverse_cancel _ hu_sub]
  exact resolvent_unique_of_twoSidedInv hleft hright

/-- Beyond the Gelfand spectral radius of a cone-preserving operator `T`, `(lam : ℂ)` lies outside
`realSymmSpectrum T` and `Ring.inverse (realQuadPoly T (lam : ℂ))` preserves the cone `K`. -/
theorem realQuadPoly_inverse_mapsTo_cone_of_gelfandRadius_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : Set E} (hK : IsProperConvexCone K)
    {T : E →L[ℝ] E} (hpos : MapsTo T K K) {lam : ℝ} (hlam : gelfandRadius T < lam) :
    (lam : ℂ) ∉ realSymmSpectrum T ∧
      MapsTo (⇑(Ring.inverse (realQuadPoly T (lam : ℂ)) : E →L[ℝ] E)) K K := by
  have hlam_pos : 0 < lam := (gelfandRadius_nonneg T).trans_lt hlam
  have hnot : (lam : ℂ) ∉ realSymmSpectrum T := by
    refine (notMem_realSymmSpectrum_of_gelfandRadius_lt ?_).1
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos] using hlam
  refine ⟨hnot, ?_⟩
  obtain ⟨R, hleft, hright, hRK⟩ :=
    ContinuousLinearMap.exists_positive_resolvent_of_gelfandRadius_lt hK hpos hlam
  have hu : IsUnit (lam • (1 : E →L[ℝ] E) - T) :=
    ⟨⟨lam • (1 : E →L[ℝ] E) - T, R, hright, hleft⟩, rfl⟩
  have hR_eq : Ring.inverse (lam • (1 : E →L[ℝ] E) - T) = R :=
    resolvent_unique_of_twoSidedInv (Ring.inverse_mul_cancel _ hu) hright
  have hinv_eq : Ring.inverse (realQuadPoly T (lam : ℂ)) = R ^ 2 := by
    rw [realQuadPoly_ofReal_resolvent_sq T hnot, hR_eq]
  rw [hinv_eq, sq]
  intro x hx
  rw [mul_apply_eq_comp]
  exact hRK (hRK hx)

/-- Derivative of `realQuadPoly x z` under a continuous real derivation `D`. -/
theorem derivation_realQuadPoly {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {D : R →L[ℝ] R} (hD : ∀ a b : R, D (a * b) = a * D b + D a * b) (x : R) (z : ℂ) :
    D (realQuadPoly x z) = x * D x + D x * x - (2 * z.re) • D x := by
  rw [realQuadPoly_def, map_add, map_sub, map_smul, derivation_smul_one_eq_zero hD, add_zero,
    sq, hD x x]

/-- Derivative of `Ring.inverse (realQuadPoly x z)` outside `realSymmSpectrum x` under a
continuous real derivation `D`. -/
theorem derivation_inverse_realQuadPoly {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {D : R →L[ℝ] R} (hD : ∀ a b : R, D (a * b) = a * D b + D a * b)
    {x : R} {z : ℂ} (hz : z ∉ realSymmSpectrum x) :
    D (Ring.inverse (realQuadPoly x z)) =
      -(Ring.inverse (realQuadPoly x z) *
        (x * D x + D x * x - (2 * z.re) • D x) *
        Ring.inverse (realQuadPoly x z)) := by
  rw [derivation_ringInverse_eq hD (notMem_realSymmSpectrum_iff.mp hz),
    derivation_realQuadPoly hD]

/-- In any nontrivial unital normed ring, `gelfandRadius 1 = 1`
(without assuming `NormOneClass`). -/
theorem gelfandRadius_one_of_nontrivial {R : Type*} [NormedRing R] [Nontrivial R] :
    gelfandRadius (1 : R) = 1 := by
  have h1_pos : (0 : ℝ) < ‖(1 : R)‖ := norm_pos_iff.mpr one_ne_zero
  have ht1 := tendsto_gelfandRadius (1 : R)
  have ht2 : Tendsto (fun k : ℕ ↦ ‖(1 : R) ^ k‖ ^ (k : ℝ)⁻¹) atTop (𝓝 1) := by
    have hconst : (fun k : ℕ ↦ ‖(1 : R) ^ k‖ ^ (k : ℝ)⁻¹) =
        fun k : ℕ ↦ ‖(1 : R)‖ ^ (k : ℝ)⁻¹ := by
      ext k
      rw [one_pow]
    rw [hconst]
    have hcomp :=
      ((Real.continuousAt_const_rpow h1_pos.ne').tendsto.comp
        tendsto_inv_atTop_zero).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, Real.rpow_zero] using hcomp
  exact tendsto_nhds_unique ht1 ht2

end RealSymmSpectrumAndFactorization

section ConcreteWitnesses

private noncomputable def posSymmOp : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ![2 * v 0 + v 1, v 0 + 2 * v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring }

private noncomputable def swapEquiv : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ ![v 1, v 0]
      invFun := fun v ↦ ![v 1, v 0]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp }

private noncomputable def projFirstOp : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ![v 0, 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp }

private noncomputable def upperTriOp : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ![2 * v 0 + v 1, v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp; ring }

private lemma posSymmOp_mapsTo :
    MapsTo posSymmOp {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i} {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i} := by
  intro x hx i
  fin_cases i
  · change 0 ≤ 2 * x 0 + x 1; linarith [hx 0, hx 1]
  · change 0 ≤ x 0 + 2 * x 1; linarith [hx 0, hx 1]

private lemma posSymmOp_mem_realSymmSpectrum_three : (3 : ℂ) ∈ realSymmSpectrum posSymmOp := by
  have h3 : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
  rw [h3, ofReal_mem_realSymmSpectrum_iff]
  intro hu
  obtain ⟨V, hV⟩ := hu
  have h0 : (posSymmOp - (3 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) ![1, 1] = 0 := by
    ext i; fin_cases i <;> simp [posSymmOp] <;> norm_num
  have h1 : (![1, 1] : Fin 2 → ℝ) = 0 := by
    have hmul := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ L ![1, 1]) V.inv_mul
    rw [hV, mul_apply_eq_comp, h0, map_zero] at hmul
    simpa using hmul.symm
  have hcontra := congrArg (fun f : Fin 2 → ℝ ↦ f 0) h1
  norm_num at hcontra

private lemma posSymmOp_gelfandRadius : gelfandRadius posSymmOp = 3 := by
  have hnorm_le : ‖posSymmOp‖ ≤ 3 := by
    refine ContinuousLinearMap.opNorm_le_bound posSymmOp (by norm_num) fun v ↦ ?_
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
    have h1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
    fin_cases i
    · change |2 * v 0 + v 1| ≤ 3 * ‖v‖
      calc |2 * v 0 + v 1| ≤ |2 * v 0| + |v 1| := abs_add_le _ _
        _ = 2 * |v 0| + |v 1| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 3 * ‖v‖ := by linarith
    · change |v 0 + 2 * v 1| ≤ 3 * ‖v‖
      calc |v 0 + 2 * v 1| ≤ |v 0| + |2 * v 1| := abs_add_le _ _
        _ = |v 0| + 2 * |v 1| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 3 * ‖v‖ := by linarith
  have hge : 3 ≤ gelfandRadius posSymmOp := by
    have h3 : ((3 : ℝ) : ℂ) ∈ realSymmSpectrum posSymmOp := by
      simpa using posSymmOp_mem_realSymmSpectrum_three
    exact ofReal_le_gelfandRadius_of_mem_realSymmSpectrum h3
  exact le_antisymm ((gelfandRadius_le_norm posSymmOp).trans hnorm_le) hge

private lemma upperTriOp_mapsTo :
    MapsTo upperTriOp {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i} {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i} := by
  intro x hx i
  fin_cases i
  · change 0 ≤ 2 * x 0 + x 1; linarith [hx 0, hx 1]
  · change 0 ≤ x 1; exact hx 1

private lemma upperTriOp_gelfandRadius : gelfandRadius upperTriOp = 2 := by
  have hpow : ∀ n : ℕ, upperTriOp ^ n = LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ ![(2 : ℝ) ^ n * v 0 + ((2 : ℝ) ^ n - 1) * v 1, v 1]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
        map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp; ring } := by
    intro n
    induction n with
    | zero =>
      ext v i
      fin_cases i <;> simp
    | succ n ih =>
      rw [pow_succ', ih]
      ext v i
      rw [mul_apply_eq_comp]
      fin_cases i <;> simp [upperTriOp, pow_succ]; ring
  have hle : gelfandRadius upperTriOp ≤ 2 := by
    refine gelfandRadius_le_of_bound (C := 2) (r := 2) (by norm_num) fun n ↦ ?_
    rw [hpow n]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
    have h1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
    have h2n_ge : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have h2n_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    have h2n_sub_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ n - 1 := by linarith
    fin_cases i
    · change |(2 : ℝ) ^ n * v 0 + ((2 : ℝ) ^ n - 1) * v 1| ≤ 2 * (2 : ℝ) ^ n * ‖v‖
      calc |(2 : ℝ) ^ n * v 0 + ((2 : ℝ) ^ n - 1) * v 1|
          ≤ |(2 : ℝ) ^ n * v 0| + |((2 : ℝ) ^ n - 1) * v 1| := abs_add_le _ _
        _ = (2 : ℝ) ^ n * |v 0| + ((2 : ℝ) ^ n - 1) * |v 1| := by
          rw [abs_mul, abs_of_nonneg h2n_nonneg, abs_mul, abs_of_nonneg h2n_sub_nonneg]
        _ ≤ (2 : ℝ) ^ n * ‖v‖ + ((2 : ℝ) ^ n - 1) * ‖v‖ := by nlinarith [norm_nonneg v]
        _ ≤ 2 * (2 : ℝ) ^ n * ‖v‖ := by nlinarith [norm_nonneg v]
    · change |v 1| ≤ 2 * (2 : ℝ) ^ n * ‖v‖
      nlinarith [norm_nonneg v]
  have hmem2 : ((2 : ℝ) : ℂ) ∈ realSymmSpectrum upperTriOp := by
    rw [ofReal_mem_realSymmSpectrum_iff]
    intro hu
    obtain ⟨U, hU⟩ := hu
    have h0 : (upperTriOp - (2 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) ![1, 0] = 0 := by
      ext i; fin_cases i <;> simp [upperTriOp]
    have h1 : (![1, 0] : Fin 2 → ℝ) = 0 := by
      have hmul := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ L ![1, 0]) U.inv_mul
      rw [hU, mul_apply_eq_comp, h0, map_zero] at hmul
      simpa using hmul.symm
    have hcontra := congrArg (fun f : Fin 2 → ℝ ↦ f 0) h1
    norm_num at hcontra
  exact le_antisymm hle (ofReal_le_gelfandRadius_of_mem_realSymmSpectrum hmem2)

/-- Concrete positive witness on `Fin 2 → ℝ` for the symmetric cone-preserving operator
`T (x₀, x₁) = (2 x₀ + x₁, x₀ + 2 x₁)`: `gelfandRadius T = 3`, `(3 : ℂ) ∈ realSymmSpectrum T`
achieves equality `‖(3 : ℂ)‖ = gelfandRadius T`, the coordinate swap `U` preserves `K` and
satisfies `conjOp U T = T`, the inner derivation `D = innerDerivation ℝ projFirstOp` satisfies
`D T ≠ 0` and the resolvent Leibniz identity at `lam = 4`, and `Ring.inverse (realQuadPoly T 4)`
preserves `K`. -/
private theorem posSymmFinTwo_kreinRutman_hochschild_witness :
    let K : Set (Fin 2 → ℝ) := {x | ∀ i, 0 ≤ x i}
    ∃ T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
    ∃ U : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ),
    ∃ D : ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)),
      IsProperConvexCone K ∧ MapsTo T K K ∧
      gelfandRadius T = 3 ∧
      (3 : ℂ) ∈ realSymmSpectrum T ∧ ‖(3 : ℂ)‖ = gelfandRadius T ∧
      U '' K = K ∧ conjOp U T = T ∧
      ContinuousMultilinearMap.ofSubsingleton ℝ _ _ 0 D ∈
        ContinuousLinearMap.hochschildBimoduleCocycles
          (ContinuousLinearMap.mul ℝ ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)))
          (ContinuousLinearMap.mul ℝ ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))).flip 1 ∧
      D T ≠ 0 ∧
      (∃! R : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
        R * ((4 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) - T) = 1 ∧
        ((4 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) - T) * R = 1 ∧
        MapsTo R K K ∧ D R = R * D T * R ∧ (MapsTo (D T) K K → MapsTo (D R) K K)) ∧
      ((4 : ℂ) ∉ realSymmSpectrum T ∧
        MapsTo (⇑(Ring.inverse (realQuadPoly T (4 : ℂ)) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) K K) := by
  intro K
  have hK : IsProperConvexCone K := nonnegCone_finTwo_isSolidCone.isProperConvexCone
  have hUK : swapEquiv '' K = K := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      fin_cases i
      · exact hy 1
      · exact hy 0
    · intro hx
      refine ⟨![x 1, x 0], ?_, ?_⟩
      · intro i; fin_cases i <;> [exact hx 1; exact hx 0]
      · ext i; fin_cases i <;> simp [swapEquiv]
  have hconj : conjOp swapEquiv posSymmOp = posSymmOp := by
    ext v i
    fin_cases i <;> simp [conjOp_apply, swapEquiv, posSymmOp] <;> ring
  let D := innerDerivation ℝ projFirstOp
  have hD_cocycle := innerDerivation_mem_hochschildCocycles (𝕜 := ℝ) projFirstOp
  have hDT_ne : D posSymmOp ≠ 0 := by
    intro h0
    have hev := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ L ![0, 1] 0) h0
    simp [D, innerDerivation_apply, mul_apply_eq_comp, projFirstOp, posSymmOp] at hev
  have hlam : gelfandRadius posSymmOp < 4 := by
    rw [posSymmOp_gelfandRadius]; norm_num
  have h4_eq : ((4 : ℝ) : ℂ) = (4 : ℂ) := by norm_num
  refine ⟨posSymmOp, swapEquiv, D, hK, posSymmOp_mapsTo, posSymmOp_gelfandRadius,
    posSymmOp_mem_realSymmSpectrum_three, ?_, hUK, hconj, hD_cocycle, hDT_ne,
    kreinRutman_positiveResolvent_hochschildCocycle hK posSymmOp_mapsTo hlam hD_cocycle, ?_⟩
  · rw [posSymmOp_gelfandRadius]; norm_num
  · simpa [h4_eq] using
      realQuadPoly_inverse_mapsTo_cone_of_gelfandRadius_lt hK posSymmOp_mapsTo hlam

/-- Non-trivial cone-preserving derivation witness on `Fin 2 → ℝ`: for the upper-triangular
cone-preserving operator `T (x₀, x₁) = (2 x₀ + x₁, x₁)` with `gelfandRadius T = 2` and inner
derivation `D = innerDerivation ℝ projFirstOp`, both `D T` and `D R` (at `lam = 3`) are nonzero
and map the nonnegative orthant `K` into itself. -/
private theorem upperTriFinTwo_positiveDerivation_witness :
    let K : Set (Fin 2 → ℝ) := {x | ∀ i, 0 ≤ x i}
    ∃ T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
    ∃ D : ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)),
      IsProperConvexCone K ∧ MapsTo T K K ∧
      gelfandRadius T = 2 ∧
      ContinuousMultilinearMap.ofSubsingleton ℝ _ _ 0 D ∈
        ContinuousLinearMap.hochschildBimoduleCocycles
          (ContinuousLinearMap.mul ℝ ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)))
          (ContinuousLinearMap.mul ℝ ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))).flip 1 ∧
      MapsTo (D T) K K ∧ D T ≠ 0 ∧
      ∃ R : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
        R * ((3 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) - T) = 1 ∧
        ((3 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) - T) * R = 1 ∧
        MapsTo R K K ∧ D R = R * D T * R ∧ MapsTo (D R) K K ∧ D R ≠ 0 := by
  intro K
  have hK : IsProperConvexCone K := nonnegCone_finTwo_isSolidCone.isProperConvexCone
  let D := innerDerivation ℝ projFirstOp
  have hD_cocycle := innerDerivation_mem_hochschildCocycles (𝕜 := ℝ) projFirstOp
  have hDT_maps : MapsTo (D upperTriOp) K K := by
    intro x hx i
    fin_cases i
    · change (0 : ℝ) ≤ (2 * x 0 + x 1) - (2 * x 0 + 0)
      linarith [hx 1]
    · change (0 : ℝ) ≤ (0 : ℝ) - 0
      norm_num
  have hDT_ne : D upperTriOp ≠ 0 := by
    intro h0
    have hev := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ L ![0, 1] 0) h0
    simp [D, innerDerivation_apply, mul_apply_eq_comp, projFirstOp, upperTriOp] at hev
  have hlam : gelfandRadius upperTriOp < 3 := by
    rw [upperTriOp_gelfandRadius]; norm_num
  obtain ⟨R, ⟨hleft, hright, hRK, hDR, hDR_pos⟩, -⟩ :=
    kreinRutman_positiveResolvent_hochschildCocycle hK upperTriOp_mapsTo hlam hD_cocycle
  have hDR_ne : D R ≠ 0 := by
    intro h0
    have h1 : D upperTriOp = 0 := by
      calc D upperTriOp
          = 1 * D upperTriOp * 1 := by simp
        _ = ((3 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) - upperTriOp) * R * D upperTriOp *
              (R * ((3 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) - upperTriOp)) := by
            rw [hright, hleft]
        _ = ((3 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) - upperTriOp) *
              (R * D upperTriOp * R) *
              ((3 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) - upperTriOp) := by
            simp only [mul_assoc]
        _ = 0 := by rw [← hDR, h0, mul_zero, zero_mul]
    exact hDT_ne h1
  exact ⟨upperTriOp, D, hK, upperTriOp_mapsTo, upperTriOp_gelfandRadius, hD_cocycle, hDT_maps,
    hDT_ne, R, hleft, hright, hRK, hDR, hDR_pos hDT_maps, hDR_ne⟩

private def rotMat : Matrix (Fin 2) (Fin 2) ℝ := ![![0, -1], ![1, 0]]

private lemma rotMat_sq : rotMat ^ 2 = -1 := by
  ext i j
  rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [rotMat]

private lemma rotMat_realQuadPoly (z : ℂ) :
    realQuadPoly rotMat z =
      (Complex.normSq z - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (2 * z.re) • rotMat := by
  rw [realQuadPoly_def, rotMat_sq, sub_smul, one_smul]
  abel

private lemma rotMat_det_realQuadPoly (z : ℂ) :
    (realQuadPoly rotMat z).det = (Complex.normSq z - 1) ^ 2 + (2 * z.re) ^ 2 := by
  rw [rotMat_realQuadPoly, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp [rotMat]
  ring

/-- Concrete matrix non-vacuity and sharpness witness on `Matrix (Fin 2) (Fin 2) ℝ`: the
quarter-turn rotation matrix `M = ![![0, -1], ![1, 0]]` has empty real spectrum `spectrum ℝ M = ∅`,
non-real Kaplansky spectrum `realSymmSpectrum M = {I, -I}` achieving equality
`‖I‖ = 1 = gelfandRadius (matrixToCLMAlgEquiv (Fin 2) M)`, and satisfies
`realQuadPoly M (2 * Complex.I) = 3 • 1`, `realQuadPoly M 2 = 3 • 1 - 4 • M`,
`(realQuadPoly M 2).det = 25`, and the complex resolvent factorization at both `z = 2` and the
non-real point `z = 2 * Complex.I`. -/
private theorem rotationMatrixFinTwo_realQuadPoly_witness :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      M = ![![0, -1], ![1, 0]] ∧
      spectrum ℝ M = ∅ ∧
      realSymmSpectrum M = {Complex.I, -Complex.I} ∧
      gelfandRadius (matrixToCLMAlgEquiv (Fin 2) M) = 1 ∧
      ‖Complex.I‖ = gelfandRadius (matrixToCLMAlgEquiv (Fin 2) M) ∧
      realQuadPoly M (2 * Complex.I) = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      realQuadPoly M 2 = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (4 : ℝ) • M ∧
      (realQuadPoly M 2).det = 25 ∧
      (2 : ℂ) ∉ realSymmSpectrum M ∧
      (Ring.inverse (realQuadPoly M 2)).map (algebraMap ℝ ℂ) =
        resolvent (M.map (algebraMap ℝ ℂ)) 2 *
          resolvent (M.map (algebraMap ℝ ℂ)) (star (2 : ℂ)) ∧
      (2 * Complex.I) ∉ realSymmSpectrum M ∧
      (Ring.inverse (realQuadPoly M (2 * Complex.I))).map (algebraMap ℝ ℂ) =
        resolvent (M.map (algebraMap ℝ ℂ)) (2 * Complex.I) *
          resolvent (M.map (algebraMap ℝ ℂ)) (star (2 * Complex.I)) := by
  have hreal_empty : spectrum ℝ rotMat = ∅ := by
    ext r
    simp only [Set.mem_empty_iff_false, iff_false]
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not, Matrix.det_fin_two]
    have hdet :
        (r • (1 : Matrix (Fin 2) (Fin 2) ℝ) - rotMat) 0 0 *
            (r • (1 : Matrix (Fin 2) (Fin 2) ℝ) - rotMat) 1 1 -
          (r • (1 : Matrix (Fin 2) (Fin 2) ℝ) - rotMat) 0 1 *
            (r • (1 : Matrix (Fin 2) (Fin 2) ℝ) - rotMat) 1 0 = r ^ 2 + 1 := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      simp [rotMat]
      ring
    rw [hdet]
    nlinarith [sq_nonneg r]
  have hrss : realSymmSpectrum rotMat = {Complex.I, -Complex.I} := by
    ext z
    rw [mem_realSymmSpectrum_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      rotMat_det_realQuadPoly]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h0
      have h1 : Complex.normSq z - 1 = 0 := by nlinarith [sq_nonneg (2 * z.re)]
      have h2 : 2 * z.re = 0 := by nlinarith [sq_nonneg (Complex.normSq z - 1)]
      have hre : z.re = 0 := by linarith
      have him2 : z.im ^ 2 = 1 := by
        have hns : Complex.normSq z = 1 := by linarith
        rw [Complex.normSq_apply, hre] at hns
        nlinarith
      rcases sq_eq_one_iff.mp him2 with him | him
      · left; exact Complex.ext (by simpa using hre) (by simpa using him)
      · right; exact Complex.ext (by simpa using hre) (by simpa using him)
    · rintro (rfl | rfl) <;> simp [Complex.normSq_apply]
  have hgr : gelfandRadius (matrixToCLMAlgEquiv (Fin 2) rotMat) = 1 := by
    have hsq : (matrixToCLMAlgEquiv (Fin 2) rotMat) ^ 2 = -1 := by
      rw [← map_pow, rotMat_sq, map_neg, map_one]
    have hpow := gelfandRadius_pow_of_ne_zero (matrixToCLMAlgEquiv (Fin 2) rotMat)
      (by decide : (2 : ℕ) ≠ 0)
    rw [hsq, gelfandRadius_neg, gelfandRadius_one_of_nontrivial] at hpow
    nlinarith [gelfandRadius_nonneg (matrixToCLMAlgEquiv (Fin 2) rotMat)]
  have hpoly2I :
      realQuadPoly rotMat (2 * Complex.I) = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [rotMat_realQuadPoly]
    have hns : Complex.normSq (2 * Complex.I) = 4 := by norm_num [Complex.normSq_apply]
    have hre : (2 * Complex.I).re = 0 := by simp
    rw [hns, hre]
    norm_num
  have hpoly2 :
      realQuadPoly rotMat 2 = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (4 : ℝ) • rotMat := by
    rw [rotMat_realQuadPoly]
    have hns : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
    have hre : (2 : ℂ).re = 2 := by simp
    rw [hns, hre]
    norm_num
  have hdet2 : (realQuadPoly rotMat 2).det = 25 := by
    rw [rotMat_det_realQuadPoly]
    norm_num [Complex.normSq_apply]
  have h2_not : (2 : ℂ) ∉ realSymmSpectrum rotMat := by
    rw [hrss]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor <;> intro h
    · have := congrArg Complex.re h; norm_num at this
    · have := congrArg Complex.re h; norm_num at this
  have h2I_not : (2 * Complex.I) ∉ realSymmSpectrum rotMat := by
    rw [hrss]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor <;> intro h
    · have := congrArg Complex.im h; norm_num at this
    · have := congrArg Complex.im h; norm_num at this
  exact ⟨rotMat, rfl, hreal_empty, hrss, hgr, by simp [hgr], hpoly2I, hpoly2, hdet2, h2_not,
    realQuadPoly_resolventFactorization rotMat h2_not, h2I_not,
    realQuadPoly_resolventFactorization rotMat h2I_not⟩

/-- Non-vacuity of Banach-algebra norms on `Matrix (Fin 2) (Fin 2) ℝ`: the `ℓ∞`-operator norm
equips `Matrix (Fin 2) (Fin 2) ℝ` with a `NormedRing` and `CompleteSpace` structure whose
underlying ring is `Matrix.instRing`, and under which the quarter-turn rotation matrix has
Gelfand spectral radius `1`. -/
private theorem exists_normedRing_matrix_finTwo_rotMat_gelfandRadius :
    ∃ (instR : NormedRing (Matrix (Fin 2) (Fin 2) ℝ)),
      instR.toRing = Matrix.instRing ∧
      @CompleteSpace (Matrix (Fin 2) (Fin 2) ℝ) instR.toUniformSpace ∧
      @gelfandRadius (Matrix (Fin 2) (Fin 2) ℝ) instR.toSeminormedRing
        ![![0, -1], ![1, 0]] = 1 := by
  let _ : NormedRing (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.linftyOpNormedAlgebra
  have hC : CompleteSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    FiniteDimensional.completeSpace ℝ (Matrix (Fin 2) (Fin 2) ℝ)
  have hgr : @gelfandRadius (Matrix (Fin 2) (Fin 2) ℝ)
      Matrix.linftyOpNormedRing.toSeminormedRing rotMat = 1 := by
    have hpow := @gelfandRadius_pow_of_ne_zero (Matrix (Fin 2) (Fin 2) ℝ)
      Matrix.linftyOpNormedRing.toSeminormedRing rotMat 2 (by decide)
    rw [rotMat_sq, @gelfandRadius_neg _ Matrix.linftyOpNormedRing.toSeminormedRing,
      @gelfandRadius_one_of_nontrivial _ Matrix.linftyOpNormedRing _] at hpow
    nlinarith [@gelfandRadius_nonneg _ Matrix.linftyOpNormedRing.toSeminormedRing rotMat]
  exact ⟨Matrix.linftyOpNormedRing, rfl, hC, hgr⟩

end ConcreteWitnesses

end PaperLib.Analysis.BanachHochschildDiagInterop

end
