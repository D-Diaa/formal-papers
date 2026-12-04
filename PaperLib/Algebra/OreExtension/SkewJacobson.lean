/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.OreExtension.Basic
public import TauCeti.RingTheory.Jacobson.Basic

import Mathlib.Algebra.Algebra.Pi
import Mathlib.Tactic.NoncommRing

/-!
# Jacobson Radicals of `q`-Skew Ore Extensions and Amitsur's Property

This module develops the foundational ideal-theoretic and radical-theoretic interface for
`q`-skew Ore extensions `R[X; σ, δ]` (`TauCeti.OreExtension σ δ`) over a base ring `R`, proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Constant-part ideal and coefficient-generated ideals**:
   the contraction `J(R[X; σ, δ]) ∩ R` (`PaperLib.OreExtension.constantJacobsonIdeal`) as a
   two-sided ideal of `R` contained in `Ring.jacobson R`, and the extension `I[X; σ, δ]`
   (`PaperLib.OreExtension.coeffIdeal`) as a two-sided ideal of `R[X; σ, δ]` for any
   `(σ, δ)`-stable two-sided ideal `I` of `R`.
2. **Stability under `q`-skew automorphisms**:
   when `k` is a field, `σ : R ≃ₐ[k] R` is a `k`-algebra automorphism, and `δ` is a `q`-skew
   `σ`-derivation (`δ (σ a) = q • σ (δ a)` with `q ≠ 0`), `J(R[X; σ, δ]) ∩ R` is stable under
   both `σ` and `δ`, so `(J(R[X; σ, δ]) ∩ R)[X; σ, δ]` is a well-defined two-sided ideal of
   `R[X; σ, δ]`.
3. **Amitsur's property and sharpness counterexample**:
   predicates `PaperLib.OreExtension.HasAmitsurProperty` and
   `PaperLib.OreExtension.HoldsSkewAmitsur` expressing
   `J(R[X; σ, δ]) = (J(R[X; σ, δ]) ∩ R)[X; σ, δ]` and nilness of the constant radical ideal, the
   unconditional semiprimitive benchmark, and a counterexample
   (`PaperLib.OreExtension.not_shinCharZeroOreJacobson_without_locallyTorsion`) showing that
   without local torsion on `σ` and local nilpotency on `δ`, the characteristic-zero
   coefficientwise radical decomposition fails.

## Main definitions

* `PaperLib.OreExtension.constantJacobsonIdeal`: the contraction `J(R[X; σ, δ]) ∩ R` as an ideal
  of `R`.
* `PaperLib.OreExtension.coeffIdeal`: the coefficient-generated two-sided ideal `I[X; σ, δ]` for a
  `(σ, δ)`-stable two-sided ideal `I` of `R`.
* `PaperLib.OreExtension.coeffConstantJacobsonIdeal`: the two-sided ideal
  `(J(R[X; σ, δ]) ∩ R)[X; σ, δ]` for a `q`-skew Ore extension over a field.
* `PaperLib.OreExtension.HasAmitsurProperty`, `PaperLib.OreExtension.HoldsSkewAmitsur`: Amitsur's
  property and the skew Amitsur property.

## Main results

* `PaperLib.OreExtension.constantJacobsonIdeal_mul_mem_right`,
  `PaperLib.OreExtension.constantJacobsonIdeal_le_jacobson`: `J(R[X; σ, δ]) ∩ R` is a two-sided
  ideal of `R` contained in `Ring.jacobson R`.
* `PaperLib.OreExtension.coeffIdeal_mul_mem_right`,
  `PaperLib.OreExtension.comap_CRingHom_coeffIdeal`: `I[X; σ, δ]` is a two-sided ideal of
  `R[X; σ, δ]` contracting back to `I`.
* `PaperLib.OreExtension.sigma_mem_constantJacobsonIdeal`,
  `PaperLib.OreExtension.delta_mem_constantJacobsonIdeal`: `(σ, δ)`-stability of
  `J(R[X; σ, δ]) ∩ R` for `q`-skew automorphisms over a field.
* `PaperLib.OreExtension.holdsSkewAmitsur_of_jacobson_eq_bot`: unconditional skew Amitsur
  property in the semiprimitive case `J(R[X; σ, δ]) = ⊥`.
* `PaperLib.OreExtension.not_shinCharZeroOreJacobson_without_locallyTorsion`: counterexample
  showing failure of the characteristic-zero coefficientwise radical decomposition when local
  torsion on `σ` and local nilpotency on `δ` are omitted.

## References

* K. R. Goodearl and R. B. Warfield, *An Introduction to Noncommutative Noetherian Rings*, 2nd ed.,
  London Math. Soc. Student Texts 61, Cambridge Univ. Press, 2004,
  `doi:10.1017/cbo9780511841699`, ISBN 0-521-54537-4.
* J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, Grad. Stud. Math. 30,
  Amer. Math. Soc., 2001, `doi:10.1090/gsm/030`.
* T. Y. Lam, *A First Course in Noncommutative Rings*, Grad. Texts in Math. 131, Springer, 2001,
  `doi:10.1007/978-1-4419-8616-0`.
* S. A. Amitsur, *Radicals of Polynomial Rings*, Canad. J. Math. 8 (1956), 355–361,
  `doi:10.4153/cjm-1956-040-9`.
* D. A. Jordan, *Noetherian Ore Extensions and Jacobson Rings*, J. London Math. Soc. s2-10 (1975),
  281–291, `doi:10.1112/jlms/s2-10.3.281`.
* K. R. Pearson and W. Stephenson, *A skew polynomial ring over a Jacobson ring need not be a
  Jacobson ring*, Comm. Algebra 5 (1977), 783–794, `doi:10.1080/00927877708822194`.
* S. S. Bedi and J. Ram, *Jacobson radical of skew polynomial rings and skew group rings*,
  Israel J. Math. 35 (1980), 327–338, `doi:10.1007/bf02760658`.
* M. Ferrero, K. Kishimoto, and K. Motose, *On Radicals of Skew Polynomial Rings of Derivation
  Type*, J. London Math. Soc. s2-28 (1983), 8–16, `doi:10.1112/jlms/s2-28.1.8`.
* Y.-T. Tsai, T.-Y. Wu, and C.-L. Chuang, *Jacobson Radicals of Ore Extensions of Derivation
  Type*, Comm. Algebra 35 (2007), 975–982, `doi:10.1080/00927870601117613`.

## Tags

Ore extension, skew polynomial ring, Jacobson radical, Amitsur property, q-skew derivation
-/

public section

noncomputable section

namespace PaperLib.OreExtension

open TauCeti (OreExtension SigmaDerivation)
open TauCeti.OreExtension

/-! ### 1. Constant-part ideal and coefficient-generated ideals -/

section ConstantAndCoeffIdeals

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]

/-- The constant-part ideal `J(R[X; σ, δ]) ∩ R` of an Ore extension `R[X; σ, δ]`, realized as
the contraction of `Ring.jacobson (OreExtension σ δ)` along `CRingHom`. -/
def constantJacobsonIdeal (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) : Ideal R :=
  Ideal.comap (CRingHom (σ := σ) (δ := δ)) (Ring.jacobson (OreExtension σ δ))

/-- Membership in `constantJacobsonIdeal σ δ` holds if and only if `C a` lies in
`Ring.jacobson (OreExtension σ δ)`. -/
@[simp, grind =]
theorem mem_constantJacobsonIdeal_iff {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} {a : R} :
    a ∈ constantJacobsonIdeal σ δ ↔ C (σ := σ) (δ := δ) a ∈ Ring.jacobson (OreExtension σ δ) := by
  simp [constantJacobsonIdeal]

/-- `constantJacobsonIdeal σ δ` is closed under right multiplication by elements of `R`, hence is a
two-sided ideal of `R`. -/
theorem constantJacobsonIdeal_mul_mem_right {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} {a : R}
    (ha : a ∈ constantJacobsonIdeal σ δ) (r : R) : a * r ∈ constantJacobsonIdeal σ δ := by
  rw [mem_constantJacobsonIdeal_iff, ← CRingHom_eq_C] at ha ⊢
  rw [map_mul]
  exact Ideal.mul_mem_right (CRingHom r) (Ring.jacobson (OreExtension σ δ)) ha

/-- The constant-part Jacobson ideal `J(R[X; σ, δ]) ∩ R` is always contained in `Ring.jacobson R`.
-/
theorem constantJacobsonIdeal_le_jacobson (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) :
    constantJacobsonIdeal σ δ ≤ Ring.jacobson R := by
  intro a ha
  have hright_inv : ∀ r : R, ∃ b : R, (1 + a * r) * b = 1 := by
    intro r
    have har : C (σ := σ) (δ := δ) (a * r) ∈ Ring.jacobson (OreExtension σ δ) :=
      (mem_constantJacobsonIdeal_iff).mp (constantJacobsonIdeal_mul_mem_right ha r)
    obtain ⟨u, hu_eq⟩ := by
      simpa [one_mul] using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp har 1
    refine ⟨coeff (↑(u⁻¹) : OreExtension σ δ) 0, ?_⟩
    have hmul : C (σ := σ) (δ := δ) (1 + a * r) * (↑(u⁻¹) : OreExtension σ δ) = 1 := by
      rw [map_add, C_one, C_mul, ← hu_eq, Units.mul_inv]
    have h0 := congrArg (fun p ↦ coeff p 0) hmul
    rw [coeff_C_mul, ← C_one, coeff_C] at h0
    simpa using h0
  have hunit_ar : ∀ r : R, ∃ u : R, (1 + a * r) * u = 1 ∧ u * (1 + a * r) = 1 := by
    intro r
    obtain ⟨b, hb⟩ := hright_inv r
    have hb_eq : b = 1 + a * (-(r * b)) := by
      have : b + a * (r * b) = 1 := by simpa [add_mul, one_mul, mul_assoc] using hb
      calc
        b = 1 - a * (r * b) := eq_sub_of_add_eq this
        _ = 1 + a * (-(r * b)) := by rw [mul_neg, sub_eq_add_neg]
    obtain ⟨c, hc⟩ := hright_inv (-(r * b))
    rw [← hb_eq] at hc
    have hce : c = 1 + a * r := by
      calc
        c = 1 * c := (one_mul c).symm
        _ = ((1 + a * r) * b) * c := by rw [hb]
        _ = (1 + a * r) * (b * c) := mul_assoc _ _ _
        _ = 1 + a * r := by rw [hc, mul_one]
    exact ⟨b, hb, hce ▸ hc⟩
  refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mpr fun r ↦ ?_
  obtain ⟨u, huR, huL⟩ := hunit_ar r
  exact ⟨⟨1 + a * r, u, huR, huL⟩, rfl⟩

private theorem coeff_X_mul_mem_of_stable {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}
    {I : Ideal R} (hIσ : ∀ a ∈ I, σ a ∈ I) (hIδ : ∀ a ∈ I, δ a ∈ I)
    {p : OreExtension σ δ} (hp : ∀ n : ℕ, coeff p n ∈ I) (j : ℕ) :
    coeff (X (σ := σ) (δ := δ) * p) j ∈ I := by
  cases j with
  | zero =>
    rw [coeff_X_mul_zero]
    exact hIδ _ (hp 0)
  | succ j =>
    rw [coeff_X_mul_succ]
    exact I.add_mem (hIσ _ (hp j)) (hIδ _ (hp (j + 1)))

private theorem coeff_monomial_mul_mem_of_stable {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}
    {I : Ideal R} (hIσ : ∀ a ∈ I, σ a ∈ I) (hIδ : ∀ a ∈ I, δ a ∈ I)
    (m : ℕ) (b : R) {p : OreExtension σ δ} (hp : ∀ n : ℕ, coeff p n ∈ I) (j : ℕ) :
    coeff (monomial (σ := σ) (δ := δ) m b * p) j ∈ I := by
  induction m generalizing p j with
  | zero =>
    rw [monomial_zero_left, coeff_C_mul]
    exact I.smul_mem b (hp j)
  | succ m ih =>
    rw [← C_mul_X_pow_eq_monomial, pow_succ, ← mul_assoc, mul_assoc (C b * X ^ m),
      C_mul_X_pow_eq_monomial]
    exact ih (coeff_X_mul_mem_of_stable hIσ hIδ hp) j

private theorem coeff_mul_X_mem {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}
    {I : Ideal R} {p : OreExtension σ δ} (hp : ∀ n : ℕ, coeff p n ∈ I) (j : ℕ) :
    coeff (p * X (σ := σ) (δ := δ)) j ∈ I := by
  induction p using induction_on generalizing j with
  | zero => simp
  | add m a p hsupp _ ih =>
    have hcoeff_m : a ∈ I := by
      have hm := hp m
      rw [coeff_add, coeff_monomial, coeff_def, Finsupp.notMem_support_iff.mp hsupp] at hm
      simpa using hm
    have hp' : ∀ n : ℕ, coeff p n ∈ I := fun n ↦ by
      by_cases hnm : n = m
      · subst hnm
        rw [coeff_def, Finsupp.notMem_support_iff.mp hsupp]
        exact I.zero_mem
      · have hn := hp n
        rw [coeff_add, coeff_monomial] at hn
        simpa [Ne.symm hnm] using hn
    rw [add_mul, coeff_add, ← C_mul_X_pow_eq_monomial, mul_assoc, ← pow_succ,
      C_mul_X_pow_eq_monomial, coeff_monomial]
    refine I.add_mem ?_ (ih hp' j)
    split_ifs
    · exact hcoeff_m
    · exact I.zero_mem

private theorem coeff_mul_monomial_mem {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}
    {I : Ideal R} (hIr : ∀ a ∈ I, ∀ r : R, a * r ∈ I)
    {p : OreExtension σ δ} (hp : ∀ n : ℕ, coeff p n ∈ I) (m : ℕ) (b : R) (j : ℕ) :
    coeff (p * monomial (σ := σ) (δ := δ) m b) j ∈ I := by
  induction m generalizing j with
  | zero =>
    rw [← sum_monomial_eq p, Finset.sum_mul, finsetSum_coeff]
    refine I.sum_mem fun n _ ↦ ?_
    rw [← C_mul_X_pow_eq_monomial (σ := σ) (δ := δ), mul_assoc, coeff_C_mul]
    exact hIr (coeff p n) (hp n) _
  | succ m ih =>
    have hstep :
        p * monomial (σ := σ) (δ := δ) (m + 1) b =
          (p * monomial (σ := σ) (δ := δ) m b) * X (σ := σ) (δ := δ) := by
      rw [← C_mul_X_pow_eq_monomial (σ := σ) (δ := δ),
        ← C_mul_X_pow_eq_monomial (σ := σ) (δ := δ), pow_succ, ← mul_assoc, ← mul_assoc,
        mul_assoc p]
    rw [hstep]
    exact coeff_mul_X_mem ih j

/-- Given a two-sided ideal `I` of `R` that is stable under `σ` and `δ`, `coeffIdeal σ δ I ...`
is the two-sided ideal `I[X; σ, δ]` of `OreExtension σ δ` consisting of Ore polynomials all of
whose left coefficients belong to `I`. -/
def coeffIdeal (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (I : Ideal R)
    (_hIr : ∀ a ∈ I, ∀ r : R, a * r ∈ I)
    (hIσ : ∀ a ∈ I, σ a ∈ I) (hIδ : ∀ a ∈ I, δ a ∈ I) : Ideal (OreExtension σ δ) where
  carrier := {p : OreExtension σ δ | ∀ n : ℕ, coeff p n ∈ I}
  zero_mem' _ := by
    rw [coeff_zero]
    exact I.zero_mem
  add_mem' hp hq n := by
    rw [coeff_add]
    exact I.add_mem (hp n) (hq n)
  smul_mem' r p hp n := by
    change coeff (r * p) n ∈ I
    rw [← sum_monomial_eq r, Finset.sum_mul, finsetSum_coeff]
    refine I.sum_mem fun m _ ↦ ?_
    exact coeff_monomial_mul_mem_of_stable hIσ hIδ m (coeff r m) hp n

/-- Membership in `coeffIdeal σ δ I ...` holds if and only if every left coefficient of `p` lies in
`I`. -/
theorem mem_coeffIdeal_iff {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} {I : Ideal R}
    {hIr : ∀ a ∈ I, ∀ r : R, a * r ∈ I} {hIσ : ∀ a ∈ I, σ a ∈ I} {hIδ : ∀ a ∈ I, δ a ∈ I}
    {p : OreExtension σ δ} :
    p ∈ coeffIdeal σ δ I hIr hIσ hIδ ↔ ∀ n : ℕ, coeff p n ∈ I :=
  Iff.rfl

/-- `coeffIdeal σ δ I ...` is closed under right multiplication in `OreExtension σ δ`, hence is a
two-sided ideal. -/
theorem coeffIdeal_mul_mem_right {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} {I : Ideal R}
    {hIr : ∀ a ∈ I, ∀ r : R, a * r ∈ I} {hIσ : ∀ a ∈ I, σ a ∈ I} {hIδ : ∀ a ∈ I, δ a ∈ I}
    {p : OreExtension σ δ} (hp : p ∈ coeffIdeal σ δ I hIr hIσ hIδ) (q : OreExtension σ δ) :
    p * q ∈ coeffIdeal σ δ I hIr hIσ hIδ := by
  intro j
  rw [← sum_monomial_eq q, Finset.mul_sum, finsetSum_coeff]
  refine I.sum_mem fun m _ ↦ ?_
  exact coeff_mul_monomial_mem hIr hp m (coeff q m) j

/-- Contracting `coeffIdeal σ δ I ...` along `CRingHom` recovers `I`. -/
@[simp]
theorem comap_CRingHom_coeffIdeal {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} {I : Ideal R}
    {hIr : ∀ a ∈ I, ∀ r : R, a * r ∈ I} {hIσ : ∀ a ∈ I, σ a ∈ I} {hIδ : ∀ a ∈ I, δ a ∈ I} :
    Ideal.comap (CRingHom (σ := σ) (δ := δ)) (coeffIdeal σ δ I hIr hIσ hIδ) = I := by
  ext a
  simp only [Ideal.mem_comap, CRingHom_eq_C, mem_coeffIdeal_iff, coeff_C]
  refine ⟨fun h ↦ by simpa using h 0, fun ha n ↦ ?_⟩
  split_ifs
  · exact ha
  · exact I.zero_mem

end ConstantAndCoeffIdeals

/-! ### 2. `(σ, δ)`-stability of `J(R[X; σ, δ]) ∩ R` for `q`-skew automorphisms -/

section QSkewStability

variable {k R : Type*} [Field k] [Ring R] [Algebra k R]

private noncomputable def scaleTwistAlgHom (σ : R ≃ₐ[k] R) (δ : SigmaDerivation σ.toAlgHom)
    {q : k} (hq : q ≠ 0) (hskew : ∀ a : R, δ (σ a) = q • σ (δ a)) :
    OreExtension σ.toAlgHom δ →ₐ[k] OreExtension σ.toAlgHom δ :=
  liftAlgHom (CAlgHom.comp σ.toAlgHom) (q⁻¹ • X) fun a ↦ by
    simp only [AlgHom.comp_apply, CAlgHom_eq_C]
    rw [smul_mul_assoc, X_mul_C, smul_add, mul_smul_comm]
    have h1 : (σ.toAlgHom : R → R) ((σ.toAlgHom : R → R) a) = σ (σ a) := rfl
    have h2 : δ ((σ.toAlgHom : R → R) a) = δ (σ a) := rfl
    rw [h1, h2, hskew a, map_smul, smul_smul, inv_mul_cancel₀ hq, one_smul]
    rfl

private noncomputable def invScaleTwistAlgHom (σ : R ≃ₐ[k] R) (δ : SigmaDerivation σ.toAlgHom)
    {q : k} (hskew : ∀ a : R, δ (σ a) = q • σ (δ a)) :
    OreExtension σ.toAlgHom δ →ₐ[k] OreExtension σ.toAlgHom δ :=
  liftAlgHom (CAlgHom.comp σ.symm.toAlgHom) (q • X) fun a ↦ by
    simp only [AlgHom.comp_apply, CAlgHom_eq_C]
    have hcomm : q • δ (σ.symm a) = σ.symm (δ a) := by
      apply σ.injective
      rw [map_smul, ← hskew (σ.symm a), AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    have h1 : (σ.toAlgHom : R → R) ((σ.symm.toAlgHom : R → R) a) = a := σ.apply_symm_apply a
    have h2 : δ ((σ.symm.toAlgHom : R → R) a) = δ (σ.symm a) := rfl
    have h3 : (σ.symm.toAlgHom : R → R) ((σ.toAlgHom : R → R) a) = a := σ.symm_apply_apply a
    have h4 : (σ.symm.toAlgHom : R → R) (δ a) = σ.symm (δ a) := rfl
    rw [smul_mul_assoc, X_mul_C, h1, h2, smul_add, mul_smul_comm, ← map_smul, hcomm, h3, h4]

private theorem scaleTwist_invScaleTwist (σ : R ≃ₐ[k] R) (δ : SigmaDerivation σ.toAlgHom)
    {q : k} (hq : q ≠ 0) (hskew : ∀ a : R, δ (σ a) = q • σ (δ a))
    (p : OreExtension σ.toAlgHom δ) :
    scaleTwistAlgHom σ δ hq hskew (invScaleTwistAlgHom σ δ hskew p) = p := by
  have hcomp :
      (scaleTwistAlgHom σ δ hq hskew).comp (invScaleTwistAlgHom σ δ hskew) =
        AlgHom.id k (OreExtension σ.toAlgHom δ) := by
    refine algHom_ext (fun a ↦ ?_) ?_
    · simp [scaleTwistAlgHom, invScaleTwistAlgHom]
    · simp [scaleTwistAlgHom, invScaleTwistAlgHom, smul_smul, mul_inv_cancel₀ hq]
  exact AlgHom.congr_fun hcomp p

/-- If `σ` is a `k`-algebra automorphism of `R` over a field `k` and `δ` is a `q`-skew
`σ`-derivation (`q ≠ 0`), then `constantJacobsonIdeal σ.toAlgHom δ` is `σ`-stable. -/
theorem sigma_mem_constantJacobsonIdeal {σ : R ≃ₐ[k] R} {δ : SigmaDerivation σ.toAlgHom}
    {q : k} (hq : q ≠ 0) (hskew : ∀ a : R, δ (σ a) = q • σ (δ a))
    {a : R} (ha : a ∈ constantJacobsonIdeal σ.toAlgHom δ) :
    σ a ∈ constantJacobsonIdeal σ.toAlgHom δ := by
  rw [mem_constantJacobsonIdeal_iff] at ha ⊢
  let φ := scaleTwistAlgHom σ δ hq hskew
  let ψ := invScaleTwistAlgHom σ δ hskew
  have hφC : φ (C a) = C (σ a) := by simp [φ, scaleTwistAlgHom]
  rw [← hφC]
  refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y ↦ ?_
  have hy_unit : IsUnit (1 + ψ y * C a) :=
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp ha (ψ y)
  have hmap := hy_unit.map φ.toRingHom
  have hsec : φ (ψ y) = y := scaleTwist_invScaleTwist σ δ hq hskew y
  have heq : φ.toRingHom (1 + ψ y * C a) = 1 + y * φ (C a) := by
    rw [map_add, map_one, map_mul]
    exact congrArg (fun z ↦ 1 + z * φ (C a)) hsec
  rwa [heq] at hmap

/-- If `σ` is a `k`-algebra automorphism of `R` over a field `k` and `δ` is a `q`-skew
`σ`-derivation (`q ≠ 0`), then `constantJacobsonIdeal σ.toAlgHom δ` is `δ`-stable. -/
theorem delta_mem_constantJacobsonIdeal {σ : R ≃ₐ[k] R} {δ : SigmaDerivation σ.toAlgHom}
    {q : k} (hq : q ≠ 0) (hskew : ∀ a : R, δ (σ a) = q • σ (δ a))
    {a : R} (ha : a ∈ constantJacobsonIdeal σ.toAlgHom δ) :
    δ a ∈ constantJacobsonIdeal σ.toAlgHom δ := by
  have hσa : C (σ a) ∈ Ring.jacobson (OreExtension σ.toAlgHom δ) :=
    (mem_constantJacobsonIdeal_iff).mp (sigma_mem_constantJacobsonIdeal hq hskew ha)
  rw [mem_constantJacobsonIdeal_iff] at ha ⊢
  have hrel : C (δ a) = X (σ := σ.toAlgHom) (δ := δ) * C a - C (σ a) * X := by
    rw [X_mul_C]
    exact (add_sub_cancel_left (C (σ a) * X) (C (δ a))).symm
  rw [hrel]
  exact Ideal.sub_mem _
    (Ideal.mul_mem_left _ X ha)
    (Ideal.mul_mem_right X _ hσa)

/-- The extended two-sided ideal `(J(R[X; σ, δ]) ∩ R)[X; σ, δ]` in `R[X; σ, δ]` for a `q`-skew
Ore extension over a field `k`. -/
def coeffConstantJacobsonIdeal (σ : R ≃ₐ[k] R) (δ : SigmaDerivation σ.toAlgHom)
    (q : k) (hq : q ≠ 0) (hskew : ∀ a : R, δ (σ a) = q • σ (δ a)) :
    Ideal (OreExtension σ.toAlgHom δ) :=
  coeffIdeal σ.toAlgHom δ (constantJacobsonIdeal σ.toAlgHom δ)
    (fun _ ha r ↦ constantJacobsonIdeal_mul_mem_right ha r)
    (fun _ ha ↦ sigma_mem_constantJacobsonIdeal hq hskew ha)
    (fun _ ha ↦ delta_mem_constantJacobsonIdeal hq hskew ha)

/-- Membership in `coeffConstantJacobsonIdeal` holds if and only if every left coefficient of `p`
lies in `constantJacobsonIdeal σ.toAlgHom δ`. -/
theorem mem_coeffConstantJacobsonIdeal_iff {σ : R ≃ₐ[k] R} {δ : SigmaDerivation σ.toAlgHom}
    {q : k} {hq : q ≠ 0} {hskew : ∀ a : R, δ (σ a) = q • σ (δ a)}
    {p : OreExtension σ.toAlgHom δ} :
    p ∈ coeffConstantJacobsonIdeal σ δ q hq hskew ↔
      ∀ n : ℕ, coeff p n ∈ constantJacobsonIdeal σ.toAlgHom δ :=
  Iff.rfl

end QSkewStability

/-! ### 3. Amitsur's property and skew Amitsur property -/

section SkewAmitsurProperties

variable {k R : Type*} [Field k] [Ring R] [Algebra k R]

/-- **Amitsur's property** for a `q`-skew Ore extension `R[X; σ, δ]`: the Jacobson radical equals
`(J(R[X; σ, δ]) ∩ R)[X; σ, δ]`. -/
def HasAmitsurProperty (σ : R ≃ₐ[k] R) (δ : SigmaDerivation σ.toAlgHom)
    (q : k) (hq : q ≠ 0) (hskew : ∀ a : R, δ (σ a) = q • σ (δ a)) : Prop :=
  Ring.jacobson (OreExtension σ.toAlgHom δ) = coeffConstantJacobsonIdeal σ δ q hq hskew

/-- Explicit formula for `HasAmitsurProperty`. -/
theorem hasAmitsurProperty_def (σ : R ≃ₐ[k] R) (δ : SigmaDerivation σ.toAlgHom)
    (q : k) (hq : q ≠ 0) (hskew : ∀ a : R, δ (σ a) = q • σ (δ a)) :
    HasAmitsurProperty σ δ q hq hskew =
      (Ring.jacobson (OreExtension σ.toAlgHom δ) = coeffConstantJacobsonIdeal σ δ q hq hskew) := by
  rfl

/-- Unfolding equivalence for `HasAmitsurProperty`. -/
@[simp, grind =]
theorem hasAmitsurProperty_iff {σ : R ≃ₐ[k] R} {δ : SigmaDerivation σ.toAlgHom}
    {q : k} {hq : q ≠ 0} {hskew : ∀ a : R, δ (σ a) = q • σ (δ a)} :
    HasAmitsurProperty σ δ q hq hskew ↔
      Ring.jacobson (OreExtension σ.toAlgHom δ) = coeffConstantJacobsonIdeal σ δ q hq hskew := by
  exact Iff.rfl

/-- A `q`-skew Ore extension `R[X; σ, δ]` satisfies the **skew Amitsur property** when Amitsur's
property holds and `J(R[X; σ, δ]) ∩ R` is a nil two-sided ideal of `R`. -/
def HoldsSkewAmitsur (σ : R ≃ₐ[k] R) (δ : SigmaDerivation σ.toAlgHom)
    (q : k) (hq : q ≠ 0) (hskew : ∀ a : R, δ (σ a) = q • σ (δ a)) : Prop :=
  HasAmitsurProperty σ δ q hq hskew ∧
    ∀ a ∈ constantJacobsonIdeal σ.toAlgHom δ, IsNilpotent a

/-- Explicit formula for `HoldsSkewAmitsur`. -/
theorem holdsSkewAmitsur_def (σ : R ≃ₐ[k] R) (δ : SigmaDerivation σ.toAlgHom)
    (q : k) (hq : q ≠ 0) (hskew : ∀ a : R, δ (σ a) = q • σ (δ a)) :
    HoldsSkewAmitsur σ δ q hq hskew =
      (HasAmitsurProperty σ δ q hq hskew ∧
        ∀ a ∈ constantJacobsonIdeal σ.toAlgHom δ, IsNilpotent a) := by
  rfl

/-- Unfolding equivalence for `HoldsSkewAmitsur`. -/
theorem holdsSkewAmitsur_iff {σ : R ≃ₐ[k] R} {δ : SigmaDerivation σ.toAlgHom}
    {q : k} {hq : q ≠ 0} {hskew : ∀ a : R, δ (σ a) = q • σ (δ a)} :
    HoldsSkewAmitsur σ δ q hq hskew ↔
      HasAmitsurProperty σ δ q hq hskew ∧
        ∀ a ∈ constantJacobsonIdeal σ.toAlgHom δ, IsNilpotent a := by
  exact Iff.rfl

/-- **Semiprimitive benchmark**: whenever `Ring.jacobson (OreExtension σ.toAlgHom δ) = ⊥`, the
skew Amitsur property `HoldsSkewAmitsur` holds unconditionally. -/
theorem holdsSkewAmitsur_of_jacobson_eq_bot {σ : R ≃ₐ[k] R} {δ : SigmaDerivation σ.toAlgHom}
    {q : k} (hq : q ≠ 0) (hskew : ∀ a : R, δ (σ a) = q • σ (δ a))
    (hbot : Ring.jacobson (OreExtension σ.toAlgHom δ) = ⊥) :
    HoldsSkewAmitsur σ δ q hq hskew := by
  have hconst : constantJacobsonIdeal σ.toAlgHom δ = ⊥ := by
    ext a
    simp only [mem_constantJacobsonIdeal_iff, hbot, Submodule.mem_bot]
    exact ⟨fun ha ↦ C_injective (ha.trans (map_zero C).symm),
      fun ha ↦ ha ▸ map_zero C⟩
  refine ⟨?_, ?_⟩
  · rw [hasAmitsurProperty_iff, hbot]
    ext p
    simp only [Submodule.mem_bot, mem_coeffConstantJacobsonIdeal_iff, hconst]
    exact ⟨fun hp n ↦ hp ▸ coeff_zero n, fun hp ↦ by ext n; rw [coeff_zero]; exact hp n⟩
  · intro a ha
    rw [hconst, Submodule.mem_bot] at ha
    subst ha
    exact IsNilpotent.zero

end SkewAmitsurProperties

/-! ### 4. Sharpness counterexample without local torsion and local nilpotency -/

section SharpnessCounterexample

private def bilateralShift : (ℤ → ℚ) ≃ₐ[ℚ] (ℤ → ℚ) where
  toFun a n := a (n - 1)
  invFun a n := a (n + 1)
  left_inv a := funext fun n ↦ by simp
  right_inv a := funext fun n ↦ by simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def bilateralShiftDeriv : SigmaDerivation bilateralShift.toAlgHom where
  toFun a := a - bilateralShift a
  map_add' a b := by ext n; simp [bilateralShift]; ring
  map_smul' c a := by ext n; simp [bilateralShift, mul_sub]
  leibniz' a b := by ext n; simp [bilateralShift]; ring
  map_one' := by ext n; simp [bilateralShift]

private theorem bilateralShiftDeriv_skew (a : ℤ → ℚ) :
    bilateralShiftDeriv (bilateralShift a) =
      (1 : ℚ) • bilateralShift (bilateralShiftDeriv a) := by
  ext n
  rw [one_smul]
  rfl

private def deltaZero : ℤ → ℚ := fun n ↦ if n = 0 then 1 else 0

private theorem coeff_mul_eq_zero_of_lt
    (f g : TauCeti.OreExtension bilateralShift.toAlgHom bilateralShiftDeriv)
    (hg : ∀ k : ℕ, ∀ n : ℤ, n < 0 → coeff g k n = 0)
    (k : ℕ) (n : ℤ) (hn : n < 0) :
    coeff (f * g) k n = 0 := by
  induction f using TauCeti.OreExtension.induction_on_mul generalizing g k n with
  | C r =>
    rw [TauCeti.OreExtension.coeff_C_mul, Pi.mul_apply, hg k n hn, mul_zero]
  | X =>
    have hn1 : n - 1 < 0 := by omega
    cases k with
    | zero =>
      rw [TauCeti.OreExtension.coeff_X_mul_zero]
      change g.coeff 0 n - g.coeff 0 (n - 1) = 0
      rw [hg 0 n hn, hg 0 (n - 1) hn1, sub_self]
    | succ m =>
      rw [TauCeti.OreExtension.coeff_X_mul_succ, Pi.add_apply]
      change g.coeff m (n - 1) + (g.coeff (m + 1) n - g.coeff (m + 1) (n - 1)) = 0
      rw [hg m (n - 1) hn1, hg (m + 1) n hn, hg (m + 1) (n - 1) hn1, sub_self, add_zero]
  | add a b iha ihb =>
    rw [add_mul, TauCeti.OreExtension.coeff_add, Pi.add_apply,
      iha g hg k n hn, ihb g hg k n hn, add_zero]
  | mul a b iha ihb =>
    rw [mul_assoc]
    exact iha (b * g) (fun k' n' hn' ↦ ihb g hg k' n' hn') k n hn

private theorem coeff_mul_C_deltaZero_eq_zero_of_lt
    (f : TauCeti.OreExtension bilateralShift.toAlgHom bilateralShiftDeriv)
    (k : ℕ) (n : ℤ) (hn : n < 0) :
    coeff (f * C (σ := bilateralShift.toAlgHom) (δ := bilateralShiftDeriv) deltaZero) k n =
      0 := by
  refine coeff_mul_eq_zero_of_lt f _ (fun k' n' hn' ↦ ?_) k n hn
  rw [TauCeti.OreExtension.coeff_C]
  split_ifs
  · simp [deltaZero, ne_of_lt hn']
  · rfl

private theorem coeff_X_sub_one_mul_C_deltaZero_zero
    (f : TauCeti.OreExtension bilateralShift.toAlgHom bilateralShiftDeriv) (k : ℕ) :
    (coeff ((X - 1) * (f * C (σ := bilateralShift.toAlgHom) (δ := bilateralShiftDeriv) deltaZero))
      k : ℤ → ℚ) 0 = 0 := by
  let Ce₀ : TauCeti.OreExtension bilateralShift.toAlgHom bilateralShiftDeriv := C deltaZero
  have hneg := coeff_mul_C_deltaZero_eq_zero_of_lt f
  change (coeff ((X - 1) * (f * Ce₀)) k : ℤ → ℚ) 0 = 0
  rw [sub_mul, one_mul, TauCeti.OreExtension.coeff_sub, Pi.sub_apply]
  cases k with
  | zero =>
    rw [TauCeti.OreExtension.coeff_X_mul_zero]
    change coeff (f * Ce₀) 0 0 - coeff (f * Ce₀) 0 (-1) - coeff (f * Ce₀) 0 0 = 0
    rw [hneg 0 (-1) (by omega), sub_zero, sub_self]
  | succ m =>
    rw [TauCeti.OreExtension.coeff_X_mul_succ, Pi.add_apply]
    change coeff (f * Ce₀) m (-1) +
        (coeff (f * Ce₀) (m + 1) 0 - coeff (f * Ce₀) (m + 1) (-1)) -
      coeff (f * Ce₀) (m + 1) 0 = 0
    rw [hneg m (-1) (by omega), hneg (m + 1) (-1) (by omega), zero_add, sub_zero, sub_self]

private theorem C_deltaZero_mul_X_sub_one_mem_jacobson :
    C (σ := bilateralShift.toAlgHom) (δ := bilateralShiftDeriv) deltaZero * (X - 1) ∈
      Ring.jacobson (TauCeti.OreExtension bilateralShift.toAlgHom bilateralShiftDeriv) := by
  refine TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun f ↦ ⟨2, ?_⟩
  have hkill :
      C (σ := bilateralShift.toAlgHom) (δ := bilateralShiftDeriv) deltaZero *
        ((X - 1) * (f * C deltaZero)) = 0 := by
    ext k n
    rw [TauCeti.OreExtension.coeff_C_mul, TauCeti.OreExtension.coeff_zero, Pi.mul_apply,
      Pi.zero_apply]
    by_cases hn : n = 0
    · subst hn
      rw [coeff_X_sub_one_mul_C_deltaZero_zero f k, mul_zero]
    · simp [deltaZero, hn]
  calc
    (f * (C deltaZero * (X - 1))) ^ 2
      = f * (C deltaZero * ((X - 1) * (f * C deltaZero))) * (X - 1) := by
        rw [pow_two]; noncomm_ring
    _ = 0 := by rw [hkill, mul_zero, zero_mul]

/-- **Sharpness counterexample**: dropping both the locally torsion hypothesis on `σ` and the
locally nilpotent hypothesis on `δ` refutes Shin's characteristic-zero Ore Jacobson decomposition.
On `R = ℤ → ℚ` with bilateral shift `σ(a)(n) = a(n - 1)` and `1`-skew inner `σ`-derivation
`δ(a) = a - σ(a)`, the element `p = C(e₀) * (X - 1)` belongs to `J(R[X; σ, δ])` whereas
`coeff p 0 = -e₀ ∉ J(R)`. -/
theorem not_shinCharZeroOreJacobson_without_locallyTorsion :
    ¬ (∀ {k : Type} {R : Type} [Field k] [CharZero k] [Ring R] [Algebra k R]
        (σ : R ≃ₐ[k] R) (δ : SigmaDerivation σ.toAlgHom) (q : k),
        q ≠ 0 → (∀ a : R, δ (σ a) = q • σ (δ a)) →
          let I : Set R :=
            {a : R | C (σ := σ.toAlgHom) (δ := δ) a * X ∈
              Ring.jacobson (TauCeti.OreExtension σ.toAlgHom δ)}
          ∀ p : TauCeti.OreExtension σ.toAlgHom δ,
            p ∈ Ring.jacobson (TauCeti.OreExtension σ.toAlgHom δ) ↔
              (coeff p 0 ∈ I ∧ coeff p 0 ∈ Ring.jacobson R) ∧ ∀ n ≥ 1, coeff p n ∈ I) := by
  intro hAll
  let p : TauCeti.OreExtension bilateralShift.toAlgHom bilateralShiftDeriv :=
    C (σ := bilateralShift.toAlgHom) (δ := bilateralShiftDeriv) deltaZero * (X - 1)
  have h0_mem : coeff p 0 ∈ Ring.jacobson (ℤ → ℚ) :=
    ((hAll bilateralShift bilateralShiftDeriv (1 : ℚ) one_ne_zero
      bilateralShiftDeriv_skew p).mp C_deltaZero_mul_X_sub_one_mem_jacobson).1.2
  have hcoeff0 : coeff p 0 = -deltaZero := by
    have hp_eq : p = C deltaZero * X - C deltaZero := by simp [p, mul_sub]
    rw [hp_eq, TauCeti.OreExtension.coeff_sub, TauCeti.OreExtension.coeff_C_mul,
      TauCeti.OreExtension.coeff_X, TauCeti.OreExtension.coeff_C]
    simp
  rw [hcoeff0] at h0_mem
  obtain ⟨u, hu_eq⟩ := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp h0_mem deltaZero
  have hval := congrArg (fun g : ℤ → ℚ ↦ g 0) u.mul_inv
  have h1 : (1 + deltaZero * (-deltaZero)) 0 = 0 := by simp [deltaZero]
  rw [Pi.mul_apply, hu_eq, h1, zero_mul] at hval
  exact zero_ne_one hval

end SharpnessCounterexample

end PaperLib.OreExtension
