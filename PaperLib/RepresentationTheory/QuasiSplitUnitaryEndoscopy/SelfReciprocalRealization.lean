module

public import PaperLib.RepresentationTheory.QuasiSplitUnitaryEndoscopy.HyperbolicHermitian
public import Mathlib.FieldTheory.Fixed
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Trace.Defs

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Trace.Basic
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension

/-!
# Realization of Separable $\sigma$-Self-Reciprocal Polynomials in $U_{E/F}(n)$

This module proves that every separable $\sigma$-self-reciprocal polynomial $P \in E[X]$ of
degree $n$ over a separable quadratic field extension $E / F$ (in all characteristics, including
characteristic $2$) is the characteristic polynomial of an element of the quasi-split unitary
group $U_{E/F}(n)(F)$, under standard Lean axioms.

## Main declarations

* **$\sigma$-dual polynomials and factorization**:
  `UnitaryEndoscopy.sigmaDualPoly`, `UnitaryEndoscopy.sigmaDualPoly_monic`,
  `UnitaryEndoscopy.sigmaDualPoly_natDegree`, `UnitaryEndoscopy.sigmaDualPoly_irreducible`,
  `UnitaryEndoscopy.sigmaDualPoly_dvd`,
  `UnitaryEndoscopy.IsSigmaSelfReciprocal.of_mul_left`,
  `UnitaryEndoscopy.isSigmaSelfReciprocal_mul_sigmaDualPoly`,
  `UnitaryEndoscopy.isSigmaSelfReciprocal_of_sigmaDualPoly_eq`,
  `UnitaryEndoscopy.sigmaDualPoly_eq_of_isSigmaSelfReciprocal`,
  `UnitaryEndoscopy.sigmaDualPoly_eq_iff_isSigmaSelfReciprocal`.
* **Euler trace identity for primitive elements**:
  `UnitaryEndoscopy.euler_trace_inv_derivative`.
* **Hyperbolic and normal-form realization**:
  `UnitaryEndoscopy.realize_conjugate_pair_unitary`,
  `UnitaryEndoscopy.realize_self_dual_unitary`,
  `UnitaryEndoscopy.exists_unitary_charpoly_eq_normalForm`.
-/

public section

open Matrix Polynomial
open scoped BigOperators

namespace UnitaryEndoscopy

/-! ### 1. $\sigma$-Dual Polynomials and Self-Reciprocal Factorization -/

section SigmaDual

private lemma reverse_C_mul_eq {E : Type*} [Field E] (c : E) (Q : E[X]) :
    (C c * Q).reverse = C c * Q.reverse := by
  rw [Polynomial.reverse_mul_of_domain, Polynomial.reverse_C]

private lemma natDegree_reverse_eq_of_coeff_zero_ne_zero {E : Type*} [Field E] {Q : E[X]}
    (hQ0 : Q.coeff 0 ≠ 0) : Q.reverse.natDegree = Q.natDegree := by
  apply le_antisymm
  · exact (Polynomial.natDegree_reflect_le (p := Q) (N := Q.natDegree)).trans (by simp)
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [Polynomial.reverse, Polynomial.coeff_reflect_self]
    exact hQ0

private lemma reverse_reverse_eq_of_coeff_zero_ne_zero {E : Type*} [Field E] {Q : E[X]}
    (hQ0 : Q.coeff 0 ≠ 0) : Q.reverse.reverse = Q := by
  have hdeg : Q.reverse.natDegree = Q.natDegree :=
    natDegree_reverse_eq_of_coeff_zero_ne_zero hQ0
  ext k
  rw [Polynomial.coeff_reverse, hdeg]
  by_cases hk : k ≤ Q.natDegree
  · rw [Polynomial.revAt_le hk, Polynomial.coeff_reverse,
      Polynomial.revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hk]
  · have hgt : Q.natDegree < k := Nat.lt_of_not_ge hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    have hrev_eq : Polynomial.revAt Q.natDegree k = k := by
      change (if k ≤ Q.natDegree then Q.natDegree - k else k) = k
      simp [hk]
    rw [hrev_eq]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hgt)

/-- The $\sigma$-dual reciprocal polynomial
$Q^*(X) \coloneqq \sigma(Q(0))^{-1} (\sigma(Q))^{\mathrm{rev}}(X)$ of $Q \in E[X]$. -/
@[expose] noncomputable def sigmaDualPoly {E : Type*} [Field E] (σ : E →+* E) (Q : E[X]) :
    E[X] :=
  C ((σ (Q.coeff 0))⁻¹) * (Q.map σ).reverse

theorem sigmaDualPoly_def {E : Type*} [Field E] (σ : E →+* E) (Q : E[X]) :
    sigmaDualPoly σ Q = C ((σ (Q.coeff 0))⁻¹) * (Q.map σ).reverse := rfl

/-- If `Q.coeff 0 ≠ 0`, then `sigmaDualPoly σ Q` is monic. -/
theorem sigmaDualPoly_monic {E : Type*} [Field E] (σ : E →+* E) {Q : E[X]}
    (hQ0 : Q.coeff 0 ≠ 0) : (sigmaDualPoly σ Q).Monic := by
  have hrev_lc : (Q.map σ).reverse.leadingCoeff = σ (Q.coeff 0) := by
    rw [Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff]
    have hc0 : (Q.map σ).coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_map]; exact (map_ne_zero σ).mpr hQ0
    have htz : (Q.map σ).natTrailingDegree = 0 :=
      Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc0)
    rw [htz, Polynomial.coeff_map]
  rw [sigmaDualPoly_def, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    hrev_lc, inv_mul_cancel₀ ((map_ne_zero σ).mpr hQ0)]

/-- If `Q.coeff 0 ≠ 0`, then `(sigmaDualPoly σ Q).natDegree = Q.natDegree`. -/
@[simp, grind =]
theorem sigmaDualPoly_natDegree {E : Type*} [Field E] (σ : E →+* E) {Q : E[X]}
    (hQ0 : Q.coeff 0 ≠ 0) : (sigmaDualPoly σ Q).natDegree = Q.natDegree := by
  have hc0 : (Q.map σ).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_map]; exact (map_ne_zero σ).mpr hQ0
  have hc_ne : (σ (Q.coeff 0))⁻¹ ≠ 0 := inv_ne_zero ((map_ne_zero σ).mpr hQ0)
  rw [sigmaDualPoly_def, Polynomial.natDegree_C_mul hc_ne,
    natDegree_reverse_eq_of_coeff_zero_ne_zero hc0, Polynomial.natDegree_map]

/-- If `Q` is monic, then `(sigmaDualPoly σ Q).coeff 0 = (σ (Q.coeff 0))⁻¹`. -/
theorem sigmaDualPoly_coeff_zero {E : Type*} [Field E] (σ : E →+* E) {Q : E[X]}
    (hQm : Q.Monic) : (sigmaDualPoly σ Q).coeff 0 = (σ (Q.coeff 0))⁻¹ := by
  rw [sigmaDualPoly_def, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero,
    Polynomial.coeff_zero_reverse, (hQm.map σ).leadingCoeff, mul_one]

/-- When $\sigma^2 = \mathrm{id}$, `sigmaDualPoly σ` is an involution on monic polynomials with
nonzero constant term. -/
theorem sigmaDualPoly_sigmaDualPoly {E : Type*} [Field E] {σ : E →+* E}
    (hσ : Function.Involutive σ) {Q : E[X]} (hQm : Q.Monic) (hQ0 : Q.coeff 0 ≠ 0) :
    sigmaDualPoly σ (sigmaDualPoly σ Q) = Q := by
  have hcomp : σ.comp σ = RingHom.id E := RingHom.ext hσ
  have hQs_unit : IsUnit (Q.map σ).leadingCoeff := by
    rw [(hQm.map σ).leadingCoeff]; exact isUnit_one
  have hmap_rev : ((sigmaDualPoly σ Q).map σ).reverse = C (Q.coeff 0)⁻¹ * Q := by
    rw [sigmaDualPoly_def, Polynomial.map_mul, Polynomial.map_C, map_inv₀ σ, hσ,
      Polynomial.reverse_mul_of_domain, Polynomial.reverse_C,
      ← Polynomial.reverse_map_of_isUnit_leadingCoeff hQs_unit σ,
      Polynomial.map_map, hcomp, Polynomial.map_id,
      reverse_reverse_eq_of_coeff_zero_ne_zero hQ0]
  rw [sigmaDualPoly_def, sigmaDualPoly_coeff_zero σ hQm, hmap_rev, map_inv₀ σ, hσ, inv_inv,
    ← mul_assoc, ← C_mul, mul_inv_cancel₀ hQ0, C_1, one_mul]

/-- If `Q` is monic irreducible with `Q.coeff 0 ≠ 0`, then `sigmaDualPoly σ Q` is irreducible. -/
theorem sigmaDualPoly_irreducible {E : Type*} [Field E] {σ : E →+* E}
    (hσ : Function.Involutive σ) {Q : E[X]} (hQm : Q.Monic) (hQirr : Irreducible Q)
    (hQ0 : Q.coeff 0 ≠ 0) : Irreducible (sigmaDualPoly σ Q) := by
  have hS_mon : (sigmaDualPoly σ Q).Monic := sigmaDualPoly_monic σ hQ0
  refine ⟨fun hu ↦ hQirr.not_isUnit ?_, fun a b hab ↦ ?_⟩
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [sigmaDualPoly_natDegree σ hQ0] at hdeg
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
      rw [Polynomial.degree_eq_natDegree hQirr.ne_zero, hdeg]; rfl)
  · have ha0 : a ≠ 0 := fun h ↦ hS_mon.ne_zero (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h ↦ hS_mon.ne_zero (by rw [hab, h, mul_zero])
    have hS0 : (sigmaDualPoly σ Q).coeff 0 ≠ 0 := by
      rw [sigmaDualPoly_coeff_zero σ hQm]; exact inv_ne_zero ((map_ne_zero σ).mpr hQ0)
    have ha_c0 : a.coeff 0 ≠ 0 := fun h ↦ hS0 (by rw [hab, Polynomial.mul_coeff_zero, h, zero_mul])
    have hb_c0 : b.coeff 0 ≠ 0 := fun h ↦ hS0 (by rw [hab, Polynomial.mul_coeff_zero, h, mul_zero])
    have hQ_fac : Q = (C (Q.coeff 0) * (a.map σ).reverse) * (b.map σ).reverse := by
      have hss := (sigmaDualPoly_sigmaDualPoly hσ hQm hQ0).symm
      rw [sigmaDualPoly_def, sigmaDualPoly_coeff_zero σ hQm, map_inv₀ σ, hσ, inv_inv, hab,
        Polynomial.map_mul, Polynomial.reverse_mul_of_domain, ← mul_assoc] at hss
      exact hss
    rcases hQirr.isUnit_or_isUnit hQ_fac with h1 | h2
    · left
      have hd1 : (C (Q.coeff 0) * (a.map σ).reverse).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit h1
      rw [Polynomial.natDegree_C_mul hQ0, natDegree_reverse_eq_of_coeff_zero_ne_zero
          (by rw [Polynomial.coeff_map]; exact (map_ne_zero σ).mpr ha_c0),
        Polynomial.natDegree_map] at hd1
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree ha0, hd1]; rfl)
    · right
      have hd2 : (b.map σ).reverse.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit h2
      rw [natDegree_reverse_eq_of_coeff_zero_ne_zero
          (by rw [Polynomial.coeff_map]; exact (map_ne_zero σ).mpr hb_c0),
        Polynomial.natDegree_map] at hd2
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree hb0, hd2]; rfl)

/-- If `P` is $\sigma$-self-reciprocal and `Q ∣ P`, then `sigmaDualPoly σ Q ∣ P`. -/
theorem sigmaDualPoly_dvd {E : Type*} [Field E] {σ : E →+* E} (hσ : Function.Involutive σ)
    {n : ℕ} {P Q : E[X]} (hP : IsSigmaSelfReciprocal σ n P) (hdvd : Q ∣ P) :
    sigmaDualPoly σ Q ∣ P := by
  have hQ0 : Q.coeff 0 ≠ 0 := by
    intro h0
    rcases hdvd with ⟨R, rfl⟩
    exact hP.2.2.1 (by simp [Polynomial.mul_coeff_zero, h0])
  have hcomp : σ.comp σ = RingHom.id E := RingHom.ext hσ
  have hP_unit : IsUnit P.leadingCoeff := by rw [hP.1.leadingCoeff]; exact isUnit_one
  have hP_rev : (P.map σ).reverse = C (σ (P.coeff 0)) * P := by
    have hm := congrArg (Polynomial.map σ) hP.2.2.2
    rw [← Polynomial.reverse_map_of_isUnit_leadingCoeff hP_unit σ,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, hcomp, Polynomial.map_id] at hm
    exact hm
  rcases hdvd with ⟨R, hPR⟩
  have hrev_dvd : (Q.map σ).reverse ∣ (P.map σ).reverse := by
    rw [hPR, Polynomial.map_mul, Polynomial.reverse_mul_of_domain]
    exact dvd_mul_right _ _
  rw [hP_rev] at hrev_dvd
  rcases hrev_dvd with ⟨T, hT⟩
  have hP_fac : P = (Q.map σ).reverse * (C ((σ (P.coeff 0))⁻¹) * T) := by
    calc P = C ((σ (P.coeff 0))⁻¹) * (C (σ (P.coeff 0)) * P) := by
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ ((map_ne_zero σ).mpr hP.2.2.1), C_1, one_mul]
      _ = C ((σ (P.coeff 0))⁻¹) * ((Q.map σ).reverse * T) := by rw [hT]
      _ = (Q.map σ).reverse * (C ((σ (P.coeff 0))⁻¹) * T) := by ring
  refine ⟨C (σ (Q.coeff 0)) * (C ((σ (P.coeff 0))⁻¹) * T), ?_⟩
  rw [sigmaDualPoly_def]
  calc P = (Q.map σ).reverse * (C ((σ (P.coeff 0))⁻¹) * T) := hP_fac
    _ = (C ((σ (Q.coeff 0))⁻¹) * (Q.map σ).reverse) *
          (C (σ (Q.coeff 0)) * (C ((σ (P.coeff 0))⁻¹) * T)) := by
        calc (Q.map σ).reverse * (C ((σ (P.coeff 0))⁻¹) * T)
            = (C ((σ (Q.coeff 0))⁻¹) * C (σ (Q.coeff 0))) *
                ((Q.map σ).reverse * (C ((σ (P.coeff 0))⁻¹) * T)) := by
              rw [← C_mul, inv_mul_cancel₀ ((map_ne_zero σ).mpr hQ0), C_1, one_mul]
          _ = _ := by ring

/-- Cofactor closure: if `Q * R` and `Q` are $\sigma$-self-reciprocal, then `R` is
$\sigma$-self-reciprocal. -/
theorem IsSigmaSelfReciprocal.of_mul_left {E : Type*} [Field E] {σ : E →+* E}
    {n d : ℕ} {Q R : E[X]} (hQR : IsSigmaSelfReciprocal σ n (Q * R))
    (hQ : IsSigmaSelfReciprocal σ d Q) :
    IsSigmaSelfReciprocal σ (n - d) R := by
  have hR_mon : R.Monic := hQ.1.of_mul_monic_left hQR.1
  have hR0 : R.coeff 0 ≠ 0 := fun h0 ↦
    hQR.2.2.1 (by rw [Polynomial.mul_coeff_zero, h0, mul_zero])
  have hdeg : R.natDegree = n - d := by
    have hadd := Polynomial.natDegree_mul hQ.1.ne_zero hR_mon.ne_zero
    rw [hQR.2.1, hQ.2.1] at hadd
    omega
  refine ⟨hR_mon, hdeg, hR0, ?_⟩
  have hrev := hQR.2.2.2
  rw [Polynomial.reverse_mul_of_domain, hQ.2.2.2, Polynomial.map_mul,
    Polynomial.mul_coeff_zero, map_mul] at hrev
  have hfac : C (Q.coeff 0) * Q.map σ ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hQ.2.2.1) (Polynomial.map_ne_zero hQ.1.ne_zero)
  have hrev' : (C (Q.coeff 0) * Q.map σ) * R.reverse =
      (C (Q.coeff 0) * Q.map σ) * (C (R.coeff 0) * R.map σ) := by
    calc (C (Q.coeff 0) * Q.map σ) * R.reverse =
          (C (Q.coeff 0) * Q.map σ * R.reverse) := by rfl
      _ = C (Q.coeff 0) * C (R.coeff 0) * (Q.map σ * R.map σ) := hrev
      _ = (C (Q.coeff 0) * Q.map σ) * (C (R.coeff 0) * R.map σ) := by ring
  exact mul_left_cancel₀ hfac hrev'

/-- Every conjugate-reciprocal product `Q * sigmaDualPoly σ Q` is $\sigma$-self-reciprocal when
$\sigma^2 = \mathrm{id}$. -/
theorem isSigmaSelfReciprocal_mul_sigmaDualPoly {E : Type*} [Field E] {σ : E →+* E}
    (hσ : Function.Involutive σ) {Q : E[X]} (hQm : Q.Monic) (hQ0 : Q.coeff 0 ≠ 0) :
    IsSigmaSelfReciprocal σ (2 * Q.natDegree) (Q * sigmaDualPoly σ Q) := by
  have hS_mon : (sigmaDualPoly σ Q).Monic := sigmaDualPoly_monic σ hQ0
  have hS_deg : (sigmaDualPoly σ Q).natDegree = Q.natDegree := sigmaDualPoly_natDegree σ hQ0
  have hS0 : (sigmaDualPoly σ Q).coeff 0 ≠ 0 := by
    rw [sigmaDualPoly_coeff_zero σ hQm]; exact inv_ne_zero ((map_ne_zero σ).mpr hQ0)
  have hcomp : σ.comp σ = RingHom.id E := RingHom.ext hσ
  have hQs_unit : IsUnit (Q.map σ).leadingCoeff := by
    rw [(hQm.map σ).leadingCoeff]; exact isUnit_one
  refine ⟨hQm.mul hS_mon, ?_, ?_, ?_⟩
  · rw [Polynomial.natDegree_mul hQm.ne_zero hS_mon.ne_zero, hS_deg]; omega
  · rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero hQ0 hS0
  · have hQ_rev : Q.reverse = C (Q.coeff 0) * (sigmaDualPoly σ Q).map σ := by
      rw [sigmaDualPoly_def, Polynomial.map_mul, Polynomial.map_C, map_inv₀ σ, hσ,
        ← Polynomial.reverse_map_of_isUnit_leadingCoeff hQs_unit σ,
        Polynomial.map_map, hcomp, Polynomial.map_id,
        ← mul_assoc, ← C_mul, mul_inv_cancel₀ hQ0, C_1, one_mul]
    have hS_rev : (sigmaDualPoly σ Q).reverse =
        C ((sigmaDualPoly σ Q).coeff 0) * Q.map σ := by
      rw [sigmaDualPoly_coeff_zero σ hQm, sigmaDualPoly_def, reverse_C_mul_eq,
        reverse_reverse_eq_of_coeff_zero_ne_zero
          (by rw [Polynomial.coeff_map]; exact (map_ne_zero σ).mpr hQ0)]
    rw [Polynomial.reverse_mul_of_domain, hQ_rev, hS_rev, Polynomial.map_mul,
      Polynomial.mul_coeff_zero, map_mul]
    ring

/-- If `sigmaDualPoly σ Q = Q`, then `Q` is $\sigma$-self-reciprocal. -/
theorem isSigmaSelfReciprocal_of_sigmaDualPoly_eq {E : Type*} [Field E] (σ : E →+* E)
    {Q : E[X]} (hQm : Q.Monic) (hQ0 : Q.coeff 0 ≠ 0) (heq : sigmaDualPoly σ Q = Q) :
    IsSigmaSelfReciprocal σ Q.natDegree Q := by
  refine ⟨hQm, rfl, hQ0, ?_⟩
  have hc0 : (σ (Q.coeff 0))⁻¹ = Q.coeff 0 := by
    have h0 := congrArg (fun p : E[X] ↦ p.coeff 0) heq
    rw [sigmaDualPoly_coeff_zero σ hQm] at h0
    exact h0
  have hrev := congrArg Polynomial.reverse heq
  rw [sigmaDualPoly_def, reverse_C_mul_eq,
    reverse_reverse_eq_of_coeff_zero_ne_zero
      (by rw [Polynomial.coeff_map]; exact (map_ne_zero σ).mpr hQ0), hc0] at hrev
  exact hrev.symm

/-- If `Q` is $\sigma$-self-reciprocal with $\sigma^2 = \mathrm{id}$, then
`sigmaDualPoly σ Q = Q`. -/
theorem sigmaDualPoly_eq_of_isSigmaSelfReciprocal {E : Type*} [Field E] {σ : E →+* E}
    (hσ : Function.Involutive σ) {n : ℕ} {Q : E[X]} (hQ : IsSigmaSelfReciprocal σ n Q) :
    sigmaDualPoly σ Q = Q := by
  have hcomp : σ.comp σ = RingHom.id E := RingHom.ext hσ
  have hQu : IsUnit Q.leadingCoeff := by rw [hQ.1.leadingCoeff]; exact isUnit_one
  have hm := congrArg (Polynomial.map σ) hQ.2.2.2
  rw [← Polynomial.reverse_map_of_isUnit_leadingCoeff hQu σ, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_map, hcomp, Polynomial.map_id] at hm
  rw [sigmaDualPoly_def, hm, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ ((map_ne_zero σ).mpr hQ.2.2.1), C_1, one_mul]

/-- Characterization of $\sigma$-self-reciprocity via `sigmaDualPoly σ Q = Q`. -/
theorem sigmaDualPoly_eq_iff_isSigmaSelfReciprocal {E : Type*} [Field E] {σ : E →+* E}
    (hσ : Function.Involutive σ) {Q : E[X]} (hQm : Q.Monic) (hQ0 : Q.coeff 0 ≠ 0) :
    sigmaDualPoly σ Q = Q ↔ IsSigmaSelfReciprocal σ Q.natDegree Q :=
  ⟨isSigmaSelfReciprocal_of_sigmaDualPoly_eq σ hQm hQ0,
    sigmaDualPoly_eq_of_isSigmaSelfReciprocal hσ⟩

end SigmaDual

/-! ### 2. Euler Trace Identity for Primitive Elements -/

section EulerTrace

/-- **Euler trace identity** (valid in all characteristics): if $K_0 = F(\alpha)$ is a finite
separable field extension of degree $d = \deg(\mathrm{minpoly}_F(\alpha))$ with $f =
\mathrm{minpoly}_F(\alpha)$, then for every $0 \le r < d$,
$\mathrm{Tr}_{K_0 / F}\bigl(\alpha^r / f'(\alpha)\bigr) = \delta_{r, d - 1}$. -/
theorem euler_trace_inv_derivative {F K₀ : Type*} [Field F] [Field K₀] [Algebra F K₀]
    [FiniteDimensional F K₀] [Algebra.IsSeparable F K₀] (α : K₀)
    (hgen : IntermediateField.adjoin F ({α} : Set K₀) = ⊤) :
    let f : F[X] := minpoly F α
    ∀ r : ℕ, r < f.natDegree →
      Algebra.trace F K₀ (α ^ r * (Polynomial.aeval α f.derivative)⁻¹) =
        if r = f.natDegree - 1 then 1 else 0 := by
  intro f r hr
  classical
  let K := AlgebraicClosure F
  let ι : F →+* K := algebraMap F K
  have hf_int : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hf_mon : f.Monic := minpoly.monic hf_int
  have hf_irr : Irreducible f := minpoly.irreducible hf_int
  have hf_sep : f.Separable := Algebra.IsSeparable.isSeparable F α
  have hf_deg_pos : 0 < f.natDegree := hf_irr.natDegree_pos
  have hf_map_sep : (f.map ι).Separable := hf_sep.map
  have hf_map_mon : (f.map ι).Monic := hf_mon.map ι
  have hf_split : (f.map ι).Splits := IsAlgClosed.splits (f.map ι)
  have hf_nodup : (f.map ι).roots.Nodup := Polynomial.nodup_roots hf_map_sep
  let S : Finset K := (f.map ι).roots.toFinset
  have hS_card : S.card = f.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hf_nodup, ← hf_split.natDegree_eq_card_roots,
      Polynomial.natDegree_map_eq_of_injective ι.injective]
  have hf_prod : f.map ι = ∏ a ∈ S, (X - C a) := by
    have h1 := hf_split.eq_prod_roots_of_monic hf_map_mon
    have h2 : (Multiset.map (fun x : K ↦ X - C x) (f.map ι).roots).prod =
        ∏ a ∈ S, (X - C a) := by
      have hval : S.val = (f.map ι).roots := Multiset.toFinset_val _ |>.trans
        (Multiset.dedup_eq_self.mpr hf_nodup)
      rw [← hval]
      rfl
    exact h1.trans h2
  have hderiv_eval : ∀ c ∈ S,
      (f.map ι).derivative.eval c = ∏ b ∈ S.erase c, (c - b) := by
    intro c hc
    have hprod_deriv : (f.map ι).derivative =
        ∑ a ∈ S, (∏ b ∈ S.erase a, (X - C b)) * (X - C a).derivative := by
      rw [hf_prod]
      clear hc hf_prod
      induction S using Finset.induction with
      | empty => simp
      | @insert x s hxs ih =>
        rw [Finset.prod_insert hxs, Polynomial.derivative_mul, ih, Finset.sum_insert hxs,
          Finset.erase_insert hxs, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun y hy ↦ ?_
          have hyx : y ≠ x := fun h ↦ hxs (h ▸ hy)
          rw [Finset.erase_insert_of_ne hyx.symm, Finset.prod_insert (by simp [hxs])]
          ring
    rw [hprod_deriv]
    change (Polynomial.evalRingHom c)
        (∑ a ∈ S, (∏ b ∈ S.erase a, (X - C b)) * (X - C a).derivative) =
      ∏ b ∈ S.erase c, (c - b)
    rw [map_sum, Finset.sum_eq_single c]
    · simp
    · intro a ha hac
      have hc_mem : c ∈ S.erase a := Finset.mem_erase.mpr ⟨hac.symm, hc⟩
      simp [Finset.prod_eq_zero hc_mem]
    · intro hmem; exact absurd hc hmem
  let L : K[X] :=
    ∑ a ∈ S, C (a ^ r / (f.map ι).derivative.eval a) * ∏ b ∈ S.erase a, (X - C b)
  have hL_eval : ∀ c ∈ S, L.eval c = c ^ r := by
    intro c hc
    have hderiv_ne : (f.map ι).derivative.eval c ≠ 0 := by
      have hroot : Polynomial.eval₂ ι c f = 0 := by
        rw [← Polynomial.eval_map]
        exact (Polynomial.mem_roots hf_map_mon.ne_zero).mp
          ((Multiset.mem_toFinset (s := (f.map ι).roots)).mp hc)
      have := hf_sep.aeval_derivative_ne_zero (S := K) hroot
      simpa [Polynomial.aeval_def, Polynomial.derivative_map, Polynomial.eval_map] using this
    dsimp only [L]
    change (Polynomial.evalRingHom c)
        (∑ a ∈ S, C (a ^ r / (f.map ι).derivative.eval a) * ∏ b ∈ S.erase a, (X - C b)) = c ^ r
    rw [map_sum, Finset.sum_eq_single c]
    · simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
      rw [← hderiv_eval c hc, div_mul_cancel₀ _ hderiv_ne]
    · intro a ha hac
      have hc_mem : c ∈ S.erase a := Finset.mem_erase.mpr ⟨hac.symm, hc⟩
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
      rw [Finset.prod_eq_zero hc_mem (sub_self c), mul_zero]
    · intro hmem; exact absurd hc hmem
  have hL_deg : L.natDegree ≤ f.natDegree - 1 := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun a ha ↦ ?_)
    have hprod_deg : (∏ b ∈ S.erase a, (X - C b)).natDegree = f.natDegree - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun b _ ↦ Polynomial.monic_X_sub_C b]
      simp [Finset.card_erase_of_mem ha, hS_card]
    dsimp only [Function.comp_def]
    by_cases hc0 : a ^ r / (f.map ι).derivative.eval a = 0
    · rw [hc0, map_zero, zero_mul, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · rw [Polynomial.natDegree_C_mul hc0, hprod_deg]
  have hL_eq : L = X ^ r := by
    by_contra hne
    have hsub_ne : L - X ^ r ≠ 0 := sub_ne_zero.mpr hne
    have hsub_deg : (L - X ^ r).natDegree < S.card := by
      rw [hS_card]
      refine (Polynomial.natDegree_sub_le L (X ^ r)).trans_lt (max_lt ?_ ?_)
      · omega
      · rw [Polynomial.natDegree_X_pow]; exact hr
    have hroots : ∀ c ∈ S, c ∈ (L - X ^ r).roots := fun c hc ↦
      (Polynomial.mem_roots hsub_ne).mpr (by
        rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          hL_eval c hc, sub_self])
    have hcard_le : S.card ≤ (L - X ^ r).roots.card := by
      refine (Finset.card_le_card fun c hc ↦ Multiset.mem_toFinset.mpr (hroots c hc)).trans ?_
      exact Multiset.toFinset_card_le _
    have := hcard_le.trans (Polynomial.card_roots' (L - X ^ r))
    omega
  have hcoeff : ∑ a ∈ S, a ^ r / (f.map ι).derivative.eval a =
      if r = f.natDegree - 1 then (1 : K) else 0 := by
    have hc := congrArg (fun p : K[X] ↦ p.coeff (f.natDegree - 1)) hL_eq
    have hL_coeff : L.coeff (f.natDegree - 1) =
        ∑ a ∈ S, a ^ r / (f.map ι).derivative.eval a := by
      dsimp only [L]
      change (Polynomial.lcoeff K (f.natDegree - 1))
          (∑ a ∈ S, C (a ^ r / (f.map ι).derivative.eval a) * ∏ b ∈ S.erase a, (X - C b)) =
        ∑ a ∈ S, a ^ r / (f.map ι).derivative.eval a
      rw [map_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hprod_mon : (∏ b ∈ S.erase a, (X - C b)).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun b _ ↦ Polynomial.monic_X_sub_C b
      have hprod_deg : (∏ b ∈ S.erase a, (X - C b)).natDegree = f.natDegree - 1 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun b _ ↦ Polynomial.monic_X_sub_C b]
        simp [Finset.card_erase_of_mem ha, hS_card]
      change (C (a ^ r / (f.map ι).derivative.eval a) * ∏ b ∈ S.erase a, (X - C b)).coeff
          (f.natDegree - 1) = a ^ r / (f.map ι).derivative.eval a
      rw [Polynomial.coeff_C_mul, ← hprod_deg, ← Polynomial.leadingCoeff, hprod_mon.leadingCoeff,
        mul_one]
    rw [hL_coeff, Polynomial.coeff_X_pow] at hc
    simpa [eq_comm] using hc
  let eqvK0 : K₀ ≃ₐ[F] AdjoinRoot f :=
    IntermediateField.topEquiv.symm.trans
      ((IntermediateField.equivOfEq hgen.symm).trans
        (IntermediateField.adjoinRootEquivAdjoin F hf_int).symm)
  have heqv_α : eqvK0 α = AdjoinRoot.root f := by
    dsimp only [eqvK0]
    change (IntermediateField.adjoinRootEquivAdjoin F hf_int).symm
        (IntermediateField.AdjoinSimple.gen F α) = AdjoinRoot.root f
    exact (IntermediateField.adjoinRootEquivAdjoin F hf_int).symm_apply_eq.mpr
      (IntermediateField.adjoinRootEquivAdjoin_apply_root F hf_int).symm
  let embToRoot : (K₀ →ₐ[F] K) → S := fun e ↦
    ⟨e α, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf_map_mon.ne_zero).mpr (by
      rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def,
        Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]))⟩
  let rootToEmb : S → (K₀ →ₐ[F] K) := fun a ↦
    { toRingHom := (AdjoinRoot.lift ι a.1 (by
        rw [← Polynomial.eval_map]
        exact (Polynomial.mem_roots hf_map_mon.ne_zero).mp (Multiset.mem_toFinset.mp a.2))).comp
        (eqvK0 : K₀ →+* AdjoinRoot f)
      commutes' := fun c ↦ by
        dsimp [RingHom.coe_comp, Function.comp_def]
        rw [eqvK0.commutes c]
        change AdjoinRoot.lift ι a.1 _ (AdjoinRoot.of f c) = ι c
        exact AdjoinRoot.lift_of _ }
  have hbij : Function.Bijective embToRoot := by
    refine ⟨fun e₁ e₂ heq ↦ ?_, fun a ↦ ⟨rootToEmb a, Subtype.ext ?_⟩⟩
    · have hα : e₁ α = e₂ α := congrArg Subtype.val heq
      apply AlgHom.ext
      intro x
      obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (eqvK0 x)
      have hpx : x = eqvK0.symm (AdjoinRoot.mk f p) := by rw [hp, eqvK0.symm_apply_apply]
      have hmk : eqvK0.symm (AdjoinRoot.mk f p) = Polynomial.aeval α p := by
        apply eqvK0.injective
        rw [eqvK0.apply_symm_apply, ← Polynomial.aeval_algHom_apply eqvK0 α p, heqv_α,
          AdjoinRoot.aeval_eq]
      rw [hpx, hmk, ← Polynomial.aeval_algHom_apply e₁ α p,
        ← Polynomial.aeval_algHom_apply e₂ α p, hα]
    · change AdjoinRoot.lift ι a.1 (by
          rw [← Polynomial.eval_map]
          exact (Polynomial.mem_roots hf_map_mon.ne_zero).mp (Multiset.mem_toFinset.mp a.2))
        (eqvK0 α) = a.1
      rw [heqv_α, AdjoinRoot.lift_root]
  apply ι.injective
  change ι (Algebra.trace F K₀ (α ^ r * (Polynomial.aeval α f.derivative)⁻¹)) =
    ι (if r = f.natDegree - 1 then 1 else 0)
  rw [trace_eq_sum_embeddings K]
  have hsum : (∑ e : K₀ →ₐ[F] K, e (α ^ r * (Polynomial.aeval α f.derivative)⁻¹)) =
      ∑ a ∈ S, a ^ r / (f.map ι).derivative.eval a := by
    rw [← Equiv.sum_comp (Equiv.ofBijective embToRoot hbij).symm]
    rw [Finset.univ_eq_attach, ← Finset.sum_attach S fun a ↦ a ^ r / (f.map ι).derivative.eval a]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have ha_root : ((Equiv.ofBijective embToRoot hbij).symm a) α = a.1 :=
      congrArg Subtype.val ((Equiv.ofBijective embToRoot hbij).apply_symm_apply a)
    rw [map_mul, map_pow, map_inv₀, ← Polynomial.aeval_algHom_apply, ha_root, div_eq_mul_inv,
      Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.derivative_map]
  rw [hsum, hcoeff]
  split_ifs <;> simp

end EulerTrace

/-! ### 3. Hyperbolic and Normal-Form Realization in $U_{E/F}(n)$ -/

section Realization

private lemma coeff_zero_charpoly_loc {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    M.charpoly.coeff 0 = (-1 : R) ^ n * M.det := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpoly]
  have hsub : Matrix.scalar (Fin n) (0 : R) - M = (-1 : R) • M := by
    ext i j; simp
  rw [hsub, Matrix.det_smul, Fintype.card_fin]

private lemma reindex_mul_loc {R : Type*} [CommRing R] {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix α α R) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ (fun x ↦ A (e.symm i) x * B x (e.symm j)) (fun _ ↦ rfl)

private lemma reindex_mem_unitaryGroup {E : Type*} [Field E] {σ : E →+* E} {m n : ℕ}
    (e : Fin m ≃ Fin n) {H : Matrix (Fin m) (Fin m) E} {γ : GL (Fin m) E}
    (hγ : γ ∈ BruhatTits.unitaryGroup σ H) :
    Matrix.GeneralLinearGroup.reindex E e γ ∈
      BruhatTits.unitaryGroup σ (Matrix.reindex e e H) := by
  rw [BruhatTits.mem_unitaryGroup_iff] at hγ ⊢
  have hmap : ((Matrix.GeneralLinearGroup.reindex E e γ : GL (Fin n) E).1.map σ)ᵀ =
      Matrix.reindex e e (γ.1.map σ)ᵀ := by
    ext i j; rfl
  change ((Matrix.GeneralLinearGroup.reindex E e γ : GL (Fin n) E).1.map σ)ᵀ *
      Matrix.reindex e e H * Matrix.reindex e e γ.1 = Matrix.reindex e e H
  rw [hmap, reindex_mul_loc, reindex_mul_loc, hγ]

/-- Realization of a conjugate-reciprocal pair `Q * sigmaDualPoly σ Q` in the split hyperbolic
unitary group $U(\sigma, \mathbb{H}^d)$. -/
theorem realize_conjugate_pair_unitary {E : Type*} [Field E] {σ : E →+* E}
    (hσ : Function.Involutive σ) {Q : E[X]} (hQm : Q.Monic) (hQ0 : Q.coeff 0 ≠ 0) :
    ∃ γ ∈ BruhatTits.unitaryGroup σ (splitHyperbolicHermitian E σ Q.natDegree).mat,
      (γ : Matrix (Fin (2 * Q.natDegree)) (Fin (2 * Q.natDegree)) E).charpoly =
        Q * sigmaDualPoly σ Q := by
  by_cases hdeg : Q.natDegree = 0
  · have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQm hdeg
    have hS1 : sigmaDualPoly σ Q = 1 := by
      rw [hQ1, sigmaDualPoly_def]
      simp
    refine ⟨1, (BruhatTits.unitaryGroup σ _).one_mem, ?_⟩
    rw [Units.val_one, Matrix.charpoly_one, Fintype.card_fin, hdeg, mul_zero, pow_zero, hS1,
      mul_one, hQ1]
  · let d := Q.natDegree
    let pb := AdjoinRoot.powerBasis hQm.ne_zero
    let e_dim : Fin pb.dim ≃ Fin d := finCongr (AdjoinRoot.powerBasis_dim hQm.ne_zero)
    let A : Matrix (Fin d) (Fin d) E :=
      Matrix.reindex e_dim e_dim (Algebra.leftMulMatrix pb.basis pb.gen)
    have hA_char : A.charpoly = Q := by
      dsimp only [A]
      rw [Matrix.charpoly_reindex, charpoly_leftMulMatrix pb,
        AdjoinRoot.minpoly_powerBasis_gen_of_monic hQm]
    have hA_det : A.det ≠ 0 := by
      intro h0
      have hc := coeff_zero_charpoly_loc A
      rw [hA_char, h0, mul_zero] at hc
      exact hQ0 hc
    have hA_unit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit hA_det)
    let A_gl : GL (Fin d) E := hA_unit.unit
    have hA_gl : (A_gl : Matrix (Fin d) (Fin d) E) = A := rfl
    let B_gl : GL (Fin d) E := (BruhatTits.sigmaTransposeGL σ A_gl)⁻¹
    let γ_bd : GL (Fin (d + d)) E := blockDiagGL E d d (A_gl, B_gl)
    let H_swap : Matrix (Fin (d + d)) (Fin (d + d)) E :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) E) 1 1 0)
    have hγ_bd_mem : γ_bd ∈ BruhatTits.unitaryGroup σ H_swap := by
      rw [BruhatTits.mem_unitaryGroup_iff]
      have hmap : ((γ_bd : Matrix (Fin (d + d)) (Fin (d + d)) E).map σ)ᵀ =
          Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks (A_gl.1.map σ)ᵀ 0 0 (B_gl.1.map σ)ᵀ) := by
        rw [← BruhatTits.coe_sigmaTransposeGL, sigmaTransposeGL_blockDiagGL, coe_blockDiagGL]
        rfl
      have h12 : (A_gl.1.map σ)ᵀ * B_gl.1 = 1 := by
        rw [← BruhatTits.coe_sigmaTransposeGL σ A_gl, ← Units.val_mul]
        change ((BruhatTits.sigmaTransposeGL σ A_gl) * (BruhatTits.sigmaTransposeGL σ A_gl)⁻¹).1 =
          (1 : GL (Fin d) E).1
        rw [mul_inv_cancel]
      have h21 : (B_gl.1.map σ)ᵀ * A_gl.1 = 1 := by
        have hst : BruhatTits.sigmaTransposeGL σ B_gl = A_gl⁻¹ := by
          dsimp only [B_gl]
          rw [BruhatTits.sigmaTransposeGL_inv, BruhatTits.sigmaTransposeGL_sigmaTransposeGL hσ]
        rw [← BruhatTits.coe_sigmaTransposeGL σ B_gl, hst, ← Units.val_mul, inv_mul_cancel,
          Units.val_one]
      change ((γ_bd : Matrix (Fin (d + d)) (Fin (d + d)) E).map σ)ᵀ * H_swap * γ_bd.1 = H_swap
      rw [hmap, coe_blockDiagGL]
      dsimp only [H_swap]
      rw [reindex_mul_loc, reindex_mul_loc, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_multiply]
      simp [h12, h21]
    have hγ_bd_char :
        (γ_bd : Matrix (Fin (d + d)) (Fin (d + d)) E).charpoly = Q * sigmaDualPoly σ Q := by
      rw [coe_blockDiagGL, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂, hA_gl,
        hA_char]
      congr 1
      let S_gl := BruhatTits.sigmaTransposeGL σ A_gl
      have hS_char : (S_gl : Matrix (Fin d) (Fin d) E).charpoly = Q.map σ := by
        dsimp only [S_gl]
        rw [BruhatTits.coe_sigmaTransposeGL, Matrix.charpoly_transpose, Matrix.charpoly_map, hA_gl,
          hA_char]
      have hinv := charpoly_inv_mul_coeff_zero S_gl
      change C (S_gl.1.charpoly.coeff 0) * (B_gl : Matrix (Fin d) (Fin d) E).charpoly =
        S_gl.1.charpoly.reverse at hinv
      rw [hS_char, Polynomial.coeff_map] at hinv
      have hc_ne : σ (Q.coeff 0) ≠ 0 := (map_ne_zero σ).mpr hQ0
      calc (B_gl : Matrix (Fin d) (Fin d) E).charpoly
          = C ((σ (Q.coeff 0))⁻¹) *
              (C (σ (Q.coeff 0)) * (B_gl : Matrix (Fin d) (Fin d) E).charpoly) := by
            rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc_ne, C_1, one_mul]
        _ = C ((σ (Q.coeff 0))⁻¹) * (Q.map σ).reverse := by rw [hinv]
        _ = sigmaDualPoly σ Q := rfl
    let e_sum : Fin d ⊕ Fin d ≃ Fin (2 * d) :=
      { toFun := Sum.elim (fun i ↦ ⟨2 * i.1, by omega⟩) (fun i ↦ ⟨2 * i.1 + 1, by omega⟩)
        invFun := fun r ↦
          if r.1 % 2 = 0 then Sum.inl ⟨r.1 / 2, by omega⟩ else Sum.inr ⟨r.1 / 2, by omega⟩
        left_inv := fun x ↦ by
          rcases x with i | i
          · change (if (2 * i.1) % 2 = 0 then Sum.inl (Fin.mk ((2 * i.1) / 2) (by omega))
                else Sum.inr (Fin.mk ((2 * i.1) / 2) (by omega))) = Sum.inl i
            simp
          · change (if (2 * i.1 + 1) % 2 = 0 then Sum.inl (Fin.mk ((2 * i.1 + 1) / 2) (by omega))
                else Sum.inr (Fin.mk ((2 * i.1 + 1) / 2) (by omega))) = Sum.inr i
            rw [ite_eq_right (by omega)]
            exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
        right_inv := fun r ↦ by
          dsimp only
          split_ifs with h
          · simp only [Sum.elim_inl]; ext; dsimp only; omega
          · simp only [Sum.elim_inr]; ext; dsimp only; omega }
    let π : Fin (d + d) ≃ Fin (2 * d) := finSumFinEquiv.symm.trans e_sum
    have hH_eq : Matrix.reindex π π H_swap = (splitHyperbolicHermitian E σ d).mat := by
      ext i j
      simp only [H_swap, π, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply,
        Equiv.symm_symm, Equiv.symm_apply_apply]
      rw [splitHyperbolicHermitian_apply]
      dsimp only [e_sum, Equiv.coe_fn_symm_mk]
      by_cases hi : (i : ℕ) % 2 = 0 <;> by_cases hj : (j : ℕ) % 2 = 0
      · rw [ite_eq_left hi, ite_eq_left hj, ite_eq_right (by omega)]
        simp
      · rw [ite_eq_left hi, ite_eq_right hj]
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.one_apply, Fin.ext_iff]
        by_cases hdiv : (i : ℕ) / 2 = (j : ℕ) / 2
        · rw [ite_eq_left hdiv, ite_eq_left ⟨hdiv, by omega⟩]
        · rw [ite_eq_right hdiv, ite_eq_right (fun h ↦ hdiv h.1)]
      · rw [ite_eq_right hi, ite_eq_left hj]
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.one_apply, Fin.ext_iff]
        by_cases hdiv : (i : ℕ) / 2 = (j : ℕ) / 2
        · rw [ite_eq_left hdiv, ite_eq_left ⟨hdiv, by omega⟩]
        · rw [ite_eq_right hdiv, ite_eq_right (fun h ↦ hdiv h.1)]
      · rw [ite_eq_right hi, ite_eq_right hj, ite_eq_right (by omega)]
        simp
    refine ⟨Matrix.GeneralLinearGroup.reindex E π γ_bd, ?_, ?_⟩
    · rw [← hH_eq]
      exact reindex_mem_unitaryGroup π hγ_bd_mem
    · change (Matrix.reindex π π (γ_bd : Matrix (Fin (d + d)) (Fin (d + d)) E)).charpoly =
        Q * sigmaDualPoly σ Q
      rw [Matrix.charpoly_reindex, hγ_bd_char]

private lemma adjoinRoot_root_ne_zero {E : Type*} [Field E] {Q : E[X]} [Fact (Irreducible Q)]
    (hQ0 : Q.coeff 0 ≠ 0) : AdjoinRoot.root Q ≠ 0 := by
  intro h0
  have hev : Q.eval₂ (AdjoinRoot.of Q) (AdjoinRoot.root Q) = 0 := AdjoinRoot.eval₂_root Q
  rw [h0, Polynomial.eval₂_at_zero, ← AdjoinRoot.algebraMap_eq] at hev
  exact hQ0 ((algebraMap E (AdjoinRoot Q)).injective (hev.trans (map_zero _).symm))

private lemma selfDualAdjoinInvolution_eval₂ {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) {Q : E[X]} [Fact (Irreducible Q)]
    (hQm : Q.Monic) (hQ0 : Q.coeff 0 ≠ 0) (heq : sigmaDualPoly σ.toRingHom Q = Q) :
    Q.eval₂ ((AdjoinRoot.of Q).comp σ.toRingHom) (AdjoinRoot.root Q)⁻¹ = 0 := by
  let α : AdjoinRoot Q := AdjoinRoot.root Q
  have hα0 : α ≠ 0 := adjoinRoot_root_ne_zero hQ0
  have hssr := isSigmaSelfReciprocal_of_sigmaDualPoly_eq σ.toRingHom hQm hQ0 heq
  have hrev := Polynomial.eval₂_inv_reverse_mul_pow Q (AdjoinRoot.of Q) hα0
  rw [AdjoinRoot.eval₂_root Q] at hrev
  have hrev0 : Q.reverse.eval₂ (AdjoinRoot.of Q) α⁻¹ = 0 :=
    (mul_eq_zero.mp hrev).resolve_right (pow_ne_zero _ hα0)
  rw [hssr.2.2.2, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map] at hrev0
  have hc0 : AdjoinRoot.of Q (Q.coeff 0) ≠ 0 := by
    rw [← AdjoinRoot.algebraMap_eq]
    exact (map_ne_zero (algebraMap E (AdjoinRoot Q))).mpr hQ0
  exact (mul_eq_zero.mp hrev0).resolve_left hc0

private noncomputable def selfDualAdjoinInvolution {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (σ : E ≃ₐ[F] E) {Q : E[X]} [Fact (Irreducible Q)]
    (hQm : Q.Monic) (hQ0 : Q.coeff 0 ≠ 0) (heq : sigmaDualPoly σ.toRingHom Q = Q) :
    AdjoinRoot Q ≃ₐ[F] AdjoinRoot Q :=
  let ισ : E →+* AdjoinRoot Q := (AdjoinRoot.of Q).comp σ.toRingHom
  let α : AdjoinRoot Q := AdjoinRoot.root Q
  have hev : Q.eval₂ ισ α⁻¹ = 0 := selfDualAdjoinInvolution_eval₂ σ hQm hQ0 heq
  let τ₀ : AdjoinRoot Q →+* AdjoinRoot Q := AdjoinRoot.lift ισ α⁻¹ hev
  have hτ₀_invol : Function.Involutive τ₀ := fun x ↦ by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, AdjoinRoot.algebraMap_eq,
      Polynomial.hom_eval₂, Polynomial.hom_eval₂]
    have hcomp : τ₀.comp (τ₀.comp (AdjoinRoot.of Q)) = AdjoinRoot.of Q := by
      ext e
      simp only [RingHom.comp_apply, τ₀, AdjoinRoot.lift_of, ισ]
      change AdjoinRoot.of Q (σ (σ e)) = AdjoinRoot.of Q e
      exact congrArg (AdjoinRoot.of Q)
        (DFunLike.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self F E σ) e)
    have hroot : τ₀ (τ₀ α) = α := by
      have h1 : τ₀ α = α⁻¹ := AdjoinRoot.lift_root hev
      rw [h1, map_inv₀, h1, inv_inv]
    rw [hcomp, hroot]
  { toFun := τ₀
    invFun := τ₀
    left_inv := hτ₀_invol
    right_inv := hτ₀_invol
    map_mul' := τ₀.map_mul
    map_add' := τ₀.map_add
    commutes' := fun c ↦ by
      change τ₀ (algebraMap F (AdjoinRoot Q) c) = algebraMap F (AdjoinRoot Q) c
      rw [IsScalarTower.algebraMap_apply F E (AdjoinRoot Q), AdjoinRoot.algebraMap_eq]
      simp only [τ₀, AdjoinRoot.lift_of, RingHom.comp_apply, ισ]
      change AdjoinRoot.of Q (σ (algebraMap F E c)) = AdjoinRoot.of Q (algebraMap F E c)
      rw [σ.commutes] }

private lemma selfDualAdjoinInvolution_algebraMap {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (σ : E ≃ₐ[F] E) {Q : E[X]} [Fact (Irreducible Q)]
    (hQm : Q.Monic) (hQ0 : Q.coeff 0 ≠ 0) (heq : sigmaDualPoly σ.toRingHom Q = Q) (e : E) :
    selfDualAdjoinInvolution σ hQm hQ0 heq (algebraMap E (AdjoinRoot Q) e) =
      algebraMap E (AdjoinRoot Q) (σ e) := by
  change AdjoinRoot.lift ((AdjoinRoot.of Q).comp σ.toRingHom) (AdjoinRoot.root Q)⁻¹
      (selfDualAdjoinInvolution_eval₂ σ hQm hQ0 heq) (AdjoinRoot.of Q e) = AdjoinRoot.of Q (σ e)
  exact AdjoinRoot.lift_of (selfDualAdjoinInvolution_eval₂ σ hQm hQ0 heq)

private lemma selfDualAdjoinInvolution_root {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (σ : E ≃ₐ[F] E) {Q : E[X]} [Fact (Irreducible Q)]
    (hQm : Q.Monic) (hQ0 : Q.coeff 0 ≠ 0) (heq : sigmaDualPoly σ.toRingHom Q = Q) :
    selfDualAdjoinInvolution σ hQm hQ0 heq (AdjoinRoot.root Q) = (AdjoinRoot.root Q)⁻¹ := by
  change AdjoinRoot.lift ((AdjoinRoot.of Q).comp σ.toRingHom) (AdjoinRoot.root Q)⁻¹
      (selfDualAdjoinInvolution_eval₂ σ hQm hQ0 heq) (AdjoinRoot.root Q) = (AdjoinRoot.root Q)⁻¹
  exact AdjoinRoot.lift_root (selfDualAdjoinInvolution_eval₂ σ hQm hQ0 heq)

private lemma isSeparable_adjoinRoot_of_separable {E : Type*} [Field E] {Q : E[X]}
    [Fact (Irreducible Q)] (hQm : Q.Monic) (hQsep : Q.Separable) :
    Algebra.IsSeparable E (AdjoinRoot Q) := by
  have hroot : IsSeparable E (AdjoinRoot.root Q) := by
    simpa [IsSeparable, AdjoinRoot.minpoly_root hQm.ne_zero, hQm.leadingCoeff] using hQsep
  have h1 : Algebra.IsSeparable E
      ↥(IntermediateField.adjoin E ({AdjoinRoot.root Q} : Set (AdjoinRoot Q))) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable E (AdjoinRoot Q)).mpr hroot
  let eqv : ↥(IntermediateField.adjoin E ({AdjoinRoot.root Q} : Set (AdjoinRoot Q))) ≃ₐ[E]
      AdjoinRoot Q :=
    (IntermediateField.equivOfEq (IntermediateField.adjoin_root_eq_top Q)).trans
      IntermediateField.topEquiv
  exact AlgEquiv.Algebra.isSeparable eqv

private lemma oddQuasiSplitHermitian_eq_of_eq {E : Type*} [Field E] {σ : E →+* E} {k : ℕ}
    {a b : E} (ha : σ a = a) (ha0 : a ≠ 0) (hb : σ b = b) (hb0 : b ≠ 0) (hab : a = b) :
    oddQuasiSplitHermitian E σ k a ha ha0 = oddQuasiSplitHermitian E σ k b hb hb0 := by
  subst hab
  rfl

private lemma exists_unitary_odd_scale {E : Type*} [Field E] {σ : E →+* E}
    (k : ℕ) {a : E} (ha : σ a = a) (ha0 : a ≠ 0) (s : Eˣ) (hs : σ (s : E) = (s : E))
    {γ : GL (Fin (2 * k + 1)) E}
    (hγ : γ ∈ BruhatTits.unitaryGroup σ (oddQuasiSplitHermitian E σ k a ha ha0).mat) :
    ∃ γ' ∈ BruhatTits.unitaryGroup σ
        (oddQuasiSplitHermitian E σ k ((s : E) * a) (by rw [map_mul, hs, ha])
          (mul_ne_zero s.ne_zero ha0)).mat,
      (γ' : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) E).charpoly =
        (γ : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) E).charpoly := by
  let H_left : NondegHermitianMatrix σ (2 * k) :=
    { mat := (s : E) • (splitHyperbolicHermitian E σ k).mat
      hermitian := by
        ext i j
        simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
          map_mul, hs]
        congr 1
        exact congrFun (congrFun (splitHyperbolicHermitian E σ k).hermitian i) j
      det_ne_zero := by
        rw [Matrix.det_smul, Fintype.card_fin]
        exact mul_ne_zero (pow_ne_zero _ s.ne_zero) (splitHyperbolicHermitian E σ k).det_ne_zero }
  let sa : E := (s : E) * a
  have hsa : σ sa = sa := by rw [map_mul, hs, ha]
  have hsa0 : sa ≠ 0 := mul_ne_zero s.ne_zero ha0
  let H_right : NondegHermitianMatrix σ 1 := diag1Hermitian σ sa hsa hsa0
  let H_scaled : NondegHermitianMatrix σ (2 * k + 1) := blockDiagHermitian H_left H_right
  have hH_scaled : H_scaled.mat = (s : E) • (oddQuasiSplitHermitian E σ k a ha ha0).mat := by
    ext i j
    rw [blockDiagHermitian_mat, oddQuasiSplitHermitian_mat, blockDiagHermitian_mat]
    rcases finSumFinEquiv.surjective i with ⟨x | x, rfl⟩ <;>
      rcases finSumFinEquiv.surjective j with ⟨y | y, rfl⟩ <;>
      simp [H_left, H_right, sa]
  have hγ_scaled : γ ∈ BruhatTits.unitaryGroup σ H_scaled.mat := by
    rw [BruhatTits.mem_unitaryGroup_iff] at hγ ⊢
    rw [hH_scaled, Matrix.mul_smul, Matrix.smul_mul, hγ]
  have hcong : AreHermitianCongruent σ H_scaled (oddQuasiSplitHermitian E σ k sa hsa hsa0) :=
    areHermitianCongruent_blockDiag (areHermitianCongruent_scale_split hs)
      ((equivalence_areHermitianCongruent σ 1).refl _)
  exact exists_unitary_of_areHermitianCongruent ((equivalence_areHermitianCongruent σ _).symm hcong)
    hγ_scaled

private lemma fixedField_selfDual_setup {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K]
    [Algebra.IsQuadraticExtension F E] [FiniteDimensional E K] [Algebra.IsSeparable E K]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (τ : K ≃ₐ[F] K) (hτ_invol : Function.Involutive τ)
    (hτ_alg : ∀ e : E, τ (algebraMap E K e) = algebraMap E K (σ e)) :
    let K₀ := IntermediateField.fixedField (Subgroup.zpowers τ)
    Module.finrank K₀ K = 2 ∧
    Module.finrank F K₀ = Module.finrank E K ∧
    FiniteDimensional F K₀ ∧
    Algebra.IsSeparable F K₀ := by
  intro K₀
  have : IsGalois F E := Algebra.IsQuadraticExtension.isGalois_of_algEquiv_ne_one F E hσ
  have : FiniteDimensional F K := FiniteDimensional.trans F E K
  have : Algebra.IsSeparable F K := Algebra.IsSeparable.trans F E K
  have : Algebra.IsSeparable F K₀ := Algebra.isSeparable_tower_bot_of_isSeparable F K₀ K
  have hτ_ne : τ ≠ 1 := by
    obtain ⟨θ, hθ⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E
    have hsub := Algebra.IsQuadraticExtension.apply_sub_self_ne_zero F E hσ hθ
    intro h1
    have hτθ := congrArg (fun φ : K ≃ₐ[F] K ↦ φ (algebraMap E K θ)) h1
    rw [hτ_alg, AlgEquiv.one_apply] at hτθ
    exact hsub (sub_eq_zero.mpr ((algebraMap E K).injective hτθ))
  have hτ_sq : τ ^ 2 = 1 := by
    ext x; rw [sq, AlgEquiv.mul_apply]; exact hτ_invol x
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hord : Nat.card (Subgroup.zpowers τ) = 2 := by
    rw [Nat.card_zpowers, orderOf_eq_prime hτ_sq hτ_ne]
  have hK₀K : Module.finrank K₀ K = 2 := by
    rw [IntermediateField.finrank_fixedField_eq_card, hord]
  have hFK : Module.finrank F K = 2 * Module.finrank E K := by
    rw [← Module.finrank_mul_finrank F E K, Algebra.IsQuadraticExtension.finrank_eq_two F E]
  have hFK₀ : Module.finrank F K₀ = Module.finrank E K := by
    have hm := Module.finrank_mul_finrank F K₀ K
    rw [hK₀K, hFK] at hm
    omega
  exact ⟨hK₀K, hFK₀, inferInstance, inferInstance⟩

private noncomputable def eulerBasisOverE {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K]
    [Algebra.IsQuadraticExtension F E] [FiniteDimensional E K]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (τ : K ≃ₐ[F] K)
    (hτ_alg : ∀ e : E, τ (algebraMap E K e) = algebraMap E K (σ e))
    (β : IntermediateField.fixedField (Subgroup.zpowers τ))
    (hβ : IntermediateField.adjoin F ({β} : Set _) = ⊤)
    (hfin : Module.finrank F (IntermediateField.fixedField (Subgroup.zpowers τ)) =
      Module.finrank E K) :
    { bK : Module.Basis (Fin (Module.finrank E K)) E K //
      ∀ i : Fin (Module.finrank E K), bK i = (β : K) ^ (i : ℕ) } := by
  let K₀ := IntermediateField.fixedField (Subgroup.zpowers τ)
  have : IsGalois F E := Algebra.IsQuadraticExtension.isGalois_of_algEquiv_ne_one F E hσ
  have : FiniteDimensional F K := FiniteDimensional.trans F E K
  let pb₀ : PowerBasis F K₀ :=
    (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral β)).map
      ((IntermediateField.equivOfEq hβ).trans IntermediateField.topEquiv)
  let d := Module.finrank E K
  have hdim : pb₀.dim = d := by
    rw [← pb₀.finrank, hfin]
  let b₀ : Module.Basis (Fin d) F K₀ := pb₀.basis.reindex (finCongr hdim)
  have hb₀_pow : ∀ i : Fin d, b₀ i = β ^ (i : ℕ) := fun i ↦ by
    dsimp only [b₀]
    rw [Module.Basis.reindex_apply, pb₀.basis_eq_pow]
    have hgen : pb₀.gen = β := by
      dsimp only [pb₀]
      rw [PowerBasis.map_gen]
      rfl
    rw [hgen]
    rfl
  let vec : Fin d → K := fun i ↦ (β : K) ^ (i : ℕ)
  have hvec_coe : ∀ i : Fin d, vec i = ((b₀ i : K₀) : K) := fun i ↦ by
    rw [hb₀_pow i]; rfl
  have hli : LinearIndependent E vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    obtain ⟨θ, hθ⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E
    have hsub := Algebra.IsQuadraticExtension.apply_sub_self_ne_zero F E hσ hθ
    choose a b hab using fun j : Fin d ↦
      Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul F E hθ (c j)
    let u₀ : K₀ := ∑ j : Fin d, b j • b₀ j
    let v₀ : K₀ := ∑ j : Fin d, a j • b₀ j
    have hu_fix : τ (u₀ : K) = (u₀ : K) :=
      (IntermediateField.mem_fixedField_iff _ _).mp u₀.2 τ (Subgroup.mem_zpowers τ)
    have hv_fix : τ (v₀ : K) = (v₀ : K) :=
      (IntermediateField.mem_fixedField_iff _ _).mp v₀.2 τ (Subgroup.mem_zpowers τ)
    have hu_eq : (u₀ : K) = ∑ j : Fin d, algebraMap F K (b j) * vec j := by
      change algebraMap K₀ K (∑ j : Fin d, b j • b₀ j) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply F K₀ K, hvec_coe j]
      rfl
    have hv_eq : algebraMap E K θ * (v₀ : K) =
        ∑ j : Fin d, algebraMap E K θ * (algebraMap F K (a j) * vec j) := by
      change algebraMap E K θ * algebraMap K₀ K (∑ j : Fin d, a j • b₀ j) = _
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply F K₀ K, hvec_coe j]
      rfl
    have hsum_eq : (u₀ : K) + algebraMap E K θ * (v₀ : K) = 0 := by
      calc (u₀ : K) + algebraMap E K θ * (v₀ : K)
          = (∑ j : Fin d, algebraMap F K (b j) * vec j) +
              ∑ j : Fin d, algebraMap E K θ * (algebraMap F K (a j) * vec j) := by
            rw [hu_eq, hv_eq]
        _ = ∑ j : Fin d, (algebraMap E K (algebraMap F E (b j) + algebraMap F E (a j) * θ)) *
              vec j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_add, map_mul, IsScalarTower.algebraMap_apply F E K (b j),
              IsScalarTower.algebraMap_apply F E K (a j)]
            ring
        _ = ∑ j : Fin d, c j • vec j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← hab j, Algebra.smul_def]
        _ = 0 := hc
    have hsum_τ : (u₀ : K) + algebraMap E K (σ θ) * (v₀ : K) = 0 := by
      have h0 := congrArg τ hsum_eq
      rw [map_add, map_mul, map_zero, hu_fix, hv_fix, hτ_alg] at h0
      exact h0
    have hv0 : (v₀ : K) = 0 := by
      have hdiff : algebraMap E K (σ θ - θ) * (v₀ : K) = 0 := by
        rw [map_sub]
        linear_combination hsum_τ - hsum_eq
      have hne : algebraMap E K (σ θ - θ) ≠ 0 :=
        (map_ne_zero (algebraMap E K)).mpr hsub
      exact (mul_eq_zero.mp hdiff).resolve_left hne
    have hu0 : (u₀ : K) = 0 := by
      rw [hv0, mul_zero, add_zero] at hsum_eq
      exact hsum_eq
    have ha0 : a i = 0 := by
      have hv₀ : v₀ = 0 := Subtype.ext hv0
      exact (Fintype.linearIndependent_iff.mp b₀.linearIndependent) a hv₀ i
    have hb0 : b i = 0 := by
      have hu₀ : u₀ = 0 := Subtype.ext hu0
      exact (Fintype.linearIndependent_iff.mp b₀.linearIndependent) b hu₀ i
    rw [hab i, ha0, hb0, map_zero, zero_mul, add_zero]
  have hd_pos : 0 < d := Module.finrank_pos
  have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  let bK : Module.Basis (Fin d) E K :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [d])
  refine ⟨bK, fun i ↦ ?_⟩
  change basisOfLinearIndependentOfCardEqFinrank hli (by simp [d]) i = vec i
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]

private lemma trace_fixedField_and_involution {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K]
    [Algebra.IsQuadraticExtension F E] [FiniteDimensional E K]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (τ : K ≃ₐ[F] K)
    (hτ_alg : ∀ e : E, τ (algebraMap E K e) = algebraMap E K (σ e))
    (β : IntermediateField.fixedField (Subgroup.zpowers τ))
    (hβ : IntermediateField.adjoin F ({β} : Set _) = ⊤)
    (hfin : Module.finrank F (IntermediateField.fixedField (Subgroup.zpowers τ)) =
      Module.finrank E K) :
    (∀ z : IntermediateField.fixedField (Subgroup.zpowers τ),
      Algebra.trace E K (z : K) = algebraMap F E (Algebra.trace F _ z)) ∧
    (∀ w : K, Algebra.trace E K (τ w) = σ (Algebra.trace E K w)) := by
  let K₀ := IntermediateField.fixedField (Subgroup.zpowers τ)
  have : IsGalois F E := Algebra.IsQuadraticExtension.isGalois_of_algEquiv_ne_one F E hσ
  have : FiniteDimensional F K := FiniteDimensional.trans F E K
  let pb₀ : PowerBasis F K₀ :=
    (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral β)).map
      ((IntermediateField.equivOfEq hβ).trans IntermediateField.topEquiv)
  let d := Module.finrank E K
  have hdim : pb₀.dim = d := by
    rw [← pb₀.finrank, hfin]
  let b₀ : Module.Basis (Fin d) F K₀ := pb₀.basis.reindex (finCongr hdim)
  have hb₀_pow : ∀ i : Fin d, b₀ i = β ^ (i : ℕ) := fun i ↦ by
    dsimp only [b₀]
    rw [Module.Basis.reindex_apply, pb₀.basis_eq_pow]
    have hgen : pb₀.gen = β := by
      dsimp only [pb₀]; rw [PowerBasis.map_gen]; rfl
    rw [hgen]; rfl
  obtain ⟨bK, hbK⟩ := eulerBasisOverE hσ τ hτ_alg β hβ hfin
  have hbK_coe : ∀ i : Fin d, bK i = ((b₀ i : K₀) : K) := fun i ↦ by
    rw [hbK i, hb₀_pow i]; rfl
  have htrace_K₀ : ∀ z : K₀,
      Algebra.trace E K (z : K) = algebraMap F E (Algebra.trace F K₀ z) := by
    intro z
    rw [Algebra.trace_eq_matrix_trace bK, Algebra.trace_eq_matrix_trace b₀]
    have hmat : Algebra.leftMulMatrix bK (z : K) =
        (Algebra.leftMulMatrix b₀ z).map (algebraMap F E) := by
      ext i j
      rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul]
      have hmul : (z : K) * bK j =
          ∑ r : Fin d, algebraMap F E (b₀.repr (z * b₀ j) r) • bK r := by
        have hz₀ := (b₀.sum_repr (z * b₀ j)).symm
        have hzK := congrArg (algebraMap K₀ K) hz₀
        rw [map_mul, map_sum] at hzK
        rw [hbK_coe j]
        calc (z : K) * ((b₀ j : K₀) : K)
            = ∑ r : Fin d, ((b₀.repr (z * b₀ j) r • b₀ r : K₀) : K) := hzK
          _ = ∑ r : Fin d, algebraMap F E (b₀.repr (z * b₀ j) r) • bK r := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [IntermediateField.coe_smul, hbK_coe r, Algebra.smul_def, Algebra.smul_def,
                IsScalarTower.algebraMap_apply F E K]
      have hrep := congrArg (fun x ↦ bK.repr x i) hmul
      simp only [map_sum, LinearEquiv.map_smul, Module.Basis.repr_self, Finsupp.smul_single,
        smul_eq_mul, mul_one, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrep
      exact hrep
    rw [hmat]
    simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum]
    rfl
  have hτ_bK : ∀ i : Fin d, τ (bK i) = bK i := fun i ↦ by
    rw [hbK_coe i]
    exact (IntermediateField.mem_fixedField_iff _ _).mp (b₀ i).2 τ (Subgroup.mem_zpowers τ)
  have hrepr_τ : ∀ (w : K) (i : Fin d), bK.repr (τ w) i = σ (bK.repr w i) := fun w i ↦ by
    have hw := (bK.sum_repr w).symm
    have hτw : τ w = ∑ r : Fin d, σ (bK.repr w r) • bK r := by
      conv_lhs => rw [hw]
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Algebra.smul_def, map_mul, hτ_alg, hτ_bK r, ← Algebra.smul_def]
    have hrep := congrArg (fun x ↦ bK.repr x i) hτw
    simp only [map_sum, LinearEquiv.map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrep
    exact hrep
  have htrace_τ : ∀ w : K, Algebra.trace E K (τ w) = σ (Algebra.trace E K w) := fun w ↦ by
    rw [Algebra.trace_eq_matrix_trace bK, Algebra.trace_eq_matrix_trace bK]
    simp only [Matrix.trace, Matrix.diag, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul]
    conv_lhs => rw [← hτ_bK i, ← map_mul]
    exact hrepr_τ (w * bK i) i
  exact ⟨htrace_K₀, htrace_τ⟩

private noncomputable def eulerHermitianPairing {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K]
    [Algebra.IsQuadraticExtension F E] [FiniteDimensional E K] [Algebra.IsSeparable E K]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (τ : K ≃ₐ[F] K) (hτ_invol : Function.Involutive τ)
    (hτ_alg : ∀ e : E, τ (algebraMap E K e) = algebraMap E K (σ e))
    (β : IntermediateField.fixedField (Subgroup.zpowers τ))
    (htrace_τ : ∀ w : K, Algebra.trace E K (τ w) = σ (Algebra.trace E K w)) :
    HermitianPairing σ.toRingHom K :=
  let K₀ := IntermediateField.fixedField (Subgroup.zpowers τ)
  have hsetup := fixedField_selfDual_setup hσ τ hτ_invol hτ_alg
  have : FiniteDimensional F K₀ := hsetup.2.2.1
  have : Algebra.IsSeparable F K₀ := hsetup.2.2.2
  let f : F[X] := minpoly F β
  have hf_sep : f.Separable := Algebra.IsSeparable.isSeparable F β
  have hderiv_ne : Polynomial.aeval β f.derivative ≠ 0 :=
    hf_sep.aeval_derivative_ne_zero (minpoly.aeval F β)
  let lam₀ : K₀ := (Polynomial.aeval β f.derivative)⁻¹
  have hlam₀_ne : lam₀ ≠ 0 := inv_ne_zero hderiv_ne
  let lam : K := (lam₀ : K)
  have hlam_ne : lam ≠ 0 := fun h0 ↦ hlam₀_ne (Subtype.ext h0)
  have hlam_fix : τ lam = lam :=
    (IntermediateField.mem_fixedField_iff _ _).mp lam₀.2 τ (Subgroup.mem_zpowers τ)
  { fn := fun x y ↦ Algebra.trace E K (lam * τ x * y)
    add_right := fun x y z ↦ by rw [mul_add, map_add]
    smul_right := fun c x y ↦ by
      rw [Algebra.smul_def, ← mul_assoc, mul_comm (lam * τ x) (algebraMap E K c), mul_assoc,
        ← Algebra.smul_def, map_smul, smul_eq_mul]
    symm := fun x y ↦ by
      have hcomm : τ (lam * τ x * y) = lam * τ y * x := by
        rw [map_mul, map_mul, hlam_fix, hτ_invol x]
        ring
      change Algebra.trace E K (lam * τ y * x) = σ (Algebra.trace E K (lam * τ x * y))
      rw [← hcomm, htrace_τ]
    nondeg := fun x hx ↦ by
      have hne : lam * τ x ≠ 0 := by
        refine mul_ne_zero hlam_ne fun h0 ↦ hx ?_
        have h1 := congrArg τ h0
        rw [hτ_invol x, map_zero] at h1
        exact h1
      have hnd : (Algebra.traceForm E K).Nondegenerate := traceForm_nondegenerate E K
      by_contra! h
      exact hne (hnd.1 (lam * τ x) fun y ↦ by
        rw [Algebra.traceForm_apply]
        exact h y) }

/-- Realization of a self-dual monic irreducible separable polynomial `Q` (`sigmaDualPoly σ Q = Q`)
in the split hyperbolic (`Q.natDegree = 2 * k`) or odd quasi-split (`Q.natDegree = 2 * k + 1`)
unitary group. -/
theorem realize_self_dual_unitary (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {Q : E[X]}
    (hQm : Q.Monic) (hQirr : Irreducible Q) (hQsep : Q.Separable) (hQ0 : Q.coeff 0 ≠ 0)
    (heq : sigmaDualPoly σ.toRingHom Q = Q) :
    (∀ k : ℕ, Q.natDegree = 2 * k →
      ∃ γ ∈ BruhatTits.unitaryGroup σ.toRingHom (splitHyperbolicHermitian E σ.toRingHom k).mat,
        (γ : Matrix (Fin (2 * k)) (Fin (2 * k)) E).charpoly = Q) ∧
    (∀ k : ℕ, Q.natDegree = 2 * k + 1 →
      ∃ γ ∈ BruhatTits.unitaryGroup σ.toRingHom
          (oddQuasiSplitHermitian E σ.toRingHom k 1 (map_one _) one_ne_zero).mat,
        (γ : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) E).charpoly = Q) := by
  have : Fact (Irreducible Q) := ⟨hQirr⟩
  let K := AdjoinRoot Q
  let α : K := AdjoinRoot.root Q
  have hα0 : α ≠ 0 := adjoinRoot_root_ne_zero hQ0
  let pb := AdjoinRoot.powerBasis hQm.ne_zero
  have : FiniteDimensional E K := pb.finite
  have : Algebra.IsSeparable E K := isSeparable_adjoinRoot_of_separable hQm hQsep
  have hK_dim : Module.finrank E K = Q.natDegree := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim]
  let τ := selfDualAdjoinInvolution σ hQm hQ0 heq
  have hτ_invol : Function.Involutive τ := fun x ↦ by
    change τ (τ.toFun x) = x
    exact τ.left_inv x
  have hτ_alg : ∀ e : E, τ (algebraMap E K e) = algebraMap E K (σ e) :=
    selfDualAdjoinInvolution_algebraMap σ hQm hQ0 heq
  have hτ_α : τ α = α⁻¹ := selfDualAdjoinInvolution_root σ hQm hQ0 heq
  let K₀ := IntermediateField.fixedField (Subgroup.zpowers τ)
  have hsetup := fixedField_selfDual_setup hσ τ hτ_invol hτ_alg
  have : FiniteDimensional F K₀ := hsetup.2.2.1
  have : Algebra.IsSeparable F K₀ := hsetup.2.2.2
  have hK₀_dim : Module.finrank F K₀ = Q.natDegree := hsetup.2.1.trans hK_dim
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element F K₀
  obtain ⟨bK, hbK⟩ := eulerBasisOverE hσ τ hτ_alg β hβ hsetup.2.1
  obtain ⟨htrace_K₀, htrace_τ⟩ :=
    trace_fixedField_and_involution hσ τ hτ_alg β hβ hsetup.2.1
  let B : HermitianPairing σ.toRingHom K :=
    eulerHermitianPairing hσ τ hτ_invol hτ_alg β htrace_τ
  let f : F[X] := minpoly F β
  have hf_deg : f.natDegree = Q.natDegree := by
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral β), hβ,
      (IntermediateField.topEquiv (F := F) (E := K₀)).toLinearEquiv.finrank_eq, hK₀_dim]
  let m : ℕ := Q.natDegree / 2
  let W : Submodule E K :=
    Submodule.span E (Set.range fun i : Fin m ↦ bK ⟨i.1, by rw [hK_dim]; omega⟩)
  have hW_dim : Module.finrank E W = m := by
    let idx : Fin m → Fin (Module.finrank E K) := fun i ↦ ⟨i.1, by rw [hK_dim]; omega⟩
    have hidx_inj : Function.Injective idx := fun i j hij ↦
      Fin.ext (congrArg (fun x : Fin (Module.finrank E K) ↦ (x : ℕ)) hij)
    have hli : LinearIndependent E (fun i : Fin m ↦ bK (idx i)) :=
      bK.linearIndependent.comp idx hidx_inj
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hW_iso : ∀ x ∈ W, ∀ y ∈ W, B.fn x y = 0 := by
    have hbasis_iso : ∀ i j : Fin m,
        B.fn (bK ⟨i.1, by rw [hK_dim]; omega⟩) (bK ⟨j.1, by rw [hK_dim]; omega⟩) = 0 := by
      intro i j
      rw [hbK, hbK]
      have hτ_pow : τ ((β : K) ^ i.1) = (β : K) ^ i.1 := by
        have hβ_fix : τ (β : K) = (β : K) :=
          (IntermediateField.mem_fixedField_iff _ _).mp β.2 τ (Subgroup.mem_zpowers τ)
        rw [map_pow, hβ_fix]
      have hlam_eq :
          ((Polynomial.aeval β f.derivative : K₀)⁻¹ : K) * τ ((β : K) ^ i.1) *
            (β : K) ^ j.1 =
          (((β ^ (i.1 + j.1) * (Polynomial.aeval β f.derivative)⁻¹ : K₀)) : K) := by
        rw [hτ_pow]
        push_cast
        rw [pow_add]
        ring
      change Algebra.trace E K
          (((Polynomial.aeval β f.derivative : K₀)⁻¹ : K) * τ ((β : K) ^ i.1) *
            (β : K) ^ j.1) = 0
      rw [hlam_eq, htrace_K₀]
      have hij : i.1 + j.1 < f.natDegree := by omega
      have hij_ne : i.1 + j.1 ≠ f.natDegree - 1 := by omega
      have heul := euler_trace_inv_derivative β hβ (i.1 + j.1) hij
      rw [ite_eq_right hij_ne] at heul
      rw [heul, map_zero]
    have hleft_iso : ∀ x ∈ W, ∀ j : Fin m,
        B.fn x (bK ⟨j.1, by rw [hK_dim]; omega⟩) = 0 := by
      intro x hx j
      induction hx using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨i, rfl⟩
        exact hbasis_iso i j
      | zero => exact B.zero_left _
      | add u v _ _ hu hv =>
        have hadd : B.fn (u + v) (bK ⟨j.1, by rw [hK_dim]; omega⟩) =
            B.fn u (bK ⟨j.1, by rw [hK_dim]; omega⟩) +
              B.fn v (bK ⟨j.1, by rw [hK_dim]; omega⟩) := by
          rw [B.symm, B.add_right, map_add, ← B.symm, ← B.symm]
        rw [hadd, hu, hv, add_zero]
      | smul c u _ hu =>
        have hsm : B.fn (c • u) (bK ⟨j.1, by rw [hK_dim]; omega⟩) =
            σ c * B.fn u (bK ⟨j.1, by rw [hK_dim]; omega⟩) := by
          rw [B.symm, B.smul_right, map_mul, ← B.symm]
          rfl
        rw [hsm, hu, mul_zero]
    intro x hx y hy
    induction hy using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨j, rfl⟩
      exact hleft_iso x hx j
    | zero => exact B.zero_right x
    | add u v _ _ hu hv =>
      rw [B.add_right, hu, hv, add_zero]
    | smul c u _ hu =>
      rw [B.smul_right, hu, mul_zero]
  let T : K →ₗ[E] K := Algebra.lmul E K α
  have hT_pres : ∀ x y : K, B.fn (T x) (T y) = B.fn x y := fun x y ↦ by
    change Algebra.trace E K
        (((Polynomial.aeval β f.derivative : K₀)⁻¹ : K) * τ (α * x) * (α * y)) =
      Algebra.trace E K
        (((Polynomial.aeval β f.derivative : K₀)⁻¹ : K) * τ x * y)
    have hmul : ((Polynomial.aeval β f.derivative : K₀)⁻¹ : K) * τ (α * x) * (α * y) =
        ((Polynomial.aeval β f.derivative : K₀)⁻¹ : K) * τ x * y := by
      rw [map_mul, hτ_α]
      calc ((Polynomial.aeval β f.derivative : K₀)⁻¹ : K) * (α⁻¹ * τ x) * (α * y)
          = ((Polynomial.aeval β f.derivative : K₀)⁻¹ : K) * τ x * (α⁻¹ * α) * y := by ring
        _ = ((Polynomial.aeval β f.derivative : K₀)⁻¹ : K) * τ x * y := by
            rw [inv_mul_cancel₀ hα0, mul_one, mul_assoc]
    rw [hmul]
  have hT_char : ∀ [Module.Free E K] [Module.Finite E K], T.charpoly = Q := by
    intro _ _
    rw [← LinearMap.charpoly_toMatrix T pb.basis]
    have hmat : LinearMap.toMatrix pb.basis pb.basis T = Algebra.leftMulMatrix pb.basis pb.gen := by
      rw [Algebra.leftMulMatrix_apply]; rfl
    rw [hmat, charpoly_leftMulMatrix pb, AdjoinRoot.minpoly_powerBasis_gen_of_monic hQm]
  constructor
  · intro k hk
    have hK_2k : Module.finrank E K = 2 * k := hK_dim.trans hk
    have hW_k : Module.finrank E W = k := by
      rw [hW_dim]; dsimp only [m]; rw [hk]; omega
    obtain ⟨b_even, hb_even⟩ := hermitianPairing_even_basis F E hσ k B hW_iso hK_2k hW_k
    let : Module.Free E K := Module.Free.of_basis b_even
    let : Module.Finite E K := Module.Finite.of_basis b_even
    have hch_eq : T.charpoly = Q := hT_char
    have hT_det : T.charpoly.coeff 0 ≠ 0 := by rw [hch_eq]; exact hQ0
    obtain ⟨γ, hγ_mem, hγ_char⟩ := herm_matrix_realization
      (fun e ↦ DFunLike.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self F E σ) e)
      b_even B (splitHyperbolicHermitian E σ.toRingHom k) hb_even T hT_pres hT_det
    exact ⟨γ, hγ_mem, hγ_char.trans hch_eq⟩
  · intro k hk
    have hK_2k1 : Module.finrank E K = 2 * k + 1 := hK_dim.trans hk
    have hW_k : Module.finrank E W = k := by
      rw [hW_dim]; dsimp only [m]; rw [hk]; omega
    obtain ⟨d, hd, hd0, b_odd, hb_odd⟩ := hermitianPairing_odd_basis F E hσ k B hW_iso hK_2k1 hW_k
    let : Module.Free E K := Module.Free.of_basis b_odd
    let : Module.Finite E K := Module.Finite.of_basis b_odd
    have hch_eq : T.charpoly = Q := hT_char
    have hT_det : T.charpoly.coeff 0 ≠ 0 := by rw [hch_eq]; exact hQ0
    obtain ⟨γ₀, hγ₀_mem, hγ₀_char⟩ := herm_matrix_realization
      (fun e ↦ DFunLike.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self F E σ) e)
      b_odd B (oddQuasiSplitHermitian E σ.toRingHom k d hd hd0) hb_odd T hT_pres hT_det
    let s : Eˣ := (Units.mk0 d hd0)⁻¹
    have hs : σ.toRingHom (s : E) = (s : E) := by
      change σ (d⁻¹) = d⁻¹
      rw [map_inv₀]
      exact congrArg Inv.inv hd
    obtain ⟨γ, hγ_mem, hγ_char⟩ := exists_unitary_odd_scale k hd hd0 s hs hγ₀_mem
    have hsa : (s : E) * d = 1 := inv_mul_cancel₀ hd0
    have hH_1 := oddQuasiSplitHermitian_eq_of_eq (E := E) (σ := σ.toRingHom) (k := k)
      (by rw [map_mul, hs, hd]) (mul_ne_zero s.ne_zero hd0) (map_one _) one_ne_zero hsa
    rw [hH_1] at hγ_mem
    exact ⟨γ, hγ_mem, hγ_char.trans (hγ₀_char.trans hch_eq)⟩

private lemma combine_split_split {E : Type*} [Field E] {σ : E →+* E} {m₁ m₂ : ℕ}
    {P₁ P₂ : E[X]}
    {γ₁ : GL (Fin (2 * m₁)) E}
    (hγ₁ : γ₁ ∈ BruhatTits.unitaryGroup σ (splitHyperbolicHermitian E σ m₁).mat)
    (hc₁ : (γ₁ : Matrix (Fin (2 * m₁)) (Fin (2 * m₁)) E).charpoly = P₁)
    {γ₂ : GL (Fin (2 * m₂)) E}
    (hγ₂ : γ₂ ∈ BruhatTits.unitaryGroup σ (splitHyperbolicHermitian E σ m₂).mat)
    (hc₂ : (γ₂ : Matrix (Fin (2 * m₂)) (Fin (2 * m₂)) E).charpoly = P₂) :
    ∃ γ ∈ BruhatTits.unitaryGroup σ (splitHyperbolicHermitian E σ (m₁ + m₂)).mat,
      (γ : Matrix (Fin (2 * (m₁ + m₂))) (Fin (2 * (m₁ + m₂))) E).charpoly = P₁ * P₂ := by
  let γbd := blockDiagGL E (2 * m₁) (2 * m₂) (γ₁, γ₂)
  obtain ⟨hγbd_mem, hγbd_char⟩ := blockDiag_mem_unitaryGroup hγ₁ hγ₂
  let e : Fin (2 * m₁ + 2 * m₂) ≃ Fin (2 * (m₁ + m₂)) := finCongr (by omega)
  have hγ_re := reindex_mem_unitaryGroup e hγbd_mem
  have hcong :=
    (equivalence_areHermitianCongruent σ _).symm
      (areHermitianCongruent_split_add (E := E) (σ := σ) m₁ m₂)
  obtain ⟨γ, hγ_mem, hγ_char⟩ := exists_unitary_of_areHermitianCongruent hcong hγ_re
  refine ⟨γ, hγ_mem, ?_⟩
  rw [hγ_char]
  change (Matrix.reindex e e (γbd : Matrix (Fin (2 * m₁ + 2 * m₂))
    (Fin (2 * m₁ + 2 * m₂)) E)).charpoly = P₁ * P₂
  rw [Matrix.charpoly_reindex, hγbd_char, hc₁, hc₂]

private lemma combine_split_odd {E : Type*} [Field E] {σ : E →+* E} {m₁ m₂ : ℕ}
    {P₁ P₂ : E[X]}
    {γ₁ : GL (Fin (2 * m₁)) E}
    (hγ₁ : γ₁ ∈ BruhatTits.unitaryGroup σ (splitHyperbolicHermitian E σ m₁).mat)
    (hc₁ : (γ₁ : Matrix (Fin (2 * m₁)) (Fin (2 * m₁)) E).charpoly = P₁)
    {γ₂ : GL (Fin (2 * m₂ + 1)) E}
    (hγ₂ : γ₂ ∈ BruhatTits.unitaryGroup σ
      (oddQuasiSplitHermitian E σ m₂ 1 (map_one _) one_ne_zero).mat)
    (hc₂ : (γ₂ : Matrix (Fin (2 * m₂ + 1)) (Fin (2 * m₂ + 1)) E).charpoly = P₂) :
    ∃ γ ∈ BruhatTits.unitaryGroup σ
        (oddQuasiSplitHermitian E σ (m₁ + m₂) 1 (map_one _) one_ne_zero).mat,
      (γ : Matrix (Fin (2 * (m₁ + m₂) + 1)) (Fin (2 * (m₁ + m₂) + 1)) E).charpoly = P₁ * P₂ := by
  let γbd := blockDiagGL E (2 * m₁) (2 * m₂ + 1) (γ₁, γ₂)
  obtain ⟨hγbd_mem, hγbd_char⟩ := blockDiag_mem_unitaryGroup hγ₁ hγ₂
  let e : Fin (2 * m₁ + (2 * m₂ + 1)) ≃ Fin (2 * (m₁ + m₂) + 1) := finCongr (by omega)
  have hγ_re := reindex_mem_unitaryGroup e hγbd_mem
  have hcong :=
    (equivalence_areHermitianCongruent σ _).symm
      (areHermitianCongruent_even_add_odd (E := E) (σ := σ) m₁ m₂)
  obtain ⟨γ, hγ_mem, hγ_char⟩ := exists_unitary_of_areHermitianCongruent hcong hγ_re
  refine ⟨γ, hγ_mem, ?_⟩
  rw [hγ_char]
  change (Matrix.reindex e e (γbd : Matrix (Fin (2 * m₁ + (2 * m₂ + 1)))
    (Fin (2 * m₁ + (2 * m₂ + 1))) E)).charpoly = P₁ * P₂
  rw [Matrix.charpoly_reindex, hγbd_char, hc₁, hc₂]

private lemma combine_odd_odd {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {m₁ m₂ : ℕ}
    {P₁ P₂ : E[X]}
    {γ₁ : GL (Fin (2 * m₁ + 1)) E}
    (hγ₁ : γ₁ ∈ BruhatTits.unitaryGroup σ.toRingHom
      (oddQuasiSplitHermitian E σ.toRingHom m₁ 1 (map_one _) one_ne_zero).mat)
    (hc₁ : (γ₁ : Matrix (Fin (2 * m₁ + 1)) (Fin (2 * m₁ + 1)) E).charpoly = P₁)
    {γ₂ : GL (Fin (2 * m₂ + 1)) E}
    (hγ₂ : γ₂ ∈ BruhatTits.unitaryGroup σ.toRingHom
      (oddQuasiSplitHermitian E σ.toRingHom m₂ 1 (map_one _) one_ne_zero).mat)
    (hc₂ : (γ₂ : Matrix (Fin (2 * m₂ + 1)) (Fin (2 * m₂ + 1)) E).charpoly = P₂) :
    ∃ γ ∈ BruhatTits.unitaryGroup σ.toRingHom (splitHyperbolicHermitian E σ.toRingHom
        (m₁ + m₂ + 1)).mat,
      (γ : Matrix (Fin (2 * (m₁ + m₂ + 1))) (Fin (2 * (m₁ + m₂ + 1))) E).charpoly = P₁ * P₂ := by
  have hs : σ.toRingHom ((-1 : Eˣ) : E) = ((-1 : Eˣ) : E) := by simp
  obtain ⟨γ₂', hγ₂'_mem, hγ₂'_char⟩ :=
    exists_unitary_odd_scale m₂ (map_one σ.toRingHom) one_ne_zero (-1) hs hγ₂
  have hH_neg := oddQuasiSplitHermitian_eq_of_eq (E := E) (σ := σ.toRingHom) (k := m₂)
    (by rw [map_mul, hs, map_one]) (mul_ne_zero (-1 : Eˣ).ne_zero one_ne_zero)
    (by simp) (neg_ne_zero.mpr one_ne_zero) (by simp)
  rw [hH_neg] at hγ₂'_mem
  let γbd := blockDiagGL E (2 * m₁ + 1) (2 * m₂ + 1) (γ₁, γ₂')
  obtain ⟨hγbd_mem, hγbd_char⟩ := blockDiag_mem_unitaryGroup hγ₁ hγ₂'_mem
  let e : Fin ((2 * m₁ + 1) + (2 * m₂ + 1)) ≃ Fin (2 * (m₁ + m₂ + 1)) := finCongr (by omega)
  have hγ_re := reindex_mem_unitaryGroup e hγbd_mem
  have hcong :=
    (equivalence_areHermitianCongruent σ.toRingHom _).symm
      (areHermitianCongruent_odd_pair F E hσ m₁ m₂)
  obtain ⟨γ, hγ_mem, hγ_char⟩ := exists_unitary_of_areHermitianCongruent hcong hγ_re
  refine ⟨γ, hγ_mem, ?_⟩
  rw [hγ_char]
  change (Matrix.reindex e e (γbd : Matrix (Fin ((2 * m₁ + 1) + (2 * m₂ + 1)))
    (Fin ((2 * m₁ + 1) + (2 * m₂ + 1))) E)).charpoly = P₁ * P₂
  rw [Matrix.charpoly_reindex, hγbd_char, hc₁, hγ₂'_char, hc₂]

/-- **Normal-form realization theorem**: over any separable quadratic extension $E / F$ with
nontrivial automorphism $\sigma \ne 1$, every separable $\sigma$-self-reciprocal polynomial
$P \in E[X]$ of degree $n$ is the characteristic polynomial of an element of the quasi-split
unitary group $U(\sigma, H_n)$ in hyperbolic normal form ($\mathbb{H}^k$ for $n = 2k$ and
$\mathbb{H}^k \oplus \langle 1 \rangle$ for $n = 2k + 1$). -/
theorem exists_unitary_charpoly_eq_normalForm (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n : ℕ} {P : E[X]}
    (hP : IsSigmaSelfReciprocal σ.toRingHom n P) (hPsep : P.Separable) :
    (∀ k : ℕ, n = 2 * k →
      ∃ γ ∈ BruhatTits.unitaryGroup σ.toRingHom (splitHyperbolicHermitian E σ.toRingHom k).mat,
        (γ : Matrix (Fin (2 * k)) (Fin (2 * k)) E).charpoly = P) ∧
    (∀ k : ℕ, n = 2 * k + 1 →
      ∃ γ ∈ BruhatTits.unitaryGroup σ.toRingHom
          (oddQuasiSplitHermitian E σ.toRingHom k 1 (map_one _) one_ne_zero).mat,
        (γ : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) E).charpoly = P) := by
  induction n using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP.1 hP.2.1
      constructor
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        refine ⟨1, (BruhatTits.unitaryGroup σ.toRingHom _).one_mem, ?_⟩
        rw [Units.val_one, Matrix.charpoly_one, Fintype.card_fin, mul_zero, pow_zero, hP1]
      · intro k hk; omega
    · have hP_nu : ¬IsUnit P :=
        Polynomial.not_isUnit_of_natDegree_pos P (by rw [hP.2.1]; exact hn)
      obtain ⟨Q, hQm, hQirr, hQdvd⟩ := Polynomial.exists_monic_irreducible_factor P hP_nu
      have hQ_pos : 0 < Q.natDegree := hQirr.natDegree_pos
      have hQsep : Q.Separable := hPsep.of_dvd hQdvd
      have hQ0 : Q.coeff 0 ≠ 0 := fun h0 ↦ by
        rcases hQdvd with ⟨T, rfl⟩
        exact hP.2.2.1 (by rw [Polynomial.mul_coeff_zero, h0, zero_mul])
      have hσσ : Function.Involutive σ.toRingHom := fun e ↦
        DFunLike.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self F E σ) e
      by_cases heq : sigmaDualPoly σ.toRingHom Q = Q
      · rcases hQdvd with ⟨R, hPR⟩
        have hQ_ssr : IsSigmaSelfReciprocal σ.toRingHom Q.natDegree Q :=
          isSigmaSelfReciprocal_of_sigmaDualPoly_eq σ.toRingHom hQm hQ0 heq
        have hR_ssr : IsSigmaSelfReciprocal σ.toRingHom (n - Q.natDegree) R :=
          IsSigmaSelfReciprocal.of_mul_left (hPR ▸ hP) hQ_ssr
        have hRsep : R.Separable := hPsep.of_dvd ⟨Q, by rw [mul_comm, hPR]⟩
        have hQ_le : Q.natDegree ≤ n := by
          have h := Polynomial.natDegree_mul hQm.ne_zero hR_ssr.1.ne_zero
          rw [← hPR, hP.2.1] at h
          omega
        have hR_lt : n - Q.natDegree < n := by omega
        have ihR := ih (n - Q.natDegree) hR_lt hR_ssr hRsep
        have hQ_real := realize_self_dual_unitary F E hσ hQm hQirr hQsep hQ0 heq
        rcases Nat.even_or_odd' Q.natDegree with ⟨m₁, hm₁ | hm₁⟩
        · obtain ⟨γQ, hγQ_mem, hγQ_char⟩ := hQ_real.1 m₁ hm₁
          constructor
          · intro k hk
            obtain ⟨m₂, rfl⟩ := Nat.exists_eq_add_of_le (by omega : m₁ ≤ k)
            obtain ⟨γR, hγR_mem, hγR_char⟩ := ihR.1 m₂ (by omega)
            rw [hPR]
            exact combine_split_split hγQ_mem hγQ_char hγR_mem hγR_char
          · intro k hk
            obtain ⟨m₂, rfl⟩ := Nat.exists_eq_add_of_le (by omega : m₁ ≤ k)
            obtain ⟨γR, hγR_mem, hγR_char⟩ := ihR.2 m₂ (by omega)
            rw [hPR]
            exact combine_split_odd hγQ_mem hγQ_char hγR_mem hγR_char
        · obtain ⟨γQ, hγQ_mem, hγQ_char⟩ := hQ_real.2 m₁ hm₁
          constructor
          · intro k hk
            obtain ⟨m₂, hk_eq⟩ : ∃ m₂, m₁ + m₂ + 1 = k := ⟨k - m₁ - 1, by omega⟩
            subst hk_eq
            obtain ⟨γR, hγR_mem, hγR_char⟩ := ihR.2 m₂ (by omega)
            rw [hPR]
            exact combine_odd_odd hσ hγQ_mem hγQ_char hγR_mem hγR_char
          · intro k hk
            obtain ⟨m₂, hk_eq⟩ : ∃ m₂, m₂ + m₁ = k := ⟨k - m₁, by omega⟩
            subst hk_eq
            obtain ⟨γR, hγR_mem, hγR_char⟩ := ihR.1 m₂ (by omega)
            rw [hPR, mul_comm Q R]
            exact combine_split_odd hγR_mem hγR_char hγQ_mem hγQ_char
      · let S := sigmaDualPoly σ.toRingHom Q
        have hSm : S.Monic := sigmaDualPoly_monic σ.toRingHom hQ0
        have hSirr : Irreducible S := sigmaDualPoly_irreducible hσσ hQm hQirr hQ0
        have hSdvd : S ∣ P := sigmaDualPoly_dvd hσσ hP hQdvd
        have hcop : IsCoprime Q S := hQirr.coprime_iff_not_dvd.mpr fun h ↦
          heq (Polynomial.eq_of_monic_of_associated hSm hQm (hQirr.associated_of_dvd hSirr h).symm)
        obtain ⟨R, hPR⟩ := hcop.mul_dvd hQdvd hSdvd
        have hQS_ssr : IsSigmaSelfReciprocal σ.toRingHom (2 * Q.natDegree) (Q * S) :=
          isSigmaSelfReciprocal_mul_sigmaDualPoly hσσ hQm hQ0
        have hR_ssr : IsSigmaSelfReciprocal σ.toRingHom (n - 2 * Q.natDegree) R :=
          IsSigmaSelfReciprocal.of_mul_left (hPR ▸ hP) hQS_ssr
        have hRsep : R.Separable := hPsep.of_dvd ⟨Q * S, by rw [mul_comm, hPR]⟩
        have hQS_le : 2 * Q.natDegree ≤ n := by
          have h := Polynomial.natDegree_mul hQS_ssr.1.ne_zero hR_ssr.1.ne_zero
          rw [← hPR, hP.2.1, hQS_ssr.2.1] at h
          omega
        have hR_lt : n - 2 * Q.natDegree < n := by omega
        have ihR := ih (n - 2 * Q.natDegree) hR_lt hR_ssr hRsep
        obtain ⟨γQ, hγQ_mem, hγQ_char⟩ := realize_conjugate_pair_unitary hσσ hQm hQ0
        constructor
        · intro k hk
          obtain ⟨m₂, rfl⟩ := Nat.exists_eq_add_of_le (by omega : Q.natDegree ≤ k)
          obtain ⟨γR, hγR_mem, hγR_char⟩ := ihR.1 m₂ (by omega)
          rw [hPR]
          exact combine_split_split hγQ_mem hγQ_char hγR_mem hγR_char
        · intro k hk
          obtain ⟨m₂, rfl⟩ := Nat.exists_eq_add_of_le (by omega : Q.natDegree ≤ k)
          obtain ⟨γR, hγR_mem, hγR_char⟩ := ihR.2 m₂ (by omega)
          rw [hPR]
          exact combine_split_odd hγQ_mem hγQ_char hγR_mem hγR_char

end Realization

end UnitaryEndoscopy
