/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.FieldTheory.FunctionField.GoppaCode
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
public import TauCeti.FieldTheory.FunctionField.Consequences.WeierstrassGaps

import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc

/-!
# Multi-Point Weierstrass Semigroups, Pure Gaps, and Goppa Minimum-Distance Bounds

For an algebraic function field `F / k` and a finite family of places `Q : ι → Place k F`, we
define the multi-point divisor `multiPointDivisor Q a = ∑ i, a i • Q_i`, the multi-point
Weierstrass semigroup (`IsWeierstrassTuple`), multi-point Weierstrass gaps (`IsMultiPointGap`),
and pure gaps (`IsPureGap`, Homma–Kim 2001; Carvalho–Torres 2005). We prove subset restriction of
pure gaps, the consecutive pure-gap box theorem for Riemann–Roch spaces, and the Carvalho–Torres
(2005, Theorem 3.4) minimum Hamming distance bound for differential algebraic-geometry Goppa codes
`TauCeti.Divisor.goppaDiffCode`, all proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.PureGap.multiPointDivisor`: multi-point divisor
  `∑ i : ι, a i • WeilDivisor.ofPoint (Q i)`.
- `PaperLib.PureGap.IsWeierstrassTuple`: multi-point Weierstrass pole tuples at `Q`.
- `PaperLib.PureGap.IsMultiPointGap`: multi-point Weierstrass gaps at `Q`.
- `PaperLib.PureGap.IsPureGap`: pure gaps at several places `Q`.

## Main results

- `PaperLib.PureGap.dim_sub_ofPoint_lt_of_isWeierstrassTuple`,
  `PaperLib.PureGap.isMultiPointGap_of_exists_dim_eq`: dimension-jump characterization for
  multi-point Weierstrass pole tuples and gaps.
- `PaperLib.PureGap.IsPureGap.comp_injective`, `PaperLib.PureGap.IsPureGap.isGap`,
  `PaperLib.PureGap.one_le_genus_of_isPureGap`: subset restriction of pure gaps (Carvalho–Torres
  2005, Lemma 2.5), single-place gap specialization, and positive genus consequence.
- `PaperLib.PureGap.riemannRochSpace_eq_of_forall_Icc_isPureGap`: consecutive pure-gap box
  equality `L(∑ i, b_i Q_i) = L(∑ i, (a_i - 1) Q_i)` (Carvalho–Torres 2005, Lemma 3.2).
- `PaperLib.PureGap.degree_sub_two_mul_genus_sub_two_add_le_hammingNorm_of_mem_goppaDiffCode`,
  `PaperLib.PureGap.degree_sub_two_mul_genus_sub_two_add_le_hammingMinDist_goppaDiffCode`,
  `PaperLib.PureGap.degree_sub_two_mul_genus_sub_two_add_le_hammingMinDist_goppaDiffCode_of_lt`:
  Carvalho–Torres (2005, Theorem 3.4) weight and minimum Hamming distance bounds for
  `TauCeti.Divisor.goppaDiffCode`.
- `PaperLib.PureGap.not_isPureGap_ratFunc`, `PaperLib.PureGap.isWeierstrassTuple_one_one_ratFunc`,
  `PaperLib.PureGap.isPureGap_weierstrassCurveInfinity`: domain-authentic theorems on `RatFunc k`
  and at the place at infinity of an affine elliptic Weierstrass curve `W`.

## References

- M. Homma and S. J. Kim, *Goppa codes with Weierstrass pairs*, J. Pure Appl. Algebra 162 (2001),
  no. 2–3, 273–290, doi:10.1016/s0022-4049(00)00134-1.
- C. Carvalho and F. Torres, *On Goppa codes and Weierstrass gaps at several points*, Des. Codes
  Cryptogr. 35 (2005), no. 2, 211–225, doi:10.1007/s10623-005-6403-4.
- H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  254, Springer, Berlin, 2009, doi:10.1007/978-3-540-76878-4.

## Tags

function field, Weierstrass semigroup, pure gap, Goppa code, Riemann-Roch, minimum distance
-/

public section

namespace PaperLib.PureGap

open scoped WithZero
open TauCeti TauCeti.AlgebraicGeometry Polynomial

/-! ### Multi-point divisors, Weierstrass semigroups, and pure gaps -/

section PlaceTheory

open TauCeti.Place

section MultiPointDivisor

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]

/-- The **multi-point divisor** `∑ i : ι, a i • Q_i` supported on a finite family of places
`Q : ι → Place k F`. -/
noncomputable def multiPointDivisor (Q : ι → Place k F) (a : ι → ℤ) : Divisor k F :=
  ∑ i : ι, a i • WeilDivisor.ofPoint (Q i)

/-- Definitional formula for `PureGap.multiPointDivisor`. -/
theorem multiPointDivisor_def (Q : ι → Place k F) (a : ι → ℤ) :
    multiPointDivisor Q a = ∑ i : ι, a i • WeilDivisor.ofPoint (Q i) := (rfl)

/-- For an injective family `Q : ι → Place k F`, `(multiPointDivisor Q a).coeff (Q i) = a i`. -/
@[simp]
theorem coeff_multiPointDivisor_apply {Q : ι → Place k F} (hQ : Function.Injective Q)
    (a : ι → ℤ) (i : ι) : (multiPointDivisor Q a).coeff (Q i) = a i := by
  rw [multiPointDivisor_def, WeilDivisor.coeff, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · change (a i • WeilDivisor.ofPoint (Q i)).coeff (Q i) = a i
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
  · exact fun j _ hji ↦ by
      change (a j • WeilDivisor.ofPoint (Q j)).coeff (Q i) = 0
      rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hQ.ne hji.symm), mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- At any place `P` outside the range of `Q`, `(multiPointDivisor Q a).coeff P = 0`. -/
theorem coeff_multiPointDivisor_of_forall_ne {Q : ι → Place k F} (a : ι → ℤ) {P : Place k F}
    (hP : ∀ i, P ≠ Q i) : (multiPointDivisor Q a).coeff P = 0 := by
  rw [multiPointDivisor_def, WeilDivisor.coeff, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [← WeilDivisor.coeff, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hP i),
      mul_zero]

/-- Degree of a multi-point divisor `∑ i, a i • Q_i`. -/
theorem degree_multiPointDivisor (Q : ι → Place k F) (a : ι → ℤ) :
    Divisor.degree (multiPointDivisor Q a) = ∑ i : ι, a i * ((Q i).degree : ℤ) := by
  rw [multiPointDivisor_def, map_sum]
  simp [Divisor.degree_zsmul, Divisor.degree_ofPoint]

/-- Degree of a multi-point divisor supported on rational places (`(Q i).degree = 1`). -/
theorem degree_multiPointDivisor_of_degree_eq_one {Q : ι → Place k F} (hQ : ∀ i, (Q i).degree = 1)
    (a : ι → ℤ) : Divisor.degree (multiPointDivisor Q a) = ∑ i : ι, a i := by
  simp [degree_multiPointDivisor, hQ]

/-- The zero multi-point divisor vanishes. -/
@[simp]
theorem multiPointDivisor_zero (Q : ι → Place k F) : multiPointDivisor Q 0 = 0 := by
  simp [multiPointDivisor_def]

/-- Multi-point divisors are additive in the multiplicity vector `a : ι → ℤ`. -/
theorem multiPointDivisor_add (Q : ι → Place k F) (a b : ι → ℤ) :
    multiPointDivisor Q (a + b) = multiPointDivisor Q a + multiPointDivisor Q b := by
  simp [multiPointDivisor_def, add_smul, Finset.sum_add_distrib]

/-- Multi-point divisors respect subtraction of multiplicity vectors. -/
theorem multiPointDivisor_sub (Q : ι → Place k F) (a b : ι → ℤ) :
    multiPointDivisor Q (a - b) = multiPointDivisor Q a - multiPointDivisor Q b := by
  simp [multiPointDivisor_def, sub_smul, Finset.sum_sub_distrib]

/-- A multi-point divisor with nonnegative coefficients is effective
(`0 ≤ multiPointDivisor Q a`). -/
theorem multiPointDivisor_nonneg {Q : ι → Place k F} {a : ι → ℤ} (ha : ∀ i, 0 ≤ a i) :
    0 ≤ multiPointDivisor Q a := by
  rw [multiPointDivisor_def]
  exact Finset.sum_nonneg fun i _ ↦ zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (ha i)

/-- Monotonicity of `multiPointDivisor Q` in the multiplicity vector. -/
theorem multiPointDivisor_mono {Q : ι → Place k F} {a b : ι → ℤ} (hab : ∀ i, a i ≤ b i) :
    multiPointDivisor Q a ≤ multiPointDivisor Q b := by
  have h : 0 ≤ multiPointDivisor Q (b - a) :=
    multiPointDivisor_nonneg fun i ↦ sub_nonneg.mpr (hab i)
  rw [multiPointDivisor_sub] at h
  exact sub_nonneg.mp h

end MultiPointDivisor

section WeierstrassTuple

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]

/-- A tuple `a : ι → ℕ` belongs to the **multi-point Weierstrass semigroup** at
`Q : ι → Place k F` when there exists a nonzero function `z ∈ Fˣ` whose pole divisor equals
`∑ i, a i • Q_i`. -/
def IsWeierstrassTuple (hF : IsFunctionField k F) (Q : ι → Place k F) (a : ι → ℕ) : Prop :=
  ∃ z : Fˣ, Divisor.poles hF z = multiPointDivisor Q (fun i ↦ (a i : ℤ))

/-- Definitional characterization of `PaperLib.PureGap.IsWeierstrassTuple`. -/
theorem isWeierstrassTuple_iff (hF : IsFunctionField k F) (Q : ι → Place k F) (a : ι → ℕ) :
    IsWeierstrassTuple hF Q a ↔
      ∃ z : Fˣ, Divisor.poles hF z = multiPointDivisor Q (fun i ↦ (a i : ℤ)) := Iff.rfl

/-- The zero tuple `0 : ι → ℕ` always belongs to the multi-point Weierstrass semigroup. -/
theorem isWeierstrassTuple_zero (hF : IsFunctionField k F) (Q : ι → Place k F) :
    IsWeierstrassTuple hF Q 0 := by
  refine ⟨1, WeilDivisor.ext fun P ↦ ?_⟩
  have hzero : multiPointDivisor Q (fun i ↦ ((0 : ι → ℕ) i : ℤ)) = 0 := by
    simp [multiPointDivisor_def]
  change (Divisor.poles hF 1).coeff P =
    (multiPointDivisor Q (fun i ↦ ((0 : ι → ℕ) i : ℤ))).coeff P
  rw [Divisor.coeff_poles, hzero, WeilDivisor.coeff_zero]
  simp

/-- On a singleton index type `[Unique ι]`, `IsWeierstrassTuple` reduces to
`Place.IsPoleNumber`. -/
theorem isWeierstrassTuple_unique [Unique ι] (hF : IsFunctionField k F) (Q : ι → Place k F)
    (a : ι → ℕ) : (Q default).IsPoleNumber (a default) ↔ IsWeierstrassTuple hF Q a := by
  constructor
  · intro h
    obtain ⟨x, hx0, hord, hother⟩ := (isPoleNumber_iff (Q default) (a default)).mp h
    refine ⟨Units.mk0 x hx0, ?_⟩
    rw [Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg hF hord hother,
      multiPointDivisor_def, Fintype.sum_unique]
  · rintro ⟨z, hz⟩
    by_cases ha0 : a default = 0
    · rw [ha0]; exact isPoleNumber_zero (Q default)
    · have hapos : 0 < a default := Nat.pos_of_ne_zero ha0
      rw [isPoleNumber_iff]
      refine ⟨(z : F), z.ne_zero, ?_, ?_⟩
      · have hcoeff : (Divisor.poles hF z).coeff (Q default) =
            (multiPointDivisor Q (fun i ↦ (a i : ℤ))).coeff (Q default) := by rw [hz]
        rw [Divisor.coeff_poles,
          coeff_multiPointDivisor_apply (Function.injective_of_subsingleton Q)] at hcoeff
        omega
      · intro P hP
        have hcoeff : (Divisor.poles hF z).coeff P =
            (multiPointDivisor Q (fun i ↦ (a i : ℤ))).coeff P := by rw [hz]
        rw [Divisor.coeff_poles, coeff_multiPointDivisor_of_forall_ne _ fun i ↦ by
          rwa [Unique.eq_default i]] at hcoeff
        omega

/-- Forward dimension jump: if `a` is a multi-point Weierstrass pole tuple at an injective family
`Q : ι → Place k F`, then subtracting any `Q j` strictly decreases `ℓ(∑ i, a_i Q_i)`. -/
theorem dim_sub_ofPoint_lt_of_isWeierstrassTuple {hF : IsFunctionField k F}
    {Q : ι → Place k F} (hQ : Function.Injective Q) {a : ι → ℕ}
    (ha : IsWeierstrassTuple hF Q a) (j : ι) :
    (multiPointDivisor Q (fun i ↦ (a i : ℤ)) - WeilDivisor.ofPoint (Q j)).dim <
      (multiPointDivisor Q (fun i ↦ (a i : ℤ))).dim := by
  let D := multiPointDivisor Q (fun i ↦ (a i : ℤ))
  change (D - WeilDivisor.ofPoint (Q j)).dim < D.dim
  have hle : riemannRochSpace (D - WeilDivisor.ofPoint (Q j)) ≤ riemannRochSpace D :=
    riemannRochSpace_mono (sub_le_self _ (WeilDivisor.ofPoint_nonneg _))
  have hfin : FiniteDimensional k (riemannRochSpace D) := finiteDimensional_riemannRochSpace hF D
  have hdim_le : (D - WeilDivisor.ofPoint (Q j)).dim ≤ D.dim := by
    rw [Divisor.dim_def, Divisor.dim_def]
    exact Submodule.finrank_mono hle
  refine lt_of_le_of_ne hdim_le fun heq ↦ ?_
  rw [Divisor.dim_def, Divisor.dim_def] at heq
  have hsp : riemannRochSpace (D - WeilDivisor.ofPoint (Q j)) = riemannRochSpace D :=
    Submodule.eq_of_le_of_finrank_eq hle heq
  by_cases haj : a j = 0
  · have h1 : (1 : F) ∈ riemannRochSpace D :=
      one_mem_riemannRochSpace_iff.mpr (multiPointDivisor_nonneg fun i ↦ Nat.cast_nonneg _)
    rw [← hsp, one_mem_riemannRochSpace_iff] at h1
    have hc : (0 : Divisor k F).coeff (Q j) ≤ (D - WeilDivisor.ofPoint (Q j)).coeff (Q j) :=
      h1 (Q j)
    dsimp only [D] at hc
    rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_sub, coeff_multiPointDivisor_apply hQ,
      WeilDivisor.coeff_ofPoint_self, haj, Nat.cast_zero] at hc
    omega
  · obtain ⟨z, hz⟩ := ha
    have hzD : (z : F) ∈ riemannRochSpace D := by
      rw [mem_riemannRochSpace_iff]
      intro P
      dsimp only [D]
      rw [← hz, Divisor.coeff_poles, P.valuation_eq_exp_neg_ord z.ne_zero]
      exact WithZero.exp_le_exp.mpr (le_max_left _ _)
    rw [← hsp, mem_riemannRochSpace_iff] at hzD
    have hval := hzD (Q j)
    have hcoeff : (Divisor.poles hF z).coeff (Q j) = D.coeff (Q j) := by rw [hz]
    rw [Divisor.coeff_poles, coeff_multiPointDivisor_apply hQ] at hcoeff
    have hord : (Q j).ord (z : F) = -(a j : ℤ) := by omega
    rw [(Q j).valuation_eq_exp_neg_ord z.ne_zero, hord, neg_neg, WeilDivisor.coeff_sub,
      coeff_multiPointDivisor_apply hQ, WeilDivisor.coeff_ofPoint_self,
      WithZero.exp_le_exp] at hval
    omega

/-- A tuple `a : ι → ℕ` is a **multi-point Weierstrass gap** at `Q` if it does not belong to the
multi-point Weierstrass semigroup at `Q`. -/
def IsMultiPointGap (hF : IsFunctionField k F) (Q : ι → Place k F) (a : ι → ℕ) : Prop :=
  ¬ IsWeierstrassTuple hF Q a

/-- Definitional characterization of `PaperLib.PureGap.IsMultiPointGap`. -/
@[simp]
theorem isMultiPointGap_iff (hF : IsFunctionField k F) (Q : ι → Place k F) (a : ι → ℕ) :
    IsMultiPointGap hF Q a ↔ ¬ IsWeierstrassTuple hF Q a := Iff.rfl

/-- If `ℓ(∑ i, a_i Q_i) = ℓ(∑ i, a_i Q_i - Q_j)` for some `j`, then `a` is a multi-point
Weierstrass gap at `Q`. -/
theorem isMultiPointGap_of_exists_dim_eq {hF : IsFunctionField k F} {Q : ι → Place k F}
    (hQ : Function.Injective Q) {a : ι → ℕ}
    (h : ∃ j : ι, (multiPointDivisor Q (fun i ↦ (a i : ℤ))).dim =
      (multiPointDivisor Q (fun i ↦ (a i : ℤ)) - WeilDivisor.ofPoint (Q j)).dim) :
    IsMultiPointGap hF Q a := fun ha ↦ by
  obtain ⟨j, hj⟩ := h
  exact absurd hj (Nat.ne_of_gt (dim_sub_ofPoint_lt_of_isWeierstrassTuple hQ ha j))

/-- On a singleton index type `[Unique ι]`, `IsMultiPointGap` reduces to `Place.IsGap`. -/
theorem isMultiPointGap_unique [Unique ι] (hF : IsFunctionField k F) (Q : ι → Place k F)
    (a : ι → ℕ) : (Q default).IsGap (a default) ↔ IsMultiPointGap hF Q a := by
  rw [isGap_iff_not_isPoleNumber, isMultiPointGap_iff, isWeierstrassTuple_unique]

end WeierstrassTuple

section PureGap

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]

/-- A tuple `a : ι → ℕ` is a **pure gap** at `Q : ι → Place k F` (Homma–Kim 2001;
Carvalho–Torres 2005, Definition 3.1) if `ℓ(∑ i, a_i Q_i) = ℓ(∑ i, a_i Q_i - Q_j)` holds for
every `j : ι`. -/
def IsPureGap (Q : ι → Place k F) (a : ι → ℕ) : Prop :=
  ∀ j : ι, (multiPointDivisor Q (fun i ↦ (a i : ℤ))).dim =
    (multiPointDivisor Q (fun i ↦ (a i : ℤ)) - WeilDivisor.ofPoint (Q j)).dim

/-- Definitional characterization of `PaperLib.PureGap.IsPureGap`. -/
theorem isPureGap_iff (Q : ι → Place k F) (a : ι → ℕ) :
    IsPureGap Q a ↔ ∀ j : ι, (multiPointDivisor Q (fun i ↦ (a i : ℤ))).dim =
      (multiPointDivisor Q (fun i ↦ (a i : ℤ)) - WeilDivisor.ofPoint (Q j)).dim := Iff.rfl

/-- Subspace equality `L(∑ i, a_i Q_i - Q_j) = L(∑ i, a_i Q_i)` for a pure gap `a`. -/
theorem IsPureGap.riemannRochSpace_sub_ofPoint_eq {Q : ι → Place k F} {a : ι → ℕ}
    (ha : IsPureGap Q a) (hF : IsFunctionField k F) (j : ι) :
    riemannRochSpace (multiPointDivisor Q (fun i ↦ (a i : ℤ)) - WeilDivisor.ofPoint (Q j)) =
      riemannRochSpace (multiPointDivisor Q (fun i ↦ (a i : ℤ))) := by
  have hfin : FiniteDimensional k (riemannRochSpace (multiPointDivisor Q (fun i ↦ (a i : ℤ)))) :=
    finiteDimensional_riemannRochSpace hF _
  have hdim := (ha j).symm
  rw [Divisor.dim_def, Divisor.dim_def] at hdim
  exact Submodule.eq_of_le_of_finrank_eq
    (riemannRochSpace_mono (sub_le_self _ (WeilDivisor.ofPoint_nonneg _))) hdim

/-- Every coordinate of a pure gap `a` at an injective family `Q` satisfies `1 ≤ a j`. -/
theorem IsPureGap.one_le {Q : ι → Place k F} {a : ι → ℕ} (ha : IsPureGap Q a)
    (hF : IsFunctionField k F) (hQ : Function.Injective Q) (j : ι) : 1 ≤ a j := by
  refine Nat.one_le_iff_ne_zero.mpr fun haj ↦ ?_
  have h1 : (1 : F) ∈ riemannRochSpace (multiPointDivisor Q (fun i ↦ (a i : ℤ))) :=
    one_mem_riemannRochSpace_iff.mpr (multiPointDivisor_nonneg fun i ↦ Nat.cast_nonneg _)
  rw [← ha.riemannRochSpace_sub_ofPoint_eq hF j, one_mem_riemannRochSpace_iff] at h1
  have hc : (0 : Divisor k F).coeff (Q j) ≤
      (multiPointDivisor Q (fun i ↦ (a i : ℤ)) - WeilDivisor.ofPoint (Q j)).coeff (Q j) :=
    h1 (Q j)
  rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_sub, coeff_multiPointDivisor_apply hQ,
    WeilDivisor.coeff_ofPoint_self, haj, Nat.cast_zero] at hc
  omega

/-- When `ι` is nonempty and `Q` is injective, every pure gap is a multi-point Weierstrass gap. -/
theorem IsPureGap.isMultiPointGap [Nonempty ι] {Q : ι → Place k F} {a : ι → ℕ}
    (ha : IsPureGap Q a) (hF : IsFunctionField k F) (hQ : Function.Injective Q) :
    IsMultiPointGap hF Q a := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  exact isMultiPointGap_of_exists_dim_eq hQ ⟨j, ha j⟩

/-- On a singleton index type `[Unique ι]`, `IsPureGap Q a` is equivalent to
`(Q default).IsGap (a default)`. -/
theorem isPureGap_unique [Unique ι] (hF : IsFunctionField k F) (Q : ι → Place k F) (a : ι → ℕ) :
    IsPureGap Q a ↔ (Q default).IsGap (a default) := by
  constructor
  · intro ha
    have hpos : 0 < a default :=
      ha.one_le hF (Function.injective_of_subsingleton Q) default
    rw [isGap_iff_dim_eq hF _ hpos]
    convert ha default using 2
    · simp [multiPointDivisor_def]
    · simp only [multiPointDivisor_def, Fintype.sum_unique, Nat.cast_sub hpos, Nat.cast_one,
        sub_smul, one_smul]
  · intro h
    have hpos : 0 < a default := Nat.pos_of_ne_zero fun h0 ↦ not_isGap_zero _ (h0 ▸ h)
    rw [isGap_iff_dim_eq hF _ hpos] at h
    intro j
    rw [Unique.eq_default j]
    convert h using 2
    · simp [multiPointDivisor_def]
    · simp only [multiPointDivisor_def, Fintype.sum_unique, Nat.cast_sub hpos, Nat.cast_one,
        sub_smul, one_smul]

/-- Specialization of `isPureGap_unique` to `Fin 1`. -/
theorem isPureGap_fin_one_iff (hF : IsFunctionField k F) (Q : Fin 1 → Place k F)
    (a : Fin 1 → ℕ) : IsPureGap Q a ↔ (Q 0).IsGap (a 0) :=
  isPureGap_unique hF Q a

/-- Permutation invariance of `IsPureGap` under reindexing by an equivalence `e : κ ≃ ι`. -/
theorem isPureGap_comp_equiv {κ : Type*} [Fintype κ] (Q : ι → Place k F) (a : ι → ℕ)
    (e : κ ≃ ι) : IsPureGap (Q ∘ e) (a ∘ e) ↔ IsPureGap Q a := by
  have hdiv : multiPointDivisor (Q ∘ e) (fun j ↦ (a (e j) : ℤ)) =
      multiPointDivisor Q (fun i ↦ (a i : ℤ)) :=
    e.sum_comp fun i ↦ (a i : ℤ) • WeilDivisor.ofPoint (Q i)
  simp only [isPureGap_iff, Function.comp_apply, hdiv]
  exact ⟨fun h i ↦ by simpa using h (e.symm i), fun h j ↦ h (e j)⟩

/-- **Restriction of pure gaps to subsets of places** (Carvalho–Torres 2005, Lemma 2.5): if `a` is
a pure gap at an injective family `Q : ι → Place k F` and `σ : κ → ι` is injective, then `a ∘ σ`
is a pure gap at `Q ∘ σ`. -/
theorem IsPureGap.comp_injective {κ : Type*} [Fintype κ] {Q : ι → Place k F} {a : ι → ℕ}
    (ha : IsPureGap Q a) (hF : IsFunctionField k F) (hQ : Function.Injective Q)
    {σ : κ → ι} (hσ : Function.Injective σ) : IsPureGap (Q ∘ σ) (a ∘ σ) := by
  let Dκ := multiPointDivisor (Q ∘ σ) (fun l ↦ (a (σ l) : ℤ))
  let Dι := multiPointDivisor Q (fun i ↦ (a i : ℤ))
  have hle_div : Dκ ≤ Dι := by
    intro P
    change Dκ.coeff P ≤ Dι.coeff P
    by_cases hP : ∃ l : κ, Q (σ l) = P
    · obtain ⟨l, rfl⟩ := hP
      change (multiPointDivisor (Q ∘ σ) (fun l ↦ (a (σ l) : ℤ))).coeff ((Q ∘ σ) l) ≤
        (multiPointDivisor Q (fun i ↦ (a i : ℤ))).coeff (Q (σ l))
      rw [coeff_multiPointDivisor_apply (hQ.comp hσ) _ l,
        coeff_multiPointDivisor_apply hQ _ (σ l)]
    · push Not at hP
      have hcκ : Dκ.coeff P = 0 :=
        coeff_multiPointDivisor_of_forall_ne _ fun l ↦ (hP l).symm
      rw [hcκ]
      exact multiPointDivisor_nonneg (fun i ↦ Nat.cast_nonneg _) P
  intro k₀
  dsimp only [Function.comp_apply]
  change Dκ.dim = (Dκ - WeilDivisor.ofPoint (Q (σ k₀))).dim
  have hsub_le : riemannRochSpace (Dκ - WeilDivisor.ofPoint (Q (σ k₀))) ≤ riemannRochSpace Dκ :=
    riemannRochSpace_mono (sub_le_self _ (WeilDivisor.ofPoint_nonneg _))
  have hfin : FiniteDimensional k (riemannRochSpace Dκ) :=
    finiteDimensional_riemannRochSpace hF Dκ
  have hdim_le : (Dκ - WeilDivisor.ofPoint (Q (σ k₀))).dim ≤ Dκ.dim := by
    rw [Divisor.dim_def, Divisor.dim_def]
    exact Submodule.finrank_mono hsub_le
  refine le_antisymm ?_ hdim_le
  by_contra hlt
  push Not at hlt
  rw [Divisor.dim_def, Divisor.dim_def] at hlt
  have hne_sp : riemannRochSpace (Dκ - WeilDivisor.ofPoint (Q (σ k₀))) ≠ riemannRochSpace Dκ :=
    fun h ↦ lt_irrefl _ (h ▸ hlt)
  have hnot_le : ¬ riemannRochSpace Dκ ≤ riemannRochSpace (Dκ - WeilDivisor.ofPoint (Q (σ k₀))) :=
    fun h ↦ hne_sp (le_antisymm hsub_le h)
  obtain ⟨z, hzκ, hzsub⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  have hord := Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint hzκ hzsub
  have hzι : z ∈ riemannRochSpace Dι := riemannRochSpace_mono hle_div hzκ
  rw [← ha.riemannRochSpace_sub_ofPoint_eq hF (σ k₀), mem_riemannRochSpace_iff] at hzι
  have hval := hzι (Q (σ k₀))
  have hz0 : z ≠ 0 := fun h0 ↦ hzsub (h0 ▸ Submodule.zero_mem _)
  have hcκ : Dκ.coeff (Q (σ k₀)) = (a (σ k₀) : ℤ) :=
    coeff_multiPointDivisor_apply (hQ.comp hσ) (fun l ↦ (a (σ l) : ℤ)) k₀
  rw [(Q (σ k₀)).valuation_eq_exp_neg_ord hz0, hord, neg_neg, hcκ, WeilDivisor.coeff_sub,
    coeff_multiPointDivisor_apply hQ, WeilDivisor.coeff_ofPoint_self, WithZero.exp_le_exp] at hval
  omega

/-- Every coordinate `a i` of a pure gap `a` at an injective family `Q` is a classical
single-place Weierstrass gap at `Q i`. -/
theorem IsPureGap.isGap {Q : ι → Place k F} {a : ι → ℕ} (ha : IsPureGap Q a)
    (hF : IsFunctionField k F) (hQ : Function.Injective Q) (i : ι) : (Q i).IsGap (a i) :=
  (isPureGap_unique hF (Q ∘ fun _ : Unit ↦ i) (a ∘ fun _ : Unit ↦ i)).mp
    (ha.comp_injective hF hQ (Function.injective_of_subsingleton _))

/-- Existence of a pure gap at a nonempty injective family of places forces `1 ≤ genus k F`. -/
theorem one_le_genus_of_isPureGap [Nonempty ι] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {Q : ι → Place k F} (hQ : Function.Injective Q)
    {a : ι → ℕ} (ha : IsPureGap Q a) : 1 ≤ genus k F := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hgap := ha.isGap hF hQ i
  have ha1 := ha.one_le hF hQ i
  have hlt : a i < 2 * genus k F :=
    lt_of_not_ge fun hge ↦ not_isGap_of_two_mul_genus_le hF hex (Q i) hge hgap
  omega

private theorem riemannRochSpace_eq_of_box_aux (hF : IsFunctionField k F)
    {Q : ι → Place k F} (hQ : Function.Injective Q) (a : ι → ℕ) :
    ∀ (n : ℕ) (b : ι → ℕ), (∀ i, a i ≤ b i) → (∑ i : ι, (b i - a i)) = n →
      (∀ c : ι → ℕ, (∀ i, a i ≤ c i ∧ c i ≤ b i) → IsPureGap Q c) →
      riemannRochSpace (multiPointDivisor Q (fun i ↦ (b i : ℤ))) =
        riemannRochSpace (multiPointDivisor Q (fun i ↦ (a i : ℤ)))
  | 0, b, hab, hsum, _ => by
      have h0 : ∀ i ∈ (Finset.univ : Finset ι), b i - a i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hsum
      have hba : b = a := funext fun i ↦ by
        have := h0 i (Finset.mem_univ i)
        have := hab i
        omega
      rw [hba]
  | n + 1, b, hab, hsum, hbox => by
      classical
      have hexj : ∃ j : ι, a j < b j := by
        by_contra hall
        push Not at hall
        have h0 : ∑ i : ι, (b i - a i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by have := hall i; omega
        omega
      obtain ⟨j, hj⟩ := hexj
      let b' : ι → ℕ := Function.update b j (b j - 1)
      have hab' : ∀ i, a i ≤ b' i := fun i ↦ by
        by_cases hij : i = j
        · subst hij; simp only [b', Function.update_self]; omega
        · simp only [b', Function.update_of_ne hij]; exact hab i
      have hsum' : ∑ i : ι, (b' i - a i) = n := by
        have hdecomp : ∀ i ∈ (Finset.univ : Finset ι),
            (b' i - a i) + (if i = j then 1 else 0) = b i - a i := fun i _ ↦ by
          by_cases hij : i = j
          · subst hij; simp only [b', Function.update_self, ↓reduceIte]; omega
          · simp only [b', Function.update_of_ne hij, hij, ↓reduceIte, add_zero]
        have htot := Finset.sum_congr rfl hdecomp
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq',
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ j) h, hsum] at htot
        omega
      have hbox' : ∀ c : ι → ℕ, (∀ i, a i ≤ c i ∧ c i ≤ b' i) → IsPureGap Q c := fun c hc ↦
        hbox c fun i ↦ ⟨(hc i).1, by
          have := (hc i).2
          by_cases hij : i = j
          · subst hij; simp only [b', Function.update_self] at this; omega
          · simp only [b', Function.update_of_ne hij] at this; exact this⟩
      have hb_step : multiPointDivisor Q (fun i ↦ (b' i : ℤ)) =
          multiPointDivisor Q (fun i ↦ (b i : ℤ)) - WeilDivisor.ofPoint (Q j) := by
        apply WeilDivisor.ext
        intro P
        by_cases hP : ∃ i : ι, Q i = P
        · obtain ⟨i, rfl⟩ := hP
          rw [WeilDivisor.coeff_sub, coeff_multiPointDivisor_apply hQ,
            coeff_multiPointDivisor_apply hQ]
          by_cases hij : i = j
          · subst hij
            simp only [b', Function.update_self, WeilDivisor.coeff_ofPoint_self]
            omega
          · simp only [b', Function.update_of_ne hij,
              WeilDivisor.coeff_ofPoint_of_ne (hQ.ne hij), sub_zero]
        · push Not at hP
          rw [WeilDivisor.coeff_sub,
            coeff_multiPointDivisor_of_forall_ne _ fun i ↦ (hP i).symm,
            coeff_multiPointDivisor_of_forall_ne _ fun i ↦ (hP i).symm,
            WeilDivisor.coeff_ofPoint_of_ne (hP j).symm, sub_zero]
      have hgap_b : IsPureGap Q b := hbox b fun i ↦ ⟨hab i, le_rfl⟩
      rw [← hgap_b.riemannRochSpace_sub_ofPoint_eq hF j, ← hb_step]
      exact riemannRochSpace_eq_of_box_aux hF hQ a n b' hab' hsum' hbox'

/-- **Consecutive pure-gap box theorem** (Carvalho–Torres 2005, Lemma 3.2): if every integer tuple
`c` in the box `∏ i, [a i, b i]` is a pure gap at an injective family `Q : ι → Place k F`, then
`L(∑ i, b_i Q_i) = L(∑ i, (a_i - 1) Q_i)`. -/
theorem riemannRochSpace_eq_of_forall_Icc_isPureGap (hF : IsFunctionField k F)
    {Q : ι → Place k F} (hQ : Function.Injective Q) {a b : ι → ℕ} (hab : ∀ i, a i ≤ b i)
    (hbox : ∀ c : ι → ℕ, (∀ i, a i ≤ c i ∧ c i ≤ b i) → IsPureGap Q c) :
    riemannRochSpace (multiPointDivisor Q (fun i ↦ (b i : ℤ))) =
      riemannRochSpace (multiPointDivisor Q (fun i ↦ (a i : ℤ) - 1)) := by
  classical
  rw [riemannRochSpace_eq_of_box_aux hF hQ a (∑ i : ι, (b i - a i)) b hab rfl hbox]
  have hgap_a : IsPureGap Q a := hbox a fun i ↦ ⟨le_rfl, hab i⟩
  have hfin : riemannRochSpace (multiPointDivisor Q (fun i ↦ (a i : ℤ)) -
      WeilDivisor.ofFinset (Finset.univ.image Q)) =
      riemannRochSpace (multiPointDivisor Q (fun i ↦ (a i : ℤ))) := by
    refine riemannRochSpace_sub_ofFinset_eq fun P hP ↦ ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hP
    exact hgap_a.riemannRochSpace_sub_ofPoint_eq hF j
  have hdiv_eq : multiPointDivisor Q (fun i ↦ (a i : ℤ)) -
      WeilDivisor.ofFinset (Finset.univ.image Q) =
      multiPointDivisor Q (fun i ↦ (a i : ℤ) - 1) := by
    rw [WeilDivisor.ofFinset_eq_sum, Finset.sum_image fun i _ j _ hij ↦ hQ hij,
      multiPointDivisor_def, multiPointDivisor_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sub_smul, one_smul]
  rw [← hdiv_eq, hfin]

end PureGap

end PlaceTheory

/-! ### Carvalho–Torres minimum-distance bound for differential Goppa codes -/

section CarvalhoTorresTheory

open TauCeti.Divisor

section CarvalhoTorresBound

variable {k F ι κ : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι] [Fintype κ]

omit [Fintype ι] in
/-- A multi-point divisor supported on `Q : κ → Place k F` vanishes at every place `P p` disjoint
from `Q`. -/
theorem coeff_multiPointDivisor_eq_zero_of_ne {P : ι → Place k F} {Q : κ → Place k F}
    (hdisj : ∀ p i, P p ≠ Q i) (c : κ → ℤ) (p : ι) :
    (multiPointDivisor Q c).coeff (P p) = 0 :=
  coeff_multiPointDivisor_of_forall_ne c fun i ↦ hdisj p i

/-- Nonspecial dimension formula `(dim_k C_Ω(P, G) : ℤ) = |ι| + g - 1 - deg G` when
`2g - 2 < deg G < |ι|`. -/
theorem finrank_goppaDiffCode_of_two_mul_genus_sub_two_lt_of_degree_lt
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ p, (P p).degree = 1) {G : Divisor k F}
    (hG : ∀ p, G.coeff (P p) = 0) (hlow : 2 * (genus k F : ℤ) - 2 < Divisor.degree G)
    (hhigh : Divisor.degree G < Fintype.card ι) :
    (Module.finrank k (goppaDiffCode P G) : ℤ) =
      (Fintype.card ι : ℤ) + genus k F - 1 - Divisor.degree G := by
  have h := intCast_finrank_goppaDiffCode_of_two_mul_genus_sub_two_lt_degree
    hF hex hPinj hP hG hlow
  have hdeg : Divisor.degree (G - goppaEvalDivisor P) < 0 := by
    rw [degree_sub, degree_goppaEvalDivisor hP]
    omega
  rw [dim_eq_zero_of_degree_neg hF hdeg] at h
  omega

/-- When a pure gap exists on a nonempty family `Q` and `2g - 2 < deg G < |ι|`, the differential
Goppa code `goppaDiffCode P G` is nonzero. -/
theorem goppaDiffCode_ne_bot_of_isPureGap [Nonempty κ] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ p, (P p).degree = 1) {Q : κ → Place k F} (hQinj : Function.Injective Q)
    {a : κ → ℕ} (ha : IsPureGap Q a) {G : Divisor k F} (hG : ∀ p, G.coeff (P p) = 0)
    (hlow : 2 * (genus k F : ℤ) - 2 < Divisor.degree G)
    (hhigh : Divisor.degree G < Fintype.card ι) :
    goppaDiffCode P G ≠ ⊥ := by
  have hg := one_le_genus_of_isPureGap hF hex hQinj ha
  have hdim := finrank_goppaDiffCode_of_two_mul_genus_sub_two_lt_of_degree_lt
    hF hex hPinj hP hG hlow hhigh
  have hpos : 0 < Module.finrank k (goppaDiffCode P G) := by omega
  intro hbot
  rw [hbot, finrank_bot] at hpos
  omega

omit [Fintype ι] in
private theorem coeff_sum_ofPoint_eq_one_ct {P : ι → Place k F} (hPinj : Function.Injective P)
    {S : Finset ι} {p : ι} (hp : p ∈ S) :
    (∑ q ∈ S, WeilDivisor.ofPoint (P q)).coeff (P p) = 1 := by
  rw [WeilDivisor.coeff, Finsupp.finsetSum_apply, Finset.sum_eq_single p]
  · exact WeilDivisor.coeff_ofPoint_self (P p)
  · exact fun q _ hqp ↦ WeilDivisor.coeff_ofPoint_of_ne (hPinj.ne hqp.symm)
  · exact fun h ↦ absurd hp h

omit [Fintype ι] in
private theorem coeff_sum_ofPoint_eq_zero_ct {P : ι → Place k F} {S : Finset ι}
    {R : Place k F} (hR : ∀ p ∈ S, R ≠ P p) :
    (∑ q ∈ S, WeilDivisor.ofPoint (P q)).coeff R = 0 := by
  rw [WeilDivisor.coeff, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun p hp ↦ WeilDivisor.coeff_ofPoint_of_ne (hR p hp)

private theorem valuation_le_exp_neg_one_of_lt_one_ct {Q : Place k F} {x : F}
    (hlt : Q.valuation x < 1) : Q.valuation x ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hpos := (Q.valuation_lt_one_iff_ord_pos hx).mp hlt
    rw [Q.valuation_eq_exp_neg_ord hx, WithZero.exp_le_exp]
    omega

private theorem repartitionDualComponent_apply_eq_evalAtRational_mul_ct
    {D : Divisor k F} {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hω : ω ∈ weilDifferentialFiltration D) {Q : Place k F} (hQ : Q.degree = 1)
    (hDQ : D.coeff Q = -1) (z : Q.integers) :
    repartitionDualComponent ω Q (z : F) =
      Q.evalAtRational hQ z * repartitionDualComponent ω Q 1 := by
  set c : k := Q.evalAtRational hQ z
  have hle : Q.valuation ((z : F) - algebraMap k F c) ≤ WithZero.exp (D.coeff Q) :=
    hDQ ▸ valuation_le_exp_neg_one_of_lt_one_ct (Q.valuation_sub_evalAtRational_lt_one hQ z)
  have hkill := repartitionDualComponent_apply_eq_zero_of_le hω Q hle
  have hsmul : algebraMap k F c = c • (1 : F) := by rw [Algebra.smul_def, mul_one]
  rw [map_sub, hsmul, map_smul, smul_eq_mul, sub_eq_zero] at hkill
  exact hkill

private theorem le_hammingMinDist_of_forall_le_hammingNorm_ct [DecidableEq k]
    {C : LinearCode k ι} (hne : C ≠ ⊥) {b : ℤ}
    (hb : ∀ c ∈ C, c ≠ 0 → b ≤ (hammingNorm c : ℤ)) :
    b ≤ (Set.hammingMinDist (C : Set (ι → k)) : ℤ) := by
  obtain ⟨c, hc, hc0, hcd⟩ := Set.exists_hammingNorm_eq_hammingMinDist
    (E := C.toAddSubgroup) (fun h ↦ hne (Submodule.toAddSubgroup_injective h))
  rw [Submodule.coe_toAddSubgroup] at hcd
  exact hcd ▸ hb c hc hc0

private theorem weilDifferentialFiltration_sub_support_ct [DecidableEq k]
    {P : ι → Place k F} (hPinj : Function.Injective P) (hPdeg : ∀ p, (P p).degree = 1)
    {G : Divisor k F} (hG : ∀ p, G.coeff (P p) = 0)
    (ω : ↥(weilDifferentialFiltration (G - goppaEvalDivisor P))) :
    let S : Finset ι := Finset.univ.filter fun p ↦ goppaDiffLinearMap P G ω p ≠ 0
    ω.1 ∈ weilDifferentialFiltration (G - ∑ p ∈ S, WeilDivisor.ofPoint (P p)) := by
  classical
  intro S
  have hωS := weilDifferentialFiltration_le_weilDifferentialSpace _ ω.2
  refine (mem_weilDifferentialFiltration_iff_repartitionDualComponent_eq_zero hωS).mpr
    fun R z hz ↦ ?_
  by_cases hR : ∃ p : ι, P p = R
  · obtain ⟨p, rfl⟩ := hR
    by_cases hpS : p ∈ S
    · have hcoeff : (G - ∑ q ∈ S, WeilDivisor.ofPoint (P q)).coeff (P p) =
          (G - goppaEvalDivisor P).coeff (P p) := by
        rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_sub,
          coeff_sum_ofPoint_eq_one_ct hPinj hpS, coeff_goppaEvalDivisor_apply hPinj p]
      exact repartitionDualComponent_apply_eq_zero_of_le ω.2 (P p) (hcoeff ▸ hz)
    · have hDS0 := coeff_sum_ofPoint_eq_zero_ct (P := P) (S := S) (R := P p)
        fun q hqS ↦ hPinj.ne fun hqp ↦ hpS (hqp ▸ hqS)
      have hcoeff_sub : (G - goppaEvalDivisor P).coeff (P p) = -1 := by
        rw [WeilDivisor.coeff_sub, hG p, coeff_goppaEvalDivisor_apply hPinj p]
        ring
      rw [WeilDivisor.coeff_sub, hG p, hDS0, sub_zero, WithZero.exp_zero,
        ← Place.mem_integers_iff] at hz
      rw [repartitionDualComponent_apply_eq_evalAtRational_mul_ct ω.2 (hPdeg p)
          hcoeff_sub ⟨z, hz⟩,
        show repartitionDualComponent ω.1 (P p) 1 = 0 by simpa [S] using hpS, mul_zero]
  · push Not at hR
    have hcoeff : (G - ∑ q ∈ S, WeilDivisor.ofPoint (P q)).coeff R =
        (G - goppaEvalDivisor P).coeff R := by
      rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_sub,
        coeff_sum_ofPoint_eq_zero_ct fun p _ ↦ (hR p).symm,
        coeff_goppaEvalDivisor_of_forall_ne fun p ↦ (hR p).symm]
    exact repartitionDualComponent_apply_eq_zero_of_le ω.2 R (hcoeff ▸ hz)

omit [Fintype ι] in
private theorem multiPointDivisor_inf_sub_eq_ct
    {P : ι → Place k F} {Q : κ → Place k F} (hQinj : Function.Injective Q)
    (hdisj : ∀ p i, P p ≠ Q i) {a b : κ → ℕ} (hab : ∀ i, a i ≤ b i) (S : Finset ι) :
    multiPointDivisor Q (fun i ↦ (a i : ℤ) - 1) ⊓
        (multiPointDivisor Q (fun i ↦ (b i : ℤ)) - ∑ p ∈ S, WeilDivisor.ofPoint (P p)) =
      multiPointDivisor Q (fun i ↦ (a i : ℤ) - 1) - ∑ p ∈ S, WeilDivisor.ofPoint (P p) := by
  apply WeilDivisor.ext
  intro R
  rw [WeilDivisor.coeff_inf, WeilDivisor.coeff_sub, WeilDivisor.coeff_sub]
  by_cases hRQ : ∃ i : κ, Q i = R
  · obtain ⟨i, rfl⟩ := hRQ
    have hDSQ : (∑ p ∈ S, WeilDivisor.ofPoint (P p)).coeff (Q i) = 0 :=
      coeff_sum_ofPoint_eq_zero_ct fun p _ ↦ (hdisj p i).symm
    rw [hDSQ, sub_zero, sub_zero, coeff_multiPointDivisor_apply hQinj,
      coeff_multiPointDivisor_apply hQinj]
    have := hab i
    omega
  · push Not at hRQ
    have hAQ : (multiPointDivisor Q (fun i ↦ (a i : ℤ) - 1)).coeff R = 0 :=
      coeff_multiPointDivisor_of_forall_ne _ fun i ↦ (hRQ i).symm
    have hBQ : (multiPointDivisor Q (fun i ↦ (b i : ℤ))).coeff R = 0 :=
      coeff_multiPointDivisor_of_forall_ne _ fun i ↦ (hRQ i).symm
    have hDS_nonneg : 0 ≤ (∑ p ∈ S, WeilDivisor.ofPoint (P p)).coeff R :=
      Finset.sum_nonneg (fun p _ ↦ WeilDivisor.ofPoint_nonneg (P p)) R
    rw [hAQ, hBQ]
    omega

/-- **Carvalho–Torres codeword weight bound** (Carvalho–Torres 2005, Theorem 3.4): if every
tuple `c` with `a i ≤ c i ≤ b i` is a pure gap at `Q : κ → Place k F` and
`G = ∑ i, (a i + b i - 1) Q_i`, then every nonzero codeword `w ∈ C_Ω(P, G)` satisfies
`deg G - (2g - 2) + |κ| + ∑ i, (b i - a i) ≤ wt(w)`. -/
theorem degree_sub_two_mul_genus_sub_two_add_le_hammingNorm_of_mem_goppaDiffCode
    [DecidableEq k] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hPdeg : ∀ p, (P p).degree = 1)
    {Q : κ → Place k F} (hQinj : Function.Injective Q) (hQdeg : ∀ i, (Q i).degree = 1)
    (hdisj : ∀ p i, P p ≠ Q i) {a b : κ → ℕ} (hab : ∀ i, a i ≤ b i)
    (hbox : ∀ c : κ → ℕ, (∀ i, a i ≤ c i ∧ c i ≤ b i) → IsPureGap Q c)
    {w : ι → k}
    (hw : w ∈ goppaDiffCode P (multiPointDivisor Q (fun i ↦ (a i : ℤ) + (b i : ℤ) - 1)))
    (hw0 : w ≠ 0) :
    Divisor.degree (multiPointDivisor Q (fun i ↦ (a i : ℤ) + (b i : ℤ) - 1)) -
        (2 * (genus k F : ℤ) - 2) + Fintype.card κ + ∑ i : κ, ((b i : ℤ) - a i) ≤
      hammingNorm w := by
  classical
  let G : Divisor k F := multiPointDivisor Q (fun i ↦ (a i : ℤ) + (b i : ℤ) - 1)
  change Divisor.degree G - (2 * (genus k F : ℤ) - 2) + Fintype.card κ +
    ∑ i : κ, ((b i : ℤ) - a i) ≤ hammingNorm w
  have hwG : w ∈ goppaDiffCode P G := hw
  have hG : ∀ p, G.coeff (P p) = 0 := coeff_multiPointDivisor_eq_zero_of_ne hdisj _
  by_cases hκ : IsEmpty κ
  · have hbase := degree_sub_two_mul_genus_sub_two_le_hammingNorm_of_mem_goppaDiffCode
      hF hex hPinj hPdeg hG hwG hw0
    have hcard : (Fintype.card κ : ℤ) = 0 := by simp
    have hsum : (∑ i : κ, ((b i : ℤ) - a i)) = 0 := by simp
    omega
  · rw [not_isEmpty_iff] at hκ
    -- Step 1: Decompose `G = A + B` with `L(B) = L(A)` by the pure-gap box theorem.
    let A : Divisor k F := multiPointDivisor Q (fun i ↦ (a i : ℤ) - 1)
    let B : Divisor k F := multiPointDivisor Q (fun i ↦ (b i : ℤ))
    have hGAB : G = A + B := by
      rw [← multiPointDivisor_add]
      refine congrArg (multiPointDivisor Q) (funext fun i ↦ ?_)
      dsimp only [Pi.add_apply]
      omega
    have hdegBA : Divisor.degree (B - A) =
        (Fintype.card κ : ℤ) + ∑ i : κ, ((b i : ℤ) - a i) := by
      rw [← multiPointDivisor_sub, degree_multiPointDivisor_of_degree_eq_one hQdeg]
      have hterm : ∀ i ∈ (Finset.univ : Finset κ),
          ((fun j ↦ (b j : ℤ)) - (fun j ↦ (a j : ℤ) - 1)) i = 1 + ((b i : ℤ) - a i) :=
        fun i _ ↦ by dsimp only [Pi.sub_apply]; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
    have hspBA : riemannRochSpace B = riemannRochSpace A :=
      riemannRochSpace_eq_of_forall_Icc_isPureGap hF hQinj hab hbox
    -- Step 2: Lift `w` to a nonzero differential `ω ∈ Ω_F(G - D_S)` over its support `S`.
    obtain ⟨ω, rfl⟩ := mem_goppaDiffCode_iff.mp hwG
    have hω0 : ω.1 ≠ 0 := fun h ↦ hw0 (by rw [show ω = 0 from Subtype.ext h, map_zero])
    have hωS := weilDifferentialFiltration_le_weilDifferentialSpace _ ω.2
    let S : Finset ι := Finset.univ.filter fun p ↦ goppaDiffLinearMap P G ω p ≠ 0
    let DS : Divisor k F := ∑ p ∈ S, WeilDivisor.ofPoint (P p)
    have hDS_deg : Divisor.degree DS = S.card := by rw [map_sum]; simp [hPdeg]
    have hωDS : ω.1 ∈ weilDifferentialFiltration (G - DS) :=
      weilDifferentialFiltration_sub_support_ct hPinj hPdeg hG ω
    let W : Divisor k F := weilDifferentialDivisor hF hex hωS hω0
    have hleW : G - DS ≤ W :=
      (mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor hF hex hωS hω0 _).mp hωDS
    let E : Divisor k F := W - (G - DS)
    have hE_nonneg : 0 ≤ E := sub_nonneg.mpr hleW
    have hE_deg : Divisor.degree E =
        (2 * (genus k F : ℤ) - 2) - Divisor.degree G + S.card := by
      dsimp only [E, W]
      rw [degree_sub, degree_sub, degree_weilDifferentialDivisor hF hex hωS hω0, hDS_deg]
      omega
    -- Step 3: Compare `L(B - D_S) = L(A - D_S)` via `A ⊓ (B - D_S) = A - D_S`.
    have hWA : W - A = B - DS + E := by
      have hW_eq : W = E + (A + B - DS) := by
        dsimp only [E]; rw [← hGAB]; exact (sub_add_cancel W (G - DS)).symm
      rw [hW_eq]; abel
    have hWB : W - B = A - DS + E := by
      have hW_eq : W = E + (A + B - DS) := by
        dsimp only [E]; rw [← hGAB]; exact (sub_add_cancel W (G - DS)).symm
      rw [hW_eq]; abel
    have hinf_eq : A ⊓ (B - DS) = A - DS :=
      multiPointDivisor_inf_sub_eq_ct hQinj hdisj hab S
    have hsp_sub : riemannRochSpace (B - DS) = riemannRochSpace (A - DS) := by
      rw [← hinf_eq, riemannRochSpace_inf, ← hspBA, ← riemannRochSpace_inf, inf_of_le_right]
      exact sub_le_self B (Finset.sum_nonneg fun p _ ↦ WeilDivisor.ofPoint_nonneg (P p))
    have hdim_sub : (B - DS).dim = (A - DS).dim := by
      rw [Divisor.dim_def, Divisor.dim_def, hsp_sub]
    -- Step 4: Apply Riemann–Roch to `A` and `B` with canonical divisor `W` to lower-bound `|S|`.
    have hRR :=
      isRiemannRochDivisor_iff.mp (isRiemannRochDivisor_weilDifferentialDivisor hF hex hωS hω0)
    have hRRA := hRR A
    have hRRB := hRR B
    have hdimAB : B.dim = A.dim := by rw [Divisor.dim_def, Divisor.dim_def, hspBA]
    rw [hWA] at hRRA
    rw [hWB, hdimAB] at hRRB
    have hle1 : ((B - DS + E).dim : ℤ) ≤ (B - DS).dim + Divisor.degree E := by
      have h := Divisor.dim_le_dim_add_degree_sub hF
        (le_add_of_nonneg_right hE_nonneg : B - DS ≤ B - DS + E)
      rw [degree_add, add_sub_cancel_left] at h
      exact h
    have hle2 : ((A - DS).dim : ℤ) ≤ (A - DS + E).dim :=
      Int.ofNat_le.mpr (Divisor.dim_mono hF (le_add_of_nonneg_right hE_nonneg))
    have hnorm : hammingNorm (goppaDiffLinearMap P G ω) = S.card := rfl
    rw [degree_sub] at hdegBA
    omega

/-- **Carvalho–Torres minimum Hamming distance bound** (Carvalho–Torres 2005, Theorem 3.4):
whenever `C_Ω(P, G) ≠ ⊥`,
`deg G - (2g - 2) + |κ| + ∑ i, (b i - a i) ≤ d(C_Ω(P, G))`. -/
theorem degree_sub_two_mul_genus_sub_two_add_le_hammingMinDist_goppaDiffCode
    [DecidableEq k] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hPdeg : ∀ p, (P p).degree = 1)
    {Q : κ → Place k F} (hQinj : Function.Injective Q) (hQdeg : ∀ i, (Q i).degree = 1)
    (hdisj : ∀ p i, P p ≠ Q i) {a b : κ → ℕ} (hab : ∀ i, a i ≤ b i)
    (hbox : ∀ c : κ → ℕ, (∀ i, a i ≤ c i ∧ c i ≤ b i) → IsPureGap Q c)
    (hne : goppaDiffCode P (multiPointDivisor Q (fun i ↦ (a i : ℤ) + (b i : ℤ) - 1)) ≠ ⊥) :
    Divisor.degree (multiPointDivisor Q (fun i ↦ (a i : ℤ) + (b i : ℤ) - 1)) -
        (2 * (genus k F : ℤ) - 2) + Fintype.card κ + ∑ i : κ, ((b i : ℤ) - a i) ≤
      (Set.hammingMinDist
        (goppaDiffCode P (multiPointDivisor Q (fun i ↦ (a i : ℤ) + (b i : ℤ) - 1)) :
          Set (ι → k)) : ℤ) :=
  le_hammingMinDist_of_forall_le_hammingNorm_ct hne fun _ hw hw0 ↦
    degree_sub_two_mul_genus_sub_two_add_le_hammingNorm_of_mem_goppaDiffCode
      hF hex hPinj hPdeg hQinj hQdeg hdisj hab hbox hw hw0

/-- **Carvalho–Torres minimum Hamming distance bound in the nonspecial range**: when `κ` is
nonempty and `2g - 2 < deg G < |ι|`, nonvanishing of `C_Ω(P, G)` holds automatically because
existence of a pure gap implies `1 ≤ g`. -/
theorem degree_sub_two_mul_genus_sub_two_add_le_hammingMinDist_goppaDiffCode_of_lt
    [DecidableEq k] [Nonempty κ] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hPdeg : ∀ p, (P p).degree = 1)
    {Q : κ → Place k F} (hQinj : Function.Injective Q) (hQdeg : ∀ i, (Q i).degree = 1)
    (hdisj : ∀ p i, P p ≠ Q i) {a b : κ → ℕ} (hab : ∀ i, a i ≤ b i)
    (hbox : ∀ c : κ → ℕ, (∀ i, a i ≤ c i ∧ c i ≤ b i) → IsPureGap Q c)
    (hlow : 2 * (genus k F : ℤ) - 2 <
      Divisor.degree (multiPointDivisor Q (fun i ↦ (a i : ℤ) + (b i : ℤ) - 1)))
    (hhigh : Divisor.degree (multiPointDivisor Q (fun i ↦ (a i : ℤ) + (b i : ℤ) - 1)) <
      Fintype.card ι) :
    Divisor.degree (multiPointDivisor Q (fun i ↦ (a i : ℤ) + (b i : ℤ) - 1)) -
        (2 * (genus k F : ℤ) - 2) + Fintype.card κ + ∑ i : κ, ((b i : ℤ) - a i) ≤
      (Set.hammingMinDist
        (goppaDiffCode P (multiPointDivisor Q (fun i ↦ (a i : ℤ) + (b i : ℤ) - 1)) :
          Set (ι → k)) : ℤ) :=
  degree_sub_two_mul_genus_sub_two_add_le_hammingMinDist_goppaDiffCode
    hF hex hPinj hPdeg hQinj hQdeg hdisj hab hbox
    (goppaDiffCode_ne_bot_of_isPureGap hF hex hPinj hPdeg hQinj
      (hbox a fun i ↦ ⟨le_rfl, hab i⟩) (coeff_multiPointDivisor_eq_zero_of_ne hdisj _) hlow hhigh)

end CarvalhoTorresBound

end CarvalhoTorresTheory

/-! ### Domain-authentic witnesses on `RatFunc k` and an elliptic Weierstrass curve -/

section ConcretePlaceTheory

open TauCeti.Place

section ConcreteWitness

/-- On the rational function field `RatFunc k` (`g = 0`), no single-place tuple is a pure gap. -/
theorem not_isPureGap_ratFunc {k : Type*} [Field k] (Q : Fin 1 → Place k (RatFunc k))
    (a : Fin 1 → ℕ) : ¬ IsPureGap Q a := by
  intro ha
  have hg := one_le_genus_of_isPureGap (IsFunctionField.ratFunc k)
    isIntegrallyClosedIn_ratFunc (Function.injective_of_subsingleton Q) ha
  rw [genus_ratFunc] at hg
  omega

/-- On `RatFunc k`, `(1, 1)` belongs to the two-point Weierstrass semigroup at `(P_{X}, P_∞)`,
witnessed by `X + X⁻¹ = (X^2 + 1) / X`. -/
theorem isWeierstrassTuple_one_one_ratFunc (k : Type*) [Field k] :
    IsWeierstrassTuple (IsFunctionField.ratFunc k)
      ![Place.adicOfIrreducible (irreducible_X_sub_C (0 : k)), Place.infty k] ![1, 1] := by
  -- Step 1: Establish nonvanishing of `x + x⁻¹` via orders at `Place.infty k` and `P_{X}`.
  let x : RatFunc k := RatFunc.X
  have hx0 : x ≠ 0 := RatFunc.X_ne_zero
  have hord_inf_x : (Place.infty k).ord x = -1 := by
    rw [Place.ord_infty]; simp [x]
  have hz0 : x + x⁻¹ ≠ 0 := by
    intro h
    have hsq : x * x + 1 = 0 := by
      have hm := congrArg (· * x) h
      simp only [add_mul, inv_mul_cancel₀ hx0, zero_mul] at hm
      exact hm
    have hord_sq : (Place.infty k).ord (x * x) = -2 := by
      rw [(Place.infty k).ord_mul hx0 hx0, hord_inf_x]; norm_num
    have hord_one : (Place.infty k).ord (1 : RatFunc k) = 0 := (Place.infty k).ord_one
    have hadd := (Place.infty k).ord_add_eq_min_of_ord_ne (mul_ne_zero hx0 hx0) one_ne_zero
      (by omega)
    rw [hsq, Place.ord_zero] at hadd
    simp [hord_sq, hord_one] at hadd
  let P0 := Place.adicOfIrreducible (irreducible_X_sub_C (0 : k))
  have hP0_eq : P0 = Place.adicOfIrreducible (irreducible_X (R := k)) := by
    simp [P0]
  have hord_P0_x : P0.ord x = 1 := by
    rw [hP0_eq]; exact Place.ord_adicOfIrreducible_X_self
  have hord_P0_inv : P0.ord x⁻¹ = -1 := by
    rw [Place.ord_inv, hord_P0_x]
  have hord_inf_inv : (Place.infty k).ord x⁻¹ = 1 := Place.ord_infty_inv_X
  refine ⟨Units.mk0 (x + x⁻¹) hz0, WeilDivisor.ext fun P ↦ ?_⟩
  change (Divisor.poles (IsFunctionField.ratFunc k) (Units.mk0 (x + x⁻¹) hz0)).coeff P =
    (multiPointDivisor ![Place.adicOfIrreducible (irreducible_X_sub_C (0 : k)), Place.infty k]
      (fun i ↦ (![1, 1] i : ℤ))).coeff P
  rw [Divisor.coeff_poles]
  simp only [Units.val_mk0]
  by_cases hP_inf : P = Place.infty k
  · -- Step 2: At `Place.infty k`, `x + x⁻¹` has a simple pole of order `-1`.
    subst hP_inf
    have hord : (Place.infty k).ord (x + x⁻¹) = -1 := by
      rw [(Place.infty k).ord_add_eq_min_of_ord_ne hx0 (inv_ne_zero hx0) (by omega),
        hord_inf_x, hord_inf_inv]
      norm_num
    rw [hord]
    have hne : Place.infty k ≠ P0 := fun h ↦ by
      have h1 := hord_inf_x; rw [h, hord_P0_x] at h1; omega
    simp only [multiPointDivisor_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_smul, WeilDivisor.coeff_add]
    change (1 : ℤ) = (WeilDivisor.ofPoint P0).coeff (Place.infty k) +
      (WeilDivisor.ofPoint (Place.infty k)).coeff (Place.infty k)
    rw [WeilDivisor.coeff_ofPoint_of_ne hne, WeilDivisor.coeff_ofPoint_self, zero_add]
  · by_cases hP_0 : P = P0
    · -- Step 3: At `P_{X}`, `x + x⁻¹` also has a simple pole of order `-1`.
      subst hP_0
      have hord : P0.ord (x + x⁻¹) = -1 := by
        rw [P0.ord_add_eq_min_of_ord_ne hx0 (inv_ne_zero hx0) (by omega), hord_P0_x, hord_P0_inv]
        norm_num
      rw [hord]
      simp only [multiPointDivisor_def, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, one_smul, WeilDivisor.coeff_add]
      change (1 : ℤ) = (WeilDivisor.ofPoint P0).coeff P0 +
        (WeilDivisor.ofPoint (Place.infty k)).coeff P0
      rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hP_inf, add_zero]
    · -- Step 4: At every other place `P`, `x` is a unit so `x + x⁻¹` has no pole.
      have hord_x_nonneg : 0 ≤ P.ord x := by
        have hpx := Divisor.coeff_poles_eq_zero_iff (IsFunctionField.ratFunc k)
          (Units.mk0 x hx0) P
        simp only [Units.val_mk0] at hpx
        rw [Divisor.poles_X, WeilDivisor.coeff_ofPoint_of_ne hP_inf, Place.mem_integers_iff,
          P.valuation_eq_exp_neg_ord hx0] at hpx
        have hle1 : WithZero.exp (-P.ord x) ≤ (1 : WithZero (Multiplicative ℤ)) := hpx.mp rfl
        have hle0 : -P.ord x ≤ 0 := WithZero.exp_le_exp.mp hle1
        omega
      have hord_x_le : P.ord x ≤ 0 := by
        have hp_prin : (Divisor.principal (IsFunctionField.ratFunc k) (Units.mk0 x hx0)).coeff P =
            (WeilDivisor.ofPoint (Place.adicOfIrreducible (irreducible_X (R := k))) -
              WeilDivisor.ofPoint (Place.infty k)).coeff P := by
          rw [Divisor.principal_X]
        rw [Divisor.coeff_principal, WeilDivisor.coeff_sub, ← hP0_eq,
          WeilDivisor.coeff_ofPoint_of_ne hP_0, WeilDivisor.coeff_ofPoint_of_ne hP_inf,
          sub_zero] at hp_prin
        exact hp_prin.le
      have hord_x : P.ord x = 0 := le_antisymm hord_x_le hord_x_nonneg
      have hord_inv : P.ord x⁻¹ = 0 := by rw [Place.ord_inv, hord_x, neg_zero]
      have hord_nonneg : 0 ≤ P.ord (x + x⁻¹) := by
        have h := P.min_ord_le_ord_add hz0
        omega
      have hsupp : -(P.ord (x + x⁻¹)) ⊔ 0 = 0 := max_eq_right (by omega)
      rw [hsupp]
      simp only [multiPointDivisor_def, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, one_smul, WeilDivisor.coeff_add]
      change (0 : ℤ) = (WeilDivisor.ofPoint P0).coeff P +
        (WeilDivisor.ofPoint (Place.infty k)).coeff P
      rw [WeilDivisor.coeff_ofPoint_of_ne hP_0, WeilDivisor.coeff_ofPoint_of_ne hP_inf, add_zero]

/-- On the function field `W.FunctionField` of an elliptic Weierstrass curve `W` over a field `k`
(`g = 1`), `(1)` is a genuine pure gap at the unique place at infinity `Place.infinity W`. -/
theorem isPureGap_weierstrassCurveInfinity {k : Type*} [Field k] (W : WeierstrassCurve.Affine k)
    [W.IsElliptic] :
    IsPureGap (fun _ : Fin 1 ↦ Place.infinity W) (fun _ ↦ 1) := by
  intro j
  fin_cases j
  dsimp only
  have h1 : multiPointDivisor (fun _ : Fin 1 ↦ Place.infinity W) (fun _ ↦ ((1 : ℕ) : ℤ)) =
      (1 : ℤ) • WeilDivisor.ofPoint (Place.infinity W) := by
    simp [multiPointDivisor_def]
  rw [h1, one_zsmul, sub_self, Divisor.dim_zero_of_isIntegrallyClosedIn W.isFunctionField
      W.isIntegrallyClosedIn_functionField]
  simpa using W.dim_natCast_zsmul_ofPoint_infinity (n := 1) le_rfl

end ConcreteWitness

end ConcretePlaceTheory

end PaperLib.PureGap
