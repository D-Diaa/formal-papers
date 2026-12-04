/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SingularityTheory.FiniteDeterminacy
public import PaperLib.RingTheory.Filtration.Multiplicity
public import PaperLib.RingTheory.RegularLocalRing.Hypersurface

import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import PaperLib.RingTheory.KrullDimension.DimensionDrop
import TauCeti.RingTheory.MvPowerSeries.Order

/-!
# Plane Hypersurface Formal Power Series Rings and Tangent-Cone Graded Rings

This module develops Krull dimension, the canonical graded ring isomorphism for
`gr_𝔪(k⟦Xᵢ⟧ ⧸ (f))`, graded piece dimensions and lengths, Hilbert–Samuel multiplicity,
non-principality of maximal ideal powers for singular plane curves, and graded regularity
reduction under standard Lean axioms.

## Main definitions

- `PaperLib.MvPowerSeries.associatedGradedQuotientSpanEquiv`: canonical graded ring isomorphism
  `k[Xᵢ] ⧸ (in(f)) ≃+* gr_𝔪(k⟦Xᵢ⟧ ⧸ (f))` for nonzero `f ∈ 𝔪`.

## Main results

- `PaperLib.MvPowerSeries.ringKrullDim_quotient_span_singleton`:
  `ringKrullDim (k⟦X₀, X₁⟧ ⧸ (f)) = 1` for nonzero nonunit `f ∈ 𝔪`.
- `PaperLib.MvPowerSeries.associatedGradedQuotientSpanEquiv_mk_X`,
  `PaperLib.MvPowerSeries.associatedGradedQuotientSpanEquiv_mk_isHomogeneous`,
  `PaperLib.MvPowerSeries.associatedGradedQuotientSpanEquiv_symm_mk`,
  `PaperLib.MvPowerSeries.isLeftRegular_associatedGraded_mk_iff_isRegular_quotient`:
  characterization of images, inverse images, and regular-element transfer under the tangent-cone
  isomorphism.
- `PaperLib.MvPowerSeries.finrank_gradedPiece_quotient_span_singleton`,
  `PaperLib.MvPowerSeries.length_gradedPiece_quotient_span_singleton`: `k`-dimension and `R`-length
  of the `n`-th graded piece equal `min (n + 1) f.order.toNat`.
- `PaperLib.MvPowerSeries.length_quotient_maximalIdeal_pow_quotient_span_singleton`,
  `PaperLib.MvPowerSeries.hasHilbertCoeffs_maximalIdeal_quotient_span_singleton`,
  `PaperLib.MvPowerSeries.hilbertCoeff_maximalIdeal_quotient_span_singleton`: colengths and
  degree-`1` Hilbert–Samuel multiplicity `e₀ = ord(f)`.
- `PaperLib.MvPowerSeries.not_isPrincipal_maximalIdeal_pow_of_two_le_order`: non-principality of
  every positive power `𝔪_R^m` (`1 ≤ m`) when `2 ≤ ord(f)`.

## References

- Winfried Bruns and Jürgen Herzog, *Cohen–Macaulay Rings*, Cambridge Studies in Advanced
  Mathematics 39, Cambridge University Press, 1998, `ISBN 0-521-56674-6`,
  `doi:10.1017/cbo9780511608681`.
- David Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics 150, Springer, 1995, `ISBN 978-0-387-94268-1`,
  `doi:10.1007/978-1-4612-5350-1`.
- Hideyuki Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics 8,
  Cambridge University Press, 1987, `ISBN 978-0-521-36764-6`, `doi:10.1017/cbo9781139171762`.
- Judith D. Sally, *On the associated graded ring of a local Cohen–Macaulay ring*, Journal of
  Mathematics of Kyoto University 17 (1977), `doi:10.1215/kjm/1250522807`.
-/

public section

namespace PaperLib.MvPowerSeries

open _root_.MvPowerSeries

/-! ### 1. Krull dimension of a plane hypersurface quotient -/

/-- For a field $k$ and any nonzero nonunit $f \in \mathfrak{m} \subseteq k\llbracket X_0, X_1
\rrbracket$, the hypersurface quotient $k\llbracket X_0, X_1 \rrbracket / (f)$ has Krull
dimension $1$. -/
theorem ringKrullDim_quotient_span_singleton {k : Type*} [Field k]
    {f : MvPowerSeries (Fin 2) k} (hf0 : f ≠ 0)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k)) :
    ringKrullDim (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) = 1 :=
  TauCeti.ringKrullDim_quotient_span_singleton_eq_one
    ((ringKrullDim_fin_of_field k 2).trans Nat.cast_ofNat) hf (mem_nonZeroDivisors_of_ne_zero hf0)

/-! ### 2. Associated graded ring of a hypersurface power series quotient -/

private lemma coeff_eq_zero_of_isHomogeneous {σ k : Type*} [CommSemiring k] {n : ℕ}
    {P : MvPolynomial σ k} (hP : P.IsHomogeneous n) {d : σ →₀ ℕ} (hd : d.degree ≠ n) :
    P.coeff d = 0 :=
  hP.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hd)

private lemma isLocalRing_quotient_of_mem {σ k : Type*} [Field k] {f : MvPowerSeries σ k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k)) :
    IsLocalRing (MvPowerSeries σ k ⧸ Ideal.span {f}) :=
  (IsLocalRing.isLocalRing_quotient_span_singleton_iff f).mpr fun hu ↦
    IsLocalRing.notMem_maximalIdeal.mpr hu hf

private lemma mem_maximalIdeal_pow_quotient_iff {σ k : Type*} [Field k] {f : MvPowerSeries σ k}
    [IsLocalRing (MvPowerSeries σ k ⧸ Ideal.span {f})] {n : ℕ}
    {r : MvPowerSeries σ k ⧸ Ideal.span {f}} :
    r ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k ⧸ Ideal.span {f}) ^ n ↔
      ∃ g ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k) ^ n,
        Ideal.Quotient.mk (Ideal.span {f}) g = r := by
  rw [← IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective,
    ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]

private lemma quotient_mk_mem_maximalIdeal_pow {σ k : Type*} [Field k] {f : MvPowerSeries σ k}
    [IsLocalRing (MvPowerSeries σ k ⧸ Ideal.span {f})] {n : ℕ} {g : MvPowerSeries σ k}
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k) ^ n) :
    Ideal.Quotient.mk (Ideal.span {f}) g ∈
      IsLocalRing.maximalIdeal (MvPowerSeries σ k ⧸ Ideal.span {f}) ^ n :=
  mem_maximalIdeal_pow_quotient_iff.mpr ⟨g, hg, rfl⟩

private lemma mem_maximalIdeal_pow_of_isHomogeneous {σ k : Type*} [Field k] [Finite σ]
    {n : ℕ} {P : MvPolynomial σ k} (hP : P.IsHomogeneous n) :
    (P : MvPowerSeries σ k) ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k) ^ n := by
  refine mem_maximalIdeal_pow_iff_le_order.mpr (nat_le_order fun d hd ↦ ?_)
  rw [MvPolynomial.coeff_coe]
  exact coeff_eq_zero_of_isHomogeneous hP hd.ne

private lemma coe_mvPolynomial_mem_maximalIdeal_pow_quotient {σ k : Type*} [Field k] [Finite σ]
    {f : MvPowerSeries σ k} [IsLocalRing (MvPowerSeries σ k ⧸ Ideal.span {f})]
    {n : ℕ} {P : MvPolynomial σ k} (hP : P.IsHomogeneous n) :
    Ideal.Quotient.mk (Ideal.span {f}) (P : MvPowerSeries σ k) ∈
      IsLocalRing.maximalIdeal (MvPowerSeries σ k ⧸ Ideal.span {f}) ^ n :=
  quotient_mk_mem_maximalIdeal_pow (mem_maximalIdeal_pow_of_isHomogeneous hP)

private lemma le_order_sub_homogeneousPart_of_le_order {σ R : Type*} [Finite σ] [CommRing R]
    {n : ℕ} {g : MvPowerSeries σ R} (hg : (n : ℕ∞) ≤ g.order) :
    ((n + 1 : ℕ) : ℕ∞) ≤ (g - (homogeneousPart n g : MvPowerSeries σ R)).order := by
  refine nat_le_order fun d hd ↦ ?_
  rw [map_sub, MvPolynomial.coeff_coe, coeff_homogeneousPart]; split_ifs with heq
  · exact sub_self _
  · rw [sub_zero]; exact coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr
      (lt_of_le_of_ne (Nat.lt_succ_iff.mp hd) heq)) hg)

private lemma order_eq_toNat_of_ne_zero {σ R : Type*} [Semiring R] {f : MvPowerSeries σ R}
    (hf0 : f ≠ 0) : f.order = (f.order.toNat : ℕ∞) :=
  (ENat.natCast_toNat (order_eq_top_iff.not.mpr hf0)).symm

private lemma homogeneousPart_order_mem_maximalIdeal_pow_succ {σ k : Type*} [Field k] [Finite σ]
    {f : MvPowerSeries σ k} (hf0 : f ≠ 0) [IsLocalRing (MvPowerSeries σ k ⧸ Ideal.span {f})] :
    Ideal.Quotient.mk (Ideal.span {f}) (homogeneousPart f.order.toNat f : MvPowerSeries σ k) ∈
      IsLocalRing.maximalIdeal (MvPowerSeries σ k ⧸ Ideal.span {f}) ^ (f.order.toNat + 1) := by
  let π := Ideal.Quotient.mk (Ideal.span {f})
  rw [show π (homogeneousPart f.order.toNat f : MvPowerSeries σ k) =
      π ((homogeneousPart f.order.toNat f : MvPowerSeries σ k) - f) by
    rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f), sub_zero]]
  refine quotient_mk_mem_maximalIdeal_pow (mem_maximalIdeal_pow_iff_le_order.mpr ?_)
  rw [← neg_sub, order_neg]; exact le_order_sub_homogeneousPart (order_eq_toNat_of_ne_zero hf0)

private lemma quotient_mk_sub_C_constantCoeff_mem {σ k : Type*} [Field k]
    {f : MvPowerSeries σ k} [IsLocalRing (MvPowerSeries σ k ⧸ Ideal.span {f})]
    (g : MvPowerSeries σ k) : Ideal.Quotient.mk (Ideal.span {f}) (g - C g.constantCoeff) ∈
      IsLocalRing.maximalIdeal (MvPowerSeries σ k ⧸ Ideal.span {f}) := by
  rw [← pow_one (IsLocalRing.maximalIdeal _)]; refine quotient_mk_mem_maximalIdeal_pow (n := 1) ?_
  rw [pow_one, maximalIdeal_eq_ker_constantCoeff, RingHom.mem_ker, map_sub, constantCoeff_C,
    sub_self]

private lemma eq_zero_of_isHomogeneous_of_lt_order {σ k : Type*} [CommSemiring k] {n : ℕ}
    {P : MvPolynomial σ k} (hP : P.IsHomogeneous n)
    (hord : (n : ℕ∞) < (P : MvPowerSeries σ k).order) : P = 0 := by
  ext d; rw [show (0 : MvPolynomial σ k).coeff d = 0 by simp]; by_cases hd : d.degree = n
  · rw [← MvPolynomial.coeff_coe]; exact coeff_of_lt_order (hd ▸ hord)
  · exact coeff_eq_zero_of_isHomogeneous hP hd

private noncomputable def gradedRingHomOfQuotient {σ k : Type*} [Field k]
    (f : MvPowerSeries σ k) [IsLocalRing (MvPowerSeries σ k ⧸ Ideal.span {f})] :
    MvPolynomial σ k →+*
      (IsLocalRing.maximalIdeal (MvPowerSeries σ k ⧸ Ideal.span {f})).AssociatedGraded :=
  let R := MvPowerSeries σ k ⧸ Ideal.span {f}; let mR := IsLocalRing.maximalIdeal R
  MvPolynomial.eval₂Hom
    ((algebraMap R mR.AssociatedGraded).comp ((Ideal.Quotient.mk _).comp C))
    (fun i ↦ Ideal.AssociatedGraded.mk mR 1 ⟨Ideal.Quotient.mk (Ideal.span {f}) (X i),
      quotient_mk_mem_maximalIdeal_pow (f := f) (n := 1)
        (by rw [pow_one]; exact X_mem_maximalIdeal k i)⟩)

private lemma gradedRingHomOfQuotient_X {σ k : Type*} [Field k]
    (f : MvPowerSeries σ k) [IsLocalRing (MvPowerSeries σ k ⧸ Ideal.span {f})] (i : σ) :
    gradedRingHomOfQuotient f (MvPolynomial.X i) =
      Ideal.AssociatedGraded.mk (IsLocalRing.maximalIdeal (MvPowerSeries σ k ⧸ Ideal.span {f}))
        1 ⟨Ideal.Quotient.mk (Ideal.span {f}) (X i), quotient_mk_mem_maximalIdeal_pow (f := f)
          (n := 1) (by rw [pow_one]; exact X_mem_maximalIdeal k i)⟩ := by
  simp [gradedRingHomOfQuotient]

private lemma gradedRingHomOfQuotient_monomial {σ k : Type*} [Field k] [Finite σ]
    (f : MvPowerSeries σ k) [IsLocalRing (MvPowerSeries σ k ⧸ Ideal.span {f})]
    (d : σ →₀ ℕ) (c : k) :
    gradedRingHomOfQuotient f (MvPolynomial.monomial d c) =
      Ideal.AssociatedGraded.mk (IsLocalRing.maximalIdeal (MvPowerSeries σ k ⧸ Ideal.span {f}))
        d.degree ⟨Ideal.Quotient.mk (Ideal.span {f})
            ((MvPolynomial.monomial d c : MvPolynomial σ k) : MvPowerSeries σ k),
          coe_mvPolynomial_mem_maximalIdeal_pow_quotient
            (MvPolynomial.isHomogeneous_monomial c rfl)⟩ := by
  let mR := IsLocalRing.maximalIdeal (MvPowerSeries σ k ⧸ Ideal.span {f})
  have hprod : ∀ s : Finset σ, gradedRingHomOfQuotient f (∏ i ∈ s, MvPolynomial.X i ^ d i) =
      Ideal.AssociatedGraded.mk mR (∑ i ∈ s, d i) ⟨Ideal.Quotient.mk (Ideal.span {f})
        (∏ i ∈ s, X i ^ d i), quotient_mk_mem_maximalIdeal_pow (f := f)
          (mem_maximalIdeal_pow_iff_le_order.mpr (by
            push_cast; refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (le_order_prod _ _)
            simpa using le_order_pow_of_constantCoeff_eq_zero (d i) (constantCoeff_X i)))⟩ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, map_one, Finset.sum_empty]
      rw [← Ideal.AssociatedGraded.mk_zero_one]; rfl
    | @insert i s his ih =>
      rw [Finset.prod_insert his, map_mul, map_pow, gradedRingHomOfQuotient_X f i,
        Ideal.AssociatedGraded.mk_pow, ih, Ideal.AssociatedGraded.mk_mul_mk]
      refine (Ideal.AssociatedGraded.mk_congr (by rw [mul_one, Finset.sum_insert his]) _).trans
        (congrArg (Ideal.AssociatedGraded.mk mR _) (Subtype.ext ?_))
      dsimp only; rw [Finset.prod_insert his, map_mul, map_pow]
  have hC : gradedRingHomOfQuotient f (MvPolynomial.C c) = Ideal.AssociatedGraded.mk mR 0
      ⟨Ideal.Quotient.mk (Ideal.span {f}) (C c), quotient_mk_mem_maximalIdeal_pow (f := f)
        (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)⟩ := by
    rw [gradedRingHomOfQuotient, MvPolynomial.eval₂Hom_C, Ideal.AssociatedGraded.mk_zero]; rfl
  conv_lhs => rw [MvPolynomial.monomial_eq, map_mul, hC, Finsupp.prod, hprod d.support,
    Ideal.AssociatedGraded.mk_mul_mk]
  refine (Ideal.AssociatedGraded.mk_congr (by rw [zero_add, Finsupp.degree_apply]) _).trans
    (congrArg (Ideal.AssociatedGraded.mk mR _) (Subtype.ext ?_))
  change _ = Ideal.Quotient.mk (Ideal.span {f})
    (MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.monomial d c))
  dsimp only; rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod, map_mul, map_prod]
  simp [map_pow, MvPolynomial.coe_C, MvPolynomial.coe_X]

private lemma gradedRingHomOfQuotient_of_isHomogeneous {σ k : Type*} [Field k] [Finite σ]
    (f : MvPowerSeries σ k) [IsLocalRing (MvPowerSeries σ k ⧸ Ideal.span {f})]
    {n : ℕ} {P : MvPolynomial σ k} (hP : P.IsHomogeneous n) :
    gradedRingHomOfQuotient f P =
      Ideal.AssociatedGraded.mk (IsLocalRing.maximalIdeal (MvPowerSeries σ k ⧸ Ideal.span {f}))
        n ⟨Ideal.Quotient.mk (Ideal.span {f}) (P : MvPowerSeries σ k),
          coe_mvPolynomial_mem_maximalIdeal_pow_quotient hP⟩ := by
  let mR := IsLocalRing.maximalIdeal (MvPowerSeries σ k ⧸ Ideal.span {f})
  have hdeg : ∀ d ∈ P.support, d.degree = n := fun d hd ↦ by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp hd) (coeff_eq_zero_of_isHomogeneous hP hne)
  conv_lhs => rw [P.as_sum, map_sum, ← P.support.sum_attach]
  rw [Finset.sum_congr rfl fun d _ ↦ (gradedRingHomOfQuotient_monomial f d.1
    (P.coeff d.1)).trans (Ideal.AssociatedGraded.mk_congr (hdeg d.1 d.2) _), ← map_sum]
  refine congrArg (Ideal.AssociatedGraded.mk mR n) (Subtype.ext ?_)
  simp only [Submodule.coe_sum, ← map_sum]; congr 1
  change (∑ x ∈ P.support.attach, MvPolynomial.coeToMvPowerSeries.ringHom
    (MvPolynomial.monomial x.1 (P.coeff x.1))) = MvPolynomial.coeToMvPowerSeries.ringHom P
  rw [← map_sum, Finset.sum_attach P.support (fun x ↦ MvPolynomial.monomial x (P.coeff x)),
    ← P.as_sum]

private noncomputable def liftGradedRingHom {σ k : Type*} [Field k] [Finite σ]
    {f : MvPowerSeries σ k} (hf0 : f ≠ 0) [IsLocalRing (MvPowerSeries σ k ⧸ Ideal.span {f})] :
    (MvPolynomial σ k ⧸ Ideal.span {homogeneousPart f.order.toNat f}) →+*
      (IsLocalRing.maximalIdeal (MvPowerSeries σ k ⧸ Ideal.span {f})).AssociatedGraded :=
  Ideal.Quotient.lift _ (gradedRingHomOfQuotient f) fun P hP ↦ by
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
    rw [map_mul, gradedRingHomOfQuotient_of_isHomogeneous f (isHomogeneous_homogeneousPart
        f.order.toNat f), (Ideal.AssociatedGraded.mk_eq_zero_iff _).mpr
      (homogeneousPart_order_mem_maximalIdeal_pow_succ hf0), zero_mul]

private lemma liftGradedRingHom_surjective {σ k : Type*} [Field k] [Finite σ]
    {f : MvPowerSeries σ k} (hf0 : f ≠ 0) [IsLocalRing (MvPowerSeries σ k ⧸ Ideal.span {f})] :
    Function.Surjective (liftGradedRingHom hf0) := by
  intro x; induction x using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of n y =>
    obtain ⟨⟨r, hr⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨g, hg, rfl⟩ := mem_maximalIdeal_pow_quotient_iff.mp hr
    refine ⟨Ideal.Quotient.mk _ (homogeneousPart n g), ?_⟩
    rw [liftGradedRingHom, Ideal.Quotient.lift_mk,
      gradedRingHomOfQuotient_of_isHomogeneous f (isHomogeneous_homogeneousPart n g),
      ← Ideal.AssociatedGraded.mk_apply n ⟨_, hr⟩, Ideal.AssociatedGraded.mk_eq_mk_iff,
      ← map_sub]
    exact quotient_mk_mem_maximalIdeal_pow (mem_maximalIdeal_pow_iff_le_order.mpr (by
      rw [← order_neg, neg_sub]
      exact le_order_sub_homogeneousPart_of_le_order (mem_maximalIdeal_pow_iff_le_order.mp hg)))
  | add _ _ hx₁ hx₂ =>
    obtain ⟨a₁, rfl⟩ := hx₁; obtain ⟨a₂, rfl⟩ := hx₂; exact ⟨a₁ + a₂, map_add _ a₁ a₂⟩

private lemma liftGradedRingHom_injective {σ k : Type*} [Field k] [Finite σ]
    {f : MvPowerSeries σ k} (hf0 : f ≠ 0) [IsLocalRing (MvPowerSeries σ k ⧸ Ideal.span {f})] :
    Function.Injective (liftGradedRingHom hf0) := by
  let S := MvPowerSeries σ k; let π : S →+* (S ⧸ Ideal.span {f}) := Ideal.Quotient.mk _
  let mR := IsLocalRing.maximalIdeal (S ⧸ Ideal.span {f}); let e := f.order.toNat
  let fe := homogeneousPart e f
  have hfe_ord : f.order = (e : ℕ∞) := order_eq_toNat_of_ne_zero hf0
  rw [injective_iff_map_eq_zero]; intro q hq; obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Ideal.Quotient.eq_zero_iff_mem, ← MvPolynomial.sum_homogeneousComponent P]
  refine Ideal.sum_mem _ fun n _ ↦ ?_; set Pn := MvPolynomial.homogeneousComponent n P
  have hPn_hom : Pn.IsHomogeneous n := MvPolynomial.homogeneousComponent_isHomogeneous n P
  -- Step 1: Isolate the degree-`n` homogeneous component modulo `mR ^ (n + 1)`
  have hPn_mem_R : π (Pn : S) ∈ mR ^ (n + 1) := by
    by_cases hn_range : n ∈ Finset.range (P.totalDegree + 1)
    · have hΦ_sum : ∑ m ∈ Finset.range (P.totalDegree + 1),
          gradedRingHomOfQuotient f (MvPolynomial.homogeneousComponent m P) = 0 := by
        rw [← map_sum, MvPolynomial.sum_homogeneousComponent]; exact hq
      have hdeg_eval := congrArg (fun z : mR.AssociatedGraded ↦ z n) hΦ_sum
      rwa [DirectSum.sum_apply, DirectSum.zero_apply, Finset.sum_eq_single n (fun m _ hmn ↦ by
          rw [gradedRingHomOfQuotient_of_isHomogeneous f
              (MvPolynomial.homogeneousComponent_isHomogeneous m P),
            Ideal.AssociatedGraded.mk_apply]
          exact DirectSum.of_eq_of_ne m n _ hmn.symm) (fun h ↦ absurd hn_range h),
        gradedRingHomOfQuotient_of_isHomogeneous f hPn_hom, Ideal.AssociatedGraded.mk_apply,
        DirectSum.of_eq_same, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.subtype_apply] at hdeg_eval
    · simp [Pn, MvPolynomial.homogeneousComponent_eq_zero n P
        (by rwa [Finset.mem_range, not_lt] at hn_range)]
  -- Step 2: Lift `Pn = w + f * g` to `S` with `ord(w) ≥ n + 1`
  obtain ⟨w, hw, hw_eq⟩ := mem_maximalIdeal_pow_quotient_iff.mp hPn_mem_R
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hw_eq.symm)
  have hPn_eq : (Pn : S) = w + f * g := by rw [← hg, add_sub_cancel]
  have hw_ord : ((n + 1 : ℕ) : ℕ∞) ≤ w.order := mem_maximalIdeal_pow_iff_le_order.mp hw
  -- Step 3: Vanishing below `e`, and division by `fe` for `e ≤ n`
  by_cases hne : n < e
  · exact (eq_zero_of_isHomogeneous_of_lt_order hPn_hom (lt_of_lt_of_le
      (Nat.cast_lt.mpr (Nat.lt_succ_self n)) (mem_maximalIdeal_pow_iff_le_order.mp (hPn_eq ▸
        Ideal.add_mem _ hw (Ideal.mul_mem_right g _ (mem_maximalIdeal_pow_iff_le_order.mpr
          (hfe_ord ▸ Nat.cast_le.mpr hne))))))).symm ▸ Ideal.zero_mem _
  · have hen : e ≤ n := le_of_not_gt hne
    have hfg_ord : (n : ℕ∞) ≤ (f * g).order := mem_maximalIdeal_pow_iff_le_order.mp (by
      rw [show f * g = (Pn : S) - w by rw [hPn_eq, add_sub_cancel_left]]
      exact Ideal.sub_mem _ (mem_maximalIdeal_pow_of_isHomogeneous hPn_hom)
        (Ideal.pow_le_pow_right (Nat.le_succ n) hw))
    rw [order_mul, hfe_ord] at hfg_ord
    have hg_ord : ((n - e : ℕ) : ℕ∞) ≤ g.order := by
      cases hgo : g.order with
      | top => exact le_top
      | coe m => rw [hgo, ← Nat.cast_add] at hfg_ord; exact Nat.cast_le.mpr (by
        have := Nat.cast_le.mp hfg_ord; omega)
    have hcomp_Pn : homogeneousComponent n (Pn : S) = (Pn : S) := _root_.MvPowerSeries.ext fun d ↦
      by
      rw [coeff_homogeneousComponent, MvPolynomial.coeff_coe]
      exact ite_eq_left_iff.mpr fun hd ↦ (coeff_eq_zero_of_isHomogeneous hPn_hom hd).symm
    have hcomp_eq := congrArg (homogeneousComponent n) hPn_eq
    rw [map_add, hcomp_Pn, show homogeneousComponent n w = 0 by
      rw [← coe_homogeneousPart, homogeneousPart_eq_zero_of_lt_order
        (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self n)) hw_ord),
        MvPolynomial.coe_zero], zero_add] at hcomp_eq
    have hcomp_fg : homogeneousComponent n (f * g) =
        homogeneousComponent e f * homogeneousComponent (n - e) g := by
      conv_lhs => rw [← Nat.add_sub_cancel' hen]
      exact homogeneousComponent_mul_of_le_order hfe_ord.ge hg_ord
    rw [hcomp_fg, ← coe_homogeneousPart, ← coe_homogeneousPart] at hcomp_eq
    rw [show Pn = fe * homogeneousPart (n - e) g from MvPolynomial.coe_injective σ k (by
      change (Pn : S) = MvPolynomial.coeToMvPowerSeries.ringHom (fe * homogeneousPart (n - e) g)
      rw [map_mul]; exact hcomp_eq)]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton fe))

/-- **Associated graded ring isomorphism for a hypersurface power series quotient**: for a field
$k$, a finite variable set $\sigma$, and a nonzero nonunit $f \in \mathfrak{m} \subseteq
k\llbracket X_i \rrbracket_{i \in \sigma}$ with initial form $\mathrm{in}(f) =
\mathrm{homogeneousPart}_{\mathrm{ord}(f)}(f) \in k[X_i]$, the associated graded ring
$\mathrm{gr}_{\mathfrak{m}}(k\llbracket X_i \rrbracket / (f))$ is canonically isomorphic to
$k[X_i] / (\mathrm{in}(f))$. -/
noncomputable def associatedGradedQuotientSpanEquiv {σ k : Type*} [Field k] [Finite σ]
    {f : MvPowerSeries σ k} (hf0 : f ≠ 0)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k)) :
    have : IsLocalRing (MvPowerSeries σ k ⧸ Ideal.span {f}) :=
      (IsLocalRing.isLocalRing_quotient_span_singleton_iff f).mpr
        (IsLocalRing.notMem_maximalIdeal.mpr · hf)
    (MvPolynomial σ k ⧸ Ideal.span {_root_.MvPowerSeries.homogeneousPart f.order.toNat f}) ≃+*
      (IsLocalRing.maximalIdeal (MvPowerSeries σ k ⧸ Ideal.span {f})).AssociatedGraded :=
  let _ : IsLocalRing (MvPowerSeries σ k ⧸ Ideal.span {f}) := isLocalRing_quotient_of_mem hf
  RingEquiv.ofBijective (liftGradedRingHom hf0)
    ⟨liftGradedRingHom_injective hf0, liftGradedRingHom_surjective hf0⟩

/-- `associatedGradedQuotientSpanEquiv` sends the polynomial coordinate variable $X_i$ to the
degree-$1$ class of $\bar{X}_i$ in $\mathrm{gr}_{\mathfrak{m}}(k\llbracket X_j \rrbracket /
(f))$. -/
@[simp]
theorem associatedGradedQuotientSpanEquiv_mk_X {σ k : Type*} [Field k] [Finite σ]
    {f : MvPowerSeries σ k} (hf0 : f ≠ 0)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k)) (i : σ) :
    have : IsLocalRing (MvPowerSeries σ k ⧸ Ideal.span {f}) :=
      (IsLocalRing.isLocalRing_quotient_span_singleton_iff f).mpr
        (IsLocalRing.notMem_maximalIdeal.mpr · hf)
    associatedGradedQuotientSpanEquiv hf0 hf
        (Ideal.Quotient.mk (Ideal.span {_root_.MvPowerSeries.homogeneousPart f.order.toNat f})
          (MvPolynomial.X i)) =
      Ideal.AssociatedGraded.mk
        (IsLocalRing.maximalIdeal (MvPowerSeries σ k ⧸ Ideal.span {f})) 1
        ⟨Ideal.Quotient.mk (Ideal.span {f}) (X i),
          by rw [pow_one,
            ← IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
             exact Ideal.mem_map_of_mem _ (X_mem_maximalIdeal k i)⟩ := by
  let _ : IsLocalRing (MvPowerSeries σ k ⧸ Ideal.span {f}) := isLocalRing_quotient_of_mem hf
  exact gradedRingHomOfQuotient_X f i

/-- For any homogeneous polynomial $P \in k[X_i]$ of degree $n$,
`associatedGradedQuotientSpanEquiv` sends the residue class of $P$ modulo $(\mathrm{in}(f))$ to
the degree-$n$ class of $\bar{P}$ in $\mathrm{gr}_{\mathfrak{m}}(k\llbracket X_i \rrbracket /
(f))$. -/
theorem associatedGradedQuotientSpanEquiv_mk_isHomogeneous {σ k : Type*} [Field k] [Finite σ]
    {f : MvPowerSeries σ k} (hf0 : f ≠ 0)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k)) {n : ℕ}
    {P : MvPolynomial σ k} (hP : P.IsHomogeneous n) :
    have : IsLocalRing (MvPowerSeries σ k ⧸ Ideal.span {f}) :=
      (IsLocalRing.isLocalRing_quotient_span_singleton_iff f).mpr
        (IsLocalRing.notMem_maximalIdeal.mpr · hf)
    associatedGradedQuotientSpanEquiv hf0 hf
        (Ideal.Quotient.mk (Ideal.span {_root_.MvPowerSeries.homogeneousPart f.order.toNat f}) P) =
      Ideal.AssociatedGraded.mk
        (IsLocalRing.maximalIdeal (MvPowerSeries σ k ⧸ Ideal.span {f})) n
        ⟨Ideal.Quotient.mk (Ideal.span {f}) (P : MvPowerSeries σ k),
          by rw [← IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective,
               ← Ideal.map_pow]
             exact Ideal.mem_map_of_mem _ (mem_maximalIdeal_pow_iff_le_order.mpr
               (nat_le_order fun d hd ↦ by
                 rw [MvPolynomial.coeff_coe]
                 exact hP.coeff_eq_zero
                   (by simpa [Finsupp.degree_eq_weight_one] using hd.ne)))⟩ := by
  let _ : IsLocalRing (MvPowerSeries σ k ⧸ Ideal.span {f}) := isLocalRing_quotient_of_mem hf
  exact gradedRingHomOfQuotient_of_isHomogeneous f hP

/-- For any $g \in \mathfrak{m}^n \subseteq k\llbracket X_i \rrbracket$, the inverse of
`associatedGradedQuotientSpanEquiv` maps the degree-$n$ class of $\bar{g}$ to the residue class
of `homogeneousPart n g` modulo $(\mathrm{in}(f))$. -/
theorem associatedGradedQuotientSpanEquiv_symm_mk {σ k : Type*} [Field k] [Finite σ]
    {f : MvPowerSeries σ k} (hf0 : f ≠ 0)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k)) {n : ℕ}
    {g : MvPowerSeries σ k} (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k) ^ n) :
    have : IsLocalRing (MvPowerSeries σ k ⧸ Ideal.span {f}) :=
      (IsLocalRing.isLocalRing_quotient_span_singleton_iff f).mpr
        (IsLocalRing.notMem_maximalIdeal.mpr · hf)
    (associatedGradedQuotientSpanEquiv hf0 hf).symm
        (Ideal.AssociatedGraded.mk
          (IsLocalRing.maximalIdeal (MvPowerSeries σ k ⧸ Ideal.span {f})) n
          ⟨Ideal.Quotient.mk (Ideal.span {f}) g,
            by rw [← IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective,
                 ← Ideal.map_pow]
               exact Ideal.mem_map_of_mem _ hg⟩) =
      Ideal.Quotient.mk (Ideal.span {_root_.MvPowerSeries.homogeneousPart f.order.toNat f})
        (_root_.MvPowerSeries.homogeneousPart n g) := by
  let _ : IsLocalRing (MvPowerSeries σ k ⧸ Ideal.span {f}) := isLocalRing_quotient_of_mem hf
  rw [RingEquiv.symm_apply_eq, associatedGradedQuotientSpanEquiv_mk_isHomogeneous hf0 hf
      (isHomogeneous_homogeneousPart n g), Ideal.AssociatedGraded.mk_eq_mk_iff, ← map_sub]
  exact quotient_mk_mem_maximalIdeal_pow (mem_maximalIdeal_pow_iff_le_order.mpr
    (le_order_sub_homogeneousPart_of_le_order (mem_maximalIdeal_pow_iff_le_order.mp hg)))

/-- Left-regularity of the degree-$d$ initial form of $z \in k\llbracket X_i \rrbracket$ in
$\mathrm{gr}_{\mathfrak{m}}(k\llbracket X_i \rrbracket / (f))$ is equivalent to
left-regularity of `homogeneousPart d z` in $k[X_i] / (\mathrm{in}(f))$. -/
theorem isLeftRegular_associatedGraded_mk_iff_isRegular_quotient {σ k : Type*} [Field k]
    [Finite σ] {f : MvPowerSeries σ k} (hf0 : f ≠ 0)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k)) {d : ℕ}
    {z : MvPowerSeries σ k} (hz : (d : ℕ∞) ≤ z.order) :
    have : IsLocalRing (MvPowerSeries σ k ⧸ Ideal.span {f}) :=
      (IsLocalRing.isLocalRing_quotient_span_singleton_iff f).mpr
        (IsLocalRing.notMem_maximalIdeal.mpr · hf)
    IsLeftRegular
        (Ideal.AssociatedGraded.mk
          (IsLocalRing.maximalIdeal (MvPowerSeries σ k ⧸ Ideal.span {f})) d
          ⟨Ideal.Quotient.mk (Ideal.span {f}) z,
            by rw [← IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective,
                 ← Ideal.map_pow]
               exact Ideal.mem_map_of_mem _ (mem_maximalIdeal_pow_iff_le_order.mpr hz)⟩) ↔
      IsLeftRegular
        (Ideal.Quotient.mk (Ideal.span {_root_.MvPowerSeries.homogeneousPart f.order.toNat f})
          (_root_.MvPowerSeries.homogeneousPart d z)) := by
  let _ : IsLocalRing (MvPowerSeries σ k ⧸ Ideal.span {f}) := isLocalRing_quotient_of_mem hf
  let eqv := associatedGradedQuotientSpanEquiv hf0 hf
  have hy := (eqv.symm_apply_eq).mp (associatedGradedQuotientSpanEquiv_symm_mk hf0 hf
    (mem_maximalIdeal_pow_iff_le_order.mpr hz))
  refine ⟨fun h a b hab ↦ eqv.injective (h ?_), fun h a b hab ↦ eqv.symm.injective (h ?_)⟩
  · have hmul := congrArg eqv hab; rwa [map_mul, map_mul, ← hy] at hmul
  · have hmul := congrArg eqv.symm hab; rwa [map_mul, map_mul, hy, eqv.symm_apply_apply] at hmul

/-! ### 3. Plane curve graded dimensions, Hilbert–Samuel multiplicity, and non-principality -/

private noncomputable def homogeneousSubmoduleFinTwoEquivFun (k : Type*) [Field k] (m : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin 2) k m ≃ₗ[k] (Fin (m + 1) → k) := by
  let d : Fin (m + 1) → (Fin 2 →₀ ℕ) := fun i ↦ Finsupp.single 0 (m - i.1) + Finsupp.single 1 i.1
  have hd_deg : ∀ i : Fin (m + 1), (d i).degree = m := fun i ↦ by
    simp only [d, map_add, Finsupp.degree_single]; exact Nat.sub_add_cancel (by omega)
  have hd_inj : Function.Injective d := fun i j hij ↦
    Fin.ext (by simpa [d] using DFunLike.congr_fun hij (1 : Fin 2))
  refine LinearEquiv.ofLinearMap
    { toFun := fun P i ↦ (P : MvPolynomial (Fin 2) k).coeff (d i)
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ MvPolynomial.coeff_smul _ _ _ }
    { toFun := fun c ↦ ⟨∑ i : Fin (m + 1), MvPolynomial.monomial (d i) (c i),
        Submodule.sum_mem _ fun i _ ↦ (MvPolynomial.mem_homogeneousSubmodule m _).mpr
          (MvPolynomial.isHomogeneous_monomial (c i) (hd_deg i))⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by
        simp [← Finset.sum_add_distrib]
      map_smul' := fun a _ ↦ Subtype.ext <| by
        simp [Finset.smul_sum, MvPolynomial.smul_monomial] }
    (LinearMap.ext fun c ↦ funext fun i ↦ by
      classical
      change (∑ j : Fin (m + 1), MvPolynomial.monomial (d j) (c j)).coeff (d i) = c i
      simp [MvPolynomial.coeff_monomial, hd_inj.eq_iff])
    (LinearMap.ext fun P ↦ Subtype.ext <| by
      classical
      change (∑ i, MvPolynomial.monomial (d i) ((P : MvPolynomial (Fin 2) k).coeff (d i))) = ↑P
      ext e; rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]
      by_cases he : e.degree = m
      · have h01 : e 0 + e 1 = m := by simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using he
        let i₀ : Fin (m + 1) := ⟨e 1, Nat.lt_succ_of_le (by omega)⟩
        have hdi₀ : d i₀ = e := by ext t; fin_cases t <;> [ (simp [d, i₀]; omega); simp [d, i₀] ]
        rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀) (fun j _ hji ↦
            ite_eq_right_iff.mpr fun h ↦ absurd (hd_inj (h.trans hdi₀.symm)) hji),
          ite_eq_left_iff.mpr (fun h ↦ absurd hdi₀ h), hdi₀]
      · rw [coeff_eq_zero_of_isHomogeneous ((MvPolynomial.mem_homogeneousSubmodule m _).mp P.2) he]
        exact Finset.sum_eq_zero fun i _ ↦
          ite_eq_right_iff.mpr fun hdi ↦ False.elim (he (hdi ▸ hd_deg i)))

private lemma finrank_homogeneousSubmodule_finTwo (k : Type*) [Field k] (m : ℕ) :
    Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 2) k m) = m + 1 := by
  rw [(homogeneousSubmoduleFinTwoEquivFun k m).finrank_eq, Module.finrank_fin_fun k]

private noncomputable def homogeneousSubmoduleToGradedPiece {k : Type*} [Field k]
    (f : MvPowerSeries (Fin 2) k) [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})]
    (n : ℕ) : MvPolynomial.homogeneousSubmodule (Fin 2) k n →ₗ[k]
      (IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})).GradedPiece n where
  toFun P := Submodule.Quotient.mk ⟨Ideal.Quotient.mk (Ideal.span {f}) (P : MvPowerSeries _ k),
    coe_mvPolynomial_mem_maximalIdeal_pow_quotient
      ((MvPolynomial.mem_homogeneousSubmodule n _).mp P.2)⟩
  map_add' _ _ := by
    rw [← Submodule.Quotient.mk_add]; exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp))
  map_smul' c P := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    change Ideal.Quotient.mk (Ideal.span {f}) ((c • (P : MvPolynomial (Fin 2) k) :
        MvPolynomial (Fin 2) k) : MvPowerSeries (Fin 2) k) =
      c • Ideal.Quotient.mk (Ideal.span {f}) ((P : MvPolynomial (Fin 2) k) : MvPowerSeries _ k)
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.coe_mul, MvPolynomial.coe_C, map_mul,
      Algebra.smul_def]; rfl

private lemma homogeneousSubmoduleToGradedPiece_surjective {k : Type*} [Field k]
    (f : MvPowerSeries (Fin 2) k) [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})]
    (n : ℕ) : Function.Surjective (homogeneousSubmoduleToGradedPiece f n) := by
  intro y; obtain ⟨⟨r, hr⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨g, hg, rfl⟩ := mem_maximalIdeal_pow_quotient_iff.mp hr
  refine ⟨⟨homogeneousPart n g,
    (MvPolynomial.mem_homogeneousSubmodule n _).mpr (isHomogeneous_homogeneousPart n g)⟩, ?_⟩
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub,
    Submodule.coe_mk, Submodule.coe_mk, ← map_sub]
  exact quotient_mk_mem_maximalIdeal_pow (mem_maximalIdeal_pow_iff_le_order.mpr (by
    rw [← order_neg, neg_sub]
    exact le_order_sub_homogeneousPart_of_le_order (mem_maximalIdeal_pow_iff_le_order.mp hg)))

private lemma gradedPiece_eq_zero_span_fe {k : Type*} [Field k]
    {f : MvPowerSeries (Fin 2) k} (hf0 : f ≠ 0)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k))
    {n : ℕ} (P : MvPolynomial.homogeneousSubmodule (Fin 2) k n)
    (hP : have : IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) :=
        isLocalRing_quotient_of_mem hf
      homogeneousSubmoduleToGradedPiece f n P = 0) :
    (P : MvPolynomial (Fin 2) k) ∈ Ideal.span {homogeneousPart f.order.toNat f} := by
  let _ : IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) := isLocalRing_quotient_of_mem hf
  have h_assoc : associatedGradedQuotientSpanEquiv hf0 hf
      (Ideal.Quotient.mk (Ideal.span {homogeneousPart f.order.toNat f}) P) = 0 := by
    rw [associatedGradedQuotientSpanEquiv_mk_isHomogeneous hf0 hf
        ((MvPolynomial.mem_homogeneousSubmodule n _).mp P.2), Ideal.AssociatedGraded.mk_apply]
    change DirectSum.of _ n (homogeneousSubmoduleToGradedPiece f n P) = 0; rw [hP, map_zero]
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact (associatedGradedQuotientSpanEquiv hf0 hf).injective (h_assoc.trans (map_zero _).symm)

private lemma ker_homogeneousSubmoduleToGradedPiece_eq_bot_of_lt {k : Type*} [Field k]
    {f : MvPowerSeries (Fin 2) k} (hf0 : f ≠ 0)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k))
    {n : ℕ} (hn : n < f.order.toNat) :
    have : IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) :=
      isLocalRing_quotient_of_mem hf
    LinearMap.ker (homogeneousSubmoduleToGradedPiece f n) = ⊥ := by
  dsimp only
  let _ : IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) := isLocalRing_quotient_of_mem hf
  rw [eq_bot_iff]; intro P hP
  obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton.mp (gradedPiece_eq_zero_span_fe hf0 hf P hP)
  have hfe_ord : (f.order.toNat : ℕ∞) ≤
      (homogeneousPart f.order.toNat f : MvPowerSeries (Fin 2) k).order :=
    mem_maximalIdeal_pow_iff_le_order.mp
      (mem_maximalIdeal_pow_of_isHomogeneous (isHomogeneous_homogeneousPart _ f))
  have hP_ord : (f.order.toNat : ℕ∞) ≤
      ((P : MvPolynomial (Fin 2) k) : MvPowerSeries (Fin 2) k).order := by
    rw [hQ, MvPolynomial.coe_mul]; exact le_trans (le_add_right hfe_ord) le_order_mul
  rw [Submodule.mem_bot]; exact Subtype.ext (eq_zero_of_isHomogeneous_of_lt_order
    ((MvPolynomial.mem_homogeneousSubmodule n _).mp P.2)
    (lt_of_lt_of_le (Nat.cast_lt.mpr hn) hP_ord))

private noncomputable def mulHomogeneousPartSub {k : Type*} [Field k]
    {f : MvPowerSeries (Fin 2) k} {n : ℕ} (hn : f.order.toNat ≤ n) :
    MvPolynomial.homogeneousSubmodule (Fin 2) k (n - f.order.toNat) →ₗ[k]
      MvPolynomial.homogeneousSubmodule (Fin 2) k n where
  toFun Q := ⟨(Q : MvPolynomial (Fin 2) k) * homogeneousPart f.order.toNat f,
    (MvPolynomial.mem_homogeneousSubmodule n _).mpr <| by
      have hmul := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp Q.2).mul
        (isHomogeneous_homogeneousPart f.order.toNat f)
      rwa [Nat.sub_add_cancel hn] at hmul⟩
  map_add' _ _ := Subtype.ext (add_mul _ _ _)
  map_smul' _ _ := Subtype.ext (smul_mul_assoc _ _ _)

private lemma ker_homogeneousSubmoduleToGradedPiece_eq_range_of_le {k : Type*} [Field k]
    {f : MvPowerSeries (Fin 2) k} (hf0 : f ≠ 0)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k))
    {n : ℕ} (hn : f.order.toNat ≤ n) :
    have : IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) :=
      isLocalRing_quotient_of_mem hf
    LinearMap.ker (homogeneousSubmoduleToGradedPiece f n) =
      LinearMap.range (mulHomogeneousPartSub (f := f) hn) := by
  dsimp only
  let _ : IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) := isLocalRing_quotient_of_mem hf
  let S := MvPowerSeries (Fin 2) k; let e := f.order.toNat; let fe := homogeneousPart e f
  apply le_antisymm
  · intro P hP
    have hP_hom := (MvPolynomial.mem_homogeneousSubmodule n _).mp P.2
    obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton.mp (gradedPiece_eq_zero_span_fe hf0 hf P hP)
    let Qsub := MvPolynomial.homogeneousComponent (n - e) Q
    have hfe_hom := isHomogeneous_homogeneousPart e f
    have hQsub_hom := (MvPolynomial.homogeneousComponent_isHomogeneous (n - e) Q).mul hfe_hom
    rw [Nat.sub_add_cancel hn] at hQsub_hom
    refine ⟨⟨Qsub, (MvPolynomial.mem_homogeneousSubmodule (n - e) _).mpr
      (MvPolynomial.homogeneousComponent_isHomogeneous (n - e) Q)⟩, Subtype.ext ?_⟩
    change Qsub * fe = (P : MvPolynomial (Fin 2) k); ext d; by_cases hd : d.degree = n
    · rw [hQ, mul_comm fe Q, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hdeg_add : x.1.degree + x.2.degree = n := by
        rw [← hd, ← Finset.mem_antidiagonal.mp hx, map_add]
      by_cases hx2 : x.2.degree = e
      · rw [MvPolynomial.coeff_homogeneousComponent,
          ite_eq_left_iff.mpr fun h ↦ absurd (by omega : x.1.degree = n - e) h]
      · rw [coeff_eq_zero_of_isHomogeneous hfe_hom hx2, mul_zero, mul_zero]
    · rw [coeff_eq_zero_of_isHomogeneous hQsub_hom hd, coeff_eq_zero_of_isHomogeneous hP_hom hd]
  · rintro _ ⟨Q, rfl⟩
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk _ =
      (0 : (IsLocalRing.maximalIdeal (S ⧸ Ideal.span {f})).GradedPiece n)
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
    change Ideal.Quotient.mk (Ideal.span {f}) (((Q : MvPolynomial (Fin 2) k) * fe :
      MvPolynomial (Fin 2) k) : S) ∈ IsLocalRing.maximalIdeal (S ⧸ Ideal.span {f}) ^ (n + 1)
    rw [MvPolynomial.coe_mul, map_mul, show n + 1 = (n - e) + (e + 1) by omega, pow_add]
    exact Ideal.mul_mem_mul (coe_mvPolynomial_mem_maximalIdeal_pow_quotient
      ((MvPolynomial.mem_homogeneousSubmodule (n - e) _).mp Q.2))
      (homogeneousPart_order_mem_maximalIdeal_pow_succ hf0)

private lemma mulHomogeneousPartSub_injective {k : Type*} [Field k]
    {f : MvPowerSeries (Fin 2) k} (hf0 : f ≠ 0) {n : ℕ} (hn : f.order.toNat ≤ n) :
    Function.Injective (mulHomogeneousPartSub (f := f) hn) := fun _ _ hQ ↦
  Subtype.ext (mul_right_cancel₀ (homogeneousPart_ne_zero_of_order_eq
    (order_eq_toNat_of_ne_zero hf0)) (congrArg Subtype.val hQ))

/-- For a field $k$, a nonzero nonunit $f \in \mathfrak{m} \subseteq k\llbracket X_0, X_1
\rrbracket$, and $n \in \mathbb{N}$, the $n$-th graded piece $\mathfrak{m}_R^n /
\mathfrak{m}_R^{n+1}$ of $R = k\llbracket X_0, X_1 \rrbracket / (f)$ has $k$-vector space
dimension $\min(n + 1, \mathrm{ord}(f))$. -/
theorem finrank_gradedPiece_quotient_span_singleton {k : Type*} [Field k]
    {f : MvPowerSeries (Fin 2) k} (hf0 : f ≠ 0)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k)) (n : ℕ) :
    have : IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) :=
      (IsLocalRing.isLocalRing_quotient_span_singleton_iff f).mpr
        (IsLocalRing.notMem_maximalIdeal.mpr · hf)
    Module.finrank k
        ((IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})).GradedPiece n) =
      min (n + 1) f.order.toNat := by
  dsimp only
  let _ : IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) := isLocalRing_quotient_of_mem hf
  let ψ := homogeneousSubmoduleToGradedPiece f n; have hψ_surj :=
    homogeneousSubmoduleToGradedPiece_surjective f n
  by_cases hlt : n < f.order.toNat
  · rw [← (LinearEquiv.ofBijective ψ ⟨LinearMap.ker_eq_bot.mp
      (ker_homogeneousSubmoduleToGradedPiece_eq_bot_of_lt hf0 hf hlt), hψ_surj⟩).finrank_eq,
      finrank_homogeneousSubmodule_finTwo, min_eq_left (by omega)]
  · have hn : f.order.toNat ≤ n := le_of_not_gt hlt
    have hker := ker_homogeneousSubmoduleToGradedPiece_eq_range_of_le hf0 hf hn
    have : Module.Finite k (MvPolynomial.homogeneousSubmodule (Fin 2) k n) :=
      Module.Finite.equiv (homogeneousSubmoduleFinTwoEquivFun k n).symm
    have hadd := Submodule.finrank_quotient_add_finrank (LinearMap.ker ψ)
    rw [(LinearMap.quotKerEquivOfSurjective ψ hψ_surj).finrank_eq,
      ← ((LinearEquiv.ofInjective (mulHomogeneousPartSub (f := f) hn)
        (mulHomogeneousPartSub_injective hf0 hn)).trans
        (LinearEquiv.ofEq _ _ hker.symm)).finrank_eq,
      finrank_homogeneousSubmodule_finTwo, finrank_homogeneousSubmodule_finTwo] at hadd
    rw [min_eq_right (by omega)]; omega

private lemma gradedPiece_comap_eq_maximalIdeal_smul_top {R : Type*} [CommRing R]
    [IsLocalRing R] (n : ℕ) :
    Submodule.comap (IsLocalRing.maximalIdeal R ^ n).subtype
        (IsLocalRing.maximalIdeal R ^ (n + 1)) =
      IsLocalRing.maximalIdeal R • (⊤ : Submodule R ↥(IsLocalRing.maximalIdeal R ^ n)) := by
  apply Submodule.map_injective_of_injective (Submodule.subtype_injective _)
  rw [Submodule.map_comap_subtype, Submodule.map_smul'', Submodule.map_top,
    Submodule.range_subtype, Ideal.smul_eq_mul, ← pow_succ']
  exact inf_of_le_right (Ideal.pow_le_pow_right (Nat.le_succ n))

private lemma surjective_algebraMap_residue_quotient {σ k : Type*} [Field k]
    (f : MvPowerSeries σ k) [IsLocalRing (MvPowerSeries σ k ⧸ Ideal.span {f})] :
    Function.Surjective (algebraMap k ((MvPowerSeries σ k ⧸ Ideal.span {f}) ⧸
      IsLocalRing.maximalIdeal (MvPowerSeries σ k ⧸ Ideal.span {f}))) := by
  let R := MvPowerSeries σ k ⧸ Ideal.span {f}; intro x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective r; refine ⟨g.constantCoeff, ?_⟩
  rw [IsScalarTower.algebraMap_apply k R (R ⧸ IsLocalRing.maximalIdeal R)]
  change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)
      (Ideal.Quotient.mk (Ideal.span {f}) (C g.constantCoeff)) =
    Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (Ideal.Quotient.mk (Ideal.span {f}) g)
  symm; rw [← sub_eq_zero, ← map_sub, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact quotient_mk_sub_C_constantCoeff_mem g

/-- For a field $k$, a nonzero nonunit $f \in \mathfrak{m} \subseteq k\llbracket X_0, X_1
\rrbracket$, and $n \in \mathbb{N}$, the $R$-module length of the $n$-th graded piece
$\mathfrak{m}_R^n / \mathfrak{m}_R^{n+1}$ of $R = k\llbracket X_0, X_1 \rrbracket / (f)$ equals
$\min(n + 1, \mathrm{ord}(f))$. -/
theorem length_gradedPiece_quotient_span_singleton {k : Type*} [Field k]
    {f : MvPowerSeries (Fin 2) k} (hf0 : f ≠ 0)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k)) (n : ℕ) :
    have : IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) :=
      (IsLocalRing.isLocalRing_quotient_span_singleton_iff f).mpr
        (IsLocalRing.notMem_maximalIdeal.mpr · hf)
    Module.length (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})
        ((IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})).GradedPiece n) =
      min (n + 1) f.order.toNat := by
  dsimp only
  let _ : IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) := isLocalRing_quotient_of_mem hf
  let R := MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}; let mR := IsLocalRing.maximalIdeal R
  let eqv : mR.GradedPiece n ≃ₗ[R] (↥(mR ^ n) ⧸ (mR • (⊤ : Submodule R ↥(mR ^ n)))) :=
    Submodule.quotEquivOfEq _ _ (gradedPiece_comap_eq_maximalIdeal_smul_top n)
  have : Module.Finite k (mR.GradedPiece n) :=
    let _ := Module.Finite.equiv (homogeneousSubmoduleFinTwoEquivFun k n).symm
    Module.Finite.of_surjective _ (homogeneousSubmoduleToGradedPiece_surjective f n)
  rw [eqv.length_eq,
    Module.length_eq_of_surjective (S := R) (R := R ⧸ mR) Ideal.Quotient.mk_surjective,
    ← Module.length_eq_of_surjective (S := k) (R := R ⧸ mR)
      (surjective_algebraMap_residue_quotient f),
    ← (eqv.restrictScalars k).length_eq, Module.length_eq_finrank k,
    finrank_gradedPiece_quotient_span_singleton hf0 hf n]

private def sumMinSucc (e n : ℕ) : ℕ :=
  if n ≤ e then n * (n + 1) / 2 else e * (e + 1) / 2 + (n - e) * e

private lemma sumMinSucc_succ (e n : ℕ) :
    min (n + 1) e + sumMinSucc e n = sumMinSucc e (n + 1) := by
  dsimp only [sumMinSucc]; split_ifs with h1 h2 h3
  · rw [min_eq_left h2, show (n + 1) * (n + 1 + 1) = 2 * (n + 1) + n * (n + 1) by ring,
      Nat.mul_add_div (by decide), add_comm]
  · obtain rfl : n = e := by omega
    rw [min_eq_right (Nat.le_succ n), Nat.add_sub_cancel_left, one_mul, add_comm]
  · omega
  · rw [min_eq_right (by omega : e ≤ n + 1), show n + 1 - e = n - e + 1 by omega, add_mul,
      one_mul]; omega

private lemma length_quotient_maximalIdeal_pow_eq_sumMinSucc {k : Type*} [Field k]
    {f : MvPowerSeries (Fin 2) k} (hf0 : f ≠ 0)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k)) (n : ℕ) :
    have : IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) :=
      isLocalRing_quotient_of_mem hf
    Module.length (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})
        ((MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) ⧸
          IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) ^ n) =
      sumMinSucc f.order.toNat n := by
  dsimp only
  let _ : IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) := isLocalRing_quotient_of_mem hf
  let R := MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}; let mR := IsLocalRing.maximalIdeal R
  induction n with
  | zero => simp [sumMinSucc]
  | succ n ih =>
    rw [TauCeti.length_quotient_eq_length_quotient_comap_subtype_add
      (Ideal.pow_le_pow_right (Nat.le_succ n))]
    change Module.length R (mR.GradedPiece n) + Module.length R (R ⧸ mR ^ n) = _
    rw [length_gradedPiece_quotient_span_singleton hf0 hf n, ih, ← Nat.cast_add, sumMinSucc_succ]

/-- For a field $k$, a nonzero nonunit $f \in \mathfrak{m} \subseteq k\llbracket X_0, X_1
\rrbracket$ with order $e = \mathrm{ord}(f)$, and any $n \ge e$, the colength of
$\mathfrak{m}_R^n$ in $R = k\llbracket X_0, X_1 \rrbracket / (f)$ is
$e(e+1)/2 + (n - e) e$. -/
theorem length_quotient_maximalIdeal_pow_quotient_span_singleton {k : Type*} [Field k]
    {f : MvPowerSeries (Fin 2) k} (hf0 : f ≠ 0)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k)) {n : ℕ}
    (hn : f.order.toNat ≤ n) :
    have : IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) :=
      (IsLocalRing.isLocalRing_quotient_span_singleton_iff f).mpr
        (IsLocalRing.notMem_maximalIdeal.mpr · hf)
    Module.length (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})
        ((MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) ⧸
          IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) ^ n) =
      ((f.order.toNat * (f.order.toNat + 1) / 2 +
          (n - f.order.toNat) * f.order.toNat : ℕ) : ℕ∞) := by
  dsimp only; rw [length_quotient_maximalIdeal_pow_eq_sumMinSucc hf0 hf n, sumMinSucc]
  split_ifs with hle <;> [rw [le_antisymm hle hn, Nat.sub_self, zero_mul, add_zero]; rfl]

/-- The maximal-ideal adic filtration on $R = k\llbracket X_0, X_1 \rrbracket / (f)$ admits
degree-$1$ Hilbert–Samuel coefficients with $e_0 = \mathrm{ord}(f)$ and
$e_1 = \mathrm{ord}(f)(\mathrm{ord}(f) - 1)/2$. -/
theorem hasHilbertCoeffs_maximalIdeal_quotient_span_singleton {k : Type*} [Field k]
    {f : MvPowerSeries (Fin 2) k} (hf0 : f ≠ 0)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k)) :
    have : IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) :=
      (IsLocalRing.isLocalRing_quotient_span_singleton_iff f).mpr
        (IsLocalRing.notMem_maximalIdeal.mpr · hf)
    ((IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})).adicFiltration
        (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})).HasHilbertCoeffs 1
      (fun i ↦ if i = 0 then (f.order.toNat : ℤ)
        else ((f.order.toNat * (f.order.toNat - 1) / 2 : ℕ) : ℤ)) := by
  dsimp only
  let _ : IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) := isLocalRing_quotient_of_mem hf
  set e := f.order.toNat
  have he1 : 1 ≤ e := Nat.cast_le.mp <| order_eq_toNat_of_ne_zero hf0 ▸
    mem_maximalIdeal_pow_iff_le_order.mp (by rw [pow_one]; exact hf)
  rw [Ideal.Filtration.hasHilbertCoeffs_iff]; refine ⟨fun n ↦ ?_, e, fun n hn ↦ ?_⟩
  · rw [Ideal.adicFiltration_N, Ideal.smul_eq_mul, Ideal.mul_top,
      length_quotient_maximalIdeal_pow_eq_sumMinSucc hf0 hf (n + 1)]; exact ENat.natCast_ne_top _
  · rw [Ideal.adicFiltration_N, Ideal.smul_eq_mul, Ideal.mul_top,
      length_quotient_maximalIdeal_pow_quotient_span_singleton hf0 hf (by omega),
      ENat.toNat_natCast, Ideal.Filtration.hilbertBinomEval_one]
    simp only [↓reduceIte, one_ne_zero, show f.order.toNat = e from rfl]
    obtain ⟨a, ha⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self (e - 1))
    rw [Nat.sub_add_cancel he1, mul_comm (e - 1) e] at ha
    have ha_int : (e : ℤ) ^ 2 = 2 * (a : ℤ) + (e : ℤ) := by
      exact_mod_cast (show e ^ 2 = 2 * a + e by
        rw [pow_two]; nth_rw 2 [← Nat.sub_add_cancel he1]; rw [mul_add, mul_one, ha])
    rw [show e * (e + 1) = 2 * (a + e) by
        rw [show e + 1 = (e - 1) + 2 by omega, mul_add, ha]; ring,
      ha, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide),
      Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : e ≤ n + 1)]
    push_cast; linear_combination -ha_int

/-- The degree-$1$ Hilbert–Samuel multiplicity $e_0(\mathfrak{m}_R; R)$ of the plane curve
quotient $R = k\llbracket X_0, X_1 \rrbracket / (f)$ equals $\mathrm{ord}(f)$. -/
theorem hilbertCoeff_maximalIdeal_quotient_span_singleton {k : Type*} [Field k]
    {f : MvPowerSeries (Fin 2) k} (hf0 : f ≠ 0)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k)) :
    have : IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) :=
      (IsLocalRing.isLocalRing_quotient_span_singleton_iff f).mpr
        (IsLocalRing.notMem_maximalIdeal.mpr · hf)
    ((IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})).adicFiltration
        (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})).hilbertCoeff 1 0 =
      (f.order.toNat : ℤ) := by
  dsimp only
  simpa using (hasHilbertCoeffs_maximalIdeal_quotient_span_singleton hf0 hf).hilbertCoeff_eq
    (Nat.zero_le 1)

/-- If a nonzero plane formal power series $f \in k\llbracket X_0, X_1 \rrbracket$ has order at
least $2$, then no positive power $\mathfrak{m}_R^m$ ($m \ge 1$) of the maximal ideal of
$R = k\llbracket X_0, X_1 \rrbracket / (f)$ is principal. -/
theorem not_isPrincipal_maximalIdeal_pow_of_two_le_order {k : Type*} [Field k]
    {f : MvPowerSeries (Fin 2) k} (hf0 : f ≠ 0) (he : 2 ≤ f.order.toNat) {m : ℕ}
    (hm : 1 ≤ m) :
    have : IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) :=
      (IsLocalRing.isLocalRing_quotient_span_singleton_iff f).mpr fun hu ↦
        IsLocalRing.notMem_maximalIdeal.mpr hu (by
          rw [← pow_one (IsLocalRing.maximalIdeal _), mem_maximalIdeal_pow_iff_le_order,
            ← ENat.natCast_toNat (order_eq_top_iff.not.mpr hf0)]
          exact Nat.cast_le.mpr (by omega))
    ¬ (IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) ^ m).IsPrincipal := by
  dsimp only
  have hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k) := by
    rw [← pow_one (IsLocalRing.maximalIdeal _), mem_maximalIdeal_pow_iff_le_order,
      order_eq_toNat_of_ne_zero hf0]; exact Nat.cast_le.mpr (by omega)
  let _ : IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) := isLocalRing_quotient_of_mem hf
  let R := MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}; let mR := IsLocalRing.maximalIdeal R
  intro hprinc; obtain ⟨w, hw⟩ := hprinc.principal; change mR ^ m = Ideal.span {w} at hw
  have hw_mem : w ∈ mR ^ m := hw ▸ Ideal.subset_span (Set.mem_singleton w)
  let wbar : mR.GradedPiece m := Submodule.Quotient.mk ⟨w, hw_mem⟩
  have hspan : (⊤ : Submodule k (mR.GradedPiece m)) ≤ Submodule.span k {wbar} := by
    intro y _; obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (show u ∈ Ideal.span {w} from hw ▸ hu)
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {f}) r
    let c := g.constantCoeff; let r₀ : R := Ideal.Quotient.mk (Ideal.span {f}) (g - C c)
    have hsub : u - c • w = r₀ * w := by
      have hg_dec : Ideal.Quotient.mk (Ideal.span {f}) g = algebraMap k R c + r₀ := by
        change Ideal.Quotient.mk (Ideal.span {f}) g = Ideal.Quotient.mk (Ideal.span {f}) (C c) +
          Ideal.Quotient.mk (Ideal.span {f}) (g - C c)
        rw [← map_add, add_sub_cancel]
      rw [hr, mul_comm w _, hg_dec, add_mul, Algebra.smul_def, add_sub_cancel_left]
    suffices (Submodule.Quotient.mk ⟨u, hu⟩ : mR.GradedPiece m) = c • wbar by
      rw [this]; exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton wbar))
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap,
      Submodule.subtype_apply, show (↑(⟨u, hu⟩ - c • (⟨w, hw_mem⟩ : ↥(mR ^ m))) : R) = u - c • w
        from rfl, hsub, pow_succ']
    exact Ideal.mul_mem_mul (quotient_mk_sub_C_constantCoeff_mem g) hw_mem
  have hle1 : Module.finrank k (mR.GradedPiece m) ≤ 1 := (finrank_top k _).symm.trans_le
    ((Submodule.finrank_mono hspan).trans (by simpa using finrank_span_le_card (R := k) {wbar}))
  rw [finrank_gradedPiece_quotient_span_singleton hf0 hf m] at hle1; omega

end PaperLib.MvPowerSeries
