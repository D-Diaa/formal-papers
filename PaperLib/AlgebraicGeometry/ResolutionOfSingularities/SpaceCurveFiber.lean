/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CurveBlowupChart
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SpaceCurveDelta

import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.RegularLocalRing.Quotient

/-!
# Commutative-Algebraic Fiber Classification for 3D Space-Curve Blowups

This module provides the local commutative-algebraic fiber theorems used by
`SpaceCurveBlowup.lean` and `SpaceCurveGlobal.lean`:

1. **Localization quotients and polynomial helpers**:
   - `localization_quotient_equiv_of_surjective`: `B_Q ⧸ ker φ · B_Q ≃+* R_{Q.map φ}`.
   - `mvPolyFinTwoNeZeroEquivPolynomial`: `MvPolynomial {j : Fin 2 // j ≠ 0} D ≃+* Polynomial D`.
2. **3D point-blowup fiber classification (`k[X₀, X₁]`)**:
   - `exists_irreducible_span_of_height_one_mvPoly2`,
     `totalDegree_eq_one_and_eq_C_mul_pow_of_pow_dvd`, `ringEquiv_quotient_linear_mvPoly2`,
     `exists_linForm_of_dehomogChart_eq_C_mul_pow`, `exists_smul_eq_of_linForm_pow_eq`,
     `ringKrullDim_localization_pointBlowup_of_isMaximal`.
3. **3D regular-curve-blowup fiber and 2D generic-point blowup classification**:
   - `ringKrullDim_localization_curveBlowup_of_isMaximal`,
     `curveBlowup_dim3_fiber_prime_notMem`, `curveBlowup_dim3_equimultiple_section_regular`.
   - `pointBlowupDim2FiberHom`, `pointBlowup_dim2_chart_classification`,
     `pointBlowup_dim2_cross_chart_ne_zero`.
-/

@[expose] public section

universe u

open IsLocalRing MvPolynomial
open TauCeti TauCeti.Localization

namespace AlgebraicGeometry

/-! ### Section 1: Localization Quotients and Polynomial Helpers -/

section LocalizationAndPoly

/-- Quotient of `Localization.AtPrime Q` by `(RingHom.ker φ).map _` (for surjective `φ : B →+* R`
with `RingHom.ker φ ≤ Q`) is isomorphic to `Localization.AtPrime (Q.map φ)`. -/
theorem localization_quotient_equiv_of_surjective {B R : Type u} [CommRing B] [CommRing R]
    (φ : B →+* R) (hsurj : Function.Surjective φ) (Q : Ideal B) [Q.IsPrime]
    (hker : RingHom.ker φ ≤ Q) :
    have _ : (Q.map φ).IsPrime := isPrime_map_of_surjective_ker_le hsurj hker
    Nonempty ((Localization.AtPrime Q ⧸
      (RingHom.ker φ).map (algebraMap B (Localization.AtPrime Q))) ≃+*
      Localization.AtPrime (Q.map φ)) := by
  have _ : (Q.map φ).IsPrime := isPrime_map_of_surjective_ker_le hsurj hker
  have hcomap : (Q.map φ).comap φ = Q := comap_map_of_surjective_ker_le hsurj hker
  let BQ := Localization.AtPrime Q
  let RQ := Localization.AtPrime (Q.map φ)
  let f : B →+* RQ := (algebraMap R RQ).comp φ
  have hf_unit : ∀ s : Q.primeCompl, IsUnit (f s.1) := fun s ↦ by
    have hs : φ s.1 ∈ (Q.map φ).primeCompl := fun hm ↦
      s.2 ((SetLike.ext_iff.mp hcomap s.1).mp hm)
    exact IsLocalization.map_units RQ ⟨φ s.1, hs⟩
  let g : BQ →+* RQ := IsLocalization.lift (S := BQ) hf_unit
  have hg_surj : Function.Surjective g := by
    intro y
    obtain ⟨r, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Q.map φ).primeCompl y
    obtain ⟨b, rfl⟩ := hsurj r
    obtain ⟨t, rfl⟩ := hsurj s
    have htQ : t ∈ Q.primeCompl := fun hm ↦ hs (Ideal.mem_map_of_mem φ hm)
    refine ⟨IsLocalization.mk' BQ b ⟨t, htQ⟩, ?_⟩
    apply IsLocalization.eq_mk'_iff_mul_eq.mpr
    change g (IsLocalization.mk' BQ b ⟨t, htQ⟩) * f t = f b
    have hspec : algebraMap B BQ t * IsLocalization.mk' BQ b ⟨t, htQ⟩ = algebraMap B BQ b :=
      IsLocalization.mk'_spec' BQ b ⟨t, htQ⟩
    rw [← IsLocalization.lift_eq (S := BQ) hf_unit t, ← map_mul g, mul_comm, hspec,
      IsLocalization.lift_eq (S := BQ)]
  have hker_g : RingHom.ker g = (RingHom.ker φ).map (algebraMap B BQ) := by
    refine le_antisymm ?_ ?_
    · intro x hx
      obtain ⟨b, ⟨t, ht⟩, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl x
      have hspec : algebraMap B BQ t * IsLocalization.mk' BQ b ⟨t, ht⟩ = algebraMap B BQ b :=
        IsLocalization.mk'_spec' BQ b ⟨t, ht⟩
      have hgb : f b = 0 := by
        have h1 : g (algebraMap B BQ b) = 0 := by rw [← hspec, map_mul, hx, mul_zero]
        rwa [IsLocalization.lift_eq (S := BQ)] at h1
      obtain ⟨⟨s, hs⟩, hsb⟩ :=
        (IsLocalization.map_eq_zero_iff (Q.map φ).primeCompl RQ _).mp hgb
      obtain ⟨c, rfl⟩ := hsurj s
      have hcQ : c ∈ Q.primeCompl := fun hm ↦ hs (Ideal.mem_map_of_mem φ hm)
      have hcb_ker : c * b ∈ RingHom.ker φ := by rw [RingHom.mem_ker, map_mul]; exact hsb
      have hmem : algebraMap B BQ (c * b) ∈ (RingHom.ker φ).map (algebraMap B BQ) :=
        Ideal.mem_map_of_mem _ hcb_ker
      obtain ⟨uc, huc⟩ := IsLocalization.map_units BQ ⟨c, hcQ⟩
      obtain ⟨ut, hut⟩ := IsLocalization.map_units BQ ⟨t, ht⟩
      have huc' : (↑uc⁻¹ : BQ) * algebraMap B BQ c = 1 := by rw [← huc]; exact Units.inv_mul uc
      have hut' : (↑ut⁻¹ : BQ) * algebraMap B BQ t = 1 := by rw [← hut]; exact Units.inv_mul ut
      have hmk : (↑ut⁻¹ : BQ) * algebraMap B BQ b = IsLocalization.mk' BQ b ⟨t, ht⟩ := by
        rw [← hspec, ← mul_assoc, hut', one_mul]
      have hx_eq : IsLocalization.mk' BQ b ⟨t, ht⟩ =
          (↑uc⁻¹ * ↑ut⁻¹ : BQ) * algebraMap B BQ (c * b) := by
        rw [map_mul, show (↑uc⁻¹ * ↑ut⁻¹ : BQ) * (algebraMap B BQ c * algebraMap B BQ b) =
            ((↑uc⁻¹ : BQ) * algebraMap B BQ c) * ((↑ut⁻¹ : BQ) * algebraMap B BQ b) by ring,
          huc', one_mul, hmk]
      rw [hx_eq]; exact Ideal.mul_mem_left _ _ hmem
    · rw [Ideal.map_le_iff_le_comap]
      intro b hb
      change g (algebraMap B BQ b) = 0
      rw [IsLocalization.lift_eq (S := BQ)]
      change algebraMap R RQ (φ b) = 0
      rw [RingHom.mem_ker.mp hb, map_zero]
  exact ⟨(Ideal.quotEquivOfEq hker_g.symm).trans (RingHom.quotientKerEquivOfSurjective hg_surj)⟩

/-- Explicit ring equivalence `MvPolynomial {j : Fin 2 // j ≠ 0} D ≃+* Polynomial D` sending
`X ⟨1, _⟩ ↦ X` and `C d ↦ C d`. -/
noncomputable def mvPolyFinTwoNeZeroEquivPolynomial (D : Type u) [CommRing D] :
    MvPolynomial {j : Fin 2 // j ≠ 0} D ≃+* Polynomial D :=
  let toP : MvPolynomial {j : Fin 2 // j ≠ 0} D →+* Polynomial D :=
    MvPolynomial.eval₂Hom Polynomial.C (fun _ ↦ Polynomial.X)
  let ofP : Polynomial D →+* MvPolynomial {j : Fin 2 // j ≠ 0} D :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X ⟨1, by decide⟩)
  { toFun := toP
    invFun := ofP
    left_inv := fun p ↦ by
      induction p using MvPolynomial.induction_on with
      | C d => simp [toP, ofP]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p j ih =>
        have hj1 : j = ⟨1, by decide⟩ := by
          rcases j with ⟨j, hj⟩
          fin_cases j
          · exact absurd rfl hj
          · rfl
        subst hj1
        rw [map_mul, show toP (MvPolynomial.X ⟨1, by decide⟩) = Polynomial.X from
            eval₂Hom_X' _ _ _, map_mul,
          show ofP Polynomial.X = MvPolynomial.X ⟨1, by decide⟩ from Polynomial.eval₂_X _ _, ih]
    right_inv := fun p ↦ by
      induction p using Polynomial.induction_on with
      | C d => simp [toP, ofP]
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial n d _ => simp [toP, ofP]
    map_mul' := map_mul toP
    map_add' := map_add toP }

@[simp] theorem mvPolyFinTwoNeZeroEquivPolynomial_C {D : Type u} [CommRing D] (d : D) :
    mvPolyFinTwoNeZeroEquivPolynomial D (MvPolynomial.C d) = Polynomial.C d := by
  simp [mvPolyFinTwoNeZeroEquivPolynomial]

@[simp] theorem mvPolyFinTwoNeZeroEquivPolynomial_X {D : Type u} [CommRing D]
    (j : {j : Fin 2 // j ≠ 0}) :
    mvPolyFinTwoNeZeroEquivPolynomial D (MvPolynomial.X j) = Polynomial.X := by
  simp [mvPolyFinTwoNeZeroEquivPolynomial]

/-- Shared polynomial helper: if `q` is a nonzero prime ideal of `Polynomial K` (over a field `K`),
`r ∉ q`, `P ≠ 0`, `P.natDegree ≤ m` (`1 ≤ m`), and `r * P ∈ q ^ m`, then `q = Ideal.span {X - C α}`
and `P = C c₀ * (X - C α) ^ m` for some `α, c₀ : K` with `c₀ ≠ 0`. -/
private lemma eq_span_X_sub_C_of_mul_mem_pow {K : Type u} [Field K]
    {q : Ideal (Polynomial K)} [q.IsPrime] (hq_ne : q ≠ ⊥) {r P : Polynomial K} {m : ℕ}
    (hm : 1 ≤ m) (hP0 : P ≠ 0) (hP_deg : P.natDegree ≤ m) (hr : r ∉ q) (hprod : r * P ∈ q ^ m) :
    ∃ (α c₀ : K), c₀ ≠ 0 ∧
      q = Ideal.span {Polynomial.X - Polynomial.C α} ∧
      P = Polynomial.C c₀ * (Polynomial.X - Polynomial.C α) ^ m := by
  obtain ⟨G, hG_span0⟩ := IsPrincipalIdealRing.principal q
  have hG_span : q = Ideal.span {G} := hG_span0
  have hG0 : G ≠ 0 := fun h0 ↦ hq_ne (by rw [hG_span, h0, Ideal.span_singleton_zero])
  have hG_prime : Prime G := (Ideal.span_singleton_prime hG0).mp (hG_span ▸ ‹q.IsPrime›)
  have hG_not_dvd : ¬ G ∣ r := fun h ↦ hr (by rw [hG_span, Ideal.mem_span_singleton]; exact h)
  rw [hG_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hprod
  have hdvd : G ^ m ∣ P :=
    ((hG_prime.irreducible.coprime_iff_not_dvd.mpr hG_not_dvd).pow_left).dvd_of_dvd_mul_left hprod
  have hG_ge1 : 1 ≤ G.natDegree := by
    by_contra hlt
    obtain ⟨c0, rfl⟩ := Polynomial.natDegree_eq_zero.mp (by omega : G.natDegree = 0)
    exact hG_prime.not_isUnit
      ((isUnit_iff_ne_zero.mpr (fun h ↦ hG0 (by simp [h]))).map Polynomial.C)
  have hG_deg1 : G.natDegree = 1 := by
    have hle := Polynomial.natDegree_le_of_dvd hdvd hP0
    rw [Polynomial.natDegree_pow] at hle
    have h1 : m * G.natDegree ≤ m * 1 := by simpa using hle.trans hP_deg
    have h2 : G.natDegree ≤ 1 := Nat.le_of_mul_le_mul_left h1 (by omega)
    omega
  have hG_eq : G = Polynomial.C (G.coeff 1) * Polynomial.X + Polynomial.C (G.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hG_deg1.le
  have hG_c1 : G.coeff 1 ≠ 0 := fun h0 ↦ by
    have h1 := hG_eq; rw [h0, map_zero, zero_mul, zero_add] at h1
    rw [h1, Polynomial.natDegree_C] at hG_deg1; omega
  let α : K := -(G.coeff 0) / G.coeff 1
  have hG_assoc : G = Polynomial.C (G.coeff 1) * (Polynomial.X - Polynomial.C α) := by
    have hmul : G.coeff 1 * α = -G.coeff 0 := by dsimp only [α]; field_simp
    conv_lhs => rw [hG_eq]
    rw [mul_sub, ← map_mul, hmul, map_neg]; ring
  have hq_eq : q = Ideal.span {Polynomial.X - Polynomial.C α} := by
    rw [hG_span, hG_assoc]
    exact Ideal.span_singleton_mul_left_unit ((isUnit_iff_ne_zero.mpr hG_c1).map Polynomial.C) _
  obtain ⟨q_pol, hq_pol⟩ := hdvd
  have hq_pol0 : q_pol ≠ 0 := fun h0 ↦ hP0 (by rw [hq_pol, h0, mul_zero])
  have hq_pol_deg0 : q_pol.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hq_pol
    rw [Polynomial.natDegree_mul (pow_ne_zero m hG0) hq_pol0, Polynomial.natDegree_pow,
      hG_deg1, mul_one] at hdeg
    omega
  obtain ⟨c₁, rfl⟩ := Polynomial.natDegree_eq_zero.mp hq_pol_deg0
  let c₀ : K := c₁ * (G.coeff 1) ^ m
  have hc₀ : c₀ ≠ 0 := mul_ne_zero (fun h ↦ hq_pol0 (by simp [h])) (pow_ne_zero m hG_c1)
  have hP_eq : P = Polynomial.C c₀ * (Polynomial.X - Polynomial.C α) ^ m := by
    rw [hq_pol, hG_assoc, mul_pow, ← map_pow]; dsimp only [c₀]; rw [map_mul]; ring
  exact ⟨α, c₀, hc₀, hq_eq, hP_eq⟩

/-- Shared strict-transform expansion helper: if `f = ∑ c_k u^{m-k} z^k` in `S` and
`algebraMap S B f = u^m * f_B` on `B = I.affineBlowup u` (`z ∈ I`), then
`f_B = ∑ (algebraMap S B (c k)) * (z / u)^k`. -/
theorem strictTransform_eq_sum_divBy_pow {S : Type u} [CommRing S]
    {I : Ideal S} {u z : S} (hz : z ∈ I) {m : ℕ} {f : S} {c : Fin (m + 1) → S}
    (hc_eq : f = ∑ k : Fin (m + 1), c k * u ^ (m - k.1) * z ^ k.1)
    {f_B : I.affineBlowup u (Localization.Away u)}
    (hf_eq : algebraMap S _ f = algebraMap S _ u ^ m * f_B) :
    f_B = ∑ k : Fin (m + 1), algebraMap S _ (c k) *
      (⟨divBy z u, Ideal.divBy_mem_affineBlowup hz⟩ :
        I.affineBlowup u (Localization.Away u)) ^ k.1 := by
  let B := I.affineBlowup u (Localization.Away u)
  let z_B : B := ⟨divBy z u, Ideal.divBy_mem_affineBlowup hz⟩
  have hzB_mul : algebraMap S B u * z_B = algebraMap S B z := Subtype.ext (algebraMap_mul_divBy z u)
  apply ((Ideal.isRegular_algebraMap_affineBlowup (I := I) (a := u)).pow m).left
  dsimp only; rw [← hf_eq, hc_eq, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_pow, ← hzB_mul, mul_pow,
    show algebraMap S B u ^ m = algebraMap S B u ^ (m - k.1) * algebraMap S B u ^ k.1 by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)]]; ring

/-- If `f = ∑ c_k u^{m-k} z^k` with `u, z ∈ maximalIdeal S` and `f ∉ maximalIdeal S ^ (m + 1)`,
then for any ring hom `π : S →+* R` with `ker π ≤ maximalIdeal S`, the polynomial
`∑ C (π (c k)) * X^k` is nonzero. -/
theorem homog_poly_ne_zero_of_notMem_pow {S R : Type u} [CommRing S] [IsLocalRing S]
    [CommRing R] {u z : S} (hu : u ∈ maximalIdeal S) (hz : z ∈ maximalIdeal S) {m : ℕ} {f : S}
    {c : Fin (m + 1) → S} (hc_eq : f = ∑ k : Fin (m + 1), c k * u ^ (m - k.1) * z ^ k.1)
    (hf_not : f ∉ maximalIdeal S ^ (m + 1)) (π : S →+* R) (hker : RingHom.ker π ≤ maximalIdeal S) :
    (∑ k : Fin (m + 1), Polynomial.C (π (c k)) * Polynomial.X ^ k.1) ≠ 0 := by
  intro h0
  apply hf_not
  rw [hc_eq]
  refine Ideal.sum_mem _ fun k _ ↦ ?_
  have hck_ker : π (c k) = 0 := by
    have hcoeff := congrArg (fun p : Polynomial R ↦ p.coeff k.1) h0
    have hcsum : (∑ x : Fin (m + 1), Polynomial.C (π (c x)) * Polynomial.X ^ x.1).coeff k.1 =
        ∑ x : Fin (m + 1), (Polynomial.C (π (c x)) * Polynomial.X ^ x.1).coeff k.1 :=
      map_sum (Polynomial.lcoeff R k.1) _ _
    rw [Polynomial.coeff_zero, hcsum] at hcoeff
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by
      rw [Polynomial.coeff_C_mul_X_pow,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hlk (Fin.ext h.symm))])
      (fun h ↦ absurd (Finset.mem_univ k) h),
      Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hcoeff
    exact hcoeff
  have hck_m : c k ∈ maximalIdeal S := hker hck_ker
  have hmem_add : c k * u ^ (m - k.1) * z ^ k.1 ∈ maximalIdeal S ^ (1 + (m - k.1) + k.1) := by
    rw [pow_add, pow_add, pow_one]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hck_m (Ideal.pow_mem_pow hu _))
      (Ideal.pow_mem_pow hz _)
  exact (congrArg (maximalIdeal S ^ ·) (by omega : 1 + (m - k.1) + k.1 = m + 1)) ▸ hmem_add

end LocalizationAndPoly

/-! ### Section 2: 3D Point-Blowup Fiber Classification (`k[X₀, X₁]`) -/

section PointBlowupFiberAlgebra

/-- Over a field `k`, total degree in `MvPolynomial σ k` (`[Finite σ]`) is additive on products of
nonzero polynomials. -/
private lemma totalDegree_mul_eq_add_of_field {σ : Type*} [Finite σ] {k : Type u} [Field k]
    {p q : MvPolynomial σ k} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  classical
  let _ := Fintype.ofFinite σ
  refine le_antisymm (totalDegree_mul p q) ?_
  have hdeg_eq : ∀ s : σ →₀ ℕ, Finsupp.degree s = s.sum (fun _ e ↦ e) := fun _ ↦ rfl
  have htop_ne : ∀ (r : MvPolynomial σ k), r ≠ 0 →
      r.homogeneousComponent r.totalDegree ≠ 0 := fun r hr ↦ by
    have hne : r.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr hr)
    obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image r.support (fun s ↦ s.sum fun _ e ↦ e) hne
    have hsd : Finsupp.degree s = r.totalDegree :=
      le_antisymm (Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) hs)
        (Finset.sup_le fun t ht ↦ hmax t ht)
    intro h0
    have hc := congrArg (fun f : MvPolynomial σ k ↦ f.coeff s) h0
    rw [coeff_homogeneousComponent, ite_eq_left_iff.mpr fun h ↦ absurd hsd h] at hc
    exact (mem_support_iff.mp hs) hc
  have hprod0 : p.homogeneousComponent p.totalDegree * q.homogeneousComponent q.totalDegree ≠ 0 :=
    mul_ne_zero (htop_ne p hp) (htop_ne q hq)
  obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr hprod0)
  have hw_deg : w.sum (fun _ e ↦ e) = p.totalDegree + q.totalDegree := by
    have hhom := (homogeneousComponent_isHomogeneous p.totalDegree p).mul
      (homogeneousComponent_isHomogeneous q.totalDegree q)
    simpa [Finsupp.weight_apply] using hhom (mem_support_iff.mp hw)
  have hcoeff_eq : (p * q).coeff w =
      (p.homogeneousComponent p.totalDegree * q.homogeneousComponent q.totalDegree).coeff w := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    rw [Finset.mem_antidiagonal] at hxy
    by_cases h1 : xy.1 ∈ p.support ∧ xy.2 ∈ q.support
    · have hle1 : xy.1.sum (fun _ e ↦ e) ≤ p.totalDegree :=
        Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) h1.1
      have hle2 : xy.2.sum (fun _ e ↦ e) ≤ q.totalDegree :=
        Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) h1.2
      have hsum : xy.1.sum (fun _ e ↦ e) + xy.2.sum (fun _ e ↦ e) =
          p.totalDegree + q.totalDegree := by
        rw [← hw_deg, ← hxy, Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
          Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ rfl
      have heq1 : Finsupp.degree xy.1 = p.totalDegree := by rw [hdeg_eq]; omega
      have heq2 : Finsupp.degree xy.2 = q.totalDegree := by rw [hdeg_eq]; omega
      rw [coeff_homogeneousComponent, coeff_homogeneousComponent,
        ite_eq_left_iff.mpr (fun h ↦ absurd heq1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd heq2 h)]
    · rw [not_and_or] at h1
      rcases h1 with h1 | h2
      · rw [coeff_homogeneousComponent, notMem_support_iff.mp h1, zero_mul]
        split_ifs <;> simp
      · rw [coeff_homogeneousComponent, coeff_homogeneousComponent,
          notMem_support_iff.mp h2, mul_zero]
        split_ifs <;> simp
  have hw_pq : w ∈ (p * q).support := by
    rw [mem_support_iff, hcoeff_eq]; exact mem_support_iff.mp hw
  exact hw_deg ▸ Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) hw_pq

/-- Every height-1 prime ideal `P` of `MvPolynomial (Fin 2) k` (over a field `k`) is principal,
generated by an irreducible polynomial `G` of total degree `≥ 1`. -/
theorem exists_irreducible_span_of_height_one_mvPoly2 {k : Type u} [Field k]
    (P : Ideal (MvPolynomial (Fin 2) k)) [P.IsPrime] (hP_ne : P ≠ ⊥)
    (hP_ht : ∀ Q : Ideal (MvPolynomial (Fin 2) k), Q.IsPrime → Q ≠ ⊥ → Q ≤ P → Q = P) :
    ∃ G : MvPolynomial (Fin 2) k, Irreducible G ∧ 1 ≤ G.totalDegree ∧ P = Ideal.span {G} := by
  obtain ⟨h, hhP, hh0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP_ne
  obtain ⟨s, hs_prime, hs_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors h hh0
  have hprod_mem : s.prod ∈ P := by
    obtain ⟨u, hu⟩ := hs_assoc
    have : s.prod = h * (↑u⁻¹ : MvPolynomial (Fin 2) k) := by
      rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [this]; exact P.mul_mem_right _ hhP
  have hex : ∃ G ∈ s, G ∈ P := by
    clear hs_assoc hh0 hhP
    induction s using Multiset.induction with
    | empty =>
      rw [Multiset.prod_zero] at hprod_mem
      exact absurd (Ideal.eq_top_of_isUnit_mem P hprod_mem isUnit_one) ‹P.IsPrime›.ne_top
    | cons a t ih =>
      rw [Multiset.prod_cons] at hprod_mem
      rcases ‹P.IsPrime›.mem_or_mem hprod_mem with ha | ht
      · exact ⟨a, Multiset.mem_cons_self a t, ha⟩
      · obtain ⟨g, hgt, hgP⟩ := ih (fun x hx ↦ hs_prime x (Multiset.mem_cons_of_mem hx)) ht
        exact ⟨g, Multiset.mem_cons_of_mem hgt, hgP⟩
  obtain ⟨G, hGs, hGP⟩ := hex
  have hG_prime : Prime G := hs_prime G hGs
  have hspan_prime : (Ideal.span {G}).IsPrime :=
    (Ideal.span_singleton_prime hG_prime.ne_zero).mpr hG_prime
  have hspan_ne : Ideal.span {G} ≠ ⊥ := fun h0 ↦
    hG_prime.ne_zero (Ideal.span_singleton_eq_bot.mp h0)
  have hP_eq : P = Ideal.span {G} :=
    (hP_ht (Ideal.span {G}) hspan_prime hspan_ne ((Ideal.span_singleton_le_iff_mem P).mpr hGP)).symm
  have hG_deg : 1 ≤ G.totalDegree := by
    by_contra hlt; push Not at hlt
    have hC := totalDegree_eq_zero_iff_eq_C.mp (Nat.lt_one_iff.mp hlt)
    have hc0 : G.coeff 0 ≠ 0 := fun h ↦ hG_prime.ne_zero (by rw [hC, h, map_zero])
    exact hG_prime.not_isUnit (hC ▸ (isUnit_iff_ne_zero.mpr hc0).map C)
  exact ⟨G, hG_prime.irreducible, hG_deg, hP_eq⟩

/-- If `G : MvPolynomial (Fin 2) k` (`1 ≤ G.totalDegree`) satisfies `G ^ m ∣ H` with `1 ≤ m`,
`H ≠ 0`, and `H.totalDegree ≤ m`, then `G.totalDegree = 1` and `H = C c * G ^ m` for some
`c ≠ 0`. -/
theorem totalDegree_eq_one_and_eq_C_mul_pow_of_pow_dvd {k : Type u} [Field k]
    {G H : MvPolynomial (Fin 2) k} {m : ℕ} (hG_deg : 1 ≤ G.totalDegree) (hm : 1 ≤ m)
    (hH0 : H ≠ 0) (hH_deg : H.totalDegree ≤ m) (hdvd : G ^ m ∣ H) :
    G.totalDegree = 1 ∧ ∃ c : k, c ≠ 0 ∧ H = C c * G ^ m := by
  obtain ⟨Q, hQ⟩ := hdvd
  have hG0 : G ≠ 0 := fun h0 ↦ by rw [h0, totalDegree_zero] at hG_deg; omega
  have hQ0 : Q ≠ 0 := fun h0 ↦ hH0 (by rw [hQ, h0, mul_zero])
  have hpow_deg : ∀ n : ℕ, (G ^ n).totalDegree = n * G.totalDegree := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, totalDegree_mul_eq_add_of_field (pow_ne_zero n hG0) hG0, ih]; ring
  have hsum : m * G.totalDegree + Q.totalDegree = H.totalDegree := by
    rw [hQ, totalDegree_mul_eq_add_of_field (pow_ne_zero m hG0) hQ0, hpow_deg m]
  have hG1 : G.totalDegree = 1 := by
    have h1 : m * G.totalDegree ≤ m * 1 := by simpa using (show m * G.totalDegree ≤ m by omega)
    have h2 : G.totalDegree ≤ 1 := Nat.le_of_mul_le_mul_left h1 (by omega)
    omega
  have hQ_C := totalDegree_eq_zero_iff_eq_C.mp
    (show Q.totalDegree = 0 by rw [hG1, mul_one] at hsum; omega)
  have hc0 : Q.coeff 0 ≠ 0 := fun h ↦ hQ0 (by rw [hQ_C, h, map_zero])
  exact ⟨hG1, Q.coeff 0, hc0, by rw [hQ, mul_comm]; exact congrArg (· * G ^ m) hQ_C⟩

/-- Any degree-1 polynomial `G : MvPolynomial (Fin 2) k` writes explicitly as
`C a₀ * X 0 + C a₁ * X 1 + C a₂` with `a₀ ≠ 0 ∨ a₁ ≠ 0`. -/
theorem eq_linear_of_totalDegree_eq_one {k : Type u} [Field k]
    {G : MvPolynomial (Fin 2) k} (hdeg : G.totalDegree = 1) :
    ∃ a₀ a₁ a₂ : k, (a₀ ≠ 0 ∨ a₁ ≠ 0) ∧ G = C a₀ * X 0 + C a₁ * X 1 + C a₂ := by
  let a₀ := G.coeff (Finsupp.single 0 1)
  let a₁ := G.coeff (Finsupp.single 1 1)
  let a₂ := G.coeff 0
  have hG_eq : G = C a₀ * X 0 + C a₁ * X 1 + C a₂ := by
    ext s
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, MvPolynomial.coeff_X,
      coeff_C]
    have hsum : s.sum (fun _ e ↦ e) = s 0 + s 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    by_cases hle : s 0 + s 1 ≤ 1
    · rcases (show s = 0 ∨ s = Finsupp.single 0 1 ∨ s = Finsupp.single 1 1 by
        rcases (show (s 0 = 0 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 0) ∨ (s 0 = 0 ∧ s 1 = 1) by omega) with
          ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
        · exact Or.inl (by ext i; fin_cases i <;> assumption)
        · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1]))
        · exact Or.inr (Or.inr (by ext i; fin_cases i <;> simp [h0, h1]))) with rfl | rfl | rfl
      · simp [a₂, Finsupp.single_eq_zero]
      · have h01 : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
          have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
        have h00 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
          have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
        simp [a₀, h01, h00]
      · have h10 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
          have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
        have h00 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
          have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
        simp [a₁, h10, h00]
    · have hs0 : G.coeff s = 0 := by
        by_contra hc
        have h1 : s.sum (fun _ e ↦ e) ≤ G.totalDegree :=
          Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e) (mem_support_iff.mpr hc)
        omega
      have hne0 : (0 : Fin 2 →₀ ℕ) ≠ s := fun h ↦ hle (by rw [← h]; simp)
      have hne1 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ s := fun h ↦ hle (by rw [← h]; simp)
      have hne2 : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ s := fun h ↦ hle (by rw [← h]; simp)
      simp [hs0, hne0, hne1, hne2]
  have hne : a₀ ≠ 0 ∨ a₁ ≠ 0 := by
    by_contra hall; push Not at hall
    rw [hall.1, hall.2, map_zero, zero_mul, zero_mul, add_zero, zero_add] at hG_eq
    rw [hG_eq, totalDegree_C] at hdeg; omega
  exact ⟨a₀, a₁, a₂, hne, hG_eq⟩

/-- Quotienting `MvPolynomial (Fin 2) k` by any degree-1 polynomial `G` yields a ring isomorphic
to `Polynomial k` (a PID, hence a regular ring). -/
theorem ringEquiv_quotient_linear_mvPoly2 {k : Type u} [Field k]
    {G : MvPolynomial (Fin 2) k} (hdeg : G.totalDegree = 1) :
    Nonempty ((MvPolynomial (Fin 2) k ⧸ Ideal.span {G}) ≃+* Polynomial k) := by
  obtain ⟨a₀, a₁, a₂, hne, rfl⟩ := eq_linear_of_totalDegree_eq_one hdeg
  suffices aux : ∀ {b₀ b₁ b₂ : k}, b₀ ≠ 0 →
      Nonempty ((MvPolynomial (Fin 2) k ⧸ Ideal.span {C b₀ * X 0 + C b₁ * X 1 + C b₂}) ≃+*
        Polynomial k) by
    rcases hne with ha₀ | ha₁
    · exact aux ha₀
    · let eSwap : MvPolynomial (Fin 2) k ≃+* MvPolynomial (Fin 2) k :=
        (renameEquiv k (Equiv.swap (0 : Fin 2) 1)).toRingEquiv
      have hmap : Ideal.span {C a₁ * X 0 + C a₀ * X 1 + C a₂} =
          (Ideal.span {C a₀ * X 0 + C a₁ * X 1 + C a₂}).map eSwap.toRingHom := by
        rw [Ideal.map_span, Set.image_singleton]
        congr 1; simp [eSwap, add_comm]
      obtain ⟨e⟩ := aux ha₁
      exact ⟨(Ideal.quotientEquiv _ _ eSwap hmap).trans e⟩
  intro b₀ b₁ b₂ hb₀
  let L : Polynomial k := Polynomial.C (-b₀⁻¹ * b₁) * Polynomial.X + Polynomial.C (-b₀⁻¹ * b₂)
  let φ : MvPolynomial (Fin 2) k →+* Polynomial k := eval₂Hom Polynomial.C ![L, Polynomial.X]
  have hφ_aeval : ∀ p : Polynomial k, φ (Polynomial.aeval (X (1 : Fin 2)) p) = p := fun p ↦ by
    induction p using Polynomial.induction_on with
    | C c => simp [φ]
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n c _ => simp [φ, map_mul, map_pow]
  have hφ_surj : Function.Surjective φ := fun p ↦ ⟨Polynomial.aeval (X 1) p, hφ_aeval p⟩
  have hG_ker : C b₀ * X 0 + C b₁ * X 1 + C b₂ ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker]
    have hφ0 : φ (C b₀ * X 0 + C b₁ * X 1 + C b₂) =
        Polynomial.C b₀ * L + Polynomial.C b₁ * Polynomial.X + Polynomial.C b₂ := by simp [φ]
    rw [hφ0]; dsimp only [L]
    have hmul1 : b₀ * (-b₀⁻¹ * b₁) = -b₁ := by field_simp
    have hmul2 : b₀ * (-b₀⁻¹ * b₂) = -b₂ := by field_simp
    rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul, hmul1, hmul2, map_neg, map_neg]; ring
  have hker_eq : RingHom.ker φ = Ideal.span {C b₀ * X 0 + C b₁ * X 1 + C b₂} := by
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hG_ker)
    intro f hf
    let g := C b₀ * X (0 : Fin 2) + C b₁ * X 1 + C b₂
    have hX0 : X (0 : Fin 2) - (C (-b₀⁻¹ * b₁) * X 1 + C (-b₀⁻¹ * b₂)) ∈ Ideal.span {g} := by
      rw [Ideal.mem_span_singleton]
      refine ⟨C b₀⁻¹, ?_⟩
      have hinv : (C b₀ * C b₀⁻¹ : MvPolynomial (Fin 2) k) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hb₀, map_one]
      have hmul1 : (C b₁ * C b₀⁻¹ : MvPolynomial (Fin 2) k) = -C (-b₀⁻¹ * b₁) := by
        rw [← map_mul, ← map_neg]; congr 1; ring
      have hmul2 : (C b₂ * C b₀⁻¹ : MvPolynomial (Fin 2) k) = -C (-b₀⁻¹ * b₂) := by
        rw [← map_mul, ← map_neg]; congr 1; ring
      calc X 0 - (C (-b₀⁻¹ * b₁) * X 1 + C (-b₀⁻¹ * b₂))
          = (C b₀ * C b₀⁻¹) * X 0 + (C b₁ * C b₀⁻¹) * X 1 + (C b₂ * C b₀⁻¹) := by
            rw [hinv, hmul1, hmul2]; ring
        _ = g * C b₀⁻¹ := by dsimp only [g]; ring
    have hred : ∀ h : MvPolynomial (Fin 2) k, ∃ p : Polynomial k,
        h - Polynomial.aeval (X (1 : Fin 2)) p ∈ Ideal.span {g} := fun h ↦ by
      induction h using MvPolynomial.induction_on with
      | C c => exact ⟨Polynomial.C c, by simp⟩
      | add h₁ h₂ ih₁ ih₂ =>
        obtain ⟨p₁, hp₁⟩ := ih₁; obtain ⟨p₂, hp₂⟩ := ih₂
        refine ⟨p₁ + p₂, ?_⟩
        rw [map_add, show h₁ + h₂ - (Polynomial.aeval (X 1) p₁ + Polynomial.aeval (X 1) p₂) =
          (h₁ - Polynomial.aeval (X 1) p₁) + (h₂ - Polynomial.aeval (X 1) p₂) by ring]
        exact Ideal.add_mem _ hp₁ hp₂
      | mul_X h i ih =>
        obtain ⟨p, hp⟩ := ih
        fin_cases i
        · refine ⟨p * L, ?_⟩
          have hL_aeval : Polynomial.aeval (X (1 : Fin 2)) L =
              C (-b₀⁻¹ * b₁) * X 1 + C (-b₀⁻¹ * b₂) := by simp [L]
          have hmul : Polynomial.aeval (X (1 : Fin 2)) (p * L) =
              Polynomial.aeval (X (1 : Fin 2)) p * (C (-b₀⁻¹ * b₁) * X 1 + C (-b₀⁻¹ * b₂)) := by
            rw [map_mul, hL_aeval]
          change h * X 0 - Polynomial.aeval (X 1) (p * L) ∈ Ideal.span {g}
          rw [hmul,
            show h * X 0 - Polynomial.aeval (X 1) p * (C (-b₀⁻¹ * b₁) * X 1 + C (-b₀⁻¹ * b₂)) =
              (h - Polynomial.aeval (X 1) p) * X 0 +
              Polynomial.aeval (X 1) p * (X 0 - (C (-b₀⁻¹ * b₁) * X 1 + C (-b₀⁻¹ * b₂))) by ring]
          exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hX0)
        · refine ⟨p * Polynomial.X, ?_⟩
          have hX1 : Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) k) (p * Polynomial.X) =
              Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) k) p * X 1 := by simp
          change h * X 1 - Polynomial.aeval (X 1) (p * Polynomial.X) ∈ Ideal.span {g}
          rw [hX1, show h * X 1 - Polynomial.aeval (X 1) p * X 1 =
              (h - Polynomial.aeval (X 1) p) * X 1 by ring]
          exact Ideal.mul_mem_right _ _ hp
    obtain ⟨p, hp⟩ := hred f
    have hp0 : p = 0 := by
      have hdiff0 : φ (f - Polynomial.aeval (X 1) p) = 0 :=
        ((Ideal.span_singleton_le_iff_mem _).mpr hG_ker) hp
      rw [map_sub, RingHom.mem_ker.mp hf, hφ_aeval, zero_sub, neg_eq_zero] at hdiff0
      exact hdiff0
    rwa [hp0, map_zero, sub_zero] at hp
  exact ⟨(Ideal.quotEquivOfEq hker_eq.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj)⟩

/-- Homogenizing a degree-1 polynomial `G : MvPolynomial (Fin 2) k` on chart `j : Fin 3`:
if `F : MvPolynomial (Fin 3) k` is homogeneous of degree `m` and
`dehomogChart k j F = C c * G ^ m`, then `∃ L : Fin 3 → k, L ≠ 0 ∧
dehomogChart k j (lipLinF L) = G ∧ F = C c * (lipLinF L) ^ m`. -/
theorem exists_linForm_of_dehomogChart_eq_C_mul_pow {k : Type u} [Field k]
    {F : MvPolynomial (Fin 3) k} {m : ℕ} (hF : F.IsHomogeneous m) (j : Fin 3)
    {G : MvPolynomial (Fin 2) k} (hG_deg : G.totalDegree = 1) {c : k}
    (hdehom : dehomogChart k j F = C c * G ^ m) :
    ∃ L : Fin 3 → k, L ≠ 0 ∧ dehomogChart k j (lipLinF L) = G ∧ F = C c * (lipLinF L) ^ m := by
  obtain ⟨a₀, a₁, a₂, hne, rfl⟩ := eq_linear_of_totalDegree_eq_one hG_deg
  let σ : Equiv.Perm (Fin 3) := Equiv.swap j 2
  let L' : Fin 3 → k := ![a₀, a₁, a₂]
  let L : Fin 3 → k := L' ∘ σ
  have hL0 : L ≠ 0 := fun h0 ↦ hne.elim
    (fun ha₀ ↦ ha₀ (by simpa [L, L'] using congrFun h0 (σ.symm 0)))
    (fun ha₁ ↦ ha₁ (by simpa [L, L'] using congrFun h0 (σ.symm 1)))
  have hlin_dehom : dehomogChart k j (lipLinF L) = C a₀ * X 0 + C a₁ * X 1 + C a₂ := by
    change dehomog2 k (rename σ (lipLinF L)) = _
    have hren : rename σ (lipLinF L) = lipLinF L' := by
      change rename σ (∑ i : Fin 3, C (L i) * X i) = ∑ i : Fin 3, C (L' i) * X i
      simp only [map_sum, map_mul, rename_C, rename_X]
      rw [← Equiv.sum_comp σ.symm]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [L]
    rw [hren]
    change aeval ![X 0, X 1, (1 : MvPolynomial (Fin 2) k)] (∑ i : Fin 3, C (L' i) * X i) = _
    rw [Fin.sum_univ_three]
    simp [L', add_assoc]
  have hF_eq : F = C c * (lipLinF L) ^ m := by
    let H : MvPolynomial (Fin 3) k := C c * (lipLinF L) ^ m
    have hH_hom : H.IsHomogeneous m := by
      simpa [H] using (isHomogeneous_C (Fin 3) c).mul ((linForm_isHomogeneous L).pow m)
    have hH_dehom : dehomogChart k j H = dehomogChart k j F := by
      rw [hdehom, map_mul, map_pow, ← hlin_dehom]
      have hC : dehomogChart k j (C c) = C c := by
        rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
      rw [hC]
    have hren_eq : rename σ H = rename σ F := by
      have hhom_ren : ∀ (P : MvPolynomial (Fin 3) k), P.IsHomogeneous m →
          (rename σ P).IsHomogeneous m := fun P hP ↦ by
        rw [P.as_sum, map_sum]
        refine IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
        rw [rename_monomial]
        intro t ht
        rw [coeff_monomial] at ht; split_ifs at ht with hts
        · subst hts
          have hdeg := hP (mem_support_iff.mp hs)
          rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp),
            ← Finsupp.weight_apply]; exact hdeg
        · exact absurd rfl ht
      have hH' := hhom_ren H hH_hom
      have hF' := hhom_ren F hF
      ext s
      by_cases hs : s 0 + s 1 + s 2 = m
      · let t : Fin 2 →₀ ℕ := Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1)
        have hmon_dehom : ∀ (u : Fin 3 →₀ ℕ) (r : k),
            dehomog2 k (monomial u r) =
              monomial (Finsupp.single 0 (u 0) + Finsupp.single 1 (u 1)) r := fun u r ↦ by
          change aeval ![X 0, X 1, (1 : MvPolynomial (Fin 2) k)] (monomial u r) = _
          rw [aeval_monomial, algebraMap_eq,
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
          rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
          simp [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        have hcoeff_dehom : ∀ (P : MvPolynomial (Fin 3) k), P.IsHomogeneous m →
            (dehomog2 k P).coeff t = P.coeff s := fun P hP ↦ by
          conv_lhs => rw [P.as_sum, map_sum, coeff_sum]
          refine (Finset.sum_eq_single s (fun u hu hus ↦ ?_) (fun hs' ↦ ?_)).trans ?_
          · rw [hmon_dehom, coeff_monomial]
            refine ite_eq_right_iff.mpr fun heq ↦ False.elim <| hus ?_
            have hu0 : u 0 = s 0 := by
              simpa [t, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] using
                congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
            have hu1 : u 1 = s 1 := by
              simpa [t, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] using
                congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
            have hu_deg := hP (mem_support_iff.mp hu)
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
              Fin.sum_univ_three] at hu_deg
            simp only [Pi.one_apply, smul_eq_mul, mul_one] at hu_deg
            have hu2 : u 2 = s 2 := by omega
            ext i; fin_cases i <;> assumption
          · rw [notMem_support_iff.mp hs', map_zero, map_zero]; rfl
          · rw [hmon_dehom, coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        rw [← hcoeff_dehom (rename σ H) hH', ← hcoeff_dehom (rename σ F) hF']
        exact congrArg (fun p : MvPolynomial (Fin 2) k ↦ p.coeff t) hH_dehom
      · have hzero : ∀ (P : MvPolynomial (Fin 3) k), P.IsHomogeneous m → P.coeff s = 0 :=
          fun P hP ↦ by
            by_contra hc; have hd := hP hc
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
              Fin.sum_univ_three] at hd
            simp only [Pi.one_apply, smul_eq_mul, mul_one] at hd
            exact hs hd
        rw [hzero (rename σ H) hH', hzero (rename σ F) hF']
    have := congrArg (rename σ.symm) hren_eq
    simpa [rename_rename] using this.symm
  exact ⟨L, hL0, hlin_dehom, hF_eq⟩

/-- If two nonzero linear forms `L₁, L₂ : Fin 3 → k` satisfy
`C c₁ * (lipLinF L₁) ^ m = C c₂ * (lipLinF L₂) ^ m` with `c₁, c₂ ≠ 0` and `1 ≤ m`, then `L₂` is
a nonzero scalar multiple of `L₁`. -/
theorem exists_smul_eq_of_linForm_pow_eq {k : Type u} [Field k]
    {L₁ L₂ : Fin 3 → k} {c₁ c₂ : k} {m : ℕ} (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0)
    (hc₂ : c₂ ≠ 0) (hm : 1 ≤ m)
    (heq : C c₁ * (lipLinF L₁) ^ m = C c₂ * (lipLinF L₂) ^ m) :
    ∃ lam : k, lam ≠ 0 ∧ L₂ = lam • L₁ := by
  have hcoeff_lin (L : Fin 3 → k) (i : Fin 3) :
      (lipLinF L).coeff (Finsupp.single i 1) = L i := by
    change (∑ j : Fin 3, C (L j) * X j).coeff (Finsupp.single i 1) = L i
    rw [coeff_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [coeff_C_mul, MvPolynomial.coeff_X, ite_eq_right_iff.mpr (fun h ↦ False.elim <| hji (by
        have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f j) h
        simp [Finsupp.single_eq_of_ne hji] at this)), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h), coeff_C_mul, MvPolynomial.coeff_X,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
  have hlin_nz : ∀ L : Fin 3 → k, L ≠ 0 → lipLinF L ≠ 0 := fun L hL h0 ↦ hL <| by
    ext i; rw [← hcoeff_lin L i, h0]; rfl
  have hlin_deg1 : ∀ L : Fin 3 → k, L ≠ 0 → (lipLinF L).totalDegree = 1 := fun L hL ↦ by
    refine le_antisymm ?_ ?_
    · exact (linForm_isHomogeneous L).totalDegree_le
    · obtain ⟨i, hi⟩ : ∃ i : Fin 3, L i ≠ 0 := by
        by_contra hall; push Not at hall; exact hL (funext hall)
      have hmem : Finsupp.single i 1 ∈ (lipLinF L).support := by
        rw [mem_support_iff, hcoeff_lin]; exact hi
      have hle : (Finsupp.single i 1).sum (fun _ e ↦ e) ≤ (lipLinF L).totalDegree :=
        Finset.le_sup (f := fun s : Fin 3 →₀ ℕ ↦ s.sum fun _ e ↦ e) hmem
      simpa using hle
  have hlin_prime : Prime (lipLinF L₁) := by
    rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
    have hnot_u : ¬ IsUnit (lipLinF L₁) := fun hu ↦ by
      obtain ⟨r, hr⟩ := isUnit_iff_exists_inv.mp hu
      have hr0 : r ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hr, h0, mul_zero])
      have hdeg := totalDegree_mul_eq_add_of_field (hlin_nz L₁ hL₁) hr0
      rw [hr, totalDegree_one, hlin_deg1 L₁ hL₁] at hdeg; omega
    refine ⟨hnot_u, fun a b hab ↦ ?_⟩
    have ha0 : a ≠ 0 := fun h0 ↦ hlin_nz L₁ hL₁ (by rw [hab, h0, zero_mul])
    have hb0 : b ≠ 0 := fun h0 ↦ hlin_nz L₁ hL₁ (by rw [hab, h0, mul_zero])
    have hsum := totalDegree_mul_eq_add_of_field ha0 hb0
    rw [← hab, hlin_deg1 L₁ hL₁] at hsum
    have hunit : ∀ (p : MvPolynomial (Fin 3) k), p ≠ 0 → p.totalDegree = 0 → IsUnit p :=
      fun p hp h0 ↦ by
        have hC := totalDegree_eq_zero_iff_eq_C.mp h0
        have hc0 : p.coeff 0 ≠ 0 := fun h ↦ hp (by rw [hC, h, map_zero])
        exact hC ▸ (isUnit_iff_ne_zero.mpr hc0).map C
    rcases (show a.totalDegree = 0 ∨ b.totalDegree = 0 by omega) with ha | hb
    · exact Or.inl (hunit a ha0 ha)
    · exact Or.inr (hunit b hb0 hb)
  have hdvd_pow : lipLinF L₁ ∣ (lipLinF L₂) ^ m := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    refine ⟨C (c₂⁻¹ * c₁) * (lipLinF L₁) ^ k', ?_⟩
    have h1 := congrArg (C c₂⁻¹ * ·) heq.symm
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₂, map_one, one_mul,
      ← mul_assoc, ← map_mul] at h1
    rw [h1, pow_succ']; ring
  obtain ⟨q, hq⟩ := hlin_prime.dvd_of_dvd_pow hdvd_pow
  have hq0 : q ≠ 0 := fun h0 ↦ hlin_nz L₂ hL₂ (by rw [hq, h0, mul_zero])
  have hq_deg0 : q.totalDegree = 0 := by
    have hsum := totalDegree_mul_eq_add_of_field (hlin_nz L₁ hL₁) hq0
    rw [← hq, hlin_deg1 L₁ hL₁, hlin_deg1 L₂ hL₂] at hsum; omega
  have hq_C := totalDegree_eq_zero_iff_eq_C.mp hq_deg0
  refine ⟨q.coeff 0, fun h0 ↦ hq0 (by rw [hq_C, h0, map_zero]), ?_⟩
  ext i
  have h1 := congrArg (fun p : MvPolynomial (Fin 3) k ↦ p.coeff (Finsupp.single i 1)) hq
  rw [hq_C, mul_comm, coeff_C_mul] at h1
  simpa [hcoeff_lin, Pi.smul_apply, smul_eq_mul] using h1

end PointBlowupFiberAlgebra

/-! ### Section 3: 3D Regular-Curve Section and 2D Point-Blowup Fiber Classification -/

section CurveBlowupFiberAlgebra

/-- Helper: if `φ : B →+* Polynomial D` is surjective onto polynomials over a DVR `D`,
`q ≤ Q` are primes of `B` containing `ker φ`, `q1 = q.map φ`, `Q1 = Q.map φ`,
`q1.comap C = ⊥`, `Q1.comap C = maximalIdeal D`, and `X - C α ∈ q1.map ιK`, then
`Localization.AtPrime Q ⧸ q · B_Q` is a regular local ring (isomorphic to `D`). -/
private lemma isRegularLocalRing_of_dvr_poly_section {B D : Type u} [CommRing B] [CommRing D]
    [IsRegularLocalRing D] [IsDiscreteValuationRing D]
    (φ : B →+* Polynomial D) (hφ_surj : Function.Surjective φ)
    {q Q : Ideal B} [q.IsPrime] [Q.IsPrime] (hqQ : q ≤ Q) (hker_le_q : RingHom.ker φ ≤ q)
    (hq1_C : (q.map φ).comap Polynomial.C = ⊥)
    (hQ1_C : (Q.map φ).comap Polynomial.C = maximalIdeal D)
    {α : FractionRing D}
    (hXsub_mem : Polynomial.X - Polynomial.C α ∈
      (q.map φ).map (Polynomial.mapRingHom (algebraMap D (FractionRing D)))) :
    IsRegularLocalRing (Localization.AtPrime Q ⧸
      q.map (algebraMap B (Localization.AtPrime Q))) := by
  let K := FractionRing D
  let q1 : Ideal (Polynomial D) := q.map φ
  let Q1 : Ideal (Polynomial D) := Q.map φ
  have _ : q1.IsPrime := isPrime_map_of_surjective_ker_le hφ_surj hker_le_q
  have _ : Q1.IsPrime := isPrime_map_of_surjective_ker_le hφ_surj (hker_le_q.trans hqQ)
  have hq1_comap : q1.comap φ = q := comap_map_of_surjective_ker_le hφ_surj hker_le_q
  have hq1_le_Q1 : q1 ≤ Q1 := Ideal.map_mono hqQ
  let ιK : Polynomial D →+* Polynomial K := Polynomial.mapRingHom (algebraMap D K)
  let _ : Algebra (Polynomial D) (Polynomial K) := ιK.toAlgebra
  have hloc_poly :
      IsLocalization ((nonZeroDivisors D).map Polynomial.C.toMonoidHom) (Polynomial K) :=
    Polynomial.isLocalization (nonZeroDivisors D) K
  have hdisj : Disjoint (((nonZeroDivisors D).map Polynomial.C.toMonoidHom) : Set (Polynomial D))
      (q1 : Set (Polynomial D)) := by
    rw [Set.disjoint_left]; rintro _ ⟨d, hd, rfl⟩ hmem
    exact nonZeroDivisors.ne_zero hd (Ideal.mem_bot.mp (hq1_C ▸ (hmem : Polynomial.C d ∈ q1)))
  have hqK_comap : (q1.map ιK).comap ιK = q1 :=
    IsLocalization.under_map_of_isPrime_disjoint ((nonZeroDivisors D).map Polynomial.C.toMonoidHom)
      (Polynomial K) (I := q1) inferInstance hdisj
  have hα_int : ∃ a : D, algebraMap D K a = α := by
    by_cases hα0 : α = 0
    · exact ⟨0, by rw [map_zero, hα0]⟩
    rcases ValuationRing.isInteger_or_isInteger D α with ⟨a, ha⟩ | ⟨b, hb⟩
    · exact ⟨a, ha⟩
    · have hbα : algebraMap D K b * α = 1 := by rw [hb, inv_mul_cancel₀ hα0]
      by_cases hbu : IsUnit b
      · obtain ⟨ub, rfl⟩ := hbu
        refine ⟨↑ub⁻¹, ?_⟩
        have hub0 : algebraMap D K (ub : D) ≠ 0 := fun h0 ↦
          ub.ne_zero (IsFractionRing.injective D K (h0.trans (map_zero _).symm))
        apply mul_left_cancel₀ hub0
        rw [← map_mul, Units.mul_inv, map_one, hbα]
      · exfalso
        have hbm : b ∈ maximalIdeal D := (IsLocalRing.mem_maximalIdeal b).mpr hbu
        have hCb_Q1 : Polynomial.C b ∈ Q1 := by rw [← hQ1_C] at hbm; exact hbm
        have hlin_q1 : Polynomial.C b * Polynomial.X - 1 ∈ q1 := by
          rw [← hqK_comap, Ideal.mem_comap]
          have hmap_lin : ιK (Polynomial.C b * Polynomial.X - 1) =
              Polynomial.C (algebraMap D K b) * (Polynomial.X - Polynomial.C α) := by
            change Polynomial.map (algebraMap D K) (Polynomial.C b * Polynomial.X - 1) = _
            rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
              Polynomial.map_one, mul_sub, ← map_mul, hbα, map_one]
          rw [hmap_lin]; exact (q1.map ιK).mul_mem_left _ hXsub_mem
        have h1_Q1 : (1 : Polynomial D) ∈ Q1 := by
          simpa using sub_mem (Q1.mul_mem_right Polynomial.X hCb_Q1) (hq1_le_Q1 hlin_q1)
        exact ‹Q1.IsPrime›.ne_top ((Ideal.eq_top_iff_one Q1).mpr h1_Q1)
  obtain ⟨a, ha⟩ := hα_int
  have hXsub_q1 : Polynomial.X - Polynomial.C a ∈ q1 := by
    rw [← hqK_comap, Ideal.mem_comap]; simpa [ιK, ha] using hXsub_mem
  let ev : Polynomial D →+* D := Polynomial.evalRingHom a
  let ψD : B →+* D := ev.comp φ
  have hψD_surj : Function.Surjective ψD :=
    (show Function.Surjective ev from fun d ↦ ⟨Polynomial.C d, by simp [ev]⟩).comp hφ_surj
  have hker_ev : RingHom.ker ev = q1 := by
    refine le_antisymm ?_ ?_
    · intro g hg
      obtain ⟨h, hh⟩ := Polynomial.dvd_iff_isRoot.mpr (hg : g.IsRoot a)
      rw [hh]; exact q1.mul_mem_right h hXsub_q1
    · intro g hg
      have hdiv : g - Polynomial.C (g.eval a) ∈ Ideal.span {Polynomial.X - Polynomial.C a} := by
        rw [Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot]; simp [Polynomial.IsRoot]
      have hC_q1 : Polynomial.C (g.eval a) ∈ q1 := by
        simpa using sub_mem hg (((Ideal.span_singleton_le_iff_mem q1).mpr hXsub_q1) hdiv)
      exact Ideal.mem_bot.mp (hq1_C ▸ (hC_q1 : Polynomial.C (g.eval a) ∈ q1))
  have hker_ψD : RingHom.ker ψD = q := by
    ext b; change φ b ∈ RingHom.ker ev ↔ b ∈ q
    rw [hker_ev]; exact SetLike.ext_iff.mp hq1_comap b
  have _ : (Q.map ψD).IsPrime := isPrime_map_of_surjective_ker_le hψD_surj (hker_ψD.le.trans hqQ)
  obtain ⟨eLoc⟩ := localization_quotient_equiv_of_surjective ψD hψD_surj Q (hker_ψD.le.trans hqQ)
  have hQ_map_max : Q.map ψD = maximalIdeal D := by
    refine le_antisymm (IsLocalRing.le_maximalIdeal ‹(Q.map ψD).IsPrime›.ne_top) fun d hd ↦ ?_
    have hCd : Polynomial.C d ∈ Q1 := by rw [← hQ1_C] at hd; exact hd
    obtain ⟨b, hbQ, hφb⟩ := (Ideal.mem_map_iff_of_surjective φ hφ_surj).mp hCd
    have hψb : ψD b = d := by change ev (φ b) = d; rw [hφb]; simp [ev]
    exact hψb ▸ Ideal.mem_map_of_mem ψD hbQ
  have hloc_D : IsRegularLocalRing (Localization.AtPrime (Q.map ψD)) :=
    .of_ringEquiv (RingEquiv.ofBijective (algebraMap D _)
      (IsLocalization.atUnits D (Q.map ψD).primeCompl fun x hx ↦
        IsLocalRing.notMem_maximalIdeal.mp (hQ_map_max ▸ hx)).bijective)
  have hker_map : (RingHom.ker ψD).map (algebraMap B (Localization.AtPrime Q)) =
      q.map (algebraMap B (Localization.AtPrime Q)) := by rw [hker_ψD]
  exact .of_ringEquiv (((Ideal.quotEquivOfEq hker_map.symm).trans eLoc).symm)

/-- **Regularity of an equimultiple curve section on the `u`-chart of a regular-curve blowup**:
if `p = Ideal.span {u, z}`, `f ∈ p^m \ 𝔪^{m+1}` (`1 ≤ m = ordMax f`),
`algebraMap S B f = u^m * f_B`, and `q ≤ Q` are primes of `B = (u, z).affineBlowup u` with
`q.comap = p`, `Q.comap = 𝔪_S`, `ringKrullDim B_q = 2`, and `ordMax (algebraMap B B_q f_B) = m`,
then `B_Q ⧸ q · B_Q` is a regular local ring (isomorphic to the DVR `S ⧸ p`). -/
theorem curveBlowup_dim3_equimultiple_section_regular {S : Type u} [CommRing S]
    [IsRegularLocalRing S] (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {f : S} (hf0 : f ≠ 0)
    (hm : 1 ≤ ordMax f) (hf_curve : f ∈ Ideal.span {u, z} ^ ordMax f)
    {f_B : (Ideal.span {u, z}).affineBlowup u (Localization.Away u)}
    (hf_eq : algebraMap S _ f = algebraMap S _ u ^ ordMax f * f_B)
    (q Q : Ideal ((Ideal.span {u, z}).affineBlowup u (Localization.Away u)))
    [q.IsPrime] [Q.IsPrime] (hqQ : q ≤ Q)
    (hq_over : q.comap (algebraMap S _) = Ideal.span {u, z})
    (hQ_over : Q.comap (algebraMap S _) = maximalIdeal S)
    (hq_dim : ringKrullDim (Localization.AtPrime q) = 2)
    (hord_q : ordMax (algebraMap _ (Localization.AtPrime q) f_B) = ordMax f) :
    IsRegularLocalRing (Localization.AtPrime Q ⧸
      q.map (algebraMap ((Ideal.span {u, z}).affineBlowup u (Localization.Away u))
        (Localization.AtPrime Q))) := by
  classical
  let p : Ideal S := Ideal.span {u, z}
  let B := p.affineBlowup u (Localization.Away u)
  let D := S ⧸ p
  let K := FractionRing D
  let m := ordMax f
  have ⟨hregD, hp_prime, hdimD, _⟩ := span_pair_dim3_props hdim hspan
  have _ : IsRegularLocalRing D := hregD
  have _ : IsDiscreteValuationRing D :=
    (IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one).mpr hdimD
  have _ : IsRegularRing B := isRegularRing_curveBlowup_u hdim hspan
  have _ : IsRegularLocalRing (Localization.AtPrime q) := inferInstance
  let e_poly := mvPolyFinTwoNeZeroEquivPolynomial D
  let φ : B →+* Polynomial D :=
    e_poly.toRingHom.comp ((curveBlowupQuotEquiv hdim hspan).toRingHom.comp
      (Ideal.Quotient.mk (Ideal.span {algebraMap S B u})))
  have hφ_surj : Function.Surjective φ :=
    e_poly.surjective.comp ((curveBlowupQuotEquiv hdim hspan).surjective.comp
      Ideal.Quotient.mk_surjective)
  have hφ_alg : ∀ r : S, φ (algebraMap S B r) = Polynomial.C (Ideal.Quotient.mk p r) := fun r ↦ by
    change e_poly (curveBlowupQuotEquiv hdim hspan _) = _
    rw [curveBlowupQuotEquiv_algebraMap]; exact mvPolyFinTwoNeZeroEquivPolynomial_C _
  have huI : u ∈ p := Ideal.subset_span (by simp)
  have hzI : z ∈ p := Ideal.subset_span (by simp)
  have hφ_z : φ ⟨divBy z u, Ideal.divBy_mem_affineBlowup hzI⟩ = Polynomial.X := by
    change e_poly (curveBlowupQuotEquiv hdim hspan _) = _
    rw [curveBlowupQuotEquiv_divBy_z]; exact mvPolyFinTwoNeZeroEquivPolynomial_X _
  have hker_φ : RingHom.ker φ = Ideal.span {algebraMap S B u} := by
    ext b
    change e_poly (curveBlowupQuotEquiv hdim hspan
      (Ideal.Quotient.mk (Ideal.span {algebraMap S B u}) b)) = 0 ↔ _
    rw [map_eq_zero_iff _ e_poly.injective,
      map_eq_zero_iff _ (curveBlowupQuotEquiv hdim hspan).injective,
      Ideal.Quotient.eq_zero_iff_mem]
  have hker_le_q : RingHom.ker φ ≤ q := by
    rw [hker_φ, Ideal.span_singleton_le_iff_mem, ← Ideal.mem_comap, hq_over]; exact huI
  have hker_le_Q : RingHom.ker φ ≤ Q := hker_le_q.trans hqQ
  let q1 : Ideal (Polynomial D) := q.map φ
  let Q1 : Ideal (Polynomial D) := Q.map φ
  have _ : q1.IsPrime := isPrime_map_of_surjective_ker_le hφ_surj hker_le_q
  have _ : Q1.IsPrime := isPrime_map_of_surjective_ker_le hφ_surj hker_le_Q
  have hq1_comap : q1.comap φ = q := comap_map_of_surjective_ker_le hφ_surj hker_le_q
  have hQ1_comap : Q1.comap φ = Q := comap_map_of_surjective_ker_le hφ_surj hker_le_Q
  have hq1_le_Q1 : q1 ≤ Q1 := Ideal.map_mono hqQ
  have hq1_C : q1.comap Polynomial.C = ⊥ := by
    ext d; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Ideal.mem_comap, ← hφ_alg r, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    change algebraMap S B r ∈ q1.comap φ ↔ r ∈ p
    rw [hq1_comap]; exact SetLike.ext_iff.mp hq_over r
  have hQ1_C : Q1.comap Polynomial.C = maximalIdeal D := by
    ext d; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Ideal.mem_comap, ← hφ_alg r]
    change algebraMap S B r ∈ Q1.comap φ ↔ Ideal.Quotient.mk p r ∈ maximalIdeal D
    rw [hQ1_comap]
    change r ∈ Q.comap (algebraMap S B) ↔ _
    rw [hQ_over, ← IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk p)
      Ideal.Quotient.mk_surjective]
    exact ⟨fun hr ↦ Ideal.mem_map_of_mem _ hr, fun hr ↦ by
      obtain ⟨r', hr', heq⟩ :=
        (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hr
      have hdiff : r - r' ∈ p := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, heq, sub_self])
      simpa using add_mem (IsLocalRing.le_maximalIdeal hp_prime.ne_top hdiff) hr'⟩
  let ιK : Polynomial D →+* Polynomial K := Polynomial.mapRingHom (algebraMap D K)
  let _ : Algebra (Polynomial D) (Polynomial K) := ιK.toAlgebra
  have hloc_poly :
      IsLocalization ((nonZeroDivisors D).map Polynomial.C.toMonoidHom) (Polynomial K) :=
    Polynomial.isLocalization (nonZeroDivisors D) K
  have hdisj : Disjoint (((nonZeroDivisors D).map Polynomial.C.toMonoidHom) : Set (Polynomial D))
      (q1 : Set (Polynomial D)) := by
    rw [Set.disjoint_left]; rintro _ ⟨d, hd, rfl⟩ hmem
    exact nonZeroDivisors.ne_zero hd (Ideal.mem_bot.mp (hq1_C ▸ (hmem : Polynomial.C d ∈ q1)))
  let qK : Ideal (Polynomial K) := q1.map ιK
  have _ : qK.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint ((nonZeroDivisors D).map Polynomial.C.toMonoidHom)
      (Polynomial K) q1 inferInstance hdisj
  have hqK_comap : qK.comap ιK = q1 :=
    IsLocalization.under_map_of_isPrime_disjoint ((nonZeroDivisors D).map Polynomial.C.toMonoidHom)
      (Polynomial K) (I := q1) inferInstance hdisj
  have hq1_ne : q1 ≠ ⊥ := fun h0 ↦ by
    have hq_eq : q = Ideal.span {algebraMap S B u} := by rw [← hq1_comap, h0, ← hker_φ]; rfl
    have hmax_princ : maximalIdeal (Localization.AtPrime q) =
        Ideal.span {algebraMap B (Localization.AtPrime q) (algebraMap S B u)} := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q (Localization.AtPrime q)]
      exact (congrArg (Ideal.map (algebraMap B (Localization.AtPrime q))) hq_eq).trans
        (by rw [Ideal.map_span, Set.image_singleton])
    have hrank : (maximalIdeal (Localization.AtPrime q)).spanFinrank ≤ 1 := by
      rw [hmax_princ]
      exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans (by simp)
    have hdim_le1 : ringKrullDim (Localization.AtPrime q) ≤ 1 := by
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal]
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast hrank)
    rw [hq_dim] at hdim_le1; exact absurd hdim_le1 (by decide)
  have hqK_ne : qK ≠ ⊥ := fun h0 ↦ hq1_ne (by
    rw [← hqK_comap, h0, eq_bot_iff]
    intro x hx; rw [Ideal.mem_comap, Ideal.mem_bot] at hx
    exact Ideal.mem_bot.mpr
      (Polynomial.map_injective (algebraMap D K) (IsFractionRing.injective D K)
        (hx.trans (Polynomial.map_zero (algebraMap D K)).symm)))
  obtain ⟨c, hc_eq⟩ := exists_homog_expansion_pair m hf_curve
  have hfB_sum := strictTransform_eq_sum_divBy_pow hzI hc_eq hf_eq
  have hφ_fB : φ f_B =
      ∑ k : Fin (m + 1), Polynomial.C (Ideal.Quotient.mk p (c k)) * Polynomial.X ^ k.1 := by
    rw [hfB_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, map_pow, hφ_alg, hφ_z]
  have hP_deg : (ιK (φ f_B)).natDegree ≤ m :=
    (Polynomial.natDegree_map_le (f := algebraMap D K) (p := φ f_B)).trans <| by
      rw [hφ_fB]
      exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ k.2)
  have hP_ne : ιK (φ f_B) ≠ 0 := fun h0 ↦ by
    have hφ0 : φ f_B = 0 :=
      Polynomial.map_injective (algebraMap D K) (IsFractionRing.injective D K)
        (h0.trans (Polynomial.map_zero (algebraMap D K)).symm)
    rw [hφ_fB] at hφ0
    exact homog_poly_ne_zero_of_notMem_pow (hspan ▸ Ideal.subset_span (by simp))
      (hspan ▸ Ideal.subset_span (by simp)) hc_eq (notMem_maximalIdeal_pow_ordMax_succ hf0)
      (Ideal.Quotient.mk p) (fun r hr ↦ IsLocalRing.le_maximalIdeal hp_prime.ne_top
        (Ideal.Quotient.eq_zero_iff_mem.mp hr)) hφ0
  have hfBq_ne : algebraMap B (Localization.AtPrime q) f_B ≠ 0 := fun h0 ↦ by
    rw [h0, ordMax_zero] at hord_q; omega
  obtain ⟨r, hrq, hrfB⟩ := exists_notMem_mul_mem_pow_of_mem_loc_pow q
    (hord_q ▸ mem_maximalIdeal_pow_ordMax hfBq_ne)
  have hprod_qK : ιK (φ r) * ιK (φ f_B) ∈ qK ^ m := by
    rw [← map_mul, ← map_mul, ← Ideal.map_pow ιK, ← Ideal.map_pow φ]
    exact Ideal.mem_map_of_mem ιK (Ideal.mem_map_of_mem φ hrfB)
  have hφr_not : ιK (φ r) ∉ qK := fun h ↦ hrq (hq1_comap ▸ (hqK_comap ▸ h))
  obtain ⟨α, _, _, hqK_eq, _⟩ :=
    eq_span_X_sub_C_of_mul_mem_pow hqK_ne hm hP_ne hP_deg hφr_not hprod_qK
  have hXsub_mem : Polynomial.X - Polynomial.C α ∈ qK := hqK_eq ▸ Ideal.mem_span_singleton_self _
  exact isRegularLocalRing_of_dvr_poly_section φ hφ_surj hqQ hker_le_q hq1_C hQ1_C hXsub_mem

/-- Pattern-matching 2-element regular parameter tuple (`pairTuple x y 0 = x` definitionally). -/
def pairTuple {R : Type u} (x y : R) : Fin 2 → R
  | 0 => x
  | 1 => y

theorem span_range_pairTuple {R : Type u} [CommRing R] [IsLocalRing R]
    {x y : R} (hspan : Ideal.span {x, y} = maximalIdeal R) :
    Ideal.span (Set.range (pairTuple x y)) = maximalIdeal R := by
  rw [← hspan]; congr 1; ext a
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
    IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  change (x = a ∨ y = a) ↔ (a = x ∨ a = y); tauto

theorem span_image_lt_two_pairTuple {R : Type u} [CommRing R] [IsLocalRing R]
    {x y : R} (hspan : Ideal.span {x, y} = maximalIdeal R) :
    maximalIdeal R = Ideal.span (pairTuple x y '' {j : Fin 2 | (j : ℕ) < 2}) := by
  rw [← span_range_pairTuple hspan]; congr 1; ext a
  simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, j.2, hj⟩, fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩⟩

theorem spanFinrank_maximalIdeal_eq_two {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) : (maximalIdeal R).spanFinrank = 2 := by
  have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  rw [hdim] at h; exact Nat.cast_injective (WithBot.coe_injective (by simpa using h))

/-- If `Q : Ideal B` lies over `maximalIdeal R`, then `algebraMap R (Localization.AtPrime Q)` is
a local ring homomorphism. -/
theorem isLocalHom_algebraMap_localization_of_comap {R B : Type u} [CommRing R] [IsLocalRing R]
    [CommRing B] [Algebra R B] {Q : Ideal B} [Q.IsPrime]
    (hQ : Q.comap (algebraMap R B) = maximalIdeal R) :
    IsLocalHom (algebraMap R (Localization.AtPrime Q)) := by
  refine ⟨fun r hr ↦ ?_⟩
  by_contra hru
  have hrm : r ∈ maximalIdeal R := (IsLocalRing.mem_maximalIdeal r).mpr hru
  have hrQ : algebraMap R B r ∈ Q := by rw [← hQ] at hrm; exact hrm
  have hrm' : algebraMap R (Localization.AtPrime Q) r ∈ maximalIdeal (Localization.AtPrime Q) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q (Localization.AtPrime Q)]
    exact Ideal.mem_map_of_mem _ hrQ
  exact ((IsLocalRing.mem_maximalIdeal _).mp hrm') hr

/-- Fiber ring equivalence `B ⧸ (x_B) ≃+* MvPolynomial {j : Fin 2 // j ≠ 0} (ResidueField R)`
on the `x`-chart of the 2D point blowup. -/
noncomputable def pointBlowupDim2QuotEquiv {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) {x y : R} (hspan : Ideal.span {x, y} = maximalIdeal R) :
    let B := (maximalIdeal R).affineBlowup x (Localization.Away x)
    (B ⧸ Ideal.span {algebraMap R B x}) ≃+*
      MvPolynomial {j : Fin 2 // j ≠ 0} (ResidueField R) :=
  let a : R := pairTuple x y (Fin.castLE (le_refl 2) (0 : Fin 2))
  let B := (maximalIdeal R).affineBlowup a (Localization.Away a)
  have ha : a ∈ maximalIdeal R := hspan ▸ Ideal.subset_span (by simp [a, pairTuple])
  let _ : Algebra (R ⧸ maximalIdeal R) (B ⧸ Ideal.span {algebraMap R B a}) :=
    IsRegularLocalRing.affineBlowupQuotientAlgebra ha
  let e1 := IsRegularLocalRing.mvPolynomialAlgEquivAffineBlowupQuotient (le_refl 2)
    (span_range_pairTuple hspan) (spanFinrank_maximalIdeal_eq_two hdim)
    (span_image_lt_two_pairTuple hspan) (0 : Fin 2)
  e1.symm.toRingEquiv

/-- Surjective fiber homomorphism from the `x`-chart of the 2D point blowup
`(maximalIdeal R).affineBlowup x (Localization.Away x)` onto `Polynomial (ResidueField R)`,
killing `algebraMap R B x` and sending `y / x ↦ X`. -/
noncomputable def pointBlowupDim2FiberHom {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) {x y : R} (hspan : Ideal.span {x, y} = maximalIdeal R) :
    (maximalIdeal R).affineBlowup x (Localization.Away x) →+* Polynomial (ResidueField R) :=
  let B := (maximalIdeal R).affineBlowup x (Localization.Away x)
  (mvPolyFinTwoNeZeroEquivPolynomial (ResidueField R)).toRingHom.comp
    ((pointBlowupDim2QuotEquiv hdim hspan).toRingHom.comp
      (Ideal.Quotient.mk (Ideal.span {algebraMap R B x})))

theorem pointBlowupDim2FiberHom_surjective {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) {x y : R} (hspan : Ideal.span {x, y} = maximalIdeal R) :
    Function.Surjective (pointBlowupDim2FiberHom hdim hspan) :=
  (mvPolyFinTwoNeZeroEquivPolynomial (ResidueField R)).surjective.comp
    ((pointBlowupDim2QuotEquiv hdim hspan).surjective.comp Ideal.Quotient.mk_surjective)

theorem pointBlowupDim2FiberHom_ker {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) {x y : R} (hspan : Ideal.span {x, y} = maximalIdeal R) :
    RingHom.ker (pointBlowupDim2FiberHom hdim hspan) =
      Ideal.span {algebraMap R ((maximalIdeal R).affineBlowup x (Localization.Away x)) x} := by
  let B := (maximalIdeal R).affineBlowup x (Localization.Away x)
  ext b
  change mvPolyFinTwoNeZeroEquivPolynomial (ResidueField R)
    (pointBlowupDim2QuotEquiv hdim hspan
      (Ideal.Quotient.mk (Ideal.span {algebraMap R B x}) b)) = 0 ↔ _
  rw [map_eq_zero_iff _ (mvPolyFinTwoNeZeroEquivPolynomial (ResidueField R)).injective,
    map_eq_zero_iff _ (pointBlowupDim2QuotEquiv hdim hspan).injective,
    Ideal.Quotient.eq_zero_iff_mem]

theorem pointBlowupDim2FiberHom_algebraMap {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) {x y : R} (hspan : Ideal.span {x, y} = maximalIdeal R) (r : R) :
    pointBlowupDim2FiberHom hdim hspan (algebraMap R _ r) = Polynomial.C (residue R r) := by
  let a : R := pairTuple x y (Fin.castLE (le_refl 2) (0 : Fin 2))
  let B := (maximalIdeal R).affineBlowup a (Localization.Away a)
  have ha : a ∈ maximalIdeal R := hspan ▸ Ideal.subset_span (by simp [a, pairTuple])
  let _ : Algebra (R ⧸ maximalIdeal R) (B ⧸ Ideal.span {algebraMap R B a}) :=
    IsRegularLocalRing.affineBlowupQuotientAlgebra ha
  let e1 := IsRegularLocalRing.mvPolynomialAlgEquivAffineBlowupQuotient (le_refl 2)
    (span_range_pairTuple hspan) (spanFinrank_maximalIdeal_eq_two hdim)
    (span_image_lt_two_pairTuple hspan) (0 : Fin 2)
  have h1 : pointBlowupDim2QuotEquiv hdim hspan
      (Ideal.Quotient.mk (Ideal.span {algebraMap R _ x}) (algebraMap R _ r)) =
      MvPolynomial.C (residue R r) := by
    have hmk : Ideal.Quotient.mk (Ideal.span {algebraMap R B a}) (algebraMap R B r) =
        algebraMap (R ⧸ maximalIdeal R) (B ⧸ Ideal.span {algebraMap R B a})
          (Ideal.Quotient.mk (maximalIdeal R) r) := rfl
    change e1.symm (Ideal.Quotient.mk (Ideal.span {algebraMap R B a}) (algebraMap R B r)) = _
    rw [hmk, e1.symm.commutes]; rfl
  exact (congrArg (mvPolyFinTwoNeZeroEquivPolynomial (ResidueField R)) h1).trans
    (mvPolyFinTwoNeZeroEquivPolynomial_C (residue R r))

theorem pointBlowupDim2FiberHom_divBy {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) {x y : R} (hspan : Ideal.span {x, y} = maximalIdeal R) :
    have hy : y ∈ maximalIdeal R := hspan ▸ Ideal.subset_span (by simp)
    pointBlowupDim2FiberHom hdim hspan
      (⟨divBy y x, Ideal.divBy_mem_affineBlowup hy⟩ :
        (maximalIdeal R).affineBlowup x (Localization.Away x)) = Polynomial.X := by
  intro hy
  have h1 : pointBlowupDim2QuotEquiv hdim hspan
      (Ideal.Quotient.mk (Ideal.span {algebraMap R _ x})
        (⟨divBy y x, Ideal.divBy_mem_affineBlowup hy⟩ :
          (maximalIdeal R).affineBlowup x (Localization.Away x))) =
      MvPolynomial.X ⟨1, by decide⟩ :=
    IsRegularLocalRing.mvPolynomialAlgEquivAffineBlowupQuotient_symm_mk (le_refl 2)
      (span_range_pairTuple hspan) (spanFinrank_maximalIdeal_eq_two hdim)
      (span_image_lt_two_pairTuple hspan) (0 : Fin 2) ⟨1, by decide⟩
  exact (congrArg (mvPolyFinTwoNeZeroEquivPolynomial (ResidueField R)) h1).trans
    (mvPolyFinTwoNeZeroEquivPolynomial_X ⟨1, by decide⟩)

/-- Abstract helper: if `φ : B →+* ResidueField R` satisfies `φ (algebraMap R B r) = residue R r`
and `Q = RingHom.ker φ`, then `ResidueField.map (algebraMap R (Localization.AtPrime Q))` is
surjective. -/
private lemma surjective_residueField_map_of_ker {R B : Type u} [CommRing R] [IsLocalRing R]
    [CommRing B] [Algebra R B] (φ : B →+* ResidueField R)
    (hφ_alg : ∀ r : R, φ (algebraMap R B r) = residue R r)
    (Q : Ideal B) [Q.IsPrime] (hQ_ker : Q = RingHom.ker φ)
    [IsLocalHom (algebraMap R (Localization.AtPrime Q))] :
    Function.Surjective (ResidueField.map (algebraMap R (Localization.AtPrime Q))) := by
  let BQ := Localization.AtPrime Q
  intro z
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨b, ⟨t, ht⟩, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl w
  have ht_nz : φ t ≠ 0 := fun h0 ↦ ht (show t ∈ Q by rw [hQ_ker, RingHom.mem_ker]; exact h0)
  obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective (φ b * (φ t)⁻¹)
  refine ⟨residue R r, ?_⟩
  rw [ResidueField.map_residue]
  change Ideal.Quotient.mk (maximalIdeal BQ) (algebraMap R BQ r) =
    Ideal.Quotient.mk (maximalIdeal BQ) (IsLocalization.mk' BQ b ⟨t, ht⟩)
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
    ← IsLocalization.AtPrime.map_eq_maximalIdeal Q BQ]
  have hdiff_Q : algebraMap R B r * t - b ∈ Q := by
    rw [hQ_ker, RingHom.mem_ker, map_sub, map_mul, hφ_alg, hr, mul_assoc,
      inv_mul_cancel₀ ht_nz, mul_one, sub_self]
  obtain ⟨ut, hut⟩ := IsLocalization.map_units BQ ⟨t, ht⟩
  have hut' : (↑ut⁻¹ : BQ) * algebraMap B BQ t = 1 := by rw [← hut]; exact Units.inv_mul ut
  have hspec : algebraMap B BQ t * IsLocalization.mk' BQ b ⟨t, ht⟩ = algebraMap B BQ b :=
    IsLocalization.mk'_spec' BQ b ⟨t, ht⟩
  have hmk : (↑ut⁻¹ : BQ) * algebraMap B BQ b = IsLocalization.mk' BQ b ⟨t, ht⟩ := by
    rw [← hspec, ← mul_assoc, hut', one_mul]
  have hmul_eq : algebraMap R BQ r - IsLocalization.mk' BQ b ⟨t, ht⟩ =
      (↑ut⁻¹ : BQ) * algebraMap B BQ (algebraMap R B r * t - b) := by
    rw [map_sub, map_mul, mul_sub, ← IsScalarTower.algebraMap_apply R B BQ r,
      show (↑ut⁻¹ : BQ) * (algebraMap R BQ r * algebraMap B BQ t) =
        ((↑ut⁻¹ : BQ) * algebraMap B BQ t) * algebraMap R BQ r by ring, hut', one_mul, hmk]
  rw [hmul_eq]; exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hdiff_Q)

/-- Helper: given `Q.map ψ = Ideal.span {X - C α}` on the `x`-chart of the 2D point blowup,
construct `c : R` with `residue R c = α`, `Q.IsMaximal`, surjective `ResidueField.map`, and
explicit regular coordinates `x, y - c * x` / `x', y'`. -/
private lemma pointBlowup_dim2_coords_of_map_eq {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) {x y : R} (hspan : Ideal.span {x, y} = maximalIdeal R)
    (Q : Ideal ((maximalIdeal R).affineBlowup x (Localization.Away x))) [Q.IsPrime]
    (hQ_over : Q.comap (algebraMap R _) = maximalIdeal R)
    [IsLocalHom (algebraMap R (Localization.AtPrime Q))]
    (α : ResidueField R)
    (hQ_map_eq : Q.map (pointBlowupDim2FiberHom hdim hspan) =
      Ideal.span {Polynomial.X - Polynomial.C α}) :
    let B := (maximalIdeal R).affineBlowup x (Localization.Away x)
    ∃ c : R, residue R c = α ∧
      Q.IsMaximal ∧
      Function.Surjective (ResidueField.map (algebraMap R (Localization.AtPrime Q))) ∧
      Ideal.span {x, y - c * x} = maximalIdeal R ∧
      Ideal.span {algebraMap R (Localization.AtPrime Q) x,
        algebraMap B (Localization.AtPrime Q)
          ⟨divBy (y - c * x) x, Ideal.divBy_mem_affineBlowup
            (Ideal.sub_mem _ (hspan ▸ Ideal.subset_span (by simp))
              (Ideal.mul_mem_left _ c (hspan ▸ Ideal.subset_span (by simp))))⟩} =
        maximalIdeal (Localization.AtPrime Q) ∧
      algebraMap R (Localization.AtPrime Q) (y - c * x) =
        algebraMap R (Localization.AtPrime Q) x *
          algebraMap B (Localization.AtPrime Q)
            ⟨divBy (y - c * x) x, Ideal.divBy_mem_affineBlowup
              (Ideal.sub_mem _ (hspan ▸ Ideal.subset_span (by simp))
                (Ideal.mul_mem_left _ c (hspan ▸ Ideal.subset_span (by simp))))⟩ := by
  intro B
  let ψ := pointBlowupDim2FiberHom hdim hspan
  have hx_m : x ∈ maximalIdeal R := hspan ▸ Ideal.subset_span (by simp)
  have hy_m : y ∈ maximalIdeal R := hspan ▸ Ideal.subset_span (by simp)
  have hsurj : Function.Surjective ψ := pointBlowupDim2FiberHom_surjective hdim hspan
  have hker_eq : RingHom.ker ψ = Ideal.span {algebraMap R B x} :=
    pointBlowupDim2FiberHom_ker hdim hspan
  have hker_le : RingHom.ker ψ ≤ Q := by
    rw [hker_eq, Ideal.span_singleton_le_iff_mem, ← Ideal.mem_comap, hQ_over]; exact hx_m
  have hQ_comap : (Q.map ψ).comap ψ = Q := comap_map_of_surjective_ker_le hsurj hker_le
  obtain ⟨c, hc⟩ := IsLocalRing.residue_surjective α
  let ev : Polynomial (ResidueField R) →+* ResidueField R := Polynomial.evalRingHom α
  have hker_ev : RingHom.ker ev = Ideal.span {Polynomial.X - Polynomial.C α} := by
    ext g; rw [RingHom.mem_ker, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot]; rfl
  have hQ_ker : Q = RingHom.ker (ev.comp ψ) := by rw [← hQ_comap, hQ_map_eq, ← hker_ev]; rfl
  have hQ_max : Q.IsMaximal :=
    hQ_ker ▸ RingHom.ker_isMaximal_of_surjective (ev.comp ψ)
      ((show Function.Surjective ev from fun r ↦ ⟨Polynomial.C r, by simp [ev]⟩).comp hsurj)
  have hsurj_res :
      Function.Surjective (ResidueField.map (algebraMap R (Localization.AtPrime Q))) :=
    surjective_residueField_map_of_ker (ev.comp ψ) (fun r ↦ by
      change ev (ψ (algebraMap R B r)) = residue R r
      rw [pointBlowupDim2FiberHom_algebraMap]; simp [ev]) Q hQ_ker
  have hspan_y0 : Ideal.span {x, y - c * x} = maximalIdeal R := by
    rw [← hspan]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro a (ha | ha)
      · rw [ha]; exact Ideal.subset_span (by simp)
      · rw [ha]; exact Ideal.sub_mem _ (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ c (Ideal.subset_span (by simp)))
    · rintro a (ha | ha)
      · rw [ha]; exact Ideal.subset_span (by simp)
      · rw [ha, show y = (y - c * x) + c * x by ring]
        exact Ideal.add_mem _ (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ c (Ideal.subset_span (by simp)))
  have hy0_m : y - c * x ∈ maximalIdeal R := hspan_y0 ▸ Ideal.subset_span (by simp)
  let y_B : B := ⟨divBy y x, Ideal.divBy_mem_affineBlowup hy_m⟩
  let y0_B : B := ⟨divBy (y - c * x) x, Ideal.divBy_mem_affineBlowup hy0_m⟩
  have hyB_mul : algebraMap R B x * y_B = algebraMap R B y := Subtype.ext (algebraMap_mul_divBy y x)
  have hy0_mul : algebraMap R B x * y0_B = algebraMap R B (y - c * x) :=
    Subtype.ext (algebraMap_mul_divBy (y - c * x) x)
  have hy0_eq : y0_B = y_B - algebraMap R B c := by
    apply (Ideal.isRegular_algebraMap_affineBlowup (I := maximalIdeal R) (a := x)).left
    dsimp only; rw [hy0_mul, mul_sub, hyB_mul, map_sub, map_mul]; ring
  have hψ_y0 : ψ y0_B = Polynomial.X - Polynomial.C α := by
    rw [hy0_eq, map_sub, pointBlowupDim2FiberHom_divBy, pointBlowupDim2FiberHom_algebraMap, hc]
  have hQ_span : Q = Ideal.span {algebraMap R B x, y0_B} := by
    refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
    · intro b hb
      obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (hQ_map_eq ▸ Ideal.mem_map_of_mem ψ hb)
      obtain ⟨b', hb'⟩ := hsurj g
      have hdiff_ker : b - y0_B * b' ∈ RingHom.ker ψ := by
        rw [RingHom.mem_ker, map_sub, map_mul, hψ_y0, hb', hg, sub_self]
      rw [hker_eq] at hdiff_ker
      have h1 : b - y0_B * b' ∈ Ideal.span {algebraMap R B x, y0_B} :=
        Ideal.span_mono (by simp) hdiff_ker
      have h2 : y0_B * b' ∈ Ideal.span {algebraMap R B x, y0_B} :=
        Ideal.mul_mem_right b' _ (Ideal.subset_span (by simp))
      simpa using Ideal.add_mem _ h1 h2
    · rintro b (hb | hb)
      · rw [hb]; change algebraMap R B x ∈ Q; rw [← Ideal.mem_comap, hQ_over]; exact hx_m
      · rw [hb]; change y0_B ∈ Q; rw [← hQ_comap, hQ_map_eq, Ideal.mem_comap, hψ_y0]
        exact Ideal.mem_span_singleton_self _
  have hmax_loc : Ideal.span {algebraMap R (Localization.AtPrime Q) x,
      algebraMap B (Localization.AtPrime Q) y0_B} = maximalIdeal (Localization.AtPrime Q) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q (Localization.AtPrime Q)]
    exact ((congrArg (Ideal.map (algebraMap B (Localization.AtPrime Q))) hQ_span).trans
      (by rw [Ideal.map_span, Set.image_pair]; rfl)).symm
  have hrel_loc : algebraMap R (Localization.AtPrime Q) (y - c * x) =
      algebraMap R (Localization.AtPrime Q) x * algebraMap B (Localization.AtPrime Q) y0_B := by
    have h1 := congrArg (algebraMap B (Localization.AtPrime Q)) hy0_mul.symm
    rw [map_mul] at h1
    exact h1
  exact ⟨c, hc, hQ_max, hsurj_res, hspan_y0, hmax_loc, hrel_loc⟩

/-- **2D point-blowup equimultiple chart classification**: on a 2D regular local ring `R` with
`Ideal.span {x, y} = maximalIdeal R`, `f ≠ 0`, `1 ≤ m = ordMax f`, `algebraMap R B f = x^m * f_B`,
any height-2 prime `Q` over `maximalIdeal R` with `ordMax (f_B)_Q = m` has:
1. `Q.map ψ = Ideal.span {X - C α}` and `ψ f_B = C c₀ * (X - C α)^m` (`c₀ ≠ 0`);
2. `Q.IsMaximal` and surjective `ResidueField.map (algebraMap R B_Q)`;
3. Explicit coordinates `y₀ = y - c * x` with `Ideal.span {x, y₀} = maximalIdeal R`,
   `maximalIdeal B_Q = Ideal.span {x', y'}`, and `algebraMap R B_Q y₀ = x' * y'`. -/
theorem pointBlowup_dim2_chart_classification {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) {x y : R} (hspan : Ideal.span {x, y} = maximalIdeal R)
    {f : R} (hf0 : f ≠ 0) (hm : 1 ≤ ordMax f)
    {f_B : (maximalIdeal R).affineBlowup x (Localization.Away x)}
    (hf_eq : algebraMap R _ f = algebraMap R _ x ^ ordMax f * f_B)
    (Q : Ideal ((maximalIdeal R).affineBlowup x (Localization.Away x))) [Q.IsPrime]
    (hQ_over : Q.comap (algebraMap R _) = maximalIdeal R)
    (hQ_dim : ringKrullDim (Localization.AtPrime Q) = 2)
    (hord_Q : ordMax (algebraMap _ (Localization.AtPrime Q) f_B) = ordMax f) :
    have _ : IsLocalHom (algebraMap R (Localization.AtPrime Q)) :=
      isLocalHom_algebraMap_localization_of_comap hQ_over
    let B := (maximalIdeal R).affineBlowup x (Localization.Away x)
    let ψ := pointBlowupDim2FiberHom hdim hspan
    ∃ (α c₀ : ResidueField R) (c : R),
      c₀ ≠ 0 ∧ residue R c = α ∧
      Q.map ψ = Ideal.span {Polynomial.X - Polynomial.C α} ∧
      ψ f_B = Polynomial.C c₀ * (Polynomial.X - Polynomial.C α) ^ ordMax f ∧
      Q.IsMaximal ∧
      Function.Surjective (ResidueField.map (algebraMap R (Localization.AtPrime Q))) ∧
      Ideal.span {x, y - c * x} = maximalIdeal R ∧
      Ideal.span {algebraMap R (Localization.AtPrime Q) x,
        algebraMap B (Localization.AtPrime Q)
          ⟨divBy (y - c * x) x, Ideal.divBy_mem_affineBlowup
            (Ideal.sub_mem _ (hspan ▸ Ideal.subset_span (by simp))
              (Ideal.mul_mem_left _ c (hspan ▸ Ideal.subset_span (by simp))))⟩} =
        maximalIdeal (Localization.AtPrime Q) ∧
      algebraMap R (Localization.AtPrime Q) (y - c * x) =
        algebraMap R (Localization.AtPrime Q) x *
          algebraMap B (Localization.AtPrime Q)
            ⟨divBy (y - c * x) x, Ideal.divBy_mem_affineBlowup
              (Ideal.sub_mem _ (hspan ▸ Ideal.subset_span (by simp))
                (Ideal.mul_mem_left _ c (hspan ▸ Ideal.subset_span (by simp))))⟩ := by
  classical
  intro _ B ψ
  let m := ordMax f
  have _ : IsRegularRing B :=
    IsRegularLocalRing.isRegularRing_affineBlowup_of_regularSystem (le_refl 2)
      (span_range_pairTuple hspan) (spanFinrank_maximalIdeal_eq_two hdim)
      (span_image_lt_two_pairTuple hspan) (0 : Fin 2)
  have _ : IsRegularLocalRing (Localization.AtPrime Q) := inferInstance
  have hx_m : x ∈ maximalIdeal R := hspan ▸ Ideal.subset_span (by simp)
  have hy_m : y ∈ maximalIdeal R := hspan ▸ Ideal.subset_span (by simp)
  have hsurj : Function.Surjective ψ := pointBlowupDim2FiberHom_surjective hdim hspan
  have hker_eq : RingHom.ker ψ = Ideal.span {algebraMap R B x} :=
    pointBlowupDim2FiberHom_ker hdim hspan
  have hker_le : RingHom.ker ψ ≤ Q := by
    rw [hker_eq, Ideal.span_singleton_le_iff_mem, ← Ideal.mem_comap, hQ_over]; exact hx_m
  have _ : (Q.map ψ).IsPrime := isPrime_map_of_surjective_ker_le hsurj hker_le
  have hQ_comap : (Q.map ψ).comap ψ = Q := comap_map_of_surjective_ker_le hsurj hker_le
  have hQ_map_ne : Q.map ψ ≠ ⊥ := fun h0 ↦ by
    have hQ_eq : Q = Ideal.span {algebraMap R B x} := by rw [← hQ_comap, h0, ← hker_eq]; rfl
    have hmax_princ : maximalIdeal (Localization.AtPrime Q) =
        Ideal.span {algebraMap R (Localization.AtPrime Q) x} := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q (Localization.AtPrime Q)]
      exact (congrArg (Ideal.map (algebraMap B (Localization.AtPrime Q))) hQ_eq).trans
        (by rw [Ideal.map_span, Set.image_singleton]; rfl)
    have hrank : (maximalIdeal (Localization.AtPrime Q)).spanFinrank ≤ 1 := by
      rw [hmax_princ]
      exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans (by simp)
    have hdim_le1 : ringKrullDim (Localization.AtPrime Q) ≤ 1 := by
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal]
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast hrank)
    rw [hQ_dim] at hdim_le1; exact absurd hdim_le1 (by decide)
  obtain ⟨coeffs, hcoeffs⟩ :=
    exists_homog_expansion_pair m (hspan.symm ▸ mem_maximalIdeal_pow_ordMax hf0)
  have hfB_sum := strictTransform_eq_sum_divBy_pow hy_m hcoeffs hf_eq
  have hψ_fB : ψ f_B =
      ∑ k : Fin (m + 1), Polynomial.C (residue R (coeffs k)) * Polynomial.X ^ k.1 := by
    rw [hfB_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_mul, map_pow, pointBlowupDim2FiberHom_algebraMap, pointBlowupDim2FiberHom_divBy]
  have hψ_deg : (ψ f_B).natDegree ≤ m := by
    rw [hψ_fB]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ k.2)
  have hψ_ne : ψ f_B ≠ 0 := by
    rw [hψ_fB]
    exact homog_poly_ne_zero_of_notMem_pow hx_m hy_m hcoeffs
      (notMem_maximalIdeal_pow_ordMax_succ hf0) (residue R)
      (fun r hr ↦ Ideal.Quotient.eq_zero_iff_mem.mp hr)
  have hfBQ_ne : algebraMap B (Localization.AtPrime Q) f_B ≠ 0 := fun h0 ↦ by
    rw [h0, ordMax_zero] at hord_Q; omega
  obtain ⟨r, hrQ, hrfB⟩ := exists_notMem_mul_mem_pow_of_mem_loc_pow Q
    (hord_Q ▸ mem_maximalIdeal_pow_ordMax hfBQ_ne)
  have hprod : ψ r * ψ f_B ∈ (Q.map ψ) ^ m := by
    rw [← map_mul, ← Ideal.map_pow ψ Q m]; exact Ideal.mem_map_of_mem ψ hrfB
  have hψr_not : ψ r ∉ Q.map ψ := fun h ↦ hrQ (hQ_comap ▸ h)
  obtain ⟨α, c₀, hc₀, hQ_map_eq, hψ_fB_eq⟩ :=
    eq_span_X_sub_C_of_mul_mem_pow hQ_map_ne hm hψ_ne hψ_deg hψr_not hprod
  obtain ⟨c, hc, hQ_max, hsurj_res, hspan_y0, hmax_loc, hrel_loc⟩ :=
    pointBlowup_dim2_coords_of_map_eq hdim hspan Q hQ_over α hQ_map_eq
  exact ⟨α, c₀, c, hc₀, hc, hQ_map_eq, hψ_fB_eq, hQ_max, hsurj_res, hspan_y0, hmax_loc, hrel_loc⟩

/-- **2D cross-chart overlap**: on a 2D regular local ring `R` with
`Ideal.span {x, y} = maximalIdeal R`, `f ≠ 0`, `1 ≤ m = ordMax f`, if
`ψ_x f_Bx = C c₀ * (X - C α)^m` on the `x`-chart AND `ψ_y f_By = C c₁ * (X - C β)^m` (`c₁ ≠ 0`) on
the `y`-chart, then `α ≠ 0`. -/
theorem pointBlowup_dim2_cross_chart_ne_zero {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) {x y : R} (hspan : Ideal.span {x, y} = maximalIdeal R)
    {f : R} (hf0 : f ≠ 0) (hm : 1 ≤ ordMax f)
    {f_Bx : (maximalIdeal R).affineBlowup x (Localization.Away x)}
    (hfx : algebraMap R _ f = algebraMap R _ x ^ ordMax f * f_Bx)
    {f_By : (maximalIdeal R).affineBlowup y (Localization.Away y)}
    (hfy : algebraMap R _ f = algebraMap R _ y ^ ordMax f * f_By)
    {α β c₀ c₁ : ResidueField R} (hc₁ : c₁ ≠ 0)
    (hψx : pointBlowupDim2FiberHom hdim hspan f_Bx =
      Polynomial.C c₀ * (Polynomial.X - Polynomial.C α) ^ ordMax f)
    (hψy : pointBlowupDim2FiberHom hdim
      (by rw [← hspan]; congr 1; ext a
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm] :
        Ideal.span {y, x} = maximalIdeal R) f_By =
      Polynomial.C c₁ * (Polynomial.X - Polynomial.C β) ^ ordMax f) :
    α ≠ 0 := by
  intro hα0; subst hα0
  let m := ordMax f
  have hx_m : x ∈ maximalIdeal R := hspan ▸ Ideal.subset_span (by simp)
  have hy_m : y ∈ maximalIdeal R := hspan ▸ Ideal.subset_span (by simp)
  obtain ⟨coeffs, hcoeffs⟩ := exists_homog_expansion_pair m
    (hspan.symm ▸ mem_maximalIdeal_pow_ordMax hf0)
  have hsum_x : pointBlowupDim2FiberHom hdim hspan f_Bx =
      ∑ k : Fin (m + 1), Polynomial.C (residue R (coeffs k)) * Polynomial.X ^ k.1 := by
    rw [strictTransform_eq_sum_divBy_pow hy_m hcoeffs hfx, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_mul, map_pow, pointBlowupDim2FiberHom_algebraMap, pointBlowupDim2FiberHom_divBy]
  have hspan_yx : Ideal.span {y, x} = maximalIdeal R := by
    rw [← hspan]; congr 1; ext a; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm]
  have hcoeffs_rev : f = ∑ k : Fin (m + 1), coeffs k.rev * y ^ (m - k.1) * x ^ k.1 := by
    rw [hcoeffs]
    refine Finset.sum_equiv Fin.revPerm (fun _ ↦ by simp) fun k _ ↦ ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
    have h1 : m - (m + 1 - (k.1 + 1)) = k.1 := by omega
    have h2 : m + 1 - (k.1 + 1) = m - k.1 := by omega
    rw [h1, h2]; ring
  have hsum_y : pointBlowupDim2FiberHom hdim hspan_yx f_By =
      ∑ k : Fin (m + 1), Polynomial.C (residue R (coeffs k.rev)) * Polynomial.X ^ k.1 := by
    rw [strictTransform_eq_sum_divBy_pow hx_m hcoeffs_rev hfy, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_mul, map_pow, pointBlowupDim2FiberHom_algebraMap, pointBlowupDim2FiberHom_divBy]
  have hck_zero : ∀ k : Fin (m + 1), k.1 < m → residue R (coeffs k) = 0 := fun k hk ↦ by
    have hcoeff := congrArg (fun p : Polynomial (ResidueField R) ↦ p.coeff k.1)
      (hsum_x.symm.trans hψx)
    have hcsum : (∑ x : Fin (m + 1), Polynomial.C (residue R (coeffs x)) *
          Polynomial.X ^ x.1).coeff k.1 =
        ∑ x : Fin (m + 1), (Polynomial.C (residue R (coeffs x)) * Polynomial.X ^ x.1).coeff k.1 :=
      map_sum (Polynomial.lcoeff (ResidueField R) k.1) _ _
    rw [map_zero, sub_zero, hcsum,
      Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (by omega)] at hcoeff
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by
      rw [Polynomial.coeff_C_mul_X_pow,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hlk (Fin.ext h.symm))])
      (fun h ↦ absurd (Finset.mem_univ k) h),
      Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hcoeff
    exact hcoeff
  have hconst : pointBlowupDim2FiberHom hdim hspan_yx f_By =
      Polynomial.C (residue R (coeffs (Fin.last m))) := by
    rw [hsum_y, Fin.sum_univ_succ]
    have hsum0 : ∑ k : Fin m,
        Polynomial.C (residue R (coeffs k.succ.rev)) * Polynomial.X ^ (k.1 + 1) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hk : k.succ.rev.1 < m := by simp [Fin.val_rev]; omega
        rw [hck_zero _ hk, map_zero, zero_mul]
    simp [Fin.rev_zero, hsum0]
  have hdeg_eq := congrArg Polynomial.natDegree (hconst.symm.trans hψy)
  rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul hc₁, Polynomial.natDegree_pow,
    Polynomial.natDegree_X_sub_C, mul_one] at hdeg_eq
  omega

end CurveBlowupFiberAlgebra

end AlgebraicGeometry
