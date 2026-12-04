module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.HypersurfaceGrading
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlanarKernel

import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.HigherDerivationSlice
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Base Linear Hypersurface Localization and Coordinate Linearizability

This module provides the algebraic reductions from the base linear hypersurface quotient
`BaseQuot Q f = K[X_σ, Y, Z_0, Z_1] / (Q(X_σ) Y + f(Z_0, Z_1))` to the bivariate polynomial ring
`MvPolynomial (Fin 2) L` over `L = FractionRing (MvPolynomial σ K)`:

- `MvPolynomial.irreducible_map_fractionRing_mvPolynomial`: irreducibility of `f` persists over
  `FractionRing (MvPolynomial σ K)` whenever `K` is an infinite field and `σ` is finite.
- `MvPolynomial.baseQuotLocAlgEquiv`: identifies the localization of `BaseQuot Q f` at the nonzero
  polynomials in `K[X_σ]` with `MvPolynomial (Fin 2) (FractionRing (MvPolynomial σ K))`.
- `MvPolynomial.exists_LFI_mvPolynomial_of_baseQuot`: lifts an LFI higher derivation on
  `BaseQuot Q f` killing all `X_i` to an `L`-linear LFI higher derivation on
  `MvPolynomial (Fin 2) L`.
- `MvPolynomial.isLinearizable_or_exists_isCoordinate_adjoin_of_exists_LFI_baseQuot_killing_X_and_f`
  and
  `MvPolynomial.isLinearizable_or_exists_isCoordinate_adjoin_of_exists_LFI_baseQuot_killing_X_and_Y`
  : deduce `IsLinearizable f ∨ ∃ u, u.IsCoordinate ∧ f ∈ Algebra.adjoin K {u}` when a nontrivial
  LFI on `BaseQuot Q f` kills all `X_i` together with `f` (or `Y`).
- `MvPolynomial.isLinearizable_of_exists_LFI_baseQuot_killing_X_and_f` and
  `MvPolynomial.isLinearizable_of_exists_LFI_baseQuot_killing_X_and_Y`: deduce `IsLinearizable f`
  under geometric irreducibility of `f` over an algebraically closed extension.
- `MvPolynomial.isLinearizable_of_coordinate_poly_factor`: deduces `IsLinearizable fL` over a field
  `L` from a coordinate-function-field factorization `-fL = c * t^k * P(t)^d` (`1 ≤ k`, `2 ≤ d`).
-/

public section

open Algebra Algebra.HigherDerivation

namespace MvPolynomial

open PaperLib.MvPolynomial

/-! ### 1. Irreducibility persistence over rational function fields -/

section IrreducibilityPersistence

private lemma not_isUnit_of_exists_support_ne_zero {F : Type*} [Field F]
    {p : MvPolynomial (Fin 2) F} (h : ∃ m ∈ p.support, m ≠ 0) : ¬ IsUnit p := by
  classical
  rcases h with ⟨m, hm, hm0⟩
  intro hu
  rcases hu.exists_right_inv with ⟨q, hpq⟩
  have hex : ∃ j : Fin 2, m j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hm0 (Finsupp.ext hall)
  rcases hex with ⟨j, hmj⟩
  have hdeg0 : ∀ (p' q' : MvPolynomial (Fin 2) F), p' * q' = 1 →
      ∀ m' ∈ p'.support, m' 0 = 0 := by
    intro p' q' h1 m' hm'
    have hmul := congr_arg (finSuccEquiv F 1) h1
    rw [map_mul, map_one] at hmul
    have hp0 : finSuccEquiv F 1 p' ≠ 0 := left_ne_zero_of_mul_eq_one hmul
    have hq0 : finSuccEquiv F 1 q' ≠ 0 := right_ne_zero_of_mul_eq_one hmul
    have hnd : (finSuccEquiv F 1 p').natDegree + (finSuccEquiv F 1 q').natDegree = 0 := by
      rw [← Polynomial.natDegree_mul hp0 hq0, hmul, Polynomial.natDegree_one]
    have hndp : (finSuccEquiv F 1 p').natDegree = 0 := by omega
    by_contra hne0
    have hcoeff_ne : ((finSuccEquiv F 1 p').coeff (m' 0)) ≠ 0 := by
      intro hc0
      have hcc := congr_arg (fun r : MvPolynomial (Fin 1) F ↦
        r.coeff (Finsupp.single 0 (m' 1))) hc0
      rw [finSuccEquiv_coeff_coeff] at hcc
      have hcons : Finsupp.cons (m' 0) (Finsupp.single (0 : Fin 1) (m' 1)) = m' := by
        ext i
        fin_cases i
        · simp
        · change (Finsupp.cons (m' 0) (Finsupp.single (0 : Fin 1) (m' 1))) (Fin.succ 0) = m' 1
          rw [Finsupp.cons_succ, Finsupp.single_eq_same]
      rw [hcons] at hcc
      exact (mem_support_iff.mp hm') (by simpa using hcc)
    have hle : m' 0 ≤ (finSuccEquiv F 1 p').natDegree :=
      Polynomial.le_natDegree_of_ne_zero hcoeff_ne
    omega
  fin_cases j
  · exact hmj (hdeg0 p q hpq m hm)
  · let sw : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    have hpq' : rename sw p * rename sw q = 1 := by
      rw [← map_mul, hpq, map_one]
    have hm' : Finsupp.mapDomain sw m ∈ (rename sw p).support := by
      rw [mem_support_iff, coeff_rename_mapDomain sw sw.injective]
      exact mem_support_iff.mp hm
    have h0 := hdeg0 (rename sw p) (rename sw q) hpq' _ hm'
    have hmap : Finsupp.mapDomain sw m 0 = m 1 := by
      have : (0 : Fin 2) = sw 1 := by decide
      rw [this, Finsupp.mapDomain_apply_of_injective sw.injective]
    rw [hmap] at h0
    exact hmj h0

private lemma exists_support_ne_zero_of_ne_zero_not_isUnit {F : Type*} [Field F]
    {p : MvPolynomial (Fin 2) F} (hp0 : p ≠ 0) (hnu : ¬ IsUnit p) :
    ∃ m ∈ p.support, m ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  have hpC : p = C (p.coeff 0) := by
    ext m
    by_cases hm : m = 0
    · subst hm; simp
    · simp only [coeff_C, Ne.symm hm, ↓reduceIte]
      by_contra hne
      exact hm (hall m (mem_support_iff.mpr hne))
  have hc0 : p.coeff 0 ≠ 0 := fun h0 ↦ hp0 (by rw [hpC, h0, map_zero])
  exact hnu (hpC ▸ (IsUnit.mk0 (p.coeff 0) hc0).map C)

/-- Over an infinite field `K` and finite variable type `σ`, irreducibility of a bivariate
polynomial `f : MvPolynomial (Fin 2) K` persists over `FractionRing (MvPolynomial σ K)`. -/
theorem irreducible_map_fractionRing_mvPolynomial {K σ : Type*} [Field K] [Infinite K] [Finite σ]
    {f : MvPolynomial (Fin 2) K} (hf : Irreducible f) :
    Irreducible (MvPolynomial.map (algebraMap K (FractionRing (MvPolynomial σ K))) f) := by
  classical
  let R := MvPolynomial σ K
  let L := FractionRing R
  let fL := MvPolynomial.map (algebraMap K L) f
  have hKL_inj : Function.Injective (algebraMap K L) := (algebraMap K L).injective
  have hRL_inj : Function.Injective (algebraMap R L) := IsFractionRing.injective R L
  have hfL_ne : fL ≠ 0 := fun h0 ↦
    hf.ne_zero (map_injective (algebraMap K L) hKL_inj (h0.trans (map_zero _).symm))
  have hfL_nu : ¬ IsUnit fL := by
    obtain ⟨m, hm, hm0⟩ := exists_mem_support_ne_zero_of_irreducible hf
    refine not_isUnit_of_exists_support_ne_zero ⟨m, ?_, hm0⟩
    rw [mem_support_iff, coeff_map]
    exact fun h0 ↦ (mem_support_iff.mp hm) (hKL_inj (h0.trans (map_zero _).symm))
  refine ⟨hfL_nu, fun g h hgh ↦ ?_⟩
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hg_nu, hh_nu⟩
  have hg_ne : g ≠ 0 := fun h0 ↦ hfL_ne (hgh.trans (by rw [h0, zero_mul]))
  have hh_ne : h ≠ 0 := fun h0 ↦ hfL_ne (hgh.trans (by rw [h0, mul_zero]))
  obtain ⟨mg, hmg, hmg0⟩ := exists_support_ne_zero_of_ne_zero_not_isUnit hg_ne hg_nu
  obtain ⟨mh, hmh, hmh0⟩ := exists_support_ne_zero_of_ne_zero_not_isUnit hh_ne hh_nu
  have hex_frac : ∀ x : L, ∃ (num : R) (den : nonZeroDivisors R),
      algebraMap R L den.1 * x = algebraMap R L num := fun x ↦ by
    obtain ⟨⟨num, den⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors R) x
    exact ⟨num, den, by rw [mul_comm]; exact hx⟩
  let numOf : L → R := fun x ↦ Classical.choose (hex_frac x)
  let denOf : L → nonZeroDivisors R := fun x ↦ Classical.choose (Classical.choose_spec (hex_frac x))
  have hspec : ∀ x : L, algebraMap R L (denOf x).1 * x = algebraMap R L (numOf x) := fun x ↦
    Classical.choose_spec (Classical.choose_spec (hex_frac x))
  have hclear : ∀ p : MvPolynomial (Fin 2) L, ∃ (D : nonZeroDivisors R)
      (P : MvPolynomial (Fin 2) R),
      MvPolynomial.map (algebraMap R L) P = C (algebraMap R L D.1) * p := fun p ↦ by
    let D : nonZeroDivisors R := ∏ m ∈ p.support, denOf (p.coeff m)
    let P : MvPolynomial (Fin 2) R := ∑ m ∈ p.support,
      monomial m ((∏ m' ∈ p.support.erase m, (denOf (p.coeff m')).1) * numOf (p.coeff m))
    refine ⟨D, P, ?_⟩
    rw [map_sum]
    conv_rhs => rw [p.as_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [map_monomial, C_mul_monomial]
    congr 1
    have hD_eq : D.1 = (∏ m' ∈ p.support.erase m, (denOf (p.coeff m')).1) *
        (denOf (p.coeff m)).1 := by
      have hD_prod : D.1 = ∏ m' ∈ p.support, (denOf (p.coeff m')).1 :=
        map_prod (nonZeroDivisors R).subtype (fun m' ↦ denOf (p.coeff m')) p.support
      rw [hD_prod, ← Finset.mul_prod_erase p.support (fun m' ↦ (denOf (p.coeff m')).1) hm,
        mul_comm]
    rw [map_mul, hD_eq, map_mul, mul_assoc, hspec (p.coeff m)]
  obtain ⟨Dg, G, hG⟩ := hclear g
  obtain ⟨Dh, H, hH⟩ := hclear h
  have hGH : C (Dg.1 * Dh.1) * MvPolynomial.map (C : K →+* R) f = G * H := by
    apply map_injective (algebraMap R L) hRL_inj
    rw [map_mul, map_mul (MvPolynomial.map (algebraMap R L)) G H, hG, hH, map_C, map_mul,
      MvPolynomial.map_map]
    have hcomp : (algebraMap R L).comp (C : K →+* R) = algebraMap K L := by
      ext k; exact (IsScalarTower.algebraMap_apply K R L k).symm
    rw [hcomp]
    change C (algebraMap R L Dg.1 * algebraMap R L Dh.1) * fL = _
    rw [map_mul, show fL = g * h from hgh]
    ring
  have hGmg : G.coeff mg ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun p : MvPolynomial (Fin 2) L ↦ p.coeff mg) hG
    rw [coeff_map, h0, map_zero, coeff_C_mul] at h1
    have hDg0 : algebraMap R L Dg.1 ≠ 0 := fun hD0 ↦
      nonZeroDivisors.ne_zero Dg.2 (hRL_inj (hD0.trans (map_zero _).symm))
    exact mul_ne_zero hDg0 (mem_support_iff.mp hmg) h1.symm
  have hHmh : H.coeff mh ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun p : MvPolynomial (Fin 2) L ↦ p.coeff mh) hH
    rw [coeff_map, h0, map_zero, coeff_C_mul] at h1
    have hDh0 : algebraMap R L Dh.1 ≠ 0 := fun hD0 ↦
      nonZeroDivisors.ne_zero Dh.2 (hRL_inj (hD0.trans (map_zero _).symm))
    exact mul_ne_zero hDh0 (mem_support_iff.mp hmh) h1.symm
  have hprod_ne : Dg.1 * Dh.1 * G.coeff mg * H.coeff mh ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (nonZeroDivisors.ne_zero Dg.2)
      (nonZeroDivisors.ne_zero Dh.2)) hGmg) hHmh
  obtain ⟨α, hα⟩ := exists_aeval_ne_zero_of_infinite hprod_ne
  rw [map_mul, map_mul, map_mul] at hα
  have hαD : aeval α (Dg.1 * Dh.1) ≠ 0 := by
    rw [map_mul]
    exact left_ne_zero_of_mul (left_ne_zero_of_mul hα)
  have hαG : aeval α (G.coeff mg) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hα)
  have hαH : aeval α (H.coeff mh) ≠ 0 := right_ne_zero_of_mul hα
  let ev : R →+* K := (aeval α).toRingHom
  have hevC : ev.comp (C : K →+* R) = RingHom.id K := by
    ext k; exact aeval_C α k
  have hfacK : f = (C (aeval α (Dg.1 * Dh.1))⁻¹ * MvPolynomial.map ev G) *
      MvPolynomial.map ev H := by
    have h1 := congr_arg (MvPolynomial.map ev) hGH
    rw [map_mul, map_mul (MvPolynomial.map ev) G H, map_C, MvPolynomial.map_map, hevC, map_id] at h1
    have h2 := congr_arg (fun p ↦ C (aeval α (Dg.1 * Dh.1))⁻¹ * p) h1
    rw [← mul_assoc, ← map_mul] at h2
    change C ((aeval α (Dg.1 * Dh.1))⁻¹ * aeval α (Dg.1 * Dh.1)) * f = _ at h2
    rw [inv_mul_cancel₀ hαD, map_one, one_mul, ← mul_assoc] at h2
    exact h2
  have hGα_nu : ¬ IsUnit (C (aeval α (Dg.1 * Dh.1))⁻¹ * MvPolynomial.map ev G) := by
    refine not_isUnit_of_exists_support_ne_zero ⟨mg, ?_, hmg0⟩
    rw [mem_support_iff, coeff_C_mul, coeff_map]
    exact mul_ne_zero (inv_ne_zero hαD) hαG
  have hHα_nu : ¬ IsUnit (MvPolynomial.map ev H) := by
    refine not_isUnit_of_exists_support_ne_zero ⟨mh, ?_, hmh0⟩
    rw [mem_support_iff, coeff_map]
    exact hαH
  rcases hf.isUnit_or_isUnit hfacK with h1 | h2
  · exact hGα_nu h1
  · exact hHα_nu h2

end IrreducibilityPersistence

/-! ### 2. Localization of `BaseQuot Q f` at `K[X_σ] \ {0}` -/

section BaseQuotLocalization

variable {K : Type*} [Field K] {σ : Type*}

/-- The multiplicative submonoid of `BaseQuot Q f` consisting of nonzero polynomials in `K[X_σ]`. -/
@[expose] noncomputable def baseQuotXSubmonoid (Q : MvPolynomial σ K) (f : MvPolynomial (Fin 2) K) :
    Submonoid (BaseQuot Q f) :=
  (nonZeroDivisors (MvPolynomial σ K)).map
    ((Ideal.Quotient.mk (Ideal.span {basePoly Q f})).comp
      (rename (Sum.inl : σ → σ ⊕ Unit ⊕ Fin 2)).toRingHom).toMonoidHom

private lemma mk_rename_inl_ne_zero {Q : MvPolynomial σ K} (hQ : Q ≠ 0)
    {f : MvPolynomial (Fin 2) K} (hf : Irreducible f) {p : MvPolynomial σ K} (hp : p ≠ 0) :
    Ideal.Quotient.mk (Ideal.span {basePoly Q f})
      (rename (Sum.inl : σ → σ ⊕ Unit ⊕ Fin 2) p) ≠ 0 := by
  intro h0
  rw [Ideal.Quotient.eq_zero_iff_mem, basePoly_def,
    ← ker_linearHypersurfaceFracHom hQ (exists_mem_support_ne_zero_of_irreducible hf) 0] at h0
  have hev : ∀ q : MvPolynomial σ K, linearHypersurfaceFracHom Q f 0 (rename Sum.inl q) =
      algebraMap (MvPolynomial (σ ⊕ Fin 2) K) (FractionRing (MvPolynomial (σ ⊕ Fin 2) K))
        (rename Sum.inl q) := fun q ↦ by
    induction q using MvPolynomial.induction_on with
    | C a =>
      rw [rename_C, rename_C, C_eq_algebraMap, AlgHom.commutes, C_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply K (MvPolynomial (σ ⊕ Fin 2) K)]
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, ← map_add, ← map_add]
    | mul_X p₁ i ih =>
      rw [map_mul, map_mul, map_mul, map_mul, rename_X, rename_X, ih]
      congr 1
      have hX : ∀ g : σ ⊕ Unit ⊕ Fin 2 → FractionRing (MvPolynomial (σ ⊕ Fin 2) K),
          aeval (R := K) g (X (Sum.inl i)) = g (Sum.inl i) := fun g ↦ aeval_X g (Sum.inl i)
      exact hX _
  change linearHypersurfaceFracHom Q f 0 (rename Sum.inl p) = 0 at h0
  rw [hev p] at h0
  have h1 : (rename (Sum.inl : σ → σ ⊕ Fin 2) p) = 0 :=
    IsFractionRing.injective _ _ (h0.trans (map_zero _).symm)
  exact hp (rename_injective Sum.inl Sum.inl_injective (h1.trans (map_zero _).symm))

/-- Every element of `baseQuotXSubmonoid Q f` is a non-zero-divisor in `BaseQuot Q f`. -/
theorem baseQuotXSubmonoid_le_nonZeroDivisors {Q : MvPolynomial σ K} (hQ : Q ≠ 0)
    {f : MvPolynomial (Fin 2) K} (hf : Irreducible f) :
    baseQuotXSubmonoid Q f ≤ nonZeroDivisors (BaseQuot Q f) := by
  have : IsDomain (BaseQuot Q f) :=
    isDomain_quotient_linearHypersurface hQ (exists_mem_support_ne_zero_of_irreducible hf) 0
  rintro _ ⟨p, hp, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (mk_rename_inl_ne_zero hQ hf (nonZeroDivisors.ne_zero hp))

/-- Canonical `K`-algebra map from `BaseQuot Q f` to
`MvPolynomial (Fin 2) (FractionRing (MvPolynomial σ K))` sending `Y ↦ -Q⁻¹ f`. -/
noncomputable def baseQuotToMvPolyL {Q : MvPolynomial σ K} (hQ : Q ≠ 0)
    (f : MvPolynomial (Fin 2) K) :
    BaseQuot Q f →ₐ[K] MvPolynomial (Fin 2) (FractionRing (MvPolynomial σ K)) :=
  let R := MvPolynomial σ K
  let L := FractionRing R
  let toL : MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K →ₐ[K] MvPolynomial (Fin 2) L :=
    aeval fun v ↦ match v with
      | Sum.inl i => C (algebraMap R L (X i))
      | Sum.inr (Sum.inl ()) => -C (algebraMap R L Q)⁻¹ * MvPolynomial.map (algebraMap K L) f
      | Sum.inr (Sum.inr j) => X j
  have htoL_inl : ∀ p : R, toL (rename Sum.inl p) = C (algebraMap R L p) := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have hKRL : algebraMap R L (C a) = algebraMap K L a := by
        rw [C_eq_algebraMap, ← IsScalarTower.algebraMap_apply K R L]
      rw [rename_C, C_eq_algebraMap, AlgHom.commutes, hKRL, C_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply K L (MvPolynomial (Fin 2) L)]
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
    | mul_X p₁ i ih =>
      rw [map_mul, map_mul, map_mul, map_mul, rename_X, ih]
      simp [toL]
  have htoL_Z : ∀ g : MvPolynomial (Fin 2) K,
      toL (rename (Sum.inr ∘ Sum.inr) g) = MvPolynomial.map (algebraMap K L) g := fun g ↦ by
    induction g using MvPolynomial.induction_on with
    | C a =>
      rw [rename_C, map_C, C_eq_algebraMap, AlgHom.commutes, C_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply K L (MvPolynomial (Fin 2) L)]
    | add g₁ g₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
    | mul_X g₁ j ih =>
      rw [map_mul, map_mul, map_mul, rename_X, ih]
      simp [toL]
  Ideal.Quotient.liftₐ (Ideal.span {basePoly Q f}) toL fun a ha ↦ by
    rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩
    rw [map_mul]
    have hpoly : toL (basePoly Q f) = 0 := by
      rw [basePoly_def, linearHypersurface_def, map_zero, add_zero, map_add, map_mul,
        htoL_inl Q, htoL_Z f]
      have hY : toL (X (Sum.inr (Sum.inl ()))) =
          -C (algebraMap R L Q)⁻¹ * MvPolynomial.map (algebraMap K L) f := by
        simp [toL]
      have hQ0 : algebraMap R L Q ≠ 0 := fun h0 ↦
        hQ (IsFractionRing.injective R L (h0.trans (map_zero _).symm))
      rw [hY]
      calc
        C (algebraMap R L Q) * (-C (algebraMap R L Q)⁻¹ * MvPolynomial.map (algebraMap K L) f) +
            MvPolynomial.map (algebraMap K L) f
          = -(C (algebraMap R L Q * (algebraMap R L Q)⁻¹)) * MvPolynomial.map (algebraMap K L) f +
              MvPolynomial.map (algebraMap K L) f := by rw [map_mul]; ring
        _ = 0 := by rw [mul_inv_cancel₀ hQ0, map_one]; ring
    rw [hpoly, zero_mul]

/-- Value of `baseQuotToMvPolyL` on `mk (X (Sum.inl i))`. -/
@[simp]
theorem baseQuotToMvPolyL_mk_X_inl {Q : MvPolynomial σ K} (hQ : Q ≠ 0)
    (f : MvPolynomial (Fin 2) K) (i : σ) :
    baseQuotToMvPolyL hQ f (Ideal.Quotient.mk _ (X (Sum.inl i))) =
      C (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (X i)) := by
  change Ideal.Quotient.liftₐ _ _ _ (Ideal.Quotient.mk _ _) = _
  rw [Ideal.Quotient.liftₐ_apply]
  simp

/-- Value of `baseQuotToMvPolyL` on `mk (X (Sum.inr (Sum.inl ())))`. -/
@[simp]
theorem baseQuotToMvPolyL_mk_X_Y {Q : MvPolynomial σ K} (hQ : Q ≠ 0)
    (f : MvPolynomial (Fin 2) K) :
    baseQuotToMvPolyL hQ f (Ideal.Quotient.mk _ (X (Sum.inr (Sum.inl ())))) =
      -C (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) Q)⁻¹ *
        MvPolynomial.map (algebraMap K (FractionRing (MvPolynomial σ K))) f := by
  change Ideal.Quotient.liftₐ _ _ _ (Ideal.Quotient.mk _ _) = _
  rw [Ideal.Quotient.liftₐ_apply]
  simp

/-- Value of `baseQuotToMvPolyL` on `mk (X (Sum.inr (Sum.inr j)))`. -/
@[simp]
theorem baseQuotToMvPolyL_mk_X_Z {Q : MvPolynomial σ K} (hQ : Q ≠ 0)
    (f : MvPolynomial (Fin 2) K) (j : Fin 2) :
    baseQuotToMvPolyL hQ f (Ideal.Quotient.mk _ (X (Sum.inr (Sum.inr j)))) = X j := by
  change Ideal.Quotient.liftₐ _ _ _ (Ideal.Quotient.mk _ _) = _
  rw [Ideal.Quotient.liftₐ_apply]
  simp

/-- Canonical `K`-algebra isomorphism identifying the localization of `BaseQuot Q f` at
`K[X_σ] \ {0}` with `MvPolynomial (Fin 2) (FractionRing (MvPolynomial σ K))`. -/
noncomputable def baseQuotLocAlgEquiv {Q : MvPolynomial σ K} (hQ : Q ≠ 0)
    (f : MvPolynomial (Fin 2) K) :
    Localization (baseQuotXSubmonoid Q f) ≃ₐ[K]
      MvPolynomial (Fin 2) (FractionRing (MvPolynomial σ K)) :=
  let R := MvPolynomial σ K
  let L := FractionRing R
  let S := baseQuotXSubmonoid Q f
  have htoL_inl : ∀ p : R, baseQuotToMvPolyL hQ f
      (Ideal.Quotient.mk _ (rename Sum.inl p)) = C (algebraMap R L p) := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have hKRL : algebraMap R L (C a) = algebraMap K L a := by
        rw [C_eq_algebraMap, ← IsScalarTower.algebraMap_apply K R L]
      rw [rename_C, C_eq_algebraMap]
      change baseQuotToMvPolyL hQ f (algebraMap K _ a) = _
      rw [AlgHom.commutes, hKRL, C_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply K L (MvPolynomial (Fin 2) L)]
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, map_add, ih₁, ih₂]
    | mul_X p₁ i ih =>
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, rename_X, ih, baseQuotToMvPolyL_mk_X_inl]
  let fwd : Localization S →ₐ[K] MvPolynomial (Fin 2) L :=
    IsLocalization.liftAlgHom (M := S) (f := baseQuotToMvPolyL hQ f) fun s ↦ by
      rcases s.2 with ⟨p, hp, hps⟩
      change IsUnit (baseQuotToMvPolyL hQ f s.1)
      rw [← hps]
      change IsUnit (baseQuotToMvPolyL hQ f (Ideal.Quotient.mk _ (rename Sum.inl p)))
      rw [htoL_inl p]
      have hp0 : algebraMap R L p ≠ 0 := fun h0 ↦
        nonZeroDivisors.ne_zero hp (IsFractionRing.injective R L (h0.trans (map_zero _).symm))
      exact (IsUnit.mk0 (algebraMap R L p) hp0).map C
  let embR : R →ₐ[K] Localization S :=
    ((IsScalarTower.toAlgHom K (BaseQuot Q f) (Localization S)).comp
      (Ideal.Quotient.mkₐ K (Ideal.span {basePoly Q f}))).comp (rename Sum.inl)
  let embL : L →ₐ[K] Localization S :=
    IsLocalization.liftAlgHom (M := nonZeroDivisors R) (f := embR) fun p ↦
      IsLocalization.map_units (Localization S)
        (⟨Ideal.Quotient.mk _ (rename Sum.inl p.1), ⟨p.1, p.2, rfl⟩⟩ : S)
  let bwdRing : MvPolynomial (Fin 2) L →+* Localization S :=
    eval₂Hom embL.toRingHom fun j ↦
      algebraMap (BaseQuot Q f) (Localization S) (Ideal.Quotient.mk _ (X (Sum.inr (Sum.inr j))))
  let bwd : MvPolynomial (Fin 2) L →ₐ[K] Localization S :=
    { bwdRing with
      commutes' := fun k ↦ by
        change bwdRing (C (algebraMap K L k)) = algebraMap K (Localization S) k
        simp only [bwdRing, eval₂Hom_C]
        exact embL.commutes k }
  have hfwd_bwd : fwd.comp bwd = AlgHom.id K (MvPolynomial (Fin 2) L) := by
    apply AlgHom.ext
    intro g
    induction g using MvPolynomial.induction_on with
    | C q =>
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      change fwd (bwdRing (C q)) = C q
      rw [eval₂Hom_C]
      change fwd (embL q) = C q
      obtain ⟨p, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := R) q
      have hd0 : algebraMap R L d ≠ 0 := fun h0 ↦
        nonZeroDivisors.ne_zero hd (IsFractionRing.injective R L (h0.trans (map_zero _).symm))
      have hmul : fwd (embL (algebraMap R L d)) * fwd (embL (algebraMap R L p / algebraMap R L d)) =
          fwd (embL (algebraMap R L p)) := by
        rw [← map_mul, ← map_mul, mul_div_cancel₀ _ hd0]
      have hfwd_emb : ∀ r : R, fwd (embL (algebraMap R L r)) = C (algebraMap R L r) := fun r ↦ by
        have h1 : embL (algebraMap R L r) = embR r := by
          change IsLocalization.lift _ (algebraMap R L r) = _
          exact IsLocalization.lift_eq _ r
        rw [h1]
        change fwd (algebraMap (BaseQuot Q f) (Localization S)
          (Ideal.Quotient.mk _ (rename Sum.inl r))) = _
        have h2 : fwd (algebraMap (BaseQuot Q f) (Localization S)
            (Ideal.Quotient.mk _ (rename Sum.inl r))) =
            baseQuotToMvPolyL hQ f (Ideal.Quotient.mk _ (rename Sum.inl r)) := by
          change IsLocalization.lift _ (algebraMap (BaseQuot Q f) (Localization S) _) = _
          exact IsLocalization.lift_eq _ _
        rw [h2, htoL_inl r]
      rw [hfwd_emb d, hfwd_emb p] at hmul
      have hu : IsUnit (C (algebraMap R L d) : MvPolynomial (Fin 2) L) :=
        (IsUnit.mk0 (algebraMap R L d) hd0).map C
      apply hu.mul_left_cancel
      rw [hmul, ← map_mul, mul_div_cancel₀ _ hd0]
    | add g₁ g₂ ih₁ ih₂ =>
      simp only [AlgHom.comp_apply, AlgHom.id_apply, map_add] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]
    | mul_X g₁ j ih =>
      simp only [AlgHom.comp_apply, AlgHom.id_apply, map_mul] at ih ⊢
      rw [ih]
      congr 1
      change fwd (bwdRing (X j)) = X j
      rw [eval₂Hom_X']
      have h2 : fwd (algebraMap (BaseQuot Q f) (Localization S)
          (Ideal.Quotient.mk _ (X (Sum.inr (Sum.inr j))))) =
          baseQuotToMvPolyL hQ f (Ideal.Quotient.mk _ (X (Sum.inr (Sum.inr j)))) := by
        change IsLocalization.lift _ (algebraMap (BaseQuot Q f) (Localization S) _) = _
        exact IsLocalization.lift_eq _ _
      rw [h2, baseQuotToMvPolyL_mk_X_Z]
  have hbwd_fwd : bwd.comp fwd = AlgHom.id K (Localization S) := by
    apply IsLocalization.algHom_ext S
    apply Ideal.Quotient.algHom_ext
    apply algHom_ext
    intro v
    have hfwd_mk : ∀ H : MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K,
        fwd (algebraMap (BaseQuot Q f) (Localization S) (Ideal.Quotient.mk _ H)) =
          baseQuotToMvPolyL hQ f (Ideal.Quotient.mk _ H) := fun H ↦ by
      change IsLocalization.lift _ (algebraMap (BaseQuot Q f) (Localization S) _) = _
      exact IsLocalization.lift_eq _ _
    have hbwd_C : ∀ r : R, bwd (C (algebraMap R L r)) = embR r := fun r ↦ by
      change bwdRing (C (algebraMap R L r)) = embR r
      rw [eval₂Hom_C]
      change IsLocalization.lift _ (algebraMap R L r) = _
      exact IsLocalization.lift_eq _ r
    have hbwd_map : ∀ g : MvPolynomial (Fin 2) K,
        bwd (MvPolynomial.map (algebraMap K L) g) =
          algebraMap (BaseQuot Q f) (Localization S)
            (Ideal.Quotient.mk _ (rename (Sum.inr ∘ Sum.inr) g)) := fun g ↦ by
      induction g using MvPolynomial.induction_on with
      | C a =>
        rw [map_C, rename_C]
        change bwdRing (C (algebraMap K L a)) = _
        rw [eval₂Hom_C]
        change embL (algebraMap K L a) = _
        rw [AlgHom.commutes]
        rfl
      | add g₁ g₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, map_add, ih₁, ih₂]
      | mul_X g₁ j ih =>
        rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_X, rename_X, ih, Function.comp_apply]
        congr 1
        change bwdRing (X j) = _
        rw [eval₂Hom_X']
    rcases v with i | u | j
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
      change bwd (fwd (algebraMap (BaseQuot Q f) (Localization S) _)) = _
      rw [hfwd_mk, baseQuotToMvPolyL_mk_X_inl, hbwd_C]
      simp only [embR, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [rename_X]
      rfl
    · cases u
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
      change bwd (fwd (algebraMap (BaseQuot Q f) (Localization S) _)) = _
      rw [hfwd_mk, baseQuotToMvPolyL_mk_X_Y]
      have hQ_mem : Q ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hQ
      have hQu : IsUnit (embR Q) :=
        IsLocalization.map_units (Localization S)
          (⟨Ideal.Quotient.mk _ (rename Sum.inl Q), ⟨Q, hQ_mem, rfl⟩⟩ : S)
      apply hQu.mul_left_cancel
      have h1 : embR Q * bwd (-C (algebraMap R L Q)⁻¹ * MvPolynomial.map (algebraMap K L) f) =
          -algebraMap (BaseQuot Q f) (Localization S)
            (Ideal.Quotient.mk _ (rename (Sum.inr ∘ Sum.inr) f)) := by
        have hQ0 : algebraMap R L Q ≠ 0 := fun h0 ↦
          hQ (IsFractionRing.injective R L (h0.trans (map_zero _).symm))
        have hQQ : (C (algebraMap R L Q) : MvPolynomial (Fin 2) L) *
            C (algebraMap R L Q)⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hQ0, map_one]
        rw [← hbwd_C Q, map_mul, map_neg, neg_mul, mul_neg, ← mul_assoc, ← map_mul, hQQ,
          map_one, one_mul, hbwd_map f]
      have h2 : embR Q * algebraMap (BaseQuot Q f) (Localization S)
            (Ideal.Quotient.mk _ (X (Sum.inr (Sum.inl ())))) =
          -algebraMap (BaseQuot Q f) (Localization S)
            (Ideal.Quotient.mk _ (rename (Sum.inr ∘ Sum.inr) f)) := by
        have hrel : Ideal.Quotient.mk (Ideal.span {basePoly Q f})
            (rename Sum.inl Q * X (Sum.inr (Sum.inl ())) + rename (Sum.inr ∘ Sum.inr) f) = 0 := by
          rw [← add_zero (_ + _), ← map_zero (rename (Sum.inl : σ → σ ⊕ Unit ⊕ Fin 2)),
            ← linearHypersurface_def, ← basePoly_def]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
        rw [map_add, map_mul] at hrel
        have hrel' : Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (rename Sum.inl Q) *
            Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (X (Sum.inr (Sum.inl ()))) =
            -Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (rename (Sum.inr ∘ Sum.inr) f) :=
          eq_neg_of_add_eq_zero_left hrel
        have hrel'' := congr_arg (algebraMap (BaseQuot Q f) (Localization S)) hrel'
        rw [map_mul, map_neg] at hrel''
        exact hrel''
      exact h1.trans h2.symm
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
      change bwd (fwd (algebraMap (BaseQuot Q f) (Localization S) _)) = _
      rw [hfwd_mk, baseQuotToMvPolyL_mk_X_Z]
      change bwdRing (X j) = _
      rw [eval₂Hom_X']
      rfl
  AlgEquiv.ofAlgHom fwd bwd hfwd_bwd hbwd_fwd

/-- Action of `baseQuotLocAlgEquiv` on `algebraMap _ _ (mk (X (Sum.inl i)))`. -/
@[simp]
theorem baseQuotLocAlgEquiv_X_inl {Q : MvPolynomial σ K} (hQ : Q ≠ 0)
    (f : MvPolynomial (Fin 2) K) (i : σ) :
    baseQuotLocAlgEquiv hQ f (algebraMap (BaseQuot Q f) (Localization (baseQuotXSubmonoid Q f))
      (Ideal.Quotient.mk _ (X (Sum.inl i)))) =
      C (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (X i)) := by
  change IsLocalization.lift _
    (algebraMap (BaseQuot Q f) (Localization (baseQuotXSubmonoid Q f)) _) = _
  rw [IsLocalization.lift_eq]
  exact baseQuotToMvPolyL_mk_X_inl hQ f i

/-- Action of `baseQuotLocAlgEquiv` on `algebraMap _ _ (mk (X (Sum.inr (Sum.inr j))))`. -/
@[simp]
theorem baseQuotLocAlgEquiv_X_Z {Q : MvPolynomial σ K} (hQ : Q ≠ 0)
    (f : MvPolynomial (Fin 2) K) (j : Fin 2) :
    baseQuotLocAlgEquiv hQ f (algebraMap (BaseQuot Q f) (Localization (baseQuotXSubmonoid Q f))
      (Ideal.Quotient.mk _ (X (Sum.inr (Sum.inr j))))) = X j := by
  change IsLocalization.lift _
    (algebraMap (BaseQuot Q f) (Localization (baseQuotXSubmonoid Q f)) _) = _
  rw [IsLocalization.lift_eq]
  exact baseQuotToMvPolyL_mk_X_Z hQ f j

/-- Action of `baseQuotLocAlgEquiv` on `algebraMap _ _ (mk (rename (Sum.inr ∘ Sum.inr) g))`. -/
@[simp]
theorem baseQuotLocAlgEquiv_rename_Z {Q : MvPolynomial σ K} (hQ : Q ≠ 0)
    (f g : MvPolynomial (Fin 2) K) :
    baseQuotLocAlgEquiv hQ f (algebraMap (BaseQuot Q f) (Localization (baseQuotXSubmonoid Q f))
      (Ideal.Quotient.mk _ (rename (Sum.inr ∘ Sum.inr) g))) =
      MvPolynomial.map (algebraMap K (FractionRing (MvPolynomial σ K))) g := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, map_C, C_eq_algebraMap, C_eq_algebraMap]
    change baseQuotLocAlgEquiv hQ f (algebraMap K _ a) = algebraMap K _ a
    exact AlgEquiv.commutes (baseQuotLocAlgEquiv hQ f) a
  | add g₁ g₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, map_add, ih₁, ih₂]
  | mul_X g₁ j ih =>
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, rename_X, map_X, ih,
      Function.comp_apply, baseQuotLocAlgEquiv_X_Z]

/-- Action of `baseQuotLocAlgEquiv` on `algebraMap _ _ (mk (rename Sum.inl p))`. -/
@[simp]
theorem baseQuotLocAlgEquiv_rename_inl {Q : MvPolynomial σ K} (hQ : Q ≠ 0)
    (f : MvPolynomial (Fin 2) K) (p : MvPolynomial σ K) :
    baseQuotLocAlgEquiv hQ f (algebraMap (BaseQuot Q f) (Localization (baseQuotXSubmonoid Q f))
      (Ideal.Quotient.mk _ (rename Sum.inl p))) =
      C (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hKRL : algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (C a) =
        algebraMap K (FractionRing (MvPolynomial σ K)) a := by
      rw [C_eq_algebraMap, ← IsScalarTower.algebraMap_apply K (MvPolynomial σ K)]
    rw [rename_C, C_eq_algebraMap]
    change baseQuotLocAlgEquiv hQ f (algebraMap K _ a) = _
    rw [AlgEquiv.commutes, hKRL, C_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply K (FractionRing (MvPolynomial σ K))]
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, map_add, map_add, ih₁, ih₂]
  | mul_X p₁ i ih =>
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, rename_X, ih,
      baseQuotLocAlgEquiv_X_inl]

/-- Lift an LFI higher `K`-derivation on `BaseQuot Q f` killing all `X_i` to an `L`-linear LFI
higher derivation on `MvPolynomial (Fin 2) L` (`L = FractionRing (MvPolynomial σ K)`). -/
theorem exists_LFI_mvPolynomial_of_baseQuot {Q : MvPolynomial σ K} (hQ : Q ≠ 0)
    {f : MvPolynomial (Fin 2) K} (hf : Irreducible f)
    {D : HigherDerivation K (BaseQuot Q f)} (hD : D.IsLFI) (hnt : D.kerSubalgebra hD.1 ≠ ⊤)
    (hX : ∀ i : σ, Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (X (Sum.inl i)) ∈
      D.kerSubalgebra hD.1) :
    let L := FractionRing (MvPolynomial σ K)
    let e := baseQuotLocAlgEquiv hQ f
    ∃ (DL : HigherDerivation L (MvPolynomial (Fin 2) L)) (hDL : DL.IsLFI),
      DL.kerSubalgebra hDL.1 ≠ ⊤ ∧
      (∀ n (u : BaseQuot Q f), DL n (e (algebraMap _ _ u)) = e (algebraMap _ _ (D n u))) ∧
      (∀ u : BaseQuot Q f,
        u ∈ D.kerSubalgebra hD.1 ↔ e (algebraMap _ _ u) ∈ DL.kerSubalgebra hDL.1) := by
  let R := MvPolynomial σ K
  let L := FractionRing R
  let S := baseQuotXSubmonoid Q f
  let e := baseQuotLocAlgEquiv hQ f
  have hS_nzd : S ≤ nonZeroDivisors (BaseQuot Q f) := baseQuotXSubmonoid_le_nonZeroDivisors hQ hf
  have hinj : Function.Injective (algebraMap (BaseQuot Q f) (Localization S)) :=
    IsLocalization.injective (Localization S) hS_nzd
  have hren_ker : ∀ p : R,
      Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (rename Sum.inl p) ∈
        D.kerSubalgebra hD.1 := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [rename_C, C_eq_algebraMap]
      exact (D.kerSubalgebra hD.1).algebraMap_mem a
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add]; exact (D.kerSubalgebra hD.1).add_mem ih₁ ih₂
    | mul_X p₁ i ih =>
      rw [map_mul, map_mul, rename_X]
      exact (D.kerSubalgebra hD.1).mul_mem ih (hX i)
  have hS_ker : ∀ s ∈ S, s ∈ D.kerSubalgebra hD.1 := by
    rintro _ ⟨p, _, rfl⟩
    exact hren_ker p
  let Dloc : HigherDerivation K (Localization S) := D.localize hD.1 hD.2.1 S hS_ker
  have hDloc : Dloc.IsLFI := isLFI_localize hD S hS_ker
  let DK : HigherDerivation K (MvPolynomial (Fin 2) L) := Dloc.conjAlgEquiv e
  have hDK : DK.IsLFI := hDloc.conjAlgEquiv e
  have hC_ker : ∀ q : L, (C q : MvPolynomial (Fin 2) L) ∈ DK.kerSubalgebra hDK.1 := fun q ↦ by
    obtain ⟨p, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := R) q
    have hp_ker : (C (algebraMap R L p) : MvPolynomial (Fin 2) L) ∈ DK.kerSubalgebra hDK.1 := by
      intro n hn
      rw [← baseQuotLocAlgEquiv_rename_inl hQ f p]
      change e (Dloc n (e.symm (e (algebraMap _ _ _)))) = 0
      rw [AlgEquiv.symm_apply_apply, localize_algebraMap, hren_ker p n hn, map_zero, map_zero]
    have hd_ker : (C (algebraMap R L d) : MvPolynomial (Fin 2) L) ∈ DK.kerSubalgebra hDK.1 := by
      intro n hn
      rw [← baseQuotLocAlgEquiv_rename_inl hQ f d]
      change e (Dloc n (e.symm (e (algebraMap _ _ _)))) = 0
      rw [AlgEquiv.symm_apply_apply, localize_algebraMap, hren_ker d n hn, map_zero, map_zero]
    have hd0 : algebraMap R L d ≠ 0 := fun h0 ↦
      nonZeroDivisors.ne_zero hd (IsFractionRing.injective R L (h0.trans (map_zero _).symm))
    have hmul : C (algebraMap R L p / algebraMap R L d) * C (algebraMap R L d) =
        (C (algebraMap R L p) : MvPolynomial (Fin 2) L) := by
      rw [← map_mul, div_mul_cancel₀ _ hd0]
    rcases eq_or_ne (C (algebraMap R L p / algebraMap R L d) : MvPolynomial (Fin 2) L) 0 with
        h0 | hne
    · rw [h0]; exact (DK.kerSubalgebra hDK.1).zero_mem
    · have hprod : C (algebraMap R L p / algebraMap R L d) * C (algebraMap R L d) ∈
          DK.kerSubalgebra hDK.1 := hmul ▸ hp_ker
      have hCd0 : (C (algebraMap R L d) : MvPolynomial (Fin 2) L) ≠ 0 := by
        intro h0; exact hd0 (C_injective _ _ (h0.trans (map_zero _).symm))
      exact ((hDK.mul_mem_kerSubalgebra_iff hne hCd0).mp hprod).1
  let DL : HigherDerivation L (MvPolynomial (Fin 2) L) :=
    { toFun := fun n ↦
        { toFun := DK n
          map_add' := fun x y ↦ map_add (DK n) x y
          map_smul' := fun q x ↦ by
            simpa [Algebra.smul_def, ← C_eq_algebraMap] using
              apply_mul_of_mem_kerSubalgebra_left hDK.1 (hC_ker q) x n }
      map_one' := DK.map_one'
      leibniz' := DK.leibniz' }
  have hDL : DL.IsLFI := ⟨LinearMap.ext fun x ↦ hDK.1.apply_zero x, hDK.2.1, hDK.2.2⟩
  have hact : ∀ n (u : BaseQuot Q f), DL n (e (algebraMap _ _ u)) = e (algebraMap _ _ (D n u)) :=
    fun n u ↦ by
      change e (Dloc n (e.symm (e (algebraMap _ _ u)))) = _
      rw [AlgEquiv.symm_apply_apply, localize_algebraMap]
  refine ⟨DL, hDL, ?_, hact, fun u ↦ ?_⟩
  · rw [kerSubalgebra_ne_top_iff]
    obtain ⟨n, hn, u, hu⟩ := (kerSubalgebra_ne_top_iff hD.1).mp hnt
    refine ⟨n, hn, e (algebraMap _ _ u), ?_⟩
    rw [hact]
    exact fun h0 ↦ hu (hinj (e.injective (h0.trans (map_zero _).symm) |>.trans (map_zero _).symm))
  · constructor
    · intro hu n hn
      rw [hact, hu n hn, map_zero, map_zero]
    · intro hu n hn
      have h0 := hu n hn
      rw [hact] at h0
      exact hinj ((e.injective (h0.trans (map_zero _).symm)).trans (map_zero _).symm)

/-- If `K` is infinite, `σ` is finite, `Q ≠ 0`, `f` is irreducible, and `BaseQuot Q f` admits a
nontrivial LFI higher derivation killing every `X_i` and `f`, then either `f` is linearizable
over `K` or `f ∈ K[u]` for some coordinate `u` of `K[Z_0, Z_1]`. -/
theorem isLinearizable_or_exists_isCoordinate_adjoin_of_exists_LFI_baseQuot_killing_X_and_f
    [Infinite K] [Finite σ]
    {Q : MvPolynomial σ K} (hQ : Q ≠ 0) {f : MvPolynomial (Fin 2) K} (hf : Irreducible f)
    {D : HigherDerivation K (BaseQuot Q f)} (hD : D.IsLFI) (hnt : D.kerSubalgebra hD.1 ≠ ⊤)
    (hX : ∀ i : σ, Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (X (Sum.inl i)) ∈
      D.kerSubalgebra hD.1)
    (hf_ker : Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (rename (Sum.inr ∘ Sum.inr) f) ∈
      D.kerSubalgebra hD.1) :
    IsLinearizable f ∨ ∃ u : MvPolynomial (Fin 2) K, u.IsCoordinate ∧
      f ∈ Algebra.adjoin K ({u} : Set (MvPolynomial (Fin 2) K)) := by
  obtain ⟨DL, hDL, hDL_nt, _, hker_iff⟩ := exists_LFI_mvPolynomial_of_baseQuot hQ hf hD hnt hX
  have hfL_ker : MvPolynomial.map (algebraMap K (FractionRing (MvPolynomial σ K))) f ∈
      DL.kerSubalgebra hDL.1 := by
    rw [← baseQuotLocAlgEquiv_rename_Z hQ f f]
    exact (hker_iff _).mp hf_ker
  exact isLinearizable_or_exists_isCoordinate_adjoin_of_fractionRing_mvPolynomial
    (isLinearizable_or_exists_isCoordinate_adjoin_of_mem_kerSubalgebra hDL hDL_nt hfL_ker)

private lemma isUnit_of_isUnit_map_field {M τ : Type*} [Field M] [Algebra K M]
    {g : MvPolynomial τ K} (hu : IsUnit (MvPolynomial.map (algebraMap K M) g)) : IsUnit g := by
  rcases hu with ⟨u, hu⟩
  have hdeg := congr_arg totalDegree (Units.mul_inv u)
  rw [totalDegree_mul_of_isDomain (Units.ne_zero u) (Units.ne_zero u⁻¹), totalDegree_one] at hdeg
  have hC := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_add_eq_zero_right hdeg)
  set c : M := (u : MvPolynomial τ M).coeff 0
  have hc : MvPolynomial.map (algebraMap K M) g = C c := hu.symm ▸ hC
  have hc_val : constantCoeff (MvPolynomial.map (algebraMap K M) g) = c := by
    rw [hc, constantCoeff_C]
  have h1 : MvPolynomial.map (algebraMap K M) (C (constantCoeff g) : MvPolynomial τ K) = C c := by
    rw [map_C, ← hc_val, constantCoeff_map]
  have hg_eq : g = C (constantCoeff g) :=
    MvPolynomial.map_injective (algebraMap K M) (algebraMap K M).injective (hc.trans h1.symm)
  have hg0 : constantCoeff g ≠ 0 := fun h0 ↦
    Units.ne_zero u (by rw [hu, hc, ← h1, h0, C_0, map_zero])
  exact hg_eq ▸ (isUnit_iff_ne_zero.mpr hg0).map C

/-- If `K` is infinite, `σ` is finite, `Q ≠ 0`, `f` remains irreducible over an algebraically
closed extension `M / K`, and `BaseQuot Q f` admits a nontrivial LFI higher derivation killing
every `X_i` and `f`, then `f` is linearizable over `K`. -/
theorem isLinearizable_of_exists_LFI_baseQuot_killing_X_and_f [Infinite K] [Finite σ]
    {Q : MvPolynomial σ K} (hQ : Q ≠ 0)
    {M : Type*} [Field M] [IsAlgClosed M] [Algebra K M]
    {f : MvPolynomial (Fin 2) K} (hirr_map : Irreducible (MvPolynomial.map (algebraMap K M) f))
    {D : HigherDerivation K (BaseQuot Q f)} (hD : D.IsLFI) (hnt : D.kerSubalgebra hD.1 ≠ ⊤)
    (hX : ∀ i : σ, Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (X (Sum.inl i)) ∈
      D.kerSubalgebra hD.1)
    (hf_ker : Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (rename (Sum.inr ∘ Sum.inr) f) ∈
      D.kerSubalgebra hD.1) : IsLinearizable f := by
  have hf : Irreducible f :=
    ⟨fun hu ↦ hirr_map.not_isUnit (hu.map (MvPolynomial.map (algebraMap K M))),
      fun g₁ g₂ hg ↦ by
        have hmul : MvPolynomial.map (algebraMap K M) f =
            MvPolynomial.map (algebraMap K M) g₁ * MvPolynomial.map (algebraMap K M) g₂ := by
          rw [hg, map_mul]
        exact (hirr_map.isUnit_or_isUnit hmul).imp
          isUnit_of_isUnit_map_field isUnit_of_isUnit_map_field⟩
  rcases isLinearizable_or_exists_isCoordinate_adjoin_of_exists_LFI_baseQuot_killing_X_and_f
      hQ hf hD hnt hX hf_ker with hlin | ⟨u, hu, hf_mem⟩
  · exact hlin
  · exact IsCoordinate.isLinearizable
      (isCoordinate_of_mem_adjoin_isCoordinate_of_irreducible_map hu hf_mem hirr_map)

/-- If `K` is infinite, `σ` is finite, `Q ≠ 0`, `f` is irreducible, and `BaseQuot Q f` admits a
nontrivial LFI higher derivation killing every `X_i` and `Y`, then either `f` is linearizable
over `K` or `f ∈ K[u]` for some coordinate `u` of `K[Z_0, Z_1]`. -/
theorem isLinearizable_or_exists_isCoordinate_adjoin_of_exists_LFI_baseQuot_killing_X_and_Y
    [Infinite K] [Finite σ]
    {Q : MvPolynomial σ K} (hQ : Q ≠ 0) {f : MvPolynomial (Fin 2) K} (hf : Irreducible f)
    {D : HigherDerivation K (BaseQuot Q f)} (hD : D.IsLFI) (hnt : D.kerSubalgebra hD.1 ≠ ⊤)
    (hX : ∀ i : σ, Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (X (Sum.inl i)) ∈
      D.kerSubalgebra hD.1)
    (hY : Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (X (Sum.inr (Sum.inl ()))) ∈
      D.kerSubalgebra hD.1) :
    IsLinearizable f ∨ ∃ u : MvPolynomial (Fin 2) K, u.IsCoordinate ∧
      f ∈ Algebra.adjoin K ({u} : Set (MvPolynomial (Fin 2) K)) := by
  have hren_ker : ∀ p : MvPolynomial σ K,
      Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (rename Sum.inl p) ∈
        D.kerSubalgebra hD.1 := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [rename_C, C_eq_algebraMap]
      exact (D.kerSubalgebra hD.1).algebraMap_mem a
    | add p q ihp ihq => rw [map_add, map_add]; exact (D.kerSubalgebra hD.1).add_mem ihp ihq
    | mul_X p i ih =>
      rw [map_mul, map_mul, rename_X]
      exact (D.kerSubalgebra hD.1).mul_mem ih (hX i)
  have hf_ker : Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (rename (Sum.inr ∘ Sum.inr) f) ∈
      D.kerSubalgebra hD.1 := by
    have hrel : Ideal.Quotient.mk (Ideal.span {basePoly Q f})
        (rename Sum.inl Q * X (Sum.inr (Sum.inl ())) + rename (Sum.inr ∘ Sum.inr) f) = 0 := by
      rw [← add_zero (_ + _), ← map_zero (rename (Sum.inl : σ → σ ⊕ Unit ⊕ Fin 2)),
        ← linearHypersurface_def, ← basePoly_def]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [map_add, map_mul] at hrel
    have heq : Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (rename (Sum.inr ∘ Sum.inr) f) =
        -(Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (rename Sum.inl Q) *
          Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (X (Sum.inr (Sum.inl ())))) :=
      eq_neg_of_add_eq_zero_right hrel
    rw [heq]
    exact (D.kerSubalgebra hD.1).neg_mem ((D.kerSubalgebra hD.1).mul_mem (hren_ker Q) hY)
  exact isLinearizable_or_exists_isCoordinate_adjoin_of_exists_LFI_baseQuot_killing_X_and_f
    hQ hf hD hnt hX hf_ker

/-- If `K` is infinite, `σ` is finite, `Q ≠ 0`, `f` remains irreducible over an algebraically
closed extension `M / K`, and `BaseQuot Q f` admits a nontrivial LFI higher derivation killing
every `X_i` and `Y`, then `f` is linearizable over `K`. -/
theorem isLinearizable_of_exists_LFI_baseQuot_killing_X_and_Y [Infinite K] [Finite σ]
    {Q : MvPolynomial σ K} (hQ : Q ≠ 0)
    {M : Type*} [Field M] [IsAlgClosed M] [Algebra K M]
    {f : MvPolynomial (Fin 2) K} (hirr_map : Irreducible (MvPolynomial.map (algebraMap K M) f))
    {D : HigherDerivation K (BaseQuot Q f)} (hD : D.IsLFI) (hnt : D.kerSubalgebra hD.1 ≠ ⊤)
    (hX : ∀ i : σ, Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (X (Sum.inl i)) ∈
      D.kerSubalgebra hD.1)
    (hY : Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (X (Sum.inr (Sum.inl ()))) ∈
      D.kerSubalgebra hD.1) : IsLinearizable f := by
  have hf : Irreducible f :=
    ⟨fun hu ↦ hirr_map.not_isUnit (hu.map (MvPolynomial.map (algebraMap K M))),
      fun g₁ g₂ hg ↦ by
        have hmul : MvPolynomial.map (algebraMap K M) f =
            MvPolynomial.map (algebraMap K M) g₁ * MvPolynomial.map (algebraMap K M) g₂ := by
          rw [hg, map_mul]
        exact (hirr_map.isUnit_or_isUnit hmul).imp
          isUnit_of_isUnit_map_field isUnit_of_isUnit_map_field⟩
  rcases isLinearizable_or_exists_isCoordinate_adjoin_of_exists_LFI_baseQuot_killing_X_and_Y
      hQ hf hD hnt hX hY with hlin | ⟨u, hu, hf_mem⟩
  · exact hlin
  · exact IsCoordinate.isLinearizable
      (isCoordinate_of_mem_adjoin_isCoordinate_of_irreducible_map hu hf_mem hirr_map)

end BaseQuotLocalization

/-! ### 3. Coordinate function-field factorization criterion for linearizability -/

section CoordinateFactorization

private noncomputable def mvPolyFin2EquivPolyPoly (L : Type*) [Field L] :
    MvPolynomial (Fin 2) L ≃ₐ[L] Polynomial (Polynomial L) :=
  let fwd : MvPolynomial (Fin 2) L →ₐ[L] Polynomial (Polynomial L) :=
    aeval fun j : Fin 2 ↦ match j with
      | ⟨0, _⟩ => Polynomial.C Polynomial.X
      | ⟨1, _⟩ => Polynomial.X
  let bwdRing : Polynomial (Polynomial L) →+* MvPolynomial (Fin 2) L :=
    Polynomial.eval₂RingHom (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L)).toRingHom (X 1)
  let bwd : Polynomial (Polynomial L) →ₐ[L] MvPolynomial (Fin 2) L :=
    { bwdRing with
      commutes' := fun a ↦ by
        change Polynomial.eval₂ _ (X 1) (Polynomial.C (Polynomial.C a)) = C a
        simp }
  AlgEquiv.ofAlgHom fwd bwd
    (by
      apply AlgHom.ext
      intro P
      induction P using Polynomial.induction_on' with
      | add p q ihp ihq =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, map_add] at ihp ihq ⊢
        rw [ihp, ihq]
      | monomial n a =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply]
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
        have hX : fwd (bwd Polynomial.X) = Polynomial.X := by simp [fwd, bwd, bwdRing]
        have hC : fwd (bwd (Polynomial.C a)) = Polynomial.C a := by
          change fwd (Polynomial.eval₂ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L)).toRingHom
            (X 1) (Polynomial.C a)) = Polynomial.C a
          rw [Polynomial.eval₂_C]
          change fwd (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) a) = Polynomial.C a
          rw [← Polynomial.aeval_algHom_apply]
          have h0 : fwd (X 0) = Polynomial.C Polynomial.X := by simp [fwd]
          rw [h0]
          induction a using Polynomial.induction_on' with
          | add a₁ a₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
          | monomial k c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
              Polynomial.aeval_X, map_mul, map_pow]
            rfl
        rw [hC, hX])
    (by
      apply algHom_ext
      intro j
      fin_cases j
      · simp only [AlgHom.comp_apply, AlgHom.id_apply]
        change bwdRing (fwd (X 0)) = X 0
        simp [fwd, bwdRing]
      · simp only [AlgHom.comp_apply, AlgHom.id_apply]
        change bwdRing (fwd (X 1)) = X 1
        simp [fwd, bwdRing])

private lemma algEquiv_polynomial_natDegree {E : Type*} [Field E]
    (τ : Polynomial E ≃ₐ[E] Polynomial E) (p : Polynomial E) :
    (τ p).natDegree = p.natDegree := by
  have hcomp : ∀ (σ : Polynomial E ≃ₐ[E] Polynomial E) (q : Polynomial E),
      σ q = q.comp (σ Polynomial.X) := fun σ q ↦ by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ => rw [map_add, Polynomial.add_comp, ih₁, ih₂]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← Polynomial.algebraMap_eq,
        AlgEquiv.commutes]
  have hmul : (τ Polynomial.X).natDegree * (τ.symm Polynomial.X).natDegree = 1 := by
    have h1 : (τ Polynomial.X).comp (τ.symm Polynomial.X) = Polynomial.X := by
      rw [← hcomp τ.symm (τ Polynomial.X), AlgEquiv.symm_apply_apply]
    have h2 := congr_arg Polynomial.natDegree h1
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X] at h2
    exact h2
  have hdegX : (τ Polynomial.X).natDegree = 1 := Nat.eq_one_of_mul_eq_one_right hmul
  rw [hcomp τ p, Polynomial.natDegree_comp, hdegX, mul_one]

private lemma irreducible_map_of_isFractionRing {L E : Type*} [Field L] [Field E] [Algebra L E]
    (emb : Polynomial L →ₐ[L] E) (hemb_inj : Function.Injective emb)
    (hsurj : ∀ z : E, ∃ p q : Polynomial L, q ≠ 0 ∧ z * emb q = emb p)
    {G : Polynomial (Polynomial L)} (hG_prim : G.IsPrimitive) (hG_irr : Irreducible G) :
    Irreducible (G.map emb.toRingHom) := by
  let _ : Algebra (Polynomial L) E := emb.toRingHom.toAlgebra
  let _ : IsFractionRing (Polynomial L) E :=
    { map_units := fun q ↦ by
        have hq0 : emb q.1 ≠ 0 := fun h0 ↦
          nonZeroDivisors.ne_zero q.2 (hemb_inj (h0.trans (map_zero _).symm))
        exact IsUnit.mk0 _ hq0
      surj := fun z ↦ by
        obtain ⟨p, q, hq0, hpq⟩ := hsurj z
        exact ⟨⟨p, ⟨q, mem_nonZeroDivisors_of_ne_zero hq0⟩⟩, hpq⟩
      exists_of_eq := fun {p₁ p₂} h ↦ ⟨1, by rw [hemb_inj h]⟩ }
  exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := E) hG_prim).mp
    hG_irr

/-- If `fL ∈ L[Z_0, Z_1]` is irreducible, `e` is an `L`-automorphism sending `X 0 ↦ u`,
`fL ∉ L[u]`, and inside a domain `R'` over `L` with subfield `E = Frac(L[u])` and transcendental
`t` over `E` we have `E[t] = E[e(X 1)]` and `-fL = c * t^k * P(t)^d` with `c ∈ Eˣ`, `1 ≤ k`,
`2 ≤ d`, then `fL` is linearizable over `L`. -/
theorem isLinearizable_of_coordinate_poly_factor {L E R' : Type*} [Field L] [Field E]
    [CommRing R'] [IsDomain R'] [Algebra L R'] [Algebra L E] [Algebra E R']
    [IsScalarTower L E R']
    (ι : MvPolynomial (Fin 2) L →ₐ[L] R') (hι_inj : Function.Injective ι)
    (t : R') (ht_inj : Function.Injective (Polynomial.aeval (R := E) t))
    (e : MvPolynomial (Fin 2) L ≃ₐ[L] MvPolynomial (Fin 2) L)
    {fL : MvPolynomial (Fin 2) L} (hfL : Irreducible fL)
    (hfL_not : fL ∉ Algebra.adjoin L ({e (X 0)} : Set (MvPolynomial (Fin 2) L)))
    (uE : E) (hu_E : algebraMap E R' uE = ι (e (X 0)))
    (hE_frac : ∀ z : E, ∃ p q : Polynomial L, q ≠ 0 ∧
      algebraMap E R' z * ι (Polynomial.aeval (e (X 0)) q) = ι (Polynomial.aeval (e (X 0)) p))
    (hι_le : ∀ g : MvPolynomial (Fin 2) L, ι g ∈ Algebra.adjoin E ({t} : Set R'))
    (ht_mem : ∃ (a : MvPolynomial (Fin 2) L) (b : E), b ≠ 0 ∧ t * algebraMap E R' b = ι a)
    (hfac : ∃ (c : E) (k d : ℕ) (P : Polynomial E), c ≠ 0 ∧ 1 ≤ k ∧ 2 ≤ d ∧
      -ι fL = algebraMap E R' c * t ^ k * Polynomial.aeval (R := E) t P ^ d) :
    IsLinearizable fL := by
  classical
  let u : MvPolynomial (Fin 2) L := e (X 0)
  let embPolyL : Polynomial L →ₐ[L] E := Polynomial.aeval uE
  have hER'_inj : Function.Injective (algebraMap E R') := (algebraMap E R').injective
  have hemb_val : ∀ p : Polynomial L, algebraMap E R' (embPolyL p) = ι (Polynomial.aeval u p) :=
    fun p ↦ by
      have h1 := AlgHom.congr_fun
        (Polynomial.aeval_algHom (IsScalarTower.toAlgHom L E R') uE) p
      have h2 := AlgHom.congr_fun (Polynomial.aeval_algHom ι u) p
      change ((IsScalarTower.toAlgHom L E R').comp (Polynomial.aeval uE)) p = _
      rw [← h1]
      change Polynomial.aeval (algebraMap E R' uE) p = _
      rw [hu_E]
      exact h2
  have hemb_inj : Function.Injective embPolyL := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h1 : ι (Polynomial.aeval u p) = 0 := by rw [← hemb_val p, hp, map_zero]
    have h2 : Polynomial.aeval u p = 0 := hι_inj (h1.trans (map_zero _).symm)
    have h3 : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) p = 0 := by
      have h4 := congr_arg e.symm h2
      rw [← Polynomial.aeval_algHom_apply, map_zero] at h4
      simpa [u] using h4
    have h5 := congr_arg
      (aeval (fun j : Fin 2 ↦ if j = 0 then (Polynomial.X : Polynomial L) else 0)) h3
    rw [← Polynomial.aeval_algHom_apply, aeval_X, map_zero] at h5
    simp only [↓reduceIte] at h5
    simpa [Polynomial.aeval_X_left] using h5
  have hsurj : ∀ z : E, ∃ p q : Polynomial L, q ≠ 0 ∧ z * embPolyL q = embPolyL p := fun z ↦ by
    obtain ⟨p, q, hq0, hpq⟩ := hE_frac z
    refine ⟨p, q, hq0, hER'_inj ?_⟩
    rw [map_mul, hemb_val q, hemb_val p]
    exact hpq
  let toPP := mvPolyFin2EquivPolyPoly L
  let G : Polynomial (Polynomial L) := toPP (e.symm fL)
  have hG_irr : Irreducible G := (MulEquiv.irreducible_iff (e.symm.trans toPP).toMulEquiv).mpr hfL
  have hG_pos : 1 ≤ G.natDegree := by
    by_contra hlt
    have hdeg0 : G.natDegree = 0 := by omega
    have hGC : G = Polynomial.C (G.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hfL_eq : fL = Polynomial.aeval u (G.coeff 0) := by
      have h1 : e.symm fL = toPP.symm (Polynomial.C (G.coeff 0)) := by
        rw [← hGC]; exact (AlgEquiv.symm_apply_apply toPP _).symm
      have h2 : toPP.symm (Polynomial.C (G.coeff 0)) =
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) (G.coeff 0) := by
        change Polynomial.eval₂ _ (X 1) (Polynomial.C (G.coeff 0)) = _
        simp
      rw [h2] at h1
      have h3 := congr_arg e h1
      rw [AlgEquiv.apply_symm_apply, ← Polynomial.aeval_algHom_apply] at h3
      exact h3
    exact hfL_not (hfL_eq ▸ Algebra.adjoin_singleton_eq_range_aeval L u ▸ ⟨G.coeff 0, rfl⟩)
  have hG_prim : G.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    rcases hr with ⟨H, hGH⟩
    rcases hG_irr.isUnit_or_isUnit hGH with hCr | hH
    · exact Polynomial.isUnit_C.mp hCr
    · exfalso
      have hH0 : H.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hH
      have hH_ne : H ≠ 0 := hH.ne_zero
      have hCr_ne : Polynomial.C r ≠ 0 := fun h0 ↦
        hG_irr.ne_zero (by rw [hGH, h0, zero_mul])
      have hG0 : G.natDegree = 0 := by
        rw [hGH, Polynomial.natDegree_mul hCr_ne hH_ne, Polynomial.natDegree_C, hH0]
      omega
  let Fv : Polynomial E := G.map embPolyL.toRingHom
  have hFv_irr : Irreducible Fv :=
    irreducible_map_of_isFractionRing embPolyL hemb_inj hsurj hG_prim hG_irr
  let v : R' := ι (e (X 1))
  have hι_eval : ∀ g : MvPolynomial (Fin 2) L,
      ι g = Polynomial.aeval (R := E) v ((toPP (e.symm g)).map embPolyL.toRingHom) := fun g ↦ by
    have hgen : ∀ h : MvPolynomial (Fin 2) L,
        ι (e h) = Polynomial.aeval (R := E) v ((toPP h).map embPolyL.toRingHom) := fun h ↦ by
      induction h using MvPolynomial.induction_on with
      | C a =>
        rw [C_eq_algebraMap, AlgEquiv.commutes, AlgHom.commutes]
        have htoC : toPP (algebraMap L (MvPolynomial (Fin 2) L) a) =
            Polynomial.C (Polynomial.C a) := by
          rw [AlgEquiv.commutes]
          rfl
        rw [htoC, Polynomial.map_C, Polynomial.aeval_C]
        change algebraMap L R' a = algebraMap E R' (embPolyL (Polynomial.C a))
        rw [hemb_val, Polynomial.aeval_C, AlgHom.commutes]
      | add h₁ h₂ ih₁ ih₂ =>
        rw [map_add, map_add, map_add, Polynomial.map_add, map_add, ih₁, ih₂]
      | mul_X h₁ j ih =>
        rw [map_mul, map_mul, map_mul, Polynomial.map_mul, map_mul, ih]
        congr 1
        fin_cases j
        · have hto0 : toPP (X 0) = Polynomial.C Polynomial.X := by
            simp [toPP, mvPolyFin2EquivPolyPoly]
          change ι u = Polynomial.aeval (R := E) v ((toPP (X 0)).map embPolyL.toRingHom)
          rw [hto0, Polynomial.map_C, Polynomial.aeval_C]
          change ι u = algebraMap E R' (embPolyL Polynomial.X)
          rw [hemb_val, Polynomial.aeval_X]
        · have hto1 : toPP (X 1) = Polynomial.X := by simp [toPP, mvPolyFin2EquivPolyPoly]
          change v = Polynomial.aeval (R := E) v ((toPP (X 1)).map embPolyL.toRingHom)
          rw [hto1, Polynomial.map_X, Polynomial.aeval_X]
    simpa [AlgEquiv.apply_symm_apply] using hgen (e.symm g)
  let At : Subalgebra E R' := Algebra.adjoin E ({t} : Set R')
  let Av : Subalgebra E R' := Algebra.adjoin E ({v} : Set R')
  have hι_mem_Av : ∀ g : MvPolynomial (Fin 2) L, ι g ∈ Av := fun g ↦ by
    rw [hι_eval g]
    change Polynomial.aeval (R := E) v _ ∈ Algebra.adjoin E ({v} : Set R')
    rw [Algebra.adjoin_singleton_eq_range_aeval E v]
    exact ⟨_, rfl⟩
  have hAv_eq_At : Av = At := by
    refine le_antisymm ?_ ?_
    · exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (hι_le (e (X 1))))
    · refine Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_)
      obtain ⟨a, b, hb0, htb⟩ := ht_mem
      have ht_eq : t = b⁻¹ • ι a := by
        have h1 : b⁻¹ • (t * algebraMap E R' b) = b⁻¹ • ι a := congr_arg (b⁻¹ • ·) htb
        rw [Algebra.smul_def] at h1
        have h2 : algebraMap E R' b⁻¹ * (t * algebraMap E R' b) = t := by
          calc
            algebraMap E R' b⁻¹ * (t * algebraMap E R' b)
              = (algebraMap E R' b⁻¹ * algebraMap E R' b) * t := by ring
            _ = t := by rw [← map_mul, inv_mul_cancel₀ hb0, map_one, one_mul]
        rw [h2] at h1
        exact h1
      rw [ht_eq]
      exact Av.smul_mem (hι_mem_Av a) b⁻¹
  have hv_inj : Function.Injective (Polynomial.aeval (R := E) v) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    have hv_int : IsIntegral E v := isAlgebraic_iff_isIntegral.mp ⟨p, hp0, hp⟩
    have hAv_int : Algebra.IsIntegral E Av :=
      Algebra.IsIntegral.adjoin (R := E) (S := ({v} : Set R'))
        fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]; exact hv_int
    have ht_mem_Av : t ∈ Av := hAv_eq_At ▸ Algebra.subset_adjoin (Set.mem_singleton t)
    obtain ⟨q, hq_mon, hqt⟩ := hAv_int.isIntegral ⟨t, ht_mem_Av⟩
    have hqt' : Polynomial.aeval (R := E) t q = 0 := by
      have hval := congr_arg Subtype.val hqt
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using hval
    exact hq_mon.ne_zero (ht_inj (hqt'.trans (map_zero _).symm))
  let φt_hom : Polynomial E →ₐ[E] At :=
    (Polynomial.aeval (R := E) t).codRestrict At fun p ↦ by
      change Polynomial.aeval (R := E) t p ∈ Algebra.adjoin E ({t} : Set R')
      rw [Algebra.adjoin_singleton_eq_range_aeval E t]
      exact ⟨p, rfl⟩
  let φv_hom : Polynomial E →ₐ[E] At :=
    (Polynomial.aeval (R := E) v).codRestrict At fun p ↦ by
      rw [← hAv_eq_At]
      change Polynomial.aeval (R := E) v p ∈ Algebra.adjoin E ({v} : Set R')
      rw [Algebra.adjoin_singleton_eq_range_aeval E v]
      exact ⟨p, rfl⟩
  have hφt_bij : Function.Bijective φt_hom := by
    refine ⟨fun p₁ p₂ h ↦ ht_inj (congr_arg Subtype.val h), fun ⟨x, hx⟩ ↦ ?_⟩
    change x ∈ Algebra.adjoin E ({t} : Set R') at hx
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    rcases hx with ⟨p, rfl⟩
    exact ⟨p, rfl⟩
  have hφv_bij : Function.Bijective φv_hom := by
    refine ⟨fun p₁ p₂ h ↦ hv_inj (congr_arg Subtype.val h), fun ⟨x, hx⟩ ↦ ?_⟩
    change x ∈ At at hx
    rw [← hAv_eq_At] at hx
    change x ∈ Algebra.adjoin E ({v} : Set R') at hx
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    rcases hx with ⟨p, rfl⟩
    exact ⟨p, rfl⟩
  let φt : Polynomial E ≃ₐ[E] At := AlgEquiv.ofBijective φt_hom hφt_bij
  let φv : Polynomial E ≃ₐ[E] At := AlgEquiv.ofBijective φv_hom hφv_bij
  let τ : Polynomial E ≃ₐ[E] Polynomial E := φt.trans φv.symm
  let Ft : Polynomial E := τ.symm Fv
  have hFt_irr : Irreducible Ft := (MulEquiv.irreducible_iff τ.symm.toMulEquiv).mpr hFv_irr
  have hFt_eval : Polynomial.aeval (R := E) t Ft = ι fL := by
    have h1 : φt Ft = φv Fv := by
      dsimp only [Ft, τ]
      simp
    have h2 := congr_arg Subtype.val h1
    change Polynomial.aeval (R := E) t Ft = Polynomial.aeval (R := E) v Fv at h2
    rw [h2, ← hι_eval fL]
  obtain ⟨c, k, d, P, hc0, hk1, hd2, hneg⟩ := hfac
  have hFt_eq : -Ft = Polynomial.C c * Polynomial.X ^ k * P ^ d := by
    apply ht_inj
    rw [map_neg, hFt_eval, hneg, map_mul, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X, map_pow]
  have hFt_deg : Ft.natDegree = 1 := by
    have hneg_irr : Irreducible (-Ft) :=
      ⟨fun hu ↦ hFt_irr.not_isUnit (by simpa using hu.neg),
        fun a b hab ↦ (hFt_irr.isUnit_or_isUnit (show Ft = (-a) * b by linear_combination -hab)).imp
          (fun ha ↦ by simpa using ha.neg) id⟩
    have hsplit : -Ft = Polynomial.X * (Polynomial.C c * Polynomial.X ^ (k - 1) * P ^ d) := by
      rw [hFt_eq]
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, pow_succ]
      ring
    have hX_nu : ¬ IsUnit (Polynomial.X : Polynomial E) := fun hu ↦ by
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X] at h0
      omega
    rcases hneg_irr.isUnit_or_isUnit hsplit with hXu | hRu
    · exact absurd hXu hX_nu
    · have hR0 : (Polynomial.C c * Polynomial.X ^ (k - 1) * P ^ d).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hRu
      have hRne : Polynomial.C c * Polynomial.X ^ (k - 1) * P ^ d ≠ 0 := hRu.ne_zero
      rw [← Polynomial.natDegree_neg, hsplit, Polynomial.natDegree_mul Polynomial.X_ne_zero hRne,
        Polynomial.natDegree_X, hR0]
  have hFv_deg : Fv.natDegree = 1 := by
    have h1 : τ Ft = Fv := AlgEquiv.apply_symm_apply τ Fv
    rw [← h1, algEquiv_polynomial_natDegree τ Ft, hFt_deg]
  have hG_deg : G.natDegree = 1 := by
    have h1 : Fv.natDegree = G.natDegree := Polynomial.natDegree_map_eq_of_injective hemb_inj G
    rw [← h1, hFv_deg]
  have hG_lin : G = Polynomial.C (G.coeff 0) + Polynomial.C (G.coeff 1) * Polynomial.X := by
    refine AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ ?_
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_mul_X, Polynomial.coeff_C]
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < n + 1 + 1)]
  have hG_coeff1 : G.coeff 1 ≠ 0 :=
    hG_deg ▸ Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hG_deg)
  refine ⟨e.symm, G.coeff 0, G.coeff 1, hG_coeff1, ?_⟩
  have h1 : e.symm fL = toPP.symm G := (AlgEquiv.symm_apply_apply toPP _).symm
  rw [h1, hG_lin, map_add, map_mul]
  change Polynomial.eval₂ _ (X 1) (Polynomial.C (G.coeff 0)) +
    Polynomial.eval₂ _ (X 1) (Polynomial.C (G.coeff 1)) * Polynomial.eval₂ _ (X 1) Polynomial.X = _
  simp

end CoordinateFactorization

end MvPolynomial
