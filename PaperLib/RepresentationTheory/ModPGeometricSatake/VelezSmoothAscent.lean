module

public import PaperLib.RepresentationTheory.ModPGeometricSatake.FRationalNormal
public import PaperLib.RepresentationTheory.ModPGeometricSatake.ColonCapture
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian

import PaperLib.RingTheory.Etale.Frobenius
import PaperLib.RingTheory.Flat.IdealIntersection
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.EtaleCoordinates
import TauCeti.RingTheory.CohenMacaulay.Flat
import TauCeti.RingTheory.CohenMacaulay.Smooth
import TauCeti.RingTheory.Etale.Normal
import TauCeti.RingTheory.KrullDimension.Fiber
import TauCeti.RingTheory.Localization.LocalizationLocalization
import TauCeti.RingTheory.QuasiFinite.Height

/-!
# Vélez Smooth Ascent for $F$-Rational Rings

This file proves the smooth ascent half of Vélez's theorem on $F$-rational rings
(J. D. Vélez, *J. Algebra* **172** (1995), Theorem 3.1):

1. **Polynomial ascent**: for any prime `Q` of `MvPolynomial (Fin n) A` lying over a prime `p`
   of `A`, if `A_p` is $F$-rational and Cohen–Macaulay, then `(A[X₁, …, Xₙ])_Q` is $F$-rational
   and Cohen–Macaulay.
2. **Étale ascent**: for any étale ring homomorphism `A → B` and prime `q` of `B` lying over `p`
   of `A`, if `A_p` is $F$-rational and Cohen–Macaulay, then `B_q` is $F$-rational.
3. **Smooth stalk ascent**: for any smooth morphism of schemes `f : X ⟶ Y` and point `x : X`, if
   `𝒪_{Y, f x}` is $F$-rational and Cohen–Macaulay (in characteristic `p`), then `𝒪_{X, x}` is
   $F$-rational.
-/

universe u

open IsLocalRing Polynomial TensorProduct

namespace RingTheory

/-! ### 1. Polynomial ascent for $F$-rational Cohen–Macaulay local rings -/

section PolynomialAscent

/-- Over a local ring `A`, a polynomial `u ∈ A[X]` with at least one unit coefficient is a
non-zerodivisor in `A[X]`. -/
private lemma eq_zero_of_mul_eq_zero_of_exists_isUnit_coeff
    {A : Type u} [CommRing A] [IsLocalRing A]
    {u h : A[X]} (hu : ∃ i : ℕ, IsUnit (u.coeff i)) (huh : u * h = 0) : h = 0 := by
  classical
  let m : Ideal A := maximalIdeal A
  let N : Ideal A := Ideal.span (h.support.image h.coeff : Set A)
  have hN_fg : N.FG := ⟨h.support.image h.coeff, rfl⟩
  have hcoeff_mem : ∀ j : ℕ, h.coeff j ∈ N := fun j ↦ by
    by_cases hj : j ∈ h.support
    · exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem h.coeff hj))
    · rw [Polynomial.notMem_support_iff.mp hj]
      exact N.zero_mem
  have hN_le : N ≤ m • N := by
    rw [Ideal.span_le]
    intro a ha
    by_contra ha_not
    have hex_j : ∃ j ∈ h.support, h.coeff j ∉ m • N := by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨j, hj, rfl⟩
      exact ⟨j, hj, ha_not⟩
    let Sj : Finset ℕ := h.support.filter (fun j ↦ h.coeff j ∉ m • N)
    have hSj_ne : Sj.Nonempty := by
      rcases hex_j with ⟨j, hj, hj_not⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, hj_not⟩⟩
    let j₀ := Sj.max' hSj_ne
    have hj₀_mem : j₀ ∈ Sj := Finset.max'_mem Sj hSj_ne
    have hj₀_not : h.coeff j₀ ∉ m • N := (Finset.mem_filter.mp hj₀_mem).2
    have hj₀_gt : ∀ j : ℕ, j₀ < j → h.coeff j ∈ m • N := fun j hj ↦ by
      by_contra hnot
      have hj_supp : j ∈ h.support := Polynomial.mem_support_iff.mpr fun h0 ↦
        hnot (h0 ▸ Submodule.zero_mem _)
      have hj_Sj : j ∈ Sj := Finset.mem_filter.mpr ⟨hj_supp, hnot⟩
      exact not_le_of_gt hj (Finset.le_max' Sj j hj_Sj)
    let Si : Finset ℕ := u.support.filter (fun i ↦ u.coeff i ∉ m)
    have hSi_ne : Si.Nonempty := by
      rcases hu with ⟨i, hi⟩
      have hi_not : u.coeff i ∉ m := IsLocalRing.notMem_maximalIdeal.mpr hi
      have hi_supp : i ∈ u.support := Polynomial.mem_support_iff.mpr fun h0 ↦
        hi_not (h0 ▸ m.zero_mem)
      exact ⟨i, Finset.mem_filter.mpr ⟨hi_supp, hi_not⟩⟩
    let i₀ := Si.max' hSi_ne
    have hi₀_mem : i₀ ∈ Si := Finset.max'_mem Si hSi_ne
    have hi₀_unit : IsUnit (u.coeff i₀) :=
      IsLocalRing.notMem_maximalIdeal.mp (Finset.mem_filter.mp hi₀_mem).2
    have hi₀_gt : ∀ i : ℕ, i₀ < i → u.coeff i ∈ m := fun i hi ↦ by
      by_contra hnot
      have hi_supp : i ∈ u.support := Polynomial.mem_support_iff.mpr fun h0 ↦
        hnot (h0 ▸ m.zero_mem)
      have hi_Si : i ∈ Si := Finset.mem_filter.mpr ⟨hi_supp, hnot⟩
      exact not_le_of_gt hi (Finset.le_max' Si i hi_Si)
    have hsum0 : ∑ x ∈ Finset.antidiagonal (i₀ + j₀), u.coeff x.1 * h.coeff x.2 = 0 := by
      rw [← Polynomial.coeff_mul, huh, Polynomial.coeff_zero]
    have hmem_pair : (i₀, j₀) ∈ Finset.antidiagonal (i₀ + j₀) :=
      Finset.mem_antidiagonal.mpr rfl
    have hrest : ∑ x ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀),
        u.coeff x.1 * h.coeff x.2 ∈ m • N := by
      refine Submodule.sum_mem _ fun x hx ↦ ?_
      have hx_ne : x ≠ (i₀, j₀) := (Finset.mem_erase.mp hx).1
      have hx_sum : x.1 + x.2 = i₀ + j₀ := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      rcases lt_trichotomy x.1 i₀ with hlt | heq | hgt
      · have hj_gt : j₀ < x.2 := by omega
        exact Submodule.smul_mem _ (u.coeff x.1) (hj₀_gt x.2 hj_gt)
      · exfalso
        apply hx_ne
        exact Prod.ext heq (by omega)
      · exact Submodule.smul_mem_smul (hi₀_gt x.1 hgt) (hcoeff_mem x.2)
    have hterm : u.coeff i₀ * h.coeff j₀ ∈ m • N := by
      have hadd := Finset.add_sum_erase (Finset.antidiagonal (i₀ + j₀))
        (fun x ↦ u.coeff x.1 * h.coeff x.2) hmem_pair
      rw [hsum0] at hadd
      have heq : u.coeff i₀ * h.coeff j₀ =
          -(∑ x ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀), u.coeff x.1 * h.coeff x.2) :=
        eq_neg_of_add_eq_zero_left hadd
      rw [heq]
      exact Submodule.neg_mem _ hrest
    obtain ⟨v, hv⟩ := hi₀_unit.exists_left_inv
    have hj₀_in : h.coeff j₀ ∈ m • N := by
      have h1 : v * (u.coeff i₀ * h.coeff j₀) ∈ m • N := Submodule.smul_mem _ v hterm
      rwa [← mul_assoc, hv, one_mul] at h1
    exact hj₀_not hj₀_in
  have hN_bot : N = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson m N hN_fg hN_le
      (Ideal.jacobson_bot.symm.trans (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top)).ge
  ext j
  have hj := hcoeff_mem j
  rw [hN_bot, Ideal.mem_bot] at hj
  simpa using hj

/-- Over a local ring `R` and any proper ideal `K ≤ maximalIdeal R`, if `u ∉ (maximalIdeal R)R[X]`
and `u * h ∈ K R[X]`, then `h ∈ K R[X]`. -/
private lemma mem_map_C_of_mul_mem_map_C
    {R : Type u} [CommRing R] [IsLocalRing R]
    {K : Ideal R} (hK : K ≤ maximalIdeal R) {u h : R[X]}
    (hu : u ∉ (maximalIdeal R).map Polynomial.C) (huh : u * h ∈ K.map Polynomial.C) :
    h ∈ K.map Polynomial.C := by
  have hK_ne_top : K ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hK
  have : Nontrivial (R ⧸ K) := Ideal.Quotient.nontrivial_iff.mpr hK_ne_top
  let _ : IsLocalRing (R ⧸ K) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hu_unit : ∃ i : ℕ, IsUnit ((u.map (Ideal.Quotient.mk K)).coeff i) := by
    rw [Ideal.mem_map_C_iff, not_forall] at hu
    obtain ⟨i, hi⟩ := hu
    refine ⟨i, ?_⟩
    rw [Polynomial.coeff_map]
    exact (IsLocalRing.notMem_maximalIdeal.mp hi).map (Ideal.Quotient.mk K)
  have huh_zero : u.map (Ideal.Quotient.mk K) * h.map (Ideal.Quotient.mk K) = 0 := by
    rw [← Polynomial.map_mul]
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_C_iff.mp huh n
  have hh_zero := eq_zero_of_mul_eq_zero_of_exists_isUnit_coeff hu_unit huh_zero
  rw [Ideal.mem_map_C_iff]
  intro n
  have hn := congrArg (fun f : (R ⧸ K)[X] ↦ f.coeff n) hh_zero
  simpa [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] using hn

/-- Coefficient formula for `g ^ (p ^ e)` in characteristic `p`: the `(j * p ^ e)`-th coefficient
equals `(g.coeff j) ^ (p ^ e)`, and all other coefficients vanish. -/
private lemma coeff_pow_prime_pow_of_charP
    {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (g : R[X]) (e k : ℕ) :
    (g ^ (p ^ e)).coeff k =
      if p ^ e ∣ k then (g.coeff (k / p ^ e)) ^ (p ^ e) else 0 := by
  have hpe_pos : 0 < p ^ e := Nat.pow_pos (Fact.out : p.Prime).pos
  have hsum : g ^ (p ^ e) =
      ∑ i ∈ g.support, Polynomial.monomial (i * p ^ e) ((g.coeff i) ^ (p ^ e)) := by
    have hg : g = ∑ i ∈ g.support, Polynomial.monomial i (g.coeff i) := g.as_sum_support
    conv_lhs => rw [hg]
    change iterateFrobenius R[X] p e (∑ i ∈ g.support, Polynomial.monomial i (g.coeff i)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (Polynomial.monomial i (g.coeff i)) ^ (p ^ e) = _
    rw [Polynomial.monomial_pow]
  rw [hsum, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  split_ifs with hdvd
  · obtain ⟨j, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left j hpe_pos]
    by_cases hj : j ∈ g.support
    · rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro i _ hij
        have hne : i * p ^ e ≠ p ^ e * j := fun heq ↦
          hij (Nat.eq_of_mul_eq_mul_right hpe_pos (heq.trans (mul_comm _ _)))
        simp [hne]
      · intro hnot; exact absurd hj hnot
    · have hg0 : g.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
      rw [hg0, zero_pow hpe_pos.ne']
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : i * p ^ e ≠ p ^ e * j := fun heq ↦
        hj ((Nat.eq_of_mul_eq_mul_right hpe_pos (heq.trans (mul_comm _ _))) ▸ hi)
      simp [hne]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : i * p ^ e ≠ k := fun heq ↦ hdvd ⟨i, heq.symm.trans (mul_comm _ _)⟩
    simp [hne]

/-- For `c₀ ≠ 0` of degree `m` and `p ^ e > m`, the `(m + j * p ^ e)`-th coefficient of
`c₀ * g ^ (p ^ e)` in characteristic `p` equals `c₀.coeff m * (g.coeff j) ^ (p ^ e)`. -/
private lemma coeff_mul_pow_prime_pow_eq
    {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (c₀ g : R[X]) {e : ℕ} (he : c₀.natDegree < p ^ e) (j : ℕ) :
    (c₀ * g ^ (p ^ e)).coeff (c₀.natDegree + j * p ^ e) =
      c₀.coeff c₀.natDegree * (g.coeff j) ^ (p ^ e) := by
  have hpe_pos : 0 < p ^ e := Nat.pow_pos (Fact.out : p.Prime).pos
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (c₀.natDegree, j * p ^ e)]
  · rw [coeff_pow_prime_pow_of_charP]
    have hdvd : p ^ e ∣ j * p ^ e := ⟨j, mul_comm _ _⟩
    simp [hdvd, Nat.mul_div_cancel j hpe_pos]
  · intro x hx hxne
    have hxsum : x.1 + x.2 = c₀.natDegree + j * p ^ e := Finset.mem_antidiagonal.mp hx
    by_cases hgt : c₀.natDegree < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
    · have hle : x.1 ≤ c₀.natDegree := not_lt.mp hgt
      have hlt : x.1 < c₀.natDegree := lt_of_le_of_ne hle fun heq ↦
        hxne (Prod.ext heq (by omega))
      rw [coeff_pow_prime_pow_of_charP]
      have hndvd : ¬ p ^ e ∣ x.2 := by
        intro ⟨q, hq⟩
        have h1 : j * p ^ e < q * p ^ e := by
          rw [← mul_comm (p ^ e) q, ← hq]; omega
        have h2 : q * p ^ e < (j + 1) * p ^ e := by
          rw [← mul_comm (p ^ e) q, ← hq, add_mul, one_mul]; omega
        have hjq : j < q := (Nat.mul_lt_mul_right hpe_pos).mp h1
        have hqj : q < j + 1 := (Nat.mul_lt_mul_right hpe_pos).mp h2
        omega
      simp [hndvd]
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr (rfl : c₀.natDegree + j * p ^ e = _)) hnot

/-- If `K` is an ideal of `R` tightly closed in characteristic `p` and `c₀ ∈ R[X]` is nonzero, then
every `g ∈ R[X]` with `c₀ * g ^ (p ^ e) ∈ (K.frobeniusBracketPow p e) R[X]` for all sufficiently
large `e` belongs to `K R[X]`. -/
private lemma mem_map_C_of_tight_closure_relation
    {R : Type u} [CommRing R] [IsDomain R] {p : ℕ} [Fact p.Prime] [CharP R p]
    {K : Ideal R} (hK : K.IsTightlyClosed p) {c₀ g : R[X]} (hc₀ : c₀ ≠ 0)
    (e₀ : ℕ) (hrel : ∀ e ≥ e₀, c₀ * g ^ (p ^ e) ∈ (K.frobeniusBracketPow p e).map Polynomial.C) :
    g ∈ K.map Polynomial.C := by
  have hlead_ne : c₀.coeff c₀.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hc₀
  rw [Ideal.mem_map_C_iff]
  intro j
  rw [← hK, Ideal.mem_tightClosure_iff]
  refine ⟨c₀.coeff c₀.natDegree,
    (Ring.mem_minimalPrimeCompl_iff_ne_zero (R := R)).mpr hlead_ne,
    max e₀ (c₀.natDegree + 1), fun e he ↦ ?_⟩
  have hpe_gt : c₀.natDegree < p ^ e := by
    have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hpow : c₀.natDegree + 1 ≤ 2 ^ (c₀.natDegree + 1) :=
      Nat.le_of_lt (Nat.lt_two_pow_self)
    have hmono1 : 2 ^ (c₀.natDegree + 1) ≤ 2 ^ e :=
      Nat.pow_le_pow_right (by omega) (le_of_max_le_right he)
    have hmono2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left h2 e
    omega
  rw [← coeff_mul_pow_prime_pow_eq c₀ g hpe_gt j]
  exact Ideal.mem_map_C_iff.mp (hrel e (le_of_max_le_left he)) _

/-- In a PID `κ[X]` over a field `κ`, any nonzero prime ideal has height `1`. -/
private lemma height_eq_one_of_isPrime_ne_bot_polynomial_field
    {κ : Type u} [Field κ] (Q : Ideal κ[X]) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    Q.height = 1 := by
  have hle : Q.height ≤ 1 := by
    have h1 := Ideal.height_le_ringKrullDim_of_isPrime (I := Q)
    have h2 : ringKrullDim κ[X] ≤ 1 := Ring.krullDimLE_iff.mp inferInstance
    exact_mod_cast h1.trans h2
  have hge : 1 ≤ Q.height := by
    have h := Ideal.height_add_one_le_of_lt_of_isPrime
      (I := (⊥ : Ideal κ[X])) (J := Q) (bot_lt_iff_ne_bot.mpr hQ)
    simpa [Ideal.height_bot] using h
  exact le_antisymm hle hge

/-- **1-variable local polynomial ascent**: if `(R, 𝔪)` is an $F$-rational Cohen–Macaulay local
ring of characteristic `p` and `Q` is a prime ideal of `R[X]` lying over `𝔪`, then `R[X]_Q` is
$F$-rational and Cohen–Macaulay. -/
private theorem isFRationalLocal_and_isCohenMacaulay_localization_polynomial_of_liesOver
    {R : Type u} [CommRing R] [IsLocalRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (hR : IsFRationalLocal R p) (hCM : Module.IsCohenMacaulay R R)
    (Q : Ideal R[X]) [Q.IsPrime] [CharP (Localization.AtPrime Q) p]
    (hQ_under : Q.comap Polynomial.C = maximalIdeal R) :
    IsFRationalLocal (Localization.AtPrime Q) p ∧
      Module.IsCohenMacaulay (Localization.AtPrime Q) (Localization.AtPrime Q) := by
  have : IsNoetherianRing R := hR.isNoetherianRing
  have : IsDomain R := hR.isDomain
  have : IsNoetherianRing R[X] := Polynomial.isNoetherianRing
  let S := Localization.AtPrime Q
  have hCM_R_ring : TauCeti.Ring.IsCohenMacaulay R :=
    TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr hCM
  have hCM_S : Module.IsCohenMacaulay S S :=
    Polynomial.isCohenMacaulay_localization_atPrime
      (fun P _ ↦ hCM_R_ring.isCohenMacaulay_localization P) Q
  have : TauCeti.Ring.IsCohenMacaulay S :=
    TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr hCM_S
  have hloc_RS : IsLocalHom (algebraMap R S) := by
    have hcomap : (maximalIdeal S).comap (algebraMap R S) = maximalIdeal R := by
      change (maximalIdeal S).comap ((algebraMap R[X] S).comp Polynomial.C) = maximalIdeal R
      rw [← Ideal.comap_comap]
      change ((maximalIdeal S).under R[X]).comap Polynomial.C = maximalIdeal R
      rw [Localization.AtPrime.under_maximalIdeal]
      exact hQ_under
    exact ⟨fun a ha ↦ IsLocalRing.notMem_maximalIdeal.mp fun ham ↦
      IsLocalRing.notMem_maximalIdeal.mpr ha
        (Ideal.mem_comap.mp (hcomap.symm ▸ ham : a ∈ (maximalIdeal S).comap (algebraMap R S)))⟩
  have hflat_RS : Module.Flat R S := Module.Flat.trans R R[X] S
  have hgd_RS : Algebra.HasGoingDown R S := inferInstance
  -- Pick a system of parameters `xs` of `R` with parameter ideal `I`.
  obtain ⟨xs, hxs⟩ := IsLocalRing.exists_isListSystemOfParameters R
  let I : Ideal R := Ideal.ofList xs
  have hI_tc : I.IsTightlyClosed p := hR.isTightlyClosed_of_isListSystemOfParameters hxs
  have hI_le_m : I ≤ maximalIdeal R := hxs.isSubsystemOfParameters.ofList_le_maximalIdeal
  have hI_rad : I.radical = maximalIdeal R := hxs.radical_ofList_eq_maximalIdeal
  have hmC_le : (maximalIdeal R).map Polynomial.C ≤ Q :=
    Ideal.map_le_iff_le_comap.mpr hQ_under.ge
  -- Split into Case 1 (`Q = 𝔪 R[X]`) and Case 2 (`𝔪 R[X] < Q`).
  refine ⟨?_, hCM_S⟩
  by_cases hQ_eq : (maximalIdeal R).map Polynomial.C = Q
  · -- Case 1: `Q = 𝔪 R[X]`. Then `xs` maps to a system of parameters of `S`.
    let ys : List S := xs.map (algebraMap R S)
    have hys_ofList : Ideal.ofList ys = I.map (algebraMap R S) := (Ideal.map_ofList _ xs).symm
    have hmap_m : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S := by
      change (maximalIdeal R).map ((algebraMap R[X] S).comp Polynomial.C) = maximalIdeal S
      rw [← Ideal.map_map, hQ_eq]
      exact Localization.AtPrime.map_eq_maximalIdeal
    have hdim_S : ringKrullDim S = ringKrullDim R :=
      TauCeti.ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq hmap_m
    have hys_sop : IsListSystemOfParameters S ys := by
      rw [isListSystemOfParameters_iff_ofList]
      refine ⟨inferInstance, le_antisymm ?_ ?_, ?_⟩
      · rw [← (maximalIdeal.isMaximal S).isPrime.radical]
        refine Ideal.radical_mono ?_
        rw [hys_ofList, ← hmap_m]
        exact Ideal.map_mono hI_le_m
      · rw [← hmap_m, Ideal.map_le_iff_le_comap]
        intro r hr
        obtain ⟨n, hn⟩ := hI_rad.symm ▸ hr
        exact ⟨n, by rw [← map_pow, hys_ofList]; exact Ideal.mem_map_of_mem _ hn⟩
      · rw [List.length_map, hdim_S]
        exact hxs.length_eq_ringKrullDim
    -- Show `Ideal.ofList ys` is tightly closed in `S`.
    refine isFRationalLocal_of_isCohenMacaulay_of_exists_isTightlyClosed ⟨ys, hys_sop, ?_⟩
    rw [Ideal.isTightlyClosed_iff]
    intro x hx
    obtain ⟨g, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl x
    have hg_tc : algebraMap R[X] S g ∈ (Ideal.ofList ys).tightClosure p := by
      have hmul := (Ideal.tightClosure (Ideal.ofList ys) p).mul_mem_left
        (algebraMap R[X] S s) hx
      rwa [IsLocalization.mk'_spec' S g ⟨s, hs⟩] at hmul
    rw [Ideal.mem_tightClosure_iff] at hg_tc
    obtain ⟨cS, hcS, e₀, hrelS⟩ := hg_tc
    have hcS0 : cS ≠ 0 := (Ring.mem_minimalPrimeCompl_iff_ne_zero (R := S)).mp hcS
    obtain ⟨c₀, ⟨t₀, ht₀⟩, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl cS
    have hc₀ : c₀ ≠ 0 := fun h ↦ hcS0 (by simp [h])
    have hrel_poly : ∀ e ≥ e₀,
        c₀ * g ^ (p ^ e) ∈ (I.frobeniusBracketPow p e).map Polynomial.C := by
      intro e he
      have hS_mem := hrelS e he
      have hmul_t : algebraMap R[X] S (c₀ * g ^ (p ^ e)) ∈
          (Ideal.ofList ys).frobeniusBracketPow p e := by
        have h1 := ((Ideal.ofList ys).frobeniusBracketPow p e).mul_mem_left
          (algebraMap R[X] S t₀) hS_mem
        rw [← mul_assoc, IsLocalization.mk'_spec' S c₀ ⟨t₀, ht₀⟩, ← map_pow, ← map_mul] at h1
        exact h1
      have hfb_eq : (Ideal.ofList ys).frobeniusBracketPow p e =
          ((I.frobeniusBracketPow p e).map Polynomial.C).map (algebraMap R[X] S) := by
        rw [hys_ofList, ← map_frobeniusBracketPow (algebraMap R S),
          IsScalarTower.algebraMap_eq R R[X] S, ← Ideal.map_map]
        rfl
      rw [hfb_eq, IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl S] at hmul_t
      obtain ⟨u, hu, huh⟩ := hmul_t
      have hu_not : u ∉ (maximalIdeal R).map Polynomial.C := by rwa [hQ_eq]
      have hKe_le : I.frobeniusBracketPow p e ≤ maximalIdeal R := by
        rw [Ideal.frobeniusBracketPow_def, Ideal.map_le_iff_le_comap]
        intro a ha
        rw [Ideal.mem_comap, iterateFrobenius_def]
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero e (Fact.out : p.Prime).ne_zero)
        rw [hk, pow_succ]
        exact (maximalIdeal R).mul_mem_left _ (hI_le_m ha)
      exact mem_map_C_of_mul_mem_map_C hKe_le hu_not huh
    have hg_mem : g ∈ I.map Polynomial.C :=
      mem_map_C_of_tight_closure_relation hI_tc hc₀ e₀ hrel_poly
    have hgs_mem : algebraMap R[X] S g ∈ Ideal.ofList ys := by
      rw [hys_ofList, IsScalarTower.algebraMap_eq R R[X] S, ← Ideal.map_map]
      exact Ideal.mem_map_of_mem _ hg_mem
    obtain ⟨v, hv⟩ := (IsLocalization.map_units S (⟨s, hs⟩ : Q.primeCompl)).exists_left_inv
    have hx_eq : IsLocalization.mk' S g ⟨s, hs⟩ = v * algebraMap R[X] S g := by
      rw [← IsLocalization.mk'_spec' S g ⟨s, hs⟩, ← mul_assoc, hv, one_mul]
    rw [hx_eq]
    exact (Ideal.ofList ys).mul_mem_left v hgs_mem
  · -- Case 2: `𝔪 R[X] < Q`. Lift the monic generator `f̄` of `Q / 𝔪 R[X]` to `f ∈ Q`.
    have hmC_lt : (maximalIdeal R).map Polynomial.C < Q := lt_of_le_of_ne hmC_le hQ_eq
    let κ := IsLocalRing.ResidueField R
    let π : R[X] →+* κ[X] := Polynomial.mapRingHom (IsLocalRing.residue R)
    have hπ_surj : Function.Surjective π :=
      Polynomial.map_surjective _ IsLocalRing.residue_surjective
    have hπ_ker : RingHom.ker π = (maximalIdeal R).map Polynomial.C := by
      ext h
      rw [RingHom.mem_ker, Ideal.mem_map_C_iff, AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
      simp only [π, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero]
      exact forall_congr' fun n ↦ by rw [← RingHom.mem_ker, IsLocalRing.ker_residue]
    let Qbar : Ideal κ[X] := Q.map π
    have hQbar_prime : Qbar.IsPrime :=
      Ideal.map_isPrime_of_surjective hπ_surj (hπ_ker.symm ▸ hmC_le)
    have hQbar_ne_bot : Qbar ≠ ⊥ := fun hbot ↦ hmC_lt.not_ge <| hπ_ker ▸ fun h hh ↦ by
      rw [RingHom.mem_ker, ← Ideal.mem_bot, ← hbot]; exact Ideal.mem_map_of_mem π hh
    have hQbar_max : Qbar.IsMaximal := hQbar_prime.isMaximal hQbar_ne_bot
    have hQbar_comap : Qbar.comap π = Q := by
      rw [Ideal.comap_map_of_surjective' π hπ_surj Q, hπ_ker, sup_eq_left.mpr hmC_le]
    have hQ_max : Q.IsMaximal :=
      hQbar_comap ▸ Ideal.comap_isMaximal_of_surjective π hπ_surj
    -- Generator `f̄` of `Qbar` in the PID `κ[X]`, normalized to be monic of degree `r ≥ 1`.
    obtain ⟨f₀, hf₀⟩ := (IsPrincipalIdealRing.principal Qbar).principal
    have hf₀_ne : f₀ ≠ 0 := fun h ↦ hQbar_ne_bot (by rw [hf₀, h, Ideal.submodule_span_eq,
      Ideal.span_singleton_zero])
    let fbar : κ[X] := Polynomial.C f₀.leadingCoeff⁻¹ * f₀
    have hfbar_monic : fbar.Monic := by
      simpa only [fbar, mul_comm] using Polynomial.monic_mul_leadingCoeff_inv hf₀_ne
    have hQbar_span : Qbar = Ideal.span {fbar} := by
      rw [hf₀, Ideal.submodule_span_eq]
      refine le_antisymm ?_ ?_
      · rw [Ideal.span_singleton_le_iff_mem]
        have hf0_eq : f₀ = Polynomial.C f₀.leadingCoeff * fbar := by
          dsimp only [fbar]
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf₀_ne),
            map_one, one_mul]
        rw [hf0_eq]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    set r : ℕ := fbar.natDegree
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      have hfbar_one : fbar = 1 := Polynomial.eq_one_of_monic_natDegree_zero hfbar_monic hr0
      exact hQbar_prime.ne_top (by rw [hQbar_span, hfbar_one, Ideal.span_singleton_one])
    -- Lift `fbar` to a monic polynomial `f ∈ Q` of degree `r`.
    have hfbar_mem : fbar ∈ Qbar := hQbar_span ▸ Ideal.subset_span rfl
    obtain ⟨f₁, hf₁Q, hf₁π⟩ := (Ideal.mem_map_iff_of_surjective π hπ_surj).mp hfbar_mem
    let f : R[X] := Polynomial.X ^ r + ∑ i ∈ Finset.range r, Polynomial.monomial i (f₁.coeff i)
    have hsum_deg_lt : (∑ i ∈ Finset.range r, Polynomial.monomial i (f₁.coeff i)).degree <
        (r : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_iff_ne_bot.mpr (by simp))]
      intro i hi
      refine lt_of_le_of_lt (Polynomial.degree_monomial_le i _) ?_
      simpa [Nat.cast_withBot] using Finset.mem_range.mp hi
    have hf_monic : f.Monic := Polynomial.monic_X_pow_add hsum_deg_lt
    have hf_deg : f.natDegree = r := by
      refine Polynomial.natDegree_eq_of_degree_eq_some ?_
      have hlt : (∑ i ∈ Finset.range r, Polynomial.monomial i (f₁.coeff i)).degree <
          (Polynomial.X ^ r : R[X]).degree := by
        rw [Polynomial.degree_X_pow]
        exact hsum_deg_lt
      rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow,
        Nat.cast_withBot]
    have hπf : π f = fbar := by
      ext i
      simp only [f, π, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_add,
        Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
      by_cases hir : i < r
      · have hne : i ≠ r := ne_of_lt hir
        simp only [hne, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
          have h1 := congrArg (fun g : κ[X] ↦ g.coeff i) hf₁π
          simpa [π] using h1
        · intro b _ hbi; simp [hbi]
        · intro hnot; exact absurd (Finset.mem_range.mpr hir) hnot
      · by_cases heq : i = r
        · rw [heq]
          have hsum0 : ∑ x ∈ Finset.range r, (if x = r then f₁.coeff x else 0) = 0 :=
            Finset.sum_eq_zero fun b hb ↦ by simp [ne_of_lt (Finset.mem_range.mp hb)]
          simp only [↓reduceIte, hsum0, add_zero, map_one]
          exact hfbar_monic.coeff_natDegree.symm
        · have hgt : r < i := by omega
          have hne : i ≠ r := ne_of_gt hgt
          have hsum0 : ∑ x ∈ Finset.range r, (if x = i then f₁.coeff x else 0) = 0 :=
            Finset.sum_eq_zero fun b hb ↦ by simp [ne_of_lt (lt_trans (Finset.mem_range.mp hb) hgt)]
          simp only [hne, ↓reduceIte, hsum0, add_zero, map_zero]
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm
    have hfQ : f ∈ Q := by
      have hsub : f - f₁ ∈ RingHom.ker π := by
        rw [RingHom.mem_ker, map_sub, hπf, hf₁π, sub_self]
      rw [hπ_ker] at hsub
      have := Q.add_mem (hmC_le hsub) hf₁Q
      simpa using this
    have hQ_eq_sup : Q = (maximalIdeal R).map Polynomial.C ⊔ Ideal.span {f} := by
      refine le_antisymm ?_ (sup_le hmC_le ((Ideal.span_singleton_le_iff_mem Q).mpr hfQ))
      intro h hh
      have hπh : π h ∈ Ideal.span {fbar} := hQbar_span ▸ Ideal.mem_map_of_mem π hh
      obtain ⟨qbar, hqbar⟩ := Ideal.mem_span_singleton.mp hπh
      obtain ⟨q, rfl⟩ := hπ_surj qbar
      have hdiff : h - f * q ∈ RingHom.ker π := by
        rw [RingHom.mem_ker, map_sub, map_mul, hπf, ← hqbar, sub_self]
      rw [hπ_ker] at hdiff
      have heq : h = (h - f * q) + q * f := by ring
      rw [heq]
      exact Submodule.add_mem_sup hdiff (Ideal.mul_mem_left _ q (Ideal.subset_span rfl))
    -- Show `ys` is a system of parameters of `S`.
    let J : Ideal R[X] := I.map Polynomial.C ⊔ Ideal.span {f}
    let ys : List S := xs.map (algebraMap R S) ++ [algebraMap R[X] S f]
    have hys_ofList : Ideal.ofList ys = J.map (algebraMap R[X] S) := by
      have h1 : Ideal.ofList (xs.map (algebraMap R S)) =
          (I.map Polynomial.C).map (algebraMap R[X] S) := by
        rw [Ideal.map_map, show (algebraMap R[X] S).comp Polynomial.C = algebraMap R S from
          (IsScalarTower.algebraMap_eq R R[X] S).symm,
          show I = Ideal.ofList xs from rfl, Ideal.map_ofList]
      rw [show ys = xs.map (algebraMap R S) ++ [algebraMap R[X] S f] from rfl,
        Ideal.ofList_append, Ideal.ofList_singleton, h1,
        show J = I.map Polynomial.C ⊔ Ideal.span {f} from rfl, Ideal.map_sup]
      congr 1
      rw [Ideal.map_span, Set.image_singleton]
    -- Compute `ringKrullDim S = ringKrullDim R + 1` via `S ⧸ 𝔪_R S ≃+* κ[X]_{Qbar}`.
    have hfiber_dim : ringKrullDim (S ⧸ (maximalIdeal R).map (algebraMap R S)) = 1 := by
      have hunit_fib : ∀ t : Q.primeCompl,
          IsUnit (((algebraMap κ[X] (Localization.AtPrime Qbar)).comp π) t) := by
        intro ⟨t, ht⟩
        have hπt : π t ∈ Qbar.primeCompl := fun hmem ↦ ht (hQbar_comap ▸ hmem)
        exact IsLocalization.map_units (Localization.AtPrime Qbar) ⟨π t, hπt⟩
      let φfib : S →+* Localization.AtPrime Qbar := IsLocalization.lift hunit_fib
      have hφfib_surj : Function.Surjective φfib := fun y ↦ by
        obtain ⟨a, ⟨b, hb⟩, rfl⟩ := IsLocalization.exists_mk'_eq Qbar.primeCompl y
        obtain ⟨a', rfl⟩ := hπ_surj a
        obtain ⟨b', rfl⟩ := hπ_surj b
        have hb' : b' ∈ Q.primeCompl := fun hmem ↦ hb (Ideal.mem_map_of_mem π hmem)
        refine ⟨IsLocalization.mk' S a' ⟨b', hb'⟩, ?_⟩
        exact (IsLocalization.lift_mk'_spec hunit_fib a'
          (IsLocalization.mk' (Localization.AtPrime Qbar) (π a') ⟨π b', hb⟩) ⟨b', hb'⟩).mpr
          (IsLocalization.mk'_spec' (Localization.AtPrime Qbar) (π a') ⟨π b', hb⟩).symm
      have hφfib_ker : RingHom.ker φfib = (maximalIdeal R).map (algebraMap R S) := by
        refine le_antisymm ?_ ?_
        · intro x hx
          obtain ⟨a, ⟨b, hb⟩, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl x
          have hπb : π b ∈ Qbar.primeCompl := fun hmem ↦ hb (hQbar_comap ▸ hmem)
          have hmk0 : IsLocalization.mk' (Localization.AtPrime Qbar) (π a) ⟨π b, hπb⟩ = 0 := by
            have hspec := (IsLocalization.lift_mk'_spec (S := S) hunit_fib a
              (IsLocalization.mk' (Localization.AtPrime Qbar) (π a) ⟨π b, hπb⟩) ⟨b, hb⟩).mpr
              (IsLocalization.mk'_spec' (Localization.AtPrime Qbar) (π a) ⟨π b, hπb⟩).symm
            exact hspec.symm.trans (RingHom.mem_ker.mp hx)
          obtain ⟨⟨t, ht⟩, ht0⟩ := (IsLocalization.mk'_eq_zero_iff (π a) ⟨π b, hπb⟩).mp hmk0
          have htne : t ≠ 0 := fun h0 ↦ ht (h0 ▸ Qbar.zero_mem)
          have hπa0 : π a = 0 := (mul_eq_zero.mp ht0).resolve_left htne
          have ha_ker : a ∈ (maximalIdeal R).map Polynomial.C := hπ_ker ▸ RingHom.mem_ker.mpr hπa0
          obtain ⟨v, hv⟩ := (IsLocalization.map_units S (⟨b, hb⟩ : Q.primeCompl)).exists_left_inv
          have hx_eq : IsLocalization.mk' S a ⟨b, hb⟩ = v * algebraMap R[X] S a := by
            rw [← IsLocalization.mk'_spec' S a ⟨b, hb⟩, ← mul_assoc, hv, one_mul]
          rw [hx_eq, IsScalarTower.algebraMap_eq R R[X] S, ← Ideal.map_map]
          exact Ideal.mul_mem_left _ v (Ideal.mem_map_of_mem _ ha_ker)
        · rw [Ideal.map_le_iff_le_comap]
          intro r hr
          rw [Ideal.mem_comap, RingHom.mem_ker, IsScalarTower.algebraMap_apply R R[X] S,
            IsLocalization.lift_eq, RingHom.comp_apply]
          have h0 : π (Polynomial.C r) = 0 := by
            rw [← RingHom.mem_ker, hπ_ker]
            exact Ideal.mem_map_of_mem _ hr
          change (algebraMap κ[X] (Localization.AtPrime Qbar)) (π (Polynomial.C r)) = 0
          rw [h0, map_zero]
      let eFib : S ⧸ (maximalIdeal R).map (algebraMap R S) ≃+* Localization.AtPrime Qbar :=
        (Ideal.quotientEquivAlgOfEq S hφfib_ker.symm).toRingEquiv.trans
          (RingHom.quotientKerEquivOfSurjective hφfib_surj)
      rw [ringKrullDim_eq_of_ringEquiv eFib, IsLocalization.AtPrime.ringKrullDim_eq_height Qbar,
        height_eq_one_of_isPrime_ne_bot_polynomial_field Qbar hQbar_ne_bot]
      rfl
    have hdim_S : ringKrullDim S = ringKrullDim R + 1 := by
      have hadd := TauCeti.ringKrullDim_eq_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal
        R (S := S)
      rw [hadd, hfiber_dim]
    have hys_sop : IsListSystemOfParameters S ys := by
      rw [isListSystemOfParameters_iff_ofList]
      refine ⟨inferInstance, le_antisymm ?_ ?_, ?_⟩
      · rw [← (maximalIdeal.isMaximal S).isPrime.radical]
        refine Ideal.radical_mono ?_
        rw [hys_ofList, ← Localization.AtPrime.map_eq_maximalIdeal (I := Q)]
        exact Ideal.map_mono (sup_le ((Ideal.map_mono hI_le_m).trans hmC_le)
          ((Ideal.span_singleton_le_iff_mem Q).mpr hfQ))
      · rw [← Localization.AtPrime.map_eq_maximalIdeal (I := Q), Ideal.map_le_iff_le_comap]
        refine hQ_eq_sup.le.trans (sup_le ?_ ?_)
        · rw [Ideal.map_le_iff_le_comap]
          intro r hr
          obtain ⟨n, hn⟩ := hI_rad.symm ▸ hr
          refine ⟨n, ?_⟩
          rw [hys_ofList, ← map_pow]
          exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_left
            (by rw [← map_pow]; exact Ideal.mem_map_of_mem _ hn))
        · rw [Ideal.span_singleton_le_iff_mem]
          exact Ideal.le_radical (hys_ofList ▸ Ideal.mem_map_of_mem _
            (Ideal.mem_sup_right (Ideal.subset_span rfl)))
      · simp only [ys, List.length_append, List.length_map, List.length_singleton, Nat.cast_add,
          Nat.cast_one]
        rw [hdim_S, hxs.length_eq_ringKrullDim]
    -- Show `Ideal.ofList ys` is tightly closed in `S`.
    refine isFRationalLocal_of_isCohenMacaulay_of_exists_isTightlyClosed ⟨ys, hys_sop, ?_⟩
    rw [Ideal.isTightlyClosed_iff]
    intro x hx
    obtain ⟨g, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl x
    have hg_tc : algebraMap R[X] S g ∈ (Ideal.ofList ys).tightClosure p := by
      have hmul := (Ideal.tightClosure (Ideal.ofList ys) p).mul_mem_left
        (algebraMap R[X] S s) hx
      rwa [IsLocalization.mk'_spec' S g ⟨s, hs⟩] at hmul
    -- Reduce `g` modulo the monic polynomial `f`: `g₀ := g %ₘ f` has degree `< r`.
    let g₀ : R[X] := g %ₘ f
    have hg_eq : g = g₀ + f * (g /ₘ f) := (Polynomial.modByMonic_add_div g f).symm
    have hg₀_tc : algebraMap R[X] S g₀ ∈ (Ideal.ofList ys).tightClosure p := by
      have hf_in : algebraMap R[X] S (f * (g /ₘ f)) ∈ (Ideal.ofList ys).tightClosure p := by
        refine Ideal.le_tightClosure _ _ ?_
        rw [hys_ofList]
        exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_right
          (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
      have hsub := (Ideal.tightClosure (Ideal.ofList ys) p).sub_mem hg_tc hf_in
      have hg₀_eq : g - f * (g /ₘ f) = g₀ := sub_eq_iff_eq_add.mpr hg_eq
      rw [← map_sub, hg₀_eq] at hsub
      exact hsub
    suffices hg₀_mem : g₀ ∈ I.map Polynomial.C by
      have hg_J : g ∈ J := by
        rw [hg_eq]
        exact Submodule.add_mem_sup hg₀_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
      have hgs_mem : algebraMap R[X] S g ∈ Ideal.ofList ys :=
        hys_ofList ▸ Ideal.mem_map_of_mem _ hg_J
      obtain ⟨v, hv⟩ := (IsLocalization.map_units S (⟨s, hs⟩ : Q.primeCompl)).exists_left_inv
      have hx_eq : IsLocalization.mk' S g ⟨s, hs⟩ = v * algebraMap R[X] S g := by
        rw [← IsLocalization.mk'_spec' S g ⟨s, hs⟩, ← mul_assoc, hv, one_mul]
      rw [hx_eq]
      exact (Ideal.ofList ys).mul_mem_left v hgs_mem
    by_cases hg₀_zero : g₀ = 0
    · rw [hg₀_zero]; exact Submodule.zero_mem _
    have hg₀_deg : g₀.natDegree < r := by
      have hlt : g₀.degree < f.degree := Polynomial.degree_modByMonic_lt g hf_monic
      rw [← hf_deg]
      exact Polynomial.natDegree_lt_natDegree hg₀_zero hlt
    rw [Ideal.mem_tightClosure_iff] at hg₀_tc
    obtain ⟨cS, hcS, e₀, hrelS⟩ := hg₀_tc
    have hcS0 : cS ≠ 0 := (Ring.mem_minimalPrimeCompl_iff_ne_zero (R := S)).mp hcS
    obtain ⟨c₀, ⟨t₀, ht₀⟩, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl cS
    have hc₀ : c₀ ≠ 0 := fun h ↦ hcS0 (by simp [h])
    -- For every `e ≥ max e₀ (c₀.natDegree + 1)`, show `c₀ * g₀ ^ (p ^ e) ∈ I^[p^e] R[X]`.
    refine mem_map_C_of_tight_closure_relation hI_tc hc₀ (max e₀ (c₀.natDegree + 1)) fun e he ↦ ?_
    set Ke : Ideal R := I.frobeniusBracketPow p e
    set Je : Ideal R[X] := Ke.map Polynomial.C ⊔ Ideal.span {f ^ (p ^ e)}
    have hKe_le_m : Ke ≤ maximalIdeal R :=
      ((Ideal.frobeniusBracketPow_le_pow I p e).trans
        (Ideal.pow_le_self (pow_ne_zero e (Fact.out : p.Prime).ne_zero))).trans hI_le_m
    have hS_mem := hrelS e (le_of_max_le_left he)
    have hmul_t : algebraMap R[X] S (c₀ * g₀ ^ (p ^ e)) ∈
        (Ideal.ofList ys).frobeniusBracketPow p e := by
      have h1 := ((Ideal.ofList ys).frobeniusBracketPow p e).mul_mem_left
        (algebraMap R[X] S t₀) hS_mem
      rw [← mul_assoc, IsLocalization.mk'_spec' S c₀ ⟨t₀, ht₀⟩, ← map_pow, ← map_mul] at h1
      exact h1
    have hfb_eq : (Ideal.ofList ys).frobeniusBracketPow p e = Je.map (algebraMap R[X] S) := by
      rw [frobeniusBracketPow_ofList]
      simp only [ys, Je, Ke, List.map_append, List.map_map, List.map_singleton,
        Ideal.ofList_append, Ideal.ofList_singleton, Ideal.map_sup, Ideal.map_span,
        Set.image_singleton, map_pow]
      congr 1
      rw [Ideal.map_map, show (algebraMap R[X] S).comp Polynomial.C = algebraMap R S from
        (IsScalarTower.algebraMap_eq R R[X] S).symm,
        map_frobeniusBracketPow (algebraMap R S), show I = Ideal.ofList xs from rfl,
        Ideal.map_ofList, frobeniusBracketPow_ofList, List.map_map]
    rw [hfb_eq, IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl S] at hmul_t
    obtain ⟨u, hu, huh⟩ := hmul_t
    -- Every `u ∉ Q` is a unit modulo `Je`, because `Q` is the unique maximal ideal above `Je`.
    have hcoprime : Je ⊔ Ideal.span {u} = ⊤ := by
      by_contra hne
      obtain ⟨M, hM_max, hle_M⟩ := Ideal.exists_le_maximal _ hne
      have hM_prime : M.IsPrime := hM_max.isPrime
      have hmC_M : (maximalIdeal R).map Polynomial.C ≤ M := by
        rw [Ideal.map_le_iff_le_comap]
        intro a ha
        obtain ⟨n, hn⟩ := hI_rad.symm ▸ ha
        have hpow : (Polynomial.C a) ^ (n * p ^ e) ∈ M := by
          rw [pow_mul, ← map_pow, ← map_pow]
          exact hle_M (Ideal.mem_sup_left (Ideal.mem_sup_left
            (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem (iterateFrobenius R p e) hn))))
        exact hM_prime.mem_of_pow_mem _ hpow
      have hf_M : f ∈ M := hM_prime.mem_of_pow_mem (p ^ e)
        (hle_M (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span rfl))))
      have hQ_le_M : Q ≤ M := by
        rw [hQ_eq_sup]
        exact sup_le hmC_M ((Ideal.span_singleton_le_iff_mem M).mpr hf_M)
      have hMQ : M = Q := (hQ_max.eq_of_le hM_max.ne_top hQ_le_M).symm
      exact hu (hMQ ▸ hle_M (Ideal.mem_sup_right (Ideal.subset_span rfl)))
    have hmem_Je : c₀ * g₀ ^ (p ^ e) ∈ Je := by
      have h1 : (1 : R[X]) ∈ Je ⊔ Ideal.span {u} := hcoprime ▸ Submodule.mem_top
      obtain ⟨w, hw, z, hz, hwz⟩ := Submodule.mem_sup.mp h1
      obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hz
      have hdecomp : c₀ * g₀ ^ (p ^ e) =
          w * (c₀ * g₀ ^ (p ^ e)) + v * (u * (c₀ * g₀ ^ (p ^ e))) := by
        calc c₀ * g₀ ^ (p ^ e)
            = (w + u * v) * (c₀ * g₀ ^ (p ^ e)) := by rw [hwz, one_mul]
          _ = w * (c₀ * g₀ ^ (p ^ e)) + v * (u * (c₀ * g₀ ^ (p ^ e))) := by ring
      rw [hdecomp]
      exact Je.add_mem (Je.mul_mem_right _ hw) (Je.mul_mem_left v huh)
    -- Degree comparison modulo `Ke`: `deg(c₀ * g₀^(p^e)) < r * p^e = deg(f^(p^e))`.
    obtain ⟨a_e, ha_e, b_span, hb_span, hdecomp⟩ := Submodule.mem_sup.mp hmem_Je
    obtain ⟨b_e, rfl⟩ := Ideal.mem_span_singleton.mp hb_span
    have hKe_ne_top : Ke ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hKe_le_m
    have : Nontrivial (R ⧸ Ke) := Ideal.Quotient.nontrivial_iff.mpr hKe_ne_top
    let qKe : R[X] →+* (R ⧸ Ke)[X] := Polynomial.mapRingHom (Ideal.Quotient.mk Ke)
    have hqKe_a : qKe a_e = 0 := by
      ext i
      simpa [qKe, Ideal.Quotient.eq_zero_iff_mem] using Ideal.mem_map_C_iff.mp ha_e i
    have hqKe_eq : qKe (c₀ * g₀ ^ (p ^ e)) = qKe (f ^ (p ^ e)) * qKe b_e := by
      rw [← hdecomp, map_add, hqKe_a, zero_add, map_mul]
    have hfpow_monic : (qKe (f ^ (p ^ e))).Monic := (hf_monic.pow (p ^ e)).map _
    have hfpow_deg : (qKe (f ^ (p ^ e))).natDegree = r * p ^ e := by
      dsimp only [qKe]
      rw [Polynomial.coe_mapRingHom, (hf_monic.pow (p ^ e)).natDegree_map,
        hf_monic.natDegree_pow, hf_deg, mul_comm]
    have hpe_gt : c₀.natDegree < p ^ e := by
      have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hpow : c₀.natDegree + 1 ≤ 2 ^ (c₀.natDegree + 1) :=
        Nat.le_of_lt Nat.lt_two_pow_self
      have hmono1 : 2 ^ (c₀.natDegree + 1) ≤ 2 ^ e :=
        Nat.pow_le_pow_right (by omega) (le_of_max_le_right he)
      have hmono2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left h2 e
      omega
    have hlhs_deg : (qKe (c₀ * g₀ ^ (p ^ e))).natDegree < r * p ^ e := by
      calc (qKe (c₀ * g₀ ^ (p ^ e))).natDegree
          ≤ (c₀ * g₀ ^ (p ^ e)).natDegree := Polynomial.natDegree_map_le
        _ ≤ c₀.natDegree + (g₀ ^ (p ^ e)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ c₀.natDegree + p ^ e * g₀.natDegree :=
              Nat.add_le_add_left Polynomial.natDegree_pow_le _
        _ ≤ c₀.natDegree + p ^ e * (r - 1) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
        _ < p ^ e + p ^ e * (r - 1) := by omega
        _ = r * p ^ e := by
              rw [mul_comm (p ^ e), add_comm, ← add_one_mul, Nat.sub_add_cancel hr_pos]
    have hbe_zero : qKe b_e = 0 := by
      by_contra hne
      have hdeg := hfpow_monic.natDegree_mul' hne
      rw [← hqKe_eq, hfpow_deg] at hdeg
      omega
    have hqKe_zero : qKe (c₀ * g₀ ^ (p ^ e)) = 0 := by
      rw [hqKe_eq, hbe_zero, mul_zero]
    rw [Ideal.mem_map_C_iff]
    intro i
    have hi : (qKe (c₀ * g₀ ^ (p ^ e))).coeff i = 0 := by
      rw [hqKe_zero, Polynomial.coeff_zero]
    rw [show qKe = Polynomial.mapRingHom (Ideal.Quotient.mk Ke) from rfl,
      Polynomial.coe_mapRingHom, Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] at hi
    exact hi

/-- **1-variable polynomial ascent** (arbitrary base ring `A`): if `Q` is a prime of `A[X]` lying
over `p = Q.comap C` and `A_p` is $F$-rational and Cohen–Macaulay, then `A[X]_Q` is $F$-rational
and Cohen–Macaulay. -/
private theorem isFRationalLocal_and_isCohenMacaulay_localization_polynomial
    {A : Type u} [CommRing A] (Q : Ideal A[X]) [Q.IsPrime]
    {char_p : ℕ} [Fact char_p.Prime]
    [CharP (Localization.AtPrime (Q.comap Polynomial.C)) char_p]
    [CharP (Localization.AtPrime Q) char_p]
    (hFR : IsFRationalLocal (Localization.AtPrime (Q.comap Polynomial.C)) char_p)
    (hCM : Module.IsCohenMacaulay (Localization.AtPrime (Q.comap Polynomial.C))
      (Localization.AtPrime (Q.comap Polynomial.C))) :
    IsFRationalLocal (Localization.AtPrime Q) char_p ∧
      Module.IsCohenMacaulay (Localization.AtPrime Q) (Localization.AtPrime Q) := by
  let p : Ideal A := Q.comap Polynomial.C
  let R := Localization.AtPrime p
  let M : Submonoid A[X] := Algebra.algebraMapSubmonoid A[X] p.primeCompl
  let C := R ⊗[A] A[X]
  let _ : Algebra A[X] C := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization M C := IsLocalization.tensorRight (S := A[X]) R p.primeCompl
  have hd : Disjoint (M : Set A[X]) (Q : Set A[X]) :=
    (Ideal.disjoint_map_primeCompl_iff_comap_le (f := Polynomial.C) (p := p) (I := Q)).mpr
      le_rfl |>.symm
  obtain ⟨P_C, _, hP_C, ⟨e_C⟩⟩ := IsLocalization.exists_ringEquiv_localization_atPrime M C Q hd
  -- Identify `C = R ⊗[A] A[X]` with `R[X]` via `polyEquivTensor' A R`.
  let ePoly : R[X] ≃ₐ[R] C := polyEquivTensor' A R
  let P_R : Ideal R[X] := P_C.comap ePoly.toRingHom
  have hP_R_prime : P_R.IsPrime := Ideal.IsPrime.comap ePoly.toRingHom
  let e_loc : Localization.AtPrime Q ≃+* Localization.AtPrime P_R :=
    e_C.trans (Localization.localRingEquiv P_R P_C ePoly.toRingEquiv rfl).symm
  -- Check that `P_R` lies over `maximalIdeal R`.
  have hP_R_under : P_R.comap Polynomial.C = maximalIdeal R := by
    ext r
    obtain ⟨a, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl r
    have hsu : IsUnit (algebraMap A R s) := IsLocalization.map_units R ⟨s, hs⟩
    have hmem_iff : IsLocalization.mk' R a ⟨s, hs⟩ ∈ P_R.comap Polynomial.C ↔
        algebraMap A R a ∈ P_R.comap Polynomial.C := by
      rw [← Ideal.unit_mul_mem_iff_mem (P_R.comap Polynomial.C) hsu,
        IsLocalization.mk'_spec' R a ⟨s, hs⟩]
    have hmax_iff : IsLocalization.mk' R a ⟨s, hs⟩ ∈ maximalIdeal R ↔
        algebraMap A R a ∈ maximalIdeal R := by
      rw [← Ideal.unit_mul_mem_iff_mem (maximalIdeal R) hsu,
        IsLocalization.mk'_spec' R a ⟨s, hs⟩]
    rw [hmem_iff, hmax_iff]
    have h1 : algebraMap A R a ∈ P_R.comap Polynomial.C ↔ Polynomial.C a ∈ Q := by
      change ePoly (Polynomial.C (algebraMap A R a)) ∈ P_C ↔ Polynomial.C a ∈ Q
      have he : ePoly (Polynomial.C (algebraMap A R a)) = algebraMap A[X] C (Polynomial.C a) := by
        change polyEquivTensor A R (Polynomial.C (algebraMap A R a)) =
          1 ⊗ₜ[A] Polynomial.C a
        rw [polyEquivTensor_apply, Polynomial.eval₂_C]
        change (algebraMap A R a) ⊗ₜ[A] (1 : A[X]) = 1 ⊗ₜ[A] Polynomial.C a
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        rfl
      rw [he]
      change Polynomial.C a ∈ P_C.under A[X] ↔ Polynomial.C a ∈ Q
      rw [hP_C]
    have h2 : algebraMap A R a ∈ maximalIdeal R ↔ a ∈ p := by
      change a ∈ (maximalIdeal R).under A ↔ a ∈ p
      rw [Localization.AtPrime.under_maximalIdeal]
    exact h1.trans h2.symm
  have : CharP (Localization.AtPrime P_R) char_p :=
    charP_of_injective_ringHom (f := e_loc.toRingHom) e_loc.injective char_p
  have hres := isFRationalLocal_and_isCohenMacaulay_localization_polynomial_of_liesOver
    hFR hCM P_R hP_R_under
  have : IsNoetherianRing (Localization.AtPrime P_R) := hres.1.isNoetherianRing
  have : IsNoetherianRing (Localization.AtPrime Q) := isNoetherianRing_of_ringEquiv _ e_loc.symm
  exact ⟨(isFRationalLocal_iff_of_ringEquiv e_loc).mpr hres.1,
    e_loc.isCohenMacaulay_self_iff.mpr hres.2⟩

/-- **Multivariate polynomial ascent**: for any `n : ℕ` and prime `Q` of `MvPolynomial (Fin n) A`
lying over `p = Q.comap MvPolynomial.C`, if `A_p` is $F$-rational and Cohen–Macaulay, then
`(MvPolynomial (Fin n) A)_Q` is $F$-rational and Cohen–Macaulay. -/
public theorem isFRationalLocal_and_isCohenMacaulay_localization_mvPolynomial :
    ∀ (n : ℕ) {A : Type u} [CommRing A] (Q : Ideal (MvPolynomial (Fin n) A)) [Q.IsPrime]
      {char_p : ℕ} [Fact char_p.Prime]
      [CharP (Localization.AtPrime (Q.comap MvPolynomial.C)) char_p]
      [CharP (Localization.AtPrime Q) char_p],
      IsFRationalLocal (Localization.AtPrime (Q.comap MvPolynomial.C)) char_p →
      Module.IsCohenMacaulay (Localization.AtPrime (Q.comap MvPolynomial.C))
        (Localization.AtPrime (Q.comap MvPolynomial.C)) →
      IsFRationalLocal (Localization.AtPrime Q) char_p ∧
        Module.IsCohenMacaulay (Localization.AtPrime Q) (Localization.AtPrime Q)
  | 0, A, _, Q, hQp, char_p, _, _, _, hFR, hCM => by
      let e0 : MvPolynomial (Fin 0) A ≃+* A := (MvPolynomial.isEmptyRingEquiv A (Fin 0))
      have he0_symm : e0.symm.toRingHom = MvPolynomial.C :=
        RingHom.ext fun a ↦ (e0.injective (by simp [e0])).symm
      let eLoc : Localization.AtPrime Q ≃+* Localization.AtPrime (Q.comap MvPolynomial.C) :=
        Localization.localRingEquiv Q (Q.comap MvPolynomial.C) e0 (by
          ext x
          rw [Ideal.mem_comap, Ideal.mem_comap]
          have : MvPolynomial.C (e0 x) = x := by rw [← he0_symm]; simp
          rw [this])
      have : IsNoetherianRing (Localization.AtPrime (Q.comap MvPolynomial.C)) :=
        hFR.isNoetherianRing
      have : IsNoetherianRing (Localization.AtPrime Q) :=
        isNoetherianRing_of_ringEquiv _ eLoc.symm
      exact ⟨(isFRationalLocal_iff_of_ringEquiv eLoc).mpr hFR,
        eLoc.isCohenMacaulay_self_iff.mpr hCM⟩
  | n + 1, A, _, Q, hQp, char_p, _, hchar_p, hchar_Q, hFR, hCM => by
      let eSucc : MvPolynomial (Fin (n + 1)) A ≃+* Polynomial (MvPolynomial (Fin n) A) :=
        (MvPolynomial.finSuccEquiv A n).toRingEquiv
      let Q1 : Ideal (Polynomial (MvPolynomial (Fin n) A)) := Q.comap eSucc.symm.toRingHom
      have hQ1_prime : Q1.IsPrime := Ideal.IsPrime.comap eSucc.symm.toRingHom
      let Q0 : Ideal (MvPolynomial (Fin n) A) := Q1.comap Polynomial.C
      have hQ0_prime : Q0.IsPrime := Ideal.IsPrime.comap Polynomial.C
      have hcomp_C : (eSucc.symm.toRingHom.comp Polynomial.C).comp MvPolynomial.C =
          MvPolynomial.C := RingHom.ext fun a ↦ by
        change (MvPolynomial.finSuccEquiv A n).symm (Polynomial.C (MvPolynomial.C a)) =
          MvPolynomial.C a
        apply (MvPolynomial.finSuccEquiv A n).injective
        simp [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]
      have hQ0_under : Q0.comap MvPolynomial.C = Q.comap MvPolynomial.C := by
        dsimp only [Q0, Q1]
        rw [Ideal.comap_comap, Ideal.comap_comap, ← RingHom.comp_assoc, hcomp_C]
      let eLocQ : Localization.AtPrime Q ≃+* Localization.AtPrime Q1 :=
        Localization.localRingEquiv Q Q1 eSucc (by
          ext x; simp [Q1])
      have : CharP (Localization.AtPrime Q1) char_p :=
        charP_of_injective_ringHom (f := eLocQ.toRingHom) eLocQ.injective char_p
      have hQ0_char : CharP (Localization.AtPrime Q0) char_p := by
        have hunit_p : ∀ s : (Q.comap MvPolynomial.C).primeCompl,
            IsUnit (((algebraMap (MvPolynomial (Fin n) A)
              (Localization.AtPrime Q0)).comp MvPolynomial.C) s) :=
          fun ⟨t, ht⟩ ↦ IsLocalization.map_units (Localization.AtPrime Q0)
            (⟨MvPolynomial.C t, fun h ↦ ht (hQ0_under ▸ (h : t ∈ Q0.comap MvPolynomial.C))⟩ :
              Q0.primeCompl)
        let ψ : Localization.AtPrime (Q.comap MvPolynomial.C) →+* Localization.AtPrime Q0 :=
          IsLocalization.lift hunit_p
        have hchar_0 : (char_p : Localization.AtPrime Q0) = 0 := by
          simpa only [map_natCast, map_zero] using
            congrArg ψ (CharP.cast_eq_zero (Localization.AtPrime (Q.comap MvPolynomial.C)) char_p)
        exact (CharP.charP_iff_prime_eq_zero (Fact.out : char_p.Prime)).mpr hchar_0
      have hQ0_res : IsFRationalLocal (Localization.AtPrime Q0) char_p ∧
          Module.IsCohenMacaulay (Localization.AtPrime Q0) (Localization.AtPrime Q0) := by
        let eBase : Localization.AtPrime (Q0.comap MvPolynomial.C) ≃+*
            Localization.AtPrime (Q.comap MvPolynomial.C) :=
          Localization.localRingEquiv _ _ (RingEquiv.refl A) (by ext x; simp [hQ0_under])
        have : CharP (Localization.AtPrime (Q0.comap MvPolynomial.C)) char_p :=
          charP_of_injective_ringHom (f := eBase.symm.toRingHom) eBase.symm.injective char_p
        have hFR_base : IsFRationalLocal (Localization.AtPrime (Q0.comap MvPolynomial.C)) char_p :=
          (isFRationalLocal_iff_of_ringEquiv eBase).mpr hFR
        have : IsNoetherianRing (Localization.AtPrime (Q.comap MvPolynomial.C)) :=
          hFR.isNoetherianRing
        have : IsNoetherianRing (Localization.AtPrime (Q0.comap MvPolynomial.C)) :=
          hFR_base.isNoetherianRing
        exact isFRationalLocal_and_isCohenMacaulay_localization_mvPolynomial n Q0
          hFR_base (eBase.isCohenMacaulay_self_iff.mpr hCM)
      have hQ1_res := isFRationalLocal_and_isCohenMacaulay_localization_polynomial
        Q1 hQ0_res.1 hQ0_res.2
      have : IsNoetherianRing (Localization.AtPrime Q1) := hQ1_res.1.isNoetherianRing
      have : IsNoetherianRing (Localization.AtPrime Q) :=
        isNoetherianRing_of_ringEquiv _ eLocQ.symm
      exact ⟨(isFRationalLocal_iff_of_ringEquiv eLocQ).mpr hQ1_res.1,
        eLocQ.isCohenMacaulay_self_iff.mpr hQ1_res.2⟩

end PolynomialAscent

/-! ### 2. Étale ascent for $F$-rational Cohen–Macaulay local rings -/

section EtaleAscent

/-- Bijectivity of `Algebra.iterRelFrobenius R p e S` when `C` is étale over `R` and `S` is a
localization of `C` at a submonoid `M`. -/
private theorem bijective_iterRelFrobenius_of_etale_localization
    (R C S : Type u) [CommRing R] [CommRing C] [CommRing S]
    [Algebra R C] [Algebra C S] [Algebra R S] [IsScalarTower R C S]
    [Algebra.Etale R C] (M : Submonoid C) [IsLocalization M S]
    (p e : ℕ) [Fact p.Prime] [CharP R p] :
    Function.Bijective (Algebra.iterRelFrobenius R p e S) := by
  have : ExpChar R p := ExpChar.prime Fact.out
  let eC : Algebra.FrobeniusTwist R p e C ≃ₐ[R] C :=
    Algebra.Etale.iterRelFrobeniusEquiv R p e C
  let φC : C →ₐ[R] Algebra.FrobeniusTwist R p e S :=
    (Algebra.FrobeniusTwist.map R p e (IsScalarTower.toAlgHom R C S)).comp eC.symm.toAlgHom
  have hφC_pow : ∀ c : C, φC (c ^ (p ^ e)) =
      Algebra.FrobeniusTwist.tmul R p e 1 (algebraMap C S c) := fun c ↦ by
    dsimp only [φC]
    rw [AlgHom.comp_apply]
    change Algebra.FrobeniusTwist.map R p e (IsScalarTower.toAlgHom R C S)
      (eC.symm (c ^ p ^ e)) = _
    rw [Algebra.Etale.iterRelFrobeniusEquiv_symm_apply_pow, Algebra.FrobeniusTwist.map_tmul]
    rfl
  have hm_unit : ∀ m : M, IsUnit (φC m) := fun m ↦ by
    have hpow_unit : IsUnit (φC m ^ (p ^ e)) := by
      rw [← map_pow, hφC_pow]
      obtain ⟨u, hu⟩ := (IsLocalization.map_units S m).exists_right_inv
      refine isUnit_iff_exists_inv.mpr ⟨Algebra.FrobeniusTwist.tmul R p e 1 u, ?_⟩
      rw [Algebra.FrobeniusTwist.tmul_mul_tmul, one_mul, hu]
      rfl
    exact (isUnit_pow_iff (pow_ne_zero e (Fact.out : p.Prime).ne_zero)).mp hpow_unit
  let θ_ring : S →+* Algebra.FrobeniusTwist R p e S := IsLocalization.lift hm_unit
  let θ : S →ₐ[R] Algebra.FrobeniusTwist R p e S :=
    { θ_ring with
      commutes' := fun r ↦ by
        change IsLocalization.lift hm_unit (algebraMap R S r) = algebraMap R _ r
        rw [IsScalarTower.algebraMap_apply R C S, IsLocalization.lift_eq]
        exact φC.commutes r }
  have hright : (Algebra.iterRelFrobenius R p e S).comp θ = AlgHom.id R S := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext M
    ext c
    change Algebra.iterRelFrobenius R p e S (θ (algebraMap C S c)) = algebraMap C S c
    have hθc : θ (algebraMap C S c) = φC c := IsLocalization.lift_eq hm_unit c
    rw [hθc]
    dsimp only [φC]
    rw [AlgHom.comp_apply]
    change ((Algebra.iterRelFrobenius R p e S).comp
      (Algebra.FrobeniusTwist.map R p e (IsScalarTower.toAlgHom R C S))) (eC.symm c) = _
    rw [Algebra.iterRelFrobenius_comp_map]
    change algebraMap C S (eC (eC.symm c)) = algebraMap C S c
    rw [AlgEquiv.apply_symm_apply]
  have hleft : θ.comp (Algebra.iterRelFrobenius R p e S) =
      AlgHom.id R (Algebra.FrobeniusTwist R p e S) := by
    refine Algebra.FrobeniusTwist.algHom_ext fun s ↦ ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, Algebra.iterRelFrobenius_tmul, one_smul]
    obtain ⟨⟨a, m⟩, ham⟩ := IsLocalization.surj M s
    dsimp only at ham
    have hu : IsUnit (Algebra.FrobeniusTwist.tmul R p e (1 : R) (algebraMap C S m)) := by
      rw [← hφC_pow, map_pow]
      exact (hm_unit m).pow (p ^ e)
    apply hu.mul_left_inj.mp
    rw [Algebra.FrobeniusTwist.tmul_mul_tmul, one_mul, ham, ← hφC_pow, ← hφC_pow]
    have hθm : θ ((algebraMap C S m) ^ (p ^ e)) = φC ((m : C) ^ (p ^ e)) := by
      rw [map_pow, map_pow]
      exact congrArg (· ^ (p ^ e)) (IsLocalization.lift_eq hm_unit m)
    rw [← hθm, ← map_mul, ← mul_pow, ham, ← map_pow,
      show θ (algebraMap C S (a ^ (p ^ e))) = φC (a ^ (p ^ e)) from
        IsLocalization.lift_eq hm_unit (a ^ (p ^ e))]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨θ, fun z ↦ DFunLike.congr_fun hleft z, fun s ↦ DFunLike.congr_fun hright s⟩

/-- Multiplier descent along a localized étale extension over an integrally closed local domain:
every nonzero element `cS ∈ S` divides `algebraMap R S r` for some nonzero `r ∈ R`. -/
private lemma exists_nonzero_dvd_of_etale_localization
    {R C : Type u} [CommRing R] [IsDomain R] [CommRing C] [Algebra R C] [Algebra.Etale R C]
    (P : Ideal C) [P.IsPrime] [IsDomain (Localization.AtPrime P)]
    [FaithfulSMul R (Localization.AtPrime P)]
    {cS : Localization.AtPrime P} (hcS : cS ≠ 0) :
    ∃ r : R, r ≠ 0 ∧ ∃ w : Localization.AtPrime P,
      algebraMap R (Localization.AtPrime P) r = w * cS := by
  let S := Localization.AtPrime P
  let K := FractionRing R
  let L := FractionRing S
  have hinj_RS : Function.Injective (algebraMap R S) := FaithfulSMul.algebraMap_injective R S
  have hinj_SL : Function.Injective (algebraMap S L) := IsFractionRing.injective S L
  have hinj_RL : Function.Injective ((algebraMap S L).comp (algebraMap R S)) :=
    hinj_SL.comp hinj_RS
  let φKL : K →+* L := IsFractionRing.lift hinj_RL
  let _ : Algebra K L := φKL.toAlgebra
  have hST_RKL : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap S L (algebraMap R S r) = φKL (algebraMap R K r)
    exact (IsFractionRing.lift_algebraMap hinj_RL r).symm
  let g : K ⊗[R] C →ₐ[K] L :=
    Algebra.TensorProduct.lift (Algebra.ofId K L)
      ((IsScalarTower.toAlgHom R S L).comp (IsScalarTower.toAlgHom R C S))
      (fun _ _ ↦ Commute.all _ _)
  have : Algebra.QuasiFinite K (K ⊗[R] C) := inferInstance
  have : Module.Finite K (K ⊗[R] C) := Module.Finite.of_quasiFinite
  let A_L : Subalgebra K L := g.range
  have : Module.Finite K A_L :=
    Module.Finite.of_surjective g.rangeRestrict.toLinearMap g.rangeRestrict_surjective
  have : Algebra.IsIntegral K A_L := Algebra.IsIntegral.of_finite K A_L
  have hA_field : IsField A_L :=
    Algebra.IsIntegral.isField_iff_isField (R := K) (S := A_L)
      (algebraMap K A_L).injective |>.mp (Field.toIsField K)
  obtain ⟨b, ⟨t, ht⟩, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl cS
  have hbS_ne : algebraMap C S b ≠ 0 := by
    intro h0
    apply hcS
    have hmul : algebraMap C S t * IsLocalization.mk' S b ⟨t, ht⟩ = 0 := by
      rw [IsLocalization.mk'_spec' S b ⟨t, ht⟩, h0]
    exact (mul_eq_zero.mp hmul).resolve_left
      ((IsLocalization.map_units S (⟨t, ht⟩ : P.primeCompl)).ne_zero)
  have hgb_ne : (⟨g (1 ⊗ₜ[R] b), ⟨1 ⊗ₜ[R] b, rfl⟩⟩ : A_L) ≠ 0 := by
    intro h0
    have hval : g (1 ⊗ₜ[R] b) = 0 := congrArg Subtype.val h0
    have hval' : algebraMap S L (algebraMap C S b) = 0 := by
      simpa [g] using hval
    exact hbS_ne ((map_eq_zero_iff (algebraMap S L) hinj_SL).mp hval')
  obtain ⟨⟨yL, ⟨y, hy⟩⟩, hyinv⟩ := hA_field.mul_inv_cancel hgb_ne
  have hgy : g y * g (1 ⊗ₜ[R] b) = 1 := by
    have h1 := congrArg Subtype.val hyinv
    change g (1 ⊗ₜ[R] b) * yL = 1 at h1
    rw [← hy, mul_comm] at h1
    exact h1
  -- Clear the denominators of `y ∈ K ⊗[R] C` by a nonzero `r ∈ R`.
  have hclear : ∀ z : K ⊗[R] C,
      ∃ (r : R) (c' : C), r ≠ 0 ∧ (algebraMap R K r) • z = 1 ⊗ₜ[R] c' := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul k c =>
      obtain ⟨a, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors R) k
      have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
      refine ⟨s, a • c, hs0, ?_⟩
      rw [TensorProduct.smul_tmul', smul_eq_mul,
        IsLocalization.mk'_spec' K a ⟨s, hs⟩, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨r₁, c₁, hr₁, hz₁⟩ := ih₁
      obtain ⟨r₂, c₂, hr₂, hz₂⟩ := ih₂
      refine ⟨r₁ * r₂, r₂ • c₁ + r₁ • c₂, mul_ne_zero hr₁ hr₂, ?_⟩
      rw [map_mul, smul_add, mul_comm (algebraMap R K r₁), mul_smul, hz₁,
        mul_comm (algebraMap R K r₂), mul_smul, hz₂, TensorProduct.tmul_add]
      congr 1 <;> rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul', smul_eq_mul,
        mul_one, TensorProduct.smul_tmul]
  obtain ⟨r, c', hr0, hry⟩ := hclear y
  have hmul_L : algebraMap S L (algebraMap R S r) =
      algebraMap S L (algebraMap C S (c' * b)) := by
    calc algebraMap S L (algebraMap R S r)
        = algebraMap K L (algebraMap R K r) * 1 := by
            rw [mul_one, ← IsScalarTower.algebraMap_apply R K L,
              IsScalarTower.algebraMap_apply R S L]
      _ = algebraMap K L (algebraMap R K r) * (g y * g (1 ⊗ₜ[R] b)) := by rw [hgy]
      _ = g ((algebraMap R K r) • y) * g (1 ⊗ₜ[R] b) := by
            rw [map_smul, Algebra.smul_def, mul_assoc]
      _ = g (1 ⊗ₜ[R] c') * g (1 ⊗ₜ[R] b) := by rw [hry]
      _ = algebraMap S L (algebraMap C S (c' * b)) := by
            rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
            simp [g]
  have hmul_S : algebraMap R S r = algebraMap C S c' * algebraMap C S b := by
    apply hinj_SL
    simpa [map_mul] using hmul_L
  refine ⟨r, hr0, algebraMap C S c' * algebraMap C S t, ?_⟩
  rw [hmul_S, mul_assoc, IsLocalization.mk'_spec' S b ⟨t, ht⟩]

/-- Core step of étale ascent: over a local $F$-rational CM ring `R` and étale `R`-algebra `C`
with prime `P` over `𝔪_R`, `C_P` is $F$-rational. -/
private theorem isFRationalLocal_localization_etale_of_local
    {R C : Type u} [CommRing R] [IsLocalRing R] [CommRing C] [Algebra R C] [Algebra.Etale R C]
    (P : Ideal C) [P.IsPrime] (hP_under : P.under R = maximalIdeal R)
    {p : ℕ} [Fact p.Prime] [CharP R p] [CharP (Localization.AtPrime P) p]
    (hR : IsFRationalLocal R p) (hCM_R : Module.IsCohenMacaulay R R) :
    IsFRationalLocal (Localization.AtPrime P) p := by
  have : IsNoetherianRing R := hR.isNoetherianRing
  have : IsDomain R := hR.isDomain
  have : IsIntegrallyClosed R := hR.isIntegrallyClosed
  have : ExpChar R p := ExpChar.prime Fact.out
  have : TauCeti.Ring.IsCohenMacaulay R :=
    TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr hCM_R
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing R C
  let S := Localization.AtPrime P
  have : IsDomain S :=
    TauCeti.Algebra.Etale.isDomain_localization_atPrime_of_isIntegrallyClosed R P
  have : TauCeti.Ring.IsCohenMacaulay C := TauCeti.Ring.IsCohenMacaulay.of_smooth (R := R) (S := C)
  have hCM_S : Module.IsCohenMacaulay S S :=
    TauCeti.Ring.IsCohenMacaulay.isCohenMacaulay_localization P
  have : TauCeti.Ring.IsCohenMacaulay S :=
    TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr hCM_S
  have hflat_RS : Module.Flat R S := Module.Flat.trans R C S
  have hloc_RS : IsLocalHom (algebraMap R S) := by
    have hcomap : (maximalIdeal S).comap (algebraMap R S) = maximalIdeal R := by
      change (maximalIdeal S).comap ((algebraMap C S).comp (algebraMap R C)) = maximalIdeal R
      rw [← Ideal.comap_comap]
      change ((maximalIdeal S).under C).under R = maximalIdeal R
      rw [Localization.AtPrime.under_maximalIdeal]
      exact hP_under
    exact ⟨fun a ha ↦ IsLocalRing.notMem_maximalIdeal.mp fun ham ↦
      IsLocalRing.notMem_maximalIdeal.mpr ha
        (Ideal.mem_comap.mp (hcomap.symm ▸ ham : a ∈ (maximalIdeal S).comap (algebraMap R S)))⟩
  have : Module.FaithfullyFlat R S := .of_flat_of_isLocalHom
  have hP_lo : P.LiesOver (maximalIdeal R) := ⟨hP_under.symm⟩
  -- The closed fiber `S ⧸ 𝔪_R S` is 0-dimensional, so `dim S = dim R` and `√(𝔪_R S) = 𝔪_S`.
  have : Algebra.QuasiFiniteAt R P := inferInstance
  have hfib_zero : Ring.KrullDimLE 0 (S ⧸ (maximalIdeal R).map (algebraMap R S)) := inferInstance
  have hmap_m_ne : (maximalIdeal R).map (algebraMap R S) ≠ ⊤ :=
    (IsLocalRing.map_maximalIdeal_lt_top (algebraMap R S)).ne
  have : Nontrivial (S ⧸ (maximalIdeal R).map (algebraMap R S)) :=
    Ideal.Quotient.nontrivial_iff.mpr hmap_m_ne
  let _ : IsLocalRing (S ⧸ (maximalIdeal R).map (algebraMap R S)) :=
    .of_surjective' _ Ideal.Quotient.mk_surjective
  have hdim_fib : ringKrullDim (S ⧸ (maximalIdeal R).map (algebraMap R S)) = 0 :=
    ringKrullDimZero_iff_ringKrullDim_eq_zero.mp hfib_zero
  have hdim_S : ringKrullDim S = ringKrullDim R := by
    rw [TauCeti.ringKrullDim_eq_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal R (S := S),
      hdim_fib, add_zero]
  have hrad_m : ((maximalIdeal R).map (algebraMap R S)).radical = maximalIdeal S := by
    refine le_antisymm ?_ ?_
    · rw [← (maximalIdeal.isMaximal S).isPrime.radical]
      exact Ideal.radical_mono (IsLocalRing.map_maximalIdeal_le (algebraMap R S))
    · intro x hx
      have hbar : Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R S)) x ∈
          maximalIdeal (S ⧸ (maximalIdeal R).map (algebraMap R S)) := by
        rw [← IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
        exact Ideal.mem_map_of_mem _ hx
      rw [← Ring.KrullDimLE.nilradical_eq_maximalIdeal
        (R := S ⧸ (maximalIdeal R).map (algebraMap R S))] at hbar
      obtain ⟨n, hn⟩ := hbar
      exact ⟨n, Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hn)⟩
  -- Pick a parameter ideal `I = Ideal.ofList xs` of `R`; its extension `IS` is a parameter ideal.
  obtain ⟨xs, hxs⟩ := IsLocalRing.exists_isListSystemOfParameters R
  let I : Ideal R := Ideal.ofList xs
  have hI_tc : I.IsTightlyClosed p := hR.isTightlyClosed_of_isListSystemOfParameters hxs
  have hI_rad : I.radical = maximalIdeal R := hxs.radical_ofList_eq_maximalIdeal
  let ys : List S := xs.map (algebraMap R S)
  have hys_ofList : Ideal.ofList ys = I.map (algebraMap R S) := (Ideal.map_ofList _ xs).symm
  have hys_sop : IsListSystemOfParameters S ys := by
    rw [isListSystemOfParameters_iff_ofList]
    refine ⟨inferInstance, le_antisymm ?_ ?_, ?_⟩
    · rw [← (maximalIdeal.isMaximal S).isPrime.radical]
      refine Ideal.radical_mono ?_
      rw [hys_ofList]
      exact (Ideal.map_mono hxs.isSubsystemOfParameters.ofList_le_maximalIdeal).trans
        (IsLocalRing.map_maximalIdeal_le (algebraMap R S))
    · rw [← hrad_m, Ideal.radical_le_radical_iff, Ideal.map_le_iff_le_comap]
      intro r hr
      obtain ⟨n, hn⟩ := hI_rad.symm ▸ hr
      exact ⟨n, by rw [hys_ofList, ← map_pow]; exact Ideal.mem_map_of_mem _ hn⟩
    · rw [List.length_map, hdim_S]
      exact hxs.length_eq_ringKrullDim
  -- Show `I.map (algebraMap R S)` is tightly closed in `S`.
  refine isFRationalLocal_of_isCohenMacaulay_of_exists_isTightlyClosed ⟨ys, hys_sop, ?_⟩
  rw [hys_ofList, Ideal.isTightlyClosed_iff]
  intro z hz
  obtain ⟨cS, hcS, e₀, hrelS⟩ := hz
  have hcS0 : cS ≠ 0 := (Ring.mem_minimalPrimeCompl_iff_ne_zero (R := S)).mp hcS
  obtain ⟨r, hr0, w, hrw⟩ := exists_nonzero_dvd_of_etale_localization (R := R) P hcS0
  have hrel_r : ∀ e ≥ e₀,
      algebraMap R S r * z ^ (p ^ e) ∈ (I.frobeniusBracketPow p e).map (algebraMap R S) := by
    intro e he
    rw [hrw, mul_assoc, map_frobeniusBracketPow (algebraMap R S)]
    exact Ideal.mul_mem_left _ w (hrelS e he)
  -- For each `e`, define `K e := { a ∈ R | r * a ^ (p ^ e) ∈ I^[p^e] }` and show `z ∈ (K e) S`.
  let K : ℕ → Ideal R := fun e ↦
    Ideal.comap (iterateFrobenius R p e) ((I.frobeniusBracketPow p e).colon {r})
  have hmem_K : ∀ e a, a ∈ K e ↔ r * a ^ (p ^ e) ∈ I.frobeniusBracketPow p e := fun e a ↦ by
    simp only [K, Ideal.mem_comap, Submodule.mem_colon_singleton, iterateFrobenius_def,
      smul_eq_mul, mul_comm]
  have hI_le_K : ∀ e, I ≤ K e := fun e a ha ↦ by
    rw [hmem_K]
    exact Ideal.mul_mem_left _ r (Ideal.mem_map_of_mem (iterateFrobenius R p e) ha)
  have hz_mem_KS : ∀ e ≥ e₀, z ∈ (K e).map (algebraMap R S) := fun e he ↦ by
    let Re := Algebra.FrobeniusRing R p e
    let Ie := I.frobeniusBracketPow p e
    let Ke' : Ideal Re := (K e).comap (Algebra.ofFrobeniusRing R p e).toRingHom
    -- Define the `Re`-linear map `f_e : Re →ₗ[Re] R ⧸ Ie` sending `x ↦ r * x^{p^e} mod Ie`.
    let fe : Re →ₗ[Re] R ⧸ Ie :=
      { toFun := fun x ↦ Ideal.Quotient.mk Ie (r * (Algebra.ofFrobeniusRing R p e x) ^ (p ^ e))
        map_add' := fun x y ↦ by
          change Ideal.Quotient.mk Ie (r * (Algebra.ofFrobeniusRing R p e x +
            Algebra.ofFrobeniusRing R p e y) ^ (p ^ e)) = _
          rw [add_pow_expChar_pow, mul_add, map_add]
        map_smul' := fun b x ↦ by
          change Ideal.Quotient.mk Ie (r * (Algebra.ofFrobeniusRing R p e b *
            Algebra.ofFrobeniusRing R p e x) ^ (p ^ e)) =
            b • Ideal.Quotient.mk Ie (r * (Algebra.ofFrobeniusRing R p e x) ^ (p ^ e))
          rw [mul_pow]
          have hsmul : b • Ideal.Quotient.mk Ie (r * (Algebra.ofFrobeniusRing R p e x) ^ (p ^ e)) =
              Ideal.Quotient.mk Ie ((Algebra.ofFrobeniusRing R p e b) ^ (p ^ e) *
                (r * (Algebra.ofFrobeniusRing R p e x) ^ (p ^ e))) := rfl
          rw [hsmul]
          congr 1
          ring }
    have hker_fe : LinearMap.ker fe = Ke' := by
      ext x
      rw [LinearMap.mem_ker, Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        hmem_K]
      exact Ideal.Quotient.eq_zero_iff_mem
    let ψe : (Re ⧸ Ke') →ₗ[Re] (R ⧸ Ie) := Ke'.liftQ fe hker_fe.ge
    have hψe_inj : Function.Injective ψe := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot' _ _ hker_fe.symm]
    -- `S` is flat over `Re` (since `Re ≃+* R` and `S` is flat over `R`).
    have hflat_ReS : Module.Flat Re S :=
      RingHom.flat_algebraMap_iff.mp (by
        have hcomp : algebraMap Re S =
            (algebraMap R S).comp (Algebra.ofFrobeniusRing R p e).toRingHom := rfl
        rw [hcomp]
        exact RingHom.Flat.comp
          (RingHom.Flat.of_bijective (Algebra.ofFrobeniusRing R p e).bijective)
          (RingHom.flat_algebraMap_iff.mpr hflat_RS))
    have hrTensor_inj : Function.Injective (LinearMap.rTensor S ψe) :=
      Module.Flat.rTensor_preserves_injective_linearMap ψe hψe_inj
    -- Bijective iterated relative Frobenius `eS : FrobeniusTwist R p e S ≃ₐ[R] S`.
    let eS : Algebra.FrobeniusTwist R p e S ≃ₐ[R] S :=
      AlgEquiv.ofBijective (Algebra.iterRelFrobenius R p e S)
        (bijective_iterRelFrobenius_of_etale_localization R C S P.primeCompl p e)
    let πe : Algebra.FrobeniusTwist R p e S →+ ((R ⧸ Ie) ⊗[Re] S) :=
      Algebra.FrobeniusTwist.liftAddHom p e
        (AddMonoidHom.mk' (fun a : R ↦ AddMonoidHom.mk'
          (fun s : S ↦ (Ideal.Quotient.mk Ie a) ⊗ₜ[Re] s)
          (fun s₁ s₂ ↦ TensorProduct.tmul_add _ _ _))
          (fun a₁ a₂ ↦ by ext s; simp [TensorProduct.add_tmul]))
        (fun a b s ↦ by
          change (Ideal.Quotient.mk Ie (a ^ (p ^ e) * b)) ⊗ₜ[Re] s =
            (Ideal.Quotient.mk Ie b) ⊗ₜ[Re] (a • s)
          have h1 : Ideal.Quotient.mk Ie (a ^ (p ^ e) * b) =
              (Algebra.toFrobeniusRing R p e a) • Ideal.Quotient.mk Ie b := rfl
          have h2 : a • s = (Algebra.toFrobeniusRing R p e a) • s := by
            rw [Algebra.smul_def, Algebra.smul_def]
            change algebraMap R S a * s =
              algebraMap R S (Algebra.ofFrobeniusRing R p e (Algebra.toFrobeniusRing R p e a)) * s
            simp
          rw [h1, h2, TensorProduct.smul_tmul])
    -- Show `πe (eS.symm y) = 0` for every `y ∈ Ie.map (algebraMap R S)`.
    have hπe_smul : ∀ (a : R), a ∈ Ie →
        ∀ (w : Algebra.FrobeniusTwist R p e S), πe (a • w) = 0 := by
      intro a ha w
      refine Algebra.FrobeniusTwist.induction_on w (fun r' s' ↦ ?_)
        (fun w₁ w₂ ih₁ ih₂ ↦ by rw [smul_add, map_add, ih₁, ih₂, add_zero])
      rw [Algebra.FrobeniusTwist.smul_tmul, Algebra.FrobeniusTwist.liftAddHom_tmul]
      change (Ideal.Quotient.mk Ie (a * r')) ⊗ₜ[Re] s' = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ie.mul_mem_right r' ha), TensorProduct.zero_tmul]
    have hπe_vanish : ∀ y ∈ Ie.map (algebraMap R S), πe (eS.symm y) = 0 := by
      let J : Ideal S :=
        { carrier := {y : S | ∀ t : S, πe (eS.symm (t * y)) = 0}
          add_mem' := fun ha hb t ↦ by rw [mul_add, map_add, map_add, ha t, hb t, add_zero]
          zero_mem' := fun t ↦ by simp
          smul_mem' := fun s y hy t ↦ by
            change πe (eS.symm (t * (s * y))) = 0
            rw [← mul_assoc]
            exact hy (t * s) }
      have hle : Ie.map (algebraMap R S) ≤ J := by
        rw [Ideal.map_le_iff_le_comap]
        intro a ha t
        rw [mul_comm, ← Algebra.smul_def, map_smul]
        exact hπe_smul a ha (eS.symm t)
      intro y hy
      simpa using hle hy 1
    have htarget_zero : (Ideal.Quotient.mk Ie r) ⊗ₜ[Re] z = 0 := by
      have heq : eS.symm (algebraMap R S r * z ^ (p ^ e)) =
          Algebra.FrobeniusTwist.tmul R p e r z := by
        apply eS.injective
        rw [AlgEquiv.apply_symm_apply]
        change (algebraMap R S) r * z ^ (p ^ e) =
          Algebra.iterRelFrobenius R p e S (Algebra.FrobeniusTwist.tmul R p e r z)
        rw [Algebra.iterRelFrobenius_tmul, Algebra.smul_def]
      have h0 := hπe_vanish _ (hrel_r e he)
      rw [heq, Algebra.FrobeniusTwist.liftAddHom_tmul] at h0
      exact h0
    have hsrc_zero : (Ideal.Quotient.mk Ke' (1 : Re)) ⊗ₜ[Re] z = 0 := by
      apply hrTensor_inj
      rw [map_zero]
      change (ψe (Ideal.Quotient.mk Ke' 1)) ⊗ₜ[Re] z = 0
      have hψ1 : ψe (Ideal.Quotient.mk Ke' 1) = Ideal.Quotient.mk Ie r := by
        change fe 1 = _
        simp [fe]
      rw [hψ1]
      exact htarget_zero
    -- Map `(Re ⧸ Ke') ⊗[Re] S → S ⧸ Ke'.map (algebraMap Re S)` to conclude `z ∈ (K e) S`.
    have hmap_Ke : Ke'.map (algebraMap Re S) = (K e).map (algebraMap R S) := by
      have hcomp : algebraMap Re S =
          (algebraMap R S).comp (Algebra.ofFrobeniusRing R p e).toRingHom := rfl
      rw [hcomp, ← Ideal.map_map]
      congr 1
      exact Ideal.map_comap_of_surjective _ (Algebra.ofFrobeniusRing R p e).surjective (K e)
    have heval0 : (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S Ke').symm
        (TensorProduct.comm Re (Re ⧸ Ke') S ((Ideal.Quotient.mk Ke' (1 : Re)) ⊗ₜ[Re] z)) = 0 := by
      rw [hsrc_zero, map_zero, map_zero]
    rw [TensorProduct.comm_tmul, Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul,
      one_smul] at heval0
    exact hmap_Ke ▸ Ideal.Quotient.eq_zero_iff_mem.mp heval0
  -- Descending chain stabilization in the Artinian ring `R ⧸ I`.
  have hI_ne_top : I ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
      hxs.isSubsystemOfParameters.ofList_le_maximalIdeal
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
  let _ : IsLocalRing (R ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hRI_zero : Ring.KrullDimLE 0 (R ⧸ I) := by
    rw [Ring.krullDimLE_zero_iff]
    intro q hq
    have hq_comap : q.comap (Ideal.Quotient.mk I) = maximalIdeal R := by
      have hle : I ≤ q.comap (Ideal.Quotient.mk I) := by
        intro a ha; simp [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      have hrad : maximalIdeal R ≤ q.comap (Ideal.Quotient.mk I) := by
        rw [← hI_rad, ← (hq.comap (Ideal.Quotient.mk I)).radical]
        exact Ideal.radical_mono hle
      exact ((maximalIdeal.isMaximal R).eq_of_le (Ideal.IsPrime.comap _).ne_top hrad).symm
    have hq_eq : q = maximalIdeal (R ⧸ I) := by
      rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q, hq_comap,
        IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
    rw [hq_eq]
    exact maximalIdeal.isMaximal (R ⧸ I)
  have : IsArtinianRing (R ⧸ I) := isArtinianRing_iff_krullDimLE_zero.mpr hRI_zero
  let L : ℕ → Ideal R := fun n ↦ ⨅ k ∈ Finset.range (n + 1), K (e₀ + k)
  have hL_anti : Antitone L := fun m n hmn ↦
    biInf_mono (Finset.range_mono (Nat.add_le_add_right hmn 1))
  have hI_le_L : ∀ n, I ≤ L n := fun n ↦ le_iInf₂ fun k _ ↦ hI_le_K (e₀ + k)
  let Lq : Set (Ideal (R ⧸ I)) := Set.range fun n ↦ (L n).map (Ideal.Quotient.mk I)
  obtain ⟨_, ⟨N, rfl⟩, hN_min⟩ := IsArtinian.set_has_minimal Lq ⟨_, ⟨0, rfl⟩⟩
  have hLN_eq : ∀ n ≥ N, L n = L N := fun n hn ↦ by
    have hle : (L n).map (Ideal.Quotient.mk I) ≤ (L N).map (Ideal.Quotient.mk I) :=
      Ideal.map_mono (hL_anti hn)
    have hmap_eq : (L n).map (Ideal.Quotient.mk I) = (L N).map (Ideal.Quotient.mk I) :=
      hle.eq_of_not_lt fun hlt ↦ hN_min _ ⟨n, rfl⟩ hlt
    have hcomap_n : ((L n).map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = L n := by
      rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective (L n), Ideal.mk_ker,
        sup_eq_left.mpr (hI_le_L n)]
    have hcomap_N : ((L N).map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = L N := by
      rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective (L N), Ideal.mk_ker,
        sup_eq_left.mpr (hI_le_L N)]
    rw [← hcomap_n, hmap_eq, hcomap_N]
  have hLN_le_I : L N ≤ I := by
    intro a ha
    rw [← hI_tc, Ideal.mem_tightClosure_iff]
    refine ⟨r, (Ring.mem_minimalPrimeCompl_iff_ne_zero (R := R)).mpr hr0, e₀, fun e he ↦ ?_⟩
    set k := e - e₀
    have he_eq : e = e₀ + k := by omega
    rw [he_eq, ← hmem_K]
    have ha_k : a ∈ L (max N k) := (hLN_eq (max N k) (le_max_left N k)).symm ▸ ha
    exact (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp ha_k k))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right N k)))
  -- Flat base change commutes with finite intersections: `z ∈ (L N) S ≤ I S`.
  have hz_LN : z ∈ (L N).map (algebraMap R S) := by
    dsimp only [L]
    rw [Ideal.map_biInf_of_flat]
    exact Ideal.mem_iInf.mpr fun k ↦ Ideal.mem_iInf.mpr fun _ ↦
      hz_mem_KS (e₀ + k) (Nat.le_add_right e₀ k)
  exact Ideal.map_mono hLN_le_I hz_LN

/-- **Étale ascent**: if `A → B` is étale, `q` is a prime of `B` over `p = q.under A`, and `A_p`
is $F$-rational and Cohen–Macaulay, then `B_q` is $F$-rational. -/
public theorem isFRationalLocal_localization_etale
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B]
    (q : Ideal B) [q.IsPrime]
    {char_p : ℕ} [Fact char_p.Prime]
    [CharP (Localization.AtPrime (q.under A)) char_p]
    [CharP (Localization.AtPrime q) char_p]
    (hFR : IsFRationalLocal (Localization.AtPrime (q.under A)) char_p)
    (hCM : Module.IsCohenMacaulay (Localization.AtPrime (q.under A))
      (Localization.AtPrime (q.under A))) :
    IsFRationalLocal (Localization.AtPrime q) char_p := by
  let p := q.under A
  let R := Localization.AtPrime p
  let C := R ⊗[A] B
  let _ : Algebra B C := Algebra.TensorProduct.rightAlgebra
  let M := Algebra.algebraMapSubmonoid B p.primeCompl
  have : IsLocalization M C := IsLocalization.tensorRight (S := B) R p.primeCompl
  have hd : Disjoint (M : Set B) (q : Set B) :=
    (Ideal.disjoint_map_primeCompl_iff_comap_le (f := algebraMap A B) (p := p) (I := q)).mpr
      le_rfl |>.symm
  obtain ⟨P, _, hP_under_B, ⟨eLoc⟩⟩ := IsLocalization.exists_ringEquiv_localization_atPrime M C q hd
  have hP_under_R : P.under R = maximalIdeal R := by
    ext r
    obtain ⟨a, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl r
    have hsu : IsUnit (algebraMap A R s) := IsLocalization.map_units R ⟨s, hs⟩
    rw [← Ideal.unit_mul_mem_iff_mem (P.under R) hsu,
      ← Ideal.unit_mul_mem_iff_mem (maximalIdeal R) hsu,
      IsLocalization.mk'_spec' R a ⟨s, hs⟩]
    have h1 : algebraMap A R a ∈ P.under R ↔ algebraMap A B a ∈ q := by
      change (algebraMap A R a) ⊗ₜ[A] (1 : B) ∈ P ↔ algebraMap A B a ∈ q
      have he : (algebraMap A R a) ⊗ₜ[A] (1 : B) = algebraMap B C (algebraMap A B a) := by
        change (algebraMap A R a) ⊗ₜ[A] (1 : B) = 1 ⊗ₜ[A] (algebraMap A B a)
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rw [he]
      change algebraMap A B a ∈ P.under B ↔ algebraMap A B a ∈ q
      rw [hP_under_B]
    have h2 : algebraMap A R a ∈ maximalIdeal R ↔ a ∈ p := by
      change a ∈ (maximalIdeal R).under A ↔ a ∈ p
      rw [Localization.AtPrime.under_maximalIdeal]
    exact h1.trans h2.symm
  have : CharP (Localization.AtPrime P) char_p :=
    charP_of_injective_ringHom (f := eLoc.toRingHom) eLoc.injective char_p
  exact (isFRationalLocal_iff_of_ringEquiv eLoc).mpr
    (isFRationalLocal_localization_etale_of_local P hP_under_R hFR hCM)

end EtaleAscent

/-! ### 3. Smooth stalk ascent for schemes -/

section SmoothStalkAscent

open AlgebraicGeometry

/-- **Vélez smooth stalk ascent**: if `f : X ⟶ Y` is a smooth morphism of schemes, `x : X`, and
the stalk `𝒪_{Y, f x}` is $F$-rational and Cohen–Macaulay of characteristic `p`, then the stalk
`𝒪_{X, x}` is $F$-rational. -/
public theorem isFRationalLocal_stalk_of_smooth
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] (x : X)
    {p : ℕ} [Fact p.Prime]
    [CharP (Y.presheaf.stalk (f x)) p] [CharP (X.presheaf.stalk x) p]
    (hY : IsFRationalLocal (Y.presheaf.stalk (f x)) p)
    (hCM : Module.IsCohenMacaulay (Y.presheaf.stalk (f x)) (Y.presheaf.stalk (f x))) :
    IsFRationalLocal (X.presheaf.stalk x) p := by
  obtain ⟨U, hU, V, hV, hx, e, hf⟩ := (Smooth.iff_forall_exists_isStandardSmooth f).mp ‹_› x
  obtain ⟨n, φ, hφC, hφ⟩ := hf.exists_etale_mvPolynomial
  let _ : Algebra (MvPolynomial (Fin n) Γ(Y, U)) Γ(X, V) := φ.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin n) Γ(Y, U)) Γ(X, V) :=
    RingHom.etale_algebraMap.mp hφ
  set qV : Ideal Γ(X, V) := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  set pU : Ideal Γ(Y, U) := (hU.primeIdealOf ⟨f x, e hx⟩).asIdeal
  set Qpoly : Ideal (MvPolynomial (Fin n) Γ(Y, U)) := qV.under (MvPolynomial (Fin n) Γ(Y, U))
  have hQpoly_under : Qpoly.comap MvPolynomial.C = pU := by
    change (qV.comap φ).comap MvPolynomial.C = pU
    rw [Ideal.comap_comap, hφC]
    exact congrArg PrimeSpectrum.asIdeal (IsAffineOpen.comap_primeIdealOf_appLE U hU V hV e hx)
  let _ : Algebra Γ(X, V) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  let _ : Algebra Γ(Y, U) (Y.presheaf.stalk (f x)) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨f x, e hx⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) qV := hV.isLocalization_stalk ⟨x, hx⟩
  have : IsLocalization.AtPrime (Y.presheaf.stalk (f x)) pU := hU.isLocalization_stalk ⟨f x, e hx⟩
  let eY : Localization.AtPrime pU ≃+* Y.presheaf.stalk (f x) :=
    (IsLocalization.algEquiv pU.primeCompl (Localization.AtPrime pU)
      (Y.presheaf.stalk (f x))).toRingEquiv
  let eX : Localization.AtPrime qV ≃+* X.presheaf.stalk x :=
    (IsLocalization.algEquiv qV.primeCompl (Localization.AtPrime qV)
      (X.presheaf.stalk x)).toRingEquiv
  have : CharP (Localization.AtPrime pU) p :=
    charP_of_injective_ringHom (f := eY.symm.toRingHom) eY.symm.injective p
  have : CharP (Localization.AtPrime qV) p :=
    charP_of_injective_ringHom (f := eX.symm.toRingHom) eX.symm.injective p
  have hFR_pU : IsFRationalLocal (Localization.AtPrime pU) p :=
    (isFRationalLocal_iff_of_ringEquiv eY).mpr hY
  have : IsNoetherianRing (Y.presheaf.stalk (f x)) := hY.isNoetherianRing
  have : IsNoetherianRing (Localization.AtPrime pU) := hFR_pU.isNoetherianRing
  have hCM_pU : Module.IsCohenMacaulay (Localization.AtPrime pU) (Localization.AtPrime pU) :=
    eY.isCohenMacaulay_self_iff.mpr hCM
  let eBase : Localization.AtPrime (Qpoly.comap MvPolynomial.C) ≃+* Localization.AtPrime pU :=
    Localization.localRingEquiv _ _ (RingEquiv.refl _) (by ext x; simp [hQpoly_under])
  have : CharP (Localization.AtPrime (Qpoly.comap MvPolynomial.C)) p :=
    charP_of_injective_ringHom (f := eBase.symm.toRingHom) eBase.symm.injective p
  have hchar_Qpoly : CharP (Localization.AtPrime Qpoly) p := by
    have hunit : ∀ s : (Qpoly.comap MvPolynomial.C).primeCompl,
        IsUnit (((algebraMap (MvPolynomial (Fin n) Γ(Y, U))
          (Localization.AtPrime Qpoly)).comp MvPolynomial.C) s) :=
      fun ⟨t, ht⟩ ↦ IsLocalization.map_units (Localization.AtPrime Qpoly)
        (⟨MvPolynomial.C t, ht⟩ : Qpoly.primeCompl)
    let ψ : Localization.AtPrime (Qpoly.comap MvPolynomial.C) →+* Localization.AtPrime Qpoly :=
      IsLocalization.lift hunit
    have h0 : (p : Localization.AtPrime Qpoly) = 0 := by
      simpa only [map_natCast, map_zero] using
        congrArg ψ (CharP.cast_eq_zero (Localization.AtPrime (Qpoly.comap MvPolynomial.C)) p)
    exact (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr h0
  have hFR_base : IsFRationalLocal (Localization.AtPrime (Qpoly.comap MvPolynomial.C)) p :=
    (isFRationalLocal_iff_of_ringEquiv eBase).mpr hFR_pU
  have : IsNoetherianRing (Localization.AtPrime (Qpoly.comap MvPolynomial.C)) :=
    hFR_base.isNoetherianRing
  have hpoly := isFRationalLocal_and_isCohenMacaulay_localization_mvPolynomial n Qpoly
    hFR_base (eBase.isCohenMacaulay_self_iff.mpr hCM_pU)
  have hFR_qV : IsFRationalLocal (Localization.AtPrime qV) p :=
    isFRationalLocal_localization_etale qV hpoly.1 hpoly.2
  exact (isFRationalLocal_iff_of_ringEquiv eX.symm).mpr hFR_qV

end SmoothStalkAscent

end RingTheory
