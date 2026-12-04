/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CohenRing
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.FieldTheory.Separable

import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CohenNormalization
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Finiteness.NilpotentKer
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Limit
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.KrullDimension.LocalRing
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.PowerSeries.AdicComplete
import TauCeti.RingTheory.PowerSeries.Weierstrass.HeightOne
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Hypersurface Embedding and Mixed-Characteristic Separating Cohen Normalization

This module provides the local commutative-algebra bridge reducing a two-dimensional complete
normal Noetherian local domain `(A, 𝔪)` to a finite birational hypersurface `R⟦T⟧ / (f)` over a
two-dimensional complete regular local ring `R`:

* `isRegularLocalRing_of_isIntegrallyClosed_dim_le_one`: every Noetherian integrally closed local
  domain of Krull dimension `≤ 1` is a regular local ring (either a field or a DVR).
* `exists_finite_birational_hypersurface_of_separating_cohen`: given a finite injective local
  homomorphism `φ : R →+* A` from a complete regular local ring `R` inducing a surjection on
  residue fields and a separable extension of fraction fields, the primitive element theorem
  produces a distinguished prime `f ∈ R⟦T⟧` with nonzero derivative mod `(f)` and a finite
  birational injection `R⟦T⟧ / (f) ↪ A`.
* `exists_separating_cohen_normalization_mixed_char_dim_two`: in mixed characteristic `(0, p)`,
  Cohen Noether normalization over `PowerSeries (CohenRing k p)` automatically has residue field
  surjectivity and a separable fraction-field extension (since `CharZero (FractionRing R)`).
-/

public section

universe u

namespace AlgebraicGeometry

open IsLocalRing
open scoped Polynomial PowerSeries IntermediateField

/-! ### 1. Regularity of Normal Local Domains in Dimension ≤ 1 -/

section DimLeOne

/-- Every Noetherian integrally closed local domain of Krull dimension at most `1` is a regular
local ring (either a field or a discrete valuation ring). -/
theorem isRegularLocalRing_of_isIntegrallyClosed_dim_le_one
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsDomain A] [IsIntegrallyClosed A] (hdim : ringKrullDim A ≤ 1) :
    IsRegularLocalRing A := by
  have hprimes : ∀ P : Ideal A, P ≠ ⊥ → P.IsPrime → P = maximalIdeal A := by
    intro P hPne hPp
    by_contra hne
    have hlt1 : (⊥ : Ideal A) < P := bot_lt_iff_ne_bot.mpr hPne
    have hlt2 : P < maximalIdeal A :=
      lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hPp.ne_top) hne
    let c : LTSeries (PrimeSpectrum A) :=
      { length := 2
        toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨P, hPp⟩, ⟨maximalIdeal A, inferInstance⟩]
        step := fun i ↦ by fin_cases i <;> assumption }
    have h2le : (2 : WithBot ℕ∞) ≤ ringKrullDim A :=
      le_iSup (fun s : LTSeries _ ↦ (s.length : WithBot ℕ∞)) c
    have hle : (2 : WithBot ℕ∞) ≤ 1 := h2le.trans hdim
    exact absurd hle (by decide)
  have h41 : (IsIntegrallyClosed A ∧ ∀ P : Ideal A, P ≠ ⊥ → P.IsPrime → P = maximalIdeal A) ↔
      IsPrincipalIdealRing A :=
    (tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R := A)).out 4 1
  have _ : IsPrincipalIdealRing A := h41.mp ⟨inferInstance, hprimes⟩
  infer_instance

end DimLeOne

/-! ### 2. Finite Birational Hypersurface Embedding from Separating Cohen Normalization -/

section HypersurfaceEmbedding

/-- Compatibility of `IsFractionRing.map` with `algebraMap`. -/
private lemma fractionRing_map_algebraMap
    {R A : Type u} [CommRing R] [CommRing A] [IsDomain A]
    (φ : R →+* A) (hφ_inj : Function.Injective φ) (r : R) :
    IsFractionRing.map (K := FractionRing R) (L := FractionRing A) hφ_inj
      (algebraMap R (FractionRing R) r) = algebraMap A (FractionRing A) (φ r) :=
  IsLocalization.map_eq _ r

/-- Over an integral extension of domains `R ↪ A`, every element of `FractionRing A` has a
denominator in `R \ {0}`. -/
private lemma exists_denom_in_base_of_isIntegral
    {R A : Type u} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
    (φ : R →+* A) (hφ_inj : Function.Injective φ)
    (hφ_int : let _ : Algebra R A := φ.toAlgebra; Algebra.IsIntegral R A)
    (z : FractionRing A) :
    ∃ (a : A) (r : R), r ≠ 0 ∧
      IsFractionRing.map (K := FractionRing R) (L := FractionRing A) hφ_inj
        (algebraMap R (FractionRing R) r) * z = algebraMap A (FractionRing A) a := by
  let _ : Algebra R A := φ.toAlgebra
  have hcomp : ∀ r : R,
      IsFractionRing.map (K := FractionRing R) (L := FractionRing A) hφ_inj
        (algebraMap R (FractionRing R) r) = algebraMap A (FractionRing A) (φ r) :=
    fun r ↦ fractionRing_map_algebraMap φ hφ_inj r
  obtain ⟨⟨num, ⟨den, hden_mem⟩⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors A) z
  have hden_ne : den ≠ 0 := nonZeroDivisors.ne_zero hden_mem
  have hden_int : IsIntegral R den := hφ_int.isIntegral den
  -- Obtain a nonzero polynomial `P ∈ R[X]` of minimal degree with `aeval den P = 0` and
  -- nonzero constant term.
  have hex_poly : ∃ P : R[X], P.coeff 0 ≠ 0 ∧ Polynomial.aeval den P = 0 := by
    obtain ⟨Q, hQ_monic, hQ_eval⟩ := hden_int
    have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
    -- Factor out the highest power of `X` dividing `Q`.
    let n : ℕ := Q.natTrailingDegree
    have hXn_dvd : (Polynomial.X : R[X]) ^ n ∣ Q := Polynomial.X_pow_dvd_iff.mpr fun d hd ↦
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
    obtain ⟨P, hP⟩ := hXn_dvd
    refine ⟨P, ?_, ?_⟩
    · intro h0
      have hcoeff : Q.coeff n = P.coeff 0 := by
        rw [hP, Polynomial.coeff_X_pow_mul']
        simp
      exact Polynomial.trailingCoeff_ne_zero.mpr hQ_ne (by simpa [n, h0] using hcoeff)
    · have hmul : (den ^ n) * Polynomial.aeval den P = 0 := by
        have h1 : Polynomial.aeval den ((Polynomial.X : R[X]) ^ n * P) = 0 := by
          rw [← hP]; exact hQ_eval
        simpa [map_mul, map_pow] using h1
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero n hden_ne)
  obtain ⟨P, hP0_ne, hP_eval⟩ := hex_poly
  -- Write `P = C (P.coeff 0) + X * P₁` so `den * aeval den P₁ = - φ (P.coeff 0)`.
  let P₁ : R[X] := P.divX
  have hP_split : Polynomial.C (P.coeff 0) + Polynomial.X * P₁ = P := by
    simp [P₁, add_comm]
  have hrel : den * Polynomial.aeval den P₁ = -(φ (P.coeff 0)) := by
    have h1 : φ (P.coeff 0) + den * Polynomial.aeval den P₁ = 0 := by
      have h2 := congrArg (Polynomial.aeval den) hP_split
      change algebraMap R A (P.coeff 0) + den * Polynomial.aeval den P₁ = 0
      simpa [map_add, map_mul, hP_eval] using h2
    exact eq_neg_of_add_eq_zero_right h1
  refine ⟨-(num * Polynomial.aeval den P₁), P.coeff 0, hP0_ne, ?_⟩
  rw [hcomp]
  have hden_frac_ne : algebraMap A (FractionRing A) den ≠ 0 := by
    intro h0
    exact hden_ne (IsFractionRing.injective A (FractionRing A) (h0.trans (map_zero _).symm))
  apply mul_left_cancel₀ hden_frac_ne
  calc
    algebraMap A (FractionRing A) den *
        (algebraMap A (FractionRing A) (φ (P.coeff 0)) * z)
        = algebraMap A (FractionRing A) (φ (P.coeff 0)) *
            (z * algebraMap A (FractionRing A) den) := by ring
    _ = algebraMap A (FractionRing A) (φ (P.coeff 0)) *
          algebraMap A (FractionRing A) num := by rw [hz]
    _ = algebraMap A (FractionRing A) (φ (P.coeff 0) * num) := (map_mul _ _ _).symm
    _ = algebraMap A (FractionRing A) (-(den * Polynomial.aeval den P₁) * num) := by
          rw [hrel, neg_neg]
    _ = algebraMap A (FractionRing A) (den * -(num * Polynomial.aeval den P₁)) := by ring_nf
    _ = algebraMap A (FractionRing A) den *
          algebraMap A (FractionRing A) (-(num * Polynomial.aeval den P₁)) := map_mul _ _ _

/-- If `φ : R →+* A` is a finite injective ring homomorphism between domains, then the induced
extension of fraction fields `FractionRing R → FractionRing A` is finite-dimensional. -/
private lemma finiteDimensional_fractionRing_of_finite
    {R A : Type u} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
    (φ : R →+* A) (hφ_inj : Function.Injective φ)
    (hφ_fin : let _ : Algebra R A := φ.toAlgebra; Module.Finite R A) :
    let _ : Algebra (FractionRing R) (FractionRing A) :=
      (IsFractionRing.map (K := FractionRing R) (L := FractionRing A) hφ_inj).toAlgebra
    FiniteDimensional (FractionRing R) (FractionRing A) := by
  classical
  let _ : Algebra R A := φ.toAlgebra
  let K := FractionRing R
  let L := FractionRing A
  let fKL : K →+* L := IsFractionRing.map (K := K) (L := L) hφ_inj
  let _ : Algebra K L := fKL.toAlgebra
  have _ : Algebra.IsIntegral R A := Algebra.IsIntegral.of_finite R A
  obtain ⟨s, hs⟩ := hφ_fin.fg_top
  refine Module.Finite.of_fg_top ⟨s.image (algebraMap A L), ?_⟩
  rw [eq_top_iff]
  intro z _
  obtain ⟨a, r, hr_ne, hrz⟩ := exists_denom_in_base_of_isIntegral φ hφ_inj inferInstance z
  have hrK_ne : algebraMap R K r ≠ 0 := by
    intro h0
    exact hr_ne (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
  have hz_eq : z = (algebraMap R K r)⁻¹ • algebraMap A L a := by
    rw [Algebra.smul_def]
    change z = fKL (algebraMap R K r)⁻¹ * algebraMap A L a
    have hmul : fKL (algebraMap R K r) * z = algebraMap A L a := hrz
    rw [← hmul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hrK_ne, map_one, one_mul]
  rw [hz_eq]
  refine Submodule.smul_mem _ _ ?_
  have ha_mem : a ∈ Submodule.span R (s : Set A) := hs.symm ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ ↦
      algebraMap A L x ∈ Submodule.span K ((s.image (algebraMap A L) : Finset L) : Set L))
    (fun x hx ↦ Submodule.subset_span (by
      rw [Finset.coe_image]
      exact Set.mem_image_of_mem _ hx))
    (by rw [map_zero]; exact zero_mem _)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun c x _ hx ↦ ?_) ha_mem
  have hsmul : algebraMap A L (c • x) = (algebraMap R K c) • algebraMap A L x := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    change algebraMap A L (φ c) * algebraMap A L x =
      fKL (algebraMap R K c) * algebraMap A L x
    rw [fractionRing_map_algebraMap φ hφ_inj c]
  rw [hsmul]
  exact Submodule.smul_mem _ _ hx

/-- Over an integrally closed domain `R`, if `θ ∈ A` is integral over `R` and `A` is a domain with
an injective `R`-algebra structure, then `ker (Polynomial.aeval θ) = Ideal.span {minpoly R θ}`. -/
private lemma ker_aeval_eq_span_minpoly_of_isIntegrallyClosed
    {R A : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing A] [IsDomain A] [Algebra R A]
    (hφ_inj : Function.Injective (algebraMap R A))
    {θ : A} (hθ : IsIntegral R θ) :
    RingHom.ker (Polynomial.aeval θ : R[X] →ₐ[R] A).toRingHom = Ideal.span {minpoly R θ} := by
  let K := FractionRing R
  let L := FractionRing A
  let fKL : K →+* L := IsFractionRing.map (K := K) (L := L) hφ_inj
  let _ : Algebra K L := fKL.toAlgebra
  have _ : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R A L]
    exact (fractionRing_map_algebraMap (algebraMap R A) hφ_inj r).symm
  have _ : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hφ_inj
  have hf_monic : (minpoly R θ).Monic := minpoly.monic hθ
  refine le_antisymm ?_ ?_
  · intro g hg
    have hg_eval : Polynomial.aeval θ g = 0 := hg
    let r : R[X] := g %ₘ minpoly R θ
    let q : R[X] := g /ₘ minpoly R θ
    have hdiv : g = r + minpoly R θ * q := (Polynomial.modByMonic_add_div g (minpoly R θ)).symm
    have hr_eval : Polynomial.aeval θ r = 0 := by
      have h1 := congrArg (Polynomial.aeval θ) hdiv
      rw [hg_eval, map_add, map_mul, minpoly.aeval R θ, zero_mul, add_zero] at h1
      exact h1.symm
    have hr_evalL : Polynomial.aeval (algebraMap A L θ) (r.map (algebraMap R K)) = 0 := by
      have h1 : Polynomial.aeval (algebraMap A L θ) (r.map (algebraMap R K)) =
          algebraMap A L (Polynomial.aeval θ r) := by
        rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply]
      rw [h1, hr_eval, map_zero]
    have hdvdK : minpoly K (algebraMap A L θ) ∣ r.map (algebraMap R K) :=
      minpoly.dvd K (algebraMap A L θ) hr_evalL
    have hmp_eq : minpoly K (algebraMap A L θ) = (minpoly R θ).map (algebraMap R K) :=
      minpoly.isIntegrallyClosed_eq_field_fractions K L hθ
    have hr_zeroK : r.map (algebraMap R K) = 0 := by
      by_contra hr_ne
      have hdeg_le : (minpoly K (algebraMap A L θ)).degree ≤ (r.map (algebraMap R K)).degree :=
        Polynomial.degree_le_of_dvd hdvdK hr_ne
      have hdeg_r : (r.map (algebraMap R K)).degree ≤ r.degree := Polynomial.degree_map_le
      have hdeg_lt : r.degree < (minpoly R θ).degree := Polynomial.degree_modByMonic_lt g hf_monic
      have hdeg_mp : (minpoly K (algebraMap A L θ)).degree = (minpoly R θ).degree := by
        rw [hmp_eq, Polynomial.degree_map_eq_of_injective (IsFractionRing.injective R K)]
      rw [hdeg_mp] at hdeg_le
      exact (lt_of_le_of_lt (hdeg_le.trans hdeg_r) hdeg_lt).false
    have hr_zero : r = 0 := Polynomial.map_injective _ (IsFractionRing.injective R K)
      (by simpa using hr_zeroK)
    rw [Ideal.mem_span_singleton]
    exact ⟨q, by simpa [hr_zero] using hdiv⟩
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact minpoly.aeval R θ

/-- If `R ↪ A` is a finite local extension of a local ring `R` into a local domain `A`, and
`θ ∈ maximalIdeal A` has monic minimal polynomial `f₀ = minpoly R θ`, then `f₀` is distinguished at
`maximalIdeal R` (i.e. all non-leading coefficients of `f₀` lie in `maximalIdeal R`). -/
private lemma isDistinguishedAt_minpoly_of_mem_maximalIdeal
    {R A : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [IsIntegrallyClosed R]
    [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra R A]
    (hφ_inj : Function.Injective (algebraMap R A))
    (hA_int : Algebra.IsIntegral R A)
    {θ : A} (hθ_max : θ ∈ maximalIdeal A) :
    (minpoly R θ).IsDistinguishedAt (maximalIdeal R) := by
  let f₀ : R[X] := minpoly R θ
  have hθ_int : IsIntegral R θ := hA_int.isIntegral θ
  have hf₀_monic : f₀.Monic := minpoly.monic hθ_int
  have hker : RingHom.ker (Polynomial.aeval θ : R[X] →ₐ[R] A).toRingHom = Ideal.span {f₀} :=
    ker_aeval_eq_span_minpoly_of_isIntegrallyClosed hφ_inj hθ_int
  let k := ResidueField R
  let π : R[X] →+* k[X] := Polynomial.mapRingHom (residue R)
  have hπ_surj : Function.Surjective π := Polynomial.map_surjective _ residue_surjective
  let p : k[X] := f₀.map (residue R)
  have hp_monic : p.Monic := hf₀_monic.map (residue R)
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  -- Every irreducible factor of `p` in `k[X]` is associated to `X`.
  have hfac_X : ∀ g : k[X], Irreducible g → g ∣ p → Associated g Polynomial.X := by
    intro g hg_irr hg_dvd
    have hg_ne : g ≠ 0 := hg_irr.ne_zero
    have hg_prime : (Ideal.span {g}).IsPrime := (Ideal.span_singleton_prime hg_ne).mpr hg_irr.prime
    have hg_max : (Ideal.span {g}).IsMaximal :=
      hg_prime.isMaximal (by simpa [Ideal.span_singleton_eq_bot] using hg_ne)
    let M : Ideal R[X] := (Ideal.span {g}).comap π
    have hM_max : M.IsMaximal := Ideal.comap_isMaximal_of_surjective π hπ_surj
    have hf₀_mem_M : f₀ ∈ M := by
      change p ∈ Ideal.span {g}
      exact Ideal.mem_span_singleton.mpr hg_dvd
    have hker_le_M : RingHom.ker (Polynomial.aeval θ : R[X] →ₐ[R] A).toRingHom ≤ M := by
      rw [hker, Ideal.span_singleton_le_iff_mem]
      exact hf₀_mem_M
    -- Push `M` to the subring `B = range (aeval θ) ⊆ A`.
    let B : Subring A := (Polynomial.aeval θ : R[X] →ₐ[R] A).toRingHom.range
    let e : R[X] →+* B := (Polynomial.aeval θ : R[X] →ₐ[R] A).toRingHom.rangeRestrict
    have he_surj : Function.Surjective e :=
      RingHom.rangeRestrict_surjective (Polynomial.aeval θ : R[X] →ₐ[R] A).toRingHom
    have hker_e : RingHom.ker e ≤ M := by
      intro x hx
      apply hker_le_M
      change (Polynomial.aeval θ) x = 0
      exact congrArg Subtype.val hx
    let M_B : Ideal B := M.map e
    have hMB_max : M_B.IsMaximal :=
      Ideal.IsMaximal.map_of_surjective_of_ker_le he_surj hker_e
    have hMB_prime : M_B.IsPrime := hMB_max.isPrime
    -- Since `A` is integral over `R`, `A` is integral over `B`.
    let _ : Algebra B A := B.subtype.toAlgebra
    have hBA_int : Algebra.IsIntegral B A := by
      refine ⟨fun a ↦ ?_⟩
      obtain ⟨Q, hQ_monic, hQ_eval⟩ := hA_int.isIntegral a
      let ιR : R →+* B :=
        { toFun := fun r ↦ ⟨algebraMap R A r, ⟨Polynomial.C r, by simp⟩⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun x y ↦ Subtype.ext (map_mul _ _ _)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun x y ↦ Subtype.ext (map_add _ _ _) }
      refine ⟨Q.map ιR, hQ_monic.map ιR, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : B.subtype.comp ιR = algebraMap R A := by ext r; rfl
      change Polynomial.eval₂ (B.subtype.comp ιR) a Q = 0
      simpa [hcomp] using hQ_eval
    have hBA_inj : Function.Injective (algebraMap B A) := Subtype.val_injective
    -- Lying-over produces a prime `Q` of `A` lying over `M_B`; since `A` is local,
    -- `Q ≤ maximalIdeal A` forces `M_B = (maximalIdeal A).comap B.subtype`.
    obtain ⟨Q, -, hQ_prime, hQ_over⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral (R := B) (S := A) M_B ⊥
        (by rw [Ideal.under, Ideal.comap_bot_of_injective _ hBA_inj]; exact bot_le)
    have hQ_le : Q ≤ maximalIdeal A := IsLocalRing.le_maximalIdeal hQ_prime.ne_top
    have hMB_le : M_B ≤ (maximalIdeal A).comap B.subtype := by
      rw [← hQ_over]
      exact Ideal.comap_mono hQ_le
    have hmaxB_ne : (maximalIdeal A).comap B.subtype ≠ ⊤ := by
      rw [Ideal.ne_top_iff_one]
      intro h1
      exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
        ((Ideal.eq_top_iff_one _).mpr h1)
    have hMB_eq : M_B = (maximalIdeal A).comap B.subtype :=
      hMB_max.eq_of_le hmaxB_ne hMB_le
    -- Since `θ ∈ maximalIdeal A`, `e Polynomial.X ∈ M_B`, hence `Polynomial.X ∈ M`.
    have heX_mem : e Polynomial.X ∈ M_B := by
      rw [hMB_eq]
      change (Polynomial.aeval θ) Polynomial.X ∈ maximalIdeal A
      simpa using hθ_max
    have hX_mem_M : Polynomial.X ∈ M := by
      rw [Ideal.mem_map_iff_of_surjective e he_surj] at heX_mem
      obtain ⟨y, hyM, hey⟩ := heX_mem
      have hdiff : Polynomial.X - y ∈ RingHom.ker e := by
        rw [RingHom.mem_ker, map_sub, hey, sub_self]
      have : Polynomial.X = y + (Polynomial.X - y) := by ring
      rw [this]
      exact add_mem hyM (hker_e hdiff)
    have hg_dvd_X : g ∣ Polynomial.X := by
      have hmem : π Polynomial.X ∈ Ideal.span {g} := hX_mem_M
      rw [Ideal.mem_span_singleton] at hmem
      simpa [π] using hmem
    exact hg_irr.associated_of_dvd Polynomial.irreducible_X hg_dvd_X
  -- In the UFD `k[X]`, a monic polynomial whose irreducible factors are all associated to `X`
  -- equals `X ^ p.natDegree`.
  have hp_eq : p = Polynomial.X ^ p.natDegree := by
    have hprod := UniqueFactorizationMonoid.factors_prod hp_ne
    have hprod_assoc : Associated (UniqueFactorizationMonoid.factors p).prod
        (Polynomial.X ^ (UniqueFactorizationMonoid.factors p).card) := by
      have hall : ∀ g ∈ UniqueFactorizationMonoid.factors p, Associated g Polynomial.X :=
        fun g hg ↦ hfac_X g (UniqueFactorizationMonoid.irreducible_of_factor g hg)
          (UniqueFactorizationMonoid.dvd_of_mem_factors hg)
      have hcard : ∀ (s : Multiset k[X]),
          (∀ g ∈ s, Associated g Polynomial.X) → Associated s.prod (Polynomial.X ^ s.card) := by
        intro s
        induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
          intro hs
          rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
          exact (hs a (Multiset.mem_cons_self a s)).mul_mul
            (ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb))
      exact hcard _ hall
    have hp_assoc : Associated p (Polynomial.X ^ (UniqueFactorizationMonoid.factors p).card) :=
      hprod.symm.trans hprod_assoc
    have h1 : p = Polynomial.X ^ (UniqueFactorizationMonoid.factors p).card :=
      Polynomial.eq_of_monic_of_associated hp_monic (Polynomial.monic_X_pow _) hp_assoc
    have hdeg : p.natDegree = (UniqueFactorizationMonoid.factors p).card := by
      conv_lhs => rw [h1]
      rw [Polynomial.natDegree_X_pow]
    rwa [← hdeg] at h1
  refine ⟨⟨fun {i} hi ↦ ?_⟩, hf₀_monic⟩
  have hi' : i < f₀.natDegree := hi
  rw [← IsLocalRing.residue_eq_zero_iff]
  have hpi : p.coeff i = residue R (f₀.coeff i) := Polynomial.coeff_map (residue R) i
  rw [← hpi, hp_eq, Polynomial.coeff_X_pow]
  have hdeg_p : p.natDegree = f₀.natDegree := hf₀_monic.natDegree_map (residue R)
  exact ite_eq_right (fun h ↦ by omega)

/-- **Finite birational hypersurface embedding**: given a finite injective local homomorphism
`φ : R →+* A` from a complete regular local ring `R` to a Noetherian local domain `A` that is
surjective on residue fields and induces a separable fraction-field extension, there exist a prime
element `f ∈ maximalIdeal R⟦T⟧`, a `ℤ`-derivation `E` on `R⟦T⟧` with `E f ∉ Ideal.span {f}`, and
an injective integral birational homomorphism `R⟦T⟧ ⧸ (f) →+* A`. -/
theorem exists_finite_birational_hypersurface_of_separating_cohen
    {R A : Type u} [CommRing R] [IsRegularLocalRing R]
    [IsAdicComplete (maximalIdeal R) R]
    [CommRing A] [IsDomain A] [IsLocalRing A]
    (φ : R →+* A) (hφ_inj : Function.Injective φ)
    (hφ_surj : Function.Surjective ((residue A).comp φ))
    (hφ_fin : let _ : Algebra R A := φ.toAlgebra; Module.Finite R A)
    (hφ_sep : let _ := (IsFractionRing.map
      (K := FractionRing R) (L := FractionRing A) hφ_inj).toAlgebra
      Algebra.IsSeparable (FractionRing R) (FractionRing A)) :
    ∃ (f : PowerSeries R),
      Prime f ∧ f ∈ maximalIdeal (PowerSeries R) ∧
      (∃ E : Derivation ℤ (PowerSeries R) (PowerSeries R), E f ∉ Ideal.span {f}) ∧
      ∃ (ι : (PowerSeries R ⧸ Ideal.span {f}) →+* A),
        Function.Injective ι ∧ ι.IsIntegral ∧
        (∀ a : A, ∃ s : PowerSeries R ⧸ Ideal.span {f},
          s ≠ 0 ∧ ∃ r : PowerSeries R ⧸ Ideal.span {f}, ι s * a = ι r) := by
  have _ : IsDomain R := TauCeti.IsRegularLocalRing.isDomain
  have _ : IsRegularRing R := TauCeti.isRegularRing_of_isRegularLocalRing
  have _ : IsIntegrallyClosed R := TauCeti.IsRegularRing.isIntegrallyClosed R
  let _ : Algebra R A := φ.toAlgebra
  have _ : Algebra.IsIntegral R A := Algebra.IsIntegral.of_finite R A
  let K := FractionRing R
  let L := FractionRing A
  let fKL : K →+* L := IsFractionRing.map (K := K) (L := L) hφ_inj
  let _ : Algebra K L := fKL.toAlgebra
  have _ : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R A L]
    exact (fractionRing_map_algebraMap φ hφ_inj r).symm
  have _ : FiniteDimensional K L := finiteDimensional_fractionRing_of_finite φ hφ_inj hφ_fin
  have _ : Algebra.IsSeparable K L := hφ_sep
  -- Step 1: Primitive element `α ∈ L`, clear its denominator in `R \ {0}`, and shift into `𝔪_A`.
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
  obtain ⟨a₀, r₀, hr₀_ne, hr₀α⟩ := exists_denom_in_base_of_isIntegral φ hφ_inj inferInstance α
  obtain ⟨r₁, hr₁⟩ := hφ_surj (residue A a₀)
  let θ : A := a₀ - φ r₁
  have hθ_max : θ ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact hr₁.symm
  have hθ_prim : K⟮algebraMap A L θ⟯ = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_le_iff]
    rintro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    have ha₀_mem : algebraMap A L a₀ ∈ K⟮algebraMap A L θ⟯ := by
      have h1 : algebraMap A L a₀ = algebraMap A L θ + algebraMap K L (algebraMap R K r₁) := by
        have h2 : a₀ = θ + φ r₁ := by simp [θ]
        rw [h2, map_add]
        congr 1
        exact (fractionRing_map_algebraMap φ hφ_inj r₁).symm
      rw [h1]
      exact add_mem (IntermediateField.mem_adjoin_simple_self K (algebraMap A L θ))
        (IntermediateField.algebraMap_mem _ _)
    have hr₀K_ne : algebraMap R K r₀ ≠ 0 := by
      intro h0
      exact hr₀_ne (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
    have hα_eq : α = algebraMap K L (algebraMap R K r₀)⁻¹ * algebraMap A L a₀ := by
      change α = fKL (algebraMap R K r₀)⁻¹ * algebraMap A L a₀
      rw [← hr₀α, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hr₀K_ne, map_one, one_mul]
    rw [hα_eq]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) ha₀_mem
  -- Step 2: Analyze `f₀ = minpoly R θ ∈ R[X]`: monic, prime, distinguished, separable.
  let f₀ : R[X] := minpoly R θ
  have hθ_int : IsIntegral R θ := Algebra.IsIntegral.isIntegral θ
  have hf₀_monic : f₀.Monic := minpoly.monic hθ_int
  have hf₀_ne : f₀ ≠ 0 := hf₀_monic.ne_zero
  have hf₀_deg_pos : 0 < f₀.natDegree := minpoly.natDegree_pos hθ_int
  have hker : RingHom.ker (Polynomial.aeval θ : R[X] →ₐ[R] A).toRingHom = Ideal.span {f₀} :=
    ker_aeval_eq_span_minpoly_of_isIntegrallyClosed hφ_inj hθ_int
  have hf₀_dist : f₀.IsDistinguishedAt (maximalIdeal R) :=
    isDistinguishedAt_minpoly_of_mem_maximalIdeal hφ_inj inferInstance hθ_max
  -- `R[X] / (f₀)` injects into the domain `A`, so `f₀` is prime in `R[X]`.
  let ι₀ : (R[X] ⧸ Ideal.span {f₀}) →+* A :=
    Ideal.Quotient.lift (Ideal.span {f₀}) (Polynomial.aeval θ).toRingHom fun g hg ↦ by
      rw [← hker, RingHom.mem_ker] at hg
      exact hg
  have hι₀_inj : Function.Injective ι₀ := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, ← hker]
    exact hx
  have _ : IsDomain (R[X] ⧸ Ideal.span {f₀}) := Function.Injective.isDomain ι₀ hι₀_inj
  have hf₀_prime_poly : Prime f₀ :=
    (Ideal.span_singleton_prime hf₀_ne).mp ((Ideal.Quotient.isDomain_iff_prime _).mp inferInstance)
  -- Step 3: Pass to `S := PowerSeries R` via `Polynomial.IsDistinguishedAt.algEquivQuotient`.
  let S := PowerSeries R
  let f : S := (f₀ : S)
  have hf_prime : Prime f := hf₀_dist.prime_coe_iff.mpr hf₀_prime_poly
  have hf_mem : f ∈ maximalIdeal S := by
    rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap]
    change f₀.coeff 0 ∈ maximalIdeal R
    exact hf₀_dist.mem hf₀_deg_pos
  -- Formal `T`-derivative gives `E : Derivation ℤ S S` with `E f ∉ Ideal.span {f}`.
  have hderiv_ne : Polynomial.derivative f₀ ≠ 0 := by
    have hθL_int : IsIntegral K (algebraMap A L θ) := Algebra.IsIntegral.isIntegral _
    have hsep : (minpoly K (algebraMap A L θ)).Separable :=
      Algebra.IsSeparable.isSeparable K (algebraMap A L θ)
    have hirr : Irreducible (minpoly K (algebraMap A L θ)) := minpoly.irreducible hθL_int
    have hmap_eq : minpoly K (algebraMap A L θ) = f₀.map (algebraMap R K) :=
      minpoly.isIntegrallyClosed_eq_field_fractions K L hθ_int
    intro h0
    have hd0 : Polynomial.derivative (minpoly K (algebraMap A L θ)) = 0 := by
      rw [hmap_eq, Polynomial.derivative_map, h0, Polynomial.map_zero]
    rw [Polynomial.Separable, hd0, isCoprime_zero_right] at hsep
    exact hirr.not_isUnit hsep
  let E : Derivation ℤ S S := PowerSeries.derivative.restrictScalars ℤ
  have hEf_nmem : E f ∉ Ideal.span {f} := by
    intro hmem
    have hEf_eq : E f = (Polynomial.derivative f₀ : S) := PowerSeries.derivative_coe f₀
    rw [hEf_eq] at hmem
    have hq_zero : Ideal.Quotient.mk (Ideal.span {f}) (Polynomial.derivative f₀ : S) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    have hq_eq : hf₀_dist.algEquivQuotient
        (Ideal.Quotient.mk (Ideal.span {f₀}) (Polynomial.derivative f₀)) =
        Ideal.Quotient.mk (Ideal.span {f}) (Polynomial.derivative f₀ : S) := by
      rfl
    have hmk_zero : Ideal.Quotient.mk (Ideal.span {f₀}) (Polynomial.derivative f₀) = 0 :=
      hf₀_dist.algEquivQuotient.injective (hq_eq.trans (hq_zero.trans (map_zero _).symm))
    have hdvd : f₀ ∣ Polynomial.derivative f₀ :=
      Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp hmk_zero)
    have hle : f₀.natDegree ≤ (Polynomial.derivative f₀).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hderiv_ne
    have hlt : (Polynomial.derivative f₀).natDegree < f₀.natDegree :=
      Polynomial.natDegree_derivative_lt (by omega)
    omega
  -- Step 4: Construct `ι : S ⧸ Ideal.span {f} →+* A` and verify injectivity, integrality,
  -- and birationality.
  let ι : (S ⧸ Ideal.span {f}) →+* A := ι₀.comp hf₀_dist.algEquivQuotient.symm.toRingHom
  have hι_inj : Function.Injective ι := hι₀_inj.comp hf₀_dist.algEquivQuotient.symm.injective
  have hι_poly : ∀ Q : R[X], ι (Ideal.Quotient.mk (Ideal.span {f}) (Q : S)) =
      Polynomial.aeval θ Q := by
    intro Q
    change ι₀ (hf₀_dist.algEquivQuotient.symm
      (hf₀_dist.algEquivQuotient (Ideal.Quotient.mk (Ideal.span {f₀}) Q))) = _
    rw [AlgEquiv.symm_apply_apply]
    rfl
  have hι_int : ι.IsIntegral := by
    intro a
    obtain ⟨Q, hQ_monic, hQ_eval⟩ := Algebra.IsIntegral.isIntegral (R := R) a
    let ψ : R →+* S ⧸ Ideal.span {f} :=
      (Ideal.Quotient.mk (Ideal.span {f})).comp PowerSeries.C
    refine ⟨Q.map ψ, hQ_monic.map ψ, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : ι.comp ψ = algebraMap R A := by
      ext r
      have h1 : ι (Ideal.Quotient.mk (Ideal.span {f}) ((Polynomial.C r : R[X]) : S)) =
          Polynomial.aeval θ (Polynomial.C r) := hι_poly (Polynomial.C r)
      simpa [ψ] using h1
    simpa [hcomp] using hQ_eval
  have hι_birat : ∀ a : A, ∃ s : S ⧸ Ideal.span {f},
      s ≠ 0 ∧ ∃ r : S ⧸ Ideal.span {f}, ι s * a = ι r := by
    intro a
    have ha_mem : algebraMap A L a ∈ K⟮algebraMap A L θ⟯ := hθ_prim.symm ▸ trivial
    have hθL_alg : IsAlgebraic K (algebraMap A L θ) :=
      (Algebra.IsIntegral.isIntegral (R := K) (algebraMap A L θ)).isAlgebraic
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθL_alg,
      Algebra.adjoin_singleton_eq_range_aeval] at ha_mem
    obtain ⟨P, hP⟩ := ha_mem
    -- Clear the finitely many denominators of the coefficients of `P ∈ K[X]` in `R \ {0}`.
    have hclear : ∀ (n : ℕ), ∃ (d : R), d ≠ 0 ∧
        ∀ i < n, ∃ c : R, algebraMap R K d * P.coeff i = algebraMap R K c := by
      intro n
      induction n with
      | zero => exact ⟨1, one_ne_zero, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
      | succ m ih =>
        obtain ⟨d₁, hd₁_ne, hd₁⟩ := ih
        obtain ⟨⟨c_m, ⟨d₂, hd₂_mem⟩⟩, hcm⟩ := IsLocalization.surj (nonZeroDivisors R) (P.coeff m)
        have hd₂_ne : d₂ ≠ 0 := nonZeroDivisors.ne_zero hd₂_mem
        refine ⟨d₁ * d₂, mul_ne_zero hd₁_ne hd₂_ne, fun i hi ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · obtain ⟨c, hc⟩ := hd₁ i hlt
          refine ⟨c * d₂, ?_⟩
          rw [map_mul, map_mul]
          calc
            algebraMap R K d₁ * algebraMap R K d₂ * P.coeff i
                = (algebraMap R K d₁ * P.coeff i) * algebraMap R K d₂ := by ring
            _ = algebraMap R K c * algebraMap R K d₂ := by rw [hc]
        · refine ⟨d₁ * c_m, ?_⟩
          rw [heq, map_mul, map_mul]
          calc
            algebraMap R K d₁ * algebraMap R K d₂ * P.coeff m
                = algebraMap R K d₁ * (P.coeff m * algebraMap R K d₂) := by ring
            _ = algebraMap R K d₁ * algebraMap R K c_m := by rw [hcm]
    obtain ⟨d, hd_ne, hd⟩ := hclear (P.natDegree + 1)
    choose coeffQ hcoeffQ using fun i : Fin (P.natDegree + 1) ↦ hd i.1 i.2
    let Q : R[X] := ∑ i : Fin (P.natDegree + 1), Polynomial.C (coeffQ i) * Polynomial.X ^ i.1
    have hPQ : Q.map (algebraMap R K) = Polynomial.C (algebraMap R K d) * P := by
      ext j
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      by_cases hj : j < P.natDegree + 1
      · have hQ_coeff : Q.coeff j = coeffQ ⟨j, hj⟩ := by
          dsimp only [Q]
          rw [← Polynomial.lcoeff_apply, map_sum]
          simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
          rw [Finset.sum_eq_single ⟨j, hj⟩]
          · simp
          · intro b _ hb
            exact ite_eq_right fun h ↦ absurd (Fin.ext h.symm) hb
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hQ_coeff]
        exact (hcoeffQ ⟨j, hj⟩).symm
      · have hj_gt : P.natDegree < j := by omega
        have hP0 : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hj_gt
        have hQ0 : Q.coeff j = 0 := by
          dsimp only [Q]
          rw [← Polynomial.lcoeff_apply, map_sum]
          simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          exact ite_eq_right fun h ↦ by omega
        rw [hQ0, hP0, map_zero, mul_zero]
    -- Evaluate `Q.map (algebraMap R K) = C (algebraMap R K d) * P` at `algebraMap A L θ`.
    have hevalL : algebraMap A L (φ d * a) = algebraMap A L (Polynomial.aeval θ Q) := by
      have h1 : Polynomial.aeval (algebraMap A L θ) (Q.map (algebraMap R K)) =
          algebraMap A L (Polynomial.aeval θ Q) := by
        rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply]
      have hP' : Polynomial.aeval (algebraMap A L θ) P = algebraMap A L a := hP
      rw [← h1, hPQ, map_mul, map_mul, Polynomial.aeval_C, hP']
      congr 1
      exact (fractionRing_map_algebraMap φ hφ_inj d).symm
    have hevalA : φ d * a = Polynomial.aeval θ Q :=
      IsFractionRing.injective A L hevalL
    let s : S ⧸ Ideal.span {f} := Ideal.Quotient.mk (Ideal.span {f}) ((Polynomial.C d : R[X]) : S)
    let r : S ⧸ Ideal.span {f} := Ideal.Quotient.mk (Ideal.span {f}) (Q : S)
    have hιs : ι s = φ d := by
      change ι s = algebraMap R A d
      simpa [s] using hι_poly (Polynomial.C d)
    have hιr : ι r = Polynomial.aeval θ Q := hι_poly Q
    refine ⟨s, ?_, r, ?_⟩
    · intro hs0
      have h0 : φ d = 0 := by rw [← hιs, hs0, map_zero]
      exact hd_ne (hφ_inj (h0.trans (map_zero φ).symm))
    · rw [hιs, hιr, hevalA]
  exact ⟨f, hf_prime, hf_mem, ⟨E, hEf_nmem⟩, ι, hι_inj, hι_int, hι_birat⟩

end HypersurfaceEmbedding

/-! ### 3. Mixed-Characteristic Separating Cohen Normalization in Dimension 2 -/

section MixedCharCohen

/-- Complete Nakayama finiteness for a local homomorphism `φ : R →+* A` from a complete local ring
to a Hausdorff Noetherian local ring that is surjective on residue fields with `𝔪_A^N ≤ 𝔪_R · A`. -/
private theorem module_finite_of_surjective_residue_of_pow_le {R A : Type u}
    [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [CommRing A] [IsNoetherianRing A] [IsLocalRing A] [IsHausdorff (maximalIdeal A) A]
    (φ : R →+* A) [IsLocalHom φ] (hsurj : Function.Surjective ((residue A).comp φ))
    {N : ℕ} (hpow : maximalIdeal A ^ N ≤ (maximalIdeal R).map φ) :
    let _ : Algebra R A := φ.toAlgebra
    Module.Finite R A := by
  let _ : Algebra R A := φ.toAlgebra
  let I : Ideal R := maximalIdeal R
  let J : Ideal A := I.map φ
  have hJ_le : J ≤ maximalIdeal A := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (IsLocalRing.mem_maximalIdeal r).mp hr (isUnit_of_map_unit φ r hu)
  have hfin_res : Module.Finite R (ResidueField A) :=
    Module.Finite.of_surjective (Algebra.linearMap R (ResidueField A)) hsurj
  have hfin_quot : Module.Finite R (A ⧸ J) := by
    let π : A ⧸ J →ₐ[R] ResidueField A :=
      Ideal.Quotient.liftₐ J (IsScalarTower.toAlgHom R A (ResidueField A)) fun a ha ↦
        (residue_eq_zero_iff a).mpr (hJ_le ha)
    have hπ_surj : Function.Surjective π := fun y ↦ by
      obtain ⟨a, rfl⟩ := residue_surjective y
      exact ⟨Ideal.Quotient.mk J a, rfl⟩
    have hπ_nil : RingHom.ker π.toRingHom ≤ nilradical (A ⧸ J) := by
      intro x hx
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      have ha : a ∈ maximalIdeal A := (residue_eq_zero_iff a).mp hx
      refine ⟨N, ?_⟩
      change (Ideal.Quotient.mk J a) ^ N ∈ (⊥ : Ideal (A ⧸ J))
      rw [Ideal.mem_bot, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact hpow (Ideal.pow_mem_pow ha N)
    exact Module.finite_of_surjective_of_ker_le_nilradical π hπ_surj hπ_nil
      (IsNoetherian.noetherian _)
  obtain ⟨m, y, hy⟩ := Module.Finite.exists_fin (R := R) (M := A ⧸ J)
  choose lift hlift using fun i : Fin m ↦ Ideal.Quotient.mk_surjective (y i)
  let g : (Fin m → R) →ₗ[R] A :=
    { toFun := fun c ↦ ∑ i, c i • lift i
      map_add' := fun c d ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [mul_smul, Finset.smul_sum] }
  have hHaus : IsHausdorff I A := by
    refine ⟨fun a ha ↦ ?_⟩
    refine IsHausdorff.haus' (I := maximalIdeal A) (x := a) fun n ↦ ?_
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    have han := SModEq.sub_mem.mp (ha n)
    rw [sub_zero] at han
    have hle : ((I ^ n • (⊤ : Submodule R A) : Submodule R A) : Set A) ⊆
        ((maximalIdeal A ^ n : Ideal A) : Set A) := by
      intro x hx
      refine Submodule.smul_induction_on hx (fun r hr b _ ↦ ?_) (fun _ _ hx₁ hx₂ ↦ add_mem hx₁ hx₂)
      rw [Algebra.smul_def]
      refine Ideal.mul_mem_right b _ ?_
      have hrJ : φ r ∈ J ^ n := by
        rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem φ hr
      have hJn : ∀ k : ℕ, J ^ k ≤ maximalIdeal A ^ k := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, pow_succ]
          exact Ideal.mul_le.mpr fun a ha b hb ↦ Ideal.mul_mem_mul (ih ha) (hJ_le hb)
      exact hJn n hrJ
    exact hle han
  have hPre : IsPrecomplete I (Fin m → R) := IsPrecomplete.of_finite I (Fin m → R)
  have hmkQ : Function.Surjective ((I • (⊤ : Submodule R A)).mkQ.comp g) := by
    intro z
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hmem : Ideal.Quotient.mk J a ∈ Submodule.span R (Set.range y) := by
      rw [hy]; exact Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c, ?_⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hdiff : Ideal.Quotient.mk J (g c - a) = 0 := by
      rw [map_sub, sub_eq_zero]
      calc Ideal.Quotient.mk J (g c) = ∑ i, c i • Ideal.Quotient.mk J (lift i) := by
            simp [g, Algebra.smul_def]
        _ = ∑ i, c i • y i := by simp [hlift]
        _ = Ideal.Quotient.mk J a := hc
    rw [Ideal.Quotient.eq_zero_iff_mem] at hdiff
    have hJeq : (J : Set A) ⊆ ((I • (⊤ : Submodule R A) : Submodule R A) : Set A) := by
      intro x hx
      refine Submodule.span_induction (fun b hb ↦ ?_) (zero_mem _)
        (fun _ _ _ _ h1 h2 ↦ add_mem h1 h2) (fun b _ _ h ↦ ?_) hx
      · rcases hb with ⟨r, hr, rfl⟩
        have : φ r = r • (1 : A) := by rw [Algebra.smul_def, mul_one]; rfl
        rw [this]; exact Submodule.smul_mem_smul hr Submodule.mem_top
      · refine Submodule.smul_induction_on h (fun r hr a' _ ↦ ?_)
          (fun _ _ h1 h2 ↦ by rw [smul_add]; exact add_mem h1 h2)
        have : b • (r • a') = r • (b * a') := by simp [Algebra.smul_def]; ring
        rw [this]; exact Submodule.smul_mem_smul hr Submodule.mem_top
    exact hJeq hdiff
  exact Module.Finite.of_surjective g (surjective_of_mkQ_comp_surjective (I := I) hmkQ)

/-- Injectivity of a finite homomorphism between domains of the same finite Krull dimension. -/
private theorem injective_of_finite_of_ringKrullDim_eq {R A : Type u} [CommRing R] [IsDomain R]
    [CommRing A] [IsDomain A] (φ : R →+* A) (d : ℕ)
    (hfin : let _ : Algebra R A := φ.toAlgebra; Module.Finite R A)
    (hR : ringKrullDim R = d) (hA : ringKrullDim A = d) :
    Function.Injective φ := by
  let _ : Algebra R A := φ.toAlgebra
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hne
  have hlt : (⊥ : Ideal R) < RingHom.ker φ := bot_lt_iff_ne_bot.mpr hne
  have hprime : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  let _ : Algebra (R ⧸ RingHom.ker φ) A := (RingHom.kerLift φ).toAlgebra
  have hfaith : FaithfulSMul (R ⧸ RingHom.ker φ) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.kerLift_injective φ)
  have hint : Algebra.IsIntegral (R ⧸ RingHom.ker φ) A := by
    have : IsScalarTower R (R ⧸ RingHom.ker φ) A :=
      IsScalarTower.of_algebraMap_eq fun r ↦ rfl
    have : Module.Finite (R ⧸ RingHom.ker φ) A := Module.Finite.of_restrictScalars_finite R _ A
    infer_instance
  have hdimQ : ringKrullDim (R ⧸ RingHom.ker φ) = d := by
    rw [← TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := R ⧸ RingHom.ker φ) (S := A),
      hA]
  have hstep := TauCeti.ringKrullDim_quotient_add_one_le_of_lt hlt
  have hbot : ringKrullDim (R ⧸ (⊥ : Ideal R)) = d := by
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R), hR]
  rw [hdimQ, hbot] at hstep
  have : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by simpa using hstep
  have : d + 1 ≤ d := by exact_mod_cast this
  omega

/-- Every nonzero element `x ∈ maximalIdeal A` of a 2-dimensional Noetherian local domain `A`
extends to a system of parameters `(x, y)` with `maximalIdeal A ^ N ≤ Ideal.span {x, y}`. -/
private theorem exists_second_param_dim_two {A : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsLocalRing A] (hdim : ringKrullDim A = 2)
    {x : A} (hx : x ∈ maximalIdeal A) (hx0 : x ≠ 0) :
    ∃ y ∈ maximalIdeal A, ∃ N : ℕ, maximalIdeal A ^ N ≤ Ideal.span {x, y} := by
  classical
  let B := A ⧸ Ideal.span {x}
  let q : A →+* B := Ideal.Quotient.mk (Ideal.span {x})
  have hspan_ne : Ideal.span {x} ≠ ⊤ :=
    ne_top_of_le_ne_top Ideal.IsPrime.ne_top' ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  let _ : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr hspan_ne
  let _ : IsLocalRing B := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have hdimB : ringKrullDim B = 1 :=
    TauCeti.ringKrullDim_quotient_span_singleton_eq_one hdim hx (mem_nonZeroDivisors_of_ne_zero hx0)
  have hfin : (minimalPrimes B).Finite := minimalPrimes.finite_of_isNoetherianRing B
  let S : Finset (Ideal B) := hfin.toFinset
  have hnotle : ∀ 𝔭 ∈ S, ¬ maximalIdeal B ≤ 𝔭 := by
    intro 𝔭 h𝔭 hle
    have hmem : 𝔭 ∈ minimalPrimes B := hfin.mem_toFinset.mp h𝔭
    have heq : 𝔭 = maximalIdeal B :=
      le_antisymm (IsLocalRing.le_maximalIdeal hmem.1.1.ne_top) hle
    subst heq
    have hle0 : ringKrullDim B ≤ 0 := by
      refine iSup_le fun l ↦ ?_
      by_contra hl
      have hlen : 1 ≤ l.length := by
        cases hl' : l.length with
        | zero => exfalso; exact hl (by simp [hl'])
        | succ _ => omega
      have h01 : l 0 < l ⟨1, by omega⟩ :=
        l.strictMono (show (0 : Fin (l.length + 1)) < ⟨1, by omega⟩ from Nat.zero_lt_one)
      have hmax : (l ⟨1, by omega⟩).asIdeal ≤ maximalIdeal B :=
        IsLocalRing.le_maximalIdeal (l ⟨1, by omega⟩).isPrime.ne_top
      have hlt : (l 0).asIdeal < maximalIdeal B := lt_of_lt_of_le h01 hmax
      exact hlt.not_ge (hmem.2 ⟨(l 0).isPrime, bot_le⟩ hlt.le)
    rw [hdimB] at hle0
    exact absurd hle0 (by decide)
  have hnsub : ¬ ((maximalIdeal B : Set B) ⊆ ⋃ 𝔭 ∈ (S : Set (Ideal B)), (𝔭 : Set B)) := by
    rw [Ideal.subset_union_prime (a := ⊤) (b := ⊤) fun 𝔭 h𝔭 _ _ ↦
      (hfin.mem_toFinset.mp h𝔭).1.1]
    push Not
    exact hnotle
  rw [Set.not_subset] at hnsub
  obtain ⟨ybar, hybar_max, hybar_not⟩ := hnsub
  obtain ⟨y, hyq⟩ := Ideal.Quotient.mk_surjective ybar
  have hy_max : y ∈ maximalIdeal A := by
    by_contra hnu
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hnu
    have hunit : IsUnit ybar := hyq ▸ hnu.map q
    exact (IsLocalRing.mem_maximalIdeal ybar).mp hybar_max hunit
  have hrad : maximalIdeal A ≤ (Ideal.span {x, y}).radical := by
    rw [Ideal.radical_eq_sInf, le_sInf_iff]
    rintro 𝔮 ⟨hxy_le, h𝔮_prime⟩
    have hx𝔮 : Ideal.span {x} ≤ 𝔮 :=
      (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert x {y}))).trans hxy_le
    let 𝔮' : Ideal B := 𝔮.map q
    have h𝔮'_prime : 𝔮'.IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
    obtain ⟨𝔭', h𝔭'_min, h𝔭'_le⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := 𝔮') bot_le
    have hybar_mem : ybar ∈ 𝔮' := by
      rw [← hyq]; exact Ideal.mem_map_of_mem q (hxy_le (Ideal.subset_span (by simp)))
    have hybar_nmem : ybar ∉ 𝔭' := fun h ↦
      hybar_not (Set.mem_biUnion (hfin.mem_toFinset.mpr h𝔭'_min) h)
    have hlt1 : 𝔭' < 𝔮' := lt_of_le_of_ne h𝔭'_le fun heq ↦ hybar_nmem (heq ▸ hybar_mem)
    have h𝔮'_eq : 𝔮' = maximalIdeal B := by
      by_contra hne
      have hlt2 : 𝔮' < maximalIdeal B :=
        lt_of_le_of_ne (IsLocalRing.le_maximalIdeal h𝔮'_prime.ne_top) hne
      let c : LTSeries (PrimeSpectrum B) :=
        { length := 2
          toFun := ![⟨𝔭', h𝔭'_min.1.1⟩, ⟨𝔮', h𝔮'_prime⟩, ⟨maximalIdeal B, inferInstance⟩]
          step := fun i ↦ by fin_cases i <;> assumption }
      have h2 : (2 : WithBot ℕ∞) ≤ ringKrullDim B :=
        le_iSup (fun s : LTSeries _ ↦ (s.length : WithBot ℕ∞)) c
      rw [hdimB] at h2
      exact absurd h2 (by decide)
    intro a ha
    have ha' : q a ∈ 𝔮' := by
      rw [h𝔮'_eq, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective b
      have h1 : a * b₀ - 1 ∈ Ideal.span {x} := by
        rw [← Ideal.Quotient.eq, map_mul, map_one]; exact hb
      have h2 : a * b₀ - 1 ∈ maximalIdeal A :=
        (Ideal.span_singleton_le_iff_mem _).mpr hx h1
      have h3 : (1 : A) = a * b₀ - (a * b₀ - 1) := by ring
      have h1mem : (1 : A) ∈ maximalIdeal A := by
        rw [h3]; exact sub_mem (Ideal.mul_mem_right b₀ _ ha) h2
      exact Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
    rw [Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective] at ha'
    obtain ⟨a', ha'𝔮, hqa⟩ := ha'
    have hdiff : a - a' ∈ 𝔮 := hx𝔮 (Ideal.Quotient.eq.mp hqa.symm)
    have : a = a' + (a - a') := by ring
    rw [this]; exact add_mem ha'𝔮 hdiff
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg_radical hrad (IsNoetherian.noetherian _)
  exact ⟨y, hy_max, N, hN⟩

/-- **Mixed-characteristic separating Cohen normalization in dimension 2**: every complete
Noetherian local domain `A` of Krull dimension `2` with `ringChar A ≠ ringChar (ResidueField A)`
(mixed characteristic `(0, p)`) admits a finite injective local homomorphism `φ : R →+* A` from a
2-dimensional complete regular local ring `R` which is surjective on residue fields and induces a
separable extension on fraction fields. -/
theorem exists_separating_cohen_normalization_mixed_char_dim_two
    (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    (hdim : ringKrullDim A = 2)
    (hne : ringChar A ≠ ringChar (ResidueField A)) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsNoetherianRing R)
      (_ : IsLocalRing R) (_ : IsRegularLocalRing R)
      (_ : IsAdicComplete (maximalIdeal R) R)
      (φ : R →+* A) (hφ : Function.Injective φ),
      IsLocalHom φ ∧
      Function.Surjective ((residue A).comp φ) ∧
      ringKrullDim R = 2 ∧
      (let _ : Algebra R A := φ.toAlgebra; Module.Finite R A) ∧
      (let _ := (IsFractionRing.map (K := FractionRing R) (L := FractionRing A) hφ).toAlgebra
       Algebra.IsSeparable (FractionRing R) (FractionRing A)) := by
  obtain h0 | ⟨p, hp, hkp⟩ := CharP.exists' (ResidueField A)
  · -- Residue field has char 0, forcing `CharZero A` and contradicting `hne`.
    exfalso
    have _ : CharZero (ResidueField A) := CharP.charP_to_charZero (ResidueField A)
    have _ : CharZero A := ⟨fun m n hmn ↦ by
      have hres : (m : ResidueField A) = (n : ResidueField A) := by
        simpa [map_natCast] using congrArg (residue A) hmn
      exact Nat.cast_injective hres⟩
    exact hne ((ringChar.eq_zero).trans (ringChar.eq_zero).symm)
  · have hpA : (p : A) ≠ 0 := by
      intro hp0
      have _ : CharP A p := ⟨fun n ↦
        ⟨fun hn ↦ (CharP.cast_eq_zero_iff (ResidueField A) p n).mp
            (by rw [← map_natCast (residue A), hn, map_zero]),
          fun ⟨m, hm⟩ ↦ by rw [hm, Nat.cast_mul, hp0, zero_mul]⟩⟩
      exact hne ((ringChar.eq A p).trans (ringChar.eq (ResidueField A) p).symm)
    -- Since `A` is a domain and `ringChar A ≠ p`, `A` has characteristic `0`.
    have _ : CharZero A := by
      obtain hA0 | ⟨q, hq_prime, hAq⟩ := CharP.exists' A
      · exact CharP.charP_to_charZero A
      · exfalso
        have hq_res : (q : ResidueField A) = 0 := by
          rw [← map_natCast (residue A), CharP.cast_eq_zero A q, map_zero]
        have hp_dvd_q : p ∣ q := (CharP.cast_eq_zero_iff (ResidueField A) p q).mp hq_res
        have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp.out hq_prime.out).mp hp_dvd_q
        rw [← hpeq] at hAq
        exact hpA (CharP.cast_eq_zero A p)
    have hp_max : (p : A) ∈ maximalIdeal A := by
      rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
    obtain ⟨y, hy_max, N, hN⟩ := exists_second_param_dim_two hdim hp_max hpA
    let k := ResidueField A
    obtain ⟨ψ, hψ_loc, hψ_res⟩ := exists_cohenRing_hom (k := k) (p := p) (A := A) (RingHom.id k)
    let R := PowerSeries (CohenRing k p)
    let φ : R →+* A := powerSeriesLift ψ hy_max
    have hφ_loc : IsLocalHom φ := isLocalHom_powerSeriesLift ψ hy_max
    have hφ_surj : Function.Surjective ((residue A).comp φ) := fun α ↦ by
      obtain ⟨c, hc⟩ := cohenResidue_surjective k p α
      refine ⟨PowerSeries.C c, ?_⟩
      change residue A (powerSeriesLift ψ hy_max (PowerSeries.C c)) = α
      rw [powerSeriesLift_C]
      have := RingHom.congr_fun hψ_res c
      simpa [hc] using this
    have hp_irr : Irreducible (p : CohenRing k p) :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (maximalIdeal_cohenRing k p)
    have hmaxR : maximalIdeal R = Ideal.span {PowerSeries.C (p : CohenRing k p), PowerSeries.X} :=
      TauCeti.PowerSeries.maximalIdeal_eq_span_C_X (hϖ := hp_irr)
    have hpow : maximalIdeal A ^ N ≤ (maximalIdeal R).map φ := by
      refine hN.trans ?_
      rw [hmaxR, Ideal.map_span]
      refine Ideal.span_mono ?_
      rintro _ (rfl | rfl)
      · refine ⟨PowerSeries.C (p : CohenRing k p), Set.mem_insert _ _, ?_⟩
        change powerSeriesLift ψ hy_max (PowerSeries.C (p : CohenRing k p)) = (p : A)
        rw [powerSeriesLift_C, map_natCast]
      · refine ⟨PowerSeries.X, Set.mem_insert_of_mem _ rfl, ?_⟩
        exact powerSeriesLift_X ψ hy_max
    have hfin : let _ : Algebra R A := φ.toAlgebra; Module.Finite R A :=
      module_finite_of_surjective_residue_of_pow_le φ hφ_surj hpow
    have hdimR : ringKrullDim R = 2 :=
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing (R := CohenRing k p)
    have hinj : Function.Injective φ :=
      injective_of_finite_of_ringKrullDim_eq φ 2 hfin hdimR hdim
    have _ : CharZero R := ⟨fun m n h ↦
      Nat.cast_injective (R := A) (by simpa [map_natCast] using congrArg φ h)⟩
    have _ : CharZero (FractionRing R) :=
      charZero_of_injective_algebraMap (IsFractionRing.injective R (FractionRing R))
    refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, φ, hinj, hφ_loc, hφ_surj, hdimR, hfin, ?_⟩
    let _ : Algebra (FractionRing R) (FractionRing A) :=
      (IsFractionRing.map (K := FractionRing R) (L := FractionRing A) hinj).toAlgebra
    have _ : FiniteDimensional (FractionRing R) (FractionRing A) :=
      finiteDimensional_fractionRing_of_finite φ hinj hfin
    have _ : PerfectField (FractionRing R) := PerfectField.ofCharZero
    exact ⟨fun x ↦ PerfectField.separable_of_irreducible (minpoly.irreducible
      ((Algebra.IsIntegral.of_finite (FractionRing R) (FractionRing A)).isIntegral x))⟩

end MixedCharCohen

end AlgebraicGeometry
