/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Normalization.Nagata
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Excellence
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Topology.KrullDimension
public import TauCeti.RingTheory.Japanese
public import TauCeti.RingTheory.Nagata
public import TauCeti.RingTheory.RegularLocalRing.GRing

import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CohenNormalization
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfaceGlue
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.LocalizationLocalization
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.DedekindDomain.IntegralClosure
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.RingTheory.Ideal.GoingDown
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.RingTheory.Ideal.Quotient.Colon
import TauCeti.RingTheory.IntegralClosure.NormalizationFinite
import TauCeti.RingTheory.IntegralClosure.Transfer
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.KrullDimension.LocalRing
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
import TauCeti.RingTheory.Localization.AsSubring
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.DimensionTwo
import TauCeti.RingTheory.RegularLocalRing.Locus
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.RingTheory.SerreCondition.Normal

/-!
# Excellent Rings and Schemes of Dimension at Most Two are Nagata

This module proves Grothendieck's theorem that every excellent commutative ring of Krull dimension
at most `2` is Nagata, and deduces that every Noetherian excellent scheme of topological Krull
dimension at most `2` is a Nagata scheme, across all characteristics and with arbitrary (possibly
imperfect) residue fields:

1. `TauCeti.Excellence.isJapanese_of_isAdicComplete_dim_le_one`: every complete Noetherian local
   domain of Krull dimension at most `1` is Japanese (via Krull–Akizuki and complete Nakayama).
2. `TauCeti.Excellence.isN1_of_isAdicComplete_dim_le_two`: every complete Noetherian local domain
   of Krull dimension at most `2` is N-1 (via Cohen Noether normalization over a 2-dimensional
   complete regular local ring, height-one localization intersection, valuation filtration,
   Japanese property of the 1-dimensional quotient `R ⧸ (X)`, and complete Nakayama).
3. `TauCeti.Excellence.isN1_of_isLocalRing_isGRing_dim_le_two`: every Noetherian local G-domain of
   Krull dimension at most `2` is N-1 (via reducedness of the completion, minimal-prime
   decomposition, and faithfully flat descent of module finiteness).
4. `TauCeti.Excellence.isJapanese_of_isExcellentRing_dim_le_two`: every excellent domain of Krull
   dimension at most `2` is Japanese (via openness of the regular locus, the N-1 local criterion,
   and finite excellence permanence).
5. `AlgebraicGeometry.isNagata_of_isExcellentRing_dim_le_two` and
   `AlgebraicGeometry.isNagataScheme_of_isExcellentScheme_dim_le_two`: every excellent ring
   (respectively Noetherian excellent scheme) of Krull dimension at most `2` is Nagata.
-/

public section

universe u v w

open IsLocalRing Polynomial TensorProduct
open scoped nonZeroDivisors
open TauCeti TauCeti.Excellence TauCeti.Ring

namespace TauCeti.Excellence

/-! ### Section 1: One-Dimensional Complete Noetherian Local Domains are Japanese -/

section CompleteDimOne

/-- Complete Nakayama finiteness for a principal ideal `(x)`: if `R` is `(x)`-adically complete,
`M` is `(x)`-adically Hausdorff, and `M ⧸ (x)M` is a finite `R`-module, then `M` is a finite
`R`-module. -/
private theorem module_finite_of_finite_quotient_span_singleton {R : Type u} {M : Type v}
    [CommRing R] [AddCommGroup M] [Module R M] {x : R}
    [IsAdicComplete (Ideal.span {x}) R] [IsHausdorff (Ideal.span {x}) M]
    (hfin : Module.Finite R (M ⧸ (Ideal.span {x} • (⊤ : Submodule R M)))) :
    Module.Finite R M := by
  let I : Ideal R := Ideal.span {x}
  let q := (I • (⊤ : Submodule R M)).mkQ
  obtain ⟨m, y, hy⟩ := Module.Finite.exists_fin (R := R) (M := M ⧸ (I • (⊤ : Submodule R M)))
  choose lift hlift using fun i : Fin m ↦ Submodule.Quotient.mk_surjective _ (y i)
  let g : (Fin m → R) →ₗ[R] M :=
    { toFun := fun c ↦ ∑ i, c i • lift i
      map_add' := fun c d ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [mul_smul, Finset.smul_sum] }
  have : IsPrecomplete I (Fin m → R) := IsPrecomplete.of_finite I (Fin m → R)
  have hmkQ : Function.Surjective (q.comp g) := by
    intro z
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hmem : Submodule.Quotient.mk a ∈ Submodule.span R (Set.range y) := by
      rw [hy]; exact Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c, ?_⟩
    calc q (g c) = ∑ i, c i • q (lift i) := by simp [g, map_sum, map_smul]
      _ = ∑ i, c i • y i := by simp [q, hlift]
      _ = Submodule.Quotient.mk a := hc
  exact Module.Finite.of_surjective g (surjective_of_mkQ_comp_surjective (I := I) hmkQ)

/-- Every complete Noetherian local domain of Krull dimension at most `1` is Japanese. -/
theorem isJapanese_of_isAdicComplete_dim_le_one (A : Type u) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    (hdim : ringKrullDim A ≤ 1) : IsJapanese A := by
  by_cases hbot : maximalIdeal A = ⊥
  · have hfield : IsField A := (IsLocalRing.isField_iff_maximalIdeal_eq).mpr hbot
    let _ : Field A := hfield.toField
    infer_instance
  · obtain ⟨y, hy_max, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr hdim
    have : IsAdicComplete (Ideal.span {y}) A := IsAdicComplete.span_singleton_of_mem hy_max
    refine ⟨fun L _ _ _ _ _ ↦ ?_⟩
    let B := integralClosure A L
    have : IsNoetherianRing B := TauCeti.integralClosure.isNoetherianRing (FractionRing A)
    have : Algebra.IsIntegral A B := IsIntegralClosure.isIntegral_algebra A L
    have hinj : Function.Injective ((Algebra.linearMap B L).restrictScalars A) :=
      Subtype.val_injective
    have hfl : IsFiniteLength A (B ⧸ LinearMap.range (LinearMap.lsmul A B y)) := by
      have hfl' := TauCeti.isFiniteLength_quotient_lsmul (K := FractionRing A)
        (LinearMap.range ((Algebra.linearMap B L).restrictScalars A)) y hy0
      let e := LinearEquiv.ofInjective ((Algebra.linearMap B L).restrictScalars A) hinj
      exact Module.length_ne_top_iff.mp (by
        rw [TauCeti.length_quotient_lsmul_congr e y]
        exact Module.length_ne_top_iff.mpr hfl')
    have : IsNoetherian A (B ⧸ LinearMap.range (LinearMap.lsmul A B y)) :=
      (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
    have hsmul_eq : (Ideal.span {y} • (⊤ : Submodule A B) : Submodule A B) =
        LinearMap.range (LinearMap.lsmul A B y) := by
      ext b
      simp only [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists,
        Submodule.mem_top, true_and, LinearMap.mem_range, LinearMap.lsmul_apply]
    have hfinQ : Module.Finite A (B ⧸ (Ideal.span {y} • (⊤ : Submodule A B))) := by
      rw [hsmul_eq]
      exact Module.finite_def.mpr (IsNoetherian.noetherian ⊤)
    have hspan_ne_top : Ideal.span {algebraMap A B y} ≠ ⊤ := by
      have : FaithfulSMul A B :=
        (faithfulSMul_iff_algebraMap_injective A B).mpr fun a₁ a₂ h ↦
          IsFractionRing.injective A (FractionRing A)
            ((algebraMap (FractionRing A) L).injective (by
              have hval := congrArg Subtype.val h
              simpa [IsScalarTower.algebraMap_apply A (FractionRing A) L] using hval))
      obtain ⟨Q, hQ_prime, hQ_over⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := B) (maximalIdeal A)
          (by simp)
      refine ne_top_of_le_ne_top hQ_prime.ne_top ?_
      rw [Ideal.span_singleton_le_iff_mem]
      have hmem : y ∈ Q.under A := hQ_over.symm ▸ hy_max
      exact hmem
    have hHausB : IsHausdorff (Ideal.span {algebraMap A B y}) B :=
      IsHausdorff.of_isDomain _ hspan_ne_top
    have hmap_eq : (Ideal.span {y}).map (algebraMap A B) = Ideal.span {algebraMap A B y} := by
      rw [Ideal.map_span, Set.image_singleton]
    have : IsHausdorff (Ideal.span {y}) B :=
      (IsHausdorff.map_algebraMap_iff (I := Ideal.span {y}) (S := B) (M := B)).mp
        (hmap_eq ▸ hHausB)
    exact module_finite_of_finite_quotient_span_singleton (x := y) hfinQ

end CompleteDimOne

/-! ### Section 2: Two-Dimensional Complete Noetherian Local Domains are N-1 -/

section CompleteDimTwo

/-- In a Noetherian integrally closed domain `R`, an element `z ∈ K = FractionRing R` belonging to
`R_P` for every height-1 prime `P` belongs to `R`. -/
private theorem mem_range_of_forall_height_one {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] (K : Type v) [Field K] [Algebra R K]
    [IsFractionRing R K] {z : K}
    (hz : ∀ (p : Ideal R) [p.IsPrime], p.height = 1 →
      z ∈ Localization.subalgebra.ofField K p.primeCompl p.primeCompl_le_nonZeroDivisors) :
    z ∈ (algebraMap R K).range := by
  have hS2 : Module.SatisfiesSerreS 2 R R :=
    TauCeti.satisfiesSerreS_two_of_forall_isIntegrallyClosed fun p _ ↦
      ⟨inferInstance,
        isIntegrallyClosed_of_isLocalization _ p.primeCompl p.primeCompl_le_nonZeroDivisors⟩
  obtain ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective R⁰ z
  by_cases hab : a ∈ Ideal.span {b}
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hab
    exact ⟨r, by rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, hr]⟩
  · exfalso
    obtain ⟨P, hPass, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R
      (Ideal.Quotient.mk (Ideal.span {b}) a) (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
    have : P.IsPrime := hPass.isPrime
    have hP1 : P.height = 1 :=
      hS2.height_eq_one_of_isAssociatedPrime_quotient_span_singleton hb hPass
    have hmem := hz P hP1
    rw [Localization.subalgebra.mem_ofField_iff_exists_mul_mem_range] at hmem
    obtain ⟨s, hs, r, hr⟩ := hmem
    have hsa : s * a ∈ Ideal.span {b} := by
      refine Ideal.mem_span_singleton'.mpr ⟨r, ?_⟩
      apply IsFractionRing.injective R K
      rw [map_mul, map_mul, hr]
      have hspec : algebraMap R K b * IsLocalization.mk' K a ⟨b, hb⟩ = algebraMap R K a := by
        rw [mul_comm, IsLocalization.mk'_spec]
      calc algebraMap R K s * IsLocalization.mk' K a ⟨b, hb⟩ * algebraMap R K b
          = algebraMap R K s * (algebraMap R K b * IsLocalization.mk' K a ⟨b, hb⟩) := by ring
        _ = algebraMap R K s * algebraMap R K a := by rw [hspec]
    exact hs (hle (TauCeti.Ideal.Quotient.mem_colon_singleton_mk.mpr hsa))

/-- An element `x` of an algebraic field extension `L / K` of the fraction field `K` of a
Noetherian integrally closed domain `R` is integral over `R` as soon as it is integral over every
height-1 localization `R_p ⊆ K`. -/
private theorem isIntegral_of_forall_height_one {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] (K : Type v) (L : Type w) [Field K] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    {x : L} (hx_alg : IsIntegral K x)
    (hx : ∀ (p : Ideal R) [p.IsPrime], p.height = 1 →
      IsIntegral (Localization.subalgebra.ofField K p.primeCompl p.primeCompl_le_nonZeroDivisors)
        x) :
    IsIntegral R x := by
  let f : K[X] := minpoly K x
  have hcoeff : ∀ n : ℕ, f.coeff n ∈ Set.range (algebraMap R K) := fun n ↦ by
    refine mem_range_of_forall_height_one K fun p _ hp1 ↦ ?_
    let Rp := Localization.subalgebra.ofField K p.primeCompl p.primeCompl_le_nonZeroDivisors
    have : IsIntegrallyClosed Rp :=
      isIntegrallyClosed_of_isLocalization Rp p.primeCompl p.primeCompl_le_nonZeroDivisors
    have hxp : IsIntegral Rp x := hx p hp1
    have hmin : f = (minpoly Rp x).map (algebraMap Rp K) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' K hxp
    rw [hmin, Polynomial.coeff_map]
    exact ((minpoly Rp x).coeff n).2
  have hlifts : f ∈ Polynomial.lifts (algebraMap R K) :=
    (Polynomial.lifts_iff_coeff_lifts f).mpr hcoeff
  obtain ⟨g, hg_map, _, hg_monic⟩ := lifts_and_degree_eq_and_monic hlifts (minpoly.monic hx_alg)
  refine ⟨g, hg_monic, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map]
  have hmap : g.map (algebraMap R L) = f.map (algebraMap K L) := by
    rw [← hg_map, Polynomial.map_map, ← IsScalarTower.algebraMap_eq R K L]
  rw [hmap, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
  exact minpoly.aeval K x

/-- In a Dedekind domain `S` with finitely many height-1 primes, for any `w` and `k : ℕ`, there
exists `s₀ ∈ S` with `w.intValuation s₀ = exp (-k)` and `w'.intValuation s₀ = 1` for `w' ≠ w`. -/
private theorem exists_intValuation_eq_exp_neg_and_one {S : Type*} [CommRing S]
    [IsDedekindDomain S] [Finite (IsDedekindDomain.HeightOneSpectrum S)]
    (w : IsDedekindDomain.HeightOneSpectrum S) (k : ℕ) :
    ∃ s₀ : S, w.intValuation s₀ = WithZero.exp (-(k : ℤ)) ∧
      ∀ w' : IsDedekindDomain.HeightOneSpectrum S, w' ≠ w → w'.intValuation s₀ = 1 := by
  classical
  let _ : Fintype (IsDedekindDomain.HeightOneSpectrum S) := Fintype.ofFinite _
  have hlt : w.asIdeal ^ 2 < w.asIdeal :=
    Ideal.pow_lt_self w.asIdeal w.ne_bot w.isPrime.ne_top 2 le_rfl
  obtain ⟨π, hπ_mem, hπ_not2⟩ := IsConcreteLE.exists_of_lt hlt
  have hπ_val : w.intValuation π = WithZero.exp (-1 : ℤ) := by
    have h1 : w.intValuation π ≤ WithZero.exp (-(1 : ℕ) : ℤ) :=
      (w.intValuation_le_pow_iff_mem π 1).mpr (by rwa [pow_one])
    have h2 : ¬ w.intValuation π ≤ WithZero.exp (-(2 : ℕ) : ℤ) :=
      mt (w.intValuation_le_pow_iff_mem π 2).mp hπ_not2
    have hπ0 : π ≠ 0 := fun h0 ↦ hπ_not2 (h0 ▸ zero_mem _)
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp (w.intValuation_ne_zero π hπ0)
    have hm' : WithZero.exp (Multiplicative.toAdd m) = w.intValuation π := hm
    rw [← hm'] at h1 h2 ⊢
    have h1' : Multiplicative.toAdd m ≤ (-1 : ℤ) := WithZero.exp_le_exp.mp h1
    have h2' : ¬ Multiplicative.toAdd m ≤ (-2 : ℤ) := mt WithZero.exp_le_exp.mpr h2
    congr 1
    omega
  let I : IsDedekindDomain.HeightOneSpectrum S → Ideal S :=
    fun w' ↦ if w' = w then w.asIdeal ^ (k + 1) else w'.asIdeal
  have hcop : Pairwise fun w₁ w₂ ↦ IsCoprime (I w₁) (I w₂) := by
    intro w₁ w₂ hne
    have hcop_base : IsCoprime w₁.asIdeal w₂.asIdeal :=
      Ideal.isCoprime_iff_sup_eq.mpr
        (w₁.isMaximal.coprime_of_ne w₂.isMaximal
          (fun h ↦ hne (IsDedekindDomain.HeightOneSpectrum.ext h)))
    dsimp only [I]
    split_ifs with h1 h2 h2
    · exact absurd (h1.trans h2.symm) hne
    · subst h1; exact hcop_base.pow_left
    · subst h2; exact hcop_base.pow_right
    · exact hcop_base
  let target : ∀ w', S ⧸ I w' := fun w' ↦
    if w' = w then Ideal.Quotient.mk (I w') (π ^ k) else Ideal.Quotient.mk (I w') 1
  obtain ⟨q, hq⟩ := (Ideal.quotientInfRingEquivPiQuotient I hcop).surjective target
  obtain ⟨s₀, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨s₀, ?_, ?_⟩
  · have hmod : Ideal.Quotient.mk (I w) s₀ = Ideal.Quotient.mk (I w) (π ^ k) := by
      have := congrFun hq w
      simpa [Ideal.quotientInfRingEquivPiQuotient_mk_apply, target] using this
    have hdiff : s₀ - π ^ k ∈ w.asIdeal ^ (k + 1) := by
      have := Ideal.Quotient.eq.mp hmod
      simpa [I] using this
    have hle : w.intValuation (s₀ - π ^ k) ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ)) :=
      (w.intValuation_le_pow_iff_mem _ _).mpr hdiff
    have hπk : w.intValuation (π ^ k) = WithZero.exp (-(k : ℤ)) := by
      rw [map_pow, hπ_val, ← WithZero.exp_nsmul]
      simp
    have hlt' : w.intValuation (s₀ - π ^ k) < w.intValuation (π ^ k) := by
      rw [hπk]
      exact lt_of_le_of_lt hle (WithZero.exp_lt_exp.mpr (by omega))
    have heq : s₀ = (s₀ - π ^ k) + π ^ k := by ring
    rw [heq, Valuation.map_add_eq_of_lt_right _ hlt', hπk]
  · intro w' hw'
    have hmod : Ideal.Quotient.mk (I w') s₀ = Ideal.Quotient.mk (I w') 1 := by
      have := congrFun hq w'
      simpa [Ideal.quotientInfRingEquivPiQuotient_mk_apply, target, hw'] using this
    have hdiff : s₀ - 1 ∈ w'.asIdeal := by
      have := Ideal.Quotient.eq.mp hmod
      simpa [I, hw'] using this
    rw [w'.intValuation_eq_one_iff]
    intro hs_mem
    have h1 : (1 : S) ∈ w'.asIdeal := by
      have : (1 : S) = s₀ - (s₀ - 1) := by ring
      rw [this]; exact sub_mem hs_mem hdiff
    exact w'.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- For a nonzero element `u` of a domain `D` integral over `R`, there exist `0 ≠ r₀ ∈ R` and
`c₀ ∈ D` integral over `R` such that `algebraMap R D r₀ = u * c₀`. -/
private theorem exists_mul_eq_algebraMap_ne_zero {R : Type u} {D : Type v} [CommRing R] [IsDomain R]
    [CommRing D] [IsDomain D] [Algebra R D] {u : D} (hu0 : u ≠ 0) (hu : IsIntegral R u) :
    ∃ (r₀ : R) (c₀ : D), r₀ ≠ 0 ∧ IsIntegral R c₀ ∧ algebraMap R D r₀ = u * c₀ := by
  classical
  have hex : ∃ n : ℕ, ∃ p : R[X], p.Monic ∧ p.natDegree = n ∧ Polynomial.aeval u p = 0 := by
    obtain ⟨p, hp_monic, hp_eval⟩ := hu
    exact ⟨p.natDegree, p, hp_monic, rfl, hp_eval⟩
  let n := Nat.find hex
  obtain ⟨p, hp_monic, hp_deg, hp_eval⟩ := Nat.find_spec hex
  have hp0 : p.coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0
    have hq_monic : q.Monic := Polynomial.monic_X.of_mul_monic_left (hq ▸ hp_monic)
    have hq_eval : Polynomial.aeval u q = 0 :=
      (mul_eq_zero.mp (by simpa [hq, map_mul, Polynomial.aeval_X] using hp_eval)).resolve_left hu0
    have hq_deg : q.natDegree < n := by
      have h1 : p.natDegree = 1 + q.natDegree := by
        rw [hq, Polynomial.natDegree_mul Polynomial.X_ne_zero hq_monic.ne_zero,
          Polynomial.natDegree_X]
      omega
    exact Nat.find_min hex hq_deg ⟨q, hq_monic, rfl, hq_eval⟩
  let q : R[X] := Polynomial.divX p
  have hp_eq : p = Polynomial.X * q + Polynomial.C (p.coeff 0) := by simp [q]
  have hrel : u * Polynomial.aeval u q + algebraMap R D (p.coeff 0) = 0 := by
    have := congrArg (Polynomial.aeval u) hp_eq
    simpa [hp_eval, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] using this.symm
  refine ⟨-(p.coeff 0), Polynomial.aeval u q, neg_ne_zero.mpr hp0, ?_, ?_⟩
  · exact IsIntegral.of_mem_of_fg _ hu.fg_adjoin_singleton _
      (Polynomial.aeval_mem_adjoin_singleton R u)
  · rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left hrel).symm

/-- In a Noetherian domain `R`, every nonzero element `r₀` factors as `X ^ s * g` with
`g ∉ Ideal.span {X}` for any nonunit `X : R`. -/
private theorem exists_pow_mul_notMem_span {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] {X r₀ : R} (hX : Ideal.span {X} ≠ ⊤) (hr₀ : r₀ ≠ 0) :
    ∃ (s : ℕ) (g : R), g ∉ Ideal.span {X} ∧ r₀ = X ^ s * g := by
  classical
  have hHaus : IsHausdorff (Ideal.span {X}) R := IsHausdorff.of_isDomain _ hX
  have hnot_all : ∃ n : ℕ, r₀ ∉ Ideal.span {X} ^ n := by
    by_contra hall
    push Not at hall
    apply hr₀
    refine hHaus.haus' r₀ fun n ↦ ?_
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    exact hall n
  let m := Nat.find hnot_all
  have hm_not : r₀ ∉ Ideal.span {X} ^ m := Nat.find_spec hnot_all
  have hm_pos : 0 < m := by
    by_contra hm0
    have : m = 0 := by omega
    rw [this, pow_zero, Ideal.one_eq_top] at hm_not
    exact hm_not Submodule.mem_top
  let s := m - 1
  have hms : s + 1 = m := by omega
  have hr_mem : r₀ ∈ Ideal.span {X} ^ s := by
    by_contra hns
    exact Nat.find_min hnot_all (show s < m by omega) hns
  rw [Ideal.span_singleton_pow] at hr_mem
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hr_mem
  refine ⟨s, g, ?_, by rw [mul_comm, hg]⟩
  intro hgX
  obtain ⟨g', hg'⟩ := Ideal.mem_span_singleton'.mp hgX
  apply hm_not
  rw [← hms, Ideal.span_singleton_pow]
  refine Ideal.mem_span_singleton'.mpr ⟨g', ?_⟩
  rw [← hg, ← hg', pow_succ]
  ring

/-- If `p₀ = (X)` and `p` are distinct height-1 primes of `R`, then `X ∉ p`. -/
private theorem notMem_of_height_eq_one_ne {R : Type u} [CommRing R] {X : R}
    [(Ideal.span {X}).IsPrime] {p : Ideal R} [p.IsPrime] (hp₀ : (Ideal.span {X}).height = 1)
    (hp1 : p.height = 1) (hne : p ≠ Ideal.span {X}) : X ∉ p := fun hXp ↦ by
  have hlt : Ideal.span {X} < p := lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem p).mpr hXp)
    (Ne.symm hne)
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [hp₀, hp1] at h1
  exact absurd h1 (by decide)

/-- If `M : ℕ → Submodule R C'` is an antitone filtration with `M 0 = ⊤` and every successive
quotient `M k / M (k + 1)` is a finite `R`-module, then `C' ⧸ M k` is a finite `R`-module for
every `k`. -/
private theorem module_finite_quotient_of_filtration {R : Type u} {C' : Type v} [CommRing R]
    [AddCommGroup C'] [Module R C'] (M : ℕ → Submodule R C') (h0 : M 0 = ⊤)
    (hanti : ∀ k, M (k + 1) ≤ M k)
    (hstep : ∀ k, Module.Finite R (↥(M k) ⧸ (M (k + 1)).comap (M k).subtype)) :
    ∀ k, Module.Finite R (C' ⧸ M k) := by
  intro k
  induction k with
  | zero =>
    rw [h0]
    have : Subsingleton (C' ⧸ (⊤ : Submodule R C')) := Submodule.Quotient.subsingleton_iff.mpr rfl
    infer_instance
  | succ k ih =>
    let N : Submodule R (C' ⧸ M (k + 1)) := (M k).map (M (k + 1)).mkQ
    have hN_fin : Module.Finite R N := by
      let f : ↥(M k) →ₗ[R] C' ⧸ M (k + 1) := (M (k + 1)).mkQ.comp (M k).subtype
      have hkerf : LinearMap.ker f = (M (k + 1)).comap (M k).subtype := by
        ext u; simp [f, Submodule.Quotient.mk_eq_zero]
      have hrng : LinearMap.range f = N := by
        ext y; simp [f, N]
      have := hstep k
      have : Module.Finite R (↥(M k) ⧸ LinearMap.ker f) :=
        Module.Finite.equiv (Submodule.quotEquivOfEq _ _ hkerf.symm)
      have : Module.Finite R (LinearMap.range f) := Module.Finite.equiv f.quotKerEquivRange
      exact Module.Finite.equiv (LinearEquiv.ofEq _ _ hrng)
    have hQ_fin : Module.Finite R ((C' ⧸ M (k + 1)) ⧸ N) := by
      let q : (C' ⧸ M (k + 1)) →ₗ[R] (C' ⧸ M k) := Submodule.factor (hanti k)
      have hq_surj : Function.Surjective q := Submodule.factor_surjective (hanti k)
      have hkerq : LinearMap.ker q = N := by
        ext y
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        change q ((M (k + 1)).mkQ u) = 0 ↔ (M (k + 1)).mkQ u ∈ N
        rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        simp only [N, Submodule.mem_map, Submodule.mkQ_apply]
        constructor
        · intro hu; exact ⟨u, hu, rfl⟩
        · rintro ⟨v, hv, hvu⟩
          have hdiff : v - u ∈ M (k + 1) := (Submodule.Quotient.eq (M (k + 1))).mp hvu
          have : u = v - (v - u) := by abel
          rw [this]; exact sub_mem hv (hanti k hdiff)
      exact Module.Finite.equiv ((Submodule.quotEquivOfEq _ _ hkerq.symm).trans
        (q.quotKerEquivOfSurjective hq_surj)).symm
    exact Module.Finite.of_submodule_quotient N

/-- Given a DVR localization `R₀ = R_{(X)}` and an integral closure `S` of `R₀` in a finite
extension `L / K` with `Rbar = R ⧸ (X)` Japanese, for every height-1 prime `w` of `S` lying over
`maximalIdeal R₀`, the integral closure of `Rbar` in `S ⧸ w` is a finite `R`-module. -/
private theorem finite_integralClosure_residue_of_japanese {R : Type u} {K L : Type v}
    (R₀ : Type u) (S : Type v) [CommRing R]
    {X : R} (hX0 : X ≠ 0) [(Ideal.span {X}).IsPrime]
    (hRbar_jap : IsJapanese (R ⧸ Ideal.span {X}))
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [CommRing R₀] [IsDomain R₀] [IsDiscreteValuationRing R₀]
    [Algebra R R₀] [IsLocalization (Ideal.span {X}).primeCompl R₀]
    [Algebra R₀ K] [IsScalarTower R R₀ K] [IsFractionRing R₀ K]
    [Algebra R₀ L] [IsScalarTower R₀ K L]
    [CommRing S] [IsDedekindDomain S]
    [Algebra R₀ S] [Algebra R S] [Algebra S L]
    [IsScalarTower R R₀ S] [IsScalarTower R₀ S L]
    [IsIntegralClosure S R₀ L]
    (w : IsDedekindDomain.HeightOneSpectrum S) (hw : w.asIdeal.LiesOver (maximalIdeal R₀))
    (hxS_mem : algebraMap R S X ∈ w.asIdeal)
    [Algebra (R ⧸ Ideal.span {X}) (S ⧸ w.asIdeal)]
    [IsScalarTower R (R ⧸ Ideal.span {X}) (S ⧸ w.asIdeal)] :
    Module.Finite R (integralClosure (R ⧸ Ideal.span {X}) (S ⧸ w.asIdeal)) := by
  let p₀ : Ideal R := Ideal.span {X}
  let Rbar := R ⧸ p₀
  let _ : Field (S ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  let κ₀ := IsLocalRing.ResidueField R₀
  have hcomap_R₀ : w.asIdeal.comap (algebraMap R₀ S) = maximalIdeal R₀ := hw.over.symm
  let φκ : κ₀ →+* S ⧸ w.asIdeal :=
    Ideal.Quotient.lift (maximalIdeal R₀) (algebraMap R₀ (S ⧸ w.asIdeal)) fun a ha ↦ by
      rw [IsScalarTower.algebraMap_apply R₀ S (S ⧸ w.asIdeal), Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_comap.mp (hcomap_R₀.symm ▸ ha)
  let _ : Algebra κ₀ (S ⧸ w.asIdeal) := φκ.toAlgebra
  have : IsScalarTower R₀ κ₀ (S ⧸ w.asIdeal) := .of_algebraMap_eq fun _ ↦ rfl
  let φRbarκ : Rbar →+* κ₀ :=
    Ideal.Quotient.lift p₀ ((IsLocalRing.residue R₀).comp (algebraMap R R₀)) fun r hr ↦ by
      change IsLocalRing.residue R₀ (algebraMap R R₀ r) = 0
      rw [IsLocalRing.residue_eq_zero_iff, ← IsLocalization.AtPrime.map_eq_maximalIdeal p₀ R₀]
      exact Ideal.mem_map_of_mem _ hr
  let _ : Algebra Rbar κ₀ := φRbarκ.toAlgebra
  have : IsScalarTower R Rbar κ₀ := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Rbar κ₀ (S ⧸ w.asIdeal) := .of_algebraMap_eq fun y ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    change algebraMap Rbar (S ⧸ w.asIdeal) (algebraMap R Rbar r) =
      algebraMap R₀ (S ⧸ w.asIdeal) (algebraMap R R₀ r)
    rw [← IsScalarTower.algebraMap_apply R Rbar (S ⧸ w.asIdeal),
      IsScalarTower.algebraMap_apply R R₀ (S ⧸ w.asIdeal)]
  let eR₀ : Localization.AtPrime p₀ ≃+* R₀ :=
    (IsLocalization.algEquiv p₀.primeCompl (Localization.AtPrime p₀) R₀).toRingEquiv
  let eκ : p₀.ResidueField ≃+* κ₀ :=
    Ideal.quotientEquiv (maximalIdeal (Localization.AtPrime p₀)) (maximalIdeal R₀) eR₀
      (IsLocalRing.map_maximalIdeal_of_surjective (eR₀ : Localization.AtPrime p₀ →+* R₀)
        (fun y ↦ eR₀.surjective y)).symm
  let eκA : p₀.ResidueField ≃ₐ[Rbar] κ₀ :=
    { eκ with
      commutes' := fun y ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [Ideal.algebraMap_quotient_residueField_mk]
        change IsLocalRing.residue R₀ (eR₀ (algebraMap R (Localization.AtPrime p₀) r)) =
          IsLocalRing.residue R₀ (algebraMap R R₀ r)
        congr 1
        exact (IsLocalization.algEquiv p₀.primeCompl (Localization.AtPrime p₀) R₀).commutes r }
  have : IsFractionRing Rbar κ₀ :=
    IsFractionRing.of_algEquiv (R := Rbar) (K := p₀.ResidueField) eκA
  have hX_R₀_ne : algebraMap R R₀ X ≠ 0 := fun h0 ↦ hX0 (IsFractionRing.injective R K (by
    have := congrArg (algebraMap R₀ K) h0
    simpa [IsScalarTower.algebraMap_apply R R₀ K] using this))
  have : Ring.KrullDimLE 1 R₀ := inferInstance
  have hS_inj : Function.Injective ((Algebra.linearMap S L).restrictScalars R₀) :=
    IsIntegralClosure.algebraMap_injective S R₀ L
  have hflS : IsFiniteLength R₀
      (S ⧸ LinearMap.range (LinearMap.lsmul R₀ S (algebraMap R R₀ X))) := by
    have hfl' := TauCeti.isFiniteLength_quotient_lsmul (K := K)
      (LinearMap.range ((Algebra.linearMap S L).restrictScalars R₀)) (algebraMap R R₀ X) hX_R₀_ne
    let e := LinearEquiv.ofInjective ((Algebra.linearMap S L).restrictScalars R₀) hS_inj
    exact Module.length_ne_top_iff.mp (by
      rw [TauCeti.length_quotient_lsmul_congr e (algebraMap R R₀ X)]
      exact Module.length_ne_top_iff.mpr hfl')
  have : IsNoetherian R₀ (S ⧸ LinearMap.range (LinearMap.lsmul R₀ S (algebraMap R R₀ X))) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hflS).1
  have : Module.Finite R₀ (S ⧸ LinearMap.range (LinearMap.lsmul R₀ S (algebraMap R R₀ X))) :=
    Module.finite_def.mpr (IsNoetherian.noetherian ⊤)
  have hle_w : LinearMap.range (LinearMap.lsmul R₀ S (algebraMap R R₀ X)) ≤
      w.asIdeal.restrictScalars R₀ := by
    rintro _ ⟨b, rfl⟩
    rw [LinearMap.lsmul_apply, Submodule.restrictScalars_mem, Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply R R₀ S]
    exact w.asIdeal.mul_mem_right b hxS_mem
  have : Module.Finite R₀ (S ⧸ w.asIdeal) := by
    let q : (S ⧸ LinearMap.range (LinearMap.lsmul R₀ S (algebraMap R R₀ X))) →ₗ[R₀]
        (S ⧸ w.asIdeal) :=
      Submodule.liftQ _ (Ideal.Quotient.mkₐ R₀ w.asIdeal).toLinearMap fun x hx ↦ by
        rw [LinearMap.mem_ker]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle_w hx)
    exact Module.Finite.of_surjective q fun y ↦ by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Submodule.Quotient.mk b, rfl⟩
  have : Module.Finite κ₀ (S ⧸ w.asIdeal) :=
    Module.Finite.of_restrictScalars_finite R₀ κ₀ (S ⧸ w.asIdeal)
  have : Algebra.FiniteType κ₀ (S ⧸ w.asIdeal) := inferInstance
  have : Algebra.EssFiniteType κ₀ (S ⧸ w.asIdeal) := inferInstance
  have : Module.Finite Rbar (integralClosure Rbar (S ⧸ w.asIdeal)) :=
    IsJapanese.finite_integralClosure (R := Rbar) κ₀ (S ⧸ w.asIdeal)
  have : Module.Finite R Rbar := RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective
  exact Module.Finite.trans Rbar _

/-- Core filtration and complete-Nakayama argument for an abstract DVR localization `R₀ = R_{(X)}`
and its integral closure `S` in `L`. -/
private theorem finite_integralClosure_of_dvr_localization {R : Type u} {K L : Type v}
    (R₀ : Type u) (S : Type v) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    {X : R} (hX0 : X ≠ 0) [IsAdicComplete (Ideal.span {X}) R]
    [(Ideal.span {X}).IsPrime] (hp₀_ht : (Ideal.span {X}).height = 1)
    (hRbar_jap : IsJapanese (R ⧸ Ideal.span {X}))
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [FiniteDimensional K L]
    (hinj : Function.Injective (algebraMap R L))
    [CommRing R₀] [IsDomain R₀] [IsDiscreteValuationRing R₀]
    [Algebra R R₀] [IsLocalization (Ideal.span {X}).primeCompl R₀]
    [Algebra R₀ K] [IsScalarTower R R₀ K] [IsFractionRing R₀ K]
    [Algebra R₀ L] [IsScalarTower R R₀ L] [IsScalarTower R₀ K L]
    [CommRing S] [IsDedekindDomain S]
    [Algebra R₀ S] [Algebra S L] [IsScalarTower R₀ S L]
    [IsIntegralClosure S R₀ L] [IsFractionRing S L] :
    Module.Finite R (integralClosure R L) := by
  classical
  let _ : Algebra R S := ((algebraMap R₀ S).comp (algebraMap R R₀)).toAlgebra
  have : IsScalarTower R R₀ S := .of_algebraMap_eq' rfl
  have : IsScalarTower R S L := .of_algebraMap_eq fun r ↦ by
    change algebraMap R L r = algebraMap S L (algebraMap R₀ S (algebraMap R R₀ r))
    rw [← IsScalarTower.algebraMap_apply R₀ S L, ← IsScalarTower.algebraMap_apply R R₀ L]
  let p₀ : Ideal R := Ideal.span {X}
  let Rbar := R ⧸ p₀
  let C' := integralClosure R L
  have : Algebra.IsIntegral R₀ S := IsIntegralClosure.isIntegral_algebra R₀ L
  have hR₀S_inj : Function.Injective (algebraMap R₀ S) := fun a b h ↦ by
    have h1 : algebraMap K L (algebraMap R₀ K a) = algebraMap K L (algebraMap R₀ K b) := by
      rw [← IsScalarTower.algebraMap_apply R₀ K L, ← IsScalarTower.algebraMap_apply R₀ K L,
        IsScalarTower.algebraMap_apply R₀ S L, IsScalarTower.algebraMap_apply R₀ S L, h]
    exact IsFractionRing.injective R₀ K ((algebraMap K L).injective h1)
  have : FaithfulSMul R₀ S := (faithfulSMul_iff_algebraMap_injective R₀ S).mpr hR₀S_inj
  -- `S` is semilocal: every height-1 prime lies over `maximalIdeal R₀`.
  let v₀ : IsDedekindDomain.HeightOneSpectrum R₀ :=
    ⟨maximalIdeal R₀, inferInstance, IsDiscreteValuationRing.not_isField R₀ ∘
      IsLocalRing.isField_iff_maximalIdeal_eq.mpr⟩
  have hover_v₀ : ∀ w : IsDedekindDomain.HeightOneSpectrum S, w.asIdeal.LiesOver v₀.asIdeal := by
    intro w
    have hne : w.asIdeal.under R₀ ≠ ⊥ := Ideal.IsIntegral.under_ne_bot R₀ w.ne_bot
    exact ⟨(IsLocalRing.eq_maximalIdeal
      (Ring.DimensionLEOne.maximalOfPrime hne inferInstance)).symm⟩
  have : Finite (IsDedekindDomain.HeightOneSpectrum S) := by
    have hfin_over := IsDedekindDomain.HeightOneSpectrum.finite_liesOver (R := R₀) (B := S) v₀
    exact Finite.of_injective (fun w ↦ (⟨w, hover_v₀ w⟩ :
      {w : IsDedekindDomain.HeightOneSpectrum S // w.asIdeal.LiesOver v₀.asIdeal}))
      fun _ _ h ↦ congrArg Subtype.val h
  let _ : Fintype (IsDedekindDomain.HeightOneSpectrum S) := Fintype.ofFinite _
  -- Lift `C' ↪ S` cleanly using `IsIntegralClosure.isIntegral_iff`.
  have hliftS : ∀ u : C', ∃ s : S, algebraMap S L s = u.1 := fun u ↦
    (IsIntegralClosure.isIntegral_iff (A := S) (R := R₀) (B := L)).mp u.2.tower_top
  choose ιFun hιFun using hliftS
  let ιAlg : C' →ₐ[R] S :=
    { toFun := ιFun
      map_one' := IsIntegralClosure.algebraMap_injective S R₀ L (by rw [hιFun, map_one]; rfl)
      map_mul' := fun u₁ u₂ ↦ IsIntegralClosure.algebraMap_injective S R₀ L
        (by rw [map_mul, hιFun, hιFun, hιFun]; rfl)
      map_zero' := IsIntegralClosure.algebraMap_injective S R₀ L (by rw [hιFun, map_zero]; rfl)
      map_add' := fun u₁ u₂ ↦ IsIntegralClosure.algebraMap_injective S R₀ L
        (by rw [map_add, hιFun, hιFun, hιFun]; rfl)
      commutes' := fun r ↦ IsIntegralClosure.algebraMap_injective S R₀ L (by
        rw [hιFun, ← IsScalarTower.algebraMap_apply R S L]; rfl) }
  let ι : C' →ₗ[R] S := ιAlg.toLinearMap
  have hι_val : ∀ u : C', algebraMap S L (ι u) = u.1 := hιFun
  have hι_inj : Function.Injective ι := fun u₁ u₂ h ↦ Subtype.ext (by
    rw [← hι_val u₁, ← hι_val u₂, h])
  -- Helper: `IsIntegral R₀ x` implies `IsIntegral (ofField K p₀.primeCompl) x`.
  have hint_R₀_to_sub : ∀ {x : L}, IsIntegral R₀ x →
      IsIntegral (Localization.subalgebra.ofField K p₀.primeCompl p₀.primeCompl_le_nonZeroDivisors)
        x := fun {x} hx ↦ by
    let Rp₀ := Localization.subalgebra.ofField K p₀.primeCompl p₀.primeCompl_le_nonZeroDivisors
    let e : R₀ ≃ₐ[R] Rp₀ := IsLocalization.algEquiv p₀.primeCompl R₀ Rp₀
    have heK : ∀ a : R₀, (e a : K) = algebraMap R₀ K a := fun a ↦ by
      obtain ⟨⟨r, s⟩, ha⟩ := IsLocalization.mk'_surjective p₀.primeCompl a
      dsimp only at ha
      rw [← ha]
      apply mul_left_cancel₀ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
        (p₀.primeCompl_le_nonZeroDivisors s.2))
      have h1 : algebraMap R K s * (e (IsLocalization.mk' R₀ r s) : K) = algebraMap R K r := by
        have h2 : algebraMap R Rp₀ s * e (IsLocalization.mk' R₀ r s) = algebraMap R Rp₀ r := by
          rw [← e.commutes, ← map_mul, mul_comm, IsLocalization.mk'_spec, e.commutes]
        exact congrArg Subtype.val h2
      have h3 : algebraMap R K s * algebraMap R₀ K (IsLocalization.mk' R₀ r s) =
          algebraMap R K r := by
        rw [IsScalarTower.algebraMap_apply R R₀ K, ← map_mul, mul_comm, IsLocalization.mk'_spec,
          ← IsScalarTower.algebraMap_apply R R₀ K]
      rw [h1, h3]
    obtain ⟨q, hq_monic, hq_eval⟩ := hx
    refine ⟨q.map e.toRingHom, hq_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap Rp₀ L).comp e.toRingHom = algebraMap R₀ L := by
      ext a
      change algebraMap K L (e a : K) = algebraMap R₀ L a
      rw [heK a, ← IsScalarTower.algebraMap_apply R₀ K L]
    rw [hcomp]
    exact hq_eval
  -- Helper: elements of `R \ p₀` have valuation `1` at every `w`.
  have hval_notMem_p₀ : ∀ {r : R} (hr : r ∉ p₀) (w : IsDedekindDomain.HeightOneSpectrum S),
      w.valuation L (algebraMap R L r) = 1 := fun {r} hr w ↦ by
    have hu : IsUnit (algebraMap R S r) :=
      (IsLocalization.map_units R₀ (⟨r, hr⟩ : p₀.primeCompl)).map (algebraMap R₀ S)
    rw [IsScalarTower.algebraMap_apply R S L r, w.valuation_of_algebraMap,
      w.intValuation_eq_one_iff]
    exact fun hmem ↦ w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu)
  let xS : S := algebraMap R S X
  have hxS_ne : xS ≠ 0 := fun h0 ↦ hX0 (hinj (by
    have h1 := congrArg (algebraMap S L) h0
    simpa [xS, IsScalarTower.algebraMap_apply R S L] using h1))
  have hxS_mem : ∀ w : IsDedekindDomain.HeightOneSpectrum S, xS ∈ w.asIdeal := fun w ↦ by
    have hx_mR₀ : algebraMap R R₀ X ∈ maximalIdeal R₀ := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p₀ R₀]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self X)
    have hunder : w.asIdeal.comap (algebraMap R₀ S) = maximalIdeal R₀ := (hover_v₀ w).over.symm
    change algebraMap R S X ∈ w.asIdeal
    rw [IsScalarTower.algebraMap_apply R R₀ S]
    exact (Ideal.mem_comap (f := algebraMap R₀ S)).mp (hunder.symm ▸ hx_mR₀)
  -- Helper: `(algebraMap R L (X ^ m))⁻¹` is integral over `R_p` for any height-1 prime `p ≠ p₀`.
  have hXpow_inv_int : ∀ (p : Ideal R) [p.IsPrime], p.height = 1 → p ≠ p₀ → ∀ m : ℕ,
      IsIntegral (Localization.subalgebra.ofField K p.primeCompl p.primeCompl_le_nonZeroDivisors)
        (algebraMap R L (X ^ m))⁻¹ := fun p _ hp1 hpeq m ↦ by
    let Rp := Localization.subalgebra.ofField K p.primeCompl p.primeCompl_le_nonZeroDivisors
    have hX_not_p : X ∉ p := notMem_of_height_eq_one_ne hp₀_ht hp1 hpeq
    have hmem : (algebraMap R K (X ^ m))⁻¹ ∈ Rp := by
      rw [Localization.subalgebra.mem_ofField_iff_exists_mul_mem_range]
      refine ⟨X ^ m, p.primeCompl.pow_mem hX_not_p m, 1, ?_⟩
      rw [map_one, mul_inv_cancel₀ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m hX0)))]
    have heq : (algebraMap R L (X ^ m))⁻¹ = algebraMap Rp L ⟨(algebraMap R K (X ^ m))⁻¹, hmem⟩ := by
      change (algebraMap R L (X ^ m))⁻¹ = algebraMap K L (algebraMap R K (X ^ m))⁻¹
      rw [map_inv₀, ← IsScalarTower.algebraMap_apply R K L]
    exact heq ▸ isIntegral_algebraMap
  -- Filtration `M k := {u ∈ C' | ∀ w, ι u ∈ w.asIdeal ^ k}` and `M e ≤ X C'`.
  let M : ℕ → Submodule R C' := fun k ↦
    ((⨅ w : IsDedekindDomain.HeightOneSpectrum S, w.asIdeal ^ k).restrictScalars R).comap ι
  have hM_zero : M 0 = ⊤ := by ext u; simp [M]
  have hM_anti : ∀ k, M (k + 1) ≤ M k := fun k u hu ↦ by
    simp only [M, Submodule.mem_comap, Submodule.restrictScalars_mem, Ideal.mem_iInf] at hu ⊢
    exact fun w ↦ Ideal.pow_le_pow_right (Nat.le_succ k) (hu w)
  have hex_e : ∃ e : ℕ, M e ≤ (Ideal.span {X} • (⊤ : Submodule R C')) := by
    have hval_ne : ∀ w : IsDedekindDomain.HeightOneSpectrum S,
        ∃ n : ℕ, WithZero.exp (-(n : ℤ)) ≤ w.intValuation xS := fun w ↦ by
      obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp (w.intValuation_ne_zero xS hxS_ne)
      have hm' : WithZero.exp (Multiplicative.toAdd m) = w.intValuation xS := hm
      have hle1 : WithZero.exp (Multiplicative.toAdd m) ≤ WithZero.exp (0 : ℤ) := by
        rw [hm', WithZero.exp_zero]; exact w.intValuation_le_one xS
      have hneg : Multiplicative.toAdd m ≤ (0 : ℤ) := WithZero.exp_le_exp.mp hle1
      refine ⟨(-Multiplicative.toAdd m).toNat, ?_⟩
      rw [← hm']
      exact WithZero.exp_le_exp.mpr (by omega)
    choose n hn using hval_ne
    let e : ℕ := Finset.univ.sup n
    refine ⟨e, fun u hu ↦ ?_⟩
    have hdiv_int : IsIntegral R₀ ((u : L) / algebraMap R L X) := by
      have hle_one : ∀ w : IsDedekindDomain.HeightOneSpectrum S,
          w.valuation L ((u : L) / algebraMap R L X) ≤ 1 := fun w ↦ by
        rw [map_div₀]
        have hu_mem : ι u ∈ w.asIdeal ^ e := by
          simp only [M, Submodule.mem_comap, Submodule.restrictScalars_mem, Ideal.mem_iInf] at hu
          exact hu w
        have hu_val : w.valuation L (u : L) ≤ WithZero.exp (-(e : ℤ)) := by
          rw [← hι_val u, w.valuation_of_algebraMap]
          exact (w.intValuation_le_pow_iff_mem (ι u) e).mpr hu_mem
        have hx_val : WithZero.exp (-(e : ℤ)) ≤ w.valuation L (algebraMap R L X) := by
          rw [IsScalarTower.algebraMap_apply R S L X, w.valuation_of_algebraMap]
          have hne_le : n w ≤ e := Finset.le_sup (Finset.mem_univ w)
          exact (WithZero.exp_le_exp.mpr (by omega)).trans (hn w)
        exact div_le_one_of_le₀ (hu_val.trans hx_val) zero_le
      obtain ⟨s, hs⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
        (R := S) (K := L) _ hle_one
      exact (IsIntegralClosure.isIntegral_iff (A := S) (R := R₀) (B := L)).mpr ⟨s, hs⟩
    have hdivC' : (u : L) / algebraMap R L X ∈ C' := by
      refine isIntegral_of_forall_height_one K L (Algebra.IsIntegral.isIntegral _) fun p _ hp1 ↦ ?_
      by_cases hpeq : p = p₀
      · subst hpeq; exact hint_R₀_to_sub hdiv_int
      · rw [div_eq_mul_inv]
        have h1 := hXpow_inv_int p hp1 hpeq 1
        rw [pow_one] at h1
        exact (u.2.tower_top).mul h1
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨⟨(u : L) / algebraMap R L X, hdivC'⟩, Submodule.mem_top, Subtype.ext ?_⟩
    rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
    exact mul_div_cancel₀ _ (fun h0 ↦ hX0 (hinj (by simpa using h0)))
  -- Prepare `T w := integralClosure Rbar (S ⧸ w.asIdeal)` as finite `R`-modules.
  let algRbar : ∀ w : IsDedekindDomain.HeightOneSpectrum S, Algebra Rbar (S ⧸ w.asIdeal) :=
    fun w ↦
      (Ideal.Quotient.lift p₀ (algebraMap R (S ⧸ w.asIdeal)) fun r hr ↦ by
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hr
        rw [map_mul, IsScalarTower.algebraMap_apply R S (S ⧸ w.asIdeal) X,
          Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr (hxS_mem w),
          mul_zero]).toAlgebra
  have htower_Rbar : ∀ w : IsDedekindDomain.HeightOneSpectrum S,
      let _ : Algebra Rbar (S ⧸ w.asIdeal) := algRbar w
      IsScalarTower R Rbar (S ⧸ w.asIdeal) := fun w ↦ by
    let _ : Algebra Rbar (S ⧸ w.asIdeal) := algRbar w
    exact .of_algebraMap_eq fun _ ↦ rfl
  let T (w : IsDedekindDomain.HeightOneSpectrum S) :=
    let _ : Algebra Rbar (S ⧸ w.asIdeal) := algRbar w
    integralClosure Rbar (S ⧸ w.asIdeal)
  let _ : ∀ w, AddCommGroup (T w) := fun w ↦ by
    let _ : Algebra Rbar (S ⧸ w.asIdeal) := algRbar w
    exact inferInstance
  let _ : ∀ w, Module R (T w) := fun w ↦ by
    let _ : Algebra Rbar (S ⧸ w.asIdeal) := algRbar w
    have : IsScalarTower R Rbar (S ⧸ w.asIdeal) := htower_Rbar w
    exact inferInstance
  have hT_fin : ∀ w : IsDedekindDomain.HeightOneSpectrum S, Module.Finite R (T w) := fun w ↦ by
    let _ : Algebra Rbar (S ⧸ w.asIdeal) := algRbar w
    have : IsScalarTower R Rbar (S ⧸ w.asIdeal) := htower_Rbar w
    exact finite_integralClosure_residue_of_japanese (K := K) (L := L) R₀ S hX0 hRbar_jap w
      (hover_v₀ w) (hxS_mem w)
  have hPi_fin : Module.Finite R (∀ w, T w) := inferInstance
  -- Each successive quotient `M k / M (k + 1)` embeds into `Π w, T w`, hence is finite.
  have hstep_fin : ∀ k : ℕ, Module.Finite R (↥(M k) ⧸ (M (k + 1)).comap (M k).subtype) := by
    intro k
    have hdata : ∀ w : IsDedekindDomain.HeightOneSpectrum S,
        ∃ (u₀ : C') (g : R) (s : ℕ) (c₀ : C'),
          (u₀ : L) ≠ 0 ∧ w.valuation L (u₀ : L) = WithZero.exp (-(k : ℤ)) ∧
          (∀ w', w' ≠ w → w'.valuation L (u₀ : L) = 1) ∧ g ∉ p₀ ∧
          algebraMap R L (X ^ s * g) = (u₀ : L) * (c₀ : L) := by
      intro w
      obtain ⟨s₀, hs₀_w, hs₀_other⟩ := exists_intValuation_eq_exp_neg_and_one w k
      have hs₀_int : IsIntegral R₀ (algebraMap S L s₀) :=
        (IsIntegralClosure.isIntegral R₀ L s₀).map (IsScalarTower.toAlgHom R₀ S L)
      obtain ⟨⟨t, ht⟩, hts⟩ :=
        hs₀_int.exists_multiple_integral_of_isLocalization p₀.primeCompl (algebraMap S L s₀)
      let u₀ : C' := ⟨t • algebraMap S L s₀, hts⟩
      have hu₀_val : ∀ w' : IsDedekindDomain.HeightOneSpectrum S,
          w'.valuation L (u₀ : L) = w'.intValuation s₀ := fun w' ↦ by
        have heq : (u₀ : L) = algebraMap R L t * algebraMap S L s₀ := by
          simp [u₀, Algebra.smul_def]
        rw [heq, map_mul, hval_notMem_p₀ ht w', one_mul, w'.valuation_of_algebraMap]
      have hu₀_w : w.valuation L (u₀ : L) = WithZero.exp (-(k : ℤ)) :=
        (hu₀_val w).trans hs₀_w
      have hu₀_ne : (u₀ : L) ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero] at hu₀_w
        exact WithZero.exp_ne_zero hu₀_w.symm
      obtain ⟨r₀, c₀L, hr₀_ne, hc₀_int, hr₀_eq⟩ := exists_mul_eq_algebraMap_ne_zero hu₀_ne u₀.2
      obtain ⟨s, g, hg_not, hr₀_fac⟩ := exists_pow_mul_notMem_span ‹p₀.IsPrime›.ne_top hr₀_ne
      exact ⟨u₀, g, s, ⟨c₀L, hc₀_int⟩, hu₀_ne, hu₀_w,
        fun w' hw' ↦ (hu₀_val w').trans (hs₀_other w' hw'), hg_not, hr₀_fac ▸ hr₀_eq⟩
    choose u₀ g s c₀ hu₀_ne hu₀_w hu₀_other hg_not hrel using hdata
    have hz_mem_C' : ∀ (w : IsDedekindDomain.HeightOneSpectrum S) (u : M k),
        algebraMap R L (g w) / (u₀ w : L) * (u.1 : L) ∈ C' := fun w u ↦ by
      refine isIntegral_of_forall_height_one K L (Algebra.IsIntegral.isIntegral _) fun p _ hp1 ↦ ?_
      by_cases hpeq : p = p₀
      · subst hpeq
        have hle_one : ∀ w' : IsDedekindDomain.HeightOneSpectrum S,
            w'.valuation L (algebraMap R L (g w) / (u₀ w : L) * (u.1 : L)) ≤ 1 := fun w' ↦ by
          rw [map_mul, map_div₀, hval_notMem_p₀ (hg_not w) w', one_div]
          by_cases hww : w' = w
          · rw [hww, hu₀_w w, inv_mul_eq_div]
            have hu_mem : ι u.1 ∈ w.asIdeal ^ k := by
              have hu := u.2
              simp only [M, Submodule.mem_comap, Submodule.restrictScalars_mem,
                Ideal.mem_iInf] at hu
              exact hu w
            have hu_val : w.valuation L (u.1 : L) ≤ WithZero.exp (-(k : ℤ)) := by
              rw [← hι_val u.1, w.valuation_of_algebraMap]
              exact (w.intValuation_le_pow_iff_mem (ι u.1) k).mpr hu_mem
            exact div_le_one_of_le₀ hu_val zero_le
          · rw [hu₀_other w w' hww, inv_one, one_mul, ← hι_val u.1, w'.valuation_of_algebraMap]
            exact w'.intValuation_le_one _
        obtain ⟨s', hs'⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
          (R := S) (K := L) _ hle_one
        exact hint_R₀_to_sub
          ((IsIntegralClosure.isIntegral_iff (A := S) (R := R₀) (B := L)).mpr ⟨s', hs'⟩)
      · have hX_neL : algebraMap R L (X ^ s w) ≠ 0 := by
          rw [map_pow]; exact pow_ne_zero _ (fun h0 ↦ hX0 (hinj (by simpa using h0)))
        have hrew : algebraMap R L (g w) / (u₀ w : L) =
            (algebraMap R L (X ^ s w))⁻¹ * (c₀ w : L) := by
          rw [div_eq_iff (hu₀_ne w), inv_mul_eq_div, div_mul_eq_mul_div,
            eq_div_iff hX_neL, mul_comm (algebraMap R L (g w)), ← map_mul, hrel w, mul_comm]
        rw [hrew]
        exact ((hXpow_inv_int p hp1 hpeq (s w)).mul (c₀ w).2.tower_top).mul u.1.2.tower_top
    let Φ : ↥(M k) →ₗ[R] (∀ w, T w) :=
      { toFun := fun u w ↦
          let _ : Algebra Rbar (S ⧸ w.asIdeal) := algRbar w
          have : IsScalarTower R Rbar (S ⧸ w.asIdeal) := htower_Rbar w
          let zC : C' := ⟨algebraMap R L (g w) / (u₀ w : L) * (u.1 : L), hz_mem_C' w u⟩
          ⟨Ideal.Quotient.mk w.asIdeal (ι zC),
            ((IsIntegralClosure.isIntegral R L zC).map
              ((Ideal.Quotient.mkₐ R w.asIdeal).comp ιAlg)).tower_top⟩
        map_add' := fun u₁ u₂ ↦ by
          funext w
          let _ : Algebra Rbar (S ⧸ w.asIdeal) := algRbar w
          apply Subtype.ext
          change Ideal.Quotient.mk w.asIdeal _ =
            Ideal.Quotient.mk w.asIdeal _ + Ideal.Quotient.mk w.asIdeal _
          rw [← map_add]; congr 1
          apply IsIntegralClosure.algebraMap_injective S R₀ L
          rw [map_add, hι_val, hι_val, hι_val]
          change algebraMap R L (g w) / (u₀ w : L) * ((u₁.1 : L) + (u₂.1 : L)) =
            algebraMap R L (g w) / (u₀ w : L) * (u₁.1 : L) +
              algebraMap R L (g w) / (u₀ w : L) * (u₂.1 : L)
          ring
        map_smul' := fun r u ↦ by
          funext w
          let _ : Algebra Rbar (S ⧸ w.asIdeal) := algRbar w
          have : IsScalarTower R Rbar (S ⧸ w.asIdeal) := htower_Rbar w
          apply Subtype.ext
          change Ideal.Quotient.mk w.asIdeal _ =
            r • Ideal.Quotient.mk w.asIdeal _
          have hsm : r • Ideal.Quotient.mk w.asIdeal
              (ι ⟨algebraMap R L (g w) / (u₀ w : L) * (u.1 : L), hz_mem_C' w u⟩) =
              Ideal.Quotient.mk w.asIdeal (algebraMap R S r *
                ι ⟨algebraMap R L (g w) / (u₀ w : L) * (u.1 : L), hz_mem_C' w u⟩) := by
            rw [Algebra.smul_def, map_mul]; rfl
          rw [hsm]; congr 1
          apply IsIntegralClosure.algebraMap_injective S R₀ L
          rw [map_mul, ← IsScalarTower.algebraMap_apply R S L, hι_val, hι_val]
          simp only [Submodule.coe_smul_of_tower, Algebra.smul_def,
            Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
          ring }
    have hker : LinearMap.ker Φ = (M (k + 1)).comap (M k).subtype := by
      ext u
      rw [LinearMap.mem_ker, Submodule.mem_comap]
      have hz_val : ∀ w : IsDedekindDomain.HeightOneSpectrum S,
          w.valuation L (algebraMap R L (g w) / (u₀ w : L) * (u.1 : L)) =
            w.valuation L (u.1 : L) / WithZero.exp (-(k : ℤ)) := fun w ↦ by
        rw [map_mul, map_div₀, hval_notMem_p₀ (hg_not w) w, hu₀_w w, one_div, inv_mul_eq_div]
      constructor
      · intro h0
        simp only [M, Submodule.mem_comap, Submodule.restrictScalars_mem, Ideal.mem_iInf]
        intro w
        have hw0 : (Φ u w).1 = 0 := congrArg Subtype.val (congrFun h0 w)
        let zC : C' := ⟨algebraMap R L (g w) / (u₀ w : L) * (u.1 : L), hz_mem_C' w u⟩
        have hz_lt : w.valuation L (zC : L) < 1 := by
          rw [← hι_val zC, w.valuation_of_algebraMap, w.intValuation_lt_one_iff_mem]
          exact Ideal.Quotient.eq_zero_iff_mem.mp hw0
        have hu_lt : w.valuation L (u.1 : L) < WithZero.exp (-(k : ℤ)) := by
          rw [show (zC : L) = _ from rfl, hz_val w, div_lt_one₀ (WithZero.zero_lt_coe _)] at hz_lt
          exact hz_lt
        rw [← w.intValuation_le_pow_iff_mem, ← w.valuation_of_algebraMap (K := L)]
        change w.valuation L (algebraMap S L (ι u.1)) ≤ _
        rw [hι_val u.1]
        by_cases hu0 : (u.1 : L) = 0
        · rw [hu0, map_zero]; exact zero_le
        · have hne : w.valuation L (u.1 : L) ≠ 0 := by
            rw [← hι_val u.1, w.valuation_of_algebraMap]
            exact w.intValuation_ne_zero _ (fun h ↦ hu0 (by rw [← hι_val u.1, h, map_zero]))
          obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hne
          have hm' : WithZero.exp (Multiplicative.toAdd m) = w.valuation L (u.1 : L) := hm
          rw [← hm'] at hu_lt ⊢
          have hlt_int : Multiplicative.toAdd m < -(k : ℤ) := WithZero.exp_lt_exp.mp hu_lt
          exact WithZero.exp_le_exp.mpr (by omega)
      · intro hu1
        funext w
        let _ : Algebra Rbar (S ⧸ w.asIdeal) := algRbar w
        apply Subtype.ext
        change Ideal.Quotient.mk w.asIdeal
          (ι ⟨algebraMap R L (g w) / (u₀ w : L) * (u.1 : L), hz_mem_C' w u⟩) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, ← w.intValuation_lt_one_iff_mem,
          ← w.valuation_of_algebraMap (K := L)]
        change w.valuation L (algebraMap S L
          (ι ⟨algebraMap R L (g w) / (u₀ w : L) * (u.1 : L), hz_mem_C' w u⟩)) < 1
        rw [hι_val]
        change w.valuation L (algebraMap R L (g w) / (u₀ w : L) * (u.1 : L)) < 1
        rw [hz_val w, div_lt_one₀ (WithZero.zero_lt_coe _)]
        have hu_mem : ι u.1 ∈ w.asIdeal ^ (k + 1) := by
          simp only [M, Submodule.mem_comap, Submodule.restrictScalars_mem, Ideal.mem_iInf] at hu1
          exact hu1 w
        have hu_le : w.valuation L (u.1 : L) ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ)) := by
          rw [← hι_val u.1, w.valuation_of_algebraMap]
          exact (w.intValuation_le_pow_iff_mem _ _).mpr hu_mem
        exact lt_of_le_of_lt hu_le (WithZero.exp_lt_exp.mpr (by omega))
    have : Module.Finite R (LinearMap.range Φ) :=
      Module.Finite.of_injective (LinearMap.range Φ).subtype Subtype.val_injective
    let eQ : (↥(M k) ⧸ (M (k + 1)).comap (M k).subtype) ≃ₗ[R] LinearMap.range Φ :=
      (Submodule.quotEquivOfEq _ _ hker.symm).trans Φ.quotKerEquivRange
    exact Module.Finite.equiv eQ.symm
  -- Complete Nakayama for `X`.
  obtain ⟨e, he⟩ := hex_e
  have hMk_fin := module_finite_quotient_of_filtration M hM_zero hM_anti hstep_fin e
  have hfin_XC' : Module.Finite R (C' ⧸ (Ideal.span {X} • (⊤ : Submodule R C'))) :=
    Module.Finite.of_surjective (Submodule.factor he) (Submodule.factor_surjective he)
  have hHausC' : IsHausdorff (Ideal.span {X}) C' := by
    have hspanS_ne : Ideal.span {xS} ≠ ⊤ := by
      obtain ⟨w, -⟩ := IsDedekindDomain.HeightOneSpectrum.under_surjective R₀ S v₀
      exact ne_top_of_le_ne_top w.isPrime.ne_top
        ((Ideal.span_singleton_le_iff_mem _).mpr (hxS_mem w))
    have hHausS : IsHausdorff (Ideal.span {xS}) S := IsHausdorff.of_isDomain _ hspanS_ne
    have hmap_eq : (Ideal.span {X}).map (algebraMap R S) = Ideal.span {xS} := by
      rw [Ideal.map_span, Set.image_singleton]
    have hHausSR : IsHausdorff (Ideal.span {X}) S :=
      (IsHausdorff.map_algebraMap_iff (I := Ideal.span {X}) (S := S) (M := S)).mp
        (hmap_eq ▸ hHausS)
    refine ⟨fun u hu ↦ hι_inj ?_⟩
    rw [map_zero]
    refine hHausSR.haus' (ι u) fun n ↦ ?_
    have hun := SModEq.sub_mem.mp (hu n)
    rw [sub_zero] at hun
    rw [SModEq.sub_mem, sub_zero]
    have hle : (Ideal.span {X} ^ n • (⊤ : Submodule R C')).map ι ≤
        Ideal.span {X} ^ n • (⊤ : Submodule R S) := by
      rw [Submodule.map_smul'']; exact Submodule.smul_mono le_rfl le_top
    exact hle (Submodule.mem_map_of_mem hun)
  exact module_finite_of_finite_quotient_span_singleton (x := X) hfin_XC'

/-- Core 2-dimensional complete regular case: for a 2-dimensional complete regular local ring `R`
and a finite extension `L` of `FractionRing R`, `integralClosure R L` is a finite `R`-module. -/
private theorem finite_integralClosure_of_complete_regular_dim_two {R : Type u} {L : Type u}
    [CommRing R] [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (hdimR : ringKrullDim R = 2) [Field L] [Algebra R L]
    (hinj : Function.Injective (algebraMap R L))
    [Algebra (FractionRing R) L] [IsScalarTower R (FractionRing R) L]
    [FiniteDimensional (FractionRing R) L] :
    Module.Finite R (integralClosure R L) := by
  let K := FractionRing R
  have : IsIntegrallyClosed R := TauCeti.IsRegularRing.isIntegrallyClosed R
  obtain ⟨X, Y, hXY⟩ := TauCeti.IsRegularLocalRing.exists_span_pair_eq_maximalIdeal hdimR
  have hXm : X ∈ maximalIdeal R :=
    TauCeti.IsLocalRing.mem_maximalIdeal_of_span_pair_eq_maximalIdeal hXY
  have hprin : ¬ (maximalIdeal R).IsPrincipal :=
    IsLocalRing.not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (hdimR ▸ by decide)
  have hX2 : X ∉ maximalIdeal R ^ 2 :=
    TauCeti.IsLocalRing.notMem_sq_of_span_pair_eq_maximalIdeal hprin hXY
  have hX0 : X ≠ 0 := TauCeti.IsLocalRing.ne_zero_of_span_pair_eq_maximalIdeal hprin hXY
  let p₀ : Ideal R := Ideal.span {X}
  have : p₀.IsPrime := TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq hXm hX2
  have hp₀_ht : p₀.height = 1 :=
    Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hX0) ((IsLocalRing.mem_maximalIdeal X).mp hXm)
  have : IsAdicComplete p₀ R := IsAdicComplete.span_singleton_of_mem hXm
  -- `Rbar = R ⧸ p₀` is 1D complete regular local, hence Japanese by Section 1.
  let Rbar := R ⧸ p₀
  have : IsRegularLocalRing Rbar := TauCeti.IsRegularLocalRing.quotient_span_singleton hXm hX2
  have hdim_Rbar : ringKrullDim Rbar = 1 :=
    TauCeti.ringKrullDim_quotient_span_singleton_eq_one hdimR hXm
      (mem_nonZeroDivisors_of_ne_zero hX0)
  have : IsAdicComplete (maximalIdeal Rbar) Rbar := by
    have : Module.Finite R Rbar := RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have hcompR : IsAdicComplete (maximalIdeal R) Rbar :=
      IsAdicComplete.of_finite (maximalIdeal R) Rbar
    have hmap : (maximalIdeal R).map (algebraMap R Rbar) = maximalIdeal Rbar :=
      IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
    exact hmap ▸ (IsAdicComplete.map_algebraMap_iff (maximalIdeal R) Rbar).mpr hcompR
  have hRbar_jap : IsJapanese Rbar := isJapanese_of_isAdicComplete_dim_le_one Rbar hdim_Rbar.le
  -- Instantiate `R₀ := Localization.AtPrime p₀` and `S := integralClosure R₀ L`.
  let R₀ := Localization.AtPrime p₀
  have hR₀_dim : ringKrullDim R₀ = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p₀, hp₀_ht]; rfl
  have : IsIntegrallyClosed R₀ :=
    isIntegrallyClosed_of_isLocalization R₀ p₀.primeCompl p₀.primeCompl_le_nonZeroDivisors
  have : IsDiscreteValuationRing R₀ := IsDiscreteValuationRing.of_ringKrullDim_eq_one hR₀_dim
  let φ₀ : R₀ →ₐ[R] K :=
    (Localization.subalgebra.ofField K p₀.primeCompl p₀.primeCompl_le_nonZeroDivisors).val.comp
      (IsLocalization.algEquiv p₀.primeCompl R₀ _).toAlgHom
  let _ : Algebra R₀ K := φ₀.toRingHom.toAlgebra
  have : IsScalarTower R R₀ K := .of_algebraMap_eq fun r ↦ (φ₀.commutes r).symm
  have : IsFractionRing R₀ K :=
    IsFractionRing.isFractionRing_of_isLocalization p₀.primeCompl R₀ K
      p₀.primeCompl_le_nonZeroDivisors
  let _ : Algebra R₀ L := ((algebraMap K L).comp (algebraMap R₀ K)).toAlgebra
  have : IsScalarTower R₀ K L := .of_algebraMap_eq' rfl
  have : IsScalarTower R R₀ L := .of_algebraMap_eq fun r ↦ by
    change algebraMap R L r = algebraMap K L (algebraMap R₀ K (algebraMap R R₀ r))
    rw [← IsScalarTower.algebraMap_apply R R₀ K, IsScalarTower.algebraMap_apply R K L]
  let S := integralClosure R₀ L
  have : IsDedekindDomain S := TauCeti.integralClosure.isDedekindDomain R₀ K L
  have : IsFractionRing S L := integralClosure.isFractionRing_of_finite_extension K L
  exact finite_integralClosure_of_dvr_localization (K := K) (L := L) R₀ S hX0 hp₀_ht hRbar_jap hinj

/-- Every complete Noetherian local domain of Krull dimension at most `2` is N-1. -/
theorem isN1_of_isAdicComplete_dim_le_two (C : Type u) [CommRing C] [IsDomain C]
    [IsNoetherianRing C] [IsLocalRing C] [IsAdicComplete (maximalIdeal C) C]
    (hdim : ringKrullDim C ≤ 2) : IsN1 C := by
  by_cases hle1 : ringKrullDim C ≤ 1
  · have := isJapanese_of_isAdicComplete_dim_le_one C hle1
    infer_instance
  · have hdim2 : ringKrullDim C = 2 := by
      have hge0 : (0 : WithBot ℕ∞) ≤ ringKrullDim C := ringKrullDim_nonneg_of_nontrivial
      cases h : ringKrullDim C with
      | bot => rw [h] at hge0; exact absurd hge0 (by decide)
      | coe e =>
        cases e with
        | top => rw [h] at hdim; exact absurd hdim (by decide)
        | coe n =>
          rw [h] at hdim hle1
          have hn2 : n ≤ 2 := by exact_mod_cast WithBot.coe_le_coe.mp hdim
          have hn1 : ¬ n ≤ 1 := fun hc ↦ hle1 (WithBot.coe_le_coe.mpr (by exact_mod_cast hc))
          have : n = 2 := by omega
          subst this; rfl
    obtain ⟨R, _, _, _, _, _, _, φ, hφ_inj, _, hdimR, hfinRC⟩ :=
      AlgebraicGeometry.exists_cohen_normalization_dim_two C hdim2
    let _ : Algebra R C := φ.toAlgebra
    let L := FractionRing C
    have hRL_inj : Function.Injective (algebraMap R L) := by
      rw [IsScalarTower.algebraMap_eq R C L]
      exact (IsFractionRing.injective C L).comp hφ_inj
    have : FaithfulSMul R C := (faithfulSMul_iff_algebraMap_injective R C).mpr hφ_inj
    let _ : Algebra (FractionRing R) L := FractionRing.liftAlgebra R L
    have : FiniteDimensional (FractionRing R) L := by
      obtain ⟨m, b, hb⟩ := Module.Finite.exists_fin (R := R) (M := C)
      let g : (Fin m → FractionRing R) →ₗ[FractionRing R] L :=
        { toFun := fun c ↦ ∑ i, c i • algebraMap C L (b i)
          map_add' := fun c d ↦ by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun r c ↦ by simp [mul_smul, Finset.smul_sum] }
      refine Module.Finite.of_surjective g fun x ↦ ?_
      obtain ⟨⟨a, ⟨d, hd⟩⟩, rfl⟩ := IsLocalization.mk'_surjective C⁰ x
      obtain ⟨r₁, c₀, hr₁0, _, hrelC⟩ :=
        exists_mul_eq_algebraMap_ne_zero (nonZeroDivisors.ne_zero hd)
          (Algebra.IsIntegral.isIntegral (R := R) d)
      have hmem : a * c₀ ∈ Submodule.span R (Set.range b) := by rw [hb]; exact Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨w, hw⟩ := hmem
      refine ⟨fun i ↦ algebraMap R (FractionRing R) (w i) / algebraMap R (FractionRing R) r₁, ?_⟩
      have hr₁L : algebraMap R L r₁ ≠ 0 := fun h0 ↦ hr₁0 (hRL_inj (by simpa using h0))
      have h1 : IsLocalization.mk' L a ⟨d, hd⟩ =
          algebraMap C L (a * c₀) / algebraMap R L r₁ := by
        rw [eq_div_iff hr₁L, IsScalarTower.algebraMap_apply R C L, hrelC, map_mul, map_mul,
          ← mul_assoc, IsLocalization.mk'_spec]
      change (∑ i, (algebraMap R (FractionRing R) (w i) /
          algebraMap R (FractionRing R) r₁) • algebraMap C L (b i)) =
        IsLocalization.mk' L a ⟨d, hd⟩
      rw [h1, ← hw, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def, map_div₀, ← IsScalarTower.algebraMap_apply R (FractionRing R) L,
        ← IsScalarTower.algebraMap_apply R (FractionRing R) L, Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply R C L, div_mul_eq_mul_div]
    have hfin_RL : Module.Finite R (integralClosure R L) :=
      finite_integralClosure_of_complete_regular_dim_two hdimR hRL_inj
    have : IsIntegralClosure (integralClosure C L) R L :=
      TauCeti.IsIntegralClosure.tower_bot (A := C)
    have : Module.Finite R (integralClosure C L) :=
      Module.Finite.equiv
        (IsIntegralClosure.equiv R (integralClosure R L) L (integralClosure C L)).toLinearEquiv
    exact ⟨Module.Finite.of_restrictScalars_finite R C _⟩

end CompleteDimTwo

/-! ### Section 3: Local G-Domains of Dimension at Most Two are N-1 -/

section LocalGRing

/-- Every regular ring is reduced. -/
private theorem isReduced_of_isRegularRing (T : Type*) [CommRing T] [IsRegularRing T] :
    IsReduced T := by
  refine ⟨fun x hx ↦ ?_⟩
  have hzero : ∀ (p : Ideal T) [p.IsPrime], algebraMap T (Localization.AtPrime p) x = 0 := by
    intro p _
    have hp : (⟨p, ‹_›⟩ : PrimeSpectrum T) ∈ regularLocus T :=
      regularLocus_eq_univ T ▸ Set.mem_univ _
    exact algebraMap_eq_zero_of_mem_regularLocus_of_isNilpotent hp (Localization.AtPrime p) hx
  let I : Ideal T := Submodule.colon (⊥ : Ideal T) {x}
  have hItop : I = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hne
    obtain ⟨⟨s, hs⟩, hsx⟩ :=
      (IsLocalization.map_eq_zero_iff m.primeCompl (Localization.AtPrime m) x).mp (hzero m)
    have hsI : s ∈ I := by
      rw [Submodule.mem_colon]
      rintro y rfl
      rw [Submodule.mem_bot, smul_eq_mul, hsx]
    exact hs (hIm hsI)
  have h1 : (1 : T) ∈ I := hItop ▸ Submodule.mem_top
  simpa using Submodule.mem_colon.mp h1 x (Set.mem_singleton x)

/-- Every Noetherian local G-domain of Krull dimension at most `2` is N-1. -/
theorem isN1_of_isLocalRing_isGRing_dim_le_two (B : Type u) [CommRing B] [IsDomain B]
    [IsLocalRing B] [IsGRing B] (hdim : ringKrullDim B ≤ 2) : IsN1 B := by
  classical
  let Bhat := AdicCompletion (maximalIdeal B) B
  let K := FractionRing B
  let B' := integralClosure B K
  -- Step 1: `B → Bhat` is regular, faithfully flat, and preserves Krull dimension.
  have hreg_Bhat : RegularAlgebraMap B Bhat := by
    let e : Localization.AtPrime (maximalIdeal B) ≃+* B :=
      (IsLocalization.atUnits B (maximalIdeal B).primeCompl
        (fun x hx ↦ IsLocalRing.notMem_maximalIdeal.mp hx)).symm.toRingEquiv
    exact e.regularAlgebraMap_adicCompletion (IsLocalRing.map_ringEquiv_maximalIdeal e)
  have hdim_Bhat : ringKrullDim Bhat ≤ 2 := by
    rw [AdicCompletion.ringKrullDim_eq]
    exact hdim
  have : IsAdicComplete (maximalIdeal Bhat) Bhat :=
    AdicCompletion.isAdicComplete_of_fg (maximalIdeal B).fg_of_isNoetherianRing
  -- Step 2: `Bhat` is reduced, since `Bhat ↪ K ⊗[B] Bhat ≃ (⊥).Fiber Bhat` and the generic fiber
  -- is regular.
  have hBhat_red : IsReduced Bhat := by
    have : Module.IsTorsionFree B Bhat := inferInstance
    let ι : Bhat →ₐ[B] K ⊗[B] Bhat := Algebra.TensorProduct.includeRight
    have hι : Function.Injective ι :=
      (IsLocalizedModule.injective_iff_isRegular B⁰ (TensorProduct.mk B K Bhat 1)).mpr fun c ↦
        IsSMulRegular.of_ne_zero (nonZeroDivisors.ne_zero c.2)
    let eK : K ≃ₐ[B] (⊥ : Ideal B).ResidueField :=
      FractionRing.algEquiv B (⊥ : Ideal B).ResidueField
    let eFib : K ⊗[B] Bhat ≃ₐ[B] (⊥ : Ideal B).Fiber Bhat :=
      Algebra.TensorProduct.congr eK AlgEquiv.refl
    have hfib_reg : IsRegularRing ((⊥ : Ideal B).Fiber Bhat) :=
      GeometricallyRegular.isRegularRing (⊥ : Ideal B).ResidueField
    have hfib_red : IsReduced ((⊥ : Ideal B).Fiber Bhat) := isReduced_of_isRegularRing _
    refine ⟨fun a ⟨n, hn⟩ ↦ hι (eFib.injective ?_)⟩
    have hpow : (eFib (ι a)) ^ n = 0 := by
      rw [← map_pow, ← map_pow, hn, map_zero, map_zero]
    rw [map_zero, map_zero]
    exact hfib_red.eq_zero _ ⟨n, hpow⟩
  -- Step 3: For each minimal prime `q` of `Bhat`, `Bhat ⧸ q` is a complete local domain of dim ≤ 2
  -- with `q ∩ B = ⊥`, hence N-1 by Section 2.
  have : Finite (minimalPrimes Bhat) := (minimalPrimes.finite_of_isNoetherianRing Bhat).to_subtype
  have hprime (q : minimalPrimes Bhat) : q.1.IsPrime := q.2.1.1
  have hunder_bot (q : minimalPrimes Bhat) : q.1.comap (algebraMap B Bhat) = ⊥ := by
    have : Algebra.HasGoingDown B Bhat := Algebra.HasGoingDown.of_flat
    by_contra hne
    have hlt : (⊥ : Ideal B) < q.1.comap (algebraMap B Bhat) := bot_lt_iff_ne_bot.mpr hne
    have : q.1.LiesOver (q.1.comap (algebraMap B Bhat)) := ⟨rfl⟩
    obtain ⟨q', hq'_le, hq'_prime, hq'_over⟩ :=
      Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt (R := B) (S := Bhat) q.1 hlt
    have hq'_lt : q' < q.1 := lt_of_le_of_ne hq'_le fun heq ↦
      hne (by rw [← heq]; exact hq'_over.over.symm)
    exact hq'_lt.not_ge (q.2.2 ⟨hq'_prime, bot_le⟩ hq'_le)
  let Q (q : minimalPrimes Bhat) := Bhat ⧸ q.1
  let Lq (q : minimalPrimes Bhat) := FractionRing (Q q)
  have hB_to_Q_inj (q : minimalPrimes Bhat) : Function.Injective (algebraMap B (Q q)) := by
    rw [RingHom.injective_iff_ker_eq_bot]
    ext b
    simp only [RingHom.mem_ker, Ideal.mem_bot, IsScalarTower.algebraMap_apply B Bhat (Q q)]
    change Ideal.Quotient.mk q.1 (algebraMap B Bhat b) = 0 ↔ b = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change b ∈ q.1.comap (algebraMap B Bhat) ↔ b = 0
    rw [hunder_bot q, Ideal.mem_bot]
  let algKL (q : minimalPrimes Bhat) : Algebra K (Lq q) :=
    have : FaithfulSMul B (Q q) :=
      (faithfulSMul_iff_algebraMap_injective B (Q q)).mpr (hB_to_Q_inj q)
    FractionRing.liftAlgebra B (Lq q)
  have hC_fin (q : minimalPrimes Bhat) :
      Module.Finite Bhat (integralClosure (Q q) (Lq q)) := by
    have : IsDomain (Q q) := Ideal.Quotient.isDomain q.1
    have : IsLocalRing (Q q) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
    have : Module.Finite Bhat (Q q) := RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have : IsAdicComplete (maximalIdeal (Q q)) (Q q) := by
      have hcomp := IsAdicComplete.of_finite (maximalIdeal Bhat) (Q q)
      have hmap : (maximalIdeal Bhat).map (algebraMap Bhat (Q q)) = maximalIdeal (Q q) :=
        IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
      exact hmap ▸ (IsAdicComplete.map_algebraMap_iff (maximalIdeal Bhat) (Q q)).mpr hcomp
    have hdimQ : ringKrullDim (Q q) ≤ 2 := (ringKrullDim_quotient_le q.1).trans hdim_Bhat
    have : IsN1 (Q q) := isN1_of_isAdicComplete_dim_le_two (Q q) hdimQ
    have : Module.Finite (Q q) (integralClosure (Q q) (Lq q)) :=
      IsN1.finite_integralClosure (R := Q q) (Lq q)
    exact Module.Finite.trans (Q q) _
  -- Step 4: Embed `Bhat ⊗[B] B' ↪ Bhat ⊗[B] K ↪ Π q, Lq q`, landing in `Π q, C q`.
  let ψq (q : minimalPrimes Bhat) : Bhat ⊗[B] K →ₐ[Bhat] Lq q :=
    let _ : Algebra K (Lq q) := algKL q
    have : IsScalarTower B K (Lq q) := by
      have : FaithfulSMul B (Q q) :=
        (faithfulSMul_iff_algebraMap_injective B (Q q)).mpr (hB_to_Q_inj q)
      exact inferInstance
    Algebra.TensorProduct.lift (Algebra.ofId Bhat (Lq q))
      (IsScalarTower.toAlgHom B K (Lq q)) (fun _ _ ↦ Commute.all _ _)
  let ψ : Bhat ⊗[B] K →ₐ[Bhat] (∀ q, Lq q) := AlgHom.pi ψq
  have hψ_inj : Function.Injective ψ := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro z hz
    rw [RingHom.mem_ker] at hz
    rw [Ideal.mem_bot]
    have hclear : ∀ t : Bhat ⊗[B] K, ∃ (b : B⁰) (a : Bhat),
        (b : B) • t = a ⊗ₜ[B] (1 : K) := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul a x =>
        obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective B⁰ x
        refine ⟨s, r • a, ?_⟩
        rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul, Algebra.smul_def,
          show (algebraMap B K s) * IsLocalization.mk' K r s = algebraMap B K r from by
            rw [mul_comm, IsLocalization.mk'_spec],
          ← mul_one (algebraMap B K r), ← Algebra.smul_def, ← TensorProduct.smul_tmul]
      | add t₁ t₂ h₁ h₂ =>
        obtain ⟨b₁, a₁, hb₁⟩ := h₁
        obtain ⟨b₂, a₂, hb₂⟩ := h₂
        refine ⟨b₁ * b₂, (b₂ : B) • a₁ + (b₁ : B) • a₂, ?_⟩
        rw [smul_add, Submonoid.coe_mul, mul_comm (b₁ : B), mul_smul, hb₁, mul_comm (b₂ : B),
          mul_smul, hb₂, TensorProduct.add_tmul, TensorProduct.smul_tmul',
          TensorProduct.smul_tmul']
    obtain ⟨b, a, hab⟩ := hclear z
    have hψa : ∀ q : minimalPrimes Bhat,
        algebraMap (Q q) (Lq q) (Ideal.Quotient.mk q.1 a) = 0 := fun q ↦ by
      have h1 : ψ ((b : B) • z) = 0 := by
        have : (b : B) • z = algebraMap B Bhat b • z := by rw [algebraMap_smul]
        rw [this, map_smul, hz, smul_zero]
      have h2 := congrFun h1 q
      rw [hab] at h2
      have h3 : algebraMap (Q q) (Lq q) (algebraMap Bhat (Q q) a) = 0 := by
        simpa [ψ, ψq, IsScalarTower.algebraMap_apply Bhat (Q q) (Lq q)] using h2
      exact h3
    have ha0 : a = 0 := by
      apply Ideal.injective_pi_quotient_mk_minimalPrimes Bhat
      funext q
      exact IsFractionRing.injective (Q q) (Lq q) (by simpa using hψa q)
    have hbz : (b : B) • z = 0 := by rw [hab, ha0, TensorProduct.zero_tmul]
    have hbK : algebraMap B K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    have hb_eq : ∀ t : Bhat ⊗[B] K, (b : B) • t = ((1 : Bhat) ⊗ₜ[B] algebraMap B K b) * t := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul x y =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul',
          TensorProduct.smul_tmul, Algebra.smul_def]
      | add t₁ t₂ h₁ h₂ => rw [smul_add, mul_add, h₁, h₂]
    have hmul : ((1 : Bhat) ⊗ₜ[B] (algebraMap B K b)⁻¹) * ((b : B) • z) = z := by
      rw [hb_eq z, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        inv_mul_cancel₀ hbK, ← Algebra.TensorProduct.one_def, one_mul]
    rw [← hmul, hbz, mul_zero]
  let j : Bhat ⊗[B] B' →ₐ[Bhat] Bhat ⊗[B] K :=
    Algebra.TensorProduct.map (AlgHom.id Bhat Bhat) B'.val
  have hj_inj : Function.Injective j :=
    Module.Flat.lTensor_preserves_injective_linearMap B'.val.toLinearMap Subtype.val_injective
  let θ : Bhat ⊗[B] B' →ₐ[Bhat] (∀ q, Lq q) := ψ.comp j
  have hθ_inj : Function.Injective θ := hψ_inj.comp hj_inj
  have hθ_mem : ∀ (t : Bhat ⊗[B] B') (q : minimalPrimes Bhat),
      θ t q ∈ integralClosure (Q q) (Lq q) := fun t q ↦ by
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | tmul a y =>
      let _ : Algebra K (Lq q) := algKL q
      have : IsScalarTower B K (Lq q) := by
        have : FaithfulSMul B (Q q) :=
          (faithfulSMul_iff_algebraMap_injective B (Q q)).mpr (hB_to_Q_inj q)
        exact inferInstance
      have hval : θ (a ⊗ₜ[B] y) q =
          algebraMap (Q q) (Lq q) (algebraMap Bhat (Q q) a) *
            algebraMap K (Lq q) (y : K) := by
        simp [θ, ψ, ψq, j, IsScalarTower.algebraMap_apply Bhat (Q q) (Lq q)]
      rw [hval]
      refine mul_mem isIntegral_algebraMap ?_
      exact (y.2.map (IsScalarTower.toAlgHom B K (Lq q))).tower_top
  let θ' : Bhat ⊗[B] B' →ₗ[Bhat] (∀ q, integralClosure (Q q) (Lq q)) :=
    { toFun := fun t q ↦ ⟨θ t q, hθ_mem t q⟩
      map_add' := fun t₁ t₂ ↦ by funext q; exact Subtype.ext (by simp [map_add])
      map_smul' := fun r t ↦ by funext q; exact Subtype.ext (by simp [map_smul]) }
  have hθ'_inj : Function.Injective θ' := fun _ _ h ↦ hθ_inj (by
    funext q; exact congrArg Subtype.val (congrFun h q))
  have : ∀ q, Module.Finite Bhat (integralClosure (Q q) (Lq q)) := hC_fin
  have : Module.Finite Bhat (∀ q, integralClosure (Q q) (Lq q)) := inferInstance
  have : Module.Finite Bhat (Bhat ⊗[B] B') := Module.Finite.of_injective θ' hθ'_inj
  exact ⟨Module.Finite.of_finite_tensorProduct_of_faithfullyFlat Bhat⟩

end LocalGRing

/-! ### Section 4: Excellent Domains of Dimension at Most Two are Japanese -/

section ExcellentDomain

/-- Every excellent domain of Krull dimension at most `2` is N-1. -/
theorem isN1_of_isExcellentRing_dim_le_two (D : Type u) [CommRing D] [IsDomain D]
    [IsExcellentRing D] (hdim : ringKrullDim D ≤ 2) : IsN1 D := by
  have hopen : IsOpen (regularLocus D) := IsJ1.isOpen_regularLocus
  let botPt : PrimeSpectrum D := ⟨⊥, Ideal.isPrime_bot⟩
  have hbot_mem : botPt ∈ regularLocus D := by
    rw [mem_regularLocus]
    have hfield : IsField (Localization.AtPrime (⊥ : Ideal D)) := by
      rw [IsLocalRing.isField_iff_maximalIdeal_eq,
        ← IsLocalization.AtPrime.map_eq_maximalIdeal (⊥ : Ideal D) (Localization.AtPrime _),
        Ideal.map_bot]
    let _ : Field (Localization.AtPrime (⊥ : Ideal D)) := hfield.toField
    infer_instance
  obtain ⟨_, ⟨f, rfl⟩, hbot_f, hf_sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hbot_mem hopen
  have hf0 : f ≠ 0 := by
    have : f ∉ (⊥ : Ideal D) := hbot_f
    rwa [Ideal.mem_bot] at this
  have hreg_Df : IsRegularRing (Localization.Away f) := by
    refine ⟨fun q _ ↦ ?_⟩
    let p : Ideal D := q.comap (algebraMap D (Localization.Away f))
    have : p.IsPrime := Ideal.IsPrime.comap _
    have hfp : f ∉ p := fun hmem ↦ ‹q.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem q hmem
      (IsLocalization.map_units (Localization.Away f) ⟨f, Submonoid.mem_powers f⟩))
    have hp_reg : IsRegularLocalRing (Localization.AtPrime p) :=
      mem_regularLocus.mp (hf_sub (show (⟨p, ‹_›⟩ : PrimeSpectrum D) ∈
        PrimeSpectrum.basicOpen f from hfp))
    have hloc := IsLocalization.localizationLocalizationAtPrimeIsoLocalization (.powers f) q
    exact IsRegularLocalRing.of_ringEquiv hloc.toRingEquiv
  have hnorm_Df : IsIntegrallyClosed (Localization.Away f) :=
    TauCeti.IsRegularRing.isIntegrallyClosed (Localization.Away f)
  refine IsN1.of_isIntegrallyClosed_localization_away_of_isN1_localization_atPrime hf0 hnorm_Df
    fun m _ ↦ ?_
  have hdim_m : ringKrullDim (Localization.AtPrime m) ≤ 2 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height m]
    exact (Ideal.height_le_ringKrullDim_of_ne_top ‹m.IsMaximal›.ne_top).trans hdim
  exact isN1_of_isLocalRing_isGRing_dim_le_two (Localization.AtPrime m) hdim_m

/-- Every excellent domain of Krull dimension at most `2` is Japanese. -/
theorem isJapanese_of_isExcellentRing_dim_le_two (A : Type u) [CommRing A] [IsDomain A]
    [IsExcellentRing A] (hdim : ringKrullDim A ≤ 2) : IsJapanese A := by
  classical
  let K := FractionRing A
  refine IsJapanese.of_finite_integralClosure K fun L _ _ _ _ _ ↦ ?_
  let b := Module.finBasis K L
  choose s hs using fun i ↦
    (Algebra.IsIntegral.isIntegral (R := K) (b i)).exists_multiple_integral_of_isLocalization A⁰
      (b i)
  let x : Fin (Module.finrank K L) → L := fun i ↦ (s i : A) • b i
  let D : Subalgebra A L := Algebra.adjoin A (Set.range x)
  have hD_fin : Module.Finite A D :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range x) (by
      rintro _ ⟨i, rfl⟩
      simpa only [x, Submonoid.smul_def] using hs i)
  have hD_faith : FaithfulSMul A D :=
    (faithfulSMul_iff_algebraMap_injective A D).mpr fun a₁ a₂ h ↦
      IsFractionRing.injective A K ((algebraMap K L).injective (by
        have hval := congrArg Subtype.val h
        simpa [IsScalarTower.algebraMap_apply A K L] using hval))
  have hD_frac : IsFractionRing D L := by
    rw [IsFractionRing, isLocalization_iff]
    refine ⟨fun d ↦ isUnit_iff_ne_zero.mpr (fun h0 ↦ nonZeroDivisors.ne_zero d.2 (Subtype.ext h0)),
      fun z ↦ ?_, fun {d₁ d₂} h ↦ ⟨1, by simpa using Subtype.ext h⟩⟩
    let c := b.repr z
    choose nd hden using fun i ↦ IsLocalization.mk'_surjective A⁰ (c i)
    let num : Fin (Module.finrank K L) → A := fun i ↦ (nd i).1
    let den : Fin (Module.finrank K L) → A⁰ := fun i ↦ (nd i).2
    let uA : A⁰ := (∏ i, den i) * (∏ i, s i)
    let uD : D⁰ := ⟨algebraMap A D uA.1, mem_nonZeroDivisors_of_ne_zero (fun h0 ↦
      nonZeroDivisors.ne_zero uA.2 (FaithfulSMul.algebraMap_injective A D (by rwa [map_zero])))⟩
    have hmemD : algebraMap A L uA.1 * z ∈ D := by
      have hz_eq : z = ∑ i, c i • b i := (b.sum_repr z).symm
      rw [hz_eq, Finset.mul_sum]
      refine sum_mem fun i _ ↦ ?_
      have hu_fac : algebraMap A L uA.1 * (c i • b i) =
          algebraMap A L (num i * (∏ j ∈ Finset.univ.erase i, (den j : A)) *
            (∏ j ∈ Finset.univ.erase i, (s j : A))) * x i := by
        have hden_prod : (∏ j : Fin (Module.finrank K L), (den j : A)) =
            (den i : A) * ∏ j ∈ Finset.univ.erase i, (den j : A) :=
          (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
        have hs_prod : (∏ j : Fin (Module.finrank K L), (s j : A)) =
            (s i : A) * ∏ j ∈ Finset.univ.erase i, (s j : A) :=
          (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
        have hci : algebraMap A K (den i : A) * c i = algebraMap A K (num i) := by
          rw [← hden i]; dsimp only [num, den]; rw [mul_comm, IsLocalization.mk'_spec]
        have hciL : algebraMap A L (den i : A) * algebraMap K L (c i) = algebraMap A L (num i) := by
          rw [IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A K L,
            ← map_mul, hci]
        have huA_coe : (uA : A) =
            (den i : A) * (∏ j ∈ Finset.univ.erase i, (den j : A)) *
              ((s i : A) * ∏ j ∈ Finset.univ.erase i, (s j : A)) := by
          have h1 : (uA : A) = (∏ j, (den j : A)) * (∏ j, (s j : A)) := by
            change Submonoid.subtype A⁰ ((∏ j, den j) * (∏ j, s j)) = _
            rw [map_mul, map_prod, map_prod]
            rfl
          rw [h1, hden_prod, hs_prod]
        rw [huA_coe, Algebra.smul_def, show x i = algebraMap A L (s i : A) * b i from by
          simp [x, Algebra.smul_def]]
        simp only [map_mul]
        calc algebraMap A L (den i : A) * algebraMap A L (∏ j ∈ Finset.univ.erase i, (den j : A)) *
              (algebraMap A L (s i : A) * algebraMap A L (∏ j ∈ Finset.univ.erase i, (s j : A))) *
              (algebraMap K L (c i) * b i)
            = (algebraMap A L (den i : A) * algebraMap K L (c i)) *
                algebraMap A L (∏ j ∈ Finset.univ.erase i, (den j : A)) *
                algebraMap A L (∏ j ∈ Finset.univ.erase i, (s j : A)) *
                (algebraMap A L (s i : A) * b i) := by ring
          _ = algebraMap A L (num i) * algebraMap A L (∏ j ∈ Finset.univ.erase i, (den j : A)) *
                algebraMap A L (∏ j ∈ Finset.univ.erase i, (s j : A)) *
                (algebraMap A L (s i : A) * b i) := by rw [hciL]
      rw [hu_fac]
      exact D.mul_mem (D.algebraMap_mem _) (Algebra.subset_adjoin ⟨i, rfl⟩)
    refine ⟨(⟨algebraMap A L uA.1 * z, hmemD⟩, uD), ?_⟩
    change z * algebraMap A L uA.1 = algebraMap A L uA.1 * z
    ring
  have hD_exc : IsExcellentRing D := IsExcellentRing.of_finite (R := A)
  have hD_dim : ringKrullDim D ≤ 2 := by
    have : Algebra.IsIntegral A D := Algebra.IsIntegral.of_finite A D
    rw [TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := A) (S := D)]
    exact hdim
  have hD_N1 : IsN1 D := isN1_of_isExcellentRing_dim_le_two D hD_dim
  have : Module.Finite D (integralClosure D L) := IsN1.finite_integralClosure (R := D) L
  have : Module.Finite A (integralClosure D L) := Module.Finite.trans D _
  have : IsIntegralClosure (integralClosure D L) A L :=
    TauCeti.IsIntegralClosure.tower_bot (A := D)
  exact Module.Finite.equiv
    (IsIntegralClosure.equiv A (integralClosure D L) L (integralClosure A L)).toLinearEquiv

end ExcellentDomain

end TauCeti.Excellence

namespace AlgebraicGeometry

/-! ### Section 5: Main Theorems for Excellent Rings and Schemes of Dimension at Most Two -/

section MainTheorems

/-- **Every excellent ring of Krull dimension at most `2` is Nagata.** -/
theorem isNagata_of_isExcellentRing_dim_le_two {R : Type u} [CommRing R]
    [TauCeti.Excellence.IsExcellentRing R] (hdim : ringKrullDim R ≤ 2) :
    TauCeti.Ring.IsNagata R where
  toIsNoetherian := inferInstance
  isJapanese_quotient p _ := by
    have : Module.Finite R (R ⧸ p) := RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have : IsExcellentRing (R ⧸ p) := IsExcellentRing.of_finite (R := R)
    have hdimQ : ringKrullDim (R ⧸ p) ≤ 2 := (ringKrullDim_quotient_le p).trans hdim
    exact TauCeti.Excellence.isJapanese_of_isExcellentRing_dim_le_two (R ⧸ p) hdimQ

/-- **Every Noetherian excellent scheme of topological Krull dimension at most `2` is a Nagata
scheme.** -/
theorem isNagataScheme_of_isExcellentScheme_dim_le_two (X : Scheme.{u}) [IsNoetherian X]
    [AlgebraicGeometry.IsExcellentScheme X] (hdim : topologicalKrullDim X ≤ 2) :
    AlgebraicGeometry.IsNagataScheme X where
  isNagata_section_affineOpens U := by
    have _ := ‹IsNoetherian X›
    have hU : ringKrullDim Γ(X, U) ≤ 2 := by
      have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
      calc ringKrullDim Γ(X, U)
          = topologicalKrullDim (Spec Γ(X, U)) :=
            (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).symm
        _ ≤ topologicalKrullDim X :=
            U.2.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le
        _ ≤ 2 := hdim
    exact isNagata_of_isExcellentRing_dim_le_two hU

end MainTheorems

end AlgebraicGeometry
