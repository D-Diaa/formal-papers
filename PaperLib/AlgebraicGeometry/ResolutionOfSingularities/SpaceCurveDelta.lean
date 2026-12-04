/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SpaceCurveLocal

import Mathlib.RingTheory.DedekindDomain.Dvr
import TauCeti.RingTheory.Ideal.AffineBlowup
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Quotient

/-!
# 3D Local Space-Curve `δ`-Drop and Regular Space-Curve Stability

This file builds on `SpaceCurveLocal.lean` to prove the first two local commutative-algebra pillars
for 3-dimensional embedded resolution of singularities:

1. **3D local curve `δ`-drop under point blowup** (`sum_delta_affineBlowup_dim3_lt`,
   `delta_strictTransform_dim3_lt`, `exists_strictTransform_closed_point_dim3`,
   `isN1_strictTransform_dim3`):
   Given a 3D regular local ring `S` with regular parameters `(u, v, z)` and a singular height-2
   N-1 prime `p`, the sum of `deltaAtQuotient p_j Q` over any disjointly partitioned finite set of
   closed strict-transform points on the three affine charts `B_u, B_v, B_z` is strictly less than
   `deltaInvariant (S ⧸ p)`.

2. **3D local regular space-curve stability** (`span_pair_dim3_props`,
   `exists_regularSystem_of_isRegularLocalRing_quotient_dim3`,
   `regularSpaceCurve_strictTransform_regular`):
   If `Ideal.span {u, v, z} = maximalIdeal S` and `p = Ideal.span {u, z}`, charts `B_u` and `B_z`
   have no strict-transform primes outside the exceptional divisor, and on chart `B_v` the strict
   transform is `Ideal.span {u/v, z/v}` with unique closed point `(u/v, v, z/v)` over `𝔪_S`, where
   the localized strict transform remains a regular space curve with `δ = 0`.
-/

@[expose] public section

open IsLocalRing TauCeti.Localization

namespace AlgebraicGeometry

universe u

/-! ### Section 1: 3D local space-curve `δ`-drop under point blowup -/

section Dim3CurveDeltaDrop

variable {S : Type u} [CommRing S] [IsRegularLocalRing S]

/-- Index type for closed strict-transform points across the 3 blowup charts `B_u, B_v, B_z`. -/
private abbrev Dim3ChartIdx (u v z : S) (p : Ideal S) [p.IsPrime] :=
  Σ j : { j : Fin 3 // paramTuple u v z j ∉ p },
    { Q : PrimeSpectrum ((maximalIdeal S).affineBlowup (paramTuple u v z j.1)
        (Localization.Away (paramTuple u v z j.1))) //
      affineBlowupStrictTransformPrime p j.2 ≤ Q.asIdeal }

/-- Opaque-Dedekind helper verifying that a 1D local overring `B` contained in `D_M` is dominated
by `D_M` (`maximalIdeal D_M ∩ B = maximalIdeal B`). -/
private lemma mem_maximalIdeal_dvr_iff_of_dim_one {A D K : Type u} [CommRing A]
    [IsLocalRing A] [CommRing D] [IsDomain D] [Field K] [Algebra A K] [IsFractionRing A K]
    [Algebra D K] [IsFractionRing D K] [Algebra A D] [IsScalarTower A D K] [Algebra.IsIntegral A D]
    (M : Ideal D) [M.IsMaximal] (B : Subalgebra A K) [IsLocalRing B] (hdimB : ringKrullDim B = 1)
    {a : A} (ham : a ∈ maximalIdeal A) (ha0 : a ≠ 0)
    (hsub : (B : Set K) ⊆ (Localization.subalgebra.ofField K M.primeCompl
      (primeCompl_le_nonZeroDivisors M) : Set K)) (x : B) :
    let VM := Localization.subalgebra.ofField K M.primeCompl (primeCompl_le_nonZeroDivisors M)
    let _ : IsLocalRing VM := IsLocalization.AtPrime.isLocalRing VM M
    x ∈ maximalIdeal B ↔ (⟨x.1, hsub x.2⟩ : VM) ∈ maximalIdeal VM := by
  intro VM _
  have hM_comapA : M.comap (algebraMap A D) = maximalIdeal A :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
      (algebraMap A D) (Algebra.IsIntegral.isIntegral (R := A)) M)
  let inc : B →+* VM :=
    (Subalgebra.inclusion (show B ≤ VM.restrictScalars A from hsub)).toRingHom
  let P : Ideal B := (maximalIdeal VM).comap inc
  have hP_prime : P.IsPrime := (IsLocalRing.maximalIdeal.isMaximal VM).isPrime.comap inc
  have hP_ne : P ≠ ⊥ := fun h0 ↦ by
    have ha_in_P : algebraMap A B a ∈ P := by
      change inc (algebraMap A B a) ∈ maximalIdeal VM
      have hEq : inc (algebraMap A B a) = algebraMap D VM (algebraMap A D a) :=
        Subtype.ext (IsScalarTower.algebraMap_apply A D K a)
      rw [hEq]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff VM M _).mpr (hM_comapA.ge ham)
    rw [h0, Ideal.mem_bot] at ha_in_P
    exact ha0 (IsFractionRing.injective A K
      ((congrArg Subtype.val ha_in_P).trans (map_zero _).symm))
  have hP_eq : P = maximalIdeal B := by
    by_contra hneq
    let ser : LTSeries (PrimeSpectrum B) :=
      { length := 2
        toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨P, hP_prime⟩,
          ⟨maximalIdeal B, (IsLocalRing.maximalIdeal.isMaximal B).isPrime⟩]
        step := fun i ↦ by
          fin_cases i
          · exact bot_lt_iff_ne_bot.mpr hP_ne
          · exact lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hP_prime.ne_top) hneq }
    have h2 : (2 : WithBot ℕ∞) ≤ ringKrullDim B := by
      rw [ringKrullDim, Order.krullDim_eq_iSup_length]
      exact WithBot.coe_le_coe.mpr
        (le_iSup (fun t : LTSeries (PrimeSpectrum B) ↦ (t.length : ℕ∞)) ser)
    rw [hdimB] at h2; exact absurd h2 (by decide)
  change x ∈ maximalIdeal B ↔ x ∈ P; rw [hP_eq]

private lemma paramTuple_mem_maximalIdeal {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (i : Fin 3) :
    paramTuple u v z i ∈ maximalIdeal S := by
  rw [← span_range_paramTuple hspan]; exact Ideal.subset_span ⟨i, rfl⟩

private lemma isLocalRing_of_ringEquiv {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    [IsLocalRing R₁] (e : R₁ ≃+* R₂) : IsLocalRing R₂ :=
  let _ : Nontrivial R₂ := e.symm.toEquiv.nontrivial
  IsLocalRing.of_surjective' e.toRingHom e.surjective

private lemma mem_maximalIdeal_of_ringEquiv {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    [IsLocalRing R₁] [IsLocalRing R₂] (e : R₁ ≃+* R₂) {x : R₁} :
    e x ∈ maximalIdeal R₂ ↔ x ∈ maximalIdeal R₁ := by
  rw [← IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective]
  exact ⟨fun h ↦ by
    obtain ⟨w, hw, hw_eq⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp h
    exact e.injective hw_eq ▸ hw, fun h ↦ Ideal.mem_map_of_mem _ h⟩

private lemma maximalIdeal_eq_span_singleton_of_ringEquiv {R₁ R₂ : Type u} [CommRing R₁]
    [CommRing R₂] [IsLocalRing R₁] [IsLocalRing R₂] (e : R₁ ≃+* R₂) {x : R₁} {y : R₂}
    (hx : maximalIdeal R₁ = Ideal.span {x}) (hxy : e x = y) :
    maximalIdeal R₂ = Ideal.span {y} := by
  rw [← IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective, hx,
    Ideal.map_span, Set.image_singleton]
  exact congrArg (fun t ↦ Ideal.span {t}) hxy

private lemma dom_of_subalgebra_eq {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    [IsLocalRing A] {B₁ B₂ : Subalgebra A K} (hEq : B₁ = B₂)
    (h1 : IsLocalRing B₁) (h2 : IsLocalRing B₂)
    (hdom : ∀ c ∈ maximalIdeal A, @algebraMap A B₂ _ _ _ c ∈ @maximalIdeal B₂ _ h2)
    {c : A} (hc : c ∈ maximalIdeal A) :
    @algebraMap A B₁ _ _ _ c ∈ @maximalIdeal B₁ _ h1 := by
  subst hEq; exact hdom c hc

/-- Same-chart disjointness: two distinct primes `Q₁, Q₂` on the same blowup chart `j` cannot both
have their strict-transform localizations contained in the same DVR `D_M`. -/
private lemma disjM_same_chart_of_opaque {D : Type u} [CommRing D] [IsDomain D]
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (p : Ideal S) [p.IsPrime] [IsLocalRing (S ⧸ p)]
    [Algebra (S ⧸ p) D] [Algebra D (FractionRing (S ⧸ p))]
    [IsFractionRing D (FractionRing (S ⧸ p))]
    [IsScalarTower (S ⧸ p) D (FractionRing (S ⧸ p))] [Algebra.IsIntegral (S ⧸ p) D]
    (j : { j : Fin 3 // paramTuple u v z j ∉ p })
    (Q₁ Q₂ : { Q : PrimeSpectrum ((maximalIdeal S).affineBlowup (paramTuple u v z j.1)
        (Localization.Away (paramTuple u v z j.1))) //
      affineBlowupStrictTransformPrime p j.2 ≤ Q.asIdeal })
    (hne : Q₁ ≠ Q₂)
    (hloc₁ : let _ : Q₁.1.asIdeal.IsPrime := Q₁.1.isPrime
      IsLocalRing (strictTransformSubalgebra j.2 Q₁.1.asIdeal Q₁.2))
    (hloc₂ : let _ : Q₂.1.asIdeal.IsPrime := Q₂.1.isPrime
      IsLocalRing (strictTransformSubalgebra j.2 Q₂.1.asIdeal Q₂.2))
    (hdim₁ : let _ : Q₁.1.asIdeal.IsPrime := Q₁.1.isPrime
      ringKrullDim (strictTransformSubalgebra j.2 Q₁.1.asIdeal Q₁.2) = 1)
    (hdim₂ : let _ : Q₂.1.asIdeal.IsPrime := Q₂.1.isPrime
      ringKrullDim (strictTransformSubalgebra j.2 Q₂.1.asIdeal Q₂.2) = 1)
    (M : Ideal D) [M.IsMaximal]
    (h1M : let _ : Q₁.1.asIdeal.IsPrime := Q₁.1.isPrime
      (strictTransformSubalgebra j.2 Q₁.1.asIdeal Q₁.2 : Set (FractionRing (S ⧸ p))) ⊆
        (Localization.subalgebra.ofField (FractionRing (S ⧸ p)) M.primeCompl
          (primeCompl_le_nonZeroDivisors M) : Set (FractionRing (S ⧸ p))))
    (h2M : let _ : Q₂.1.asIdeal.IsPrime := Q₂.1.isPrime
      (strictTransformSubalgebra j.2 Q₂.1.asIdeal Q₂.2 : Set (FractionRing (S ⧸ p))) ⊆
        (Localization.subalgebra.ofField (FractionRing (S ⧸ p)) M.primeCompl
          (primeCompl_le_nonZeroDivisors M) : Set (FractionRing (S ⧸ p)))) : False := by
  let A := S ⧸ p; let K := FractionRing A
  let VM := Localization.subalgebra.ofField K M.primeCompl (primeCompl_le_nonZeroDivisors M)
  have _ : IsLocalRing VM := IsLocalization.AtPrime.isLocalRing VM M
  let φ := affineBlowupToFractionRing p j.2
  have _ : FaithfulSMul φ.range K :=
    (faithfulSMul_iff_algebraMap_injective φ.range K).mpr Subtype.val_injective
  have _ : IsFractionRing φ.range K := isFractionRing_affineBlowupRange j.2
  have haA_m : Ideal.Quotient.mk p (paramTuple u v z j.1) ∈ maximalIdeal A := by
    have hm := IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk p)
      Ideal.Quotient.mk_surjective
    change Ideal.Quotient.mk p (paramTuple u v z j.1) ∈ maximalIdeal (S ⧸ p)
    rw [← hm]; refine Ideal.mem_map_of_mem _ ?_
    rw [← span_range_paramTuple hspan]
    exact Ideal.subset_span (Set.mem_range_self j.1)
  have haA_0 : Ideal.Quotient.mk p (paramTuple u v z j.1) ≠ 0 := fun h0 ↦
    j.2 (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hcomap : ∀ X : { Q : PrimeSpectrum ((maximalIdeal S).affineBlowup
      (paramTuple u v z j.1) (Localization.Away (paramTuple u v z j.1))) //
      affineBlowupStrictTransformPrime p j.2 ≤ Q.asIdeal },
      (X.1.asIdeal.map φ.rangeRestrict).comap φ.rangeRestrict = X.1.asIdeal := fun X ↦ by
    rw [Ideal.comap_map_of_surjective _ φ.rangeRestrict_surjective, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.mpr fun _ hb ↦ X.2 (RingHom.mem_ker.mpr (congrArg Subtype.val hb))
  have hq_prime : ∀ X : { Q : PrimeSpectrum ((maximalIdeal S).affineBlowup
      (paramTuple u v z j.1) (Localization.Away (paramTuple u v z j.1))) //
      affineBlowupStrictTransformPrime p j.2 ≤ Q.asIdeal },
      (X.1.asIdeal.map φ.rangeRestrict).IsPrime := fun X ↦
    Ideal.map_isPrime_of_surjective φ.rangeRestrict_surjective
      (fun _ hb ↦ X.2 (RingHom.mem_ker.mpr (congrArg Subtype.val hb)))
  have hchar : ∀ (X : { Q : PrimeSpectrum ((maximalIdeal S).affineBlowup
      (paramTuple u v z j.1) (Localization.Away (paramTuple u v z j.1))) //
      affineBlowupStrictTransformPrime p j.2 ≤ Q.asIdeal }),
      let _ : X.1.asIdeal.IsPrime := X.1.isPrime
      IsLocalRing (strictTransformSubalgebra j.2 X.1.asIdeal X.2) →
      ringKrullDim (strictTransformSubalgebra j.2 X.1.asIdeal X.2) = 1 →
      (hXM : (strictTransformSubalgebra j.2 X.1.asIdeal X.2 : Set K) ⊆ (VM : Set K)) →
      ∀ y : φ.range, y ∈ X.1.asIdeal.map φ.rangeRestrict ↔
        (⟨y.1, hXM ((Localization.subalgebra.ofField K (X.1.asIdeal.map φ.rangeRestrict).primeCompl
          (@primeCompl_le_nonZeroDivisors _ _ _ _ (hq_prime X))).algebraMap_mem y)⟩ : VM) ∈
          maximalIdeal VM := by
    intro X _ hlocX hdimX hXM y
    let q := X.1.asIdeal.map φ.rangeRestrict
    have _ : q.IsPrime := hq_prime X
    let Vq := Localization.subalgebra.ofField K q.primeCompl (primeCompl_le_nonZeroDivisors q)
    have _ : IsLocalRing Vq := IsLocalization.AtPrime.isLocalRing Vq q
    let B_X := strictTransformSubalgebra j.2 X.1.asIdeal X.2
    have _ : IsLocalRing B_X := hlocX
    let eLoc : Vq ≃+* B_X := strictTransformSubalgebraEquivLoc j.2 X.1.asIdeal X.2
    have h1 := (IsLocalization.AtPrime.to_map_mem_maximal_iff Vq q y).symm
    have h2 := (mem_maximalIdeal_of_ringEquiv eLoc (x := algebraMap φ.range Vq y)).symm
    have h3 := mem_maximalIdeal_dvr_iff_of_dim_one (A := A) (D := D) (K := K) M B_X hdimX
      haA_m haA_0 hXM (eLoc (algebraMap φ.range Vq y))
    exact h1.trans (h2.trans h3)
  apply hne ∘ Subtype.ext ∘ PrimeSpectrum.ext
  rw [← hcomap Q₁, ← hcomap Q₂]; congr 1; ext y
  exact (hchar Q₁ hloc₁ hdim₁ h1M y).trans (hchar Q₂ hloc₂ hdim₂ h2M y).symm

/-- Cross-chart disjointness: if `i₁.1.1 < i₂.1.1` and `divBy a₁ a₂ ∈ Q₂`, then `D_M` cannot
contain both strict-transform localizations `B₁` and `B₂`. -/
private lemma disjM_diff_chart_of_opaque {D : Type u} [CommRing D] [IsDomain D]
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (p : Ideal S) [p.IsPrime] [IsLocalRing (S ⧸ p)]
    [Algebra (S ⧸ p) D] [Algebra D (FractionRing (S ⧸ p))]
    [IsFractionRing D (FractionRing (S ⧸ p))]
    [IsScalarTower (S ⧸ p) D (FractionRing (S ⧸ p))] [Algebra.IsIntegral (S ⧸ p) D]
    (i₁ i₂ : Dim3ChartIdx u v z p) (hlt : i₁.1.1 < i₂.1.1)
    (hloc₂ : let _ : i₂.2.1.asIdeal.IsPrime := i₂.2.1.isPrime
      IsLocalRing (strictTransformSubalgebra i₂.1.2 i₂.2.1.asIdeal i₂.2.2))
    (hdim₂ : let _ : i₂.2.1.asIdeal.IsPrime := i₂.2.1.isPrime
      ringKrullDim (strictTransformSubalgebra i₂.1.2 i₂.2.1.asIdeal i₂.2.2) = 1)
    (hdiv : (⟨divBy (paramTuple u v z i₁.1.1) (paramTuple u v z i₂.1.1),
      Ideal.divBy_mem_affineBlowup (paramTuple_mem_maximalIdeal hspan i₁.1.1)⟩
        : (maximalIdeal S).affineBlowup (paramTuple u v z i₂.1.1)
          (Localization.Away (paramTuple u v z i₂.1.1))) ∈ i₂.2.1.asIdeal)
    (M : Ideal D) [M.IsMaximal]
    (h1 : let _ : i₁.2.1.asIdeal.IsPrime := i₁.2.1.isPrime
      (strictTransformSubalgebra i₁.1.2 i₁.2.1.asIdeal i₁.2.2 : Set (FractionRing (S ⧸ p))) ⊆
        (Localization.subalgebra.ofField (FractionRing (S ⧸ p)) M.primeCompl
          (primeCompl_le_nonZeroDivisors M) : Set (FractionRing (S ⧸ p))))
    (h2 : let _ : i₂.2.1.asIdeal.IsPrime := i₂.2.1.isPrime
      (strictTransformSubalgebra i₂.1.2 i₂.2.1.asIdeal i₂.2.2 : Set (FractionRing (S ⧸ p))) ⊆
        (Localization.subalgebra.ofField (FractionRing (S ⧸ p)) M.primeCompl
          (primeCompl_le_nonZeroDivisors M) : Set (FractionRing (S ⧸ p)))) : False := by
  let _ := hlt
  have _ : i₁.2.1.asIdeal.IsPrime := i₁.2.1.isPrime
  have _ : i₂.2.1.asIdeal.IsPrime := i₂.2.1.isPrime
  let A := S ⧸ p; let K := FractionRing A
  let VM := Localization.subalgebra.ofField K M.primeCompl (primeCompl_le_nonZeroDivisors M)
  have _ : IsLocalRing VM := IsLocalization.AtPrime.isLocalRing VM M
  let a₁ := paramTuple u v z i₁.1.1; let a₂ := paramTuple u v z i₂.1.1
  have ha₁m : a₁ ∈ maximalIdeal S := span_range_paramTuple hspan ▸ Ideal.subset_span ⟨i₁.1.1, rfl⟩
  have ha₂m : a₂ ∈ maximalIdeal S := span_range_paramTuple hspan ▸ Ideal.subset_span ⟨i₂.1.1, rfl⟩
  let φ₁ := affineBlowupToFractionRing p i₁.1.2; let φ₂ := affineBlowupToFractionRing p i₂.1.2
  have _ : FaithfulSMul φ₁.range K :=
    (faithfulSMul_iff_algebraMap_injective φ₁.range K).mpr Subtype.val_injective
  have _ : IsFractionRing φ₁.range K := isFractionRing_affineBlowupRange i₁.1.2
  have _ : FaithfulSMul φ₂.range K :=
    (faithfulSMul_iff_algebraMap_injective φ₂.range K).mpr Subtype.val_injective
  have _ : IsFractionRing φ₂.range K := isFractionRing_affineBlowupRange i₂.1.2
  let q₁ : Ideal φ₁.range := i₁.2.1.asIdeal.map φ₁.rangeRestrict
  let q₂ : Ideal φ₂.range := i₂.2.1.asIdeal.map φ₂.rangeRestrict
  have _ : q₁.IsPrime := Ideal.map_isPrime_of_surjective φ₁.rangeRestrict_surjective
    (fun _ hb ↦ i₁.2.2 (RingHom.mem_ker.mpr (congrArg Subtype.val hb)))
  have _ : q₂.IsPrime := Ideal.map_isPrime_of_surjective φ₂.rangeRestrict_surjective
    (fun _ hb ↦ i₂.2.2 (RingHom.mem_ker.mpr (congrArg Subtype.val hb)))
  let r₁ : K := algebraMap A K (Ideal.Quotient.mk p a₂) / algebraMap A K (Ideal.Quotient.mk p a₁)
  let r₂ : K := algebraMap A K (Ideal.Quotient.mk p a₁) / algebraMap A K (Ideal.Quotient.mk p a₂)
  let Vq₁ := Localization.subalgebra.ofField K q₁.primeCompl (primeCompl_le_nonZeroDivisors q₁)
  let Vq₂ := Localization.subalgebra.ofField K q₂.primeCompl (primeCompl_le_nonZeroDivisors q₂)
  let B₁ := strictTransformSubalgebra i₁.1.2 i₁.2.1.asIdeal i₁.2.2
  let B₂ := strictTransformSubalgebra i₂.1.2 i₂.2.1.asIdeal i₂.2.2
  have hr₁_mem : r₁ ∈ B₁ := by
    have hEq : r₁ = φ₁ ⟨divBy a₂ a₁, Ideal.divBy_mem_affineBlowup ha₂m⟩ :=
      (affineBlowupToFractionRing_divBy p i₁.1.2 ha₂m).symm
    rw [hEq]
    exact Vq₁.algebraMap_mem (φ₁.rangeRestrict ⟨divBy a₂ a₁, Ideal.divBy_mem_affineBlowup ha₂m⟩)
  have hr₂_mem : r₂ ∈ B₂ := by
    have hEq : r₂ = φ₂ ⟨divBy a₁ a₂, Ideal.divBy_mem_affineBlowup ha₁m⟩ :=
      (affineBlowupToFractionRing_divBy p i₂.1.2 ha₁m).symm
    rw [hEq]
    exact Vq₂.algebraMap_mem (φ₂.rangeRestrict ⟨divBy a₁ a₂, Ideal.divBy_mem_affineBlowup ha₁m⟩)
  have ha₂A_m : Ideal.Quotient.mk p a₂ ∈ maximalIdeal A := by
    have hm := IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk p)
      Ideal.Quotient.mk_surjective
    change Ideal.Quotient.mk p a₂ ∈ maximalIdeal (S ⧸ p)
    rw [← hm]; exact Ideal.mem_map_of_mem _ ha₂m
  have ha₂A_0 : Ideal.Quotient.mk p a₂ ≠ 0 := fun h0 ↦ i₂.1.2 (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hr₂_maxVM : (⟨r₂, h2 hr₂_mem⟩ : VM) ∈ maximalIdeal VM := by
    have _ : IsLocalRing Vq₂ := IsLocalization.AtPrime.isLocalRing Vq₂ q₂
    have _ : IsLocalRing B₂ := hloc₂
    let eLoc₂ : Vq₂ ≃+* B₂ := strictTransformSubalgebraEquivLoc i₂.1.2 i₂.2.1.asIdeal i₂.2.2
    refine (mem_maximalIdeal_dvr_iff_of_dim_one (A := A) (D := D) (K := K) M B₂ hdim₂
      ha₂A_m ha₂A_0 h2 ⟨r₂, hr₂_mem⟩).mp ?_
    have hmem := (IsLocalization.AtPrime.to_map_mem_maximal_iff Vq₂ q₂
      (φ₂.rangeRestrict ⟨divBy a₁ a₂, Ideal.divBy_mem_affineBlowup ha₁m⟩)).mpr
      (Ideal.mem_map_of_mem _ hdiv)
    have hEq : eLoc₂ (algebraMap φ₂.range Vq₂
        (φ₂.rangeRestrict ⟨divBy a₁ a₂, Ideal.divBy_mem_affineBlowup ha₁m⟩)) =
        (⟨r₂, hr₂_mem⟩ : B₂) :=
      Subtype.ext (affineBlowupToFractionRing_divBy p i₂.1.2 ha₁m)
    exact hEq ▸ (mem_maximalIdeal_of_ringEquiv eLoc₂).mpr hmem
  have ha₁K0 : algebraMap A K (Ideal.Quotient.mk p a₁) ≠ 0 := fun h0 ↦ i₁.1.2
    (Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective A K (h0.trans (map_zero _).symm)))
  have ha₂K0 : algebraMap A K (Ideal.Quotient.mk p a₂) ≠ 0 := fun h0 ↦ i₂.1.2
    (Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective A K (h0.trans (map_zero _).symm)))
  have h1_VM : (1 : VM) = ⟨r₁, h1 hr₁_mem⟩ * ⟨r₂, h2 hr₂_mem⟩ := Subtype.ext (by
    change (1 : K) = r₁ * r₂; dsimp only [r₁, r₂]; field_simp [ha₁K0, ha₂K0])
  exact (IsLocalRing.maximalIdeal.isMaximal VM).ne_top
    (Ideal.eq_top_of_isUnit_mem _ (h1_VM ▸ (maximalIdeal VM).mul_mem_left _ hr₂_maxVM) isUnit_one)

/-- Combined disjointness across all 3 charts over a maximal ideal `M` of `D`. -/
private lemma disjM_chart_of_opaque {D : Type u} [CommRing D] [IsDomain D]
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (p : Ideal S) [p.IsPrime] [IsLocalRing (S ⧸ p)]
    [Algebra (S ⧸ p) D] [Algebra D (FractionRing (S ⧸ p))]
    [IsFractionRing D (FractionRing (S ⧸ p))]
    [IsScalarTower (S ⧸ p) D (FractionRing (S ⧸ p))] [Algebra.IsIntegral (S ⧸ p) D]
    (s : Finset (Dim3ChartIdx u v z p))
    (hloc : ∀ idx ∈ s, let _ : idx.2.1.asIdeal.IsPrime := idx.2.1.isPrime
      IsLocalRing (strictTransformSubalgebra idx.1.2 idx.2.1.asIdeal idx.2.2))
    (hdimB : ∀ idx ∈ s, let _ : idx.2.1.asIdeal.IsPrime := idx.2.1.isPrime
      ringKrullDim (strictTransformSubalgebra idx.1.2 idx.2.1.asIdeal idx.2.2) = 1)
    (hpart : ∀ idx ∈ s, ∀ i : Fin 3, i < idx.1.1 →
      (⟨divBy (paramTuple u v z i) (paramTuple u v z idx.1.1), Ideal.divBy_mem_affineBlowup
        (span_range_paramTuple hspan ▸ Ideal.subset_span ⟨i, rfl⟩)⟩ :
        (maximalIdeal S).affineBlowup (paramTuple u v z idx.1.1)
          (Localization.Away (paramTuple u v z idx.1.1))) ∈ idx.2.1.asIdeal)
    {idx₁ idx₂ : Dim3ChartIdx u v z p} (hidx₁ : idx₁ ∈ s) (hidx₂ : idx₂ ∈ s) (hne : idx₁ ≠ idx₂)
    (M : Ideal D) [M.IsMaximal]
    (h1M : let _ : idx₁.2.1.asIdeal.IsPrime := idx₁.2.1.isPrime
      (strictTransformSubalgebra idx₁.1.2 idx₁.2.1.asIdeal idx₁.2.2 : Set (FractionRing (S ⧸ p))) ⊆
        (Localization.subalgebra.ofField (FractionRing (S ⧸ p)) M.primeCompl
          (primeCompl_le_nonZeroDivisors M) : Set (FractionRing (S ⧸ p))))
    (h2M : let _ : idx₂.2.1.asIdeal.IsPrime := idx₂.2.1.isPrime
      (strictTransformSubalgebra idx₂.1.2 idx₂.2.1.asIdeal idx₂.2.2 : Set (FractionRing (S ⧸ p))) ⊆
        (Localization.subalgebra.ofField (FractionRing (S ⧸ p)) M.primeCompl
          (primeCompl_le_nonZeroDivisors M) : Set (FractionRing (S ⧸ p)))) : False := by
  by_cases hj : idx₁.1.1 = idx₂.1.1
  · have h12 : idx₁.1 = idx₂.1 := Subtype.ext hj
    cases idx₁ with | mk j₁ Q₁ =>
    cases idx₂ with | mk j₂ Q₂ =>
    dsimp only at h12 hne; subst h12
    exact disjM_same_chart_of_opaque hspan p j₁ Q₁ Q₂ (fun h ↦ hne (congrArg (Sigma.mk j₁) h))
      (hloc ⟨j₁, Q₁⟩ hidx₁) (hloc ⟨j₁, Q₂⟩ hidx₂) (hdimB ⟨j₁, Q₁⟩ hidx₁) (hdimB ⟨j₁, Q₂⟩ hidx₂)
      M h1M h2M
  · rcases lt_or_gt_of_ne hj with hlt | hgt
    · exact disjM_diff_chart_of_opaque hspan p idx₁ idx₂ hlt (hloc idx₂ hidx₂) (hdimB idx₂ hidx₂)
        (hpart idx₂ hidx₂ idx₁.1.1 hlt) M h1M h2M
    · exact disjM_diff_chart_of_opaque hspan p idx₂ idx₁ hgt (hloc idx₁ hidx₁) (hdimB idx₁ hidx₁)
        (hpart idx₁ hidx₁ idx₂.1.1 hgt) M h2M h1M

/-- Every `w ∈ FractionRing (S ⧸ p)` preserving `maximalIdeal (S ⧸ p)` lies in every chart
strict-transform subalgebra `strictTransformSubalgebra hap Q hpQ`. -/
private lemma mem_strictTransformSubalgebra_of_end {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (p : Ideal S) [p.IsPrime]
    [IsLocalRing (S ⧸ p)] (j : Fin 3) (hap : paramTuple u v z j ∉ p)
    (Q : Ideal ((maximalIdeal S).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j)))) [Q.IsPrime]
    (hpQ : affineBlowupStrictTransformPrime p hap ≤ Q)
    (w : FractionRing (S ⧸ p))
    (hw : ∀ m ∈ maximalIdeal (S ⧸ p), ∃ m' ∈ maximalIdeal (S ⧸ p),
      w * algebraMap (S ⧸ p) (FractionRing (S ⧸ p)) m =
        algebraMap (S ⧸ p) (FractionRing (S ⧸ p)) m') :
    w ∈ strictTransformSubalgebra hap Q hpQ := by
  let a := paramTuple u v z j
  have haA_m : Ideal.Quotient.mk p a ∈ maximalIdeal (S ⧸ p) := by
    have hm := IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk p)
      Ideal.Quotient.mk_surjective
    rw [← hm]; refine Ideal.mem_map_of_mem _ ?_
    rw [← span_range_paramTuple hspan]; exact Ideal.subset_span ⟨j, rfl⟩
  obtain ⟨m', hm', hm'_eq⟩ := hw _ haA_m
  obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective m'
  have hr'_m : r' ∈ maximalIdeal S := mem_maximalIdeal_of_mk_mem hm'
  have haK0 : algebraMap (S ⧸ p) (FractionRing (S ⧸ p)) (Ideal.Quotient.mk p a) ≠ 0 := fun h0 ↦
    hap (Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective (S ⧸ p) (FractionRing (S ⧸ p)) (h0.trans (map_zero _).symm)))
  let φ := affineBlowupToFractionRing p hap
  have _ : FaithfulSMul φ.range (FractionRing (S ⧸ p)) :=
    (faithfulSMul_iff_algebraMap_injective φ.range (FractionRing (S ⧸ p))).mpr Subtype.val_injective
  have _ : IsFractionRing φ.range (FractionRing (S ⧸ p)) := isFractionRing_affineBlowupRange hap
  let q : Ideal φ.range := Q.map φ.rangeRestrict
  have _ : q.IsPrime := Ideal.map_isPrime_of_surjective φ.rangeRestrict_surjective
    (fun _ hb ↦ hpQ (RingHom.mem_ker.mpr (congrArg Subtype.val hb)))
  have hw_eq : w = φ ⟨divBy r' a, Ideal.divBy_mem_affineBlowup hr'_m⟩ := by
    rw [affineBlowupToFractionRing_divBy p hap hr'_m, ← hm'_eq, mul_div_cancel_right₀ _ haK0]
  exact hw_eq ▸ (Localization.subalgebra.ofField (FractionRing (S ⧸ p)) q.primeCompl
    (primeCompl_le_nonZeroDivisors q)).algebraMap_mem
    (φ.rangeRestrict ⟨divBy r' a, Ideal.divBy_mem_affineBlowup hr'_m⟩)

private lemma sum_delta_affineBlowup_dim3_lt_aux (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (p : Ideal S) [p.IsPrime] [IsLocalRing (S ⧸ p)]
    (hp_dim : ringKrullDim (S ⧸ p) = 1)
    [TauCeti.Ring.IsN1 (S ⧸ p)] (hp_sing : ¬ IsRegularLocalRing (S ⧸ p))
    (s : Finset (Dim3ChartIdx u v z p))
    (ha_mem : ∀ idx ∈ s, algebraMap S _ (paramTuple u v z idx.1.1) ∈ idx.2.1.asIdeal)
    (hpart : ∀ idx ∈ s, ∀ i : Fin 3, i < idx.1.1 →
      (⟨divBy (paramTuple u v z i) (paramTuple u v z idx.1.1), Ideal.divBy_mem_affineBlowup
        (span_range_paramTuple hspan ▸ Ideal.subset_span ⟨i, rfl⟩)⟩ :
        (maximalIdeal S).affineBlowup (paramTuple u v z idx.1.1)
          (Localization.Away (paramTuple u v z idx.1.1))) ∈ idx.2.1.asIdeal)
    (B : Dim3ChartIdx u v z p → Subalgebra (S ⧸ p) (FractionRing (S ⧸ p)))
    (hB_eq : ∀ (idx : Dim3ChartIdx u v z p), let _ : idx.2.1.asIdeal.IsPrime := idx.2.1.isPrime
      B idx = strictTransformSubalgebra idx.1.2 idx.2.1.asIdeal idx.2.2) :
    ∑ idx ∈ s, deltaInvariant (B idx) < deltaInvariant (S ⧸ p) := by
  have _ : IsFractionRing (integralClosure (S ⧸ p) (FractionRing (S ⧸ p)))
      (FractionRing (S ⧸ p)) :=
    (integralClosure_dedekind_and_finite_max (A := S ⧸ p) hp_dim).2.2.1
  have hloc : ∀ idx ∈ s, IsLocalRing (B idx) := fun idx hi ↦ by
    have _ : idx.2.1.asIdeal.IsPrime := idx.2.1.isPrime; rw [hB_eq idx]
    exact (strictTransformSubalgebra_props hdim hspan idx.1.1 p hp_dim idx.1.2
      idx.2.1.asIdeal idx.2.2 (ha_mem idx hi)).2.1
  have hnoeth : ∀ idx ∈ s, IsNoetherianRing (B idx) := fun idx hi ↦ by
    have _ : idx.2.1.asIdeal.IsPrime := idx.2.1.isPrime; rw [hB_eq idx]
    exact (strictTransformSubalgebra_props hdim hspan idx.1.1 p hp_dim idx.1.2
      idx.2.1.asIdeal idx.2.2 (ha_mem idx hi)).2.2.1
  have hdom : ∀ idx (hi : idx ∈ s), ∀ c ∈ maximalIdeal (S ⧸ p),
      let _ := hloc idx hi; algebraMap (S ⧸ p) (B idx) c ∈ maximalIdeal (B idx) := by
    intro idx hi c hc
    have _ : idx.2.1.asIdeal.IsPrime := idx.2.1.isPrime
    obtain ⟨_, hloc_s, _, _, hdom_s⟩ :=
      strictTransformSubalgebra_props hdim hspan idx.1.1 p hp_dim idx.1.2
        idx.2.1.asIdeal idx.2.2 (ha_mem idx hi)
    exact dom_of_subalgebra_eq (hB_eq idx) (hloc idx hi) hloc_s (hdom_s hloc_s) hc
  have hend : ∀ idx ∈ s, ∀ w : FractionRing (S ⧸ p),
      (∀ m ∈ maximalIdeal (S ⧸ p), ∃ m' ∈ maximalIdeal (S ⧸ p),
        w * algebraMap (S ⧸ p) (FractionRing (S ⧸ p)) m =
          algebraMap (S ⧸ p) (FractionRing (S ⧸ p)) m') →
      w ∈ B idx := fun idx _ w hw ↦ by
    have _ : idx.2.1.asIdeal.IsPrime := idx.2.1.isPrime; rw [hB_eq idx]
    exact mem_strictTransformSubalgebra_of_end hspan p idx.1.1 idx.1.2 idx.2.1.asIdeal idx.2.2 w hw
  have hdisjM : ∀ idx₁ ∈ s, ∀ idx₂ ∈ s, idx₁ ≠ idx₂ →
      ∀ (M : Ideal (integralClosure (S ⧸ p) (FractionRing (S ⧸ p)))) [M.IsMaximal],
        (B idx₁ : Set (FractionRing (S ⧸ p))) ⊆
          (Localization.subalgebra.ofField (FractionRing (S ⧸ p)) M.primeCompl
            (primeCompl_le_nonZeroDivisors M) : Set (FractionRing (S ⧸ p))) →
        (B idx₂ : Set (FractionRing (S ⧸ p))) ⊆
          (Localization.subalgebra.ofField (FractionRing (S ⧸ p)) M.primeCompl
            (primeCompl_le_nonZeroDivisors M) : Set (FractionRing (S ⧸ p))) → False := by
    intro idx₁ h1 idx₂ h2 hne M _ h1M h2M
    have hloc' : ∀ idx ∈ s, let _ : idx.2.1.asIdeal.IsPrime := idx.2.1.isPrime
        IsLocalRing (strictTransformSubalgebra idx.1.2 idx.2.1.asIdeal idx.2.2) := fun idx hi ↦ by
      have _ : idx.2.1.asIdeal.IsPrime := idx.2.1.isPrime
      exact (strictTransformSubalgebra_props hdim hspan idx.1.1 p hp_dim idx.1.2
        idx.2.1.asIdeal idx.2.2 (ha_mem idx hi)).2.1
    have hdimB' : ∀ idx ∈ s, let _ : idx.2.1.asIdeal.IsPrime := idx.2.1.isPrime
        ringKrullDim (strictTransformSubalgebra idx.1.2 idx.2.1.asIdeal idx.2.2) = 1 :=
      fun idx hi ↦ by
        have _ : idx.2.1.asIdeal.IsPrime := idx.2.1.isPrime
        exact (strictTransformSubalgebra_props hdim hspan idx.1.1 p hp_dim idx.1.2
          idx.2.1.asIdeal idx.2.2 (ha_mem idx hi)).2.2.2.1
    have h1M' : let _ : idx₁.2.1.asIdeal.IsPrime := idx₁.2.1.isPrime
        (strictTransformSubalgebra idx₁.1.2 idx₁.2.1.asIdeal idx₁.2.2 :
          Set (FractionRing (S ⧸ p))) ⊆
          (Localization.subalgebra.ofField (FractionRing (S ⧸ p)) M.primeCompl
            (primeCompl_le_nonZeroDivisors M) : Set (FractionRing (S ⧸ p))) := by
      intro _; rwa [← hB_eq idx₁]
    have h2M' : let _ : idx₂.2.1.asIdeal.IsPrime := idx₂.2.1.isPrime
        (strictTransformSubalgebra idx₂.1.2 idx₂.2.1.asIdeal idx₂.2.2 :
          Set (FractionRing (S ⧸ p))) ⊆
          (Localization.subalgebra.ofField (FractionRing (S ⧸ p)) M.primeCompl
            (primeCompl_le_nonZeroDivisors M) : Set (FractionRing (S ⧸ p))) := by
      intro _; rwa [← hB_eq idx₂]
    exact disjM_chart_of_opaque (D := integralClosure (S ⧸ p) (FractionRing (S ⧸ p)))
      hspan p s hloc' hdimB' hpart h1 h2 hne M h1M' h2M'
  exact sum_delta_over_localizations_lt hp_dim hp_sing s B hloc hnoeth hdom hend hdisjM

/-- **3D Local Curve `δ`-Drop under Point Blowup (3-Chart Sum)**:
Given a 3D regular local ring `S` (`ringKrullDim S = 3`) with `Ideal.span {u, v, z} = 𝔪_S`,
a singular height-2 N-1 prime `p`, and any finite family `s` of primes `Q` across the 3 blowup
charts `B_j` (`paramTuple j ∉ p`) containing `p_j` and `paramTuple j` and satisfying the disjoint
chart partition (`∀ i < j, divBy (paramTuple i) (paramTuple j) ∈ Q`), the sum of
`deltaAtQuotient p_j Q` over `s` is strictly less than `deltaInvariant (S ⧸ p)`. -/
theorem sum_delta_affineBlowup_dim3_lt (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (p : Ideal S) [p.IsPrime] (hp_dim : ringKrullDim (S ⧸ p) = 1)
    [TauCeti.Ring.IsN1 (S ⧸ p)] (hp_sing : ¬ IsRegularLocalRing (S ⧸ p))
    (s : Finset (Σ j : { j : Fin 3 // paramTuple u v z j ∉ p },
      { Q : PrimeSpectrum ((maximalIdeal S).affineBlowup (paramTuple u v z j.1)
          (Localization.Away (paramTuple u v z j.1))) //
        affineBlowupStrictTransformPrime p j.2 ≤ Q.asIdeal }))
    (ha_mem : ∀ idx ∈ s, algebraMap S _ (paramTuple u v z idx.1.1) ∈ idx.2.1.asIdeal)
    (hpart : ∀ idx ∈ s, ∀ i : Fin 3, i < idx.1.1 →
      (⟨divBy (paramTuple u v z i) (paramTuple u v z idx.1.1), Ideal.divBy_mem_affineBlowup
        (span_range_paramTuple hspan ▸ Ideal.subset_span ⟨i, rfl⟩)⟩ :
        (maximalIdeal S).affineBlowup (paramTuple u v z idx.1.1)
          (Localization.Away (paramTuple u v z idx.1.1))) ∈ idx.2.1.asIdeal) :
    ∑ idx ∈ s, deltaAtQuotient (affineBlowupStrictTransformPrime p idx.1.2) idx.2.1.asIdeal <
      deltaInvariant (S ⧸ p) := by
  have _ : IsLocalRing (S ⧸ p) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  let subB : Dim3ChartIdx u v z p → Subalgebra (S ⧸ p) (FractionRing (S ⧸ p)) := fun idx ↦
    let _ : idx.2.1.asIdeal.IsPrime := idx.2.1.isPrime
    strictTransformSubalgebra idx.1.2 idx.2.1.asIdeal idx.2.2
  have hsum_eq : ∑ idx ∈ s, deltaAtQuotient (affineBlowupStrictTransformPrime p idx.1.2)
      idx.2.1.asIdeal = ∑ idx ∈ s, deltaInvariant (subB idx) :=
    Finset.sum_congr rfl fun idx hi ↦ by
      have _ : idx.2.1.asIdeal.IsPrime := idx.2.1.isPrime
      have _ : ((affineBlowupStrictTransformPrime p idx.1.2).map
          (algebraMap _ (Localization.AtPrime idx.2.1.asIdeal))).IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint idx.2.1.asIdeal.primeCompl _
          (affineBlowupStrictTransformPrime p idx.1.2)
          (affineBlowupStrictTransformPrime_isPrime p idx.1.2)
          (Set.disjoint_left.mpr fun _ hx hP ↦ hx (idx.2.2 hP))
      rw [deltaAtQuotient_eq_deltaInvariant]
      exact deltaInvariant_eq_of_ringEquiv
        (Classical.choice (strictTransformSubalgebra_props hdim hspan idx.1.1 p hp_dim
          idx.1.2 idx.2.1.asIdeal idx.2.2 (ha_mem idx hi)).1)
  rw [hsum_eq]
  exact sum_delta_affineBlowup_dim3_lt_aux hdim hspan p hp_dim hp_sing s ha_mem hpart
    subB (fun _ ↦ rfl)

/-- **Single-point 3D local curve `δ`-drop**: for every chart `j : Fin 3` with `a ∉ p` and every
prime `Q` of `B_j` with `p_j ≤ Q` and `a ∈ Q`, `deltaAtQuotient p_j Q < deltaInvariant (S ⧸ p)`. -/
theorem delta_strictTransform_dim3_lt (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) (j : Fin 3)
    (p : Ideal S) [p.IsPrime] (hp_dim : ringKrullDim (S ⧸ p) = 1)
    [TauCeti.Ring.IsN1 (S ⧸ p)] (hp_sing : ¬ IsRegularLocalRing (S ⧸ p))
    (hap : paramTuple u v z j ∉ p)
    (Q : Ideal ((maximalIdeal S).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j)))) [Q.IsPrime]
    (hpQ : affineBlowupStrictTransformPrime p hap ≤ Q)
    (haQ : algebraMap S _ (paramTuple u v z j) ∈ Q) :
    deltaAtQuotient (affineBlowupStrictTransformPrime p hap) Q < deltaInvariant (S ⧸ p) := by
  let e : Equiv.Perm (Fin 3) := Equiv.swap 0 j
  let u' := paramTuple u v z (e 0)
  let v' := paramTuple u v z (e 1)
  let z' := paramTuple u v z (e 2)
  have hu'_eq : u' = paramTuple u v z j := by dsimp only [u', e]; rw [Equiv.swap_apply_left]
  have hspan' : Ideal.span {u', v', z'} = maximalIdeal S := by
    rw [← span_range_paramTuple hspan]; congr 1; ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, u', v', z']
    refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · rcases hx with rfl | rfl | rfl
      · exact ⟨e 0, rfl⟩
      · exact ⟨e 1, rfl⟩
      · exact ⟨e 2, rfl⟩
    · obtain ⟨k, rfl⟩ := e.surjective i
      fin_cases k
      · exact Or.inl hi.symm
      · exact Or.inr (Or.inl hi.symm)
      · exact Or.inr (Or.inr hi.symm)
  have h0_eq : paramTuple u' v' z' 0 = paramTuple u v z j := hu'_eq
  have haux : ∀ (a' : S) (_ : a' = paramTuple u' v' z' 0) (hap' : a' ∉ p)
      (Q' : Ideal ((maximalIdeal S).affineBlowup a' (Localization.Away a'))) [Q'.IsPrime],
      affineBlowupStrictTransformPrime p hap' ≤ Q' → algebraMap S _ a' ∈ Q' →
      deltaAtQuotient (affineBlowupStrictTransformPrime p hap') Q' < deltaInvariant (S ⧸ p) := by
    rintro _ rfl hap' Q' hQ' hpQ' haQ'
    let idx0 : Dim3ChartIdx u' v' z' p := ⟨⟨0, hap'⟩, ⟨⟨Q', hQ'⟩, hpQ'⟩⟩
    have hlt := sum_delta_affineBlowup_dim3_lt hdim hspan' p hp_dim hp_sing {idx0}
      (fun idx hidx ↦ by rw [Finset.mem_singleton.mp hidx]; exact haQ')
      (fun idx hidx i hi ↦ by
        rw [Finset.mem_singleton.mp hidx] at hi; exact absurd hi (Fin.not_lt_zero i))
    rwa [Finset.sum_singleton] at hlt
  exact haux (paramTuple u v z j) h0_eq.symm hap Q hpQ haQ

/-- Opaque-Dedekind helper constructing a closed strict-transform point `Q` on a blowup chart `B_j`
from a maximal ideal `M` of the 1D Dedekind normalization `D`. -/
private lemma exists_closed_point_from_dedekind_dvr {D K : Type u} [CommRing D]
    [IsDedekindDomain D] [Field K] [Algebra D K] [IsFractionRing D K]
    (hdimD : ringKrullDim D = 1) (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (p : Ideal S) [p.IsPrime] (hp_dim : ringKrullDim (S ⧸ p) = 1)
    [Algebra (S ⧸ p) D] [Algebra (S ⧸ p) K] [IsFractionRing (S ⧸ p) K]
    [IsScalarTower (S ⧸ p) D K] [Algebra.IsIntegral (S ⧸ p) D]
    [IsLocalRing (S ⧸ p)] (M : Ideal D) [M.IsMaximal] :
    ∃ (j : Fin 3) (hap : paramTuple u v z j ∉ p)
      (Q : Ideal ((maximalIdeal S).affineBlowup (paramTuple u v z j)
        (Localization.Away (paramTuple u v z j)))),
      Q.IsMaximal ∧ affineBlowupStrictTransformPrime p hap ≤ Q ∧
      algebraMap S _ (paramTuple u v z j) ∈ Q ∧ Q.comap (algebraMap S _) = maximalIdeal S := by
  let V := Localization.subalgebra.ofField K M.primeCompl (primeCompl_le_nonZeroDivisors M)
  have _ : IsDiscreteValuationRing V :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain D
      (maximal_ne_bot_of_dim_one hdimD (inferInstance : M.IsMaximal)) V
  have _ : IsLocalRing V := IsLocalization.AtPrime.isLocalRing V M
  let toV : S →+* V := (algebraMap D V).comp ((algebraMap (S ⧸ p) D).comp (Ideal.Quotient.mk p))
  have htoV_val : ∀ r : S, (toV r : K) = algebraMap (S ⧸ p) K (Ideal.Quotient.mk p r) := fun r ↦ by
    change algebraMap D K (algebraMap (S ⧸ p) D (Ideal.Quotient.mk p r)) = _
    exact (IsScalarTower.algebraMap_apply (S ⧸ p) D K _).symm
  have hex_notp : ∃ j : Fin 3, paramTuple u v z j ∉ p := by
    by_contra hall; push Not at hall
    have hp_eq : p = maximalIdeal S := le_antisymm (IsLocalRing.le_maximalIdeal ‹p.IsPrime›.ne_top)
      (by rw [← span_range_paramTuple hspan, Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact hall j)
    have hf : IsField (S ⧸ p) := (Ideal.Quotient.maximal_ideal_iff_isField_quotient p).mp
      (hp_eq ▸ IsLocalRing.maximalIdeal.isMaximal S)
    rw [ringKrullDim_eq_zero_of_isField hf] at hp_dim; exact absurd hp_dim (by decide)
  have hex_min : ∃ j : Fin 3, ∀ i : Fin 3, toV (paramTuple u v z j) ∣ toV (paramTuple u v z i) := by
    rcases dvr_dvd_total (toV (paramTuple u v z 0)) (toV (paramTuple u v z 1)) with h01 | h10
    · rcases dvr_dvd_total (toV (paramTuple u v z 0)) (toV (paramTuple u v z 2)) with h02 | h20
      · exact ⟨0, fun i ↦ by fin_cases i <;> [exact dvd_rfl; exact h01; exact h02]⟩
      · exact ⟨2, fun i ↦ by fin_cases i <;> [exact h20; exact h20.trans h01; exact dvd_rfl]⟩
    · rcases dvr_dvd_total (toV (paramTuple u v z 1)) (toV (paramTuple u v z 2)) with h12 | h21
      · exact ⟨1, fun i ↦ by fin_cases i <;> [exact h10; exact dvd_rfl; exact h12]⟩
      · exact ⟨2, fun i ↦ by fin_cases i <;> [exact h21.trans h10; exact h21; exact dvd_rfl]⟩
  obtain ⟨j, hj_min⟩ := hex_min
  let a := paramTuple u v z j
  have hap : a ∉ p := fun ha_p ↦ by
    obtain ⟨i₀, hi₀⟩ := hex_notp; obtain ⟨w, hw⟩ := hj_min i₀
    have ha0 : toV a = 0 := Subtype.ext (by
      rw [htoV_val, Ideal.Quotient.eq_zero_iff_mem.mpr ha_p, map_zero]; rfl)
    rw [ha0, zero_mul] at hw
    have hi0 : algebraMap (S ⧸ p) K (Ideal.Quotient.mk p (paramTuple u v z i₀)) = 0 :=
      (htoV_val _).symm.trans (congrArg Subtype.val hw)
    have hq0 : Ideal.Quotient.mk p (paramTuple u v z i₀) = 0 :=
      IsFractionRing.injective (S ⧸ p) K (hi0.trans (map_zero _).symm)
    exact hi₀ (Ideal.Quotient.eq_zero_iff_mem.mp hq0)
  let B := (maximalIdeal S).affineBlowup a (Localization.Away a)
  let φ : B →+* FractionRing (S ⧸ p) := affineBlowupToFractionRing p hap
  let eK : FractionRing (S ⧸ p) ≃ₐ[S ⧸ p] K :=
    IsLocalization.algEquiv (nonZeroDivisors (S ⧸ p)) (FractionRing (S ⧸ p)) K
  let φK : B →+* K := eK.toRingHom.comp φ
  have hφ_in_V : ∀ b : B, φK b ∈ V := fun b ↦ by
    have hgen : (maximalIdeal S).affineBlowup a (Localization.Away a) =
        Algebra.adjoin S ((fun x ↦ divBy (S := Localization.Away a) x a) ''
          Set.range (paramTuple u v z)) :=
      Ideal.affineBlowup_eq_adjoin_of_span_eq (span_range_paramTuple hspan)
    have hb : b.1 ∈ Algebra.adjoin S ((fun x ↦ divBy (S := Localization.Away a) x a) ''
        Set.range (paramTuple u v z)) := by rw [← hgen]; exact b.2
    let lift : Localization.Away a →+* K :=
      IsLocalization.Away.lift a (g := (algebraMap (S ⧸ p) K).comp (Ideal.Quotient.mk p))
        (isUnit_iff_ne_zero.mpr fun h0 ↦ hap (Ideal.Quotient.eq_zero_iff_mem.mp
          (IsFractionRing.injective (S ⧸ p) K (h0.trans (map_zero _).symm))))
    have hφK_eq : ∀ y : B, φK y = lift y.1 := fun y ↦ by
      have ha_unit : IsUnit (((algebraMap (S ⧸ p) (FractionRing (S ⧸ p))).comp
          (Ideal.Quotient.mk p)) a) :=
        isUnit_iff_ne_zero.mpr fun h0 ↦ hap (Ideal.Quotient.eq_zero_iff_mem.mp
          (IsFractionRing.injective (S ⧸ p) (FractionRing (S ⧸ p)) (h0.trans (map_zero _).symm)))
      have hcomp : eK.toRingHom.comp (IsLocalization.Away.lift a ha_unit) = lift :=
        IsLocalization.ringHom_ext (Submonoid.powers a) (RingHom.ext fun r ↦ by
          rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
            IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
          exact eK.commutes (Ideal.Quotient.mk p r))
      exact RingHom.congr_fun hcomp y.1
    rw [hφK_eq b]
    refine Algebra.adjoin_induction (p := fun y _ ↦ lift y ∈ V) ?_
      (fun r ↦ by
        rw [show lift (algebraMap S _ r) = algebraMap (S ⧸ p) K (Ideal.Quotient.mk p r) from
          IsLocalization.Away.lift_eq (x := a) (S := Localization.Away a) _ _]
        exact (htoV_val r).symm ▸ (toV r).2)
      (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
      (fun _ _ _ _ h1 h2 ↦ by rw [map_mul]; exact mul_mem h1 h2) hb
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have him : paramTuple u v z i ∈ maximalIdeal S :=
      span_range_paramTuple hspan ▸ Ideal.subset_span ⟨i, rfl⟩
    have hdiv_eq : lift (divBy (paramTuple u v z i) a) =
        algebraMap (S ⧸ p) K (Ideal.Quotient.mk p (paramTuple u v z i)) /
          algebraMap (S ⧸ p) K (Ideal.Quotient.mk p a) := by
      have := congrArg eK (affineBlowupToFractionRing_divBy p hap him)
      rw [map_div₀, eK.commutes, eK.commutes] at this
      exact (hφK_eq ⟨divBy _ a, Ideal.divBy_mem_affineBlowup him⟩).symm.trans this
    rw [hdiv_eq]
    obtain ⟨w, hw⟩ := hj_min i
    have haK0 : algebraMap (S ⧸ p) K (Ideal.Quotient.mk p a) ≠ 0 := fun h0 ↦
      hap (Ideal.Quotient.eq_zero_iff_mem.mp
        (IsFractionRing.injective (S ⧸ p) K (h0.trans (map_zero _).symm)))
    have hwK : algebraMap (S ⧸ p) K (Ideal.Quotient.mk p (paramTuple u v z i)) =
        algebraMap (S ⧸ p) K (Ideal.Quotient.mk p a) * (w : K) := by
      have h1 := congrArg Subtype.val hw
      rw [Subalgebra.coe_mul, htoV_val, htoV_val] at h1; exact h1
    exact (show algebraMap (S ⧸ p) K (Ideal.Quotient.mk p (paramTuple u v z i)) /
        algebraMap (S ⧸ p) K (Ideal.Quotient.mk p a) = (w : K) by
      rw [hwK, mul_div_cancel_left₀ _ haK0]) ▸ w.2
  let φV : B →+* V :=
    { toFun := fun b ↦ ⟨φK b, hφ_in_V b⟩
      map_one' := Subtype.ext (map_one φK)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul φK _ _)
      map_zero' := Subtype.ext (map_zero φK)
      map_add' := fun _ _ ↦ Subtype.ext (map_add φK _ _) }
  let Q : Ideal B := (maximalIdeal V).comap φV
  have hQ_prime : Q.IsPrime := (IsLocalRing.maximalIdeal.isMaximal V).isPrime.comap φV
  have hpQ : affineBlowupStrictTransformPrime p hap ≤ Q := fun b hb ↦ by
    change φV b ∈ maximalIdeal V
    rw [show φV b = 0 from Subtype.ext (by
      change eK (φ b) = 0; rw [RingHom.mem_ker.mp hb, map_zero])]
    exact (maximalIdeal V).zero_mem
  have hM_comapA : M.comap (algebraMap (S ⧸ p) D) = maximalIdeal (S ⧸ p) :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
      (algebraMap (S ⧸ p) D) (Algebra.IsIntegral.isIntegral (R := S ⧸ p)) M)
  have hQ_comap : Q.comap (algebraMap S B) = maximalIdeal S :=
    IsLocalRing.eq_maximalIdeal ((IsLocalRing.maximalIdeal.isMaximal S).eq_of_le
      (hQ_prime.comap (algebraMap S B)).ne_top (fun r hr ↦ by
        change φV (algebraMap S B r) ∈ maximalIdeal V
        have hEq : φV (algebraMap S B r) = toV r := Subtype.ext (by
          change eK (φ (algebraMap S B r)) = (toV r : K)
          rw [affineBlowupToFractionRing_algebraMap, eK.commutes, htoV_val])
        rw [hEq]
        refine (IsLocalization.AtPrime.to_map_mem_maximal_iff V M _).mpr (hM_comapA.ge ?_)
        have hm := IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk p)
          Ideal.Quotient.mk_surjective
        rw [← hm]; exact Ideal.mem_map_of_mem _ hr) ▸ IsLocalRing.maximalIdeal.isMaximal S)
  have haQ : algebraMap S B a ∈ Q :=
    hQ_comap.ge (span_range_paramTuple hspan ▸ Ideal.subset_span ⟨j, rfl⟩)
  have hp_lt_Q : affineBlowupStrictTransformPrime p hap < Q :=
    lt_of_le_of_ne hpQ fun hEq ↦ notMem_affineBlowupStrictTransformPrime_param p hap (hEq ▸ haQ)
  exact ⟨j, hap, Q,
    ((affineBlowup_dim3_strictTransform_props hdim hspan j p hp_dim hap).2.1 Q hp_lt_Q).1,
    hpQ, haQ, hQ_comap⟩

/-- Existence of a chart `j : Fin 3` and a maximal ideal `Q` of `B_j` containing the strict
transform prime `p_j` and lying over `maximalIdeal S`. -/
theorem exists_strictTransform_closed_point_dim3 (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (p : Ideal S) [p.IsPrime] (hp_dim : ringKrullDim (S ⧸ p) = 1)
    [TauCeti.Ring.IsN1 (S ⧸ p)] :
    ∃ (j : Fin 3) (hap : paramTuple u v z j ∉ p)
      (Q : Ideal ((maximalIdeal S).affineBlowup (paramTuple u v z j)
        (Localization.Away (paramTuple u v z j)))),
      Q.IsMaximal ∧ affineBlowupStrictTransformPrime p hap ≤ Q ∧
      algebraMap S _ (paramTuple u v z j) ∈ Q ∧ Q.comap (algebraMap S _) = maximalIdeal S := by
  have _ : IsLocalRing (S ⧸ p) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  obtain ⟨_, _, _, _, _, hdim_ic, _, _⟩ :=
    integralClosure_dedekind_and_finite_max (A := S ⧸ p) hp_dim
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (integralClosure (S ⧸ p) (FractionRing (S ⧸ p)))
  have _ : M.IsMaximal := hM
  exact exists_closed_point_from_dedekind_dvr
    (D := integralClosure (S ⧸ p) (FractionRing (S ⧸ p))) (K := FractionRing (S ⧸ p))
    hdim_ic hdim hspan p hp_dim M

/-- **N-1 preservation under 3D point blowup**: for any chart `j : Fin 3` with `a ∉ p` and any prime
`Q` of `B_j` with `p_j ≤ Q` and `a ∈ Q`, the localized strict-transform quotient `(B_j)_Q ⧸ p_j`
is N-1 (`TauCeti.Ring.IsN1`). -/
theorem isN1_strictTransform_dim3 (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) (j : Fin 3)
    (p : Ideal S) [p.IsPrime] (hp_dim : ringKrullDim (S ⧸ p) = 1)
    [TauCeti.Ring.IsN1 (S ⧸ p)] (hap : paramTuple u v z j ∉ p)
    (Q : Ideal ((maximalIdeal S).affineBlowup (paramTuple u v z j)
      (Localization.Away (paramTuple u v z j)))) [Q.IsPrime]
    (hpQ : affineBlowupStrictTransformPrime p hap ≤ Q)
    (haQ : algebraMap S _ (paramTuple u v z j) ∈ Q) :
    TauCeti.Ring.IsN1 (Localization.AtPrime Q ⧸
      (affineBlowupStrictTransformPrime p hap).map (algebraMap _ (Localization.AtPrime Q))) := by
  classical
  have _ : IsLocalRing (S ⧸ p) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  obtain ⟨hne, hloc, hnoeth, _, hdom⟩ :=
    strictTransformSubalgebra_props hdim hspan j p hp_dim hap Q hpQ haQ
  let eBq := Classical.choice hne
  have _ := hloc
  have _ := hnoeth
  have _ : TauCeti.Ring.IsN1 _ := (prodSubalgebra_props hp_dim _ (hdom hloc)).1
  have _ : ((affineBlowupStrictTransformPrime p hap).map
      (algebraMap _ (Localization.AtPrime Q))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl (Localization.AtPrime Q)
      (affineBlowupStrictTransformPrime p hap) (affineBlowupStrictTransformPrime_isPrime p hap)
      (Set.disjoint_left.mpr fun _ hx hP ↦ hx (hpQ hP))
  exact isN1_of_ringEquiv eBq

end Dim3CurveDeltaDrop

/-! ### Section 2: 3D local regular space-curve stability and `δ = 0` characterization -/

section RegularSpaceCurveStability

variable {S : Type u} [CommRing S] [IsRegularLocalRing S]

/-- Nakayama helper: if `Ideal.span {u, v, z} = maximalIdeal S` in a 3D regular local ring `S`,
then `u ∉ maximalIdeal S ^ 2`. -/
theorem notMem_maximalIdeal_sq_of_span_three (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) :
    u ∉ maximalIdeal S ^ 2 := fun hu2 ↦ by
  have hle : maximalIdeal S ≤ Ideal.span {v, z} ⊔ maximalIdeal S • maximalIdeal S := by
    rw [smul_eq_mul, ← sq]
    conv_lhs => rw [← hspan]
    rw [Ideal.span_le]
    rintro a (rfl | rfl | rfl)
    · exact Ideal.mem_sup_right hu2
    · exact Ideal.mem_sup_left (Ideal.subset_span (Or.inl rfl))
    · exact Ideal.mem_sup_left (Ideal.subset_span (Or.inr rfl))
  have hmax_le : maximalIdeal S ≤ Ideal.span {v, z} :=
    Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
      (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal]) hle
  have hmax_eq : Ideal.span {v, z} = maximalIdeal S := le_antisymm
    (Ideal.span_le.mpr (by rintro a (rfl | rfl) <;> exact hspan ▸ Ideal.subset_span (by simp)))
    hmax_le
  have hrank_le : (maximalIdeal S).spanFinrank ≤ 2 := by
    rw [← hmax_eq]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans
      ((Set.ncard_insert_le v {z}).trans (by simp))
  have := spanFinrank_maximalIdeal_eq_three hdim; omega

/-- Basic properties of `p = Ideal.span {u, z}` when `Ideal.span {u, v, z} = maximalIdeal S` in a
3D regular local ring `S`: `S ⧸ p` is a 1D regular local ring (hence `p` is prime) and `v ∉ p`. -/
theorem span_pair_dim3_props (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) :
    let p : Ideal S := Ideal.span {u, z}
    IsRegularLocalRing (S ⧸ p) ∧ p.IsPrime ∧ ringKrullDim (S ⧸ p) = 1 ∧ v ∉ p := by
  intro p
  have hum : u ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
  have hu2 : u ∉ maximalIdeal S ^ 2 := notMem_maximalIdeal_sq_of_span_three hdim hspan
  have hu0 : u ≠ 0 := fun h0 ↦ hu2 (h0 ▸ zero_mem _)
  let q₁ : S →+* S ⧸ Ideal.span {u} := Ideal.Quotient.mk (Ideal.span {u})
  have _ : IsRegularLocalRing (S ⧸ Ideal.span {u}) :=
    TauCeti.IsRegularLocalRing.quotient_span_singleton hum hu2
  have hdim1 : ringKrullDim (S ⧸ Ideal.span {u}) = 2 := by
    have hsucc := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hu0) hum
    rw [hdim] at hsucc
    cases h1 : ringKrullDim (S ⧸ Ideal.span {u}) with
    | bot => rw [h1] at hsucc; exact absurd hsucc (by decide)
    | coe n =>
      rw [h1] at hsucc
      cases n with
      | top => exact absurd hsucc (by decide)
      | coe k =>
        have hk : k + 1 = 3 := by
          have : ((k + 1 : ℕ) : WithBot ℕ∞) = ((3 : ℕ) : WithBot ℕ∞) := by
            simpa [Nat.cast_add] using hsucc
          exact Nat.cast_injective (WithBot.coe_injective this)
        exact congrArg (fun m : ℕ ↦ ((m : ℕ∞) : WithBot ℕ∞)) (show k = 2 by omega)
  have hmax1 : Ideal.span {q₁ v, q₁ z} = maximalIdeal (S ⧸ Ideal.span {u}) := by
    have hm := IsLocalRing.map_maximalIdeal_of_surjective q₁ Ideal.Quotient.mk_surjective
    rw [← hm, ← hspan, Ideal.map_span]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ (rfl | rfl)
      · exact Ideal.subset_span ⟨v, by simp, rfl⟩
      · exact Ideal.subset_span ⟨z, by simp, rfl⟩
    · rintro _ ⟨w, hw | hw | hw, rfl⟩
      · rw [hw, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self u)]
        exact zero_mem _
      · rw [hw]; exact Ideal.subset_span (Or.inl rfl)
      · rw [hw]; exact Ideal.subset_span (Or.inr rfl)
  have hzm1 : q₁ z ∈ maximalIdeal (S ⧸ Ideal.span {u}) := hmax1 ▸ Ideal.subset_span (Or.inr rfl)
  have hz1_not_sq : q₁ z ∉ maximalIdeal (S ⧸ Ideal.span {u}) ^ 2 := fun hz2 ↦ by
    have hle : maximalIdeal (S ⧸ Ideal.span {u}) ≤ Ideal.span {q₁ v} ⊔
        maximalIdeal (S ⧸ Ideal.span {u}) • maximalIdeal (S ⧸ Ideal.span {u}) := by
      rw [smul_eq_mul, ← sq]
      conv_lhs => rw [← hmax1]
      rw [Ideal.span_le]
      rintro a (rfl | rfl)
      · exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
      · exact Ideal.mem_sup_right hz2
    have hmax_le : maximalIdeal (S ⧸ Ideal.span {u}) ≤ Ideal.span {q₁ v} :=
      Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
        (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal]) hle
    have hmax_eq : Ideal.span {q₁ v} = maximalIdeal (S ⧸ Ideal.span {u}) := le_antisymm
      (Ideal.span_le.mpr (by rintro _ rfl; exact hmax1 ▸ Ideal.subset_span (Or.inl rfl))) hmax_le
    have hrank_le : (maximalIdeal (S ⧸ Ideal.span {u})).spanFinrank ≤ 1 := by
      rw [← hmax_eq]
      exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans (by simp)
    have hrank2 : (maximalIdeal (S ⧸ Ideal.span {u})).spanFinrank = 2 := by
      have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := S ⧸ Ideal.span {u})
      rw [hdim1] at h
      exact Nat.cast_injective (WithBot.coe_injective (by simpa using h))
    omega
  have hz1_0 : q₁ z ≠ 0 := fun h0 ↦ hz1_not_sq (h0 ▸ zero_mem _)
  let Q₂ := (S ⧸ Ideal.span {u}) ⧸ Ideal.span {q₁ z}
  have _ : IsRegularLocalRing Q₂ :=
    TauCeti.IsRegularLocalRing.quotient_span_singleton hzm1 hz1_not_sq
  have hdim2 : ringKrullDim Q₂ = 1 := by
    have hsucc := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hz1_0) hzm1
    rw [hdim1] at hsucc
    cases h2 : ringKrullDim Q₂ with
    | bot => rw [h2] at hsucc; exact absurd hsucc (by decide)
    | coe n =>
      rw [h2] at hsucc
      cases n with
      | top => exact absurd hsucc (by decide)
      | coe k =>
        have hk : k + 1 = 2 := by
          have : ((k + 1 : ℕ) : WithBot ℕ∞) = ((2 : ℕ) : WithBot ℕ∞) := by
            simpa [Nat.cast_add] using hsucc
          exact Nat.cast_injective (WithBot.coe_injective this)
        exact congrArg (fun m : ℕ ↦ ((m : ℕ∞) : WithBot ℕ∞)) (show k = 1 by omega)
  have hker2 : RingHom.ker ((Ideal.Quotient.mk (Ideal.span {q₁ z})).comp q₁) = p := by
    ext r; simp only [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective w
      have hsub : r - z * t ∈ Ideal.span {u} :=
        Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_mul, hw, sub_self])
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hsub
      exact Ideal.mem_span_pair.mpr ⟨s, t, by linear_combination -hs⟩
    · intro hr
      obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.mp hr
      refine ⟨q₁ t, ?_⟩
      rw [← hst, map_add, map_mul, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self u), mul_zero, zero_add]
      ring
  have eQ : (S ⧸ p) ≃+* Q₂ := (Ideal.quotEquivOfEq hker2.symm).trans
    (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.mk_surjective.comp
      Ideal.Quotient.mk_surjective))
  have hreg_p : IsRegularLocalRing (S ⧸ p) := IsRegularLocalRing.of_ringEquiv eQ.symm
  have hp_prime : p.IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime p).mp TauCeti.IsRegularLocalRing.isDomain
  have hdim_p : ringKrullDim (S ⧸ p) = 1 := (ringKrullDim_eq_of_ringEquiv eQ).trans hdim2
  have hvp : v ∉ p := fun hv ↦ by
    have hmax_le : maximalIdeal S ≤ p := by
      rw [← hspan, Ideal.span_le]
      rintro a (rfl | rfl | rfl)
      · exact Ideal.subset_span (Or.inl rfl)
      · exact hv
      · exact Ideal.subset_span (Or.inr rfl)
    have hmax_eq : maximalIdeal S = p :=
      le_antisymm hmax_le (IsLocalRing.le_maximalIdeal hp_prime.ne_top)
    have hf : IsField (S ⧸ p) := (Ideal.Quotient.maximal_ideal_iff_isField_quotient p).mp
      (hmax_eq ▸ IsLocalRing.maximalIdeal.isMaximal S)
    rw [ringKrullDim_eq_zero_of_isField hf] at hdim_p; exact absurd hdim_p (by decide)
  exact ⟨hreg_p, hp_prime, hdim_p, hvp⟩

/-- A height-2 prime `p` (`ringKrullDim (S ⧸ p) = 1`) in a 3D regular local ring `S` has regular
quotient `S ⧸ p` iff `p = Ideal.span {u, z}` for a regular system of parameters
`Ideal.span {u, v, z} = maximalIdeal S`. -/
theorem exists_regularSystem_of_isRegularLocalRing_quotient_dim3 (hdim : ringKrullDim S = 3)
    (p : Ideal S) (hp_dim : ringKrullDim (S ⧸ p) = 1)
    [IsRegularLocalRing (S ⧸ p)] :
    ∃ u v z : S, Ideal.span {u, v, z} = maximalIdeal S ∧ p = Ideal.span {u, z} := by
  obtain ⟨size, count, gen, hle, hspan, hrank, hp_eq⟩ := Ideal.exists_regularSystem_of_quotient p
  have hsize : size = 3 := by have := spanFinrank_maximalIdeal_eq_three hdim; omega
  subst hsize
  have hspan3 : Ideal.span {gen 0, gen 2, gen 1} = maximalIdeal S := by
    rw [← hspan]; congr 1; ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · rcases hx with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
    · fin_cases i
      · exact Or.inl hi.symm
      · exact Or.inr (Or.inr hi.symm)
      · exact Or.inr (Or.inl hi.symm)
  interval_cases count
  · have hp_bot : p = ⊥ := by
      rw [hp_eq, Ideal.span_eq_bot]; rintro _ ⟨i, hi, _⟩; exact absurd hi (Nat.not_lt_zero _)
    have e0 : (S ⧸ p) ≃+* S := (Ideal.quotEquivOfEq hp_bot).trans (RingEquiv.quotientBot S)
    rw [ringKrullDim_eq_of_ringEquiv e0, hdim] at hp_dim; exact absurd hp_dim (by decide)
  · have hp1 : p = Ideal.span {gen 0} := by
      rw [hp_eq]; congr 1; ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi, hix⟩ ↦ by fin_cases i <;> [exact hix.symm; simp at hi; simp at hi],
        fun hx ↦ ⟨0, by decide, hx.symm⟩⟩
    have hg0m : gen 0 ∈ maximalIdeal S := hspan3 ▸ Ideal.subset_span (by simp)
    have hg02 : gen 0 ∉ maximalIdeal S ^ 2 := notMem_maximalIdeal_sq_of_span_three hdim hspan3
    have hg00 : gen 0 ≠ 0 := fun h0 ↦ hg02 (h0 ▸ zero_mem _)
    have hsucc := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hg00) hg0m
    rw [← hp1, hp_dim, hdim] at hsucc; exact absurd hsucc (by decide)
  · refine ⟨gen 0, gen 2, gen 1, hspan3, ?_⟩
    rw [hp_eq]; congr 1; ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi, hix⟩ ↦ ?_, fun hx ↦ ?_⟩
    · fin_cases i <;> [exact Or.inl hix.symm; exact Or.inr hix.symm; simp at hi]
    · rcases hx with rfl | rfl
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
  · have hp3 : p = maximalIdeal S := by
      rw [hp_eq, ← hspan]; congr 1; ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨i, _, hix⟩ ↦ ⟨i, hix⟩, fun ⟨i, hix⟩ ↦ ⟨i, i.2, hix⟩⟩
    have hf : IsField (S ⧸ p) := (Ideal.Quotient.maximal_ideal_iff_isField_quotient p).mp
      (hp3 ▸ IsLocalRing.maximalIdeal.isMaximal S)
    rw [ringKrullDim_eq_zero_of_isField hf] at hp_dim; exact absurd hp_dim (by decide)

/-- Chart `B_v` strict transform of a regular space curve `p = Ideal.span {u, z}` equals
`I = Ideal.span {u/v, z/v}` with an isomorphism `(S ⧸ p) ≃+* (B_v ⧸ I)` sending `v̄ ↦ v̄`. -/
private lemma regularSpaceCurve_strictTransform_eq_span (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) :
    let hum : u ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
    let hzm : z ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
    let p : Ideal S := Ideal.span {u, z}
    have hp_props := span_pair_dim3_props hdim hspan
    have _ : p.IsPrime := hp_props.2.1
    have hvp : v ∉ p := hp_props.2.2.2
    let B_v := (maximalIdeal S).affineBlowup v (Localization.Away v)
    let u' : B_v := ⟨divBy u v, Ideal.divBy_mem_affineBlowup hum⟩
    let z' : B_v := ⟨divBy z v, Ideal.divBy_mem_affineBlowup hzm⟩
    affineBlowupStrictTransformPrime p hvp = Ideal.span {u', z'} ∧
      ∃ e : (S ⧸ p) ≃+* (B_v ⧸ Ideal.span {u', z'}),
        e (Ideal.Quotient.mk p v) =
          Ideal.Quotient.mk (Ideal.span {u', z'}) (algebraMap S B_v v) := by
  intro hum hzm p hp_props hp_prime hvp B_v u' z'
  have hvm : v ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
  let I : Ideal B_v := Ideal.span {u', z'}
  let p_v := affineBlowupStrictTransformPrime p hvp
  have hI_le_pv : I ≤ p_v := by
    rw [Ideal.span_le]
    rintro b (rfl | rfl)
    · change affineBlowupToFractionRing p hvp u' = 0
      rw [affineBlowupToFractionRing_divBy p hvp hum,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl rfl)), map_zero, zero_div]
    · change affineBlowupToFractionRing p hvp z' = 0
      rw [affineBlowupToFractionRing_divBy p hvp hzm,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr rfl)), map_zero, zero_div]
  have hI_comap : I.comap (algebraMap S B_v) = p := le_antisymm
    ((Ideal.comap_mono hI_le_pv).trans (affineBlowupStrictTransformPrime_comap p hvp).le)
    (Ideal.span_le.mpr (by
      rintro r (hr | hr)
      · rw [hr]; change algebraMap S B_v u ∈ I
        rw [show algebraMap S B_v u = algebraMap S B_v v * u' from
          Subtype.ext (algebraMap_mul_divBy u v).symm]
        exact I.mul_mem_left _ (Ideal.subset_span (Or.inl rfl))
      · rw [hr]; change algebraMap S B_v z ∈ I
        rw [show algebraMap S B_v z = algebraMap S B_v v * z' from
          Subtype.ext (algebraMap_mul_divBy z v).symm]
        exact I.mul_mem_left _ (Ideal.subset_span (Or.inr rfl))))
  have hsurj : Function.Surjective ((Ideal.Quotient.mk I).comp (algebraMap S B_v)) := fun w ↦ by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective w
    have hgen : B_v =
        Algebra.adjoin S ((fun x ↦ divBy (S := Localization.Away v) x v) '' ({u, v, z} : Set S)) :=
      Ideal.affineBlowup_eq_adjoin_of_span_eq hspan
    have hb : b.1 ∈ Algebra.adjoin S ((fun x ↦ divBy (S := Localization.Away v) x v) ''
        ({u, v, z} : Set S)) := by rw [← hgen]; exact b.2
    obtain ⟨r, hr⟩ := Algebra.adjoin_induction
      (p := fun y hy ↦ ∃ r : S, Ideal.Quotient.mk I ⟨y, by rw [hgen]; exact hy⟩ =
        Ideal.Quotient.mk I (algebraMap S B_v r))
      (fun _ hmem ↦ by
        rcases hmem with ⟨a, ha | ha | ha, rfl⟩
        · refine ⟨0, ?_⟩
          rw [map_zero, map_zero]
          refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
          have hEq : (⟨divBy a v, by rw [hgen]; exact Algebra.subset_adjoin ⟨a, Or.inl ha, rfl⟩⟩
              : B_v) = u' :=
            Subtype.ext (congrArg (fun t ↦ divBy (S := Localization.Away v) t v) ha)
          rw [hEq]; exact Ideal.subset_span (Or.inl rfl)
        · refine ⟨1, ?_⟩
          rw [map_one]; congr 1; apply Subtype.ext
          change divBy a v = 1; rw [ha]
          exact (IsLocalization.map_units (M := Submonoid.powers v) (Localization.Away v)
            ⟨v, Submonoid.mem_powers v⟩).mul_left_cancel
            (by rw [algebraMap_mul_divBy v v, mul_one])
        · refine ⟨0, ?_⟩
          rw [map_zero, map_zero]
          refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
          have hEq : (⟨divBy a v, by
              rw [hgen]; exact Algebra.subset_adjoin ⟨a, Or.inr (Or.inr ha), rfl⟩⟩ : B_v) =
              z' := Subtype.ext (congrArg (fun t ↦ divBy (S := Localization.Away v) t v) ha)
          rw [hEq]; exact Ideal.subset_span (Or.inr rfl))
      (fun r ↦ ⟨r, rfl⟩)
      (fun x y hx hy ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ ↦ by
        refine ⟨r₁ + r₂, ?_⟩
        have hadd : (⟨x + y, by rw [hgen]; exact add_mem hx hy⟩ : B_v) =
            ⟨x, by rw [hgen]; exact hx⟩ + ⟨y, by rw [hgen]; exact hy⟩ := rfl
        exact (congrArg (Ideal.Quotient.mk I) hadd).trans (by
          rw [(Ideal.Quotient.mk I).map_add, h₁, h₂, ← (Ideal.Quotient.mk I).map_add,
            ← (algebraMap S B_v).map_add]))
      (fun x y hx hy ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ ↦ by
        refine ⟨r₁ * r₂, ?_⟩
        have hmul : (⟨x * y, by rw [hgen]; exact mul_mem hx hy⟩ : B_v) =
            ⟨x, by rw [hgen]; exact hx⟩ * ⟨y, by rw [hgen]; exact hy⟩ := rfl
        exact (congrArg (Ideal.Quotient.mk I) hmul).trans (by
          rw [(Ideal.Quotient.mk I).map_mul, h₁, h₂, ← (Ideal.Quotient.mk I).map_mul,
            ← (algebraMap S B_v).map_mul])) hb
    exact ⟨r, hr.symm⟩
  have hker : RingHom.ker ((Ideal.Quotient.mk I).comp (algebraMap S B_v)) = p := by
    ext r; simp only [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact Set.ext_iff.mp (congrArg SetLike.coe hI_comap) r
  let eQuot : (S ⧸ p) ≃+* (B_v ⧸ I) :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have _ : I.IsPrime := by
    rw [← Ideal.Quotient.isDomain_iff_prime]
    have _ : IsDomain (S ⧸ p) := (Ideal.Quotient.isDomain_iff_prime p).mpr hp_prime
    exact eQuot.symm.toMulEquiv.isDomain (S ⧸ p)
  have hpv_eq : p_v = I := (eq_affineBlowupStrictTransformPrime_of_comap p hvm hvp I hI_comap
    (fun h ↦ notMem_affineBlowupStrictTransformPrime_param p hvp (hI_le_pv h))).symm
  exact ⟨hpv_eq, eQuot, by
    change eQuot (Ideal.Quotient.mk p v) = _
    simp [eQuot, Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]; rfl⟩

private lemma regular_quot_of_max_span3 {R : Type u} [CommRing R] [IsLocalRing R]
    (hreg : IsRegularLocalRing R) (hd : ringKrullDim R = 3) {a b c : R} {J : Ideal R}
    (hm : Ideal.span {a, b, c} = maximalIdeal R) (hJ : J = Ideal.span {a, c}) :
    IsRegularLocalRing (R ⧸ J) := by
  have _ : IsRegularLocalRing R := hreg
  rw [hJ]
  exact (span_pair_dim3_props hd hm).1

private lemma deltaAtQuotient_eq_zero_of_regular {B : Type u} [CommRing B]
    {P Q : Ideal B} [Q.IsPrime]
    (hreg : IsRegularLocalRing
      (Localization.AtPrime Q ⧸ P.map (algebraMap B (Localization.AtPrime Q))))
    (hdim : ringKrullDim
      (Localization.AtPrime Q ⧸ P.map (algebraMap B (Localization.AtPrime Q))) = 1) :
    deltaAtQuotient P Q = 0 := by
  have _ : IsRegularLocalRing
      (Localization.AtPrime Q ⧸ P.map (algebraMap B (Localization.AtPrime Q))) := hreg
  have _ : IsDomain (Localization.AtPrime Q ⧸ P.map (algebraMap B (Localization.AtPrime Q))) :=
    TauCeti.IsRegularLocalRing.isDomain
  rw [deltaAtQuotient_eq_deltaInvariant]
  exact (deltaInvariant_eq_zero_iff_isRegularLocalRing hdim).mpr hreg

private lemma regularSpaceCurve_unique_prime_eq (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) :
    let hum : u ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
    let hzm : z ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
    let B_v := (maximalIdeal S).affineBlowup v (Localization.Away v)
    let u' : B_v := ⟨divBy u v, Ideal.divBy_mem_affineBlowup hum⟩
    let z' : B_v := ⟨divBy z v, Ideal.divBy_mem_affineBlowup hzm⟩
    ∀ (Q : Ideal B_v), Q.IsPrime → Ideal.span {u', z'} ≤ Q → algebraMap S B_v v ∈ Q →
      Q = Ideal.span {u', algebraMap S B_v v, z'} := by
  intro hum hzm B_v u' z' Q hQ hIQ hvQ
  let p : Ideal S := Ideal.span {u, z}
  have hp_props := span_pair_dim3_props hdim hspan
  let I : Ideal B_v := Ideal.span {u', z'}
  obtain ⟨_, eQuot, hev⟩ := regularSpaceCurve_strictTransform_eq_span hdim hspan
  refine le_antisymm ?_ (Ideal.span_le.mpr (by
    rintro b (rfl | rfl | rfl)
    · exact hIQ (Ideal.subset_span (Or.inl rfl))
    · exact hvQ
    · exact hIQ (Ideal.subset_span (Or.inr rfl))))
  have _ : IsRegularLocalRing (S ⧸ p) := hp_props.1
  have _ : IsLocalRing (B_v ⧸ I) := isLocalRing_of_ringEquiv eQuot
  have hm_Sp : maximalIdeal (S ⧸ p) = Ideal.span {Ideal.Quotient.mk p v} := by
    have hm := IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk p)
      Ideal.Quotient.mk_surjective
    rw [← hm, ← hspan, Ideal.map_span]
    refine le_antisymm (Ideal.span_le.mpr ?_)
      (Ideal.span_mono (by rintro _ rfl; exact ⟨v, by simp, rfl⟩))
    rintro _ ⟨a, ha | ha | ha, rfl⟩
    · have hu0 : Ideal.Quotient.mk p u = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl rfl))
      rw [ha, hu0]; exact zero_mem _
    · rw [ha]; exact Ideal.subset_span rfl
    · have hz0 : Ideal.Quotient.mk p z = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr rfl))
      rw [ha, hz0]; exact zero_mem _
  have hmax_BvI : maximalIdeal (B_v ⧸ I) =
      Ideal.span {Ideal.Quotient.mk I (algebraMap S B_v v)} :=
    maximalIdeal_eq_span_singleton_of_ringEquiv eQuot hm_Sp hev
  intro b hb
  have hQ_map_prime : (Q.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hIQ)
  have hmem_max : Ideal.Quotient.mk I b ∈ maximalIdeal (B_v ⧸ I) :=
    IsLocalRing.le_maximalIdeal hQ_map_prime.ne_top (Ideal.mem_map_of_mem _ hb)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hmax_BvI ▸ hmem_max)
  obtain ⟨c₀, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hsub : b - algebraMap S B_v v * c₀ ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hc, sub_self]
  rw [show b = (b - algebraMap S B_v v * c₀) + algebraMap S B_v v * c₀ by ring]
  exact Ideal.add_mem _ (Ideal.span_mono (by rintro a (rfl | rfl) <;> simp) hsub)
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

private lemma affineBlowup_dim3_chart1_props (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (p : Ideal S) [p.IsPrime] (hp_dim : ringKrullDim (S ⧸ p) = 1) (hvp : v ∉ p)
    (Q : Ideal ((maximalIdeal S).affineBlowup v (Localization.Away v))) [Q.IsPrime]
    (hlt : affineBlowupStrictTransformPrime p hvp < Q) :
    IsRegularLocalRing (Localization.AtPrime Q) ∧ Q.IsMaximal ∧
    ringKrullDim (Localization.AtPrime Q) = 3 ∧
    ringKrullDim (Localization.AtPrime Q ⧸
      (affineBlowupStrictTransformPrime p hvp).map
        (algebraMap _ (Localization.AtPrime Q))) = 1 := by
  have _ : IsRegularRing ((maximalIdeal S).affineBlowup v (Localization.Away v)) :=
    isRegularRing_pointBlowup hdim hspan 1
  have h21 := (affineBlowup_dim3_strictTransform_props hdim hspan 1 p hp_dim hvp).2.1
  exact ⟨inferInstance, @h21 Q ‹Q.IsPrime› hlt⟩

/-- **3D Local Regular Space-Curve Stability under Point Blowup**:
If `Ideal.span {u, v, z} = maximalIdeal S` (`ringKrullDim S = 3`) and `p = Ideal.span {u, z}`:
1. On charts `B_u` and `B_z`, no prime outside the exceptional divisor contracts to `p`.
2. On chart `B_v`, the strict transform prime equals `Ideal.span {u/v, z/v}`.
3. `Q := Ideal.span {u/v, v, z/v}` is the unique prime of `B_v` containing `p_v` and `v`; it is
   maximal, and in `B_Q := Localization.AtPrime Q`, `ringKrullDim B_Q = 3`,
   `Ideal.span {u/v, v, z/v} = maximalIdeal B_Q`, `p_v · B_Q = Ideal.span {u/v, z/v}`,
   `IsRegularLocalRing (B_Q ⧸ p_v · B_Q)`, and `deltaAtQuotient p_v Q = 0`. -/
theorem regularSpaceCurve_strictTransform_regular (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) :
    let hum : u ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
    let _hvm : v ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
    let hzm : z ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
    let p : Ideal S := Ideal.span {u, z}
    have hp_props := span_pair_dim3_props hdim hspan
    have _ : p.IsPrime := hp_props.2.1
    have hvp : v ∉ p := hp_props.2.2.2
    let B_u := (maximalIdeal S).affineBlowup u (Localization.Away u)
    let B_v := (maximalIdeal S).affineBlowup v (Localization.Away v)
    let B_z := (maximalIdeal S).affineBlowup z (Localization.Away z)
    let u' : B_v := ⟨divBy u v, Ideal.divBy_mem_affineBlowup hum⟩
    let z' : B_v := ⟨divBy z v, Ideal.divBy_mem_affineBlowup hzm⟩
    (∀ P : Ideal B_u, P.IsPrime → P.comap (algebraMap S B_u) = p → algebraMap S B_u u ∈ P) ∧
    (∀ P : Ideal B_z, P.IsPrime → P.comap (algebraMap S B_z) = p → algebraMap S B_z z ∈ P) ∧
    affineBlowupStrictTransformPrime p hvp = Ideal.span {u', z'} ∧
    (∀ (Q : Ideal B_v) [Q.IsPrime], Ideal.span {u', z'} ≤ Q → algebraMap S B_v v ∈ Q →
      Q = Ideal.span {u', algebraMap S B_v v, z'} ∧
      Q.IsMaximal ∧
      ringKrullDim (Localization.AtPrime Q) = 3 ∧
      Ideal.span {algebraMap B_v (Localization.AtPrime Q) u',
        algebraMap S (Localization.AtPrime Q) v,
        algebraMap B_v (Localization.AtPrime Q) z'} = maximalIdeal (Localization.AtPrime Q) ∧
      (Ideal.span {u', z'}).map (algebraMap B_v (Localization.AtPrime Q)) =
        Ideal.span {algebraMap B_v (Localization.AtPrime Q) u',
          algebraMap B_v (Localization.AtPrime Q) z'} ∧
      IsRegularLocalRing (Localization.AtPrime Q ⧸
        (Ideal.span {u', z'}).map (algebraMap B_v (Localization.AtPrime Q))) ∧
      deltaAtQuotient (affineBlowupStrictTransformPrime p hvp) Q = 0) := by
  intro hum _hvm hzm p hp_props hp_prime hvp B_u B_v B_z u' z'
  have h1 : ∀ P : Ideal B_u, P.IsPrime → P.comap (algebraMap S B_u) = p →
      algebraMap S B_u u ∈ P := fun P _ hc ↦ by
    change u ∈ P.comap (algebraMap S B_u); rw [hc]; exact Ideal.subset_span (Or.inl rfl)
  have h2 : ∀ P : Ideal B_z, P.IsPrime → P.comap (algebraMap S B_z) = p →
      algebraMap S B_z z ∈ P := fun P _ hc ↦ by
    change z ∈ P.comap (algebraMap S B_z); rw [hc]; exact Ideal.subset_span (Or.inr rfl)
  let I : Ideal B_v := Ideal.span {u', z'}
  let p_v := affineBlowupStrictTransformPrime p hvp
  obtain ⟨hpv_eq, _, _⟩ := regularSpaceCurve_strictTransform_eq_span hdim hspan
  refine ⟨h1, h2, hpv_eq, fun Q hQ hIQ hvQ ↦ ?_⟩
  have _ : Q.IsPrime := hQ
  have hQ_eq : Q = Ideal.span {u', algebraMap S B_v v, z'} :=
    regularSpaceCurve_unique_prime_eq hdim hspan Q hQ hIQ hvQ
  have hpv_le_Q : p_v ≤ Q := by
    change affineBlowupStrictTransformPrime p hvp ≤ Q
    rw [hpv_eq]; exact hIQ
  have hp_lt_Q : p_v < Q := lt_of_le_of_ne hpv_le_Q fun hEq ↦ by
    have hv_pv : algebraMap S B_v v ∈ p_v := hEq ▸ hvQ
    exact notMem_affineBlowupStrictTransformPrime_param p hvp hv_pv
  obtain ⟨hBQ_reg, hQ_max, hdimBQ, hdim_quot⟩ :=
    affineBlowup_dim3_chart1_props hdim hspan p hp_props.2.2.1 hvp Q hp_lt_Q
  let B_Q := Localization.AtPrime Q
  have hmaxBQ : Ideal.span {algebraMap B_v B_Q u', algebraMap S B_Q v, algebraMap B_v B_Q z'} =
      maximalIdeal B_Q := by
    have hmapQ : Q.map (algebraMap B_v B_Q) =
        (Ideal.span {u', algebraMap S B_v v, z'}).map (algebraMap B_v B_Q) :=
      congrArg (Ideal.map (algebraMap B_v B_Q)) hQ_eq
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q B_Q, hmapQ, Ideal.map_span]
    congr 1; ext a; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨x, hx, hxa⟩ ↦ ?_⟩
    · rcases hx with rfl | rfl | rfl
      · exact ⟨u', Or.inl rfl, rfl⟩
      · exact ⟨algebraMap S B_v v, Or.inr (Or.inl rfl),
          (IsScalarTower.algebraMap_apply S B_v B_Q v).symm⟩
      · exact ⟨z', Or.inr (Or.inr rfl), rfl⟩
    · rcases hx with rfl | rfl | rfl
      · exact Or.inl hxa.symm
      · exact Or.inr (Or.inl (hxa.symm.trans (IsScalarTower.algebraMap_apply S B_v B_Q v).symm))
      · exact Or.inr (Or.inr hxa.symm)
  have hmapI : I.map (algebraMap B_v B_Q) =
      Ideal.span {algebraMap B_v B_Q u', algebraMap B_v B_Q z'} := by
    change (Ideal.span {u', z'}).map _ = _; rw [Ideal.map_span, Set.image_pair]
  have hreg_Q : IsRegularLocalRing (B_Q ⧸ I.map (algebraMap B_v B_Q)) :=
    regular_quot_of_max_span3 hBQ_reg hdimBQ hmaxBQ hmapI
  have hreg_pv : IsRegularLocalRing (B_Q ⧸ p_v.map (algebraMap B_v B_Q)) := by
    have _ := hreg_Q
    exact IsRegularLocalRing.of_ringEquiv
      (Ideal.quotEquivOfEq (congrArg (Ideal.map (algebraMap B_v B_Q)) hpv_eq)).symm
  have hdelta0 : deltaAtQuotient p_v Q = 0 :=
    deltaAtQuotient_eq_zero_of_regular hreg_pv hdim_quot
  exact ⟨hQ_eq, hQ_max, hdimBQ, hmaxBQ, hmapI, hreg_Q, hdelta0⟩

end RegularSpaceCurveStability

end AlgebraicGeometry
