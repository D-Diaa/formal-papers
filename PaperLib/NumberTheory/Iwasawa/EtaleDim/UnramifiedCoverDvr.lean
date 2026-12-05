/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.EtaleDim.ClosedImmersionExact
public import PaperLib.NumberTheory.Iwasawa.UnramifiedPicVanish
public import PaperLib.NumberTheory.Iwasawa.UnramifiedBrauerVanish
public import PaperLib.NumberTheory.Iwasawa.UnramifiedCohomologicalDimension
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Unramified.LocalRing
import TauCeti.Algebra.Category.ModuleCat.Topology.Homology
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.BaseChange
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Congr
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Restriction
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Torsion
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ClosedSubgroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ContinuousMulEquiv
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteCoefficients
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Group.Profinite.Basic
import TauCeti.Topology.Algebra.GroupAction.Discrete

/-!
# Locally DVR Structure and Generic Cohomology of Maximal $S$-Ramified Covers

For a number field `F`, an odd prime `ℓ`, and a set `S` of finite places of `F` containing all
places above `ℓ`, let `E_S := maximalUnramifiedSep F S` be the maximal extension of `F` inside
`SeparableClosure F` unramified outside `S`, and let `R_∞ := sMaximalIntegralClosure F S S` be the
integral closure of the `S`-integers `S.integer F` in `E_S`.

This module establishes two foundational inputs (Milne, *Arithmetic Duality Theorems*,
Ch. II, §§1--2; Neukirch--Schmidt--Wingberg, Ch. VIII):

1. **Locally DVR structure & closed fibers**: `R_∞` has fraction field `E_S`, is locally a discrete
   valuation ring (`IsLocallyDVR R_∞`), and for each `v : HeightOneSpectrum (S.integer F)` the
   closed fiber ring `A_v := R_∞ ⧸ v R_∞` is a filtered union of finite-layer algebras
   `R_L ⧸ v R_L ≃ₐ ∏_{w ∣ v} k_w` over the finite residue field `k_v := S.integer F ⧸ v.asIdeal`.
2. **Generic-point vanishing**: `cd_ℓ(G_F) ≤ 2`, `cd_ℓ(G_{E_S}) ≤ 2`, `Br(E_S)[ℓ^m] = 0`, and
   `H^q_ét(Spec E_S, μ_{ℓ^m}) = 0` for all `q ≥ 2`.
-/
public section
noncomputable section
namespace PaperLib.NumberTheory.Iwasawa.EtaleDim.UnramifiedCoverDvr

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Limits Opposite
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open PaperLib.NumberTheory.Iwasawa
open PaperLib.NumberTheory.Iwasawa.DedekindEtalePic
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.UnramifiedBrauer
open PaperLib.NumberTheory.Iwasawa.UnramifiedBrauerVanish
open PaperLib.NumberTheory.Iwasawa.UnramifiedPicVanish
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
open PaperLib.NumberTheory.Iwasawa.EtaleDim.FieldEtaleGalois
open PaperLib.NumberTheory.Iwasawa.EtaleDim.StrictHenselPush
open TauCeti TauCeti.ContCohomology
open TauCeti.ContinuousCohomology hiding map_zero map_add map_smul
open scoped nonZeroDivisors
universe u u₁ u₂
/-! ### Section 1: Locally DVR Structure and Finite-Layer Closed Fibers -/
section LocallyDVRAndFibers
variable (F : Type u) [Field F] [NumberField F]

private theorem isFractionRing_of_field_div {R K : Type u} [CommRing R] [Field K]
    [Algebra R K] (hinj : Function.Injective (algebraMap R K))
    (hdiv : ∀ x : K, ∃ a b : R, x = algebraMap R K a / algebraMap R K b) :
    IsFractionRing R K := by
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr hinj
  exact IsFractionRing.of_field R K hdiv

/-- The fraction field of `sMaximalIntegralClosure F S T` is `maximalUnramifiedSep F S`. -/
theorem isFractionRing_sMaximalIntegralClosure (S T : Set (HeightOneSpectrum (𝓞 F))) :
    IsFractionRing (sMaximalIntegralClosure F S T) ↥(maximalUnramifiedSep F S) := by
  refine isFractionRing_of_field_div (R := sMaximalIntegralClosure F S T)
    (K := ↥(maximalUnramifiedSep F S)) (fun _ _ h ↦ Subtype.ext h) fun x ↦ ?_
  obtain ⟨L, hL, hxL⟩ := exists_mem_sepSet_of_mem_sSup x.property
  let lay : UnramifiedSepLayer F S := ⟨L, hL⟩
  have : NumberField lay.field := instNumberFieldUnramifiedSepLayer lay
  obtain ⟨a, b, -, hab⟩ := IsFractionRing.div_surjective
    (A := (primesAbovePullback (E := lay.field) T).integer lay.field) (⟨x.val, hxL⟩ : lay.field)
  let inc : lay.field →ₐ[F] ↥(maximalUnramifiedSep F S) :=
    IntermediateField.inclusion (by rw [maximalUnramifiedSep_def]; exact le_sSup lay.mem)
  exact ⟨⟨inc a.1, (mem_sMaximalIntegralClosure_iff_exists_layer F S T _).mpr ⟨lay, a.1, a.2, rfl⟩⟩,
    ⟨inc b.1, (mem_sMaximalIntegralClosure_iff_exists_layer F S T _).mpr ⟨lay, b.1, b.2, rfl⟩⟩,
    Subtype.ext (by
      have h := congrArg (fun z : lay.field ↦ z.val) hab
      rw [IntermediateField.coe_div] at h; exact h.symm)⟩

/-- Contraction of a nonzero prime `v` of `S.integer F` to a nonzero prime of `𝓞 F`. -/
@[expose] def heightOneSpectrumUnderSInteger (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) : HeightOneSpectrum (𝓞 F) where
  asIdeal := v.asIdeal.comap (algebraMap (𝓞 F) (S.integer F))
  isPrime := Ideal.IsPrime.comap _
  ne_bot := fun hbot ↦ by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Localization.submonoid S) x
    have ha0 : a = 0 := Ideal.mem_bot.mp (hbot ▸ (by
      rw [Ideal.mem_comap, ← hs]; exact v.asIdeal.mul_mem_right _ hx))
    exact hx0 ((mul_eq_zero.mp (hs.trans (by rw [ha0, map_zero]))).resolve_right fun h0 ↦
      nonZeroDivisors.ne_zero (Localization.submonoid_le_nonZeroDivisors S s.property)
        (IsLocalization.injective (S.integer F) (Localization.submonoid_le_nonZeroDivisors S)
          (h0.trans (map_zero _).symm)))

/-- The underlying ideal of `heightOneSpectrumUnderSInteger F S v` is the contraction of `v`. -/
@[simp] theorem heightOneSpectrumUnderSInteger_asIdeal (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) :
    (heightOneSpectrumUnderSInteger F S v).asIdeal =
      v.asIdeal.comap (algebraMap (𝓞 F) (S.integer F)) := rfl

/-- Every nonzero prime of `S.integer F` contracts to a prime of `𝓞 F` outside `S`. -/
theorem heightOneSpectrumUnderSInteger_notMem (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) :
    heightOneSpectrumUnderSInteger F S v ∉ S := fun hvS ↦ by
  let v₀ := heightOneSpectrumUnderSInteger F S v
  let I : (Ideal (𝓞 F))⁰ := ⟨v₀.asIdeal, mem_nonZeroDivisors_of_ne_zero v₀.ne_bot⟩
  let c := ClassGroup.mk0 I
  obtain ⟨π, hπ⟩ : (v₀.asIdeal ^ orderOf c).IsPrincipal :=
    (ClassGroup.mk0_eq_one_iff (I ^ orderOf c).2).mp (by rw [map_pow, pow_orderOf_eq_one])
  have hπ0 : π ≠ 0 := fun h0 ↦ pow_ne_zero (orderOf c) v₀.ne_bot
    (by rwa [h0, Ideal.submodule_span_eq, Ideal.span_singleton_zero] at hπ)
  have hπ_sub : π ∈ Localization.submonoid S := (Localization.mem_submonoid_iff S).mpr
    ⟨fun w hwS hπw ↦ hwS (HeightOneSpectrum.ext (v₀.isMaximal.eq_of_le w.isPrime.ne_top
      (w.isPrime.le_of_pow_le (by rwa [hπ, Ideal.submodule_span_eq,
        Ideal.span_singleton_le_iff_mem]))) ▸ hvS), mem_nonZeroDivisors_of_ne_zero hπ0⟩
  exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal (show π ∈ v₀.asIdeal from
    (Ideal.pow_le_self (orderOf_pos c).ne') (hπ ▸ Submodule.subset_span rfl))
    (IsLocalization.map_units (S.integer F) ⟨π, hπ_sub⟩))

/-- Canonical localization isomorphism between `𝓞 F` at `v ∩ 𝓞 F` and `S.integer F` at `v`. -/
@[expose] def sIntegerAtPrimeEquiv (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) :
    Localization.AtPrime (heightOneSpectrumUnderSInteger F S v).asIdeal ≃+*
      Localization.AtPrime v.asIdeal :=
  let v₀ := heightOneSpectrumUnderSInteger F S v
  have hM : Localization.submonoid S ≤ v₀.asIdeal.primeCompl := fun r hr hrv ↦
    v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal hrv
      (IsLocalization.map_units (S.integer F) ⟨r, hr⟩))
  have : IsLocalization v₀.asIdeal.primeCompl (Localization.AtPrime v.asIdeal) := by
    refine ⟨fun ⟨r, hr⟩ ↦ IsLocalization.map_units (Localization.AtPrime v.asIdeal)
      (M := v.asIdeal.primeCompl) ⟨algebraMap (𝓞 F) (S.integer F) r, hr⟩, fun x ↦ ?_,
      fun {x y} hxy ↦ ?_⟩
    · obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj v.asIdeal.primeCompl x
      obtain ⟨⟨a₀, t₁⟩, ht₁⟩ := IsLocalization.surj (Localization.submonoid S) a
      obtain ⟨⟨s₀, t₂⟩, ht₂⟩ := IsLocalization.surj (Localization.submonoid S) s.1
      have hs₀ : s₀ ∈ v₀.asIdeal.primeCompl := fun hmem ↦
        s.2 ((v.isPrime.mem_or_mem (ht₂ ▸ hmem)).resolve_right (hM t₂.2))
      refine ⟨⟨a₀ * t₂.1, ⟨s₀ * t₁.1, v₀.asIdeal.primeCompl.mul_mem hs₀ (hM t₁.2)⟩⟩, ?_⟩
      let f := algebraMap (𝓞 F) (S.integer F)
      have h1 : f (s₀ * t₁.1) = s.1 * f (t₁.1 * t₂.1) := by rw [map_mul, map_mul, ← ht₂]; ring
      have h2 : f (a₀ * t₂.1) = a * f (t₁.1 * t₂.1) := by rw [map_mul, map_mul, ← ht₁]; ring
      rw [IsScalarTower.algebraMap_apply (𝓞 F) (S.integer F), h1, map_mul, ← mul_assoc, hs,
        ← map_mul, ← h2, ← IsScalarTower.algebraMap_apply]
    · rw [IsScalarTower.algebraMap_apply (𝓞 F) (S.integer F),
        IsScalarTower.algebraMap_apply (𝓞 F) (S.integer F)] at hxy
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists v.asIdeal.primeCompl _).mp hxy
      obtain ⟨⟨c₀, t⟩, ht⟩ := IsLocalization.surj (Localization.submonoid S) c.1
      refine ⟨⟨c₀, fun hmem ↦ c.2 ((v.isPrime.mem_or_mem (ht ▸ hmem)).resolve_right (hM t.2))⟩,
        IsLocalization.injective (S.integer F) (Localization.submonoid_le_nonZeroDivisors S) ?_⟩
      have hcx : algebraMap (𝓞 F) (S.integer F) (c₀ * x) =
          (c.1 * algebraMap (𝓞 F) (S.integer F) x) * algebraMap (𝓞 F) (S.integer F) t.1 := by
        rw [map_mul, ← ht]; ring
      rw [hcx, show c.1 * algebraMap (𝓞 F) (S.integer F) x =
          c.1 * algebraMap (𝓞 F) (S.integer F) y from hc, map_mul, ← ht]; ring
  (IsLocalization.algEquiv v₀.asIdeal.primeCompl (Localization.AtPrime v₀.asIdeal)
    (Localization.AtPrime v.asIdeal)).toRingEquiv

/-- `sIntegerAtPrimeEquiv` commutes with the canonical maps from `𝓞 F`. -/
theorem sIntegerAtPrimeEquiv_algebraMap (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) (r : 𝓞 F) :
    sIntegerAtPrimeEquiv F S v (algebraMap (𝓞 F)
      (Localization.AtPrime (heightOneSpectrumUnderSInteger F S v).asIdeal) r) =
      algebraMap (S.integer F) (Localization.AtPrime v.asIdeal)
        (algebraMap (𝓞 F) (S.integer F) r) := by
  dsimp only [sIntegerAtPrimeEquiv]; rw [AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes]; rfl

/-- The residue field `S.integer F ⧸ v.asIdeal` is finite for every nonzero prime `v`. -/
theorem finite_residueField_sInteger (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) : Finite (S.integer F ⧸ v.asIdeal) := by
  let v₀ := heightOneSpectrumUnderSInteger F S v
  let φ : (𝓞 F ⧸ v₀.asIdeal) →+* (S.integer F ⧸ v.asIdeal) := Ideal.Quotient.lift v₀.asIdeal
    ((Ideal.Quotient.mk v.asIdeal).comp (algebraMap (𝓞 F) (S.integer F)))
    (fun _ hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hr)
  have : Finite (𝓞 F ⧸ v₀.asIdeal) :=
    (Ideal.absNorm_ne_zero_iff v₀.asIdeal).mp (mt Ideal.absNorm_eq_zero_iff.mp v₀.ne_bot)
  let _ : Field (𝓞 F ⧸ v₀.asIdeal) := Ideal.Quotient.field v₀.asIdeal
  let _ : Field (S.integer F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  refine Finite.of_surjective φ fun q ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Localization.submonoid S) x
  have hs_not : s.1 ∉ v₀.asIdeal := fun hmem ↦ v.isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem v.asIdeal hmem (IsLocalization.map_units (S.integer F) s))
  have hφs : φ (Ideal.Quotient.mk v₀.asIdeal s.1) ≠ 0 := fun h0 ↦ hs_not
    (Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp (by exact h0)))
  refine ⟨Ideal.Quotient.mk v₀.asIdeal a * (Ideal.Quotient.mk v₀.asIdeal s.1)⁻¹,
    mul_right_cancel₀ hφs ?_⟩
  rw [← map_mul, mul_assoc, inv_mul_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp hs_not), mul_one]
  exact (congrArg (Ideal.Quotient.mk v.asIdeal) hs.symm).trans (map_mul _ _ _)

/-- Local valuation bound under extension of number fields. -/
theorem val_algMap_le_one {K L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] {w : HeightOneSpectrum (𝓞 L)} {x : K}
    (hx : (w.under (𝓞 K)).valuation K x ≤ 1) : w.valuation L (algebraMap K L x) ≤ 1 := by
  obtain ⟨n, d, hda⟩ := (w.under (𝓞 K)).exists_primeCompl_mul_eq_of_integer (K := K) x hx
  have hmap : algebraMap K L x * algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) d.val) =
      algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) n) := by
    have h := congrArg (algebraMap K L) hda
    rwa [map_mul, ← IsScalarTower.algebraMap_apply (𝓞 K) K L,
      ← IsScalarTower.algebraMap_apply (𝓞 K) K L, IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
      IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L] at h
  have hmul := congrArg (w.valuation L) hmap
  rw [map_mul, (w.valuation_eq_one_iff_notMem (K := L)).mpr fun h ↦ d.property h, mul_one] at hmul
  exact hmul ▸ w.valuation_le_one _

/-- Finite-layer `S`-integer ring at `L : UnramifiedSepLayer F S`. -/
abbrev layerSInt (S : Set (HeightOneSpectrum (𝓞 F))) (L : UnramifiedSepLayer F S) : Type u :=
  (primesAbovePullback (E := L.field) S).integer L.field

/-- Canonical `(S.integer F)`-algebra ring homomorphism into `layerSInt F S L`. -/
@[expose] def sIntegerToLayerSInt (S : Set (HeightOneSpectrum (𝓞 F)))
    (L : UnramifiedSepLayer F S) : S.integer F →+* layerSInt F S L where
  toFun r := have : NumberField L.field := instNumberFieldUnramifiedSepLayer L
    ⟨algebraMap F L.field r.val, fun w hw ↦ val_algMap_le_one (r.property (w.under (𝓞 F)) hw)⟩
  map_one' := Subtype.ext (map_one _); map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _); map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- Canonical `(S.integer F)`-algebra structure on `layerSInt F S L`. -/
instance instAlgebraSIntegerLayerSInt (S : Set (HeightOneSpectrum (𝓞 F)))
    (L : UnramifiedSepLayer F S) : Algebra (S.integer F) (layerSInt F S L) :=
  (sIntegerToLayerSInt F S L).toAlgebra

/-- Scalar action of `S.integer F` on `layerSInt F S L`. -/
instance instSMulSIntegerLayerSInt (S : Set (HeightOneSpectrum (𝓞 F)))
    (L : UnramifiedSepLayer F S) : SMul (S.integer F) (layerSInt F S L) :=
  (instAlgebraSIntegerLayerSInt F S L).toSMul

/-- `S.integer F` acts faithfully on `layerSInt F S L`. -/
instance instFaithfulSMulSIntegerLayerSInt (S : Set (HeightOneSpectrum (𝓞 F)))
    (L : UnramifiedSepLayer F S) : FaithfulSMul (S.integer F) (layerSInt F S L) :=
  ⟨fun {x y} h ↦ Subtype.ext ((algebraMap F L.field).injective (by
    have h1 := congrArg (fun z : layerSInt F S L ↦ (z : L.field)) (h 1)
    change (sIntegerToLayerSInt F S L x * 1 : L.field) = (sIntegerToLayerSInt F S L y * 1 : L.field)
      at h1; rwa [mul_one, mul_one] at h1))⟩

private def layerIncHom (S : Set (HeightOneSpectrum (𝓞 F))) {L₁ L₂ : UnramifiedSepLayer F S}
    (h₁₂ : L₁ ≤ L₂) : layerSInt F S L₁ →+* layerSInt F S L₂ :=
  let _ : Algebra L₁.field L₂.field := (IntermediateField.inclusion h₁₂).toRingHom.toAlgebra
  have : IsScalarTower F L₁.field L₂.field := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : NumberField L₁.field := instNumberFieldUnramifiedSepLayer L₁
  have : NumberField L₂.field := instNumberFieldUnramifiedSepLayer L₂
  { toFun := fun x ↦ ⟨IntermediateField.inclusion h₁₂ x.val, fun w hw ↦
      val_algMap_le_one (x.property (w.under (𝓞 L₁.field)) (by
        change (w.under (𝓞 L₁.field)).under (𝓞 F) ∉ S
        rwa [show (w.under (𝓞 L₁.field)).under (𝓞 F) = w.under (𝓞 F) from
          HeightOneSpectrum.ext (Ideal.ext fun _ ↦ Iff.rfl)]))⟩
    map_one' := Subtype.ext rfl, map_mul' := fun _ _ ↦ Subtype.ext rfl
    map_zero' := Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }

/-- Canonical `(S.integer F)`-algebra embedding of a finite layer into `sMaximalIntegralClosure`. -/
@[expose] def layerSIntToMax (S : Set (HeightOneSpectrum (𝓞 F))) (L : UnramifiedSepLayer F S) :
    layerSInt F S L →ₐ[S.integer F] sMaximalIntegralClosure F S S where
  toFun x := ⟨IntermediateField.inclusion (by rw [maximalUnramifiedSep_def]; exact le_sSup L.mem)
    x.1, (mem_sMaximalIntegralClosure_iff_exists_layer F S S _).mpr ⟨L, x.1, x.2, rfl⟩⟩
  map_one' := Subtype.ext (Subtype.ext rfl); map_mul' _ _ := Subtype.ext (Subtype.ext rfl)
  map_zero' := Subtype.ext (Subtype.ext rfl); map_add' _ _ := Subtype.ext (Subtype.ext rfl)
  commutes' _ := Subtype.ext (Subtype.ext rfl)

private theorem layerSInt_algebraMap_tower (S : Set (HeightOneSpectrum (𝓞 F)))
    (L : UnramifiedSepLayer F S) (r : 𝓞 F) :
    let _ : Algebra (S.integer F) (layerSInt F S L) := instAlgebraSIntegerLayerSInt F S L
    let _ : Algebra (𝓞 L.field) (layerSInt F S L) := Subalgebra.algebra _
    algebraMap (𝓞 L.field) (layerSInt F S L) (algebraMap (𝓞 F) (𝓞 L.field) r) =
      algebraMap (S.integer F) (layerSInt F S L) (algebraMap (𝓞 F) (S.integer F) r) :=
  Subtype.ext ((IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L.field) L.field r).trans
    (IsScalarTower.algebraMap_apply (𝓞 F) F L.field r).symm)

private theorem comap_layerSIntToMax_ne_bot (S : Set (HeightOneSpectrum (𝓞 F)))
    (L : UnramifiedSepLayer F S)
    {P : Ideal (sMaximalIntegralClosure F S S)} {r : S.integer F} (hr0 : r ≠ 0)
    (hrP : algebraMap (S.integer F) (sMaximalIntegralClosure F S S) r ∈ P) :
    P.comap (layerSIntToMax F S L).toRingHom ≠ ⊥ := fun hbot ↦ hr0
  (FaithfulSMul.algebraMap_injective (S.integer F) (layerSInt F S L)
    ((Ideal.mem_bot.mp (hbot ▸ (show (layerSIntToMax F S L)
      (algebraMap (S.integer F) (layerSInt F S L) r) ∈ P by
        rw [(layerSIntToMax F S L).commutes]; exact hrP))).trans (map_zero _).symm))

private theorem unramified_map_eq_maximalIdeal {E : Type u} [Field E] [NumberField E] [Algebra F E]
    (v₀ : HeightOneSpectrum (𝓞 F)) (w₀ : HeightOneSpectrum (𝓞 E))
    (hw₀_lies : w₀.asIdeal.LiesOver v₀.asIdeal) (hur : Algebra.IsUnramifiedIn (𝓞 E) v₀.asIdeal) :
    v₀.asIdeal.map (algebraMap (𝓞 F) (Localization.AtPrime w₀.asIdeal)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime w₀.asIdeal) := by
  have : Algebra.IsUnramifiedAt (𝓞 F) w₀.asIdeal := hur w₀.asIdeal w₀.isPrime hw₀_lies
  let _ : Algebra (Localization.AtPrime v₀.asIdeal) (Localization.AtPrime w₀.asIdeal) :=
    (Localization.localRingHom v₀.asIdeal w₀.asIdeal (algebraMap (𝓞 F) (𝓞 E))
      hw₀_lies.over).toAlgebra
  have : IsScalarTower (𝓞 F) (Localization.AtPrime v₀.asIdeal)
      (Localization.AtPrime w₀.asIdeal) := IsScalarTower.of_algebraMap_eq fun r ↦
    (Localization.localRingHom_to_map _ _ _ hw₀_lies.over r).symm
  exact Algebra.IsUnramifiedAt.map_eq (R := 𝓞 F) (p := v₀.asIdeal) (q := w₀.asIdeal)

private theorem associated_of_unramified_hom {R E : Type u} [CommRing R]
    [Field E] [NumberField E] [Algebra F E] (S : Set (HeightOneSpectrum (𝓞 F)))
    (S' : Set (HeightOneSpectrum (𝓞 E))) [Algebra (S.integer F) R] (incL : S'.integer E →+* R)
    (hincOF : ∀ r : 𝓞 F, incL (algebraMap (𝓞 E) (S'.integer E) (algebraMap (𝓞 F) (𝓞 E) r)) =
      algebraMap (S.integer F) R (algebraMap (𝓞 F) (S.integer F) r))
    {P : Ideal R} [P.IsPrime] (v : HeightOneSpectrum (S.integer F))
    (hvQ : P.comap (algebraMap (S.integer F) R) = v.asIdeal)
    (hur : Algebra.IsUnramifiedIn (𝓞 E) (heightOneSpectrumUnderSInteger F S v).asIdeal)
    (π₀ : 𝓞 F) (hπ₀_mem_v₀ : π₀ ∈ (heightOneSpectrumUnderSInteger F S v).asIdeal)
    (hπ₀_gen : Ideal.span ({(algebraMap (𝓞 F) (Localization.AtPrime
      (heightOneSpectrumUnderSInteger F S v).asIdeal) π₀)} : Set _) = IsLocalRing.maximalIdeal _)
    (hPL_ne : P.comap incL ≠ ⊥) {z : Localization.AtPrime P} (hz0 : z ≠ 0) {a : R}
    {s : P.primeCompl}
    (hzs : z * algebraMap R (Localization.AtPrime P) s.1 = algebraMap R (Localization.AtPrime P) a)
    (aL sL : S'.integer E) (haL_eq : incL aL = a) (hsL_eq : incL sL = s.1) :
    ∃ n : ℕ, Associated (algebraMap R (Localization.AtPrime P)
      (algebraMap (S.integer F) R (algebraMap (𝓞 F) (S.integer F) π₀)) ^ n) z := by
  let π : Localization.AtPrime P :=
    algebraMap R (Localization.AtPrime P) (algebraMap (S.integer F) R (algebraMap (𝓞 F) _ π₀))
  let v₀ := heightOneSpectrumUnderSInteger F S v
  let wL : HeightOneSpectrum (S'.integer E) := ⟨P.comap incL, Ideal.IsPrime.comap _, hPL_ne⟩
  let w₀ : HeightOneSpectrum (𝓞 E) := heightOneSpectrumUnderSInteger E S' wL
  have hw₀_lies : w₀.asIdeal.LiesOver v₀.asIdeal := ⟨Ideal.ext fun r ↦ by
    rw [Ideal.mem_under, heightOneSpectrumUnderSInteger_asIdeal, Ideal.mem_comap,
      heightOneSpectrumUnderSInteger_asIdeal, Ideal.mem_comap, ← hvQ, Ideal.mem_comap]
    change _ ∈ P ↔ incL _ ∈ P; rw [hincOF r]⟩
  have hmap_max := unramified_map_eq_maximalIdeal F v₀ w₀ hw₀_lies hur
  have : IsDiscreteValuationRing (Localization.AtPrime wL.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (S'.integer E) wL.ne_bot _
  let φL : Localization.AtPrime wL.asIdeal →+* Localization.AtPrime P :=
    IsLocalization.map _ (M := wL.asIdeal.primeCompl) (T := P.primeCompl) incL (fun _ hx ↦ hx)
  have hφL_π : φL (algebraMap (S'.integer E) (Localization.AtPrime wL.asIdeal)
      (algebraMap (𝓞 E) (S'.integer E) (algebraMap (𝓞 F) (𝓞 E) π₀))) = π :=
    (IsLocalization.map_eq (M := wL.asIdeal.primeCompl) (T := P.primeCompl) (g := incL) _ _).trans
      (congrArg (algebraMap R (Localization.AtPrime P)) (hincOF π₀))
  have hπ_unif_wL : IsLocalRing.maximalIdeal (Localization.AtPrime wL.asIdeal) =
      Ideal.span ({(algebraMap (S'.integer E) (Localization.AtPrime wL.asIdeal)
        (algebraMap (𝓞 E) (S'.integer E) (algebraMap (𝓞 F) (𝓞 E) π₀)))} : Set _) := by
    have hmax0 : IsLocalRing.maximalIdeal (Localization.AtPrime w₀.asIdeal) =
        Ideal.span ({(algebraMap (𝓞 F) (Localization.AtPrime w₀.asIdeal) π₀)} : Set _) := by
      rw [← hmap_max]; refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun r hr ↦ ?_)
        ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ hπ₀_mem_v₀))
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp
        (hπ₀_gen ▸ (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _).mpr hr)
      let ψ : Localization.AtPrime v₀.asIdeal →+* Localization.AtPrime w₀.asIdeal :=
        IsLocalization.map _ (M := v₀.asIdeal.primeCompl) (T := w₀.asIdeal.primeCompl)
          (algebraMap (𝓞 F) (𝓞 E)) (fun _ ht htw ↦ ht (hw₀_lies.over.symm ▸ htw))
      have hψeq (x : 𝓞 F) : ψ (algebraMap (𝓞 F) _ x) = algebraMap (𝓞 F) _ x :=
        IsLocalization.map_eq (M := v₀.asIdeal.primeCompl) (T := w₀.asIdeal.primeCompl) _ x
      rw [Ideal.mem_comap, Ideal.mem_span_singleton]
      exact ⟨ψ u, by have h1 := congrArg ψ hu; rwa [map_mul, hψeq, hψeq] at h1⟩
    rw [← IsLocalRing.map_ringEquiv_maximalIdeal (sIntegerAtPrimeEquiv E S' wL), hmax0,
      Ideal.map_span, Set.image_singleton]
    congr 1; apply congrArg
    rw [IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E), sIntegerAtPrimeEquiv_algebraMap]
  let zL : Localization.AtPrime wL.asIdeal :=
    IsLocalization.mk' _ aL (⟨sL, fun h ↦ s.2 (hsL_eq ▸ h)⟩ : wL.asIdeal.primeCompl)
  have hφL_zL : φL zL = z := (IsLocalization.map_units _ s).mul_right_cancel <| by
    rw [hzs, ← haL_eq, ← hsL_eq, ← IsLocalization.map_eq (M := wL.asIdeal.primeCompl)
      (T := P.primeCompl) (S := Localization.AtPrime wL.asIdeal) (g := incL) (fun _ hx ↦ hx) sL,
      ← map_mul, IsLocalization.mk'_spec (Localization.AtPrime wL.asIdeal) aL
        (⟨sL, fun h ↦ s.2 (hsL_eq ▸ h)⟩ : wL.asIdeal.primeCompl)]
    exact IsLocalization.map_eq (M := wL.asIdeal.primeCompl) (T := P.primeCompl) _ aL
  obtain ⟨n, uL, huL⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (fun (h0 : zL = 0) ↦ hz0 (hφL_zL.symm.trans (by rw [h0, map_zero])))
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hπ_unif_wL)
  refine ⟨n, Units.map φL.toMonoidHom uL, ?_⟩
  have h1 := congrArg φL huL; rw [hφL_zL, map_mul, map_pow, hφL_π] at h1
  rw [mul_comm]; exact h1.symm

private theorem isLocallyDVR_of_exists_unramified_layer {R : Type u} [CommRing R] [IsDomain R]
    (S : Set (HeightOneSpectrum (𝓞 F))) [Algebra (S.integer F) R]
    [Algebra.IsIntegral (S.integer F) R] (hinj : Function.Injective (algebraMap (S.integer F) R))
    (hmem : ∀ a b : R, ∃ (L : UnramifiedSepLayer F S) (aL bL : layerSInt F S L)
      (incL : layerSInt F S L →+* R), incL aL = a ∧ incL bL = b ∧
      ∀ r : 𝓞 F, let _ : NumberField L.field := instNumberFieldUnramifiedSepLayer L
        let _ : Algebra (𝓞 L.field) (layerSInt F S L) := Subalgebra.algebra _
        incL (algebraMap (𝓞 L.field) (layerSInt F S L) (algebraMap (𝓞 F) (𝓞 L.field) r)) =
          algebraMap (S.integer F) R (algebraMap (𝓞 F) (S.integer F) r) ∧
      ∀ {P : Ideal R} {r : S.integer F}, r ≠ 0 → algebraMap (S.integer F) R r ∈ P →
        P.comap incL ≠ ⊥) : IsLocallyDVR R := by
  refine ⟨fun P hP hPne ↦ ?_⟩
  let Q : Ideal (S.integer F) := P.comap (algebraMap (S.integer F) R)
  have : Q.IsPrime := Ideal.IsPrime.comap _
  let v : HeightOneSpectrum (S.integer F) :=
    ⟨Q, inferInstance, Ideal.IsIntegral.under_ne_bot (R := S.integer F) hPne⟩
  let v₀ := heightOneSpectrumUnderSInteger F S v
  have : IsDiscreteValuationRing (Localization.AtPrime v₀.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 F) v₀.ne_bot _
  obtain ⟨πL, hπL_irr⟩ :=
    IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime v₀.asIdeal)
  obtain ⟨⟨π₀, s₀⟩, hπs⟩ := IsLocalization.surj v₀.asIdeal.primeCompl πL
  have hπ₀_gen : Ideal.span ({(algebraMap (𝓞 F) (Localization.AtPrime v₀.asIdeal) π₀)} :
      Set (Localization.AtPrime v₀.asIdeal)) = IsLocalRing.maximalIdeal _ := by
    rw [Ideal.span_singleton_eq_span_singleton.mpr (⟨(IsLocalization.map_units _ s₀).unit⁻¹,
      by rw [← hπs, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩ : Associated _ πL)]
    exact ((IsDiscreteValuationRing.irreducible_iff_uniformizer πL).mp hπL_irr).symm
  let ιOF : 𝓞 F →+* R := (algebraMap (S.integer F) R).comp (algebraMap (𝓞 F) (S.integer F))
  let π : Localization.AtPrime P := algebraMap R (Localization.AtPrime P) (ιOF π₀)
  have hπ_mem_P : ιOF π₀ ∈ P := (IsLocalization.AtPrime.to_map_mem_maximal_iff _ v₀.asIdeal π₀).mp
    (hπ₀_gen ▸ Ideal.subset_span rfl)
  have hπ_notUnit : ¬ IsUnit π := fun hu ↦
    (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime P)).ne_top (Ideal.eq_top_of_isUnit_mem
      _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _).mpr hπ_mem_P) hu)
  have hπS_ne0 : algebraMap (𝓞 F) (S.integer F) π₀ ≠ 0 := fun hS0 ↦ by
    rw [IsLocalization.injective (S.integer F) (Localization.submonoid_le_nonZeroDivisors S)
      (hS0.trans (map_zero _).symm), map_zero] at hπ₀_gen
    have hmax : πL ∈ IsLocalRing.maximalIdeal (Localization.AtPrime v₀.asIdeal) :=
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer πL).mp hπL_irr).symm ▸
        Ideal.subset_span rfl
    rw [← hπ₀_gen, Ideal.span_singleton_zero, Ideal.mem_bot] at hmax; exact hπL_irr.ne_zero hmax
  have hπ_ne0 : π ≠ 0 := fun h0 ↦ hπS_ne0 (hinj
    (IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
      (h0.trans (map_zero _).symm) |>.trans (map_zero _).symm))
  have hfact : ∀ {z : Localization.AtPrime P}, z ≠ 0 → ∃ n : ℕ, Associated (π ^ n) z := by
    intro z hz0; obtain ⟨⟨a, s⟩, hzs⟩ := IsLocalization.surj P.primeCompl z
    obtain ⟨L, aL, sL, incL, haL, hsL, hprop⟩ := hmem a s.1
    have : NumberField L.field := instNumberFieldUnramifiedSepLayer L
    exact associated_of_unramified_hom F (R := R) (E := L.field) S
      (primesAbovePullback (E := L.field) S) incL (fun r ↦ (hprop r).1) v rfl
      (L.mem.2.2 v₀ (heightOneSpectrumUnderSInteger_notMem F S v)) π₀ hπ_mem_P hπ₀_gen
      ((hprop 0).2 hπS_ne0 hπ_mem_P) hz0 hzs aL sL haL hsL
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨π, ⟨hπ_notUnit, fun x y hxy ↦ ?_⟩, hfact⟩
  obtain ⟨nx, ux, hux⟩ := hfact (z := x) (fun h ↦ hπ_ne0 (hxy.trans (by rw [h, zero_mul])))
  obtain ⟨ny, uy, huy⟩ := hfact (z := y) (fun h ↦ hπ_ne0 (hxy.trans (by rw [h, mul_zero])))
  have hpow : π = π ^ (nx + ny) * ((ux * uy : (Localization.AtPrime P)ˣ) : _) := by
    calc π = x * y := hxy
      _ = (π ^ nx * ux) * (π ^ ny * uy) := by rw [← hux, ← huy]
      _ = π ^ (nx + ny) * ((ux * uy : (Localization.AtPrime P)ˣ) : _) := by
        rw [pow_add, Units.val_mul, mul_mul_mul_comm]
  have hsum1 : nx + ny = 1 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Nat.lt_one_iff.mp hlt, pow_zero, one_mul] at hpow
      exact hπ_notUnit (hpow ▸ (ux * uy).isUnit)
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hgt)
      have h1 : π * (1 - π ^ (k + 1) * (ux * uy : (Localization.AtPrime P)ˣ)) = 0 := by
        rw [mul_sub, mul_one, ← mul_assoc,
          show π * π ^ (k + 1) = π ^ (nx + ny) by rw [hk, pow_succ']; ring, ← hpow, sub_self]
      exact hπ_notUnit (isUnit_iff_exists_inv.mpr ⟨π ^ k * (ux * uy : (Localization.AtPrime P)ˣ),
        by rw [← mul_assoc, ← pow_succ',
          (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hπ_ne0)).symm]⟩)
  rcases (by omega : nx = 0 ∨ ny = 0) with rfl | rfl
  · left; rw [pow_zero, one_mul] at hux; exact hux ▸ ux.isUnit
  · right; rw [pow_zero, one_mul] at huy; exact huy ▸ uy.isUnit

/-- The integral closure `sMaximalIntegralClosure F S S` is locally a discrete valuation ring. -/
theorem isLocallyDVR_sMaximalIntegralClosure (S : Set (HeightOneSpectrum (𝓞 F))) :
    IsLocallyDVR (sMaximalIntegralClosure F S S) := by
  let R := sMaximalIntegralClosure F S S
  have : Algebra.IsIntegral (S.integer F) R :=
    ⟨fun x ↦ (isIntegral_algHom_iff R.val Subtype.coe_injective).mp x.property⟩
  have hinj : Function.Injective (algebraMap (S.integer F) R) := fun x y h ↦ Subtype.ext
    ((algebraMap F ↥(maximalUnramifiedSep F S)).injective (congrArg (fun z : R ↦ z.1) h))
  refine isLocallyDVR_of_exists_unramified_layer F (R := R) S hinj fun a b ↦ ?_
  obtain ⟨L₁, a₁, ha₁, ha₁_eq⟩ := (mem_sMaximalIntegralClosure_iff_exists_layer F S S a.1).mp a.2
  obtain ⟨L₂, b₂, hb₂, hb₂_eq⟩ := (mem_sMaximalIntegralClosure_iff_exists_layer F S S b.1).mp b.2
  let L : UnramifiedSepLayer F S := ⟨L₁.field ⊔ L₂.field, sup_mem_unramifiedSepSet L₁.mem L₂.mem⟩
  have : NumberField L.field := instNumberFieldUnramifiedSepLayer L
  let _ : Algebra (S.integer F) (layerSInt F S L) := instAlgebraSIntegerLayerSInt F S L
  exact ⟨L, layerIncHom F S (le_sup_left : L₁.field ≤ L.field) ⟨a₁, ha₁⟩,
    layerIncHom F S (le_sup_right : L₂.field ≤ L.field) ⟨b₂, hb₂⟩, (layerSIntToMax F S L).toRingHom,
    Subtype.ext (Subtype.ext ha₁_eq), Subtype.ext (Subtype.ext hb₂_eq), fun r ↦
      ⟨by rw [layerSInt_algebraMap_tower F S L r]; exact (layerSIntToMax F S L).commutes _,
        fun hr0 hrP ↦ comap_layerSIntToMax_ne_bot F S L hr0 hrP⟩⟩

/-- The closed-fiber ideal `v R_∞ ⊆ sMaximalIntegralClosure F S S` above a finite place `v ∉ S`. -/
@[expose] def closedFiberIdeal (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) : Ideal (sMaximalIntegralClosure F S S) :=
  v.asIdeal.map (algebraMap (S.integer F) (sMaximalIntegralClosure F S S))

/-- The closed-fiber ring `A_v := R_∞ ⧸ v R_∞` over the finite residue field `S.integer F ⧸ v`. -/
@[expose] def closedFiberRing (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) : Type u :=
  sMaximalIntegralClosure F S S ⧸ closedFiberIdeal F S v

/-- Commutative ring structure on `closedFiberRing F S v`. -/
instance instCommRingClosedFiberRing (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) : CommRing (closedFiberRing F S v) :=
  Ideal.Quotient.commRing (closedFiberIdeal F S v)

/-- Residue-field algebra structure on `closedFiberRing F S v`. -/
instance instAlgebraResidueClosedFiberRing (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) :
    Algebra (S.integer F ⧸ v.asIdeal) (closedFiberRing F S v) :=
  Ideal.Quotient.algebraQuotientMapQuotient

/-- The extended ideal `v R_L` in a finite unramified-outside-`S` layer `L`. -/
abbrev layerFiberIdeal (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) (L : UnramifiedSepLayer F S) : Ideal (layerSInt F S L) :=
  v.asIdeal.map (algebraMap (S.integer F) (layerSInt F S L))

/-- The finite-layer closed-fiber quotient `R_L ⧸ v R_L`. -/
@[expose] def layerFiberRing (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) (L : UnramifiedSepLayer F S) : Type u :=
  layerSInt F S L ⧸ layerFiberIdeal F S v L

/-- Commutative ring structure on `layerFiberRing F S v L`. -/
instance instCommRingLayerFiberRing (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) (L : UnramifiedSepLayer F S) :
    CommRing (layerFiberRing F S v L) :=
  Ideal.Quotient.commRing (layerFiberIdeal F S v L)

/-- Residue-field algebra structure on `layerFiberRing F S v L`. -/
instance instAlgebraResidueLayerFiber (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) (L : UnramifiedSepLayer F S) :
    Algebra (S.integer F ⧸ v.asIdeal) (layerFiberRing F S v L) :=
  Ideal.Quotient.algebraQuotientMapQuotient

/-- Canonical algebra homomorphism `R_L ⧸ v R_L →ₐ[k_v] R_∞ ⧸ v R_∞`. -/
@[expose] def layerFiberToClosed (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) (L : UnramifiedSepLayer F S) :
    layerFiberRing F S v L →ₐ[S.integer F ⧸ v.asIdeal] closedFiberRing F S v where
  toRingHom := Ideal.Quotient.lift (layerFiberIdeal F S v L)
    ((Ideal.Quotient.mk (closedFiberIdeal F S v)).comp (layerSIntToMax F S L).toRingHom)
    (fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr <| by
      rw [closedFiberIdeal, ← (layerSIntToMax F S L).comp_algebraMap, ← Ideal.map_map]
      exact Ideal.mem_map_of_mem _ hx)
  commutes' q := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk _ (layerSIntToMax F S L (algebraMap (S.integer F) _ r)) = _
    rw [(layerSIntToMax F S L).commutes r]; rfl

private theorem ringHom_map_sum {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {ι : Type*} (s : Finset ι) (g : ι → A) : f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := map_sum f g s

private theorem ideal_eq_of_loc_max {A : Type u} [CommRing A] {I J : Ideal A}
    (h : ∀ (P : Ideal A) [P.IsMaximal],
      I.map (algebraMap A (Localization.AtPrime P)) =
        J.map (algebraMap A (Localization.AtPrime P))) : I = J :=
  Submodule.eq_of_localization_maximal (fun P _ ↦ Localization.AtPrime P) _
    (fun P _ ↦ Algebra.linearMap A (Localization.AtPrime P)) fun P _ ↦ by
      rw [Ideal.localized'_eq_map, Ideal.localized'_eq_map]; exact h P

private theorem layerFiberIdeal_eq_iInf_of_unramified {E : Type u} [Field E] [NumberField E]
    [Algebra F E] (S : Set (HeightOneSpectrum (𝓞 F))) (S' : Set (HeightOneSpectrum (𝓞 E)))
    (v : HeightOneSpectrum (S.integer F)) [Algebra (S.integer F) (S'.integer E)]
    [FaithfulSMul (S.integer F) (S'.integer E)] [Algebra.IsIntegral (S.integer F) (S'.integer E)]
    (htower : ∀ r : 𝓞 F, algebraMap (𝓞 E) (S'.integer E) (algebraMap (𝓞 F) (𝓞 E) r) =
      algebraMap (S.integer F) (S'.integer E) (algebraMap (𝓞 F) (S.integer F) r))
    (hur : Algebra.IsUnramifiedIn (𝓞 E) (heightOneSpectrumUnderSInteger F S v).asIdeal) :
    v.asIdeal.map (algebraMap (S.integer F) (S'.integer E)) =
      ⨅ w : { w : HeightOneSpectrum (S'.integer E) //
        w.asIdeal.comap (algebraMap (S.integer F) (S'.integer E)) = v.asIdeal }, w.1.asIdeal := by
  let RL := S'.integer E; let I := v.asIdeal.map (algebraMap (S.integer F) RL)
  let W := { w : HeightOneSpectrum RL // w.asIdeal.comap (algebraMap (S.integer F) RL) = v.asIdeal }
  apply le_antisymm (le_iInf fun w ↦ Ideal.map_le_iff_le_comap.mpr w.2.ge)
  suffices h : I = I ⊔ ⨅ w : W, w.1.asIdeal from le_sup_right.trans h.symm.le
  apply ideal_eq_of_loc_max; intro P hPmax
  have hPne : P ≠ ⊥ := fun h0 ↦ by
    obtain ⟨Q, hQprime, hQv⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
      (R := S.integer F) (S := RL) v.asIdeal ((RingHom.injective_iff_ker_eq_bot _).mp
        (FaithfulSMul.algebraMap_injective (S.integer F) RL) ▸ bot_le)
    have hQne : Q ≠ ⊥ := fun hQb ↦ v.ne_bot (hQv.symm.trans (hQb ▸
      Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (S.integer F) RL)))
    exact hQne ((h0 ▸ hPmax).eq_of_le hQprime.ne_top bot_le).symm
  let wP : HeightOneSpectrum RL := ⟨P, hPmax.isPrime, hPne⟩
  apply le_antisymm (Ideal.map_mono le_sup_left)
  by_cases hw : P.comap (algebraMap (S.integer F) RL) = v.asIdeal
  · let v₀ := heightOneSpectrumUnderSInteger F S v; let w₀ := heightOneSpectrumUnderSInteger E S' wP
    have hw₀_lies : w₀.asIdeal.LiesOver v₀.asIdeal := ⟨Ideal.ext fun r ↦ by
      rw [Ideal.mem_under, heightOneSpectrumUnderSInteger_asIdeal, Ideal.mem_comap, ← hw,
        Ideal.mem_comap, ← htower r]; rfl⟩
    have hmap0 := unramified_map_eq_maximalIdeal F v₀ w₀ hw₀_lies hur
    let eLoc := sIntegerAtPrimeEquiv E S' wP
    have hme := IsLocalRing.map_ringEquiv_maximalIdeal eLoc
    have hLHS : I.map (algebraMap RL (Localization.AtPrime P)) =
        IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
      rw [← hme, ← hmap0]; apply le_antisymm
      · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]; intro r hr
        rw [Ideal.mem_comap, Ideal.mem_comap, hmap0, hme]
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _).mpr (hw.ge hr)
      · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]; intro r hr
        have hEq : eLoc (algebraMap (𝓞 F) (Localization.AtPrime w₀.asIdeal) r) =
            algebraMap RL (Localization.AtPrime P)
              (algebraMap (S.integer F) RL (algebraMap (𝓞 F) (S.integer F) r)) :=
          (congrArg eLoc (IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) _ r)).trans
            ((sIntegerAtPrimeEquiv_algebraMap E S' wP _).trans
              (congrArg (algebraMap RL (Localization.AtPrime P)) (htower r)))
        exact (congrArg (· ∈ I.map (algebraMap RL (Localization.AtPrime P))) hEq).mpr
          (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hr))
    rw [Ideal.map_sup, hLHS]
    exact sup_le le_rfl ((Ideal.map_mono (iInf_le _ ⟨wP, hw⟩)).trans (Ideal.map_le_iff_le_comap.mpr
      (IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime P) P).ge))
  · obtain ⟨a, haL, haP⟩ := IsConcreteLE.not_le_iff_exists.mp fun hleP ↦
      hw (v.isMaximal.eq_of_le (Ideal.comap_isPrime _ P).ne_top
        (Ideal.map_le_iff_le_comap.mp hleP)).symm
    rw [Ideal.map_sup, Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ haL)
      (IsLocalization.map_units (Localization.AtPrime P) (⟨a, haP⟩ : P.primeCompl))]
    exact le_top

private theorem isIntegral_layerSInt (S : Set (HeightOneSpectrum (𝓞 F)))
    (L : UnramifiedSepLayer F S) [NumberField L.field] :
    Algebra.IsIntegral (S.integer F) (layerSInt F S L) := ⟨fun x ↦ by
  obtain ⟨p, hpm, hpx⟩ : x.1 ∈ (integralClosure (S.integer F) L.field : Set L.field) :=
    (integralClosure_integer_eq_primesAbovePullback (L := L.field) S).symm ▸ x.2
  refine ⟨p, hpm, Subtype.ext ?_⟩
  let inc : layerSInt F S L →+* L.field :=
    { toFun := Subtype.val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hc : inc.comp (algebraMap (S.integer F) (layerSInt F S L)) = algebraMap (S.integer F) _ :=
    RingHom.ext fun _ ↦ rfl
  change inc (Polynomial.eval₂ (algebraMap (S.integer F) (layerSInt F S L)) x p) = 0
  rw [Polynomial.hom_eval₂, hc]; exact hpx⟩

/-- Because `v ∉ S` is unramified in `L`, `v R_L` is the intersection of the primes above `v`. -/
theorem layerFiberIdeal_eq_iInf (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) (L : UnramifiedSepLayer F S) :
    have : NumberField L.field := instNumberFieldUnramifiedSepLayer L
    layerFiberIdeal F S v L = ⨅ w : { w : HeightOneSpectrum (layerSInt F S L) //
      w.asIdeal.comap (algebraMap (S.integer F) (layerSInt F S L)) = v.asIdeal }, w.1.asIdeal := by
  have : NumberField L.field := instNumberFieldUnramifiedSepLayer L
  have : Algebra.IsIntegral (S.integer F) (layerSInt F S L) := isIntegral_layerSInt F S L
  exact layerFiberIdeal_eq_iInf_of_unramified F (E := L.field) S
    (primesAbovePullback (E := L.field) S) v (layerSInt_algebraMap_tower F S L)
    (L.mem.2.2 _ (heightOneSpectrumUnderSInteger_notMem F S v))

/-- Only finitely many primes of `layerSInt F S L` lie over a given prime `v` of `S.integer F`. -/
theorem finite_primesOverSInteger (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) (L : UnramifiedSepLayer F S) :
    have : NumberField L.field := instNumberFieldUnramifiedSepLayer L
    Finite { w : HeightOneSpectrum (layerSInt F S L) //
      w.asIdeal.comap (algebraMap (S.integer F) (layerSInt F S L)) = v.asIdeal } := by
  have : NumberField L.field := instNumberFieldUnramifiedSepLayer L
  let v₀ := heightOneSpectrumUnderSInteger F S v; let RL := layerSInt F S L
  let _ : Algebra (S.integer F) RL := instAlgebraSIntegerLayerSInt F S L
  let _ : Algebra (𝓞 L.field) RL := Subalgebra.algebra _
  let S' := primesAbovePullback (E := L.field) S
  let W := { w : HeightOneSpectrum RL // w.asIdeal.comap (algebraMap (S.integer F) RL) = v.asIdeal }
  have hmap : Function.Injective (fun w : W ↦ heightOneSpectrumUnderSInteger L.field S' w.1) := by
    intro w₁ w₂ heq; apply Subtype.ext; apply HeightOneSpectrum.ext
    have heq' : w₁.1.asIdeal.under (𝓞 L.field) = w₂.1.asIdeal.under (𝓞 L.field) :=
      congrArg HeightOneSpectrum.asIdeal heq
    exact (IsLocalization.map_under (Localization.submonoid S') RL w₁.1.asIdeal).symm.trans
      (heq' ▸ IsLocalization.map_under (Localization.submonoid S') RL w₂.1.asIdeal)
  have hrange : Set.range (fun w : W ↦ heightOneSpectrumUnderSInteger L.field S' w.1) ⊆
      { u : HeightOneSpectrum (𝓞 L.field) | u.asIdeal.LiesOver v₀.asIdeal } := by
    rintro _ ⟨w, rfl⟩; refine ⟨Ideal.ext fun r ↦ ?_⟩
    change algebraMap (𝓞 F) (S.integer F) r ∈ v.asIdeal ↔
      algebraMap (𝓞 L.field) RL (algebraMap (𝓞 F) (𝓞 L.field) r) ∈ w.1.asIdeal
    rw [layerSInt_algebraMap_tower F S L r]
    exact (Ideal.ext_iff.mp w.2 (algebraMap (𝓞 F) (S.integer F) r)).symm
  have hne : v₀.asIdeal.map (algebraMap (𝓞 F) (𝓞 L.field)) ≠ ⊥ := fun hbot ↦ by
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v₀.ne_bot
    exact ha0 (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L.field)
      ((Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem _ ha)).trans (map_zero _).symm))
  have hfin0 : { u : HeightOneSpectrum (𝓞 L.field) | u.asIdeal.LiesOver v₀.asIdeal }.Finite := by
    refine ((UniqueFactorizationMonoid.normalizedFactors
      (v₀.asIdeal.map (algebraMap (𝓞 F) (𝓞 L.field)))).toFinset.finite_toSet.preimage
      (fun a _ b _ h ↦ HeightOneSpectrum.ext h)).subset fun u hu ↦ ?_
    have hmem := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors u.ne_bot
      hne).mp (Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mpr hu.over.le))
    rw [UniqueFactorizationMonoid.normalizedFactors_irreducible u.prime.irreducible] at hmem
    exact Multiset.mem_toFinset.mpr (Multiset.subset_of_le hmem (by simp))
  have : Finite (Set.range (fun w : W ↦ heightOneSpectrumUnderSInteger L.field S' w.1)) :=
    hfin0.subset hrange
  exact Finite.of_injective_finite_range hmap

/-- The canonical finite-layer transition `R_L ⧸ v R_L → R_∞ ⧸ v R_∞` is injective. -/
theorem layerFiberToClosed_injective (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) (L : UnramifiedSepLayer F S) :
    Function.Injective (layerFiberToClosed F S v L) := by
  have : NumberField L.field := instNumberFieldUnramifiedSepLayer L
  rw [injective_iff_map_eq_zero]; intro q hq
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hx : layerSIntToMax F S L x ∈ closedFiberIdeal F S v := Ideal.Quotient.eq_zero_iff_mem.mp hq
  have hfinL' : ∃ (L' : UnramifiedSepLayer F S) (hLL' : L ≤ L'),
      layerIncHom F S hLL' x ∈ layerFiberIdeal F S v L' := by
    rw [show closedFiberIdeal F S v =
        Ideal.span ((algebraMap (S.integer F) (sMaximalIntegralClosure F S S)) '' v.asIdeal) from
      rfl, Finsupp.mem_span_image_iff_linearCombination] at hx
    obtain ⟨c, hc_supp, hc_eq⟩ := hx
    have hc_lay : ∀ a ∈ c.support, ∃ (La : UnramifiedSepLayer F S) (ya : layerSInt F S La),
        layerSIntToMax F S La ya = c a := fun a _ ↦ by
      obtain ⟨La, y, hy, hy_eq⟩ :=
        (mem_sMaximalIntegralClosure_iff_exists_layer F S S (c a).1).mp (c a).2
      exact ⟨La, ⟨y, hy⟩, Subtype.ext (Subtype.ext hy_eq)⟩
    choose La ya hya using hc_lay
    have hfinSup : ∀ (s : Finset (S.integer F)) (hs : s ⊆ c.support),
        ∃ L' : UnramifiedSepLayer F S, L ≤ L' ∧ ∀ a (ha : a ∈ s), La a (hs ha) ≤ L' := by
      classical
      intro s; induction s using Finset.induction_on with
      | empty => intro _; exact ⟨L, le_rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
      | @insert b t _ ih =>
        intro hsub; obtain ⟨L₁, hLL₁, hle₁⟩ := ih fun a ha ↦ hsub (Finset.mem_insert_of_mem ha)
        let Lb := La b (hsub (Finset.mem_insert_self b t))
        refine ⟨⟨L₁.field ⊔ Lb.field, sup_mem_unramifiedSepSet L₁.mem Lb.mem⟩,
          hLL₁.trans (le_sup_left : L₁.field ≤ _), fun a ha ↦ (Finset.mem_insert.mp ha).elim
          (fun h ↦ h ▸ (le_sup_right : Lb.field ≤ _))
          (fun h ↦ (hle₁ a h).trans (le_sup_left : L₁.field ≤ _))⟩
    obtain ⟨L', hLL', hLaL'⟩ := hfinSup c.support Finset.Subset.rfl
    have : NumberField L'.field := instNumberFieldUnramifiedSepLayer L'
    have hsumL' : layerIncHom F S hLL' x = ∑ a ∈ c.support.attach,
        layerIncHom F S (hLaL' a.1 a.2) (ya a.1 a.2) *
          algebraMap (S.integer F) (layerSInt F S L') a.1 := by
      let R := sMaximalIntegralClosure F S S
      let incR : R →+* SeparableClosure F :=
        { toFun := fun z ↦ z.1.1, map_one' := rfl, map_mul' := fun _ _ ↦ rfl
          map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      let incL' : layerSInt F S L' →+* SeparableClosure F :=
        { toFun := fun z ↦ z.1.1, map_one' := rfl, map_mul' := fun _ _ ↦ rfl
          map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      have hsum_R : layerSIntToMax F S L x =
          ∑ a ∈ c.support.attach, c a.1 * algebraMap (S.integer F) R a.1 :=
        ((hc_eq.symm.trans (Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _)).trans
          (Finset.sum_attach c.support fun a ↦ c a * algebraMap (S.integer F) R a).symm)
      have hval2 := (congrArg incR hsum_R).trans (ringHom_map_sum incR c.support.attach _)
      have hval3 := (ringHom_map_sum incL' c.support.attach fun a ↦
          layerIncHom F S (hLaL' a.1 a.2) (ya a.1 a.2) *
            algebraMap (S.integer F) (layerSInt F S L') a.1).trans
        (Finset.sum_congr rfl fun a _ ↦ by
          change (layerIncHom F S (hLaL' a.1 a.2) (ya a.1 a.2)).1.1 *
              (algebraMap (S.integer F) (layerSInt F S L') a.1).1.1 = _
          rw [show (layerIncHom F S (hLaL' a.1 a.2) (ya a.1 a.2)).1.1 = (c a.1).1.1 from
            congrArg (fun z : R ↦ z.1.1) (hya a.1 a.2)])
      exact Subtype.ext (Subtype.ext (hval2.trans hval3.symm))
    exact ⟨L', hLL', hsumL' ▸ Ideal.sum_mem _ fun a _ ↦
      Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hc_supp a.2))⟩
  obtain ⟨L', hLL', hxL'⟩ := hfinL'
  have : NumberField L'.field := instNumberFieldUnramifiedSepLayer L'
  change Ideal.Quotient.mk (layerFiberIdeal F S v L) x =
    (0 : layerSInt F S L ⧸ layerFiberIdeal F S v L)
  rw [Ideal.Quotient.eq_zero_iff_mem, layerFiberIdeal_eq_iInf F S v L, Ideal.mem_iInf]; intro w
  let instAlgLL' : Algebra (layerSInt F S L) (layerSInt F S L') := (layerIncHom F S hLL').toAlgebra
  let _ : SMul (layerSInt F S L) (layerSInt F S L') := instAlgLL'.toSMul
  have : IsScalarTower (S.integer F) (layerSInt F S L) (layerSInt F S L') :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      Subtype.ext ((IntermediateField.inclusion hLL').commutes r.1).symm
  have : Algebra.IsIntegral (S.integer F) (layerSInt F S L') := isIntegral_layerSInt F S L'
  have : Algebra.IsIntegral (layerSInt F S L) (layerSInt F S L') :=
    Algebra.IsIntegral.tower_top (S.integer F)
  obtain ⟨w', _, hw'over⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (R := layerSInt F S L) (S := layerSInt F S L') w.1.asIdeal
    ((RingHom.injective_iff_ker_eq_bot (layerIncHom F S hLL')).mp (fun a b h ↦ Subtype.ext
      ((IntermediateField.inclusion hLL').injective
        (congrArg (fun z : layerSInt F S L' ↦ z.1) h))) ▸ bot_le)
  have hle_w' : layerFiberIdeal F S v L' ≤ w' := Ideal.map_le_iff_le_comap.mpr fun r hr ↦ by
    rw [Ideal.mem_comap, show algebraMap (S.integer F) (layerSInt F S L') r =
      (layerIncHom F S hLL') (algebraMap (S.integer F) (layerSInt F S L) r) from
      Subtype.ext ((IntermediateField.inclusion hLL').commutes r.1).symm]
    change algebraMap (S.integer F) (layerSInt F S L) r ∈ w'.under (layerSInt F S L)
    rw [hw'over]; exact w.2.ge hr
  rw [← hw'over]; exact hle_w' hxL'

/-- Residue-field homomorphism `k_v →+* R_L ⧸ w` for primes `w` over `v`. -/
@[expose] def layerQuotHom (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) (L : UnramifiedSepLayer F S)
    (w : { w : HeightOneSpectrum (layerSInt F S L) //
      w.asIdeal.comap (algebraMap (S.integer F) (layerSInt F S L)) = v.asIdeal }) :
    (S.integer F ⧸ v.asIdeal) →+* (layerSInt F S L ⧸ w.1.asIdeal) :=
  Ideal.Quotient.lift v.asIdeal ((Ideal.Quotient.mk w.1.asIdeal).comp
    (algebraMap (S.integer F) (layerSInt F S L)))
    (fun _ hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [← w.2] at hr; exact hr))

/-- Chinese Remainder decomposition of a finite-layer closed fiber `R_L ⧸ v R_L` into a finite
product of finite residue fields `∏_{w ∣ v} R_L ⧸ w`. -/
@[expose] def layerFiberEquivPi (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) (L : UnramifiedSepLayer F S) :
    let RL := layerSInt F S L
    let W := { w : HeightOneSpectrum RL //
      w.asIdeal.comap (algebraMap (S.integer F) RL) = v.asIdeal }
    let _ : ∀ w : W, Algebra (S.integer F ⧸ v.asIdeal) (RL ⧸ w.1.asIdeal) :=
      fun w ↦ (layerQuotHom F S v L w).toAlgebra
    layerFiberRing F S v L ≃ₐ[S.integer F ⧸ v.asIdeal] ∀ w : W, RL ⧸ w.1.asIdeal := by
  intro RL W _; have : Finite W := finite_primesOverSInteger F S v L
  let _ : Fintype W := Fintype.ofFinite W
  let e0 := Ideal.quotEquivOfEq (layerFiberIdeal_eq_iInf F S v L)
  let e1 := Ideal.quotientInfRingEquivPiQuotient (fun w : W ↦ w.1.asIdeal) fun w₁ w₂ hne ↦
    Ideal.isCoprime_iff_sup_eq.mpr (by
      by_contra hnt; have heq := w₁.1.isMaximal.eq_of_le hnt le_sup_left
      exact hne (Subtype.ext (HeightOneSpectrum.ext
        (w₂.1.isMaximal.eq_of_le w₁.1.isPrime.ne_top (heq ▸ le_sup_right)).symm)))
  exact AlgEquiv.ofRingEquiv (f := e0.trans e1) fun q ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q; funext w; rfl
end LocallyDVRAndFibers
/-! ### Section 2: Generic-Point Cohomological Dimension, Brauer Torsion, and `H^q(E_S, μ_{ℓ^m})` -/
section GenericPointCohomology
section ResFun
variable {G₁ : Type u₁} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
  {G₂ : Type u₂} [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
  {M₁ : Type u₁} [AddCommGroup M₁] [TopologicalSpace M₁] [DiscreteTopology M₁]
  [DistribMulAction G₁ M₁] {M₂ : Type u₂} [AddCommGroup M₂]
  [TopologicalSpace M₂] [DiscreteTopology M₂] [DistribMulAction G₂ M₂]
private def resFun (eG : G₁ ≃ₜ* G₂) (eM : M₁ ≃+ M₂) :
    ∀ n : ℕ, { f : (TopRep.resolutionX (ofDiscreteModule ℤ G₁ M₁) n).V →
        (TopRep.resolutionX (ofDiscreteModule ℤ G₂ M₂) n).V // Continuous f }
  | 0 => ⟨eM, continuous_of_discreteTopology⟩
  | n + 1 => ⟨fun F ↦ (⟨(resFun eG eM n).1, (resFun eG eM n).2⟩ : C(_, _)).comp
        (F.comp ⟨eG.symm, eG.symm.continuous⟩),
      (ContinuousMap.continuous_postcomp _).comp (ContinuousMap.continuous_precomp _)⟩

private theorem resFun_sub (eG : G₁ ≃ₜ* G₂) (eM : M₁ ≃+ M₂) :
    ∀ n x y, (resFun eG eM n).1 (x - y) = (resFun eG eM n).1 x - (resFun eG eM n).1 y
  | 0, x, y => map_sub eM x y
  | n + 1, _, _ => ContinuousMap.ext fun _ ↦ resFun_sub eG eM n _ _

private theorem resFun_smul (eG : G₁ ≃ₜ* G₂) (eM : M₁ ≃+ M₂)
    (heM : ∀ g m, eM (g • m) = eG g • eM m) :
    ∀ n g x, (resFun eG eM n).1 ((TopRep.resolutionX (ofDiscreteModule ℤ G₁ M₁) n).ρ g x) =
      (TopRep.resolutionX (ofDiscreteModule ℤ G₂ M₂) n).ρ (eG g) ((resFun eG eM n).1 x)
  | 0, g, x => heM g x
  | n + 1, g, F => ContinuousMap.ext fun h ↦ by
    have hg : g⁻¹ * eG.symm h = eG.symm ((eG g)⁻¹ * h) := by
      rw [map_mul, map_inv, eG.symm_apply_apply]
    change (resFun eG eM n).1
      ((TopRep.resolutionX (ofDiscreteModule ℤ G₁ M₁) n).ρ g (F (g⁻¹ * eG.symm h))) = _
    rw [hg, resFun_smul eG eM heM n g]; rfl

private theorem resFun_d (eG : G₁ ≃ₜ* G₂) (eM : M₁ ≃+ M₂) :
    ∀ n x, (resFun eG eM (n + 1)).1 (((ofDiscreteModule ℤ G₁ M₁).d n).hom x) =
      ((ofDiscreteModule ℤ G₂ M₂).d n).hom ((resFun eG eM n).1 x)
  | 0, _ => rfl
  | n + 1, F => ContinuousMap.ext fun g ↦ by
    change (resFun eG eM (n + 1)).1 (((ofDiscreteModule ℤ G₁ M₁).d (n + 1)).hom F (eG.symm g)) = _
    rw [TopRep.hom_d_succ, TopRep.hom_d_succ]
    change (resFun eG eM (n + 1)).1 (F - ((ofDiscreteModule ℤ G₁ M₁).d n).hom (F (eG.symm g))) = _
    rw [resFun_sub, resFun_d eG eM n]; rfl

private theorem resFun_comp_symm (eG : G₁ ≃ₜ* G₂) (eM : M₁ ≃+ M₂) :
    ∀ n x, (resFun eG eM n).1 ((resFun eG.symm eM.symm n).1 x) = x
  | 0, x => eM.apply_symm_apply x
  | n + 1, F => ContinuousMap.ext fun g ↦ by
    change (resFun eG eM n).1 ((resFun eG.symm eM.symm n).1 (F (eG (eG.symm g)))) = F g
    rw [eG.apply_symm_apply, resFun_comp_symm eG eM n]

private theorem subsingleton_continuousCohomology_succ_of_equiv (eG : G₁ ≃ₜ* G₂) (eM : M₁ ≃+ M₂)
    (heM : ∀ g m, eM (g • m) = eG g • eM m) (m : ℕ)
    [Subsingleton (continuousCohomology (m + 1) (ofDiscreteModule ℤ G₁ M₁))] :
    Subsingleton (continuousCohomology (m + 1) (ofDiscreteModule ℤ G₂ M₂)) := by
  let C₀ := TopRep.homogeneousCochains (ofDiscreteModule ℤ G₁ M₁)
  let C := TopRep.homogeneousCochains (ofDiscreteModule ℤ G₂ M₂)
  have heMs : ∀ g m, eM.symm (g • m) = eG.symm g • eM.symm m := fun g m ↦
    eM.injective (by rw [eM.apply_symm_apply, heM, eG.apply_symm_apply, eM.apply_symm_apply])
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨z, rfl⟩ := HomologicalComplex.homologyπ_surjective _ (m + 1) c
  rw [HomologicalComplex.homologyπ_eq_zero_iff _ _ (CochainComplex.prev_nat_succ m)]
  let x := C.iCycles (m + 1) z
  have hx : (C.d (m + 1) (m + 2)).hom x = 0 :=
    ConcreteCategory.congr_hom (C.iCycles_d (m + 1) (m + 2)) z
  let x₀ : C₀.X (m + 1) := ⟨(resFun eG.symm eM.symm (m + 2)).1 x.1, fun g ↦ by
    rw [← eG.symm_apply_apply g, ← resFun_smul eG.symm eM.symm heMs (m + 2) (eG g)]
    exact congrArg _ (x.2 (eG g))⟩
  have hx₀ : (C₀.d (m + 1) (m + 2)).hom x₀ = 0 := by
    apply Subtype.ext; rw [TopRep.homogeneousCochains.d_apply, Submodule.coe_zero]
    change (TopRep.d _ (m + 2)).hom ((resFun eG.symm eM.symm (m + 2)).1 x.1) = 0
    rw [← resFun_d eG.symm eM.symm (m + 2) x.1]
    have hx' := congrArg Subtype.val hx
    rw [TopRep.homogeneousCochains.d_apply, Submodule.coe_zero] at hx'
    rw [hx', ← sub_self (0 : (TopRep.resolutionX (ofDiscreteModule ℤ G₂ M₂) (m + 3)).V),
      resFun_sub, sub_self]
  let z₀ := C₀.cyclesMkOfEq x₀ (m + 2) (CochainComplex.next ℕ (m + 1)) hx₀
  obtain ⟨y₀, hy₀⟩ := (HomologicalComplex.homologyπ_eq_zero_iff _ _
    (CochainComplex.prev_nat_succ m)).mp (Subsingleton.elim _ 0 : C₀.homologyπ (m + 1) z₀ = 0)
  refine ⟨⟨(resFun eG eM (m + 1)).1 y₀.1, fun g ↦ by
    obtain ⟨g₀, rfl⟩ := eG.surjective g; rw [← resFun_smul eG eM heM (m + 1) g₀, y₀.2 g₀]⟩,
    C.iCycles_injective (m + 1)
      ((ConcreteCategory.congr_hom (C.toCycles_i m (m + 1)) _).trans (Subtype.ext ?_))⟩
  rw [TopRep.homogeneousCochains.d_apply]
  change (TopRep.d _ (m + 1)).hom ((resFun eG eM (m + 1)).1 y₀.1) = x.1
  rw [← resFun_d eG eM (m + 1) y₀.1]
  have hy₀' := congrArg (fun t ↦ (C₀.iCycles (m + 1) t).1) hy₀
  rw [HomologicalComplex.iCycles_cyclesMkOfEq] at hy₀'
  have hto := congrArg Subtype.val (ConcreteCategory.congr_hom (C₀.toCycles_i m (m + 1)) y₀)
  rw [TopRep.homogeneousCochains.d_apply] at hto
  exact (congrArg (resFun eG eM (m + 2)).1 (hto.symm.trans hy₀')).trans
    (resFun_comp_symm eG eM (m + 2) x.1)
end ResFun
/-- For any number field `F` in any universe `u` and any odd prime `ℓ`, the `ℓ`-cohomological
dimension of `AbsoluteGaloisGroup F` is at most `2`. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_le_two {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (F : Type u) [Field F] [NumberField F] :
    cohomologicalDimensionAt.{u} ℓ (AbsoluteGaloisGroup F) ≤ 2 := by
  have huniv (K : Type u) [Field K] [NumberField K] :
      unramifiedOutsideMaximalField K Set.univ = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    have : FiniteDimensional K (IntermediateField.adjoin K ({z} : Set (AlgebraicClosure K))) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
    have hmem : IntermediateField.normalClosure K (IntermediateField.adjoin K {z})
        (AlgebraicClosure K) ≤ unramifiedOutsideMaximalField K Set.univ := by
      rw [unramifiedOutsideMaximalField_def]
      exact le_sSup ⟨_root_.normalClosure.is_finiteDimensional K _ _,
        { to_isSeparable := Algebra.IsSeparable.of_integral K _,
          to_normal := _root_.normalClosure.normal K _ (AlgebraicClosure K) },
        fun _ hv ↦ (hv (Set.mem_univ _)).elim⟩
    exact hmem (IntermediateField.le_normalClosure _ (IntermediateField.subset_adjoin K {z} rfl))
  have eMk (K : Type u) [Field K] [NumberField K] :
      Field.absoluteGaloisGroup K ≃ₜ* unramifiedOutsideGaloisGroup K Set.univ := by
    let φ := unramifiedOutsideMk K Set.univ
    have hinj : Function.Injective φ := fun σ τ hστ ↦ AlgEquiv.ext fun z ↦ by
      have hz : z ∈ unramifiedOutsideMaximalField K Set.univ := (huniv K).symm ▸ trivial
      have h1 := congrArg (fun f : unramifiedOutsideGaloisGroup K Set.univ ↦ (f ⟨z, hz⟩).1) hστ
      rw [unramifiedOutsideMk_apply, unramifiedOutsideMk_apply] at h1
      exact (σ.restrictNormal_commutes (unramifiedOutsideMaximalField K Set.univ)
        ⟨z, hz⟩).symm.trans (h1.trans (τ.restrictNormal_commutes
          (unramifiedOutsideMaximalField K Set.univ) ⟨z, hz⟩))
    have : T2Space (unramifiedOutsideGaloisGroup K Set.univ) := krullTopology_t2
    let he := φ.continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective φ ⟨hinj, surjective_unramifiedOutsideMk K Set.univ⟩)
    exact { toEquiv := he.toEquiv, continuous_toFun := he.continuous,
            continuous_invFun := he.continuous_invFun, map_mul' := φ.map_mul }
  obtain ⟨F₀, _, _, _, _, S₀, _, eG, _, hS₀, _⟩ :=
    exists_shrink_unramifiedOutsideEquiv (ℓ := ℓ) F Set.univ (Set.subset_univ _)
  have hS₀_univ : S₀ = Set.univ := Set.eq_univ_iff_forall.mpr fun v₀ ↦ (hS₀ v₀).mpr (Set.mem_univ _)
  subst hS₀_univ; let G₀ := unramifiedOutsideGaloisGroup F₀ Set.univ
  have hcd0 : cohomologicalDimensionAt.{0} ℓ G₀ ≤ 2 :=
    cohomologicalDimensionAt_unramifiedOutsideGaloisGroup_le_two hℓ2 F₀ Set.univ (Set.subset_univ _)
  let eAll : G₀ ≃ₜ* AbsoluteGaloisGroup F :=
    eG.trans ((eMk F).symm.trans (absoluteGaloisGroupRestrictEquiv F))
  refine (cohomologicalDimensionAt_le_iff_forall_finite (G := AbsoluteGaloisGroup F)
    hℓ.out.ne_zero 2).mpr fun M _ _ _ _ _ hfinM hPM i hi ↦ ?_
  have : Fintype M := Fintype.ofFinite M; let _ : Small.{0} M := inferInstance
  let eSh : Shrink.{0} M ≃ M := (equivShrink M).symm
  let _ : AddCommGroup (Shrink.{0} M) := eSh.addCommGroup
  let _ : TopologicalSpace (Shrink.{0} M) := ⊥; have : DiscreteTopology (Shrink.{0} M) := ⟨rfl⟩
  let eM : Shrink.{0} M ≃+ M := ⟨eSh, fun _ _ ↦ Equiv.apply_symm_apply eSh _⟩
  let _ : DistribMulAction G₀ (Shrink.{0} M) :=
    { smul := fun g x ↦ eM.symm (eAll g • eM x)
      one_smul := fun x ↦ by change eM.symm (eAll 1 • eM x) = x; simp
      mul_smul := fun g h x ↦ eM.symm_apply_eq.mpr (by
        change eAll (g * h) • eM x = eM (eM.symm (eAll g • eM (eM.symm (eAll h • eM x))))
        rw [map_mul, mul_smul, eM.apply_symm_apply, eM.apply_symm_apply])
      smul_zero := fun g ↦ by change eM.symm (eAll g • eM 0) = 0; simp
      smul_add := fun g x y ↦ eM.symm_apply_eq.mpr (by
        change eAll g • eM (x + y) = eM (eM.symm (eAll g • eM x) + eM.symm (eAll g • eM y))
        rw [map_add, map_add, smul_add, eM.apply_symm_apply, eM.apply_symm_apply]) }
  have : ContinuousSMul G₀ (Shrink.{0} M) := ⟨continuous_discrete_rng.mpr fun z ↦ by
    have hpre : ((fun p : G₀ × Shrink.{0} M ↦ p.1 • p.2) ⁻¹' {z}) = (Prod.map eAll eM) ⁻¹'
        ((fun p : AbsoluteGaloisGroup F × M ↦ p.1 • p.2) ⁻¹' {eM z}) := by
      ext ⟨g, x⟩; exact eM.symm_apply_eq
    exact hpre ▸ ((isOpen_discrete _).preimage continuous_smul).preimage
      (eAll.continuous.prodMap continuous_of_discreteTopology)⟩
  have : Finite (Shrink.{0} M) := Finite.of_equiv M eSh.symm
  have hPM₀ : IsAddPGroup ℓ (Shrink.{0} M) := fun x ↦ by
    obtain ⟨k, hk⟩ := hPM (eM x); exact ⟨k, eM.injective (by rw [map_nsmul, hk, map_zero])⟩
  have : Subsingleton (continuousCohomology i (ofDiscreteModule ℤ G₀ (Shrink.{0} M))) :=
    (cohomologicalDimensionAt_le_iff_forall_finite hℓ.out.ne_zero 2).mp hcd0 _ hPM₀ i hi
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  exact subsingleton_continuousCohomology_succ_of_equiv eAll eM
    (fun g x ↦ eM.apply_symm_apply (eAll g • eM x)) m

/-- For any number field `F`, any odd prime `ℓ`, and any set of places `S`, the `ℓ`-cohomological
dimension of `AbsoluteGaloisGroup ↥(maximalUnramifiedSep F S)` is at most `2`. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_maximalUnramifiedSep_le_two
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    cohomologicalDimensionAt.{u} ℓ (AbsoluteGaloisGroup ↥(maximalUnramifiedSep F S)) ≤ 2 := by
  let E := maximalUnramifiedSep F S; have hfr : E.val.fieldRange = E := by ext x; simp
  rw [cohomologicalDimensionAt_congr (absoluteGaloisGroupEquivFixingSubgroup F ↥E E.val), hfr]
  exact (cohomologicalDimensionAt_le_of_isClosed (isClosed_fixing_maximalSep F S)).trans
    (cohomologicalDimensionAt_absoluteGaloisGroup_le_two hℓ2 F)

private theorem addEquiv_nsmul_eq_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) {n : ℕ} {x : A} (hx : n • x = 0) : n • e x = 0 := by rw [← map_nsmul, hx, map_zero]

private theorem explicitMap2_nsmul_eq_zero {G₁ G₂ M₁ M₂ : Type*}
    [Monoid G₁] [TopologicalSpace G₁] [ContinuousMul G₁]
    [Monoid G₂] [TopologicalSpace G₂] [ContinuousMul G₂]
    [AddCommGroup M₁] [TopologicalSpace M₁] [IsTopologicalAddGroup M₁]
    [DistribMulAction G₁ M₁] [ContinuousSMul G₁ M₁]
    [AddCommGroup M₂] [TopologicalSpace M₂] [IsTopologicalAddGroup M₂]
    [DistribMulAction G₂ M₂] [ContinuousSMul G₂ M₂]
    (f : G₂ →ₜ* G₁) (q : M₁ →+ M₂) (hq : Continuous q)
    (hfq : ∀ g m, q (f g • m) = g • q m) {n : ℕ} {z : H2 G₁ M₁} (hz : n • z = 0) :
    n • explicitMap2 G₁ M₁ G₂ M₂ f q hq hfq z = 0 := by
  rw [← map_nsmul, hz, map_zero]

private theorem exists_openSubgroup_torsion_h2_lift {F₀ : Type} [Field F₀] [NumberField F₀]
    (H : Subgroup (AbsoluteGaloisGroup F₀))
    (hH_closed : IsClosed (H : Set (AbsoluteGaloisGroup F₀)))
    (n : ℕ) (zH : H2 H (UnitsCoeff F₀)) (hzH_tors : n • zH = 0) :
    ∃ (U : Subgroup (AbsoluteGaloisGroup F₀)) (_ : IsOpen (U : Set (AbsoluteGaloisGroup F₀)))
      (hHU : H ≤ U) (zU : H2 U (UnitsCoeff F₀)), n • zU = 0 ∧
      explicitMap2 U (UnitsCoeff F₀) H (UnitsCoeff F₀) (ContinuousMonoidHom.subgroupInclusion hHU)
        (AddMonoidHom.id _) continuous_id (fun _ _ ↦ rfl) zU = zH := by
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective zH
  obtain ⟨b, hb_cont, hcb⟩ := mem_B2_iff'.mp (H2pi_eq_zero_iff.mp (by
    change n • (c : H2 H (UnitsCoeff F₀)) = 0; rw [hc]; exact hzH_tors))
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH_closed.isCompact
  have hc_cont : Continuous c.1 := (mem_Z2_iff.mp c.2).1
  obtain ⟨W_act, hW_act⟩ := (((isCompact_univ.image hc_cont).finite_of_discrete).union
    ((isCompact_univ.image hb_cont).finite_of_discrete)).exists_openNormalSubgroup_smul_eq_self
    (G := AbsoluteGaloisGroup F₀)
  obtain ⟨V_b, hVb_open, hVb_1, hVb⟩ := ((IsLocallyConstant.iff_continuous b).mpr hb_cont
    ).exists_isOpen_forall_mul_right_eq (σ := id) (1 : H) continuous_id.continuousAt
  obtain ⟨V_c, hVc_open, hVc_1, hVc⟩ := ((IsLocallyConstant.iff_continuous c.1).mpr hc_cont
    ).exists_isOpen_forall_mul_right_eq (σ := id) ((1, 1) : H × H) continuous_id.continuousAt
  obtain ⟨V₁, V₂, hV₁, hV₂, h1V₁, h1V₂, hV₁₂⟩ := isOpen_prod_iff.mp hVc_open 1 1 hVc_1
  obtain ⟨O_G, hO_G, hO_eq⟩ := isOpen_induced_iff.mp (hVb_open.inter (hV₁.inter hV₂))
  obtain ⟨Em, hEm_fin, hEm_norm, hW_mod⟩ := (krullTopology_mem_nhds_one_iff_of_normal F₀
    (SeparableClosure F₀) O_G).mp (hO_G.mem_nhds ((congrArg ((1 : H) ∈ ·) hO_eq).mpr
      ⟨hVb_1, h1V₁, h1V₂⟩))
  have : FiniteDimensional F₀ Em := hEm_fin; have : Normal F₀ Em := hEm_norm
  have hWm_on := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois Em).mpr
    ⟨hEm_fin, { to_isSeparable := Algebra.IsSeparable.of_integral F₀ _, to_normal := hEm_norm }⟩
  let W_mod : Subgroup (AbsoluteGaloisGroup F₀) := Em.fixingSubgroup
  let W₀ : Subgroup (AbsoluteGaloisGroup F₀) := W_act.toSubgroup ⊓ W_mod; let U := H ⊔ W₀
  have hW₀_open : IsOpen (W₀ : Set (AbsoluteGaloisGroup F₀)) := W_act.isOpen.inter hWm_on.1
  have : W_act.toSubgroup.Normal := W_act.isNormal'; have : W_mod.Normal := hWm_on.2
  have : W₀.Normal := Subgroup.normal_inf_normal W_act.toSubgroup W_mod
  have hU_mem (u : U) : ∃ (h : H) (w : W₀), (u : AbsoluteGaloisGroup F₀) = h * w := by
    obtain ⟨h, hh, w, hw, heq⟩ := Subgroup.mem_sup_of_normal_right.mp u.2
    exact ⟨⟨h, hh⟩, ⟨w, hw⟩, heq.symm⟩
  have hdiff_mem {h₁ h₂ : H} {w₁ w₂ : W₀} (heq : (h₁ : AbsoluteGaloisGroup F₀) * w₁ = h₂ * w₂) :
      (h₁⁻¹ * h₂ : H) ∈ V_b ∧ (h₁⁻¹ * h₂ : H) ∈ V₁ ∧ (h₁⁻¹ * h₂ : H) ∈ V₂ := by
    have h1 : ((h₁⁻¹ * h₂ : H) : AbsoluteGaloisGroup F₀) = w₁ * w₂⁻¹ := by
      rw [Subgroup.coe_mul, InvMemClass.coe_inv, InvMemClass.coe_inv w₂]
      simpa [mul_assoc] using (congrArg ((h₁ : AbsoluteGaloisGroup F₀)⁻¹ * · * w₂⁻¹) heq).symm
    have hO : (h₁⁻¹ * h₂ : H) ∈ (Subtype.val ⁻¹' O_G : Set H) :=
      hW_mod (h1.symm ▸ W_mod.mul_mem w₁.2.2 (W_mod.inv_mem w₂.2.2))
    rw [hO_eq] at hO; exact ⟨hO.1, hO.2.1, hO.2.2⟩
  let cU_fun : U × U → UnitsCoeff F₀ := fun p ↦
    c.1 (Classical.choose (hU_mem p.1), Classical.choose (hU_mem p.2))
  let bU_fun : U → UnitsCoeff F₀ := fun u ↦ b (Classical.choose (hU_mem u))
  have hcU_eval {u₁ u₂ : U} {h₁ h₂ : H} {w₁ w₂ : W₀} (e₁ : (u₁ : AbsoluteGaloisGroup F₀) = h₁ * w₁)
      (e₂ : (u₂ : AbsoluteGaloisGroup F₀) = h₂ * w₂) : cU_fun (u₁, u₂) = c.1 (h₁, h₂) := by
    obtain ⟨_, hw₁'⟩ := Classical.choose_spec (hU_mem u₁)
    obtain ⟨_, hw₂'⟩ := Classical.choose_spec (hU_mem u₂)
    simpa [cU_fun, Prod.mul_def] using (hVc ((Classical.choose (hU_mem u₁))⁻¹ * h₁,
      (Classical.choose (hU_mem u₂))⁻¹ * h₂)
      (hV₁₂ ⟨(hdiff_mem (hw₁'.symm.trans e₁)).2.1, (hdiff_mem (hw₂'.symm.trans e₂)).2.2⟩)
      (Classical.choose (hU_mem u₁), Classical.choose (hU_mem u₂))).symm
  have hbU_eval {u : U} {h : H} {w : W₀} (e : (u : AbsoluteGaloisGroup F₀) = h * w) :
      bU_fun u = b h := by
    obtain ⟨_, hw'⟩ := Classical.choose_spec (hU_mem u)
    simpa [bU_fun] using (hVb ((Classical.choose (hU_mem u))⁻¹ * h)
      (hdiff_mem (hw'.symm.trans e)).1 (Classical.choose (hU_mem u))).symm
  have hstep {u v : U} {h : H} {w : W₀} (hv : (u⁻¹ * v : AbsoluteGaloisGroup F₀) ∈ W₀)
      (hu : (u : AbsoluteGaloisGroup F₀) = h * w) :
      (v : AbsoluteGaloisGroup F₀) = h * (w * ⟨(u⁻¹ * v : AbsoluteGaloisGroup F₀), hv⟩ : W₀) := by
    change (v : AbsoluteGaloisGroup F₀) =
      (h : AbsoluteGaloisGroup F₀) * (w * ((u : AbsoluteGaloisGroup F₀)⁻¹ * v))
    rw [← mul_assoc, ← hu, mul_inv_cancel_left]
  have hS_open (u : U) : IsOpen { v : U | (u⁻¹ * v : AbsoluteGaloisGroup F₀) ∈ W₀ } :=
    hW₀_open.preimage (continuous_const.mul continuous_subtype_val)
  have hcU_cont : Continuous cU_fun := continuous_discrete_rng.mpr fun m ↦
    isOpen_iff_mem_nhds.mpr fun ⟨u₁, u₂⟩ hm ↦ by
      obtain ⟨h₁, w₁, hw₁⟩ := hU_mem u₁; obtain ⟨h₂, w₂, hw₂⟩ := hU_mem u₂
      refine Filter.mem_of_superset (((hS_open u₁).prod (hS_open u₂)).mem_nhds ⟨by simp, by simp⟩)
        fun ⟨v₁, v₂⟩ ⟨hv₁, hv₂⟩ ↦ ?_
      change cU_fun (v₁, v₂) = m
      rw [hcU_eval (hstep hv₁ hw₁) (hstep hv₂ hw₂), ← hcU_eval hw₁ hw₂]; exact hm
  have hbU_cont : Continuous bU_fun := continuous_discrete_rng.mpr fun m ↦
    isOpen_iff_mem_nhds.mpr fun u hm ↦ by
      obtain ⟨h, w, hw⟩ := hU_mem u
      refine Filter.mem_of_superset ((hS_open u).mem_nhds (by simp)) fun v hv ↦ ?_
      change bU_fun v = m; rw [hbU_eval (hstep hv hw), ← hbU_eval hw]; exact hm
  have hmul_W₀ {u₁ u₂ : U} {h₁ h₂ : H} {w₁ w₂ : W₀} (hw₁ : (u₁ : AbsoluteGaloisGroup F₀) = h₁ * w₁)
      (hw₂ : (u₂ : AbsoluteGaloisGroup F₀) = h₂ * w₂) :
      ∃ w : W₀, ((u₁ * u₂ : U) : AbsoluteGaloisGroup F₀) = (h₁ * h₂ : H) * w :=
    ⟨⟨(h₂ : AbsoluteGaloisGroup F₀)⁻¹ * w₁ * h₂, ‹W₀.Normal›.conj_mem' w₁ w₁.2 h₂⟩ * w₂, by
      change (u₁ : AbsoluteGaloisGroup F₀) * u₂ = _
      rw [hw₁, hw₂, Subgroup.coe_mul, Subgroup.coe_mul]; group⟩
  have hW_smul {u : U} {h : H} {w : W₀} (hu : (u : AbsoluteGaloisGroup F₀) = h * w)
      {z} (hz : z ∈ (c.1 '' Set.univ ∪ b '' Set.univ : Set (UnitsCoeff F₀))) : u • z = h • z := by
    change (u : AbsoluteGaloisGroup F₀) • z = (h : AbsoluteGaloisGroup F₀) • z
    rw [hu, mul_smul, hW_act w w.2.1 z hz]
  let cU : Z2 U (UnitsCoeff F₀) := ⟨cU_fun, mem_Z2_iff.mpr ⟨hcU_cont, fun u₁ u₂ u₃ ↦ by
    obtain ⟨h₁, w₁, hw₁⟩ := hU_mem u₁; obtain ⟨h₂, w₂, hw₂⟩ := hU_mem u₂
    obtain ⟨h₃, w₃, hw₃⟩ := hU_mem u₃
    obtain ⟨w₁₂, h12⟩ := hmul_W₀ hw₁ hw₂; obtain ⟨w₂₃, h23⟩ := hmul_W₀ hw₂ hw₃
    rw [hcU_eval hw₂ hw₃, hcU_eval h12 hw₃, hcU_eval hw₁ h23, hcU_eval hw₁ hw₂,
      hW_smul hw₁ (Or.inl ⟨(h₂, h₃), trivial, rfl⟩)]
    exact (mem_Z2_iff.mp c.2).2 h₁ h₂ h₃⟩⟩
  refine ⟨U, Subgroup.isOpen_mono (le_sup_right : W₀ ≤ U) hW₀_open, le_sup_left, cU,
    H2pi_eq_zero_iff.mpr (mem_B2_iff'.mpr ⟨bU_fun, hbU_cont, fun u₁ u₂ ↦ by
      obtain ⟨h₁, w₁, hw₁⟩ := hU_mem u₁; obtain ⟨h₂, w₂, hw₂⟩ := hU_mem u₂
      obtain ⟨w₁₂, h12⟩ := hmul_W₀ hw₁ hw₂
      change u₁ • bU_fun u₂ - bU_fun (u₁ * u₂) + bU_fun u₁ = n • cU_fun (u₁, u₂)
      rw [hcU_eval hw₁ hw₂, hbU_eval hw₂, hbU_eval h12, hbU_eval hw₁,
        hW_smul hw₁ (Or.inr ⟨h₂, trivial, rfl⟩)]; exact hcb h₁ h₂⟩),
    (explicitMap2_mk U (UnitsCoeff F₀) H (UnitsCoeff F₀)
      (ContinuousMonoidHom.subgroupInclusion le_sup_left) (AddMonoidHom.id _)
      continuous_id (fun _ _ ↦ rfl) cU).trans (hc ▸ congrArg
        (QuotientAddGroup.mk : Z2 H (UnitsCoeff F₀) → H2 H (UnitsCoeff F₀)) (Subtype.ext (funext
          fun ⟨h₁, h₂⟩ ↦ (cocyclesMap2_apply U (UnitsCoeff F₀) H (UnitsCoeff F₀)
            (ContinuousMonoidHom.subgroupInclusion le_sup_left) (AddMonoidHom.id _)
            continuous_id (fun _ _ ↦ rfl) cU h₁ h₂).trans
            (hcU_eval (u₁ := ⟨h₁.1, (le_sup_left : H ≤ U) h₁.2⟩)
              (u₂ := ⟨h₂.1, (le_sup_left : H ≤ U) h₂.2⟩) (w₁ := 1) (w₂ := 1)
              (mul_one _).symm (mul_one _).symm))))⟩

private theorem explicitMap2_three_eq_two {G₀ G₁ G₂ G₃ G₁' M₀ M₁ M₂ M₃ M₁' : Type*}
    [Monoid G₀] [TopologicalSpace G₀] [ContinuousMul G₀] [Monoid G₁] [TopologicalSpace G₁]
    [ContinuousMul G₁] [Monoid G₂] [TopologicalSpace G₂] [ContinuousMul G₂] [Monoid G₃]
    [TopologicalSpace G₃] [ContinuousMul G₃] [Monoid G₁'] [TopologicalSpace G₁'] [ContinuousMul G₁']
    [AddCommGroup M₀] [TopologicalSpace M₀] [IsTopologicalAddGroup M₀] [DistribMulAction G₀ M₀]
    [ContinuousSMul G₀ M₀] [AddCommGroup M₁] [TopologicalSpace M₁] [IsTopologicalAddGroup M₁]
    [DistribMulAction G₁ M₁] [ContinuousSMul G₁ M₁] [AddCommGroup M₂] [TopologicalSpace M₂]
    [IsTopologicalAddGroup M₂] [DistribMulAction G₂ M₂] [ContinuousSMul G₂ M₂] [AddCommGroup M₃]
    [TopologicalSpace M₃] [IsTopologicalAddGroup M₃] [DistribMulAction G₃ M₃] [ContinuousSMul G₃ M₃]
    [AddCommGroup M₁'] [TopologicalSpace M₁'] [IsTopologicalAddGroup M₁'] [DistribMulAction G₁' M₁']
    [ContinuousSMul G₁' M₁'] (f₁ : G₁ →ₜ* G₀) (q₁ : M₀ →+ M₁) (hq₁ : Continuous q₁)
    (hfq₁ : ∀ g m, q₁ (f₁ g • m) = g • q₁ m) (f₂ : G₂ →ₜ* G₁) (q₂ : M₁ →+ M₂) (hq₂ : Continuous q₂)
    (hfq₂ : ∀ g m, q₂ (f₂ g • m) = g • q₂ m) (f₃ : G₃ →ₜ* G₂) (q₃ : M₂ →+ M₃) (hq₃ : Continuous q₃)
    (hfq₃ : ∀ g m, q₃ (f₃ g • m) = g • q₃ m) (f₁' : G₁' →ₜ* G₀) (q₁' : M₀ →+ M₁')
    (hq₁' : Continuous q₁') (hfq₁' : ∀ g m, q₁' (f₁' g • m) = g • q₁' m) (f₂' : G₃ →ₜ* G₁')
    (q₂' : M₁' →+ M₃) (hq₂' : Continuous q₂') (hfq₂' : ∀ g m, q₂' (f₂' g • m) = g • q₂' m)
    (hf : ∀ g, f₁ (f₂ (f₃ g)) = f₁' (f₂' g)) (hq : ∀ m, q₃ (q₂ (q₁ m)) = q₂' (q₁' m))
    (z : H2 G₀ M₀) :
    explicitMap2 G₂ M₂ G₃ M₃ f₃ q₃ hq₃ hfq₃ (explicitMap2 G₁ M₁ G₂ M₂ f₂ q₂ hq₂ hfq₂
      (explicitMap2 G₀ M₀ G₁ M₁ f₁ q₁ hq₁ hfq₁ z)) =
    explicitMap2 G₁' M₁' G₃ M₃ f₂' q₂' hq₂' hfq₂'
      (explicitMap2 G₀ M₀ G₁' M₁' f₁' q₁' hq₁' hfq₁' z) := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [explicitMap2_mk, explicitMap2_mk, explicitMap2_mk, explicitMap2_mk, explicitMap2_mk]
  refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_))
  rw [cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply,
    cocyclesMap2_apply, hf g₁, hf g₂, hq]

private theorem explicitMap2_cancel {G₁ G₂ M₁ M₂ : Type*}
    [Monoid G₁] [TopologicalSpace G₁] [ContinuousMul G₁] [Monoid G₂] [TopologicalSpace G₂]
    [ContinuousMul G₂] [AddCommGroup M₁] [TopologicalSpace M₁] [IsTopologicalAddGroup M₁]
    [DistribMulAction G₁ M₁] [ContinuousSMul G₁ M₁] [AddCommGroup M₂] [TopologicalSpace M₂]
    [IsTopologicalAddGroup M₂] [DistribMulAction G₂ M₂] [ContinuousSMul G₂ M₂]
    (f : G₂ →ₜ* G₁) (q : M₁ →+ M₂) (hq : Continuous q) (hfq : ∀ g m, q (f g • m) = g • q m)
    (f' : G₁ →ₜ* G₂) (q' : M₂ →+ M₁) (hq' : Continuous q') (hfq' : ∀ g m, q' (f' g • m) = g • q' m)
    (hf : ∀ g, f' (f g) = g) (hq_inv : ∀ m, q (q' m) = m) (z : H2 G₂ M₂) :
    explicitMap2 G₁ M₁ G₂ M₂ f q hq hfq (explicitMap2 G₂ M₂ G₁ M₁ f' q' hq' hfq' z) = z := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective z; rw [explicitMap2_mk, explicitMap2_mk]
  refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_))
  rw [cocyclesMap2_apply, cocyclesMap2_apply, hf g₁, hf g₂, hq_inv]

private theorem brBaseChange_eq_of_h2_lift {F₀ K E : Type} [Field F₀]
    [Field K] [Field E] [Algebra F₀ K] [Algebra F₀ E] [Algebra K E]
    (iK : K →ₐ[F₀] SeparableClosure F₀) (iE : E →ₐ[F₀] SeparableClosure F₀)
    (hi : ∀ a : K, iE (algebraMap K E a) = iK a)
    {U : Subgroup (AbsoluteGaloisGroup F₀)} (hHU : iE.fieldRange.fixingSubgroup ≤ U)
    (hUK : iK.fieldRange.fixingSubgroup ≤ U) (zU : H2 U (UnitsCoeff F₀))
    (y : ClassFieldTheory.Br E)
    (hres : explicitMap2 U (UnitsCoeff F₀) ↥iE.fieldRange.fixingSubgroup (UnitsCoeff F₀)
      (ContinuousMonoidHom.subgroupInclusion hHU) (AddMonoidHom.id _) continuous_id (fun _ _ ↦ rfl)
      zU = explicitMap2 (AbsoluteGaloisGroup E) (UnitsCoeff E) ↥iE.fieldRange.fixingSubgroup
        (UnitsCoeff F₀) ((absoluteGaloisGroupEquivFixingSubgroup F₀ E iE).symm :
          ↥iE.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup E)
        (unitsCoeffMapSymm F₀ E iE) continuous_of_discreteTopology
        (unitsCoeffMapSymm_smul F₀ E iE) ((ClassFieldTheory.unitsRepH2Equiv E).symm y)) :
    ClassFieldTheory.brBaseChange K E (ClassFieldTheory.unitsRepH2Equiv K (explicitMap2
      ↥iK.fieldRange.fixingSubgroup (UnitsCoeff F₀) (AbsoluteGaloisGroup K) (UnitsCoeff K)
      (absoluteGaloisGroupEquivFixingSubgroup F₀ K iK :
        AbsoluteGaloisGroup K →ₜ* ↥iK.fieldRange.fixingSubgroup) (unitsCoeffMap F₀ K iK)
      continuous_of_discreteTopology (unitsCoeffMap_smul F₀ K iK)
      (explicitMap2 U (UnitsCoeff F₀) ↥iK.fieldRange.fixingSubgroup (UnitsCoeff F₀)
        (ContinuousMonoidHom.subgroupInclusion hUK) (AddMonoidHom.id _) continuous_id
        (fun _ _ ↦ rfl) zU))) = y := by
  let eK := separableClosureRingEquiv F₀ K iK; let eE := separableClosureRingEquiv F₀ E iE
  let ψ : SeparableClosure K →ₐ[K] SeparableClosure E :=
    AlgEquiv.ofRingEquiv (f := eK.trans eE.symm) fun a ↦
      (congrArg eE.symm ((separableClosureRingEquiv_algebraMap F₀ K iK a).trans (hi a).symm)).trans
        (separableClosureRingEquiv_symm_apply_eq_algebraMap F₀ E iE (algebraMap K E a))
  have hψ_eq (x : SeparableClosure K) : eE (ψ x) = eK x := eE.apply_symm_apply (eK x)
  have hψ_gal (g : AbsoluteGaloisGroup E) (z : SeparableClosure F₀) :
      (absoluteGaloisGroupEquivFixingSubgroup F₀ K iK (absoluteGaloisGroupMap ψ g) :
        AbsoluteGaloisGroup F₀) z =
        (absoluteGaloisGroupEquivFixingSubgroup F₀ E iE g : AbsoluteGaloisGroup F₀) z := by
    rw [absoluteGaloisGroupEquivFixingSubgroup_apply, absoluteGaloisGroupEquivFixingSubgroup_apply]
    have hcomm := congrArg eE (absoluteGaloisGroupMap_commutes ψ g (eK.symm z))
    have hψ_symm : ψ (eK.symm z) = eE.symm z :=
      eE.injective ((hψ_eq _).trans ((eK.apply_symm_apply z).trans (eE.apply_symm_apply z).symm))
    rw [hψ_eq, hψ_symm] at hcomm; exact hcomm
  have hψ_unit (z : UnitsCoeff F₀) :
      ClassFieldTheory.unitsCoeffBaseChange ψ (unitsCoeffMap F₀ K iK z) =
        unitsCoeffMap F₀ E iE z := by
    refine Additive.toMul.injective (Units.ext (eE.injective ?_))
    rw [ClassFieldTheory.toMul_unitsCoeffBaseChange, Units.coe_map, MonoidHom.coe_ofClass, hψ_eq,
      toMul_unitsCoeffMap, toMul_unitsCoeffMap, Units.coe_map, Units.coe_map]
    exact (eK.apply_symm_apply _).trans (eE.apply_symm_apply _).symm
  rw [ClassFieldTheory.brBaseChange_apply K E ψ, AddEquiv.symm_apply_apply]
  let gK : AbsoluteGaloisGroup K →ₜ* ↥iK.fieldRange.fixingSubgroup :=
    absoluteGaloisGroupEquivFixingSubgroup F₀ K iK
  let gE : AbsoluteGaloisGroup E →ₜ* ↥iE.fieldRange.fixingSubgroup :=
    absoluteGaloisGroupEquivFixingSubgroup F₀ E iE
  have hcomm := explicitMap2_three_eq_two (ContinuousMonoidHom.subgroupInclusion hUK)
    (AddMonoidHom.id _) continuous_id (fun _ _ ↦ rfl) gK (unitsCoeffMap F₀ K iK)
    continuous_of_discreteTopology (unitsCoeffMap_smul F₀ K iK) (absoluteGaloisGroupMap ψ)
    (ClassFieldTheory.unitsCoeffBaseChange ψ) continuous_of_discreteTopology
    (ClassFieldTheory.unitsCoeffBaseChange_smul ψ) (ContinuousMonoidHom.subgroupInclusion hHU)
    (AddMonoidHom.id _) continuous_id (fun _ _ ↦ rfl) gE (unitsCoeffMap F₀ E iE)
    continuous_of_discreteTopology (unitsCoeffMap_smul F₀ E iE)
    (fun g ↦ Subtype.ext (AlgEquiv.ext (hψ_gal g))) hψ_unit zU
  have hback := explicitMap2_cancel gE (unitsCoeffMap F₀ E iE) continuous_of_discreteTopology
    (unitsCoeffMap_smul F₀ E iE) ((absoluteGaloisGroupEquivFixingSubgroup F₀ E iE).symm :
      ↥iE.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup E) (unitsCoeffMapSymm F₀ E iE)
    continuous_of_discreteTopology (unitsCoeffMapSymm_smul F₀ E iE)
    (fun g ↦ ContinuousMulEquiv.symm_apply_apply _ g) (unitsCoeffMap_unitsCoeffMapSymm F₀ E iE)
    ((ClassFieldTheory.unitsRepH2Equiv E).symm y)
  exact (congrArg (ClassFieldTheory.unitsRepH2Equiv E)
    (hcomm.trans ((congrArg _ hres).trans hback))).trans (AddEquiv.apply_symm_apply _ y)

private theorem exists_openSubgroup_br_h2_lift {F₀ E : Type} [Field F₀] [NumberField F₀]
    [Field E] [Algebra F₀ E] (iE : E →ₐ[F₀] SeparableClosure F₀)
    (hH_closed : IsClosed (iE.fieldRange.fixingSubgroup : Set (AbsoluteGaloisGroup F₀)))
    (n : ℕ) (y : ClassFieldTheory.Br E) (hy : n • y = 0) :
    let H := iE.fieldRange.fixingSubgroup
    ∃ (U : Subgroup (AbsoluteGaloisGroup F₀)) (_ : IsOpen (U : Set (AbsoluteGaloisGroup F₀)))
      (hHU : H ≤ U) (zU : H2 U (UnitsCoeff F₀)), n • zU = 0 ∧
      explicitMap2 U (UnitsCoeff F₀) H (UnitsCoeff F₀) (ContinuousMonoidHom.subgroupInclusion hHU)
        (AddMonoidHom.id _) continuous_id (fun _ _ ↦ rfl) zU =
      explicitMap2 (AbsoluteGaloisGroup E) (UnitsCoeff E) H (UnitsCoeff F₀)
        ((absoluteGaloisGroupEquivFixingSubgroup F₀ E iE).symm : H →ₜ* AbsoluteGaloisGroup E)
        (unitsCoeffMapSymm F₀ E iE) continuous_of_discreteTopology
        (unitsCoeffMapSymm_smul F₀ E iE) ((ClassFieldTheory.unitsRepH2Equiv E).symm y) := by
  let H := iE.fieldRange.fixingSubgroup
  let φ2 := explicitMap2 (AbsoluteGaloisGroup E) (UnitsCoeff E) H (UnitsCoeff F₀)
    ((absoluteGaloisGroupEquivFixingSubgroup F₀ E iE).symm : H →ₜ* AbsoluteGaloisGroup E)
    (unitsCoeffMapSymm F₀ E iE) continuous_of_discreteTopology (unitsCoeffMapSymm_smul F₀ E iE)
  exact exists_openSubgroup_torsion_h2_lift H hH_closed n
    (φ2 ((ClassFieldTheory.unitsRepH2Equiv E).symm y))
    (explicitMap2_nsmul_eq_zero _ _ _ _
      (addEquiv_nsmul_eq_zero (ClassFieldTheory.unitsRepH2Equiv E).symm hy))

private theorem exists_normal_layer_br_lift {F₀ : Type} [Field F₀] [NumberField F₀]
    (S₀ : Set (HeightOneSpectrum (𝓞 F₀))) (n : ℕ)
    (y : ClassFieldTheory.Br ↥(maximalUnramifiedSep F₀ S₀)) (hy : n • y = 0) :
    ∃ (K₁ : IntermediateField F₀ (SeparableClosure F₀)) (_ : K₁ ∈ unramifiedSepSet F₀ S₀)
      (hK₁E₀ : K₁ ≤ maximalUnramifiedSep F₀ S₀) (β : ClassFieldTheory.Br K₁),
      n • β = 0 ∧ brBaseChangeOfLe hK₁E₀ β = y := by
  let E₀ := maximalUnramifiedSep F₀ S₀; have hfr : E₀.val.fieldRange = E₀ := by ext z; simp
  obtain ⟨U, hU_open, hHU, zU, hzU_tors, hres_zU⟩ := exists_openSubgroup_br_h2_lift E₀.val
    (by rw [hfr]; exact isClosed_fixing_maximalSep F₀ S₀) n y hy
  let K := IntermediateField.fixedField U
  have hKfix : K.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, Subgroup.isClosed_of_isOpen U hU_open⟩
  have hKE₀ : K ≤ E₀ := fun a ha ↦ by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E₀]
    exact fun g ↦ ha ⟨g.1, hHU (by rw [hfr]; exact g.2)⟩
  have : FiniteDimensional F₀ K :=
    (InfiniteGalois.isOpen_iff_finite K).mp (by rw [hKfix]; exact hU_open)
  let K₁ := IntermediateField.normalClosure F₀ K (SeparableClosure F₀)
  have : FiniteDimensional F₀ K₁ := _root_.normalClosure.is_finiteDimensional F₀ K _
  have : Normal F₀ K₁ := _root_.normalClosure.normal F₀ K _
  have : IsGalois F₀ K₁ := IsGalois.normalClosure F₀ K _
  have : Normal F₀ E₀ := by
    rw [show E₀ = ⨆ L : { L : IntermediateField F₀ (SeparableClosure F₀) //
        L ∈ unramifiedSepSet F₀ S₀ }, L.1 from sSup_eq_iSup' _]
    have _hNorm (L : { L // L ∈ unramifiedSepSet F₀ S₀ }) : Normal F₀ L.1 := L.2.2.1.to_normal
    exact IntermediateField.normal_iSup F₀ (SeparableClosure F₀) _
  have hK₁E₀ : K₁ ≤ E₀ := (IntermediateField.normalClosure_mono K E₀ hKE₀).trans_eq
    (IntermediateField.normalClosure_of_normal E₀)
  have hUK₁ : K₁.val.fieldRange.fixingSubgroup ≤ U :=
    hKfix ▸ fun g hg x ↦ hg ⟨x.1, ⟨⟨x.1, IntermediateField.le_normalClosure K x.2⟩, rfl⟩⟩
  let φUK₁ := explicitMap2 U (UnitsCoeff F₀) ↥K₁.val.fieldRange.fixingSubgroup (UnitsCoeff F₀)
    (ContinuousMonoidHom.subgroupInclusion hUK₁) (AddMonoidHom.id _) continuous_id (fun _ _ ↦ rfl)
  let φK₁ := explicitMap2 ↥K₁.val.fieldRange.fixingSubgroup (UnitsCoeff F₀)
    (AbsoluteGaloisGroup K₁) (UnitsCoeff K₁)
    (absoluteGaloisGroupEquivFixingSubgroup F₀ K₁ K₁.val :
      AbsoluteGaloisGroup K₁ →ₜ* ↥K₁.val.fieldRange.fixingSubgroup)
    (unitsCoeffMap F₀ K₁ K₁.val) continuous_of_discreteTopology (unitsCoeffMap_smul F₀ K₁ K₁.val)
  let _ : Algebra K₁ ↥E₀ := (IntermediateField.inclusion hK₁E₀).toRingHom.toAlgebra
  have : IsScalarTower F₀ K₁ ↥E₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact ⟨K₁, mem_unramifiedSepSet_of_le K₁ hK₁E₀, hK₁E₀,
    ClassFieldTheory.unitsRepH2Equiv K₁ (φK₁ (φUK₁ zU)),
    addEquiv_nsmul_eq_zero (ClassFieldTheory.unitsRepH2Equiv K₁)
      (explicitMap2_nsmul_eq_zero _ _ _ _ (explicitMap2_nsmul_eq_zero _ _ _ _ hzU_tors)),
    (brBaseChangeOfLe_eq_brBaseChange hK₁E₀ rfl _).trans
      (brBaseChange_eq_of_h2_lift K₁.val E₀.val (fun _ ↦ rfl) hHU hUK₁ zU y hres_zU)⟩

private theorem br_torsion_eq_zero_maximalUnramifiedSep_zero {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (F₀ : Type) [Field F₀] [NumberField F₀] (S₀ : Set (HeightOneSpectrum (𝓞 F₀)))
    (hS₀ℓ : primesAboveSet F₀ ℓ ⊆ S₀) (m : ℕ)
    (y : ClassFieldTheory.Br ↥(maximalUnramifiedSep F₀ S₀)) (hy : (ℓ ^ m) • y = 0) : y = 0 := by
  obtain ⟨K₁, hK₁_mem, hK₁E₀, β, hβ_tors, hβ_eq⟩ := exists_normal_layer_br_lift S₀ (ℓ ^ m) y hy
  have : NumberField K₁ := instNumberFieldUnramifiedSepLayer ⟨K₁, hK₁_mem⟩
  obtain ⟨E', hE'_mem, ζ, hζ⟩ := exists_mem_unramifiedSepSet_isPrimitiveRoot F₀
    (fun v hv hmem ↦ hv (hS₀ℓ (mem_primesAboveSet_iff.mpr hmem)))
    (finsetCyclotomicThreshold K₁ (ClassFieldTheory.brauerSupport K₁ β) ℓ m)
  let L := K₁ ⊔ E'
  have hL_mem : L ∈ unramifiedSepSet F₀ S₀ := sup_mem_unramifiedSepSet hK₁_mem hE'_mem
  have : NumberField L := instNumberFieldUnramifiedSepLayer ⟨L, hL_mem⟩
  let _ : Algebra K₁ L := (IntermediateField.inclusion (le_sup_left : K₁ ≤ L)).toRingHom.toAlgebra
  have hβL : brBaseChangeOfLe (le_sup_left : K₁ ≤ L) β = 0 := by
    rw [brBaseChangeOfLe_eq_brBaseChange (le_sup_left : K₁ ≤ L) rfl]
    exact brBaseChange_eq_zero_of_dvd_local_finrank K₁ L (hℓ.out.odd_of_ne_two hℓ2 |>.pow)
      ⟨hβ_tors, fun v hv ↦ ClassFieldTheory.finiteInvAt_eq_zero_of_notMem_brauerSupport K₁ hv⟩
      fun v hv w _ ↦ pow_dvd_local_finrank_of_isPrimitiveRoot hℓ2 le_rfl (hζ.map_of_injective
        (IntermediateField.inclusion (le_sup_right : E' ≤ L)).injective) hv w
  have hLE₀ : L ≤ maximalUnramifiedSep F₀ S₀ :=
    (maximalUnramifiedSep_def F₀ S₀).symm ▸ le_sSup hL_mem
  exact hβ_eq.symm.trans
    (by rw [← brBaseChangeOfLe_comp (le_sup_left : K₁ ≤ L) hLE₀, hβL, map_zero])

/-- Every `ℓ^m`-torsion Brauer class over `maximalUnramifiedSep F S` vanishes for odd prime `ℓ`
and any (possibly infinite) set `S` containing all places above `ℓ`. -/
theorem br_torsion_eq_zero_maximalUnramifiedSep {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) (m : ℕ)
    (x : ClassFieldTheory.Br ↥(maximalUnramifiedSep F S)) (hx : (ℓ ^ m) • x = 0) : x = 0 := by
  obtain ⟨F₀, _, _, eF, eBar, S₀, hS₀ℓ, _, heBar, hS₀, _⟩ :=
    exists_shrink_unramifiedOutsideEquiv (ℓ := ℓ) F S hSℓ
  have heBar_symm : ∀ c : F, eBar.symm (algebraMap F (AlgebraicClosure F) c) =
      algebraMap F₀ (AlgebraicClosure F₀) (eF.symm c) := fun c ↦
    eBar.injective (by rw [eBar.apply_symm_apply, heBar, eF.apply_symm_apply])
  have hS_fwd : ∀ v : HeightOneSpectrum (𝓞 F), v ∈ S ↔ comapPlaceOfRingEquiv eF v ∈ S₀ :=
    fun v ↦ (congrArg (· ∈ S) (HeightOneSpectrum.ext (Ideal.ext fun r ↦ by
      change (RingOfIntegers.mapRingEquiv eF) ((RingOfIntegers.mapRingEquiv eF.symm) r) ∈
          v.asIdeal ↔ r ∈ v.asIdeal
      rw [show (RingOfIntegers.mapRingEquiv eF) ((RingOfIntegers.mapRingEquiv eF.symm) r) = r from
        Subtype.ext (eF.apply_symm_apply r.1)]))).to_iff.symm.trans
      (hS₀ (comapPlaceOfRingEquiv eF v)).symm
  let eOut : ↥(unramifiedOutsideMaximalField F₀ S₀) ≃+* ↥(unramifiedOutsideMaximalField F S) :=
    { toFun := fun z ↦ ⟨eBar z.1, mem_unramifiedOutside_ringEquiv eF eBar heBar hS_fwd z.2⟩
      invFun := fun y ↦ ⟨eBar.symm y.1, mem_unramifiedOutside_ringEquiv eF.symm eBar.symm
        heBar_symm hS₀ y.2⟩, left_inv := fun z ↦ Subtype.ext (eBar.symm_apply_apply z.1)
      right_inv := fun y ↦ Subtype.ext (eBar.apply_symm_apply y.1)
      map_mul' := fun _ _ ↦ Subtype.ext (eBar.map_mul _ _)
      map_add' := fun _ _ ↦ Subtype.ext (eBar.map_add _ _) }
  let eE := (maximalUnramifiedSepEquivUnramifiedOutside F₀ S₀).toRingEquiv.trans
    (eOut.trans (maximalUnramifiedSepEquivUnramifiedOutside F S).symm.toRingEquiv)
  apply (ClassFieldTheory.brCongr eE).symm.injective; rw [map_zero]
  exact br_torsion_eq_zero_maximalUnramifiedSep_zero hℓ2 F₀ S₀ hS₀ℓ m _
    (by rw [← map_nsmul, hx, map_zero])

private theorem subsingleton_continuousCohomology_2_kummer_of_br {K : Type u} [Field K] [CharZero K]
    (n : ℕ) (hn0 : n ≠ 0) (hbr : ∀ x : ClassFieldTheory.Br K, n • x = 0 → x = 0) :
    Subsingleton (continuousCohomology 2
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (KummerCoeff K n))) := by
  have : R1Space (AbsoluteGaloisGroup K) := @T2Space.r1Space _ _ krullTopology_t2
  have : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup K) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  have : LocallyCompactSpace (AbsoluteGaloisGroup K) :=
    WeaklyLocallyCompactSpace.locallyCompactSpace
  exact ((explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup K) (KummerCoeff K n)
    ).symm.trans (ClassFieldTheory.muNRepH2Equiv n K)).toEquiv.subsingleton_congr.mpr
    ⟨fun a b ↦ ClassFieldTheory.h2MuToBr_injective n K
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn0))
      ((hbr _ (ClassFieldTheory.nsmul_h2MuToBr _ _ a)).trans
        (hbr _ (ClassFieldTheory.nsmul_h2MuToBr _ _ b)).symm)⟩

/-- For any number field `F`, odd prime `ℓ`, set `S` containing all places above `ℓ`, `m ≥ 0`,
and every degree `q ≥ 2`, `H^q_ét(Spec (maximalUnramifiedSep F S), μ_{ℓ^m}) = 0`. -/
theorem subsingleton_H_generic_mu_of_two_le {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) (m q : ℕ) (hq : 2 ≤ q) :
    Subsingleton (Sheaf.H (muEtaleSheaf (specScheme ↥(maximalUnramifiedSep F S)) (ℓ ^ m)) q) := by
  let E := maximalUnramifiedSep F S; let n := ℓ ^ m; let pE := fieldPoint ↥E
  have : CharZero ↥E := (RingHom.charZero_iff (algebraMap F ↥E).injective).mp inferInstance
  have : NeZero n := ⟨pow_ne_zero m hℓ.out.ne_zero⟩
  have hn_unit : IsUnit (n : ↥E) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero m hℓ.out.ne_zero))
  let fib := pE.sheafFiber (A := AddCommGrpCat.{u}); let ev := gmFieldStalkEval ↥E
  let μSh := muEtaleSheaf (specScheme ↥E) n; let gmSh := gmEtaleSheaf (specScheme ↥E)
  let ιμ := etaleMuToGm (specScheme ↥E) n; let powH := etalePowHom (specScheme ↥E) n
  have : Mono ιμ := mono_etaleMuToGm _ _
  have hfib_ker : IsLimit (KernelFork.ofι (fib.map ιμ) (by
      rw [← fib.map_comp, etaleMuToGm_comp_etalePowHom, fib.map_zero])) :=
    (KernelFork.isLimitMapConeEquiv _ _)
      (isLimitOfPreserves fib (isLimitEtaleMuKernelFork (specScheme ↥E) n))
  obtain ⟨hgm_bij, hgm_smul⟩ := bijective_and_smul_gmFieldStalkEval ↥E
  let toUnit (x : FieldEtaleStalk ↥E μSh) : (SeparableClosure ↥E)ˣ :=
    (ev.hom ((fib.map ιμ).hom x) : Additive (SeparableClosure ↥E)ˣ).toMul
  have hfib_pow (y : FieldEtaleStalk ↥E gmSh) : (fib.map powH).hom y = n • y := by
    obtain ⟨U, u, s, rfl⟩ := pE.toPresheafFiber_jointly_surjective (P := gmSh.obj) y
    exact (ConcreteCategory.congr_hom (pE.toPresheafFiber_naturality powH.hom U u) s).trans
      ((congrArg (pE.toPresheafFiber U u gmSh.obj).hom (etalePowHom_app_apply _ n U s)).trans
        (map_nsmul _ n _))
  have hμ_mem (x : FieldEtaleStalk ↥E μSh) : toUnit x ∈ rootsOfUnity n (SeparableClosure ↥E) := by
    rw [mem_rootsOfUnity]
    exact congrArg Additive.toMul ((map_nsmul ev.hom n _).symm.trans ((congrArg ev.hom
      ((hfib_pow _).symm.trans (ConcreteCategory.congr_hom (by
        rw [← fib.map_comp, etaleMuToGm_comp_etalePowHom, fib.map_zero] :
        fib.map ιμ ≫ fib.map powH = 0) x))).trans (map_zero _)))
  let fμ : FieldEtaleStalk ↥E μSh →+ KummerCoeff ↥E n :=
    { toFun := fun x ↦ Additive.ofMul ⟨toUnit x, hμ_mem x⟩
      map_zero' := Additive.toMul.injective (Subtype.ext (congrArg Additive.toMul
        ((congrArg _ (map_zero (fib.map ιμ).hom)).trans (map_zero ev.hom))))
      map_add' := fun a b ↦ Additive.toMul.injective (Subtype.ext (congrArg Additive.toMul
        ((congrArg _ (map_add (fib.map ιμ).hom a b)).trans (map_add _ _ _)))) }
  have hfμ_inj : Function.Injective fμ := fun _ _ hxy ↦
    ((AddCommGrpCat.mono_iff_injective (fib.map ιμ)).mp (mono_of_isLimit_fork hfib_ker))
      (hgm_bij.1 (Additive.toMul.injective (congrArg
        (fun z : KummerCoeff ↥E n ↦ (z.toMul : (SeparableClosure ↥E)ˣ)) hxy)))
  have hfμ_surj : Function.Surjective fμ := fun u ↦ by
    obtain ⟨g, hg⟩ := hgm_bij.2 (Additive.ofMul (u.toMul : (SeparableClosure ↥E)ˣ))
    have hpow0 : (fib.map powH).hom g = 0 := hgm_bij.1 ((congrArg ev.hom (hfib_pow g)).trans
      ((map_nsmul _ _ _).trans ((congrArg (n • ·) hg).trans
        ((Additive.toMul.injective ((mem_rootsOfUnity _ _).mp u.toMul.2)).trans
          (map_zero ev.hom).symm))))
    let lift := KernelFork.IsLimit.lift' hfib_ker (AddCommGrpCat.ofHom
      ({ toFun := fun k ↦ k.down • g, map_zero' := by simp
         map_add' := fun _ _ ↦ by simp [add_zsmul] } : ULift.{u} ℤ →+ _))
      (AddCommGrpCat.hom_ext (AddMonoidHom.ext fun k ↦ by
        change (fib.map powH).hom (k.down • g) = 0; rw [map_zsmul, hpow0, smul_zero]))
    refine ⟨lift.1.hom ⟨1⟩, Additive.toMul.injective (Subtype.ext ?_)⟩
    change (ev.hom ((fib.map ιμ).hom (lift.1.hom ⟨1⟩))).toMul = u.toMul.1
    rw [show (fib.map ιμ).hom (lift.1.hom ⟨1⟩) = g from
      (ConcreteCategory.congr_hom lift.2 ⟨1⟩).trans (one_zsmul g), hg]; rfl
  let eμ := AddEquiv.ofBijective fμ ⟨hfμ_inj, hfμ_surj⟩
  have heμ_smul (σ : AbsoluteGaloisGroup ↥E) (x : FieldEtaleStalk ↥E μSh) :
      eμ (σ • x) = σ • eμ x := by
    have h1 : (fib.map ιμ).hom ((fieldStalkAut ↥E σ μSh).hom x) =
        (fieldStalkAut ↥E σ gmSh).hom ((fib.map ιμ).hom x) := by
      obtain ⟨U, u, s, rfl⟩ := pE.toPresheafFiber_jointly_surjective (P := μSh.obj) x
      rw [fieldStalkAut_toPresheafFiber]
      exact (ConcreteCategory.congr_hom
        (pE.toPresheafFiber_naturality ιμ.hom U (fieldFiberSmul ↥E U σ u)) s).trans
        ((fieldStalkAut_toPresheafFiber ↥E σ gmSh U u _).symm.trans
          (congrArg (fieldStalkAut ↥E σ gmSh).hom
            (ConcreteCategory.congr_hom (pE.toPresheafFiber_naturality ιμ.hom U u) s).symm))
    exact Additive.toMul.injective (Subtype.ext (congrArg Additive.toMul
      ((congrArg ev.hom h1).trans (hgm_smul σ ((fib.map ιμ).hom x)))))
  let eRep : fieldStalkTopRep ↥E μSh ≅
      ofDiscreteModule ℤ (AbsoluteGaloisGroup ↥E) (KummerCoeff ↥E n) :=
    { hom := TopRep.ofHom ⟨⟨eμ.toIntLinearEquiv.toLinearMap, continuous_of_discreteTopology⟩,
        fun σ ↦ ContinuousLinearMap.ext (heμ_smul σ)⟩
      inv := TopRep.ofHom ⟨⟨eμ.symm.toIntLinearEquiv.toLinearMap, continuous_of_discreteTopology⟩,
        fun σ ↦ ContinuousLinearMap.ext fun y ↦ eμ.injective ((eμ.apply_symm_apply (σ • y)).trans
          ((congrArg (σ • ·) (eμ.apply_symm_apply y)).symm.trans (heμ_smul σ _).symm))⟩
      hom_inv_id := TopRep.hom_ext
        (ContIntertwiningMap.ext (ContinuousLinearMap.ext eμ.symm_apply_apply))
      inv_hom_id := TopRep.hom_ext
        (ContIntertwiningMap.ext (ContinuousLinearMap.ext eμ.apply_symm_apply)) }
  refine ((fieldEtaleCohomologyAddEquiv ↥E μSh q).trans ((continuousCohomologyFunctor ℤ
    (AbsoluteGaloisGroup ↥E) q).mapIso eRep |>.toContinuousLinearEquiv.toAddEquiv)
    ).toEquiv.subsingleton_congr.mpr ?_
  by_cases hq2 : q = 2
  · subst hq2
    exact subsingleton_continuousCohomology_2_kummer_of_br n (pow_ne_zero m hℓ.out.ne_zero)
      (br_torsion_eq_zero_maximalUnramifiedSep hℓ2 F S hSℓ m)
  · have hcard := natCard_kummerCoeff hn_unit
    have : Finite (KummerCoeff ↥E n) :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero m hℓ.out.ne_zero)
    exact (cohomologicalDimensionAt_le_iff_forall_finite hℓ.out.ne_zero 2).mp
      (cohomologicalDimensionAt_absoluteGaloisGroup_maximalUnramifiedSep_le_two hℓ2 F S)
      (KummerCoeff ↥E n) (IsAddPGroup.of_card hcard) q (lt_of_le_of_ne hq (Ne.symm hq2))
end GenericPointCohomology
end PaperLib.NumberTheory.Iwasawa.EtaleDim.UnramifiedCoverDvr
