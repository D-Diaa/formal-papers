module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_4.DiscriminantFactor
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_4.SAdeleGroup
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_4.WeilQuotient
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_4.ArchimedeanTamagawa
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_4.FiniteTamagawa
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_4.ArchimedeanFourier
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_4.SAdeleFourier

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Section A.3.4: `S`-Local Tamagawa Measures

This module formalizes Section A.3.4 (`S`-local Tamagawa measures) for a number field `F` and a
finite set `S` of finite places of `F` (so the total place set `S_∞ ∪ S` contains all Archimedean
places):

- **Definition A.3.4.1(1)** (`AdelicAnalysis.sAddTamagawa`): the `S`-local additive Tamagawa
  measure `ν_S = ⨂_{v ∈ S ∪ ∞} ν_v = ν_∞ ⊗ ν_{S_f}` on `𝔸_{F,S}`.
- **Definition A.3.4.1(2)** (`AdelicAnalysis.sMulTamagawa`): the `S`-local multiplicative Tamagawa
  measure `μ_S = ⨂_{v ∈ S ∪ ∞} μ_v` on `GL₁(𝔸_{F,S}) = 𝔸_{F,S}ˣ`.
- **Definition A.3.4.1(3)** (`AdelicAnalysis.sIdeleNormOneTamagawa`,
  `AdelicAnalysis.sIdeleClassTamagawa`, `AdelicAnalysis.sIdeleClassNormOneTamagawa`): the canonical
  Haar measures `μ_{S,1}` on `GL₁(𝔸_{F,S})¹`, `μ̄_S` on `C_{F,S} = GL₁(𝔸_{F,S}) / O_{F,S}ˣ`, and
  `μ̄_{S,1}` on `C_{F,S}¹ = GL₁(𝔸_{F,S})¹ / O_{F,S}ˣ` determined by Weil's quotient construction,
  with section-independence (`sIdeleNormOneTamagawa_eq_of_section`), intrinsic characterization via
  `GL₁(𝔸_{F,S}) / GL₁(𝔸_{F,S})¹ ≃ₜ* ℝ>0` (`sIdeleNormOneTamagawa_unique_of_quotient`),
  commutation with the norm splitting `C_{F,S} ≃ₜ* C_{F,S}¹ × ℝ>0`
  (`map_sIdeleClassNormOneProdEquiv_sIdeleClassTamagawa`), and finiteness/positivity of the
  compact quotient volume `0 < μ̄_{S,1}(C_{F,S}¹) < ∞` (`sIdeleClassNormOneTamagawa_univ_pos`,
  `sIdeleClassNormOneTamagawa_univ_lt_top`).
- **Remark A.3.4.2**:
  1. Self-duality of `ν_S` with respect to the standard unitary additive character `ψ_S`
     (`sFourierTransform_inversion`, `sFourierTransform_plancherel`).
  2. Explicit local non-Archimedean Fourier transform of `1_{𝒪_v}`
     (`finiteFourierTransform_indicator_integer`), agreement with `1_{𝒪_v}` iff `v` is unramified
     over `ℚ` (`finiteFourierTransform_indicator_integer_eq_self_iff_unramified`), and cofinite
     agreement (`eventually_finiteFourierTransform_indicator_integer_eq_self`).
  3. Quotient covolume of `𝔸_{F,S} / O_{F,S}` under `sAdeleQuotientTamagawa F S`
     (`sAdeleQuotientTamagawa_univ`), equal to `(primeToSDiscr F S)^{1/2}`, and equal to `1` if and
     only if `S` contains all finite places of `F` that ramify over `ℚ`
     (`sAdeleQuotientTamagawa_univ_eq_one_iff`).

Concrete non-vacuity and sharpness witnesses are provided over `ℚ` (`S = ∅`) and `ℚ(i)`
(`CyclotomicField 4 ℚ`, including an explicit ramified place above `2`).

## Main declarations

- `AdelicAnalysis.sMulTamagawa`, `AdelicAnalysis.isHaarMeasure_sMulTamagawa`,
  `AdelicAnalysis.sigmaFinite_sMulTamagawa`.
- `AdelicAnalysis.sIdeleNormOneTamagawa`, `AdelicAnalysis.isHaarMeasure_sIdeleNormOneTamagawa`,
  `AdelicAnalysis.sIdeleNormOneTamagawa_eq_of_section`,
  `AdelicAnalysis.sIdeleNormOneTamagawa_unique_of_quotient`.
- `AdelicAnalysis.sIdeleClassTamagawa`, `AdelicAnalysis.isHaarMeasure_sIdeleClassTamagawa`,
  `AdelicAnalysis.sIdeleClassNormOneTamagawa`,
  `AdelicAnalysis.isHaarMeasure_sIdeleClassNormOneTamagawa`,
  `AdelicAnalysis.map_sIdeleClassNormOneProdEquiv_sIdeleClassTamagawa`,
  `AdelicAnalysis.sIdeleClassNormOneTamagawa_univ_pos`,
  `AdelicAnalysis.sIdeleClassNormOneTamagawa_univ_lt_top`.
- `AdelicAnalysis.sAdeleQuotientTamagawa`, `AdelicAnalysis.isAddHaarMeasure_sAdeleQuotientTamagawa`,
  `AdelicAnalysis.sAdeleQuotientTamagawa_univ`,
  `AdelicAnalysis.sAdeleQuotientTamagawa_univ_eq_one_iff`.
- Concrete witnesses: `AdelicAnalysis.sAdeleQuotientTamagawa_rat_univ`,
  `AdelicAnalysis.sAdeleQuotientTamagawa_cyclotomic_four_empty_univ`,
  `AdelicAnalysis.exists_finset_sAdeleQuotientTamagawa_univ_eq_one`,
  `AdelicAnalysis.exists_finitePlace_fourier_indicator_ne_self`.

## Source correspondence

- Definition A.3.4.1(1)–(3) and Remark A.3.4.2(1)–(3).
-/

public section

noncomputable section

open Filter IsDedekindDomain MeasureTheory Measure NumberField NumberField.InfinitePlace
  Set Topology ValuativeRel
open scoped AdicCompletionExtension ENNReal FourierTransform NNReal NumberField Pointwise Real

namespace AdelicAnalysis

attribute [local instance] Classical.propDecidable

section MultiplicativeMeasures

variable (F : Type*) [Field F] [NumberField F]
variable (S : Finset (HeightOneSpectrum (𝓞 F)))

/-! ### Definition A.3.4.1(2): `S`-local multiplicative Tamagawa measure `μ_S` -/

private def finSMulTamagawa : Measure ((v : S) → (v.1.adicCompletion F)ˣ) :=
  Measure.pi fun v : S ↦ finiteMulTamagawa v.1

private instance isHaarMeasure_finSMulTamagawa : IsHaarMeasure (finSMulTamagawa F S) := by
  change IsHaarMeasure (Measure.pi fun v : S ↦ finiteMulTamagawa v.1)
  exact Measure.pi.isHaarMeasure _

private def infMulTamagawa : Measure ((w : InfinitePlace F) → w.Completionˣ) :=
  Measure.pi fun w : InfinitePlace F ↦ archimedeanMulTamagawa w

private instance isHaarMeasure_infMulTamagawa : IsHaarMeasure (infMulTamagawa F) := by
  change IsHaarMeasure (Measure.pi fun w : InfinitePlace F ↦ archimedeanMulTamagawa w)
  exact Measure.pi.isHaarMeasure _

/-- **Definition A.3.4.1(2):** The `S`-local multiplicative Tamagawa measure
`μ_S = ⨂_{v ∈ S ∪ ∞} μ_v` on `GL₁(𝔸_{F,S}) = SIdeleGroup F S`, obtained by transporting the
product measure `(⨂_{w ∣ ∞} μ_w) ⊗ (⨂_{v ∈ S} μ_v)` back along `sIdeleProdEquiv F S`. -/
def sMulTamagawa : Measure (SIdeleGroup F S) :=
  ((infMulTamagawa F).prod (finSMulTamagawa F S)).map (sIdeleProdEquiv F S).symm

/-- Pushforward characterization of `sMulTamagawa F S` under `sIdeleProdEquiv F S`. -/
theorem map_sIdeleProdEquiv_sMulTamagawa :
    (sMulTamagawa F S).map (sIdeleProdEquiv F S) =
      (Measure.pi fun w : InfinitePlace F ↦ archimedeanMulTamagawa w).prod
        (Measure.pi fun v : S ↦ finiteMulTamagawa v.1) := by
  rw [sMulTamagawa, Measure.map_map (f := ⇑(sIdeleProdEquiv F S).symm)
    (g := ⇑(sIdeleProdEquiv F S)) (sIdeleProdEquiv F S).continuous.measurable
    (sIdeleProdEquiv F S).symm.continuous.measurable]
  have hid : ((sIdeleProdEquiv F S : _ → _) ∘ (sIdeleProdEquiv F S).symm) = id :=
    funext fun p ↦ (sIdeleProdEquiv F S).apply_symm_apply p
  rw [hid, Measure.map_id]
  rfl

/-- `sMulTamagawa F S` is a Haar measure on `SIdeleGroup F S`. -/
instance isHaarMeasure_sMulTamagawa : IsHaarMeasure (sMulTamagawa F S) := by
  have hprod : IsHaarMeasure ((infMulTamagawa F).prod (finSMulTamagawa F S)) :=
    Measure.prod.instIsHaarMeasure _ _
  exact (sIdeleProdEquiv F S).symm.isHaarMeasure_map _

/-- `sMulTamagawa F S` is `σ`-finite. -/
instance sigmaFinite_sMulTamagawa : SigmaFinite (sMulTamagawa F S) := by
  have : SigmaCompactSpace (SAdeleRing F S) := inferInstance
  have : SigmaCompactSpace (SAdeleRing F S)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  have : SigmaCompactSpace (SIdeleGroup F S) :=
    (Units.isClosedEmbedding_embedProduct (α := SAdeleRing F S)).sigmaCompactSpace
  exact IsHaarMeasure.sigmaFinite _

/-! ### Definition A.3.4.1(3): `μ_{S,1}`, `μ̄_S`, and `μ̄_{S,1}` -/

/-- **Definition A.3.4.1(3)(1):** The canonical Haar measure `μ_{S,1}` on
`GL₁(𝔸_{F,S})¹ = sIdeleNormOne F S`, determined as per Weil's quotient theorem by
`sMulTamagawa F S` on `GL₁(𝔸_{F,S})` and `nnrealUnitsMulHaar` (`dt / t`) on `ℝ>0`. -/
def sIdeleNormOneTamagawa : Measure (sIdeleNormOne F S) :=
  splitKernelHaarMeasure (sIdeleNorm F S) (continuous_sIdeleNorm F S)
    (sIdeleNormSection F S (Classical.arbitrary (InfinitePlace F)))
    (sIdeleNormSection F S (Classical.arbitrary (InfinitePlace F))).continuous
    (sIdeleNorm_sIdeleNormSection F S (Classical.arbitrary (InfinitePlace F)))
    (sMulTamagawa F S) nnrealUnitsMulHaar

/-- Definitional formula for `sIdeleNormOneTamagawa F S`. -/
theorem sIdeleNormOneTamagawa_def :
    sIdeleNormOneTamagawa F S =
      splitKernelHaarMeasure (sIdeleNorm F S) (continuous_sIdeleNorm F S)
        (sIdeleNormSection F S (Classical.arbitrary (InfinitePlace F)))
        (sIdeleNormSection F S (Classical.arbitrary (InfinitePlace F))).continuous
        (sIdeleNorm_sIdeleNormSection F S (Classical.arbitrary (InfinitePlace F)))
        (sMulTamagawa F S) nnrealUnitsMulHaar := by
  rw [sIdeleNormOneTamagawa]

/-- `sIdeleNormOneTamagawa F S` is a Haar measure on `sIdeleNormOne F S`. -/
instance isHaarMeasure_sIdeleNormOneTamagawa :
    IsHaarMeasure (sIdeleNormOneTamagawa F S) := by
  rw [sIdeleNormOneTamagawa_def]
  exact isHaarMeasure_splitKernelHaarMeasure _ _ _ _ _ _ _

/-- `sIdeleNormOneTamagawa F S` is `σ`-finite. -/
instance sigmaFinite_sIdeleNormOneTamagawa : SigmaFinite (sIdeleNormOneTamagawa F S) := by
  have : SigmaCompactSpace (SAdeleRing F S) := inferInstance
  have : SigmaCompactSpace (SAdeleRing F S)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  have : SigmaCompactSpace (SIdeleGroup F S) :=
    (Units.isClosedEmbedding_embedProduct (α := SAdeleRing F S)).sigmaCompactSpace
  have : SigmaCompactSpace (sIdeleNormOne F S) :=
    (isClosed_sIdeleNormOne F S).isClosedEmbedding_subtypeVal.sigmaCompactSpace
  exact IsHaarMeasure.sigmaFinite _

/-- **Section independence of `μ_{S,1}`**: choosing any continuous homomorphic section `s` of
`sIdeleNorm F S` yields the exact same Haar measure `sIdeleNormOneTamagawa F S`. -/
theorem sIdeleNormOneTamagawa_eq_of_section (s : ℝ≥0ˣ →* SIdeleGroup F S)
    (hs_cont : Continuous s) (hs : Function.RightInverse s (sIdeleNorm F S)) :
    sIdeleNormOneTamagawa F S =
      splitKernelHaarMeasure (sIdeleNorm F S) (continuous_sIdeleNorm F S) s hs_cont hs
        (sMulTamagawa F S) nnrealUnitsMulHaar := by
  rw [sIdeleNormOneTamagawa_def]
  exact splitKernelHaarMeasure_eq_of_section _ _ _ _ _ s hs_cont hs _ _

/-- **Section independence at another infinite place `w`**. -/
theorem sIdeleNormOneTamagawa_eq_infinitePlace (w : InfinitePlace F) :
    sIdeleNormOneTamagawa F S =
      splitKernelHaarMeasure (sIdeleNorm F S) (continuous_sIdeleNorm F S)
        (sIdeleNormSection F S w) (sIdeleNormSection F S w).continuous
        (sIdeleNorm_sIdeleNormSection F S w) (sMulTamagawa F S) nnrealUnitsMulHaar :=
  sIdeleNormOneTamagawa_eq_of_section F S (sIdeleNormSection F S w)
    (sIdeleNormSection F S w).continuous (sIdeleNorm_sIdeleNormSection F S w)

/-- **Weil disintegration formula for `μ_S` along `μ_{S,1}`**: for any continuous section `s`
of `sIdeleNorm F S`, `∫⁻ x, f x ∂μ_S = ∫⁻ t, ∫⁻ h, f (h * s t) ∂μ_{S,1} ∂(dt / t)`. -/
theorem lintegral_sMulTamagawa_eq (s : ℝ≥0ˣ →* SIdeleGroup F S) (hs_cont : Continuous s)
    (hs : Function.RightInverse s (sIdeleNorm F S)) {f : SIdeleGroup F S → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂(sMulTamagawa F S) =
      ∫⁻ t, ∫⁻ h : sIdeleNormOne F S, f (h.1 * s t) ∂(sIdeleNormOneTamagawa F S)
        ∂nnrealUnitsMulHaar := by
  rw [sIdeleNormOneTamagawa_eq_of_section F S s hs_cont hs]
  exact lintegral_eq_lintegral_splitKernelHaarMeasure _ _ s hs_cont hs _ _ hf

/-- **Intrinsic uniqueness of `μ_{S,1}`**: `sIdeleNormOneTamagawa F S` is the unique Haar measure
on `sIdeleNormOne F S` satisfying Weil's quotient disintegration formula with respect to
`sMulTamagawa F S` and `nnrealUnitsMulHaar` pushed back along `sIdeleQuotientNormOneEquiv F S`. -/
theorem sIdeleNormOneTamagawa_unique_of_quotient {μH : Measure (sIdeleNormOne F S)}
    [IsHaarMeasure μH]
    (hweil : ∀ f : SIdeleGroup F S → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂(sMulTamagawa F S) =
        ∫⁻ q : SIdeleGroup F S ⧸ sIdeleNormOne F S,
          quotientKernelIntegral (sIdeleNorm F S) (continuous_sIdeleNorm F S) μH f q
            ∂(nnrealUnitsMulHaar.map (sIdeleQuotientNormOneEquiv F S).symm)) :
    μH = sIdeleNormOneTamagawa F S := by
  rw [sIdeleNormOneTamagawa_def]
  exact splitKernelHaarMeasure_unique_of_quotient (sIdeleNorm F S) (continuous_sIdeleNorm F S)
    (sIdeleNormSection F S (Classical.arbitrary (InfinitePlace F)))
    (sIdeleNormSection F S (Classical.arbitrary (InfinitePlace F))).continuous
    (sIdeleNorm_sIdeleNormSection F S (Classical.arbitrary (InfinitePlace F)))
    (sMulTamagawa F S) nnrealUnitsMulHaar (sIdeleQuotientNormOneEquiv F S)
    (sIdeleQuotientNormOneEquiv_mk F S) hweil

/-- **Definition A.3.4.1(3)(2):** The canonical Haar measure `μ̄_S` on the `S`-idele class group
`C_{F,S} = SIdeleClassGroup F S`, induced by `sMulTamagawa F S` and counting measure on `O_{F,S}ˣ`.
-/
def sIdeleClassTamagawa : Measure (SIdeleClassGroup F S) :=
  discreteQuotientHaarMeasure (sUnitSubgroup F S) (sMulTamagawa F S)

/-- `sIdeleClassTamagawa F S` is a Haar measure on `SIdeleClassGroup F S`. -/
instance isHaarMeasure_sIdeleClassTamagawa : IsHaarMeasure (sIdeleClassTamagawa F S) :=
  isHaarMeasure_discreteQuotientHaarMeasure _ _

/-- **Definition A.3.4.1(3)(3):** The canonical Haar measure `μ̄_{S,1}` on the norm-one `S`-idele
class group `C_{F,S}¹ = SIdeleClassGroupNormOne F S`, induced by `sIdeleNormOneTamagawa F S` and
counting measure on `O_{F,S}ˣ`. -/
def sIdeleClassNormOneTamagawa : Measure (SIdeleClassGroupNormOne F S) :=
  discreteQuotientHaarMeasure (sUnitSubgroupNormOne F S) (sIdeleNormOneTamagawa F S)

/-- `sIdeleClassNormOneTamagawa F S` is a Haar measure on `SIdeleClassGroupNormOne F S`. -/
instance isHaarMeasure_sIdeleClassNormOneTamagawa :
    IsHaarMeasure (sIdeleClassNormOneTamagawa F S) :=
  isHaarMeasure_discreteQuotientHaarMeasure _ _

private lemma sUnitSubgroup_eq_map_sUnitSubgroupNormOne :
    (sUnitSubgroupNormOne F S).map (sIdeleNormOne F S).subtype = sUnitSubgroup F S := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.coe_subtype, mem_sUnitSubgroupNormOne_iff]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy,
    fun hx ↦ ⟨⟨x, sUnitSubgroup_le_sIdeleNormOne F S hx⟩, hx, rfl⟩⟩

private lemma splitQuotientEquiv_eq_sIdeleClassNormOneProdEquiv (w : InfinitePlace F)
    (c : SIdeleClassGroup F S) :
    splitQuotientEquiv (sIdeleNorm F S) (continuous_sIdeleNorm F S)
      (sIdeleNormSection F S w) (sIdeleNormSection F S w).continuous
      (sIdeleNorm_sIdeleNormSection F S w) (sUnitSubgroupNormOne F S)
      ((QuotientGroup.quotientMulEquivOfEq
        (sUnitSubgroup_eq_map_sUnitSubgroupNormOne F S).symm) c) =
      sIdeleClassNormOneProdEquiv F S w c := by
  induction c using QuotientGroup.induction_on with
  | H x =>
    have hq : (QuotientGroup.quotientMulEquivOfEq
        (sUnitSubgroup_eq_map_sUnitSubgroupNormOne F S).symm) (x : SIdeleClassGroup F S) =
        (x : SIdeleGroup F S ⧸
          (sUnitSubgroupNormOne F S).map (sIdeleNormOne F S).subtype) := rfl
    rw [hq, splitQuotientEquiv_mk]
    apply (sIdeleClassNormOneProdEquiv F S w).symm.injective
    rw [(sIdeleClassNormOneProdEquiv F S w).symm_apply_apply]
    change (sIdeleClassNormOneProdEquiv F S w).symm
        (((splitKernelEquiv (sIdeleNorm F S) (continuous_sIdeleNorm F S)
            (sIdeleNormSection F S w) (sIdeleNormSection F S w).continuous
            (sIdeleNorm_sIdeleNormSection F S w) x).1 : SIdeleClassGroupNormOne F S),
          sIdeleNorm F S x) = (x : SIdeleClassGroup F S)
    rw [sIdeleClassNormOneProdEquiv_symm_mk]
    have hfst : ((splitKernelEquiv (sIdeleNorm F S) (continuous_sIdeleNorm F S)
        (sIdeleNormSection F S w) (sIdeleNormSection F S w).continuous
        (sIdeleNorm_sIdeleNormSection F S w) x).1 : SIdeleGroup F S) =
        x * (sIdeleNormSection F S w (sIdeleNorm F S x))⁻¹ :=
      coe_splitKernelEquiv_fst _ _ _ _ _ x
    rw [hfst, QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← sIdeleClassNormSection_apply,
      inv_mul_cancel_right]

/-- **Compatibility of `μ̄_S` with the norm splitting `C_{F,S} ≃ₜ* C_{F,S}¹ × ℝ>0`**: pushing
`sIdeleClassTamagawa F S` forward along `sIdeleClassNormOneProdEquiv F S w` produces
`(sIdeleClassNormOneTamagawa F S).prod nnrealUnitsMulHaar`. -/
theorem map_sIdeleClassNormOneProdEquiv_sIdeleClassTamagawa (w : InfinitePlace F) :
    (sIdeleClassTamagawa F S).map (sIdeleClassNormOneProdEquiv F S w) =
      (sIdeleClassNormOneTamagawa F S).prod nnrealUnitsMulHaar := by
  have hmap_base := map_splitQuotientEquiv_discreteQuotientHaarMeasure
    (sIdeleNorm F S) (continuous_sIdeleNorm F S)
    (sIdeleNormSection F S w) (sIdeleNormSection F S w).continuous
    (sIdeleNorm_sIdeleNormSection F S w) (sUnitSubgroupNormOne F S)
    (sMulTamagawa F S) nnrealUnitsMulHaar
  have hnorm1 :
      splitKernelHaarMeasure (sIdeleNorm F S) (continuous_sIdeleNorm F S)
        (sIdeleNormSection F S w) (sIdeleNormSection F S w).continuous
        (sIdeleNorm_sIdeleNormSection F S w) (sMulTamagawa F S) nnrealUnitsMulHaar =
        sIdeleNormOneTamagawa F S :=
    (sIdeleNormOneTamagawa_eq_infinitePlace F S w).symm
  let μH_w := splitKernelHaarMeasure (sIdeleNorm F S) (continuous_sIdeleNorm F S)
    (sIdeleNormSection F S w) (sIdeleNormSection F S w).continuous
    (sIdeleNorm_sIdeleNormSection F S w) (sMulTamagawa F S) nnrealUnitsMulHaar
  have hμH_w : IsHaarMeasure μH_w := isHaarMeasure_splitKernelHaarMeasure _ _ _ _ _ _ _
  have : IsHaarMeasure (discreteQuotientHaarMeasure (sUnitSubgroupNormOne F S) μH_w) :=
    isHaarMeasure_discreteQuotientHaarMeasure (sUnitSubgroupNormOne F S) μH_w
  have hcl_eq : discreteQuotientHaarMeasure (sUnitSubgroupNormOne F S) μH_w =
      sIdeleClassNormOneTamagawa F S := by
    rw [sIdeleClassNormOneTamagawa]
    apply discreteQuotientHaarMeasure_unique
    intro f hf
    rw [← hnorm1]
    exact lintegral_eq_lintegral_discreteQuotientHaarMeasure _ _ hf
  dsimp only at hmap_base
  change _ = (discreteQuotientHaarMeasure (sUnitSubgroupNormOne F S) μH_w).prod nnrealUnitsMulHaar
    at hmap_base
  rw [hcl_eq] at hmap_base
  let Γ' : Subgroup (SIdeleGroup F S) :=
    (sUnitSubgroupNormOne F S).map (sIdeleNormOne F S).subtype
  have heq_sub : Γ' = sUnitSubgroup F S := sUnitSubgroup_eq_map_sUnitSubgroupNormOne F S
  let eQ : SIdeleClassGroup F S ≃ₜ* (SIdeleGroup F S ⧸ Γ') :=
    { toMulEquiv := QuotientGroup.quotientMulEquivOfEq heq_sub.symm
      continuous_toFun := by
        rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
        exact continuous_quot_mk
      continuous_invFun := by
        rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
        exact continuous_quot_mk }
  have he :
      (sIdeleClassNormOneProdEquiv F S w :
          SIdeleClassGroup F S → SIdeleClassGroupNormOne F S × ℝ≥0ˣ) =
        (splitQuotientEquiv (sIdeleNorm F S) (continuous_sIdeleNorm F S)
          (sIdeleNormSection F S w) (sIdeleNormSection F S w).continuous
          (sIdeleNorm_sIdeleNormSection F S w) (sUnitSubgroupNormOne F S)) ∘ eQ :=
    funext fun c ↦ (splitQuotientEquiv_eq_sIdeleClassNormOneProdEquiv F S w c).symm
  have hdiscΓ' : DiscreteTopology Γ' :=
    discreteTopology_map_subtype (sIdeleNorm F S) (sUnitSubgroupNormOne F S)
  have hclosedΓ' : IsClosed (Γ' : Set (SIdeleGroup F S)) := Subgroup.isClosed_of_discreteTopology
  have hpolishG : PolishSpace (SIdeleGroup F S) := polishSpace_of_lca
  have hborelQ' : BorelSpace (SIdeleGroup F S ⧸ Γ') := QuotientGroup.borelSpace
  have hhaar_map : IsHaarMeasure ((sIdeleClassTamagawa F S).map eQ) :=
    eQ.isHaarMeasure_map (sIdeleClassTamagawa F S)
  have hmap_eQ : (sIdeleClassTamagawa F S).map eQ =
      discreteQuotientHaarMeasure Γ' (sMulTamagawa F S) := by
    apply discreteQuotientHaarMeasure_unique Γ' (sMulTamagawa F S)
    intro f hf
    have hcntΓ' : Countable Γ' :=
      TopologicalSpace.separableSpace_iff_countable.mp inferInstance
    have hq_meas : Measurable (quotientSum Γ' f) := by
      rw [QuotientGroup.measurable_from_quotient]
      have heq_fn : (quotientSum Γ' f ∘ QuotientGroup.mk) =
          fun x : SIdeleGroup F S ↦ ∑' γ : Γ', f (x * γ.1) :=
        funext fun x ↦ quotientSum_mk Γ' f x
      rw [heq_fn]
      exact Measurable.tsum (L := .unconditional Γ') fun γ : Γ' ↦ hf.comp (measurable_mul_const γ.1)
    rw [lintegral_map (f := quotientSum Γ' f) (g := (eQ : _ → _)) hq_meas
      eQ.continuous.measurable]
    rw [sIdeleClassTamagawa,
      lintegral_eq_lintegral_discreteQuotientHaarMeasure (sUnitSubgroup F S) (sMulTamagawa F S) hf]
    refine lintegral_congr fun c ↦ ?_
    induction c using QuotientGroup.induction_on with
    | H x =>
      change quotientSum (sUnitSubgroup F S) f (QuotientGroup.mk x) =
        quotientSum Γ' f (QuotientGroup.mk x)
      rw [quotientSum_mk, quotientSum_mk]
      let eSub : sUnitSubgroup F S ≃ Γ' :=
        { toFun := fun γ ↦ ⟨γ.1, heq_sub.symm ▸ γ.2⟩
          invFun := fun γ ↦ ⟨γ.1, heq_sub ▸ γ.2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
      exact (eSub.tsum_eq (fun γ : Γ' ↦ f (x * γ.1)))
  have hpolishNorm1 : PolishSpace (sIdeleNormOne F S) := polishSpace_of_lca
  have hclosedU1 : IsClosed (sUnitSubgroupNormOne F S : Set (sIdeleNormOne F S)) :=
    isClosed_sUnitSubgroupNormOne F S
  have hborelQ1 : BorelSpace (sIdeleNormOne F S ⧸ sUnitSubgroupNormOne F S) :=
    QuotientGroup.borelSpace
  have hg_cont : Continuous (splitQuotientEquiv (sIdeleNorm F S) (continuous_sIdeleNorm F S)
      (sIdeleNormSection F S w) (sIdeleNormSection F S w).continuous
      (sIdeleNorm_sIdeleNormSection F S w) (sUnitSubgroupNormOne F S) : _ → _) :=
    (splitQuotientEquiv _ _ _ _ _ _).continuous
  rw [he, ← Measure.map_map (f := (eQ : _ → _))
      (g := (splitQuotientEquiv (sIdeleNorm F S) (continuous_sIdeleNorm F S)
        (sIdeleNormSection F S w) (sIdeleNormSection F S w).continuous
        (sIdeleNorm_sIdeleNormSection F S w) (sUnitSubgroupNormOne F S) : _ → _))
      hg_cont.measurable eQ.continuous.measurable,
    hmap_eQ]
  exact hmap_base

/-- **Finiteness of the compact norm-one `S`-idele class group volume**: `μ̄_{S,1}(C_{F,S}¹) < ∞`.
-/
theorem sIdeleClassNormOneTamagawa_univ_lt_top :
    sIdeleClassNormOneTamagawa F S Set.univ < ∞ :=
  isCompact_univ.measure_lt_top

/-- **Positivity of the compact norm-one `S`-idele class group volume**:
`0 < μ̄_{S,1}(C_{F,S}¹)`. -/
theorem sIdeleClassNormOneTamagawa_univ_pos :
    0 < sIdeleClassNormOneTamagawa F S Set.univ :=
  measure_pos_of_nonempty_interior _ (by simp)

end MultiplicativeMeasures

/-! ### Remark A.3.4.2(3): Quotient Haar measure on `𝔸_{F,S} / O_{F,S}` and its covolume -/

section AdditiveQuotientVolume

variable (F : Type*) [Field F] [NumberField F]
variable (S : Finset (HeightOneSpectrum (𝓞 F)))

/-- **Remark A.3.4.2(3):** The canonical quotient additive Haar measure on `𝔸_{F,S} / O_{F,S}`,
induced by the `S`-local additive Tamagawa measure `ν_S = sAddTamagawa F S` on `𝔸_{F,S}` and
counting measure on `O_{F,S} = sIntegerAddSubgroup F S`. -/
def sAdeleQuotientTamagawa :
    Measure (SAdeleRing F S ⧸ sIntegerAddSubgroup F S) :=
  addDiscreteQuotientHaarMeasure (sIntegerAddSubgroup F S) (sAddTamagawa F S)

/-- `sAdeleQuotientTamagawa F S` is an additive Haar measure on `𝔸_{F,S} / O_{F,S}`. -/
instance isAddHaarMeasure_sAdeleQuotientTamagawa :
    IsAddHaarMeasure (sAdeleQuotientTamagawa F S) :=
  isAddHaarMeasure_addDiscreteQuotientHaarMeasure _ _

/-- **Remark A.3.4.2(3) (quotient covolume formula):** the volume of the compact Hausdorff
quotient `𝔸_{F,S} / O_{F,S}` under `sAdeleQuotientTamagawa F S` equals the square root of the
prime-to-`S` part of `|disc(F/ℚ)|`. -/
theorem sAdeleQuotientTamagawa_univ :
    sAdeleQuotientTamagawa F S Set.univ =
      ENNReal.ofReal (Real.sqrt (primeToSDiscr F S : ℝ)) := by
  classical
  let e := InfiniteAdeleRing.homeomorphMixedSpace F
  have he_symm : (e.symm : mixedEmbedding.mixedSpace F → InfiniteAdeleRing F) =
      (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm := by
    ext x
    exact InfiniteAdeleRing.homeomorphMixedSpace_symm_apply F x
  have hdom :
      sAdeleFundamentalDomain F S =
        ((e.symm '' ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis F)) ×ˢ
          (Set.univ.pi fun v : S ↦
            (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)))) := by
    rw [sAdeleFundamentalDomain_def, he_symm]
  have hfund := isAddFundamentalDomain_sAdeleFundamentalDomain F S (sAddTamagawa F S)
  rw [sAdeleQuotientTamagawa,
    addDiscreteQuotientHaarMeasure_univ_eq_of_isAddFundamentalDomain
      (sIntegerAddSubgroup F S) (sAddTamagawa F S) hfund,
    hdom, sAddTamagawa_def, Measure.prod_prod]
  have hinf :
      infAddTamagawa F (e.symm '' ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis F)) =
        ENNReal.ofReal (Real.sqrt |(NumberField.discr F : ℝ)|) := by
    have hemb : MeasurableEmbedding (e : InfiniteAdeleRing F → mixedEmbedding.mixedSpace F) :=
      e.toMeasurableEquiv.measurableEmbedding
    have himg :
        e.symm '' ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis F) =
          e ⁻¹' ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis F) := by
      ext x
      simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, e.apply_symm_apply]; exact hy,
        fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩⟩
    rw [himg, ← hemb.map_apply, map_homeomorphMixedSpace_infAddTamagawa F, _root_.smul_apply,
      smul_eq_mul, NumberField.mixedEmbedding.volume_fundamentalDomain_latticeBasis, ← mul_assoc]
    have hpow :
        (2 : ℝ≥0∞) ^ InfinitePlace.nrComplexPlaces F *
          (2 : ℝ≥0∞)⁻¹ ^ InfinitePlace.nrComplexPlaces F = 1 := by
      rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
    rw [hpow, one_mul, ENNReal.ofReal_eq_coe_nnreal (Real.sqrt_nonneg _)]
    congr 1
    apply NNReal.eq
    rw [Real.coe_sqrt, coe_nnNorm, Int.norm_eq_abs]
    rfl
  have hfin :
      finSAddTamagawa F S
          (Set.univ.pi fun v : S ↦
            (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))) =
        ∏ v ∈ S, ENNReal.ofReal (Real.sqrt ((localDiscrFactor v : ℝ)⁻¹)) := by
    rw [finSAddTamagawa_def, Measure.pi_pi]
    simp_rw [finiteAddTamagawa_adicCompletionIntegers]
    exact Finset.prod_coe_sort S fun v ↦ ENNReal.ofReal (Real.sqrt ((localDiscrFactor v : ℝ)⁻¹))
  rw [hinf, hfin]
  exact ennreal_sqrt_abs_discr_mul_prod_inv_sqrt_eq_sqrt_primeToSDiscr S

/-- **Remark A.3.4.2(3) (unit-volume ramification criterion):** `sAdeleQuotientTamagawa F S`
gives `𝔸_{F,S} / O_{F,S}` volume `1` if and only if `S` contains all finite places of `F` that
ramify over `ℚ`. -/
theorem sAdeleQuotientTamagawa_univ_eq_one_iff :
    sAdeleQuotientTamagawa F S Set.univ = 1 ↔
      ∀ v : HeightOneSpectrum (𝓞 F), 1 < v.asIdeal.ramificationIdx ℤ → v ∈ S := by
  rw [sAdeleQuotientTamagawa_univ F S, ← ENNReal.ofReal_one,
    ENNReal.ofReal_eq_ofReal_iff (Real.sqrt_nonneg _) zero_le_one]
  exact sqrt_primeToSDiscr_eq_one_iff S

end AdditiveQuotientVolume

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Over `ℚ`, `sAdeleQuotientTamagawa ℚ S` always gives `𝔸_{ℚ,S} / O_{ℚ,S}` volume `1`. -/
theorem sAdeleQuotientTamagawa_rat_univ (S : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    sAdeleQuotientTamagawa ℚ S Set.univ = 1 := by
  rw [sAdeleQuotientTamagawa_univ, primeToSDiscr_rat S, Nat.cast_one, Real.sqrt_one,
    ENNReal.ofReal_one]

/-- Over `ℚ(i) = CyclotomicField 4 ℚ` with `S = ∅`, the quotient covolume of `𝔸_{ℚ(i), ∅} / ℤ[i]`
is `√4 = 2 ≠ 1` (witnessing Remark A.3.4.2(3)'s ramification obstruction). -/
theorem sAdeleQuotientTamagawa_cyclotomic_four_empty_univ :
    sAdeleQuotientTamagawa (CyclotomicField 4 ℚ) ∅ Set.univ = 2 ∧
      sAdeleQuotientTamagawa (CyclotomicField 4 ℚ) ∅ Set.univ ≠ 1 := by
  rw [sAdeleQuotientTamagawa_univ, (primeToSDiscr_cyclotomicField_four_empty).1]
  have h2 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h2, ENNReal.ofReal_ofNat]
  exact ⟨rfl, by norm_num⟩

/-- For every number field `F`, choosing `S` to contain all ramified primes makes the quotient
covolume equal to `1`. -/
theorem exists_finset_sAdeleQuotientTamagawa_univ_eq_one (F : Type*) [Field F] [NumberField F] :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      sAdeleQuotientTamagawa F S Set.univ = 1 := by
  obtain ⟨S, hS⟩ := exists_finset_primeToSDiscr_eq_one F
  refine ⟨S, ?_⟩
  rw [sAdeleQuotientTamagawa_univ, hS, Nat.cast_one, Real.sqrt_one, ENNReal.ofReal_one]

/-- In `ℚ(i) = CyclotomicField 4 ℚ`, there is an explicit finite place `v` (lying above `2`) at
which `finiteFourierTransform v 1_{𝒪_v} ≠ 1_{𝒪_v}`, witnessing the finite exceptional locus in
Remark A.3.4.2(2). -/
theorem exists_finitePlace_fourier_indicator_ne_self :
    ∃ v : HeightOneSpectrum (𝓞 (CyclotomicField 4 ℚ)),
      finiteFourierTransform v
          ((𝒪[v.adicCompletion (CyclotomicField 4 ℚ)] :
              Set (v.adicCompletion (CyclotomicField 4 ℚ))).indicator fun _ ↦ (1 : ℂ)) ≠
        (𝒪[v.adicCompletion (CyclotomicField 4 ℚ)] :
            Set (v.adicCompletion (CyclotomicField 4 ℚ))).indicator (fun _ ↦ (1 : ℂ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclotomicExtension {2 ^ (1 + 1)} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  let p2 : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hp2_prime : p2.IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr (Int.prime_iff_natAbs_prime.mpr Nat.prime_two)
  have hp2_bot : p2 ≠ ⊥ := by
    simp [p2]
  have hp2_max : p2.IsMaximal := Ideal.IsPrime.isMaximal hp2_prime hp2_bot
  obtain ⟨P, hP_max, hP_over⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (CyclotomicField 4 ℚ)) p2
  have hP_prime : P.IsPrime := hP_max.isPrime
  have hP_bot : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp2_bot P
  let v : HeightOneSpectrum (𝓞 (CyclotomicField 4 ℚ)) := ⟨P, hP_prime, hP_bot⟩
  refine ⟨v, ?_⟩
  rw [ne_eq, finiteFourierTransform_indicator_integer_eq_self_iff,
    localDifferentExp_eq_zero_iff_ramificationIdx_eq_one]
  have hram : v.asIdeal.ramificationIdx ℤ = 2 ^ 1 * (2 - 1) :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_prime_pow 2 1 (CyclotomicField 4 ℚ) P
  simp [v, hram]

end Witnesses

end AdelicAnalysis
