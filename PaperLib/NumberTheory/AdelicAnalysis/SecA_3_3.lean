/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Homogeneous.QuotientMeasure
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_2.IdeleRestrictedProduct
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_3.FundamentalDomain
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_3.IdeleHaar
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_3.IdeleTopology
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_3.ModulatedHaar
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_3.PosRealHaar

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Haar measures on $C_K$ and $C_K^1$ and continuous sections of the idelic norm

This module provides the adelic Haar measure and Radon product decomposition infrastructure for the
idele group `𝕀_K = IdeleGroup (𝓞 K) K`, the norm-one idele group `𝕀_K¹`, the idele class group
`C_K = IdeleClassGroup (𝓞 K) K`, and the compact norm-one idele class group
`C_K¹ = IdeleClassGroup.normOne K` of a number field `K`.

## Main definitions

* `NumberField.IdeleClassHaar.normOneIdeleHaar`: the Haar measure `μ₁` on `𝕀_K¹` induced by any
  Haar measure `μ` on `𝕀_K` via `μ = (dt / t) ⊗ μ₁`, independent of the chosen continuous
  homomorphic section `s : ℝ≥0ˣ →ₜ* 𝕀_K`.
* `NumberField.IdeleClassHaar.ideleClassHaar` and
  `NumberField.IdeleClassHaar.ideleClassNormOneHaar`: the canonical quotient Haar measures on
  `C_K = 𝕀_K / Kˣ` and `C_K¹ = 𝕀_K¹ / Kˣ` induced via the fundamental domains
  `ideleFundamentalDomain K` and `normOneIdeleFundamentalDomain K`, together with
  `isHaarMeasure_ideleClassNormOneHaar`.
* `NumberField.IdeleClassHaar.ideleMulHaar` and
  `NumberField.IdeleClassHaar.tamagawaIdeleHaar`: the canonical multiplicative Haar measure `μ_K`
  (giving `C_K¹` covolume `2^{r₁} (2π)^{r₂} R_K h_K / w_K`) and Tamagawa Haar measure
  (giving `C_K¹` covolume `NumberField.dedekindZeta_residue K`).

## Main results

* `NumberField.IdeleClassHaar.idele_radon_product_decomposition`: for any Haar measure `μ` on `𝕀_K`
  and **any** continuous homomorphic section `s : ℝ≥0ˣ →ₜ* 𝕀_K` of the idelic norm,
  `(posRealMulHaar.prod (normOneIdeleHaar μ)).map (ideleSectionEquiv s hs) = μ`.
* `NumberField.IdeleClassHaar.ideleClass_radon_product_decomposition`: the quotient Radon product
  decomposition `(posRealMulHaar.prod (ideleClassNormOneHaar μ)).map θ̄_s = ideleClassHaar μ`
  on `C_K ≃ₜ* ℝ≥0ˣ × C_K¹`.
* `NumberField.IdeleClassHaar.measure_idele_section_Icc_mul_fundamentalDomain`: for **any**
  continuous homomorphic section `s : ℝ≥0ˣ →ₜ* 𝕀_K` of `ideleNorm` and any `T ≥ 1` in `ℝ≥0ˣ`,
  `μ ((s '' Set.Icc 1 T) * E_K¹) = ENNReal.ofReal (Real.log T) * ideleClassNormOneHaar μ Set.univ`.
* `NumberField.IdeleClassHaar.canonicalNormOneIdeleClassVolume`:
  under `ideleMulHaar K`, the covolume `μ₁ (C_K¹)` equals `2^{r₁} (2π)^{r₂} R_K h_K / w_K`.
* `NumberField.IdeleClassHaar.tamagawaNormOneIdeleClassVolume`:
  under `tamagawaIdeleHaar K`, the covolume `μ₁ (C_K¹)` equals `NumberField.dedekindZeta_residue K`.
* `NumberField.IdeleClassHaar.rationalNormOneIdeleClassVolume`:
  concrete non-vacuity evaluation on `K = ℚ`, showing
  `ideleClassNormOneHaar (ideleMulHaar ℚ) Set.univ = 1`
  and `ideleMulHaar ℚ ((s '' Set.Icc 1 T) * E_ℚ¹) = ENNReal.ofReal (Real.log T)`.
-/

public section
noncomputable section

open IsDedekindDomain MeasureTheory MeasureTheory.ModulatedHaar Measure NumberField
  NumberField.InfinitePlace NumberField.Units Set TauCeti.GlobalNumberFields
open scoped NumberField NNReal ENNReal Pointwise

namespace NumberField.IdeleClassHaar

variable {K : Type*} [Field K] [NumberField K]

/-! ### Induced norm-one Haar measure and universal Radon product decomposition on `𝕀_K` -/

/-- **Norm-one Haar measure on `𝕀_K¹`** associated to a Haar measure `μ` on `𝕀_K`: the unique
Haar measure `μ₁` on `normOneIdeleGroup K` such that pushing `(dt / t) ⊗ μ₁` forward along
`ideleSectionEquiv s hs` recovers `μ` for every continuous homomorphic section `s`. -/
def normOneIdeleHaar (μ : Measure (IdeleGroup (𝓞 K) K)) :
    Measure (normOneIdeleGroup K) :=
  inducedNormOneHaar (ideleNormHom K) (canonicalIdeleNormSection K)
    (fun t ↦ by rw [ideleNormHom_apply, ideleNorm_canonicalIdeleNormSection]) μ

/-- The defining equation of `normOneIdeleHaar`. -/
theorem normOneIdeleHaar_def (μ : Measure (IdeleGroup (𝓞 K) K)) :
    normOneIdeleHaar μ =
      inducedNormOneHaar (ideleNormHom K) (canonicalIdeleNormSection K)
        (fun t ↦ by rw [ideleNormHom_apply, ideleNorm_canonicalIdeleNormSection]) μ := by
  rw [normOneIdeleHaar]

/-- `normOneIdeleHaar μ` is a Haar measure on `normOneIdeleGroup K`. -/
instance instIsHaarMeasureNormOneIdeleHaar (μ : Measure (IdeleGroup (𝓞 K) K))
    [IsHaarMeasure μ] : IsHaarMeasure (normOneIdeleHaar μ) := by
  rw [normOneIdeleHaar_def]
  exact isHaarMeasure_inducedNormOneHaar _ _ _ μ

/-- `normOneIdeleHaar μ` does not depend on which continuous section of `ideleNorm` is used to
induce it. -/
theorem normOneIdeleHaar_eq_inducedNormOneHaar (μ : Measure (IdeleGroup (𝓞 K) K))
    [IsHaarMeasure μ] (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (hs : Function.RightInverse s ideleNorm) :
    normOneIdeleHaar μ =
      inducedNormOneHaar (ideleNormHom K) s (fun t ↦ by rw [ideleNormHom_apply, hs t]) μ := by
  rw [normOneIdeleHaar_def]
  exact inducedNormOneHaar_eq_of_sections (ideleNormHom K) (canonicalIdeleNormSection K) s
    (fun t ↦ by rw [ideleNormHom_apply, ideleNorm_canonicalIdeleNormSection])
    (fun t ↦ by rw [ideleNormHom_apply, hs t]) μ

/-- `ideleSectionEquiv s hs` agrees definitionally with `sectionProdEquiv (ideleNormHom K) s`. -/
private theorem ideleSectionEquiv_eq_sectionProdEquiv (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (hs : Function.RightInverse s ideleNorm) :
    (ideleSectionEquiv s hs : ℝ≥0ˣ × normOneIdeleGroup K → IdeleGroup (𝓞 K) K) =
      (sectionProdEquiv (ideleNormHom K) s (fun t ↦ by rw [ideleNormHom_apply, hs t]) :
        ℝ≥0ˣ × (ideleNormHom K).toMonoidHom.ker → IdeleGroup (𝓞 K) K) := by
  funext ⟨t, g⟩
  rw [ideleSectionEquiv_apply, sectionProdEquiv_apply]

/-- **Universal Radon product decomposition on `𝕀_K`**: for any Haar measure `μ` on
`IdeleGroup (𝓞 K) K` and **any** continuous homomorphic section `s : ℝ≥0ˣ →ₜ* 𝕀_K` of
`ideleNorm`, pushing `posRealMulHaar.prod (normOneIdeleHaar μ)` forward along
`ideleSectionEquiv s hs` recovers `μ`. -/
theorem idele_radon_product_decomposition (μ : Measure (IdeleGroup (𝓞 K) K))
    [IsHaarMeasure μ] (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (hs : Function.RightInverse s ideleNorm) :
    (posRealMulHaar.prod (normOneIdeleHaar μ)).map (ideleSectionEquiv s hs) = μ := by
  have hs' : Function.RightInverse s (ideleNormHom K) := fun t ↦ by rw [ideleNormHom_apply, hs t]
  have hspec := inducedNormOneHaar_spec (ideleNormHom K) s hs' μ
  have hmap_canon :
      (posRealMulHaar.prod (normOneIdeleHaar μ)).map
          (sectionProdEquiv (ideleNormHom K) s hs') = μ := by
    rw [normOneIdeleHaar_eq_inducedNormOneHaar μ s hs]
    exact hspec.2
  rw [ideleSectionEquiv_eq_sectionProdEquiv s hs]
  exact hmap_canon

/-! ### Quotient Haar measures on `C_K` and `C_K¹` -/

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
variable (K) in
/-- Canonical measurable fundamental domain for `(IdeleGroup.principalSubgroup (𝓞 K) K).op` in
`𝕀_K`, unified onto `TauCeti.GlobalNumberFields.ideleFundamentalDomain`. -/
abbrev ideleFundamentalDomain : Set (IdeleGroup (𝓞 K) K) :=
  TauCeti.GlobalNumberFields.ideleFundamentalDomain K

/-- `ideleFundamentalDomain K` is measurable in `IdeleGroup (𝓞 K) K`. -/
theorem measurableSet_ideleFundamentalDomain :
    MeasurableSet (NumberField.IdeleClassHaar.ideleFundamentalDomain K) :=
  TauCeti.GlobalNumberFields.measurableSet_ideleFundamentalDomain K

/-- `ideleFundamentalDomain K` is a fundamental domain for the diagonal `Kˣ` in `𝕀_K` with respect
to any measure `μ` on `𝕀_K`. -/
theorem isFundamentalDomain_ideleFundamentalDomain (μ : Measure (IdeleGroup (𝓞 K) K)) :
    IsFundamentalDomain (IdeleGroup.principalSubgroup (𝓞 K) K).op
      (NumberField.IdeleClassHaar.ideleFundamentalDomain K) μ :=
  TauCeti.GlobalNumberFields.isFundamentalDomain_ideleFundamentalDomain K μ

/-- **Quotient Haar measure on `C_K = 𝕀_K / Kˣ`** induced by a Haar measure `μ` on `𝕀_K`. -/
def ideleClassHaar (μ : Measure (IdeleGroup (𝓞 K) K)) :
    Measure (IdeleClassGroup (𝓞 K) K) :=
  QuotientGroup.quotientMeasure (IdeleGroup.principalSubgroup (𝓞 K) K) μ
    (NumberField.IdeleClassHaar.ideleFundamentalDomain K)

/-- **Quotient Haar measure on `C_K¹ = 𝕀_K¹ / Kˣ`** induced by a Haar measure `μ` on `𝕀_K`
(pushing `normOneIdeleHaar μ` forward via `normOneIdeleQuotientEquiv K`). -/
def ideleClassNormOneHaar (μ : Measure (IdeleGroup (𝓞 K) K)) :
    Measure (IdeleClassGroup.normOne K) :=
  (QuotientGroup.quotientMeasure (principalNormOneSubgroup K) (normOneIdeleHaar μ)
      (normOneIdeleFundamentalDomain K)).map
    (normOneIdeleQuotientEquiv K)

/-- `ideleClassHaar μ` satisfies `QuotientMeasureEqMeasurePreimage μ (ideleClassHaar μ)`. -/
theorem quotientMeasureEqMeasurePreimage_ideleClassHaar (μ : Measure (IdeleGroup (𝓞 K) K))
    [IsHaarMeasure μ] :
    QuotientMeasureEqMeasurePreimage μ (ideleClassHaar μ) :=
  (isFundamentalDomain_ideleFundamentalDomain μ).quotientMeasureEqMeasurePreimage
    (QuotientGroup.quotientMeasure_def _ _ _)

/-- The intermediate quotient measure on `𝕀_K¹ / Kˣ` satisfies
`QuotientMeasureEqMeasurePreimage` relative to `normOneIdeleHaar μ`. -/
theorem quotientMeasureEqMeasurePreimage_normOneQuotient (μ : Measure (IdeleGroup (𝓞 K) K))
    [IsHaarMeasure μ] :
    QuotientMeasureEqMeasurePreimage (normOneIdeleHaar μ)
      (QuotientGroup.quotientMeasure (principalNormOneSubgroup K) (normOneIdeleHaar μ)
        (normOneIdeleFundamentalDomain K)) :=
  (isFundamentalDomain_normOneIdeleFundamentalDomain
    (normOneIdeleHaar μ)).quotientMeasureEqMeasurePreimage
      (QuotientGroup.quotientMeasure_def _ _ _)

/-- The total mass of `ideleClassNormOneHaar μ` equals the `normOneIdeleHaar μ`-measure of the
fundamental domain `normOneIdeleFundamentalDomain K`. -/
theorem ideleClassNormOneHaar_univ (μ : Measure (IdeleGroup (𝓞 K) K)) :
    ideleClassNormOneHaar μ Set.univ =
      normOneIdeleHaar μ (normOneIdeleFundamentalDomain K) := by
  have hm : Measurable (normOneIdeleQuotientEquiv K :
      normOneIdeleGroup K ⧸ principalNormOneSubgroup K → IdeleClassGroup.normOne K) :=
    (normOneIdeleQuotientEquiv K).continuous.measurable
  rw [ideleClassNormOneHaar, Measure.map_apply hm MeasurableSet.univ,
    Set.preimage_univ, QuotientGroup.quotientMeasure_univ]

/-- `ideleClassNormOneHaar μ` is a finite Haar measure on the compact group
`IdeleClassGroup.normOne K`. -/
theorem isHaarMeasure_ideleClassNormOneHaar (μ : Measure (IdeleGroup (𝓞 K) K))
    [IsHaarMeasure μ] :
    IsHaarMeasure (ideleClassNormOneHaar μ) := by
  let μq : Measure (normOneIdeleGroup K ⧸ principalNormOneSubgroup K) :=
    QuotientGroup.quotientMeasure (principalNormOneSubgroup K) (normOneIdeleHaar μ)
      (normOneIdeleFundamentalDomain K)
  have _ : QuotientMeasureEqMeasurePreimage (normOneIdeleHaar μ) μq :=
    quotientMeasureEqMeasurePreimage_normOneQuotient μ
  have _ : HasFundamentalDomain (principalNormOneSubgroup K).op (normOneIdeleGroup K)
      (normOneIdeleHaar μ) :=
    (isFundamentalDomain_normOneIdeleFundamentalDomain (normOneIdeleHaar μ)).hasFundamentalDomain _
  have _ : CompactSpace (normOneIdeleGroup K ⧸ principalNormOneSubgroup K) :=
    (normOneIdeleQuotientEquiv K).symm.toHomeomorph.compactSpace
  have hfin_q : μq Set.univ < ⊤ := by
    have _ : IsHaarMeasure (ideleMulHaar K) := instIsHaarMeasureIdeleMulHaar K
    let c : ℝ≥0 := haarScalarFactor μ (ideleMulHaar K)
    have hμ_eq : μ = (c : ℝ≥0∞) • ideleMulHaar K := isMulLeftInvariant_eq_smul μ (ideleMulHaar K)
    have hnorm1_eq : normOneIdeleHaar μ = (c : ℝ≥0∞) • normOneIdeleHaar (ideleMulHaar K) := by
      ext A hA
      have hs : Function.RightInverse (canonicalIdeleNormSection K) (ideleNormHom K) :=
        fun t ↦ by rw [ideleNormHom_apply, ideleNorm_canonicalIdeleNormSection]
      have hL := inducedNormOneHaar_apply (ideleNormHom K) (canonicalIdeleNormSection K) hs μ hA
      have hR := inducedNormOneHaar_apply (ideleNormHom K) (canonicalIdeleNormSection K) hs
        (ideleMulHaar K) hA
      rw [normOneIdeleHaar_def]
      change (inducedNormOneHaar (ideleNormHom K) (canonicalIdeleNormSection K) hs μ) A =
        ((c : ℝ≥0∞) • inducedNormOneHaar (ideleNormHom K) (canonicalIdeleNormSection K) hs
          (ideleMulHaar K)) A
      rw [hL, _root_.smul_apply, smul_eq_mul, hR, hμ_eq, _root_.smul_apply, smul_eq_mul]
    have hq_univ : μq Set.univ = normOneIdeleHaar μ (normOneIdeleFundamentalDomain K) :=
      QuotientGroup.quotientMeasure_univ _ _ _
    have hmul_univ :
        normOneIdeleHaar (ideleMulHaar K) (normOneIdeleFundamentalDomain K) < ⊤ := by
      rw [normOneIdeleHaar_def]
      change inducedNormOneHaar (ideleNormHom K) (canonicalIdeleNormSection K)
          (fun t ↦ by rw [ideleNormHom_apply, ideleNorm_canonicalIdeleNormSection])
          (ideleMulHaar K) (normOneIdeleFundamentalDomain K) < ⊤
      rw [inducedNormOneHaar_ideleMulHaar_fundamentalDomain]
      exact ENNReal.ofReal_lt_top
    rw [hq_univ, hnorm1_eq, _root_.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hmul_univ
  have _ : IsFiniteMeasure μq := ⟨hfin_q⟩
  have _ : IsHaarMeasure (normOneIdeleHaar μ) := instIsHaarMeasureNormOneIdeleHaar μ
  have _ : IsHaarMeasure μq :=
    MeasureTheory.QuotientMeasureEqMeasurePreimage.haarMeasure_quotient (normOneIdeleHaar μ)
  exact (normOneIdeleQuotientEquiv K).isHaarMeasure_map μq

/-! ### Quotient Radon product decomposition and shell measure formula -/

/-- Pushing `posRealMulHaar ⊗ ideleClassNormOneHaar μ` forward along
`ideleClassSectionEquiv (ideleClassSectionOfIdele s)` recovers `ideleClassHaar μ` for **every**
continuous homomorphic section `s : ℝ≥0ˣ →ₜ* 𝕀_K` of `ideleNorm`. -/
theorem ideleClass_radon_product_decomposition (μ : Measure (IdeleGroup (𝓞 K) K))
    [IsHaarMeasure μ] (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (hs : Function.RightInverse s ideleNorm) :
    (posRealMulHaar.prod (ideleClassNormOneHaar μ)).map
        (ideleClassSectionEquiv (ideleClassSectionOfIdele s)
          (ideleClassNorm_ideleClassSectionOfIdele hs)) = ideleClassHaar μ := by
  have hΓ : IdeleGroup.principalSubgroup (𝓞 K) K ≤ (ideleNormHom K).toMonoidHom.ker := by
    intro x hx
    rw [MonoidHom.mem_ker]
    change ideleNorm x = 1
    exact principalSubgroup_le_ker_ideleNorm hx
  have hs' : Function.RightInverse s (ideleNormHom K) := fun t ↦ by rw [ideleNormHom_apply, hs t]
  have hprod : (posRealMulHaar.prod (normOneIdeleHaar μ)).map
      (sectionProdEquiv (ideleNormHom K) s hs') = μ := by
    rw [← ideleSectionEquiv_eq_sectionProdEquiv s hs]
    exact idele_radon_product_decomposition μ s hs
  have _ : IsHaarMeasure (normOneIdeleHaar μ) := instIsHaarMeasureNormOneIdeleHaar μ
  have _ : SigmaFinite (normOneIdeleHaar μ) := inferInstance
  have _ : QuotientMeasureEqMeasurePreimage μ (ideleClassHaar μ) :=
    quotientMeasureEqMeasurePreimage_ideleClassHaar μ
  let μq := QuotientGroup.quotientMeasure (principalNormOneSubgroup K) (normOneIdeleHaar μ)
    (normOneIdeleFundamentalDomain K)
  have _ : QuotientMeasureEqMeasurePreimage (normOneIdeleHaar μ) μq :=
    quotientMeasureEqMeasurePreimage_normOneQuotient μ
  have hq := quotient_radon_product_eq (ideleNormHom K) (IdeleGroup.principalSubgroup (𝓞 K) K)
    hΓ s hs' hprod (ideleClassHaar μ) μq measurableSet_normOneIdeleFundamentalDomain
    (isFundamentalDomain_normOneIdeleFundamentalDomain (normOneIdeleHaar μ))
  have hcomp_eq :
      (ideleClassSectionEquiv (ideleClassSectionOfIdele s)
          (ideleClassNorm_ideleClassSectionOfIdele hs) :
        ℝ≥0ˣ × IdeleClassGroup.normOne K → IdeleClassGroup (𝓞 K) K) ∘
        Prod.map id (normOneIdeleQuotientEquiv K) =
      (sectionProdEquiv
          (quotientNormHom (ideleNormHom K) (IdeleGroup.principalSubgroup (𝓞 K) K) hΓ)
          (quotientSection (IdeleGroup.principalSubgroup (𝓞 K) K) s)
          (quotientNormHom_quotientSection (ideleNormHom K)
            (IdeleGroup.principalSubgroup (𝓞 K) K) hΓ hs') :
        ℝ≥0ˣ × (quotientNormHom (ideleNormHom K) (IdeleGroup.principalSubgroup (𝓞 K) K)
          hΓ).toMonoidHom.ker → IdeleClassGroup (𝓞 K) K) ∘
        Prod.map id
          (quotientKerEquiv (ideleNormHom K) (IdeleGroup.principalSubgroup (𝓞 K) K) hΓ) := by
    ext ⟨t, q⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    simp only [Function.comp_apply, Prod.map_apply, id_eq, ideleClassSectionEquiv_apply,
      ideleClassSectionOfIdele_apply, coe_normOneIdeleQuotientEquiv_mk, sectionProdEquiv_apply,
      quotientSection_apply, coe_quotientKerEquiv_mk]
  have _ : HasFundamentalDomain (principalNormOneSubgroup K).op (normOneIdeleGroup K)
      (normOneIdeleHaar μ) :=
    (isFundamentalDomain_normOneIdeleFundamentalDomain
      (normOneIdeleHaar μ)).hasFundamentalDomain _
  have _ : SigmaFinite μq :=
    (quotientMeasureEqMeasurePreimage_normOneQuotient μ).sigmaFiniteQuotient μq
  have hm_n1 : Measurable (normOneIdeleQuotientEquiv K :
      normOneIdeleGroup K ⧸ principalNormOneSubgroup K → IdeleClassGroup.normOne K) :=
    (normOneIdeleQuotientEquiv K).continuous.measurable
  have hm_k : Measurable (quotientKerEquiv (ideleNormHom K)
      (IdeleGroup.principalSubgroup (𝓞 K) K) hΓ :
      normOneIdeleGroup K ⧸ principalNormOneSubgroup K →
        (quotientNormHom (ideleNormHom K) (IdeleGroup.principalSubgroup (𝓞 K) K)
          hΓ).toMonoidHom.ker) :=
    (quotientKerEquiv (ideleNormHom K) (IdeleGroup.principalSubgroup (𝓞 K) K)
      hΓ).continuous.measurable
  have hm_θ1 : Measurable (ideleClassSectionEquiv (ideleClassSectionOfIdele s)
      (ideleClassNorm_ideleClassSectionOfIdele hs) :
      ℝ≥0ˣ × IdeleClassGroup.normOne K → IdeleClassGroup (𝓞 K) K) :=
    (ideleClassSectionEquiv (ideleClassSectionOfIdele s)
      (ideleClassNorm_ideleClassSectionOfIdele hs)).continuous.measurable
  have hm_θ2 : Measurable (sectionProdEquiv
      (quotientNormHom (ideleNormHom K) (IdeleGroup.principalSubgroup (𝓞 K) K) hΓ)
      (quotientSection (IdeleGroup.principalSubgroup (𝓞 K) K) s)
      (quotientNormHom_quotientSection (ideleNormHom K)
        (IdeleGroup.principalSubgroup (𝓞 K) K) hΓ hs') :
      ℝ≥0ˣ × (quotientNormHom (ideleNormHom K) (IdeleGroup.principalSubgroup (𝓞 K) K)
        hΓ).toMonoidHom.ker → IdeleClassGroup (𝓞 K) K) :=
    (sectionProdEquiv
      (quotientNormHom (ideleNormHom K) (IdeleGroup.principalSubgroup (𝓞 K) K) hΓ)
      (quotientSection (IdeleGroup.principalSubgroup (𝓞 K) K) s)
      (quotientNormHom_quotientSection (ideleNormHom K)
        (IdeleGroup.principalSubgroup (𝓞 K) K) hΓ hs')).continuous.measurable
  have hmap1 : posRealMulHaar.prod (μq.map (normOneIdeleQuotientEquiv K)) =
      (posRealMulHaar.prod μq).map
        (Prod.map id (normOneIdeleQuotientEquiv K :
          normOneIdeleGroup K ⧸ principalNormOneSubgroup K → IdeleClassGroup.normOne K)) := by
    rw [← Measure.map_prod_map posRealMulHaar μq measurable_id hm_n1, Measure.map_id]
  have hmap2 : posRealMulHaar.prod (μq.map (quotientKerEquiv (ideleNormHom K)
      (IdeleGroup.principalSubgroup (𝓞 K) K) hΓ)) =
      (posRealMulHaar.prod μq).map
        (Prod.map id (quotientKerEquiv (ideleNormHom K)
          (IdeleGroup.principalSubgroup (𝓞 K) K) hΓ :
          normOneIdeleGroup K ⧸ principalNormOneSubgroup K →
            (quotientNormHom (ideleNormHom K) (IdeleGroup.principalSubgroup (𝓞 K) K)
              hΓ).toMonoidHom.ker)) := by
    rw [← Measure.map_prod_map posRealMulHaar μq measurable_id hm_k, Measure.map_id]
  change (posRealMulHaar.prod (μq.map (normOneIdeleQuotientEquiv K))).map
      (ideleClassSectionEquiv (ideleClassSectionOfIdele s)
        (ideleClassNorm_ideleClassSectionOfIdele hs)) = ideleClassHaar μ
  rw [hmap1, Measure.map_map hm_θ1 (measurable_id.prodMap hm_n1), hcomp_eq,
    ← Measure.map_map hm_θ2 (measurable_id.prodMap hm_k), ← hmap2]
  exact hq

/-- **Universal shell measure formula for any Haar measure `μ` on `𝕀_K` and any continuous
homomorphic section `s : ℝ≥0ˣ →ₜ* 𝕀_K`**:
`μ (s([1, T]) · E_K¹) = ENNReal.ofReal (Real.log T) * ideleClassNormOneHaar μ Set.univ`. -/
theorem measure_idele_section_Icc_mul_fundamentalDomain (μ : Measure (IdeleGroup (𝓞 K) K))
    [IsHaarMeasure μ] (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (hs : Function.RightInverse s ideleNorm) (T : ℝ≥0ˣ) :
    μ ((s '' Set.Icc 1 T) *
        ((Subtype.val : normOneIdeleGroup K → IdeleGroup (𝓞 K) K) ''
          normOneIdeleFundamentalDomain K)) =
      ENNReal.ofReal (Real.log ((T : ℝ≥0) : ℝ)) * ideleClassNormOneHaar μ Set.univ := by
  have hs' : Function.RightInverse s (ideleNormHom K) := fun t ↦ by rw [ideleNormHom_apply, hs t]
  have hprod : (posRealMulHaar.prod (normOneIdeleHaar μ)).map
      (sectionProdEquiv (ideleNormHom K) s hs') = μ := by
    rw [← ideleSectionEquiv_eq_sectionProdEquiv s hs]
    exact idele_radon_product_decomposition μ s hs
  have _ : IsHaarMeasure (normOneIdeleHaar μ) := instIsHaarMeasureNormOneIdeleHaar μ
  have _ : SigmaFinite (normOneIdeleHaar μ) := inferInstance
  have _ : QuotientMeasureEqMeasurePreimage (normOneIdeleHaar μ)
      (QuotientGroup.quotientMeasure (principalNormOneSubgroup K) (normOneIdeleHaar μ)
        (normOneIdeleFundamentalDomain K)) :=
    quotientMeasureEqMeasurePreimage_normOneQuotient μ
  have hm := measure_section_Icc_mul_fundamentalDomain (ideleNormHom K)
    (IdeleGroup.principalSubgroup (𝓞 K) K) s hs' hprod
    (QuotientGroup.quotientMeasure (principalNormOneSubgroup K) (normOneIdeleHaar μ)
      (normOneIdeleFundamentalDomain K))
    measurableSet_normOneIdeleFundamentalDomain
    (isFundamentalDomain_normOneIdeleFundamentalDomain (normOneIdeleHaar μ)) T
  have hval_eq :
      ((s '' Set.Icc 1 T) *
          ((Subtype.val : normOneIdeleGroup K → IdeleGroup (𝓞 K) K) ''
            normOneIdeleFundamentalDomain K)) =
        ((s '' Set.Icc 1 T) *
          ((Subtype.val : (ideleNormHom K).toMonoidHom.ker → IdeleGroup (𝓞 K) K) ''
            (normOneIdeleFundamentalDomain K : Set (ideleNormHom K).toMonoidHom.ker))) := rfl
  have hm_n1 : Measurable (normOneIdeleQuotientEquiv K :
      normOneIdeleGroup K ⧸ principalNormOneSubgroup K → IdeleClassGroup.normOne K) :=
    (normOneIdeleQuotientEquiv K).continuous.measurable
  rw [hval_eq, hm, ideleClassNormOneHaar, Measure.map_apply hm_n1 MeasurableSet.univ,
    Set.preimage_univ]

/-! ### Canonical Haar measure, Tamagawa covolume, and `ℚ` witness -/

/-- **Covolume of `C_K¹` under the canonical multiplicative Haar measure `ideleMulHaar K`**:
`ideleClassNormOneHaar (ideleMulHaar K) Set.univ = 2^{r₁} (2π)^{r₂} R_K h_K / w_K`. -/
theorem canonicalNormOneIdeleClassVolume :
    ideleClassNormOneHaar (ideleMulHaar K) Set.univ =
      ENNReal.ofReal
        ((2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * regulator K *
          (classNumber K : ℝ) / (torsionOrder K : ℝ)) := by
  rw [ideleClassNormOneHaar_univ, normOneIdeleHaar_def]
  exact inducedNormOneHaar_ideleMulHaar_fundamentalDomain K

/-- **Tate shell formula for `ideleMulHaar K` and any continuous homomorphic section `s`**:
`ideleMulHaar K (s([1, T]) · E_K¹) = log T * (2^{r₁} (2π)^{r₂} R_K h_K / w_K)`. -/
theorem ideleMulHaar_section_Icc_mul_fundamentalDomain (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (hs : Function.RightInverse s ideleNorm) (T : ℝ≥0ˣ) :
    ideleMulHaar K ((s '' Set.Icc 1 T) *
        ((Subtype.val : normOneIdeleGroup K → IdeleGroup (𝓞 K) K) ''
          normOneIdeleFundamentalDomain K)) =
      ENNReal.ofReal (Real.log ((T : ℝ≥0) : ℝ)) *
        ENNReal.ofReal
          ((2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * regulator K *
            (classNumber K : ℝ) / (torsionOrder K : ℝ)) := by
  rw [measure_idele_section_Icc_mul_fundamentalDomain (ideleMulHaar K) s hs T,
    canonicalNormOneIdeleClassVolume]

/-- **Covolume of `C_K¹` under the Tamagawa Haar measure `tamagawaIdeleHaar K`**:
`ideleClassNormOneHaar (tamagawaIdeleHaar K) Set.univ =`
`ENNReal.ofReal (NumberField.dedekindZeta_residue K)`. -/
theorem tamagawaNormOneIdeleClassVolume :
    ideleClassNormOneHaar (tamagawaIdeleHaar K) Set.univ =
      ENNReal.ofReal (NumberField.dedekindZeta_residue K) := by
  rw [ideleClassNormOneHaar_univ, normOneIdeleHaar_def]
  exact inducedNormOneHaar_tamagawaIdeleHaar_fundamentalDomain K

/-- **Exact shell measure under `tamagawaIdeleHaar K` and any continuous section `s`**:
`tamagawaIdeleHaar K (s([1, T]) · E_K¹) = log T * dedekindZeta_residue K`. -/
theorem tamagawaIdeleHaar_section_Icc_mul_fundamentalDomain (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K)
    (hs : Function.RightInverse s ideleNorm) (T : ℝ≥0ˣ) :
    tamagawaIdeleHaar K ((s '' Set.Icc 1 T) *
        ((Subtype.val : normOneIdeleGroup K → IdeleGroup (𝓞 K) K) ''
          normOneIdeleFundamentalDomain K)) =
      ENNReal.ofReal (Real.log ((T : ℝ≥0) : ℝ)) *
        ENNReal.ofReal (NumberField.dedekindZeta_residue K) := by
  rw [measure_idele_section_Icc_mul_fundamentalDomain (tamagawaIdeleHaar K) s hs T,
    tamagawaNormOneIdeleClassVolume]

/-- **Concrete evaluation on `ℚ`**: under `ideleMulHaar ℚ`, `C_ℚ¹` has total volume `1`
(since `r₁ = 1`, `r₂ = 0`, `R_ℚ = 1`, `h_ℚ = 1`, `w_ℚ = 2`). -/
theorem rationalNormOneIdeleClassVolume :
    ideleClassNormOneHaar (ideleMulHaar ℚ) Set.univ = 1 := by
  rw [canonicalNormOneIdeleClassVolume]
  have hr2 : nrComplexPlaces ℚ = 0 :=
    nrComplexPlaces_eq_zero_of_finrank_eq_one (K := ℚ) (Module.finrank_self ℚ)
  have hr1 : nrRealPlaces ℚ = 1 := by
    have h := card_add_two_mul_card_eq_rank ℚ
    rw [hr2, mul_zero, add_zero, Module.finrank_self] at h
    exact h
  have hreg : regulator ℚ = 1 := regulator_rat_eq_one
  have hcl : classNumber ℚ = 1 := by
    rw [classNumber_eq_one_iff]
    exact Rat.RingOfIntegers.isPrincipalIdealRing
  have htor : torsionOrder ℚ = 2 :=
    TauCeti.NumberField.Units.torsionOrder_eq_two_of_isReal (w := Rat.infinitePlace)
      Rat.isReal_infinitePlace
  rw [hr1, hr2, hreg, hcl, htor]
  norm_num

/-- **Exact shell measure on `ℚ`**: for any continuous homomorphic section `s : ℝ≥0ˣ →ₜ* 𝕀_ℚ`
of the rational idelic norm and any `T : ℝ≥0ˣ`,
`ideleMulHaar ℚ (s([1, T]) · E_ℚ¹) = ENNReal.ofReal (Real.log T)`. -/
theorem rationalIdeleMulHaar_section_Icc_mul_fundamentalDomain
    (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 ℚ) ℚ) (hs : Function.RightInverse s ideleNorm) (T : ℝ≥0ˣ) :
    ideleMulHaar ℚ ((s '' Set.Icc 1 T) *
        ((Subtype.val : normOneIdeleGroup ℚ → IdeleGroup (𝓞 ℚ) ℚ) ''
          normOneIdeleFundamentalDomain ℚ)) =
      ENNReal.ofReal (Real.log ((T : ℝ≥0) : ℝ)) := by
  rw [measure_idele_section_Icc_mul_fundamentalDomain (ideleMulHaar ℚ) s hs T,
    rationalNormOneIdeleClassVolume, mul_one]

/-- **Concrete shell witness on `ℚ`**: evaluating the canonical section on `[1, e]` yields unit
measure `1` in `𝕀_ℚ`. -/
theorem rationalIdeleMulHaar_canonicalSection_Icc_one_expOne :
    ideleMulHaar ℚ ((canonicalIdeleNormSection ℚ '' Set.Icc 1 expOneUnits) *
        ((Subtype.val : normOneIdeleGroup ℚ → IdeleGroup (𝓞 ℚ) ℚ) ''
          normOneIdeleFundamentalDomain ℚ)) = 1 := by
  rw [rationalIdeleMulHaar_section_Icc_mul_fundamentalDomain (canonicalIdeleNormSection ℚ)
    ideleNorm_canonicalIdeleNormSection expOneUnits, coe_expOneUnits, Real.log_exp,
    ENNReal.ofReal_one]

end NumberField.IdeleClassHaar
