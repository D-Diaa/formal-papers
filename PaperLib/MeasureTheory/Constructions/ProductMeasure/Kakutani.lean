/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Renyi.Hellinger
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Gaussian
import Mathlib.Analysis.PSeries
import TauCeti.Probability.ProductMeasure

/-!
# Hellinger Affinity and Kakutani's Dichotomy for Infinite Product Measures

This module establishes the measure-theoretic Hellinger affinity calculus and Kakutani's dichotomy
theorem for `MeasureTheory.Measure.infinitePi` over arbitrary index sets without topological or
countability restrictions, along with coordinate-omission invariance and specializations to infinite
products of univariate Gaussian distributions. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `MeasureTheory.natEquivNe`: explicit order-preserving bijection `ℕ ≃ {j : ℕ // j ≠ i}` omitting
  coordinate `i : ℕ`.

## Main results

* `InformationTheory.hellingerAffinity_eq_integral_sqrt_rnDeriv`,
  `InformationTheory.ehellingerAffinity_eq_zero_iff`,
  `InformationTheory.hellingerAffinity_eq_zero_iff`,
  `InformationTheory.hellingerAffinity_pos_iff_not_mutuallySingular`,
  `InformationTheory.ehellingerAffinity_le_one`, `InformationTheory.ehellingerAffinity_eq_one_iff`,
  `InformationTheory.hellingerAffinity_eq_one_iff`, `InformationTheory.hellingerAffinity_pos_of_ac`:
  Radon–Nikodym representation, singularity and equality rigidity, and positivity under absolute
  continuity.
* `InformationTheory.ehellingerAffinity_prod`, `InformationTheory.hellingerAffinity_prod`,
  `InformationTheory.ehellingerAffinity_map_measurableEquiv`,
  `InformationTheory.hellingerAffinity_map_measurableEquiv`,
  `InformationTheory.ehellingerAffinity_pi_of_isFiniteMeasure`,
  `InformationTheory.hellingerAffinity_pi_of_isFiniteMeasure`,
  `MeasureTheory.Measure.pi_absolutelyContinuous_pi`: invariance under measurable equivalences,
  binary and finite-product multiplicativity, and finite-product preservation of absolute
  continuity.
* `MeasureTheory.hellingerAffinity_infinitePi_le_prod`,
  `MeasureTheory.infinitePi_mutuallySingular_iff`,
  `MeasureTheory.infinitePi_mutuallySingular_of_not_summable_neg_log_hellingerAffinity`,
  `MeasureTheory.infinitePi_mutuallySingular_iff_not_summable_neg_log_hellingerAffinity`,
  `MeasureTheory.infinitePi_absolutelyContinuous_iff`,
  `MeasureTheory.infinitePi_absolutelyContinuous_iff_summable_neg_log_hellingerAffinity`,
  `MeasureTheory.infinitePi_dichotomy`: finite-margin affinity bound and Kakutani's mutual
  singularity, absolute continuity, and dichotomy theorems for `Measure.infinitePi`.
* `MeasureTheory.infinitePi_comp_equiv_mutuallySingular_iff`,
  `MeasureTheory.infinitePi_comp_equiv_absolutelyContinuous_iff`,
  `MeasureTheory.infinitePi_mutuallySingular_iff_or_omit`,
  `MeasureTheory.infinitePi_absolutelyContinuous_iff_and_omit`,
  `MeasureTheory.infinitePi_omit_mutuallySingular_iff`,
  `MeasureTheory.infinitePi_omit_mutuallySingular_iff_of_ac`,
  `MeasureTheory.infinitePi_natEquivNe_mutuallySingular_iff`: index-bijection and single-coordinate
  omission invariance.
* `InformationTheory.hellingerAffinity_gaussianReal_stdDev`,
  `InformationTheory.neg_log_hellingerAffinity_gaussianReal_stdDev`,
  `ProbabilityTheory.summable_log_gaussian_scale_iff_summable_sq_sub_div`,
  `ProbabilityTheory.infinitePi_gaussianReal_mutuallySingular_iff`,
  `ProbabilityTheory.infinitePi_gaussianReal_absolutelyContinuous_iff`,
  `ProbabilityTheory.infinitePi_gaussianReal_mutuallySingular_iff_sq`: closed-form Gaussian
  Hellinger affinity and infinite-product Gaussian singularity and equivalence criteria.
* `ProbabilityTheory.infinitePi_gaussianReal_inv_succ_equiv_std`,
  `ProbabilityTheory.infinitePi_gaussianReal_inv_sqrt_succ_mutuallySingular_std`,
  `ProbabilityTheory.infinitePi_gaussianReal_scale_mutuallySingular_std`: critical mean-shift and
  scale-perturbation witnesses on `ℕ → ℝ`.

## References

* S. Kakutani, *On equivalence of infinite product measures*, Ann. of Math. (2) **49** (1948),
  214–224 (`doi:10.2307/1969123`).
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer (2021),
  `doi:10.1007/978-3-030-61871-1`, ISBN `978-3-030-61871-1`.
* V. I. Bogachev, *Measure Theory*, Springer-Verlag (2007),
  `doi:10.1007/978-3-540-34514-5`, ISBN `978-3-540-34513-8`.
* R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge Univ. Press (2019),
  `doi:10.1017/9781108591034`, ISBN `978-1-108-47368-2`.
* Companion blueprint:.

## Tags

Hellinger affinity, Kakutani dichotomy, infinite product measure, Gaussian product measure
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

private lemma measure_pi_eq_of_isEmpty.{u, v} {β : Type u} [Fintype β] [IsEmpty β]
    {Y : β → Type v} [∀ i, MeasurableSpace (Y i)] (μ ν : ∀ i, Measure (Y i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] :
    Measure.pi μ = Measure.pi ν ∧ Measure.pi ν univ = 1 := by
  have huniv : (univ : Set (∀ i : β, Y i)) = pi univ (fun _ ↦ univ) := by ext; simp
  have h1 : ∀ m : ∀ i, Measure (Y i), [∀ i, SigmaFinite (m i)] → Measure.pi m univ = 1 :=
    fun m _ ↦ by rw [huniv, Measure.pi_pi, Finset.univ_eq_empty, Finset.prod_empty]
  refine ⟨Measure.ext fun s _ ↦ ?_, h1 ν⟩
  rcases eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
  · simp
  · have hs : s = univ := eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
    rw [hs, h1 μ, h1 ν]

/-! ### 1. Hellinger affinity Radon–Nikodym formula, positivity, and finite products -/

namespace InformationTheory

section AffinityProperties
variable {X : Type*} [MeasurableSpace X]
/-- **Radon–Nikodym evaluation of Hellinger affinity**: for finite measures `μ` and `ν` satisfying
`μ ≪ ν`, `hellingerAffinity μ ν = ∫ x, Real.sqrt ((μ.rnDeriv ν x).toReal) ∂ν`. -/
theorem hellingerAffinity_eq_integral_sqrt_rnDeriv {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    hellingerAffinity μ ν = ∫ x, Real.sqrt ((μ.rnDeriv ν x).toReal) ∂ν := by
  rw [hellingerAffinity_eq_integral_of_ac hμν Measure.AbsolutelyContinuous.rfl]
  exact integral_congr_ae (ν.rnDeriv_self.mono fun x hx ↦ by simp [hx])

/-- For `σ`-finite measures `μ` and `ν`, `ehellingerAffinity μ ν = 0` if and only if `μ ⟂ₘ ν`. -/
@[simp, grind =]
theorem ehellingerAffinity_eq_zero_iff {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν] :
    ehellingerAffinity μ ν = 0 ↔ μ ⟂ₘ ν := by
  rw [ehellingerAffinity_def]; exact hellingerIntegral_eq_zero_iff (by norm_num) (by norm_num)

/-- For finite measures `μ` and `ν`, `hellingerAffinity μ ν = 0` if and only if `μ ⟂ₘ ν`. -/
@[simp, grind =]
theorem hellingerAffinity_eq_zero_iff {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hellingerAffinity μ ν = 0 ↔ μ ⟂ₘ ν := by
  rw [← ehellingerAffinity_eq_zero_iff, ehellingerAffinity_eq_ofReal_hellingerAffinity,
    ENNReal.ofReal_eq_zero]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (hellingerAffinity_nonneg μ ν)⟩

/-- **Positivity characterization of Hellinger affinity**: for finite measures `μ` and `ν`,
`0 < hellingerAffinity μ ν` if and only if `¬ μ ⟂ₘ ν`. -/
theorem hellingerAffinity_pos_iff_not_mutuallySingular {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : 0 < hellingerAffinity μ ν ↔ ¬ μ ⟂ₘ ν := by
  rw [← hellingerAffinity_eq_zero_iff, lt_iff_le_and_ne]
  exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨hellingerAffinity_nonneg μ ν, Ne.symm h⟩⟩

/-- For probability measures `μ` and `ν`, `ehellingerAffinity μ ν ≤ 1`. -/
theorem ehellingerAffinity_le_one (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : ehellingerAffinity μ ν ≤ 1 := by
  rw [ehellingerAffinity_def]; exact hellingerIntegral_le_one (by norm_num)

/-- For probability measures `μ` and `ν`, `ehellingerAffinity μ ν = 1` if and only if `μ = ν`. -/
@[simp, grind =]
theorem ehellingerAffinity_eq_one_iff {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : ehellingerAffinity μ ν = 1 ↔ μ = ν := by
  rw [ehellingerAffinity_def]; exact hellingerIntegral_eq_one_iff (by norm_num) (by norm_num)

/-- For probability measures `μ` and `ν`, `hellingerAffinity μ ν = 1` if and only if `μ = ν`. -/
@[simp, grind =]
theorem hellingerAffinity_eq_one_iff {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : hellingerAffinity μ ν = 1 ↔ μ = ν := by
  rw [← hellingerSq_eq_zero_iff, hellingerSq_eq_two_mul_one_sub_hellingerAffinity]
  constructor <;> intro h <;> linarith

/-- Whenever `μ` and `ν` are probability measures with `μ ≪ ν`, `0 < hellingerAffinity μ ν`. -/
theorem hellingerAffinity_pos_of_ac {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    0 < hellingerAffinity μ ν :=
  hellingerAffinity_pos_iff_not_mutuallySingular.2 fun hsing ↦
    NeZero.ne μ (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hμν hsing)

end AffinityProperties

section FiniteProducts
/-- **Multiplicativity of extended Hellinger affinity on binary products**: for `σ`-finite measures
`μ₁, ν₁` on `X` and `μ₂, ν₂` on `Y`, `ehellingerAffinity (μ₁.prod μ₂) (ν₁.prod ν₂)` equals
`ehellingerAffinity μ₁ ν₁ * ehellingerAffinity μ₂ ν₂`. -/
theorem ehellingerAffinity_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [SigmaFinite μ₁] [SigmaFinite ν₁] [SigmaFinite μ₂] [SigmaFinite ν₂] :
    ehellingerAffinity (μ₁.prod μ₂) (ν₁.prod ν₂) =
      ehellingerAffinity μ₁ ν₁ * ehellingerAffinity μ₂ ν₂ := by
  rw [ehellingerAffinity_def, ehellingerAffinity_def, ehellingerAffinity_def]
  exact hellingerIntegral_prod_of_le_one (by norm_num) (by norm_num)

/-- **Multiplicativity of Hellinger affinity on binary products**: for finite measures `μ₁, ν₁` on
`X` and `μ₂, ν₂` on `Y`, `hellingerAffinity (μ₁.prod μ₂) (ν₁.prod ν₂)` equals
`hellingerAffinity μ₁ ν₁ * hellingerAffinity μ₂ ν₂`. -/
theorem hellingerAffinity_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂] :
    hellingerAffinity (μ₁.prod μ₂) (ν₁.prod ν₂) =
      hellingerAffinity μ₁ ν₁ * hellingerAffinity μ₂ ν₂ := by
  have h := ehellingerAffinity_prod μ₁ ν₁ μ₂ ν₂
  rw [ehellingerAffinity_eq_ofReal_hellingerAffinity,
    ehellingerAffinity_eq_ofReal_hellingerAffinity, ehellingerAffinity_eq_ofReal_hellingerAffinity,
    ← ENNReal.ofReal_mul (hellingerAffinity_nonneg μ₁ ν₁)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (hellingerAffinity_nonneg _ _)
    (mul_nonneg (hellingerAffinity_nonneg μ₁ ν₁) (hellingerAffinity_nonneg μ₂ ν₂))).1 h

/-- **Invariance of extended Hellinger affinity under measurable equivalences**: for finite measures
`μ, ν` on `X` and `e : X ≃ᵐ Y`, `ehellingerAffinity (μ.map e) (ν.map e) = ehellingerAffinity μ ν`.
-/
theorem ehellingerAffinity_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    ehellingerAffinity (μ.map e) (ν.map e) = ehellingerAffinity μ ν := by
  let μ' : Measure Y := μ.map e; let ν' : Measure Y := ν.map e
  have hmap_μ : μ'.map e.symm = μ := by
    simp [μ', Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self]
  have hmap_ν : ν'.map e.symm = ν := by
    simp [ν', Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self]
  rw [ehellingerAffinity_def, ehellingerAffinity_def]; apply le_antisymm
  · have h := hellingerIntegral_le_map (μ := μ') (ν := ν') (α := 1 / 2)
      (by norm_num) (by norm_num) e.symm.measurable
    rwa [hmap_μ, hmap_ν] at h
  · exact hellingerIntegral_le_map (μ := μ) (ν := ν) (α := 1 / 2)
      (by norm_num) (by norm_num) e.measurable

/-- **Invariance of Hellinger affinity under measurable equivalences**: for finite measures `μ, ν`
on `X` and `e : X ≃ᵐ Y`, `hellingerAffinity (μ.map e) (ν.map e) = hellingerAffinity μ ν`. -/
theorem hellingerAffinity_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    hellingerAffinity (μ.map e) (ν.map e) = hellingerAffinity μ ν := by
  have h := ehellingerAffinity_map_measurableEquiv μ ν e
  rw [ehellingerAffinity_eq_ofReal_hellingerAffinity,
    ehellingerAffinity_eq_ofReal_hellingerAffinity] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (hellingerAffinity_nonneg _ _)
    (hellingerAffinity_nonneg _ _)).1 h

/-- **Finite-product multiplicativity of extended Hellinger affinity**: for any finite index type
`ι` and finite measures `μ i, ν i` on `X i`,
`ehellingerAffinity (Measure.pi μ) (Measure.pi ν) = ∏ i, ehellingerAffinity (μ i) (ν i)`. -/
theorem ehellingerAffinity_pi_of_isFiniteMeasure.{u, v} {ι : Type u} [Fintype ι]
    {X : ι → Type v} [∀ i, MeasurableSpace (X i)] (μ ν : ∀ i, Measure (X i))
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)] :
    ehellingerAffinity (Measure.pi μ) (Measure.pi ν) = ∏ i, ehellingerAffinity (μ i) (ν i) := by
  classical
  refine Fintype.induction_empty_option
    (P := fun (β : Type u) [Fintype β] ↦ ∀ {Y : β → Type v} [∀ i, MeasurableSpace (Y i)]
      (μ' ν' : ∀ i, Measure (Y i)) [∀ i, IsFiniteMeasure (μ' i)] [∀ i, IsFiniteMeasure (ν' i)],
      ehellingerAffinity (Measure.pi μ') (Measure.pi ν') =
        ∏ i : β, ehellingerAffinity (μ' i) (ν' i)) ?_ ?_ ?_ ι μ ν
  · intro β γ _ e ih Y _ μ' ν' _ _; let _ : Fintype β := Fintype.ofEquiv γ e.symm
    rw [← Measure.pi_map_piCongrLeft e μ', ← Measure.pi_map_piCongrLeft e ν',
      ehellingerAffinity_map_measurableEquiv _ _ (MeasurableEquiv.piCongrLeft Y e),
      ih (fun j ↦ μ' (e j)) (fun j ↦ ν' (e j))]
    exact e.prod_comp (fun i ↦ ehellingerAffinity (μ' i) (ν' i))
  · intro Y _ μ' ν' _ _; obtain ⟨heq, hν1⟩ := measure_pi_eq_of_isEmpty μ' ν'
    rw [heq, ehellingerAffinity_self, hν1, Finset.univ_eq_empty, Finset.prod_empty]
  · intro β _ ih Y _ μ' ν' _ _
    rw [← Measure.pi_map_piOptionEquivProd μ', ← Measure.pi_map_piOptionEquivProd ν',
      ehellingerAffinity_map_measurableEquiv _ _ (MeasurableEquiv.piOptionEquivProd Y).symm,
      ehellingerAffinity_prod, ih (fun i ↦ μ' (some i)) (fun i ↦ ν' (some i)),
      Fintype.prod_option, mul_comm]

/-- **Finite-product multiplicativity of Hellinger affinity**: for any finite index type `ι` and
finite measures `μ i, ν i` on `X i`,
`hellingerAffinity (Measure.pi μ) (Measure.pi ν) = ∏ i, hellingerAffinity (μ i) (ν i)`. -/
theorem hellingerAffinity_pi_of_isFiniteMeasure.{u, v} {ι : Type u} [Fintype ι]
    {X : ι → Type v} [∀ i, MeasurableSpace (X i)] (μ ν : ∀ i, Measure (X i))
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)] :
    hellingerAffinity (Measure.pi μ) (Measure.pi ν) = ∏ i, hellingerAffinity (μ i) (ν i) := by
  have h := ehellingerAffinity_pi_of_isFiniteMeasure μ ν
  simp_rw [ehellingerAffinity_eq_ofReal_hellingerAffinity] at h
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hellingerAffinity_nonneg (μ i) (ν i))] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (hellingerAffinity_nonneg _ _)
    (Finset.prod_nonneg fun i _ ↦ hellingerAffinity_nonneg (μ i) (ν i))).1 h

end FiniteProducts
end InformationTheory

/-! ### 2. Kakutani's dichotomy and coordinate invariance for infinite product measures -/

namespace MeasureTheory
open InformationTheory

section FiniteProductAC
/-- **Finite-product preservation of absolute continuity**: for any finite index type `ι` and
`σ`-finite measures `μ i, ν i` on `X i`, if `∀ i, μ i ≪ ν i`, then `Measure.pi μ ≪ Measure.pi ν`.
-/
theorem Measure.pi_absolutelyContinuous_pi.{u, v} {ι : Type u} [Fintype ι] {X : ι → Type v}
    [∀ i, MeasurableSpace (X i)] {μ ν : ∀ i, Measure (X i)}
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] (h : ∀ i, μ i ≪ ν i) :
    Measure.pi μ ≪ Measure.pi ν := by
  classical
  refine Fintype.induction_empty_option
    (P := fun (β : Type u) [Fintype β] ↦ ∀ {Y : β → Type v} [∀ i, MeasurableSpace (Y i)]
      {μ' ν' : ∀ i, Measure (Y i)} [∀ i, SigmaFinite (μ' i)] [∀ i, SigmaFinite (ν' i)],
      (∀ i, μ' i ≪ ν' i) → Measure.pi μ' ≪ Measure.pi ν') ?_ ?_ ?_ ι h
  · intro β γ _ e ih Y _ μ' ν' _ _ h'; let _ : Fintype β := Fintype.ofEquiv γ e.symm
    rw [← Measure.pi_map_piCongrLeft e μ', ← Measure.pi_map_piCongrLeft e ν']
    exact (ih fun j ↦ h' (e j)).map (MeasurableEquiv.piCongrLeft Y e).measurable
  · intro Y _ μ' ν' _ _ _
    exact (measure_pi_eq_of_isEmpty μ' ν').1 ▸ Measure.AbsolutelyContinuous.rfl
  · intro β _ ih Y _ μ' ν' _ _ h'
    rw [← Measure.pi_map_piOptionEquivProd μ', ← Measure.pi_map_piOptionEquivProd ν']
    exact ((ih fun i ↦ h' (some i)).prod (h' none)).map
      (MeasurableEquiv.piOptionEquivProd Y).symm.measurable

end FiniteProductAC

section KakutaniHelpers
private lemma mutuallySingular_map_measurableEquiv_iff {Y Z : Type*}
    [MeasurableSpace Y] [MeasurableSpace Z] {P Q : Measure Y} (e : Y ≃ᵐ Z) :
    P.map e ⟂ₘ Q.map e ↔ P ⟂ₘ Q := by
  refine ⟨fun ⟨T, hT, hPT, hQTc⟩ ↦ ⟨e ⁻¹' T, hT.preimage e.measurable, ?_, ?_⟩,
    fun ⟨S, hS, hPS, hQSc⟩ ↦ ⟨e.symm ⁻¹' S, hS.preimage e.symm.measurable, ?_, ?_⟩⟩
  · rwa [Measure.map_apply e.measurable hT] at hPT
  · change Q (e ⁻¹' Tᶜ) = 0; rwa [← Measure.map_apply e.measurable hT.compl]
  · rw [Measure.map_apply e.measurable (hS.preimage e.symm.measurable), ← preimage_comp,
      e.symm_comp_self]; exact hPS
  · change (Q.map e) (e.symm ⁻¹' Sᶜ) = 0
    rw [Measure.map_apply e.measurable (hS.compl.preimage e.symm.measurable), ← preimage_comp,
      e.symm_comp_self]; exact hQSc

private lemma absolutelyContinuous_map_measurableEquiv_iff {Y Z : Type*}
    [MeasurableSpace Y] [MeasurableSpace Z] {P Q : Measure Y} (e : Y ≃ᵐ Z) :
    P.map e ≪ Q.map e ↔ P ≪ Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map e.measurable⟩
  simpa [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self] using
    h.map e.symm.measurable

private lemma prod_mutuallySingular_prod_iff {Y₁ Y₂ : Type*}
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] {P₁ Q₁ : Measure Y₁} {P₂ Q₂ : Measure Y₂}
    [SigmaFinite P₁] [SigmaFinite Q₁] [SigmaFinite P₂] [SigmaFinite Q₂] :
    P₁.prod P₂ ⟂ₘ Q₁.prod Q₂ ↔ P₁ ⟂ₘ Q₁ ∨ P₂ ⟂ₘ Q₂ := by
  rw [← ehellingerAffinity_eq_zero_iff, ehellingerAffinity_prod, mul_eq_zero,
    ehellingerAffinity_eq_zero_iff, ehellingerAffinity_eq_zero_iff]

private lemma prod_absolutelyContinuous_prod_iff {Y₁ Y₂ : Type*}
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] {P₁ Q₁ : Measure Y₁} {P₂ Q₂ : Measure Y₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₂] :
    P₁.prod P₂ ≪ Q₁.prod Q₂ ↔ P₁ ≪ Q₁ ∧ P₂ ≪ Q₂ :=
  ⟨fun h ↦ ⟨by simpa [Measure.map_fst_prod] using h.map measurable_fst,
      by simpa [Measure.map_snd_prod] using h.map measurable_snd⟩, fun ⟨h₁, h₂⟩ ↦ h₁.prod h₂⟩

private lemma measure_le_add_symmDiff {Y : Type*} [MeasurableSpace Y] (M : Measure Y)
    (A B : Set Y) : M A ≤ M B + M (symmDiff B A) := by
  have hsub : A ⊆ B ∪ symmDiff B A := fun x ↦ by simp only [mem_union, mem_symmDiff]; tauto
  exact (measure_mono hsub).trans (measure_union_le _ _)

private lemma exists_cylinder_measure_symmDiff_lt {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (R : Measure (∀ i, X i)) [IsFiniteMeasure R]
    {B : Set (∀ i, X i)} (hB : MeasurableSet B) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (I : Finset ι) (S : Set (∀ i : I, X i)),
      MeasurableSet S ∧ R (symmDiff B (cylinder I S)) < ε := by
  -- Step 1: define sets approximable in symmetric difference by measurable cylinders
  let approx (A : Set (∀ i, X i)) : Prop :=
    MeasurableSet A ∧ ∀ δ : ℝ≥0∞, δ ≠ 0 → ∃ C ∈ measurableCylinders X, R (symmDiff A C) < δ
  have h_empty : approx ∅ := ⟨MeasurableSet.empty, fun δ hδ ↦
    ⟨∅, empty_mem_measurableCylinders X, by simp [pos_iff_ne_zero.2 hδ]⟩⟩
  have h_compl : ∀ A, approx A → approx Aᶜ := fun A ⟨hAm, hA⟩ ↦ ⟨hAm.compl, fun δ hδ ↦ by
    obtain ⟨C, hC, hlt⟩ := hA δ hδ
    have heq : symmDiff Aᶜ Cᶜ = symmDiff A C := by
      ext x; simp only [mem_symmDiff, mem_compl_iff]; tauto
    exact ⟨Cᶜ, compl_mem_measurableCylinders hC, heq ▸ hlt⟩⟩
  have h_bin_union : ∀ A₁ A₂, approx A₁ → approx A₂ → approx (A₁ ∪ A₂) :=
    fun A₁ A₂ ⟨hA₁m, hA₁⟩ ⟨hA₂m, hA₂⟩ ↦ ⟨hA₁m.union hA₂m, fun δ hδ ↦ by
      rcases eq_or_ne δ ∞ with rfl | _
      · exact ⟨∅, empty_mem_measurableCylinders X, measure_lt_top R _⟩
      have hδ2 : δ / 2 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hδ, ENNReal.ofNat_ne_top⟩
      obtain ⟨C₁, hC₁, hlt₁⟩ := hA₁ (δ / 2) hδ2; obtain ⟨C₂, hC₂, hlt₂⟩ := hA₂ (δ / 2) hδ2
      have hsub : symmDiff (A₁ ∪ A₂) (C₁ ∪ C₂) ⊆ symmDiff A₁ C₁ ∪ symmDiff A₂ C₂ := by
        intro x; simp only [mem_symmDiff, mem_union]; tauto
      exact ⟨C₁ ∪ C₂, union_mem_measurableCylinders hC₁ hC₂,
        ((measure_mono hsub).trans (measure_union_le _ _)).trans_lt
          ((ENNReal.add_lt_add hlt₁ hlt₂).trans_eq (ENNReal.add_halves δ))⟩⟩
  -- Step 2: verify `approx` is closed under countable unions and generates the product σ-algebra
  let mApprox : MeasurableSpace (∀ i, X i) :=
    { MeasurableSet' := approx, measurableSet_empty := h_empty, measurableSet_compl := h_compl
      measurableSet_iUnion := fun f hf ↦ ⟨MeasurableSet.iUnion fun k ↦ (hf k).1, fun δ hδ ↦ by
        rcases eq_or_ne δ ∞ with rfl | _
        · exact ⟨∅, empty_mem_measurableCylinders X, measure_lt_top R _⟩
        have hδ2 : δ / 2 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hδ, ENNReal.ofNat_ne_top⟩
        let U : ℕ → Set (∀ i, X i) := fun N ↦ ⋃ k ∈ Finset.range N, f k
        have hU_approx : ∀ N, approx (U N) := fun N ↦ by
          induction N with
          | zero => simpa [U] using h_empty
          | succ N ih =>
            have hstep : U (N + 1) = U N ∪ f N := by
              ext x; simp only [U, mem_iUnion, mem_union, Finset.mem_range]
              exact ⟨fun ⟨k, hk, hx⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.1 hk).elim
                (fun h ↦ Or.inl ⟨k, h, hx⟩) (fun h ↦ Or.inr (h ▸ hx)),
                fun h ↦ h.elim (fun ⟨k, hk, hx⟩ ↦ ⟨k, Nat.lt_succ_of_lt hk, hx⟩)
                  (fun hx ↦ ⟨N, Nat.lt_succ_self N, hx⟩)⟩
            exact hstep ▸ h_bin_union _ _ ih (hf N)
        let U_inf : Set (∀ i, X i) := ⋃ k, f k; let D : ℕ → Set (∀ i, X i) := fun N ↦ U_inf \ U N
        have hD_meas : ∀ N, MeasurableSet (D N) := fun N ↦
          (MeasurableSet.iUnion fun k ↦ (hf k).1).diff (hU_approx N).1
        have hD_anti : Antitone D := fun M N hMN ↦ sdiff_le_sdiff_left
          (biUnion_subset_biUnion_left (Finset.range_mono hMN))
        have hD_inter : (⋂ N, D N) = ∅ := by
          ext x; simp only [D, U_inf, U, mem_iInter, Set.mem_sdiff, mem_iUnion, Finset.mem_range,
            mem_empty_iff_false, iff_false]
          exact fun hx ↦ let ⟨k, hxk⟩ := (hx 0).1; (hx (k + 1)).2 ⟨k, Nat.lt_succ_self k, hxk⟩
        have htend : Tendsto (R ∘ D) atTop (𝓝 0) := by
          simpa [hD_inter] using tendsto_measure_iInter_atTop
            (fun N ↦ (hD_meas N).nullMeasurableSet) hD_anti ⟨0, measure_ne_top R _⟩
        obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hδ2))).exists
        obtain ⟨C, hC, hltC⟩ := (hU_approx N).2 (δ / 2) hδ2
        have hsymm_UN : symmDiff U_inf (U N) = D N := by
          have hsub_UN : U N ⊆ U_inf := iUnion₂_subset fun k _ ↦ subset_iUnion f k
          ext x; simp only [D, mem_symmDiff, Set.mem_sdiff]
          exact ⟨fun h ↦ h.elim id fun h' ↦ absurd (hsub_UN h'.1) h'.2, Or.inl⟩
        have htri : symmDiff U_inf C ⊆ symmDiff U_inf (U N) ∪ symmDiff (U N) C := by
          intro x; simp only [mem_symmDiff, mem_union]; tauto
        refine ⟨C, hC, ((measure_mono htri).trans (measure_union_le _ _)).trans_lt ?_⟩
        rw [hsymm_UN]; exact (ENNReal.add_lt_add hN hltC).trans_eq (ENNReal.add_halves δ)⟩ }
  have hm_le : (MeasurableSpace.pi : MeasurableSpace (∀ i, X i)) ≤ mApprox := by
    rw [← generateFrom_measurableCylinders]
    exact MeasurableSpace.generateFrom_le fun C hC ↦
      ⟨MeasurableSet.of_mem_measurableCylinders hC,
        fun δ hδ ↦ ⟨C, hC, by simp [pos_iff_ne_zero.2 hδ]⟩⟩
  obtain ⟨C, hC, hlt⟩ := (hm_le B hB).2 ε hε
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders C).1 hC; exact ⟨I, S, hS, hlt⟩

private lemma ehellingerAffinity_le_rpow_half_add_compl {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {S : Set Y} (hS : MeasurableSet S) :
    ehellingerAffinity P Q ≤ P S ^ (1 / 2 : ℝ) + Q Sᶜ ^ (1 / 2 : ℝ) := by
  let ind : Y → ℕ := S.indicator (fun _ ↦ 1); let toBool : ℕ → Bool := (· == 1)
  have hg : Measurable (toBool ∘ ind) :=
    (show Measurable toBool from fun _ _ ↦ trivial).comp (measurable_const.indicator hS)
  have htrue : ∀ M : Measure Y, M.map (toBool ∘ ind) {true} = M S := fun M ↦ by
    rw [Measure.map_apply hg (MeasurableSet.singleton true)]
    congr 1; ext y; by_cases hy : y ∈ S <;> simp [ind, toBool, hy]
  have hfalse : ∀ M : Measure Y, M.map (toBool ∘ ind) {false} = M Sᶜ := fun M ↦ by
    rw [Measure.map_apply hg (MeasurableSet.singleton false)]
    congr 1; ext y; by_cases hy : y ∈ S <;> simp [ind, toBool, hy]
  calc ehellingerAffinity P Q
      ≤ ehellingerAffinity (P.map (toBool ∘ ind)) (Q.map (toBool ∘ ind)) := by
        rw [ehellingerAffinity_def, ehellingerAffinity_def]
        exact hellingerIntegral_le_map (by norm_num) (by norm_num) hg
    _ = (P.map (toBool ∘ ind)) {true} ^ (1 / 2 : ℝ) *
          (Q.map (toBool ∘ ind)) {true} ^ (1 - 1 / 2 : ℝ) +
        (P.map (toBool ∘ ind)) {false} ^ (1 / 2 : ℝ) *
          (Q.map (toBool ∘ ind)) {false} ^ (1 - 1 / 2 : ℝ) := by
        rw [ehellingerAffinity_def, hellingerIntegral_fintype _ (by norm_num) (by norm_num),
          Fintype.sum_bool]
    _ ≤ P S ^ (1 / 2 : ℝ) * 1 + 1 * Q Sᶜ ^ (1 / 2 : ℝ) := by
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, htrue P, htrue Q, hfalse P, hfalse Q]; gcongr
        · exact (ENNReal.rpow_le_rpow prob_le_one (by positivity)).trans_eq (ENNReal.one_rpow _)
        · exact (ENNReal.rpow_le_rpow prob_le_one (by positivity)).trans_eq (ENNReal.one_rpow _)
    _ = P S ^ (1 / 2 : ℝ) + Q Sᶜ ^ (1 / 2 : ℝ) := by simp

private lemma exists_pos_lintegral_lt_of_ac {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    {η : ℝ≥0∞} (hη0 : η ≠ 0) :
    ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ ∀ g : Y → ℝ≥0∞, Measurable g → (∀ y, g y ≤ 1) →
      ∫⁻ y, g y ∂Q < δ → ∫⁻ y, g y ∂P < η := by
  have hη2_0 : η / 2 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hη0, ENNReal.ofNat_ne_top⟩
  let T : ℕ → Set Y := fun M ↦ {y | (M : ℝ≥0∞) < P.rnDeriv Q y}
  have hT_meas : ∀ M, MeasurableSet (T M) := fun M ↦
    measurableSet_lt measurable_const (Measure.measurable_rnDeriv P Q)
  have hT_anti : Antitone T := fun M₁ M₂ hM y (hy : (M₂ : ℝ≥0∞) < P.rnDeriv Q y) ↦
    lt_of_le_of_lt (Nat.cast_le.2 hM) hy
  have hT_inter : P (⋂ M, T M) = 0 := by
    refine hPQ (measure_mono_null (s := ⋂ M, T M) (t := {y | ¬ P.rnDeriv Q y ≠ ∞}) ?_
      (ae_iff.1 (Measure.rnDeriv_ne_top P Q)))
    intro y hy; simp only [mem_iInter, T, Set.mem_ofPred_eq] at hy
    simp only [Set.mem_ofPred_eq, Classical.not_not]; by_contra hfin
    obtain ⟨M, hM⟩ := exists_nat_ge (P.rnDeriv Q y).toReal
    have hle : P.rnDeriv Q y ≤ M := (ENNReal.ofReal_toReal hfin).symm.trans_le
      ((ENNReal.ofReal_le_ofReal hM).trans_eq (ENNReal.ofReal_natCast M))
    exact (not_lt_of_ge hle) (hy M)
  have htend : Tendsto (P ∘ T) atTop (𝓝 0) := by
    simpa [hT_inter] using tendsto_measure_iInter_atTop
      (fun M ↦ (hT_meas M).nullMeasurableSet) hT_anti ⟨0, measure_ne_top P _⟩
  obtain ⟨M₀, hM₀⟩ := (htend.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hη2_0))).exists
  let M : ℕ := M₀ + 1
  have hPM : P (T M) < η / 2 := (measure_mono (hT_anti (Nat.le_succ M₀))).trans_lt hM₀
  have hM_ne0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero M₀)
  have hM_top : (M : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top M
  refine ⟨(η / 2) / (M : ℝ≥0∞), ENNReal.div_ne_zero.2 ⟨hη2_0, hM_top⟩, fun g hg hg_le hQ_lt ↦ ?_⟩
  have hpt : ∀ y, P.rnDeriv Q y * g y ≤ (M : ℝ≥0∞) * g y + (T M).indicator (P.rnDeriv Q) y :=
    fun y ↦ by
      by_cases hy : y ∈ T M
      · rw [indicator_of_mem hy]; exact (mul_le_of_le_one_right zero_le (hg_le y)).trans le_add_self
      · rw [indicator_of_notMem hy, add_zero]
        exact mul_le_mul_of_nonneg_right (not_lt.1 hy) zero_le
  have hTM_eq : ∫⁻ y, (T M).indicator (P.rnDeriv Q) y ∂Q = P (T M) := by
    rw [lintegral_indicator (hT_meas M), Measure.setLIntegral_rnDeriv' hPQ (hT_meas M)]
  have hMg_lt : (M : ℝ≥0∞) * ∫⁻ y, g y ∂Q < η / 2 := by
    have hmul := ENNReal.mul_lt_mul_left hM_ne0 hM_top hQ_lt
    rwa [mul_comm, ENNReal.div_mul_cancel hM_ne0 hM_top] at hmul
  calc ∫⁻ y, g y ∂P
      = ∫⁻ y, P.rnDeriv Q y * g y ∂Q := (lintegral_rnDeriv_mul hPQ hg.aemeasurable).symm
    _ ≤ (M : ℝ≥0∞) * (∫⁻ y, g y ∂Q) + P (T M) := (lintegral_mono hpt).trans_eq
        (by rw [lintegral_add_left (hg.const_mul _), lintegral_const_mul _ hg, hTM_eq])
    _ < η / 2 + η / 2 := ENNReal.add_lt_add hMg_lt hPM
    _ = η := ENNReal.add_halves η

private lemma measure_le_add_of_ehellingerAffinity_ge {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {c : ℝ≥0∞} (hc : 1 - ehellingerAffinity P Q ^ 2 ≤ c ^ 2)
    {D : Set Y} (hD : MeasurableSet D) : P D ≤ Q D + c := by
  have hsq : etvDist P Q ^ (2 : ℝ) ≤ (2 * c) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast, ENNReal.rpow_natCast]
    exact etvDist_sq_le_four_mul_one_sub_ehellingerAffinity_sq.trans
      ((mul_le_mul_right hc 4).trans_eq (by ring))
  exact (etvDist_le_two_mul_iff (by simp)).1 ((ENNReal.rpow_le_rpow_iff zero_lt_two).1 hsq) D hD

end KakutaniHelpers

section KakutaniTheorem
variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
/-- **Finite-margin Hellinger affinity bound for infinite product measures**: for any finite subset
`I : Finset ι` and families of probability measures `μ, ν` on `X`,
`hellingerAffinity (Measure.infinitePi μ) (Measure.infinitePi ν) ≤
  ∏ i ∈ I, hellingerAffinity (μ i) (ν i)`. -/
theorem hellingerAffinity_infinitePi_le_prod (μ ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] (I : Finset ι) :
    hellingerAffinity (Measure.infinitePi μ) (Measure.infinitePi ν) ≤
      ∏ i ∈ I, hellingerAffinity (μ i) (ν i) := by
  have he : ehellingerAffinity (Measure.infinitePi μ) (Measure.infinitePi ν) ≤
      ehellingerAffinity (Measure.pi fun i : I ↦ μ i) (Measure.pi fun i : I ↦ ν i) := by
    rw [ehellingerAffinity_def, ehellingerAffinity_def, ← Measure.infinitePi_map_restrict μ,
      ← Measure.infinitePi_map_restrict ν]
    exact hellingerIntegral_le_map (by norm_num) (by norm_num) (Finset.measurable_restrict I)
  rw [ehellingerAffinity_pi_of_isFiniteMeasure,
    ehellingerAffinity_eq_ofReal_hellingerAffinity] at he
  simp_rw [ehellingerAffinity_eq_ofReal_hellingerAffinity] at he
  rw [I.prod_coe_sort (fun i ↦ ENNReal.ofReal (hellingerAffinity (μ i) (ν i))),
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hellingerAffinity_nonneg (μ i) (ν i))] at he
  exact (ENNReal.ofReal_le_ofReal_iff
    (Finset.prod_nonneg fun i _ ↦ hellingerAffinity_nonneg (μ i) (ν i))).1 he

/-- **Unconditional mutual-singularity characterization for infinite product measures**: for any
index type `ι` and families of probability measures `μ, ν` on `X`, `Measure.infinitePi μ` and
`Measure.infinitePi ν` are mutually singular if and only if either `μ i ⟂ₘ ν i` for some `i : ι` or
`fun i ↦ -Real.log (hellingerAffinity (μ i) (ν i))` is not summable. -/
theorem infinitePi_mutuallySingular_iff (μ ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    Measure.infinitePi μ ⟂ₘ Measure.infinitePi ν ↔
      (∃ i, μ i ⟂ₘ ν i) ∨ ¬ Summable (fun i ↦ -Real.log (hellingerAffinity (μ i) (ν i))) := by
  set P := Measure.infinitePi μ; set Q := Measure.infinitePi ν
  set a : ι → ℝ := fun i ↦ -Real.log (hellingerAffinity (μ i) (ν i))
  refine ⟨fun hsing ↦ ?_, fun hcond ↦ ?_⟩
  · -- Step 1 (`→`): if `P ⟂ₘ Q` with non-singular factors, cylinder approx bounds `b ≤ 2b / 3`
    rw [or_iff_not_imp_left]; intro hno_sing hsum
    have ha_pos : ∀ i, 0 < hellingerAffinity (μ i) (ν i) := fun i ↦
      hellingerAffinity_pos_iff_not_mutuallySingular.2 fun hi ↦ hno_sing ⟨i, hi⟩
    have ha_nn : ∀ i, 0 ≤ a i := fun i ↦
      neg_nonneg.2 (Real.log_nonpos (ha_pos i).le (hellingerAffinity_le_one (μ i) (ν i)))
    set b : ℝ := Real.exp (-∑' i, a i); have hb_pos : 0 < b := Real.exp_pos _
    have hprod_ge : ∀ I : Finset ι, ENNReal.ofReal b ≤
        ehellingerAffinity (Measure.pi fun i : I ↦ μ i) (Measure.pi fun i : I ↦ ν i) := fun I ↦ by
      rw [ehellingerAffinity_eq_ofReal_hellingerAffinity,
        hellingerAffinity_pi_of_isFiniteMeasure,
        I.prod_coe_sort (fun i ↦ hellingerAffinity (μ i) (ν i))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp_i : ∀ i ∈ I, hellingerAffinity (μ i) (ν i) = Real.exp (-a i) := fun i _ ↦ by
        dsimp [a]; rw [neg_neg, Real.exp_log (ha_pos i)]
      rw [Finset.prod_congr rfl hexp_i, ← Real.exp_sum, Finset.sum_neg_distrib]
      exact Real.exp_le_exp.2 (neg_le_neg (hsum.sum_le_tsum I fun i _ ↦ ha_nn i))
    obtain ⟨B, hB, hPB, hQBc⟩ := hsing
    let ε : ℝ := (b / 3) ^ 2; have hε_pos : 0 < ε := by positivity
    obtain ⟨I, S, hS, hsymm⟩ := exists_cylinder_measure_symmDiff_lt (P + Q) hB
      (ENNReal.ofReal_pos.2 hε_pos).ne'
    have hPC : P (cylinder I S) ≤ ENNReal.ofReal ε :=
      (measure_le_add_symmDiff P (cylinder I S) B).trans
        (by rw [hPB, zero_add]; exact le_self_add.trans hsymm.le)
    have hsymm_c : symmDiff Bᶜ (cylinder I S)ᶜ = symmDiff B (cylinder I S) := by
      ext x; simp only [mem_symmDiff, mem_compl_iff]; tauto
    have hQCc : Q (cylinder I S)ᶜ ≤ ENNReal.ofReal ε :=
      (measure_le_add_symmDiff Q (cylinder I S)ᶜ Bᶜ).trans
        (by rw [hQBc, zero_add, hsymm_c]; exact le_add_self.trans hsymm.le)
    let P_I := Measure.pi fun i : I ↦ μ i; let Q_I := Measure.pi fun i : I ↦ ν i
    have hPS : P_I S ≤ ENNReal.ofReal ε := by rwa [← Measure.infinitePi_cylinder μ hS]
    have hQSc : Q_I Sᶜ ≤ ENNReal.ofReal ε := by
      rwa [← Measure.infinitePi_cylinder ν hS.compl, ← compl_cylinder]
    have hrpow : ENNReal.ofReal ε ^ (1 / 2 : ℝ) = ENNReal.ofReal (b / 3) := by
      rw [ENNReal.ofReal_rpow_of_nonneg hε_pos.le (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (by positivity : 0 ≤ b / 3)]
    have haff_le : ehellingerAffinity P_I Q_I ≤ ENNReal.ofReal (2 * (b / 3)) :=
      (ehellingerAffinity_le_rpow_half_add_compl P_I Q_I hS).trans
        ((add_le_add (ENNReal.rpow_le_rpow hPS (by positivity))
          (ENNReal.rpow_le_rpow hQSc (by positivity))).trans_eq
          (by rw [hrpow, ← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf))
    linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((hprod_ge I).trans haff_le)]
  · -- Step 2 (`←`): a singular factor or unbounded finite-margin partial sums force `P ⟂ₘ Q`
    by_cases hex : ∃ i, μ i ⟂ₘ ν i
    · obtain ⟨i, hi⟩ := hex
      have h0 : hellingerAffinity (μ i) (ν i) = 0 := hellingerAffinity_eq_zero_iff.2 hi
      exact hellingerAffinity_eq_zero_iff.1 (le_antisymm
        ((hellingerAffinity_infinitePi_le_prod μ ν {i}).trans_eq (by simp [h0]))
        (hellingerAffinity_nonneg P Q))
    · have hnot_sum := hcond.resolve_left hex
      by_contra hnot_sing
      have hP_pos : 0 < hellingerAffinity P Q :=
        hellingerAffinity_pos_iff_not_mutuallySingular.2 hnot_sing
      have ha_pos : ∀ i, 0 < hellingerAffinity (μ i) (ν i) := fun i ↦
        hellingerAffinity_pos_iff_not_mutuallySingular.2 fun hi ↦ hex ⟨i, hi⟩
      have ha_nn : 0 ≤ a := fun i ↦
        neg_nonneg.2 (Real.log_nonpos (ha_pos i).le (hellingerAffinity_le_one (μ i) (ν i)))
      have hnot_bdd : ¬ ∀ I : Finset ι, ∑ i ∈ I, a i ≤ -Real.log (hellingerAffinity P Q) :=
        fun hle ↦ hnot_sum (summable_of_sum_le ha_nn hle)
      push Not at hnot_bdd; obtain ⟨I, hI⟩ := hnot_bdd
      have hexp_i : ∀ i ∈ I, hellingerAffinity (μ i) (ν i) = Real.exp (-a i) := fun i _ ↦ by
        dsimp [a]; rw [neg_neg, Real.exp_log (ha_pos i)]
      have hprod_lt : ∏ i ∈ I, hellingerAffinity (μ i) (ν i) < hellingerAffinity P Q := by
        rw [Finset.prod_congr rfl hexp_i, ← Real.exp_sum, Finset.sum_neg_distrib,
          ← Real.exp_log hP_pos]
        exact Real.exp_lt_exp.2 (by linarith)
      exact not_le_of_gt hprod_lt (hellingerAffinity_infinitePi_le_prod μ ν I)

/-- **Divergent Hellinger-log series implies mutual singularity**: for any index type `ι` and
probability measures `μ i, ν i` on `X i`, if
`fun i ↦ -Real.log (hellingerAffinity (μ i) (ν i))` is not summable, then
`Measure.infinitePi μ ⟂ₘ Measure.infinitePi ν`. -/
theorem infinitePi_mutuallySingular_of_not_summable_neg_log_hellingerAffinity
    (μ ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (h : ¬ Summable (fun i ↦ -Real.log (hellingerAffinity (μ i) (ν i)))) :
    Measure.infinitePi μ ⟂ₘ Measure.infinitePi ν :=
  (infinitePi_mutuallySingular_iff μ ν).2 (Or.inr h)

/-- **Kakutani's mutual-singularity characterization under coordinatewise absolute continuity**:
when `∀ i, μ i ≪ ν i`, `Measure.infinitePi μ ⟂ₘ Measure.infinitePi ν` holds if and only if
`fun i ↦ -Real.log (hellingerAffinity (μ i) (ν i))` is not summable. -/
theorem infinitePi_mutuallySingular_iff_not_summable_neg_log_hellingerAffinity
    {μ ν : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (h_ac : ∀ i, μ i ≪ ν i) :
    Measure.infinitePi μ ⟂ₘ Measure.infinitePi ν ↔
      ¬ Summable (fun i ↦ -Real.log (hellingerAffinity (μ i) (ν i))) := by
  rw [infinitePi_mutuallySingular_iff]
  refine ⟨fun h ↦ h.resolve_left fun ⟨i, hi⟩ ↦ ?_, Or.inr⟩
  exact NeZero.ne (μ i) (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular (h_ac i) hi)

private lemma exists_cylinder_split_prod [DecidableEq ι] (μ ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (F I : Finset ι) {S : Set (∀ i : I, X i)} (hS : MeasurableSet S) :
    let J := (F ∪ I) \ F
    ∃ S' : Set ((∀ i : F, X i) × (∀ j : J, X j)), MeasurableSet S' ∧
      Measure.infinitePi μ (cylinder I S) =
        ((Measure.pi fun i : F ↦ μ i).prod (Measure.pi fun j : J ↦ μ j)) S' ∧
      Measure.infinitePi ν (cylinder I S) =
        ((Measure.pi fun i : F ↦ ν i).prod (Measure.pi fun j : J ↦ ν j)) S' := by
  let K : Finset ι := F ∪ I; let J : Finset ι := K \ F
  let S_K : Set (∀ k : K, X k) := Finset.restrict₂ (Finset.subset_union_right : I ⊆ K) ⁻¹' S
  have hSK : MeasurableSet S_K :=
    hS.preimage (Finset.measurable_restrict₂ (Finset.subset_union_right : I ⊆ K))
  have hcyl_eq : cylinder I S = cylinder K S_K := by
    dsimp only [S_K]; rw [cylinder, cylinder, ← preimage_comp,
      Finset.restrict₂_comp_restrict (Finset.subset_union_right : I ⊆ K)]
  let e₁ : {k : K // k.1 ∈ F} ≃ F :=
    ⟨fun k ↦ ⟨k.1.1, k.2⟩, fun i ↦ ⟨⟨i.1, Finset.subset_union_left i.2⟩, i.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e₂ : {k : K // ¬ k.1 ∈ F} ≃ J :=
    ⟨fun k ↦ ⟨k.1.1, Finset.mem_sdiff.2 ⟨k.1.2, k.2⟩⟩,
      fun j ↦ ⟨⟨j.1, (Finset.mem_sdiff.1 j.2).1⟩, (Finset.mem_sdiff.1 j.2).2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eK : (∀ k : K, X k) ≃ᵐ (∀ i : F, X i) × (∀ j : J, X j) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun k : K ↦ X k) (fun k : K ↦ k.1 ∈ F)).trans
      ((MeasurableEquiv.piCongrLeft (fun i : F ↦ X i) e₁).prodCongr
        (MeasurableEquiv.piCongrLeft (fun j : J ↦ X j) e₂))
  have hmap_split : ∀ (m : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (m i)],
      (Measure.pi fun k : K ↦ m k).map eK =
        (Measure.pi fun i : F ↦ m i).prod (Measure.pi fun j : J ↦ m j) := fun m _ ↦ by
    dsimp [eK]
    rw [MeasurableEquiv.coe_trans, ← Measure.map_map (by fun_prop) (by fun_prop),
      (measurePreserving_piEquivPiSubtypeProd (fun k : K ↦ m k) (fun k : K ↦ k.1 ∈ F)).map_eq]
    change Measure.map (Prod.map (MeasurableEquiv.piCongrLeft (fun i : F ↦ X i) e₁)
        (MeasurableEquiv.piCongrLeft (fun j : J ↦ X j) e₂)) _ = _
    rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
    exact congrArg₂ Measure.prod (Measure.pi_map_piCongrLeft e₁ (fun i : F ↦ m i))
      (Measure.pi_map_piCongrLeft e₂ (fun j : J ↦ m j))
  refine ⟨eK.symm ⁻¹' S_K, hSK.preimage eK.symm.measurable, ?_, ?_⟩
  · rw [hcyl_eq, Measure.infinitePi_cylinder μ hSK, ← hmap_split μ,
      Measure.map_apply eK.measurable (hSK.preimage eK.symm.measurable), ← preimage_comp,
      eK.symm_comp_self]; rfl
  · rw [hcyl_eq, Measure.infinitePi_cylinder ν hSK, ← hmap_split ν,
      Measure.map_apply eK.measurable (hSK.preimage eK.symm.measurable), ← preimage_comp,
      eK.symm_comp_self]; rfl

/-- **Unconditional absolute-continuity characterization for infinite product measures**: for any
index type `ι` and families of probability measures `μ, ν` on `X`,
`Measure.infinitePi μ ≪ Measure.infinitePi ν` holds if and only if `∀ i, μ i ≪ ν i` and
`fun i ↦ -Real.log (hellingerAffinity (μ i) (ν i))` is summable. -/
theorem infinitePi_absolutelyContinuous_iff (μ ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    Measure.infinitePi μ ≪ Measure.infinitePi ν ↔
      (∀ i, μ i ≪ ν i) ∧ Summable (fun i ↦ -Real.log (hellingerAffinity (μ i) (ν i))) := by
  set P := Measure.infinitePi μ; set Q := Measure.infinitePi ν
  set a : ι → ℝ := fun i ↦ -Real.log (hellingerAffinity (μ i) (ν i))
  refine ⟨fun hac ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨h_ac, hsum⟩ ↦ ?_⟩
  · -- Step 1 (`→`): project onto coordinate `i` and rule out divergence via `P ⟂ₘ Q`
    rw [← Measure.infinitePi_map_eval μ i, ← Measure.infinitePi_map_eval ν i]
    exact hac.map (measurable_pi_apply i)
  · by_contra hnot_sum
    exact NeZero.ne P (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac
      (infinitePi_mutuallySingular_of_not_summable_neg_log_hellingerAffinity μ ν hnot_sum))
  · -- Step 2 (`←`): isolate a small finite prefix `F` and bound the disjoint tail `J` via TV
    classical
    have ha_pos : ∀ i, 0 < hellingerAffinity (μ i) (ν i) := fun i ↦
      hellingerAffinity_pos_of_ac (h_ac i)
    refine Measure.AbsolutelyContinuous.mk fun B hB hQB ↦ nonpos_iff_eq_zero.1
      (le_of_forall_gt fun ε hε_gt ↦ ?_)
    have hε0 : ε ≠ 0 := (zero_le.trans_lt hε_gt).ne'
    rcases eq_or_ne ε ∞ with rfl | hε_top; · exact measure_lt_top P B
    let η : ℝ≥0∞ := ε / 4; have hη_pos : 0 < η := ENNReal.div_pos hε0 ENNReal.ofNat_ne_top
    have hη0 : η ≠ 0 := hη_pos.ne'; have hη_top : η ≠ ∞ := ENNReal.div_ne_top hε_top (by norm_num)
    have hη_real_pos : 0 < η.toReal := ENNReal.toReal_pos hη0 hη_top
    let τ : ℝ := min (1 / 2) (η.toReal ^ 2 / 4)
    have hτ_pos : 0 < τ := lt_min (by norm_num) (by positivity)
    obtain ⟨F, hF_tail⟩ := summable_iff_vanishing_norm.1 hsum τ hτ_pos
    let P_F := Measure.pi fun i : F ↦ μ i; let Q_F := Measure.pi fun i : F ↦ ν i
    obtain ⟨δ₁, hδ₁0, hδ₁_bound⟩ := exists_pos_lintegral_lt_of_ac
      (Measure.pi_absolutelyContinuous_pi fun i : F ↦ h_ac i.1) (η := 2 * η)
      (mul_ne_zero two_ne_zero hη0)
    let δ : ℝ≥0∞ := min η δ₁
    obtain ⟨I, S, hS, hsymm⟩ := exists_cylinder_measure_symmDiff_lt (P + Q) hB
      (lt_min hη_pos (pos_iff_ne_zero.2 hδ₁0)).ne'
    let J : Finset ι := (F ∪ I) \ F
    obtain ⟨S', hS', hP_cyl, hQ_cyl⟩ := exists_cylinder_split_prod μ ν F I hS
    -- Step 3 (`←`): control tail events under `P_J` by `Q_J + η` and integrate against `P_F`
    let P_J := Measure.pi fun j : J ↦ μ j; let Q_J := Measure.pi fun j : J ↦ ν j
    have hJ_bound : ∀ D : Set (∀ j : J, X j), MeasurableSet D → P_J D ≤ Q_J D + η := fun D hD ↦ by
      refine measure_le_add_of_ehellingerAffinity_ge ?_ hD
      rw [ehellingerAffinity_eq_ofReal_hellingerAffinity]
      have hsum_J : ∑ j ∈ J, a j ≤ τ :=
        (le_norm_self _).trans (hF_tail J Finset.sdiff_disjoint).le
      have hbc_ge : Real.exp (-τ) ≤ hellingerAffinity P_J Q_J := by
        rw [hellingerAffinity_pi_of_isFiniteMeasure,
          J.prod_coe_sort (fun j ↦ hellingerAffinity (μ j) (ν j))]
        have hexp_j : ∀ j ∈ J, hellingerAffinity (μ j) (ν j) = Real.exp (-a j) := fun j _ ↦ by
          dsimp [a]; rw [neg_neg, Real.exp_log (ha_pos j)]
        rw [Finset.prod_congr rfl hexp_j, ← Real.exp_sum, Finset.sum_neg_distrib]
        exact Real.exp_le_exp.2 (neg_le_neg hsum_J)
      have hbc_sq_ge : 1 - 2 * τ ≤ hellingerAffinity P_J Q_J ^ 2 :=
        (by linarith [Real.add_one_le_exp (-2 * τ)] : 1 - 2 * τ ≤ Real.exp (-2 * τ)).trans
          ((show Real.exp (-2 * τ) = Real.exp (-τ) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring) ▸
            pow_le_pow_left₀ (Real.exp_pos _).le hbc_ge 2)
      have hsub_le : 1 - hellingerAffinity P_J Q_J ^ 2 ≤ η.toReal ^ 2 := by
        have hτ1 : τ ≤ η.toReal ^ 2 / 4 := min_le_right _ _; nlinarith
      have hbc_nn : 0 ≤ hellingerAffinity P_J Q_J := hellingerAffinity_nonneg P_J Q_J
      rw [← ENNReal.ofReal_pow hbc_nn, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ (pow_nonneg hbc_nn 2), ← ENNReal.ofReal_toReal hη_top,
        ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal hsub_le
    let g : (∀ i : F, X i) → ℝ≥0∞ := fun x ↦ Q_J (Prod.mk x ⁻¹' S')
    have hQF_g : ∫⁻ x, g x ∂Q_F < δ₁ := by
      have hQC_lt : Q (cylinder I S) < δ := (measure_le_add_symmDiff Q (cylinder I S) B).trans_lt
        (by rw [hQB, zero_add]; exact le_add_self.trans_lt hsymm)
      rw [← Measure.prod_apply hS', ← hQ_cyl]; exact hQC_lt.trans_le (min_le_right _ _)
    have hPF_g : ∫⁻ x, g x ∂P_F < 2 * η :=
      hδ₁_bound g (measurable_measure_prodMk_left hS') (fun _ ↦ prob_le_one) hQF_g
    have hPC_lt : P (cylinder I S) < 3 * η := by
      rw [hP_cyl, Measure.prod_apply hS']
      calc ∫⁻ x, P_J (Prod.mk x ⁻¹' S') ∂P_F
          ≤ ∫⁻ x, (g x + η) ∂P_F :=
            lintegral_mono fun x ↦ hJ_bound _ (hS'.preimage measurable_prodMk_left)
        _ = (∫⁻ x, g x ∂P_F) + η := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
        _ < 2 * η + η := ENNReal.add_lt_add_right hη_top hPF_g
        _ = 3 * η := by ring
    have hPsymm : P (symmDiff (cylinder I S) B) < η := by
      rw [symmDiff_comm]; exact le_self_add.trans_lt (hsymm.trans_le (min_le_left _ _))
    have hPB_lt : P B < 4 * η := (measure_le_add_symmDiff P B (cylinder I S)).trans_lt
      ((ENNReal.add_lt_add hPC_lt hPsymm).trans_eq (by ring))
    rwa [ENNReal.mul_div_cancel (by norm_num) ENNReal.ofNat_ne_top] at hPB_lt

/-- **Kakutani's absolute-continuity theorem**: under coordinatewise absolute continuity
`∀ i, μ i ≪ ν i`, `Measure.infinitePi μ ≪ Measure.infinitePi ν` holds if and only if
`fun i ↦ -Real.log (hellingerAffinity (μ i) (ν i))` is summable. -/
theorem infinitePi_absolutelyContinuous_iff_summable_neg_log_hellingerAffinity
    {μ ν : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (h_ac : ∀ i, μ i ≪ ν i) :
    Measure.infinitePi μ ≪ Measure.infinitePi ν ↔
      Summable (fun i ↦ -Real.log (hellingerAffinity (μ i) (ν i))) := by
  rw [infinitePi_absolutelyContinuous_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h_ac, h⟩⟩

/-- **Kakutani's dichotomy theorem**: for families of coordinatewise mutually absolutely continuous
probability measures (`∀ i, μ i ≪ ν i ∧ ν i ≪ μ i`), `Measure.infinitePi μ` and
`Measure.infinitePi ν` are either mutually absolutely continuous or mutually singular. -/
theorem infinitePi_dichotomy {μ ν : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (h_eq : ∀ i, μ i ≪ ν i ∧ ν i ≪ μ i) :
    (Measure.infinitePi μ ≪ Measure.infinitePi ν ∧
        Measure.infinitePi ν ≪ Measure.infinitePi μ) ∨
      Measure.infinitePi μ ⟂ₘ Measure.infinitePi ν := by
  by_cases hsum : Summable (fun i ↦ -Real.log (hellingerAffinity (μ i) (ν i)))
  · exact Or.inl ⟨(infinitePi_absolutelyContinuous_iff_summable_neg_log_hellingerAffinity
      (fun i ↦ (h_eq i).1)).2 hsum,
      (infinitePi_absolutelyContinuous_iff_summable_neg_log_hellingerAffinity
        (fun i ↦ (h_eq i).2)).2 (hsum.congr fun i ↦ by rw [hellingerAffinity_comm])⟩
  · exact Or.inr (infinitePi_mutuallySingular_of_not_summable_neg_log_hellingerAffinity μ ν hsum)

end KakutaniTheorem

/-! ### 3. Index-bijection and single-coordinate omission invariance -/

section ReindexingAndOmission
variable {ι : Type*} {X : ι → Type*} [∀ k, MeasurableSpace (X k)]
/-- **Index-bijection invariance of mutual singularity for `Measure.infinitePi`**. -/
theorem infinitePi_comp_equiv_mutuallySingular_iff {α : Type*} (μ ν : ∀ k, Measure (X k))
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)] (e : α ≃ ι) :
    Measure.infinitePi (fun a ↦ μ (e a)) ⟂ₘ Measure.infinitePi (fun a ↦ ν (e a)) ↔
      Measure.infinitePi μ ⟂ₘ Measure.infinitePi ν := by
  rw [← Measure.infinitePi_map_piCongrLeft μ e, ← Measure.infinitePi_map_piCongrLeft ν e,
    mutuallySingular_map_measurableEquiv_iff]

/-- **Index-bijection invariance of absolute continuity for `Measure.infinitePi`**. -/
theorem infinitePi_comp_equiv_absolutelyContinuous_iff {α : Type*} (μ ν : ∀ k, Measure (X k))
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)] (e : α ≃ ι) :
    Measure.infinitePi (fun a ↦ μ (e a)) ≪ Measure.infinitePi (fun a ↦ ν (e a)) ↔
      Measure.infinitePi μ ≪ Measure.infinitePi ν := by
  rw [← Measure.infinitePi_map_piCongrLeft μ e, ← Measure.infinitePi_map_piCongrLeft ν e,
    absolutelyContinuous_map_measurableEquiv_iff]

private def splitCoordMeasurableEquiv [DecidableEq ι] (X : ι → Type*) [∀ k, MeasurableSpace (X k)]
    (i : ι) : (∀ k, X k) ≃ᵐ X i × (∀ j : {j : ι // j ≠ i}, X j.1) :=
  (((MeasurableEquiv.piCongrLeft X (Equiv.optionSubtypeNe i)).symm).trans
    (MeasurableEquiv.piOptionEquivProd (fun o ↦ X (Equiv.optionSubtypeNe i o)))).trans
      MeasurableEquiv.prodComm

private lemma infinitePi_map_split_coord [DecidableEq ι] (μ : ∀ k, Measure (X k))
    [∀ k, IsProbabilityMeasure (μ k)] (i : ι) :
    (Measure.infinitePi μ).map (splitCoordMeasurableEquiv X i) =
      (μ i).prod (Measure.infinitePi fun j : {j : ι // j ≠ i} ↦ μ j.1) := by
  let e₀ := (MeasurableEquiv.piCongrLeft X (Equiv.optionSubtypeNe i)).symm
  let e₁ : (∀ o, X (Equiv.optionSubtypeNe i o)) ≃ᵐ X i × (∀ j : {j : ι // j ≠ i}, X j.1) :=
    (MeasurableEquiv.piOptionEquivProd (fun o ↦ X (Equiv.optionSubtypeNe i o))).trans
      MeasurableEquiv.prodComm
  have h1 : (Measure.infinitePi μ).map e₀ =
      Measure.infinitePi (fun o ↦ μ (Equiv.optionSubtypeNe i o)) := by
    rw [MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq, MeasurableEquiv.symm_symm,
      Measure.infinitePi_map_piCongrLeft]
  have he₁ : (e₁ : (∀ o, X (Equiv.optionSubtypeNe i o)) →
      X i × ∀ j : {j : ι // j ≠ i}, X j.1) = fun x ↦ (x none, fun j ↦ x (some j)) := rfl
  change (Measure.infinitePi μ).map (e₀.trans e₁) = _
  rw [MeasurableEquiv.coe_trans, ← Measure.map_map e₁.measurable e₀.measurable, h1, he₁]
  exact TauCeti.MeasureTheory.Measure.infinitePi_map_none_some
    (fun o ↦ μ (Equiv.optionSubtypeNe i o))

/-- **Single-coordinate decomposition of mutual singularity for `Measure.infinitePi`**. -/
theorem infinitePi_mutuallySingular_iff_or_omit (μ ν : ∀ k, Measure (X k))
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)] (i : ι) :
    Measure.infinitePi μ ⟂ₘ Measure.infinitePi ν ↔
      μ i ⟂ₘ ν i ∨ Measure.infinitePi (fun j : {j : ι // j ≠ i} ↦ μ j.1) ⟂ₘ
        Measure.infinitePi (fun j : {j : ι // j ≠ i} ↦ ν j.1) := by
  classical
  rw [← mutuallySingular_map_measurableEquiv_iff (splitCoordMeasurableEquiv X i),
    infinitePi_map_split_coord μ i, infinitePi_map_split_coord ν i, prod_mutuallySingular_prod_iff]

/-- **Single-coordinate decomposition of absolute continuity for `Measure.infinitePi`**. -/
theorem infinitePi_absolutelyContinuous_iff_and_omit (μ ν : ∀ k, Measure (X k))
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)] (i : ι) :
    Measure.infinitePi μ ≪ Measure.infinitePi ν ↔
      μ i ≪ ν i ∧ Measure.infinitePi (fun j : {j : ι // j ≠ i} ↦ μ j.1) ≪
        Measure.infinitePi (fun j : {j : ι // j ≠ i} ↦ ν j.1) := by
  classical
  rw [← absolutelyContinuous_map_measurableEquiv_iff (splitCoordMeasurableEquiv X i),
    infinitePi_map_split_coord μ i, infinitePi_map_split_coord ν i,
    prod_absolutelyContinuous_prod_iff]

/-- **Single-coordinate omission invariance of mutual singularity**: whenever `¬ μ i ⟂ₘ ν i` at
coordinate `i : ι`, omitting coordinate `i` preserves mutual singularity of `Measure.infinitePi`. -/
theorem infinitePi_omit_mutuallySingular_iff {μ ν : ∀ k, Measure (X k)}
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)] {i : ι} (h : ¬ μ i ⟂ₘ ν i) :
    Measure.infinitePi (fun j : {j : ι // j ≠ i} ↦ μ j.1) ⟂ₘ
        Measure.infinitePi (fun j : {j : ι // j ≠ i} ↦ ν j.1) ↔
      Measure.infinitePi μ ⟂ₘ Measure.infinitePi ν := by
  rw [infinitePi_mutuallySingular_iff_or_omit μ ν i]; exact ⟨Or.inr, fun h' ↦ h'.resolve_left h⟩

/-- **Single-coordinate omission invariance of mutual singularity under `μ i ≪ ν i`**. -/
theorem infinitePi_omit_mutuallySingular_iff_of_ac {μ ν : ∀ k, Measure (X k)}
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)] {i : ι} (h : μ i ≪ ν i) :
    Measure.infinitePi (fun j : {j : ι // j ≠ i} ↦ μ j.1) ⟂ₘ
        Measure.infinitePi (fun j : {j : ι // j ≠ i} ↦ ν j.1) ↔
      Measure.infinitePi μ ⟂ₘ Measure.infinitePi ν :=
  infinitePi_omit_mutuallySingular_iff fun hsing ↦
    NeZero.ne (μ i) (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular h hsing)

/-- Explicit order-preserving bijection `ℕ ≃ {j : ℕ // j ≠ i}` sending `k < i` to `k` and `k ≥ i`
to `k + 1`. -/
@[expose] def natEquivNe (i : ℕ) : ℕ ≃ {j : ℕ // j ≠ i} where
  toFun k := if h : k < i then ⟨k, h.ne⟩ else ⟨k + 1, by omega⟩
  invFun j := if j.1 < i then j.1 else j.1 - 1
  left_inv k := by
    dsimp; by_cases hk : k < i
    · simp [hk]
    · have hk1 : ¬ k + 1 < i := by omega
      simp [hk, hk1]
  right_inv j := by
    rcases j with ⟨j, hj⟩; ext; dsimp; by_cases hji : j < i
    · simp [hji]
    · have hj1 : ¬ j - 1 < i := by omega
      simp [hji, hj1]; omega

/-- Definitional characterization of `natEquivNe`. -/
theorem natEquivNe_def (i k : ℕ) :
    natEquivNe i k = (if h : k < i then ⟨k, h.ne⟩ else ⟨k + 1, by omega⟩) := by
  unfold natEquivNe; rfl

@[simp, grind =]
theorem coe_natEquivNe_apply (i k : ℕ) :
    ((natEquivNe i k : {j : ℕ // j ≠ i}) : ℕ) = if k < i then k else k + 1 := by
  rw [natEquivNe_def]; split_ifs <;> rfl

@[simp, grind =]
theorem natEquivNe_symm_apply (i : ℕ) (j : {j : ℕ // j ≠ i}) :
    (natEquivNe i).symm j = if j.1 < i then j.1 else j.1 - 1 := by unfold natEquivNe; rfl

/-- **Single-coordinate omission via `ℕ`-reindexing**: when `¬ μ i ⟂ₘ ν i`, the `ℕ`-reindexed
infinite product omitting coordinate `i` via `natEquivNe i` preserves mutual singularity. -/
theorem infinitePi_natEquivNe_mutuallySingular_iff {Y : ℕ → Type*}
    [∀ k, MeasurableSpace (Y k)] {μ ν : ∀ k, Measure (Y k)}
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)] {i : ℕ} (h : ¬ μ i ⟂ₘ ν i) :
    Measure.infinitePi (fun k : ℕ ↦ μ (natEquivNe i k).1) ⟂ₘ
        Measure.infinitePi (fun k : ℕ ↦ ν (natEquivNe i k).1) ↔
      Measure.infinitePi μ ⟂ₘ Measure.infinitePi ν := by
  rw [infinitePi_comp_equiv_mutuallySingular_iff (X := fun j : {j : ℕ // j ≠ i} ↦ Y j.1)
      (fun j ↦ μ j.1) (fun j ↦ ν j.1) (natEquivNe i), infinitePi_omit_mutuallySingular_iff h]

end ReindexingAndOmission
end MeasureTheory

/-! ### 4. Univariate Gaussian Hellinger affinity and Gaussian infinite products -/

namespace InformationTheory
section GaussianAffinity
/-- **Closed-form Hellinger affinity of univariate Gaussian measures**: for means `m₁, m₂ : ℝ` and
nonzero variances `v₁, v₂ : ℝ≥0` (`v₁ ≠ 0`, `v₂ ≠ 0`),
`hellingerAffinity (gaussianReal m₁ v₁) (gaussianReal m₂ v₂)` equals
`Real.sqrt (2 * Real.sqrt (v₁ * v₂) / (v₁ + v₂)) * Real.exp (-(m₁ - m₂) ^ 2 / (4 * (v₁ + v₂)))`. -/
private theorem hellingerAffinity_gaussianReal (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0)
    (hv₂ : v₂ ≠ 0) :
    hellingerAffinity (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =
      Real.sqrt (2 * Real.sqrt ((v₁ : ℝ) * (v₂ : ℝ)) / ((v₁ : ℝ) + (v₂ : ℝ))) *
        Real.exp (-(m₁ - m₂) ^ 2 / (4 * ((v₁ : ℝ) + (v₂ : ℝ)))) := by
  have hv₁' : 0 < (v₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂' : 0 < (v₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  have hσ : 0 < (1 - (1 / 2 : ℝ)) * (v₁ : ℝ) + (1 / 2 : ℝ) * (v₂ : ℝ) := by positivity
  have he := hellingerIntegral_gaussianReal_of_pos m₁ m₂ hv₁ hv₂ (by norm_num : (0 : ℝ) < 1 / 2) hσ
  rw [← ehellingerAffinity_def, ehellingerAffinity_eq_ofReal_hellingerAffinity] at he
  have hrhs_nn : 0 ≤ (((v₁ : ℝ) ^ ((1 - (1 / 2 : ℝ)) / 2) * (v₂ : ℝ) ^ ((1 / 2 : ℝ) / 2) /
      Real.sqrt ((1 - (1 / 2 : ℝ)) * (v₁ : ℝ) + (1 / 2 : ℝ) * (v₂ : ℝ))) *
      Real.exp ((1 / 2 : ℝ) * ((1 / 2 : ℝ) - 1) * (m₁ - m₂) ^ 2 /
        (2 * ((1 - (1 / 2 : ℝ)) * (v₁ : ℝ) + (1 / 2 : ℝ) * (v₂ : ℝ))))) := by positivity
  rw [(ENNReal.ofReal_eq_ofReal_iff (hellingerAffinity_nonneg _ _) hrhs_nn).1 he]; congr 1
  · have hlhs_nn : 0 ≤ (v₁ : ℝ) ^ ((1 - (1 / 2 : ℝ)) / 2) * (v₂ : ℝ) ^ ((1 / 2 : ℝ) / 2) /
        Real.sqrt ((1 - (1 / 2 : ℝ)) * (v₁ : ℝ) + (1 / 2 : ℝ) * (v₂ : ℝ)) := by positivity
    rw [← Real.sqrt_sq hlhs_nn]; congr 1
    rw [div_pow, mul_pow, Real.sq_sqrt hσ.le,
      ← Real.rpow_natCast ((v₁ : ℝ) ^ _), ← Real.rpow_natCast ((v₂ : ℝ) ^ _),
      ← Real.rpow_mul hv₁'.le, ← Real.rpow_mul hv₂'.le,
      show (1 - (1 / 2 : ℝ)) / 2 * (2 : ℕ) = 1 / 2 by norm_num,
      show (1 / 2 : ℝ) / 2 * (2 : ℕ) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hv₁'.le]
    field_simp [(add_pos hv₁' hv₂').ne']; ring
  · congr 1; field_simp [(add_pos hv₁' hv₂').ne']; ring

/-- **Standard-deviation parameterization of univariate Gaussian Hellinger affinity**. -/
theorem hellingerAffinity_gaussianReal_stdDev (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    hellingerAffinity (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩)
        (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) =
      Real.sqrt (2 * σ₁ * σ₂ / (σ₁ ^ 2 + σ₂ ^ 2)) *
        Real.exp (-(μ₁ - μ₂) ^ 2 / (4 * (σ₁ ^ 2 + σ₂ ^ 2))) := by
  let v₁ : ℝ≥0 := ⟨σ₁ ^ 2, sq_nonneg σ₁⟩; let v₂ : ℝ≥0 := ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  have hc₁ : (v₁ : ℝ) = σ₁ ^ 2 := rfl; have hc₂ : (v₂ : ℝ) = σ₂ ^ 2 := rfl
  have hv₁ : v₁ ≠ 0 := NNReal.coe_ne_zero.1 (hc₁ ▸ (sq_pos_of_pos hσ₁).ne')
  have hv₂ : v₂ ≠ 0 := NNReal.coe_ne_zero.1 (hc₂ ▸ (sq_pos_of_pos hσ₂).ne')
  change hellingerAffinity (gaussianReal μ₁ v₁) (gaussianReal μ₂ v₂) = _
  rw [hellingerAffinity_gaussianReal μ₁ μ₂ hv₁ hv₂, hc₁, hc₂,
    ← mul_pow σ₁ σ₂ 2, Real.sqrt_sq (mul_pos hσ₁ hσ₂).le, mul_assoc 2 σ₁ σ₂]

/-- **Negative log-Hellinger affinity of univariate Gaussians** in standard-deviation form. -/
theorem neg_log_hellingerAffinity_gaussianReal_stdDev (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    -Real.log (hellingerAffinity (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩)
        (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩)) =
      (1 / 2 : ℝ) * Real.log ((σ₁ ^ 2 + σ₂ ^ 2) / (2 * σ₁ * σ₂)) +
        (1 / 4 : ℝ) * ((μ₁ - μ₂) ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2)) := by
  have hnum : 0 < 2 * σ₁ * σ₂ := by positivity
  have hden : 0 < σ₁ ^ 2 + σ₂ ^ 2 := by positivity
  rw [hellingerAffinity_gaussianReal_stdDev μ₁ μ₂ hσ₁ hσ₂,
    Real.log_mul (Real.sqrt_pos.2 (div_pos hnum hden)).ne' (Real.exp_pos _).ne',
    Real.log_sqrt (div_pos hnum hden).le, Real.log_exp,
    Real.log_div hnum.ne' hden.ne', Real.log_div hden.ne' hnum.ne']
  field_simp [hden.ne']; ring

end GaussianAffinity
end InformationTheory

namespace ProbabilityTheory
open InformationTheory

section GaussianInfiniteProduct
variable {ι : Type*}
/-- **Rational characterization of summability of the Gaussian scale-discrepancy log series**: for
positive scale families `0 < σ₁ i`, `0 < σ₂ i` over any index type `ι`,
`Summable (fun i ↦ Real.log ((σ₁ i ^ 2 + σ₂ i ^ 2) / (2 * σ₁ i * σ₂ i)))` holds if and only if
`Summable (fun i ↦ (σ₁ i - σ₂ i) ^ 2 / (σ₁ i ^ 2 + σ₂ i ^ 2))` holds. -/
theorem summable_log_gaussian_scale_iff_summable_sq_sub_div {σ₁ σ₂ : ι → ℝ}
    (hσ₁ : ∀ i, 0 < σ₁ i) (hσ₂ : ∀ i, 0 < σ₂ i) :
    Summable (fun i ↦ Real.log ((σ₁ i ^ 2 + σ₂ i ^ 2) / (2 * σ₁ i * σ₂ i))) ↔
      Summable (fun i ↦ (σ₁ i - σ₂ i) ^ 2 / (σ₁ i ^ 2 + σ₂ i ^ 2)) := by
  let w : ι → ℝ := fun i ↦ (σ₁ i - σ₂ i) ^ 2 / (σ₁ i ^ 2 + σ₂ i ^ 2)
  let L : ι → ℝ := fun i ↦ Real.log ((σ₁ i ^ 2 + σ₂ i ^ 2) / (2 * σ₁ i * σ₂ i))
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ by dsimp [w]; positivity
  have h1mw : ∀ i, 1 - w i = 2 * σ₁ i * σ₂ i / (σ₁ i ^ 2 + σ₂ i ^ 2) := fun i ↦ by
    have h1 := hσ₁ i; have h2 := hσ₂ i
    have hden : σ₁ i ^ 2 + σ₂ i ^ 2 ≠ 0 := (by positivity : 0 < σ₁ i ^ 2 + σ₂ i ^ 2).ne'
    dsimp [w]; field_simp [hden]; ring
  have h1mw_pos : ∀ i, 0 < 1 - w i := fun i ↦ by
    rw [h1mw i]; have := hσ₁ i; have := hσ₂ i; positivity
  have hL_eq : ∀ i, L i = -Real.log (1 - w i) := fun i ↦ by
    dsimp [L]; rw [h1mw i, ← inv_div (σ₁ i ^ 2 + σ₂ i ^ 2) (2 * σ₁ i * σ₂ i), Real.log_inv, neg_neg]
  have hw_le_L : ∀ i, w i ≤ L i := fun i ↦ by
    rw [hL_eq i]; linarith [Real.log_le_sub_one_of_pos (h1mw_pos i)]
  have hL_le_2w : ∀ i, w i < 1 / 2 → L i ≤ 2 * w i := fun i hwi ↦ by
    rw [hL_eq i, ← Real.log_inv]
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.2 (h1mw_pos i))
    have hsub : (1 - w i)⁻¹ - 1 = w i / (1 - w i) := by field_simp [(h1mw_pos i).ne']; ring
    exact hinv.trans (hsub ▸ (div_le_iff₀ (h1mw_pos i)).2 (by nlinarith [hw_nn i]))
  refine ⟨fun hL ↦ Summable.of_nonneg_of_le hw_nn hw_le_L hL, fun hw ↦ ?_⟩
  have hfin : {i : ι | ¬ w i < 1 / 2}.Finite :=
    hw.tendsto_cofinite_zero (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  rw [← hfin.summable_compl_iff]
  exact Summable.of_nonneg_of_le (fun j ↦ (hw_nn j.1).trans (hw_le_L j.1))
    (fun j ↦ hL_le_2w j.1 (not_not.1 j.2)) ((hw.mul_left 2).subtype _)

private lemma infinitePi_gaussianReal_aux (m₁ m₂ : ι → ℝ) {σ₁ σ₂ : ι → ℝ}
    (hσ₁ : ∀ i, 0 < σ₁ i) (hσ₂ : ∀ i, 0 < σ₂ i) :
    (Measure.infinitePi (fun i ↦ gaussianReal (m₁ i) ⟨σ₁ i ^ 2, sq_nonneg _⟩) ⟂ₘ
        Measure.infinitePi (fun i ↦ gaussianReal (m₂ i) ⟨σ₂ i ^ 2, sq_nonneg _⟩) ↔
      ¬ (Summable (fun i ↦ (m₁ i - m₂ i) ^ 2 / (σ₁ i ^ 2 + σ₂ i ^ 2)) ∧
        Summable (fun i ↦ Real.log ((σ₁ i ^ 2 + σ₂ i ^ 2) / (2 * σ₁ i * σ₂ i))))) ∧
    (Measure.infinitePi (fun i ↦ gaussianReal (m₁ i) ⟨σ₁ i ^ 2, sq_nonneg _⟩) ≪
        Measure.infinitePi (fun i ↦ gaussianReal (m₂ i) ⟨σ₂ i ^ 2, sq_nonneg _⟩) ↔
      Summable (fun i ↦ (m₁ i - m₂ i) ^ 2 / (σ₁ i ^ 2 + σ₂ i ^ 2)) ∧
        Summable (fun i ↦ Real.log ((σ₁ i ^ 2 + σ₂ i ^ 2) / (2 * σ₁ i * σ₂ i)))) := by
  let v₁ : ι → ℝ≥0 := fun i ↦ ⟨σ₁ i ^ 2, sq_nonneg _⟩
  let v₂ : ι → ℝ≥0 := fun i ↦ ⟨σ₂ i ^ 2, sq_nonneg _⟩
  let μ : ι → Measure ℝ := fun i ↦ gaussianReal (m₁ i) (v₁ i)
  let ν : ι → Measure ℝ := fun i ↦ gaussianReal (m₂ i) (v₂ i)
  have hprob₁ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ inferInstanceAs
    (IsProbabilityMeasure (gaussianReal (m₁ i) (v₁ i)))
  have hprob₂ : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ inferInstanceAs
    (IsProbabilityMeasure (gaussianReal (m₂ i) (v₂ i)))
  have hac : ∀ i, μ i ≪ ν i := fun i ↦ gaussianReal_absolutelyContinuous_gaussianReal (m₁ i) (m₂ i)
    (NNReal.coe_ne_zero.1 (show (v₁ i : ℝ) ≠ 0 from (sq_pos_of_pos (hσ₁ i)).ne'))
    (NNReal.coe_ne_zero.1 (show (v₂ i : ℝ) ≠ 0 from (sq_pos_of_pos (hσ₂ i)).ne'))
  let f : ι → ℝ := fun i ↦ (m₁ i - m₂ i) ^ 2 / (σ₁ i ^ 2 + σ₂ i ^ 2)
  let g : ι → ℝ := fun i ↦ Real.log ((σ₁ i ^ 2 + σ₂ i ^ 2) / (2 * σ₁ i * σ₂ i))
  have hf_nn : ∀ i, 0 ≤ f i := fun i ↦ by dsimp [f]; have := hσ₁ i; have := hσ₂ i; positivity
  have hg_nn : ∀ i, 0 ≤ g i := fun i ↦ Real.log_nonneg ((one_le_div
    (by have := hσ₁ i; have := hσ₂ i; positivity)).2 (by nlinarith [sq_nonneg (σ₁ i - σ₂ i)]))
  have hsum_iff : Summable (fun i ↦ -Real.log (hellingerAffinity (μ i) (ν i))) ↔
      Summable f ∧ Summable g := by
    simp_rw [show ∀ i, -Real.log (hellingerAffinity (μ i) (ν i)) =
        (1 / 2 : ℝ) * g i + (1 / 4 : ℝ) * f i from
      fun i ↦ neg_log_hellingerAffinity_gaussianReal_stdDev (m₁ i) (m₂ i) (hσ₁ i) (hσ₂ i)]
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hf, hg⟩ ↦ (hg.mul_left (1 / 2)).add (hf.mul_left (1 / 4))⟩
    · have h4 : Summable (fun i ↦ (1 / 4 : ℝ) * f i) :=
        Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (by norm_num) (hf_nn i))
          (fun i ↦ by linarith [hg_nn i]) h
      exact (h4.mul_left 4).congr fun i ↦ by ring
    · have h2 : Summable (fun i ↦ (1 / 2 : ℝ) * g i) :=
        Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (by norm_num) (hg_nn i))
          (fun i ↦ by linarith [hf_nn i]) h
      exact (h2.mul_left 2).congr fun i ↦ by ring
  change (Measure.infinitePi μ ⟂ₘ Measure.infinitePi ν ↔ ¬ (Summable f ∧ Summable g)) ∧
    (Measure.infinitePi μ ≪ Measure.infinitePi ν ↔ Summable f ∧ Summable g)
  rw [infinitePi_mutuallySingular_iff_not_summable_neg_log_hellingerAffinity (μ := μ) (ν := ν) hac,
    infinitePi_absolutelyContinuous_iff_summable_neg_log_hellingerAffinity (μ := μ) (ν := ν) hac,
    hsum_iff]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- **Mutual-singularity criterion for infinite products of univariate Gaussians**: for means
`m₁, m₂ : ι → ℝ` and positive standard deviations `0 < σ₁ i`, `0 < σ₂ i` over any index type `ι`,
`Measure.infinitePi (fun i ↦ gaussianReal (m₁ i) ⟨σ₁ i ^ 2, sq_nonneg _⟩)` and
`Measure.infinitePi (fun i ↦ gaussianReal (m₂ i) ⟨σ₂ i ^ 2, sq_nonneg _⟩)` are mutually singular
if and only if either `(m₁ i - m₂ i) ^ 2 / (σ₁ i ^ 2 + σ₂ i ^ 2)` or
`Real.log ((σ₁ i ^ 2 + σ₂ i ^ 2) / (2 * σ₁ i * σ₂ i))` is not summable. -/
theorem infinitePi_gaussianReal_mutuallySingular_iff
    (m₁ m₂ : ι → ℝ) {σ₁ σ₂ : ι → ℝ} (hσ₁ : ∀ i, 0 < σ₁ i) (hσ₂ : ∀ i, 0 < σ₂ i) :
    Measure.infinitePi (fun i ↦ gaussianReal (m₁ i) ⟨σ₁ i ^ 2, sq_nonneg _⟩) ⟂ₘ
        Measure.infinitePi (fun i ↦ gaussianReal (m₂ i) ⟨σ₂ i ^ 2, sq_nonneg _⟩) ↔
      ¬ Summable (fun i ↦ (m₁ i - m₂ i) ^ 2 / (σ₁ i ^ 2 + σ₂ i ^ 2)) ∨
        ¬ Summable (fun i ↦ Real.log ((σ₁ i ^ 2 + σ₂ i ^ 2) / (2 * σ₁ i * σ₂ i))) := by
  rw [(infinitePi_gaussianReal_aux m₁ m₂ hσ₁ hσ₂).1, not_and_or]

/-- **Absolute-continuity criterion for infinite products of univariate Gaussians**. -/
theorem infinitePi_gaussianReal_absolutelyContinuous_iff
    (m₁ m₂ : ι → ℝ) {σ₁ σ₂ : ι → ℝ} (hσ₁ : ∀ i, 0 < σ₁ i) (hσ₂ : ∀ i, 0 < σ₂ i) :
    Measure.infinitePi (fun i ↦ gaussianReal (m₁ i) ⟨σ₁ i ^ 2, sq_nonneg _⟩) ≪
        Measure.infinitePi (fun i ↦ gaussianReal (m₂ i) ⟨σ₂ i ^ 2, sq_nonneg _⟩) ↔
      Summable (fun i ↦ (m₁ i - m₂ i) ^ 2 / (σ₁ i ^ 2 + σ₂ i ^ 2)) ∧
        Summable (fun i ↦ Real.log ((σ₁ i ^ 2 + σ₂ i ^ 2) / (2 * σ₁ i * σ₂ i))) :=
  (infinitePi_gaussianReal_aux m₁ m₂ hσ₁ hσ₂).2

/-- **Quadratic form of the Gaussian infinite-product singularity criterion**. -/
theorem infinitePi_gaussianReal_mutuallySingular_iff_sq
    (m₁ m₂ : ι → ℝ) {σ₁ σ₂ : ι → ℝ} (hσ₁ : ∀ i, 0 < σ₁ i) (hσ₂ : ∀ i, 0 < σ₂ i) :
    Measure.infinitePi (fun i ↦ gaussianReal (m₁ i) ⟨σ₁ i ^ 2, sq_nonneg _⟩) ⟂ₘ
        Measure.infinitePi (fun i ↦ gaussianReal (m₂ i) ⟨σ₂ i ^ 2, sq_nonneg _⟩) ↔
      ¬ Summable (fun i ↦ (m₁ i - m₂ i) ^ 2 / (σ₁ i ^ 2 + σ₂ i ^ 2)) ∨
        ¬ Summable (fun i ↦ (σ₁ i - σ₂ i) ^ 2 / (σ₁ i ^ 2 + σ₂ i ^ 2)) := by
  rw [infinitePi_gaussianReal_mutuallySingular_iff m₁ m₂ hσ₁ hσ₂,
    summable_log_gaussian_scale_iff_summable_sq_sub_div hσ₁ hσ₂]

end GaussianInfiniteProduct

/-! ### 5. Concrete Gaussian product equivalence and singularity witnesses on `ℕ → ℝ` -/

section Witnesses
private lemma nnreal_one_eq_sq : (1 : ℝ≥0) = ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ := Subtype.ext (by simp)

private lemma not_summable_inv_add_one : ¬ Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) := fun h ↦
  Real.not_summable_natCast_inv ((summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ)⁻¹) 1).1
    (h.congr fun _ ↦ by push_cast; rfl))

/-- **Square-summable Gaussian mean-shift equivalence witness**: on `ℕ → ℝ`, the shifted
unit-variance Gaussian product `Measure.infinitePi (fun n : ℕ ↦ gaussianReal ((n + 1 : ℝ)⁻¹) 1)`
and `Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)` are distinct, mutually absolutely
continuous, and not mutually singular. -/
theorem infinitePi_gaussianReal_inv_succ_equiv_std :
    let P := Measure.infinitePi (fun n : ℕ ↦ gaussianReal (((n : ℝ) + 1)⁻¹) 1)
    let Q := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
    P ≠ Q ∧ P ≪ Q ∧ Q ≪ P ∧ ¬ P ⟂ₘ Q := by
  intro P Q
  have hP_eq : P = Measure.infinitePi
      (fun n : ℕ ↦ gaussianReal (((n : ℝ) + 1)⁻¹) ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩) := by
    dsimp [P]; simp_rw [← nnreal_one_eq_sq]
  have hQ_eq : Q = Measure.infinitePi
      (fun _ : ℕ ↦ gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩) := by
    dsimp [Q]; simp_rw [← nnreal_one_eq_sq]
  have hne : P ≠ Q := fun heq ↦ by
    have heval := congrArg (fun M : Measure (ℕ → ℝ) ↦ M.map (fun ω ↦ ω 0)) heq
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval] at heval
    have hm := (gaussianReal_ext_iff.1 heval).1; norm_num at hm
  have hsum_sq : Summable (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ - 0) ^ 2) / ((1 : ℝ) ^ 2 + 1 ^ 2)) := by
    have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_rpow_inv.2 one_lt_two).congr fun n ↦ by rw [Real.rpow_two]
    have hshift : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹) :=
      ((summable_nat_add_iff (f := fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) 1).2 hp).congr
        fun _ ↦ by push_cast; rfl
    exact (hshift.mul_left (1 / 2)).congr fun n ↦ by rw [sub_zero, inv_pow]; ring
  have hPQ : P ≪ Q := by
    rw [hP_eq, hQ_eq, infinitePi_gaussianReal_absolutelyContinuous_iff _ _
      (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)]; exact ⟨hsum_sq, by simp⟩
  have hQP : Q ≪ P := by
    rw [hP_eq, hQ_eq, infinitePi_gaussianReal_absolutelyContinuous_iff _ _
      (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)]
    exact ⟨hsum_sq.congr fun n ↦ by ring, by simp⟩
  exact ⟨hne, hPQ, hQP, fun hsing ↦
    NeZero.ne P (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hPQ hsing)⟩

/-- **Critical non-square-summable Gaussian mean-shift singularity witness**: on `ℕ → ℝ`, the
shifted unit-variance Gaussian product with `m₁ n = (Real.sqrt (n + 1))⁻¹ → 0` is mutually singular
with respect to `Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)`. -/
theorem infinitePi_gaussianReal_inv_sqrt_succ_mutuallySingular_std :
    Tendsto (fun n : ℕ ↦ (Real.sqrt ((n : ℝ) + 1))⁻¹) atTop (𝓝 0) ∧
      Measure.infinitePi (fun n : ℕ ↦ gaussianReal (Real.sqrt ((n : ℝ) + 1))⁻¹ 1) ⟂ₘ
        Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) := by
  refine ⟨tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)), ?_⟩
  simp_rw [nnreal_one_eq_sq]
  rw [infinitePi_gaussianReal_mutuallySingular_iff _ _ (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)]
  refine Or.inl fun hsum ↦ not_summable_inv_add_one ((hsum.mul_left 2).congr fun n ↦ ?_)
  rw [sub_zero, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1)]; ring

/-- **Zero-mean Gaussian variance-perturbation singularity witnesses**: on `ℕ → ℝ`, both
`Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 4)` and the asymptotically unit-variance product
with variance `(1 + (Real.sqrt (n + 1))⁻¹) ^ 2` are mutually singular with respect to
`Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)` despite identical zero means. -/
theorem infinitePi_gaussianReal_scale_mutuallySingular_std :
    Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 4) ⟂ₘ
        Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) ∧
      Measure.infinitePi
          (fun n : ℕ ↦ gaussianReal 0 ⟨(1 + (Real.sqrt ((n : ℝ) + 1))⁻¹) ^ 2, sq_nonneg _⟩) ⟂ₘ
        Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) := by
  have h4 : (4 : ℝ≥0) = ⟨(2 : ℝ) ^ 2, sq_nonneg 2⟩ := Subtype.ext (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [h4, nnreal_one_eq_sq, infinitePi_gaussianReal_mutuallySingular_iff_sq _ _
      (fun _ ↦ zero_lt_two) (fun _ ↦ zero_lt_one)]
    refine Or.inr fun hsum ↦ ?_; have h0 := hsum.tendsto_atTop_zero; norm_num at h0
  · conv_rhs => rw [nnreal_one_eq_sq]
    rw [infinitePi_gaussianReal_mutuallySingular_iff_sq _ _
      (fun n ↦ by positivity) (fun _ ↦ zero_lt_one)]
    refine Or.inr fun hsum ↦ not_summable_inv_add_one ?_
    have hharm : Summable (fun n : ℕ ↦ (1 / 6 : ℝ) * ((n : ℝ) + 1)⁻¹) := by
      refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hsum
      set r : ℝ := (Real.sqrt ((n : ℝ) + 1))⁻¹
      have hr_nn : 0 ≤ r := by dsimp [r]; positivity
      have hr_le1 : r ≤ 1 := inv_le_one_of_one_le₀
        (Real.one_le_sqrt.2 (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      have hr_sq : r ^ 2 = ((n : ℝ) + 1)⁻¹ := by
        dsimp [r]; rw [inv_pow, Real.sq_sqrt (by positivity)]
      have hden_le : (1 + r) ^ 2 + 1 ^ 2 ≤ 6 := by nlinarith
      have hden_pos : 0 < (1 + r) ^ 2 + 1 ^ 2 := by positivity
      calc (1 / 6 : ℝ) * ((n : ℝ) + 1)⁻¹ = r ^ 2 * (6 : ℝ)⁻¹ := by rw [← hr_sq]; ring
        _ ≤ r ^ 2 * ((1 + r) ^ 2 + 1 ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by norm_num) hden_pos).2 hden_le) (sq_nonneg r)
        _ = (1 + r - 1) ^ 2 / ((1 + r) ^ 2 + 1 ^ 2) := by rw [← div_eq_mul_inv]; ring
    exact (hharm.mul_left 6).congr fun n ↦ by ring

end Witnesses
end ProbabilityTheory
