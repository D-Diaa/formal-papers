module

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Process.Patching

/-!
# Product Filtrations, Brownian Enlargements, and Stochastic Integral Lifting

This module develops the product filtration `MeasureTheory.Filtration.prod` on `(Ω₁ × Ω₂)` and
probability-space enlargement calculus for stochastic processes, martingales, Brownian motions,
and Itô integrals under the product measure `P₁.prod P₂`:

1. **Product filtrations and process lifting**: `MeasureTheory.Filtration.prod` with order,
   measurability, adaptedness, strong predictability (`MeasureTheory.IsStronglyPredictable`),
   stopping times (`MeasureTheory.IsStoppingTime`), conditional expectations (`condExp_prod_fst`,
   `condExp_prod_snd`), martingales (`MeasureTheory.Martingale`), and Bochner expectations.
2. **Independence and filtered Brownian enlargement**: rectangle $\pi$-system lifting of binary
   (`ProbabilityTheory.Indep.prod`) and `Sum.elim` indexed independence
   (`ProbabilityTheory.iIndep.prod_sumElim`, `ProbabilityTheory.iIndepFun.prod_sumElim`), plus
   enlargement of `IsPreBrownianReal`, `TauCeti.Probability.IsFilteredPreBrownianReal`, and
   `ProbabilityTheory.IsFilteredIndepPreBrownian` (for unrestricted index types `κ₁, κ₂`, along
   with the canonical specialization `prod_multiWiener` to `MultiWienerSpace ι`).
3. **Brownian integrability, Itô integrals, and Lebesgue time integrals**: lifting
   `TauCeti.BrownianIntegrable`, `TauCeti.LocallyBrownianIntegrable`,
   `ProbabilityTheory.IsBrownianItoIntegral`, `itoIntegral`, `localItoIntegral`, multidimensional
   `indepMultiIto` / `multiLocalItoIntegral`, and pathwise `nnvolume`-integrability along
   `Prod.fst` and `Prod.snd`.
4. **Domain-authentic `[Nontrivial]` witnesses**: positive enlargement witnesses on
   `SingleWienerSpace × SingleWienerSpace` and `SingleWienerSpace × MultiWienerSpace (Fin 2)` and
   negative witnesses on `SingleWienerSpace × SingleWienerSpace`.

## Main declarations

* `MeasureTheory.Filtration`: `prod`, `prod_def`, `prod_apply`, `prod_apply_eq_sup`,
  `prod_fst_le`, `prod_snd_le`, `prod_mono`.
* `MeasureTheory`: `StronglyMeasurable.prod_fst`, `StronglyMeasurable.prod_snd`,
  `Adapted.prod_fst`, `Adapted.prod_snd`, `IsStronglyPredictable.prod_fst`,
  `IsStronglyPredictable.prod_snd`, `IsStoppingTime.prod_fst`, `IsStoppingTime.prod_snd`,
  `condExp_prod_fst`, `condExp_prod_snd`, `Martingale.prod_fst`, `Martingale.prod_snd`,
  `integral_prod_fst`, `integral_prod_snd`, `integral_timeMeasure_prod_fst`,
  `integral_timeMeasure_prod_snd`.
* `ProbabilityTheory`: `Indep.prod`, `iIndep.prod_sumElim`, `iIndepFun.prod_sumElim`,
  `iIndep.prod_fst`, `iIndep.prod_snd`, `iIndepFun.prod_fst`, `iIndepFun.prod_snd`,
  `IsPreBrownianReal.prod_fst`, `IsPreBrownianReal.prod_snd`,
  `IsFilteredIndepPreBrownian.prod`, `IsFilteredIndepPreBrownian.prod_fst`,
  `IsFilteredIndepPreBrownian.prod_snd`, `IsFilteredIndepPreBrownian.prod_ae_continuous`,
  `IsFilteredIndepPreBrownian.prod_multiWiener`,
  `IsFilteredIndepPreBrownian.prod_multiWiener_ae_continuous`,
  `IsLocalizingSequence.prod_fst`, `IsLocalizingSequence.prod_snd`,
  `Indistinguishable.prod_fst`, `Indistinguishable.prod_snd`.
* `TauCeti.BrownianIntegrable`: `prod_fst`, `prod_snd`.
* `TauCeti.LocallyBrownianIntegrable`: `prod_fst`, `prod_snd`.
* `ProbabilityTheory.IsBrownianItoIntegral`: `prod_fst`, `prod_snd`.
* `TauCeti.Probability.IsFilteredPreBrownianReal`: `prod_fst`, `prod_snd`,
  `itoIntegral_prod_fst_indist`, `itoIntegral_prod_snd_indist`,
  `localItoIntegral_prod_fst_indist`, `localItoIntegral_prod_snd_indist`.
* `ProbabilityTheory`: `ae_integrableOn_Iic_prod_fst`, `ae_integrableOn_Iic_prod_snd`,
  `ae_integrableOn_Ioc_prod_fst`, `ae_integrableOn_Ioc_prod_snd`,
  `indepMultiIto_prod_fst_indist`, `indepMultiIto_prod_snd_indist`,
  `indepMultiIto_prod_sumElim_indist`, `multiLocalItoIntegral_prod_fst_indist`,
  `multiLocalItoIntegral_prod_snd_indist`, `multiLocalItoIntegral_prod_sumElim_indist`,
  `exists_nontrivial_productExtension_witness`, `exists_productExtension_negative_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Product filtrations, predictability, conditional expectations, and martingales -/

namespace MeasureTheory

namespace Filtration

section ProdFiltration

variable {I Ω₁ Ω₂ : Type*} [Preorder I] {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}

/-- The product filtration `(ℱ₁.prod ℱ₂) t = (ℱ₁ t).prod (ℱ₂ t)` on `Ω₁ × Ω₂`, equal at each
time `t` to `(ℱ₁ t).comap Prod.fst ⊔ (ℱ₂ t).comap Prod.snd`. -/
def prod (ℱ₁ : Filtration I mΩ₁) (ℱ₂ : Filtration I mΩ₂) :
    Filtration I (mΩ₁.prod mΩ₂) where
  seq t := (ℱ₁ t).prod (ℱ₂ t)
  mono' _ _ hst := MeasurableSpace.prod_mono (ℱ₁.mono hst) (ℱ₂.mono hst)
  le' t := MeasurableSpace.prod_mono (ℱ₁.le t) (ℱ₂.le t)

/-- Definitional unfolding of `MeasureTheory.Filtration.prod`. -/
theorem prod_def (ℱ₁ : Filtration I mΩ₁) (ℱ₂ : Filtration I mΩ₂) :
    ℱ₁.prod ℱ₂ = ⟨fun t ↦ (ℱ₁ t).prod (ℱ₂ t),
      fun _ _ hst ↦ MeasurableSpace.prod_mono (ℱ₁.mono hst) (ℱ₂.mono hst),
      fun t ↦ MeasurableSpace.prod_mono (ℱ₁.le t) (ℱ₂.le t)⟩ := by rfl

/-- Evaluation of `ℱ₁.prod ℱ₂` at time `t`. -/
@[simp, grind =]
theorem prod_apply (ℱ₁ : Filtration I mΩ₁) (ℱ₂ : Filtration I mΩ₂) (t : I) :
    (ℱ₁.prod ℱ₂) t = (ℱ₁ t).prod (ℱ₂ t) := by rfl

/-- Supremum-of-comaps representation of `(ℱ₁.prod ℱ₂) t`. -/
theorem prod_apply_eq_sup (ℱ₁ : Filtration I mΩ₁) (ℱ₂ : Filtration I mΩ₂) (t : I) :
    (ℱ₁.prod ℱ₂) t = (ℱ₁ t).comap Prod.fst ⊔ (ℱ₂ t).comap Prod.snd := by rfl

/-- Pullback of `ℱ₁ t` along `Prod.fst` is contained in `(ℱ₁.prod ℱ₂) t`. -/
theorem prod_fst_le (ℱ₁ : Filtration I mΩ₁) (ℱ₂ : Filtration I mΩ₂) (t : I) :
    (ℱ₁ t).comap Prod.fst ≤ (ℱ₁.prod ℱ₂) t := by
  rw [prod_apply_eq_sup]; exact le_sup_left

/-- Pullback of `ℱ₂ t` along `Prod.snd` is contained in `(ℱ₁.prod ℱ₂) t`. -/
theorem prod_snd_le (ℱ₁ : Filtration I mΩ₁) (ℱ₂ : Filtration I mΩ₂) (t : I) :
    (ℱ₂ t).comap Prod.snd ≤ (ℱ₁.prod ℱ₂) t := by
  rw [prod_apply_eq_sup]; exact le_sup_right

/-- Monotonicity of `MeasureTheory.Filtration.prod` in both filtrations. -/
theorem prod_mono {ℱ₁ ℱ₁' : Filtration I mΩ₁} {ℱ₂ ℱ₂' : Filtration I mΩ₂}
    (h₁ : ℱ₁ ≤ ℱ₁') (h₂ : ℱ₂ ≤ ℱ₂') : ℱ₁.prod ℱ₂ ≤ ℱ₁'.prod ℱ₂' := fun t ↦ by
  simp only [prod_apply]
  exact MeasurableSpace.prod_mono (h₁ t) (h₂ t)

end ProdFiltration

end Filtration

section LiftingMeasurability

variable {I Ω₁ Ω₂ E : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}

/-- Lifting `StronglyMeasurable` functions along `Prod.fst` to a product `σ`-algebra. -/
theorem StronglyMeasurable.prod_fst [TopologicalSpace E]
    {m₁ : MeasurableSpace Ω₁} (m₂ : MeasurableSpace Ω₂) {f : Ω₁ → E}
    (hf : StronglyMeasurable[m₁] f) :
    StronglyMeasurable[m₁.prod m₂] (fun p : Ω₁ × Ω₂ ↦ f p.1) := by
  let _ := m₁; let _ := m₂; exact hf.comp_measurable measurable_fst

/-- Lifting `StronglyMeasurable` functions along `Prod.snd` to a product `σ`-algebra. -/
theorem StronglyMeasurable.prod_snd [TopologicalSpace E]
    (m₁ : MeasurableSpace Ω₁) {m₂ : MeasurableSpace Ω₂} {g : Ω₂ → E}
    (hg : StronglyMeasurable[m₂] g) :
    StronglyMeasurable[m₁.prod m₂] (fun p : Ω₁ × Ω₂ ↦ g p.2) := by
  let _ := m₁; let _ := m₂; exact hg.comp_measurable measurable_snd

/-- Lifting an `ℱ₁`-adapted process along `Prod.fst` to `ℱ₁.prod ℱ₂`. -/
theorem Adapted.prod_fst [Preorder I] [MeasurableSpace E]
    {ℱ₁ : Filtration I mΩ₁} (ℱ₂ : Filtration I mΩ₂) {X : I → Ω₁ → E}
    (hX : Adapted ℱ₁ X) : Adapted (ℱ₁.prod ℱ₂) (fun t p ↦ X t p.1) := fun t ↦ by
  rw [Filtration.prod_apply]; let _ := ℱ₁ t; let _ := ℱ₂ t; exact (hX t).comp measurable_fst

/-- Lifting an `ℱ₂`-adapted process along `Prod.snd` to `ℱ₁.prod ℱ₂`. -/
theorem Adapted.prod_snd [Preorder I] [MeasurableSpace E]
    (ℱ₁ : Filtration I mΩ₁) {ℱ₂ : Filtration I mΩ₂} {Y : I → Ω₂ → E}
    (hY : Adapted ℱ₂ Y) : Adapted (ℱ₁.prod ℱ₂) (fun t p ↦ Y t p.2) := fun t ↦ by
  rw [Filtration.prod_apply]; let _ := ℱ₁ t; let _ := ℱ₂ t; exact (hY t).comp measurable_snd

/-- Lifting an `ℱ₁`-strongly adapted process along `Prod.fst` to `ℱ₁.prod ℱ₂`. -/
theorem StronglyAdapted.prod_fst [Preorder I] [TopologicalSpace E]
    {ℱ₁ : Filtration I mΩ₁} (ℱ₂ : Filtration I mΩ₂) {X : I → Ω₁ → E}
    (hX : StronglyAdapted ℱ₁ X) : StronglyAdapted (ℱ₁.prod ℱ₂) (fun t p ↦ X t p.1) :=
  fun t ↦ by rw [Filtration.prod_apply]; exact (hX t).prod_fst (ℱ₂ t)

/-- Lifting an `ℱ₂`-strongly adapted process along `Prod.snd` to `ℱ₁.prod ℱ₂`. -/
theorem StronglyAdapted.prod_snd [Preorder I] [TopologicalSpace E]
    (ℱ₁ : Filtration I mΩ₁) {ℱ₂ : Filtration I mΩ₂} {Y : I → Ω₂ → E}
    (hY : StronglyAdapted ℱ₂ Y) : StronglyAdapted (ℱ₁.prod ℱ₂) (fun t p ↦ Y t p.2) :=
  fun t ↦ by rw [Filtration.prod_apply]; exact (hY t).prod_snd (ℱ₁ t)

private lemma measurable_predictable_fst [Preorder I] [OrderBot I]
    (ℱ₁ : Filtration I mΩ₁) (ℱ₂ : Filtration I mΩ₂) :
    @Measurable (I × Ω₁ × Ω₂) (I × Ω₁) (ℱ₁.prod ℱ₂).predictable ℱ₁.predictable
      (fun p ↦ (p.1, p.2.1)) := by
  rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
  refine measurableSpace_le_predictable_of_measurableSet (fun A hA ↦ ?_) (fun i A hA ↦ ?_)
  · rw [MeasurableSpace.map_def, show (fun p : I × Ω₁ × Ω₂ ↦ (p.1, p.2.1)) ⁻¹' ({⊥} ×ˢ A) =
      {⊥} ×ˢ (A ×ˢ Set.univ) by ext p; simp]
    refine MeasurableSpace.measurableSet_generateFrom <| Or.inl ⟨A ×ˢ Set.univ, ?_, rfl⟩
    rw [Filtration.prod_apply]
    exact @MeasurableSet.prod _ _ (ℱ₁ ⊥) (ℱ₂ ⊥) _ _ hA MeasurableSet.univ
  · rw [MeasurableSpace.map_def, show (fun p : I × Ω₁ × Ω₂ ↦ (p.1, p.2.1)) ⁻¹' (Set.Ioi i ×ˢ A) =
      Set.Ioi i ×ˢ (A ×ˢ Set.univ) by ext p; simp]
    refine MeasurableSpace.measurableSet_generateFrom <| Or.inr ⟨i, A ×ˢ Set.univ, ?_, rfl⟩
    rw [Filtration.prod_apply]
    exact @MeasurableSet.prod _ _ (ℱ₁ i) (ℱ₂ i) _ _ hA MeasurableSet.univ

private lemma measurable_predictable_snd [Preorder I] [OrderBot I]
    (ℱ₁ : Filtration I mΩ₁) (ℱ₂ : Filtration I mΩ₂) :
    @Measurable (I × Ω₁ × Ω₂) (I × Ω₂) (ℱ₁.prod ℱ₂).predictable ℱ₂.predictable
      (fun p ↦ (p.1, p.2.2)) := by
  rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
  refine measurableSpace_le_predictable_of_measurableSet (fun B hB ↦ ?_) (fun i B hB ↦ ?_)
  · rw [MeasurableSpace.map_def, show (fun p : I × Ω₁ × Ω₂ ↦ (p.1, p.2.2)) ⁻¹' ({⊥} ×ˢ B) =
      {⊥} ×ˢ (Set.univ ×ˢ B) by ext p; simp]
    refine MeasurableSpace.measurableSet_generateFrom <| Or.inl ⟨Set.univ ×ˢ B, ?_, rfl⟩
    rw [Filtration.prod_apply]
    exact @MeasurableSet.prod _ _ (ℱ₁ ⊥) (ℱ₂ ⊥) _ _ MeasurableSet.univ hB
  · rw [MeasurableSpace.map_def, show (fun p : I × Ω₁ × Ω₂ ↦ (p.1, p.2.2)) ⁻¹' (Set.Ioi i ×ˢ B) =
      Set.Ioi i ×ˢ (Set.univ ×ˢ B) by ext p; simp]
    refine MeasurableSpace.measurableSet_generateFrom <| Or.inr ⟨i, Set.univ ×ˢ B, ?_, rfl⟩
    rw [Filtration.prod_apply]
    exact @MeasurableSet.prod _ _ (ℱ₁ i) (ℱ₂ i) _ _ MeasurableSet.univ hB

/-- Lifting a strongly predictable process along `Prod.fst` to `ℱ₁.prod ℱ₂`. -/
theorem IsStronglyPredictable.prod_fst [Preorder I] [OrderBot I] [TopologicalSpace E]
    {ℱ₁ : Filtration I mΩ₁} (ℱ₂ : Filtration I mΩ₂) {H : I → Ω₁ → E}
    (hH : IsStronglyPredictable ℱ₁ H) :
    IsStronglyPredictable (ℱ₁.prod ℱ₂) (fun t p ↦ H t p.1) := by
  let _ : MeasurableSpace (I × Ω₁ × Ω₂) := (ℱ₁.prod ℱ₂).predictable
  let _ : MeasurableSpace (I × Ω₁) := ℱ₁.predictable
  exact hH.comp_measurable (measurable_predictable_fst ℱ₁ ℱ₂)

/-- Lifting a strongly predictable process along `Prod.snd` to `ℱ₁.prod ℱ₂`. -/
theorem IsStronglyPredictable.prod_snd [Preorder I] [OrderBot I] [TopologicalSpace E]
    (ℱ₁ : Filtration I mΩ₁) {ℱ₂ : Filtration I mΩ₂} {K : I → Ω₂ → E}
    (hK : IsStronglyPredictable ℱ₂ K) :
    IsStronglyPredictable (ℱ₁.prod ℱ₂) (fun t p ↦ K t p.2) := by
  let _ : MeasurableSpace (I × Ω₁ × Ω₂) := (ℱ₁.prod ℱ₂).predictable
  let _ : MeasurableSpace (I × Ω₂) := ℱ₂.predictable
  exact hK.comp_measurable (measurable_predictable_snd ℱ₁ ℱ₂)

/-- Lifting an `ℱ₁`-stopping time along `Prod.fst` to `ℱ₁.prod ℱ₂`. -/
theorem IsStoppingTime.prod_fst [Preorder I]
    {ℱ₁ : Filtration I mΩ₁} (ℱ₂ : Filtration I mΩ₂) {τ : Ω₁ → WithTop I}
    (hτ : IsStoppingTime ℱ₁ τ) :
    IsStoppingTime (ℱ₁.prod ℱ₂) (fun p ↦ τ p.1) := fun t ↦ by
  rw [show {p : Ω₁ × Ω₂ | τ p.1 ≤ (t : WithTop I)} = {ω₁ | τ ω₁ ≤ t} ×ˢ Set.univ by ext p; simp,
    Filtration.prod_apply]
  exact @MeasurableSet.prod _ _ (ℱ₁ t) (ℱ₂ t) _ _ (hτ t) MeasurableSet.univ

/-- Lifting an `ℱ₂`-stopping time along `Prod.snd` to `ℱ₁.prod ℱ₂`. -/
theorem IsStoppingTime.prod_snd [Preorder I]
    (ℱ₁ : Filtration I mΩ₁) {ℱ₂ : Filtration I mΩ₂} {σ : Ω₂ → WithTop I}
    (hσ : IsStoppingTime ℱ₂ σ) :
    IsStoppingTime (ℱ₁.prod ℱ₂) (fun p ↦ σ p.2) := fun t ↦ by
  rw [show {p : Ω₁ × Ω₂ | σ p.2 ≤ (t : WithTop I)} = Set.univ ×ˢ {ω₂ | σ ω₂ ≤ t} by ext p; simp,
    Filtration.prod_apply]
  exact @MeasurableSet.prod _ _ (ℱ₁ t) (ℱ₂ t) _ _ MeasurableSet.univ (hσ t)

end LiftingMeasurability

section CondExpAndMartingale

private lemma setIntegral_eq_of_prod_rect {Ω₁ Ω₂ E : Type*}
    {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hm₁ : m₁ ≤ mΩ₁) (hm₂ : m₂ ≤ mΩ₂)
    {f g : Ω₁ × Ω₂ → E} (hf : Integrable f (P₁.prod P₂)) (hg : Integrable g (P₁.prod P₂))
    (hrect : ∀ A B, MeasurableSet[m₁] A → MeasurableSet[m₂] B →
      ∫ p in A ×ˢ B, f p ∂(P₁.prod P₂) = ∫ p in A ×ˢ B, g p ∂(P₁.prod P₂)) :
    ∀ S, MeasurableSet[m₁.prod m₂] S →
      ∫ p in S, f p ∂(P₁.prod P₂) = ∫ p in S, g p ∂(P₁.prod P₂) := by
  have huniv : ∫ p, f p ∂(P₁.prod P₂) = ∫ p, g p ∂(P₁.prod P₂) := by
    simpa only [Set.univ_prod_univ, setIntegral_univ] using
      hrect Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
  refine @MeasurableSpace.induction_on_inter (Ω₁ × Ω₂) (m₁.prod m₂)
    (fun T _ ↦ ∫ p in T, f p ∂(P₁.prod P₂) = ∫ p in T, g p ∂(P₁.prod P₂)) _
    (@generateFrom_prod Ω₁ Ω₂ m₁ m₂).symm (@isPiSystem_prod Ω₁ Ω₂ m₁ m₂)
    (by simp only [Measure.restrict_empty, integral_zero_measure])
    (by rintro _ ⟨A, hA, B, hB, rfl⟩; exact hrect A B hA hB)
    (fun T hT hTeq ↦ by
      have hTm : MeasurableSet T := MeasurableSpace.prod_mono hm₁ hm₂ T hT
      have h1 := integral_add_compl hTm hf
      have h2 := integral_add_compl hTm hg
      rw [← huniv, ← h1, hTeq] at h2
      exact (add_left_cancel h2).symm)
    (fun T_seq hdisj hTm hT ↦
      (hasSum_integral_iUnion (fun i ↦ MeasurableSpace.prod_mono hm₁ hm₂ _ (hTm i))
        hdisj hf.integrableOn).unique <|
        (funext hT :
          (fun i ↦ ∫ p in T_seq i, f p ∂(P₁.prod P₂)) =
            fun i ↦ ∫ p in T_seq i, g p ∂(P₁.prod P₂)) ▸
          hasSum_integral_iUnion (fun i ↦ MeasurableSpace.prod_mono hm₁ hm₂ _ (hTm i))
            hdisj hg.integrableOn)

variable {I Ω₁ Ω₂ E : Type*}

/-- Product conditional expectation compatibility along `Prod.fst`: for finite measures `P₁, P₂`,
the conditional expectation of `p ↦ f p.1` given `m₁.prod m₂` equals `p ↦ P₁[f | m₁] p.1`. -/
theorem condExp_prod_fst {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsFiniteMeasure P₁] [IsFiniteMeasure P₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hm₁ : m₁ ≤ mΩ₁) (hm₂ : m₂ ≤ mΩ₂) {f : Ω₁ → E} (hf : Integrable f P₁) :
    (P₁.prod P₂)[fun p ↦ f p.1 | m₁.prod m₂] =ᵐ[P₁.prod P₂] fun p ↦ P₁[f | m₁] p.1 := by
  have hm : m₁.prod m₂ ≤ mΩ₁.prod mΩ₂ := MeasurableSpace.prod_mono hm₁ hm₂
  have hf' : Integrable (fun p : Ω₁ × Ω₂ ↦ f p.1) (P₁.prod P₂) := hf.comp_fst P₂
  have hg : StronglyMeasurable[m₁.prod m₂] (fun p : Ω₁ × Ω₂ ↦ P₁[f | m₁] p.1) :=
    stronglyMeasurable_condExp.prod_fst m₂
  have hg_int : Integrable (fun p : Ω₁ × Ω₂ ↦ P₁[f | m₁] p.1) (P₁.prod P₂) :=
    integrable_condExp.comp_fst P₂
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf' (fun _ _ _ ↦ hg_int.integrableOn)
    (fun S hS _ ↦ ?_) hg.aestronglyMeasurable).symm
  refine setIntegral_eq_of_prod_rect hm₁ hm₂ hg_int hf' (fun A B hA _ ↦ ?_) S hS
  rw [← Measure.prod_restrict, integral_fun_fst, integral_fun_fst, setIntegral_condExp hm₁ hf hA]

/-- Product conditional expectation compatibility along `Prod.snd`: for finite measures `P₁, P₂`,
the conditional expectation of `p ↦ g p.2` given `m₁.prod m₂` equals `p ↦ P₂[g | m₂] p.2`. -/
theorem condExp_prod_snd {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsFiniteMeasure P₁] [IsFiniteMeasure P₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hm₁ : m₁ ≤ mΩ₁) (hm₂ : m₂ ≤ mΩ₂) {g : Ω₂ → E} (hg : Integrable g P₂) :
    (P₁.prod P₂)[fun p ↦ g p.2 | m₁.prod m₂] =ᵐ[P₁.prod P₂] fun p ↦ P₂[g | m₂] p.2 := by
  have hm : m₁.prod m₂ ≤ mΩ₁.prod mΩ₂ := MeasurableSpace.prod_mono hm₁ hm₂
  have hg' : Integrable (fun p : Ω₁ × Ω₂ ↦ g p.2) (P₁.prod P₂) := hg.comp_snd P₁
  have hk : StronglyMeasurable[m₁.prod m₂] (fun p : Ω₁ × Ω₂ ↦ P₂[g | m₂] p.2) :=
    stronglyMeasurable_condExp.prod_snd m₁
  have hk_int : Integrable (fun p : Ω₁ × Ω₂ ↦ P₂[g | m₂] p.2) (P₁.prod P₂) :=
    integrable_condExp.comp_snd P₁
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hg' (fun _ _ _ ↦ hk_int.integrableOn)
    (fun S hS _ ↦ ?_) hk.aestronglyMeasurable).symm
  refine setIntegral_eq_of_prod_rect hm₁ hm₂ hk_int hg' (fun A B _ hB ↦ ?_) S hS
  rw [← Measure.prod_restrict, integral_fun_snd, integral_fun_snd, setIntegral_condExp hm₂ hg hB]

variable [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
  {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lifting an `(ℱ₁, P₁)`-martingale along `Prod.fst` to `(ℱ₁.prod ℱ₂, P₁.prod P₂)`. -/
theorem Martingale.prod_fst [Preorder I] [CompleteSpace E]
    [IsFiniteMeasure P₁] [IsFiniteMeasure P₂]
    {ℱ₁ : Filtration I mΩ₁} (ℱ₂ : Filtration I mΩ₂) {M : I → Ω₁ → E}
    (hM : Martingale M ℱ₁ P₁) :
    Martingale (fun t p ↦ M t p.1) (ℱ₁.prod ℱ₂) (P₁.prod P₂) := by
  refine ⟨hM.stronglyAdapted.prod_fst ℱ₂, fun i j hij ↦ ?_⟩
  rw [Filtration.prod_apply]
  exact (condExp_prod_fst (ℱ₁.le i) (ℱ₂.le i) (hM.integrable j)).trans
    (Measure.quasiMeasurePreserving_fst.ae_eq_comp (hM.condExp_ae_eq hij))

/-- Lifting an `(ℱ₂, P₂)`-martingale along `Prod.snd` to `(ℱ₁.prod ℱ₂, P₁.prod P₂)`. -/
theorem Martingale.prod_snd [Preorder I] [CompleteSpace E]
    [IsFiniteMeasure P₁] [IsFiniteMeasure P₂]
    (ℱ₁ : Filtration I mΩ₁) {ℱ₂ : Filtration I mΩ₂} {N : I → Ω₂ → E}
    (hN : Martingale N ℱ₂ P₂) :
    Martingale (fun t p ↦ N t p.2) (ℱ₁.prod ℱ₂) (P₁.prod P₂) := by
  refine ⟨hN.stronglyAdapted.prod_snd ℱ₁, fun i j hij ↦ ?_⟩
  rw [Filtration.prod_apply]
  exact (condExp_prod_snd (ℱ₁.le i) (ℱ₂.le i) (hN.integrable j)).trans
    (Measure.quasiMeasurePreserving_snd.ae_eq_comp (hN.condExp_ae_eq hij))

/-- Product expectation invariance along `Prod.fst` when `P₂` is a probability measure. -/
theorem integral_prod_fst [SFinite P₁] [IsProbabilityMeasure P₂] (f : Ω₁ → E) :
    ∫ p, f p.1 ∂(P₁.prod P₂) = ∫ ω₁, f ω₁ ∂P₁ := by
  rw [integral_fun_fst, probReal_univ, one_smul]

/-- Product expectation invariance along `Prod.snd` when `P₁` is a probability measure. -/
theorem integral_prod_snd [IsProbabilityMeasure P₁] [SFinite P₂] (g : Ω₂ → E) :
    ∫ p, g p.2 ∂(P₁.prod P₂) = ∫ ω₂, g ω₂ ∂P₂ := by
  rw [integral_fun_snd, probReal_univ, one_smul]

/-- Time-product expectation invariance along `Prod.fst` for
`(timeMeasure T).prod (P₁.prod P₂)`. -/
theorem integral_timeMeasure_prod_fst [SFinite P₁] [IsProbabilityMeasure P₂]
    (T : ℝ≥0) (H : ℝ≥0 → Ω₁ → E) :
    ∫ q, H q.1 q.2.1 ∂((timeMeasure T).prod (P₁.prod P₂)) =
      ∫ q, H q.1 q.2 ∂((timeMeasure T).prod P₁) := by
  have hmp : MeasurePreserving MeasurableEquiv.prodAssoc
      (((timeMeasure T).prod P₁).prod P₂) ((timeMeasure T).prod (P₁.prod P₂)) :=
    ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  rw [← hmp.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding]
  change ∫ x : (ℝ≥0 × Ω₁) × Ω₂, H x.1.1 x.1.2 ∂(((timeMeasure T).prod P₁).prod P₂) = _
  exact integral_prod_fst (P₁ := (timeMeasure T).prod P₁) (P₂ := P₂)
    (fun q : ℝ≥0 × Ω₁ ↦ H q.1 q.2)

/-- Time-product expectation invariance along `Prod.snd` for
`(timeMeasure T).prod (P₁.prod P₂)`. -/
theorem integral_timeMeasure_prod_snd [IsProbabilityMeasure P₁] [SFinite P₂]
    (T : ℝ≥0) (K : ℝ≥0 → Ω₂ → E) :
    ∫ q, K q.1 q.2.2 ∂((timeMeasure T).prod (P₁.prod P₂)) =
      ∫ q, K q.1 q.2 ∂((timeMeasure T).prod P₂) := by
  let e : (ℝ≥0 × Ω₁ × Ω₂) ≃ᵐ (ℝ≥0 × Ω₂ × Ω₁) :=
    (MeasurableEquiv.refl ℝ≥0).prodCongr MeasurableEquiv.prodComm
  have hmp : MeasurePreserving e
      ((timeMeasure T).prod (P₁.prod P₂)) ((timeMeasure T).prod (P₂.prod P₁)) := by
    change MeasurePreserving (Prod.map id Prod.swap)
      ((timeMeasure T).prod (P₁.prod P₂)) ((timeMeasure T).prod (P₂.prod P₁))
    exact (MeasurePreserving.id _).prod Measure.measurePreserving_swap
  rw [← integral_timeMeasure_prod_fst (P₁ := P₂) (P₂ := P₁) T K,
    ← hmp.integral_comp e.measurableEmbedding]
  rfl

end CondExpAndMartingale

end MeasureTheory

/-! ### 2. Independence and filtered Brownian enlargement -/

namespace ProbabilityTheory

section IndependenceProd

/-- Binary independence on product spaces: if `(m₁, n₁)` are `P₁`-independent and `(m₂, n₂)` are
`P₂`-independent, then `m₁.prod m₂` and `n₁.prod n₂` are `(P₁.prod P₂)`-independent. -/
theorem Indep.prod {Ω₁ Ω₂ : Type*} {m₁ n₁ : MeasurableSpace Ω₁} {m₂ n₂ : MeasurableSpace Ω₂}
    [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsZeroOrProbabilityMeasure P₁] [IsZeroOrProbabilityMeasure P₂]
    (hm₁ : m₁ ≤ mΩ₁) (hn₁ : n₁ ≤ mΩ₁) (hm₂ : m₂ ≤ mΩ₂) (hn₂ : n₂ ≤ mΩ₂)
    (h₁ : Indep m₁ n₁ P₁) (h₂ : Indep m₂ n₂ P₂) :
    Indep (m₁.prod m₂) (n₁.prod n₂) (P₁.prod P₂) := by
  have : IsZeroOrProbabilityMeasure (P₁.prod P₂) := by
    rw [isZeroOrProbabilityMeasure_iff, ← Set.univ_prod_univ, Measure.prod_prod]
    rcases isZeroOrProbabilityMeasure_iff.mp ‹IsZeroOrProbabilityMeasure P₁› with hP₁ | hP₁ <;>
      rcases isZeroOrProbabilityMeasure_iff.mp ‹IsZeroOrProbabilityMeasure P₂› with hP₂ | hP₂ <;>
      simp [hP₁, hP₂]
  refine IndepSets.indep (MeasurableSpace.prod_mono hm₁ hm₂)
    (MeasurableSpace.prod_mono hn₁ hn₂)
    (@isPiSystem_prod Ω₁ Ω₂ m₁ m₂) (@isPiSystem_prod Ω₁ Ω₂ n₁ n₂)
    (@generateFrom_prod Ω₁ Ω₂ m₁ m₂).symm (@generateFrom_prod Ω₁ Ω₂ n₁ n₂).symm ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨A₁, hA₁, A₂, hA₂, rfl⟩ ⟨B₁, hB₁, B₂, hB₂, rfl⟩
  rw [Set.prod_inter_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    (Indep_iff _ _ _).mp h₁ A₁ B₁ hA₁ hB₁, (Indep_iff _ _ _).mp h₂ A₂ B₂ hA₂ hB₂]
  ring

variable {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
  {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}

/-- Mutual independence of a `Sum.elim` family of lifted `σ`-algebras on `(Ω₁ × Ω₂, P₁.prod P₂)`
over unrestricted index types `κ₁, κ₂`. -/
theorem iIndep.prod_sumElim {κ₁ κ₂ : Type*}
    {m₁ : κ₁ → MeasurableSpace Ω₁} {m₂ : κ₂ → MeasurableSpace Ω₂}
    (h₁ : iIndep m₁ P₁) (h₂ : iIndep m₂ P₂) :
    iIndep (Sum.elim (fun k ↦ (m₁ k).comap Prod.fst) (fun i ↦ (m₂ i).comap Prod.snd))
      (P₁.prod P₂) := by
  classical
  have := h₁.isProbabilityMeasure
  have := h₂.isProbabilityMeasure
  rw [iIndep_iff]
  intro S F hF
  let S₁ : Finset κ₁ := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₂ : Finset κ₂ := S.preimage Sum.inr Sum.inr_injective.injOn
  have hmem₁ : ∀ k ∈ S₁, ∃ A : Set Ω₁, MeasurableSet[m₁ k] A ∧ Prod.fst ⁻¹' A = F (Sum.inl k) :=
    fun k hk ↦ hF (Sum.inl k) (Finset.mem_preimage.mp hk)
  have hmem₂ : ∀ i ∈ S₂, ∃ B : Set Ω₂, MeasurableSet[m₂ i] B ∧ Prod.snd ⁻¹' B = F (Sum.inr i) :=
    fun i hi ↦ hF (Sum.inr i) (Finset.mem_preimage.mp hi)
  choose A hAm hAeq using hmem₁
  choose B hBm hBeq using hmem₂
  let A' : κ₁ → Set Ω₁ := fun k ↦ if hk : k ∈ S₁ then A k hk else Set.univ
  let B' : κ₂ → Set Ω₂ := fun i ↦ if hi : i ∈ S₂ then B i hi else Set.univ
  have hA'm : ∀ k ∈ S₁, MeasurableSet[m₁ k] (A' k) := fun k hk ↦ by
    simp only [A', dite_eq_left hk]; exact hAm k hk
  have hB'm : ∀ i ∈ S₂, MeasurableSet[m₂ i] (B' i) := fun i hi ↦ by
    simp only [B', dite_eq_left hi]; exact hBm i hi
  have hA'eq : ∀ k ∈ S₁, F (Sum.inl k) = A' k ×ˢ Set.univ := fun k hk ↦ by
    simp only [A', dite_eq_left hk, ← hAeq k hk]; ext p; simp
  have hB'eq : ∀ i ∈ S₂, F (Sum.inr i) = Set.univ ×ˢ B' i := fun i hi ↦ by
    simp only [B', dite_eq_left hi, ← hBeq i hi]; ext p; simp
  have hinter : (⋂ x ∈ S, F x) = (⋂ k ∈ S₁, A' k) ×ˢ (⋂ i ∈ S₂, B' i) := by
    ext ⟨ω₁, ω₂⟩
    simp only [Set.mem_iInter, Set.mem_prod]
    constructor
    · intro hp
      exact ⟨fun k hk ↦ by simpa [hA'eq k hk] using hp (Sum.inl k) (Finset.mem_preimage.mp hk),
        fun i hi ↦ by simpa [hB'eq i hi] using hp (Sum.inr i) (Finset.mem_preimage.mp hi)⟩
    · rintro ⟨hω₁, hω₂⟩ (k | i) hx
      · rw [hA'eq k (Finset.mem_preimage.mpr hx)]
        exact ⟨hω₁ k (Finset.mem_preimage.mpr hx), Set.mem_univ _⟩
      · rw [hB'eq i (Finset.mem_preimage.mpr hx)]
        exact ⟨Set.mem_univ _, hω₂ i (Finset.mem_preimage.mpr hx)⟩
  have hS_eq : S = (S₁.image Sum.inl) ∪ (S₂.image Sum.inr) := by
    ext (k | i) <;> simp [S₁, S₂]
  have hdisj : Disjoint (S₁.image Sum.inl) (S₂.image Sum.inr) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨_, _, h⟩
      cases h
  rw [hinter, Measure.prod_prod, h₁.meas_biInter hA'm, h₂.meas_biInter hB'm, hS_eq,
    Finset.prod_union hdisj,
    Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl_injective h),
    Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr_injective h)]
  congr 1
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [hA'eq k hk, Measure.prod_prod, measure_univ, mul_one]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hB'eq i hi, Measure.prod_prod, measure_univ, one_mul]

/-- Mutual independence of a `Sum.elim` family of random variables along `Prod.fst` and `Prod.snd`
on `(Ω₁ × Ω₂, P₁.prod P₂)` over unrestricted index types `κ₁, κ₂`. -/
theorem iIndepFun.prod_sumElim {κ₁ κ₂ β : Type*} [MeasurableSpace β]
    {f₁ : κ₁ → Ω₁ → β} {f₂ : κ₂ → Ω₂ → β}
    (hf₁ : iIndepFun f₁ P₁) (hf₂ : iIndepFun f₂ P₂) :
    iIndepFun (Sum.elim (fun k p ↦ f₁ k p.1) (fun i p ↦ f₂ i p.2)) (P₁.prod P₂) := by
  rw [iIndepFun_iff_iIndep]
  convert iIndep.prod_sumElim hf₁.iIndep hf₂.iIndep using 1
  funext x; cases x <;> exact MeasurableSpace.comap_comp.symm

/-- Lifting an `iIndep` family of `σ`-algebras along `Prod.fst` to `P₁.prod P₂`. -/
theorem iIndep.prod_fst {κ : Type*} [IsProbabilityMeasure P₂]
    {m₁ : κ → MeasurableSpace Ω₁} (h₁ : iIndep m₁ P₁) :
    iIndep (fun k ↦ (m₁ k).comap Prod.fst) (P₁.prod P₂) := by
  classical
  have := h₁.isProbabilityMeasure
  rw [iIndep_iff]
  intro S F hF
  have hmem : ∀ k ∈ S, ∃ A : Set Ω₁, MeasurableSet[m₁ k] A ∧ Prod.fst ⁻¹' A = F k :=
    fun k hk ↦ hF k hk
  choose A hAm hAeq using hmem
  let A' : κ → Set Ω₁ := fun k ↦ if hk : k ∈ S then A k hk else Set.univ
  have hA'm : ∀ k ∈ S, MeasurableSet[m₁ k] (A' k) := fun k hk ↦ by
    simp only [A', dite_eq_left hk]; exact hAm k hk
  have hA'eq : ∀ k ∈ S, F k = A' k ×ˢ Set.univ := fun k hk ↦ by
    simp only [A', dite_eq_left hk, ← hAeq k hk]; ext p; simp
  have hinter : (⋂ k ∈ S, F k) = (⋂ k ∈ S, A' k) ×ˢ Set.univ := by
    ext ⟨ω₁, ω₂⟩; simp only [Set.mem_iInter, Set.mem_prod, Set.mem_univ, and_true]
    exact ⟨fun hp k hk ↦ by simpa [hA'eq k hk] using hp k hk,
      fun hω k hk ↦ by rw [hA'eq k hk]; exact ⟨hω k hk, Set.mem_univ _⟩⟩
  rw [hinter, Measure.prod_prod, measure_univ, mul_one, h₁.meas_biInter hA'm]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [hA'eq k hk, Measure.prod_prod, measure_univ, mul_one]

/-- Lifting an `iIndep` family of `σ`-algebras along `Prod.snd` to `P₁.prod P₂`. -/
theorem iIndep.prod_snd {κ : Type*} [IsProbabilityMeasure P₁]
    {m₂ : κ → MeasurableSpace Ω₂} (h₂ : iIndep m₂ P₂) :
    iIndep (fun i ↦ (m₂ i).comap Prod.snd) (P₁.prod P₂) := by
  classical
  have := h₂.isProbabilityMeasure
  rw [iIndep_iff]
  intro S F hF
  have hmem : ∀ i ∈ S, ∃ B : Set Ω₂, MeasurableSet[m₂ i] B ∧ Prod.snd ⁻¹' B = F i :=
    fun i hi ↦ hF i hi
  choose B hBm hBeq using hmem
  let B' : κ → Set Ω₂ := fun i ↦ if hi : i ∈ S then B i hi else Set.univ
  have hB'm : ∀ i ∈ S, MeasurableSet[m₂ i] (B' i) := fun i hi ↦ by
    simp only [B', dite_eq_left hi]; exact hBm i hi
  have hB'eq : ∀ i ∈ S, F i = Set.univ ×ˢ B' i := fun i hi ↦ by
    simp only [B', dite_eq_left hi, ← hBeq i hi]; ext p; simp
  have hinter : (⋂ i ∈ S, F i) = Set.univ ×ˢ (⋂ i ∈ S, B' i) := by
    ext ⟨ω₁, ω₂⟩; simp only [Set.mem_iInter, Set.mem_prod, Set.mem_univ, true_and]
    exact ⟨fun hp i hi ↦ by simpa [hB'eq i hi] using hp i hi,
      fun hω i hi ↦ by rw [hB'eq i hi]; exact ⟨Set.mem_univ _, hω i hi⟩⟩
  rw [hinter, Measure.prod_prod, measure_univ, one_mul, h₂.meas_biInter hB'm]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [hB'eq i hi, Measure.prod_prod, measure_univ, one_mul]

/-- Lifting an `iIndepFun` family along `Prod.fst` to `P₁.prod P₂`. -/
theorem iIndepFun.prod_fst {κ : Type*} {β : κ → Type*} [∀ k, MeasurableSpace (β k)]
    [IsProbabilityMeasure P₂] {f₁ : ∀ k : κ, Ω₁ → β k} (hf₁ : iIndepFun f₁ P₁) :
    iIndepFun (fun k p ↦ f₁ k p.1) (P₁.prod P₂) := by
  rw [iIndepFun_iff_iIndep]
  convert hf₁.iIndep.prod_fst (P₂ := P₂) using 1
  funext k; exact MeasurableSpace.comap_comp.symm

/-- Lifting an `iIndepFun` family along `Prod.snd` to `P₁.prod P₂`. -/
theorem iIndepFun.prod_snd {κ : Type*} {β : κ → Type*} [∀ i, MeasurableSpace (β i)]
    [IsProbabilityMeasure P₁] {f₂ : ∀ i : κ, Ω₂ → β i} (hf₂ : iIndepFun f₂ P₂) :
    iIndepFun (fun i p ↦ f₂ i p.2) (P₁.prod P₂) := by
  rw [iIndepFun_iff_iIndep]
  convert hf₂.iIndep.prod_snd (P₁ := P₁) using 1
  funext i; exact MeasurableSpace.comap_comp.symm

end IndependenceProd

section BrownianEnlargement

variable {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
  {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}

/-- Lifting a pre-Brownian motion `W₁` along `Prod.fst` under `P₁.prod P₂`. -/
theorem IsPreBrownianReal.prod_fst (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    {W₁ : ℝ≥0 → Ω₁ → ℝ} (hW₁ : IsPreBrownianReal W₁ P₁) :
    IsPreBrownianReal (fun t p ↦ W₁ t p.1) (P₁.prod P₂) := by
  have := (hW₁.hasLaw ∅).isProbabilityMeasure
  exact ⟨fun I ↦ (hW₁.hasLaw I).comp (measurePreserving_fst (μ := P₁) (ν := P₂)).hasLaw⟩

/-- Lifting a pre-Brownian motion `W₂` along `Prod.snd` under `P₁.prod P₂`. -/
theorem IsPreBrownianReal.prod_snd (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
    {W₂ : ℝ≥0 → Ω₂ → ℝ} (hW₂ : IsPreBrownianReal W₂ P₂) :
    IsPreBrownianReal (fun t p ↦ W₂ t p.2) (P₁.prod P₂) := by
  have := (hW₂.hasLaw ∅).isProbabilityMeasure
  exact ⟨fun I ↦ (hW₂.hasLaw I).comp (measurePreserving_snd (μ := P₁) (ν := P₂)).hasLaw⟩

/-- Product enlargement of `IsFilteredIndepPreBrownian` across unrestricted index types
`κ₁, κ₂`. -/
theorem IsFilteredIndepPreBrownian.prod {κ₁ κ₂ : Type*}
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
    {W₁ : κ₁ → ℝ≥0 → Ω₁ → ℝ} {W₂ : κ₂ → ℝ≥0 → Ω₂ → ℝ}
    (hW₁ : IsFilteredIndepPreBrownian ℱ₁ W₁ P₁)
    (hW₂ : IsFilteredIndepPreBrownian ℱ₂ W₂ P₂) :
    IsFilteredIndepPreBrownian (ℱ₁.prod ℱ₂)
      (Sum.elim (fun k t p ↦ W₁ k t p.1) (fun i t p ↦ W₂ i t p.2)) (P₁.prod P₂) := by
  have := hW₁.isProbabilityMeasure
  have := hW₂.isProbabilityMeasure
  let W : κ₁ ⊕ κ₂ → ℝ≥0 → Ω₁ × Ω₂ → ℝ :=
    Sum.elim (fun k t p ↦ W₁ k t p.1) (fun i t p ↦ W₂ i t p.2)
  change IsFilteredIndepPreBrownian (ℱ₁.prod ℱ₂) W (P₁.prod P₂)
  refine ⟨inferInstance, ?_, ?_, fun s t hst ↦ ⟨?_, ?_⟩⟩
  · rintro (k | i)
    · exact (hW₁.2.1 k).prod_fst P₂
    · exact (hW₂.2.1 i).prod_snd P₁
  · rintro (k | i)
    · exact (hW₁.2.2.1 k).prod_fst ℱ₂
    · exact (hW₂.2.2.1 i).prod_snd ℱ₁
  · have heq : (fun x p ↦ W x t p - W x s p) =
        Sum.elim (fun k p ↦ W₁ k t p.1 - W₁ k s p.1)
          (fun i p ↦ W₂ i t p.2 - W₂ i s p.2) := by
      ext (k | i) p <;> rfl
    rw [heq]
    exact (hW₁.2.2.2 hst).1.prod_sumElim (hW₂.2.2.2 hst).1
  · have hm₁ : MeasurableSpace.comap (fun ω₁ (k : κ₁) ↦ W₁ k t ω₁ - W₁ k s ω₁) inferInstance ≤
        mΩ₁ := (Measurable.of_eval fun k ↦
      ((hW₁.2.2.1 k t).mono (ℱ₁.le t) le_rfl).sub
        ((hW₁.2.2.1 k s).mono (ℱ₁.le s) le_rfl)).comap_le
    have hm₂ : MeasurableSpace.comap (fun ω₂ (i : κ₂) ↦ W₂ i t ω₂ - W₂ i s ω₂) inferInstance ≤
        mΩ₂ := (Measurable.of_eval fun i ↦
      ((hW₂.2.2.1 i t).mono (ℱ₂.le t) le_rfl).sub
        ((hW₂.2.2.1 i s).mono (ℱ₂.le s) le_rfl)).comap_le
    let φ : (κ₁ → ℝ) × (κ₂ → ℝ) → (κ₁ ⊕ κ₂ → ℝ) := fun q ↦ Sum.elim q.1 q.2
    have hφ : Measurable φ := Measurable.of_eval fun x ↦ by
      cases x with
      | inl k => exact (measurable_pi_apply k).comp measurable_fst
      | inr i => exact (measurable_pi_apply i).comp measurable_snd
    have hvec : (fun (p : Ω₁ × Ω₂) (x : κ₁ ⊕ κ₂) ↦ W x t p - W x s p) =
        φ ∘ fun p ↦ (fun k ↦ W₁ k t p.1 - W₁ k s p.1,
          fun i ↦ W₂ i t p.2 - W₂ i s p.2) := by
      ext p (k | i) <;> rfl
    have hcomap : MeasurableSpace.comap (fun (p : Ω₁ × Ω₂) (x : κ₁ ⊕ κ₂) ↦
          W x t p - W x s p) inferInstance ≤
        (MeasurableSpace.comap (fun ω₁ (k : κ₁) ↦ W₁ k t ω₁ - W₁ k s ω₁) inferInstance).prod
          (MeasurableSpace.comap (fun ω₂ (i : κ₂) ↦ W₂ i t ω₂ - W₂ i s ω₂) inferInstance) := by
      rw [hvec, ← MeasurableSpace.comap_comp]
      refine (MeasurableSpace.comap_mono hφ.comap_le).trans ?_
      change MeasurableSpace.comap (fun p : Ω₁ × Ω₂ ↦ (fun k ↦ W₁ k t p.1 - W₁ k s p.1,
        fun i ↦ W₂ i t p.2 - W₂ i s p.2)) (MeasurableSpace.prod inferInstance inferInstance) ≤ _
      rw [MeasurableSpace.prod, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp,
        MeasurableSpace.comap_comp]
      exact sup_le
        (le_of_eq (by rw [MeasurableSpace.comap_comp]; rfl) |>.trans le_sup_left)
        (le_of_eq (by rw [MeasurableSpace.comap_comp]; rfl) |>.trans le_sup_right)
    have hInd := Indep.prod hm₁ (ℱ₁.le s) hm₂ (ℱ₂.le s) (hW₁.2.2.2 hst).2 (hW₂.2.2.2 hst).2
    rw [Filtration.prod_apply]
    exact indep_of_indep_of_le_left hInd hcomap

/-- Lifting an `IsFilteredIndepPreBrownian` family along `Prod.fst` to `ℱ₁.prod ℱ₂`. -/
theorem IsFilteredIndepPreBrownian.prod_fst {κ : Type*}
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} (ℱ₂ : Filtration ℝ≥0 mΩ₂) (P₂ : Measure Ω₂)
    [IsProbabilityMeasure P₂] {W₁ : κ → ℝ≥0 → Ω₁ → ℝ}
    (hW₁ : IsFilteredIndepPreBrownian ℱ₁ W₁ P₁) :
    IsFilteredIndepPreBrownian (ℱ₁.prod ℱ₂) (fun k t p ↦ W₁ k t p.1) (P₁.prod P₂) := by
  have := hW₁.isProbabilityMeasure
  refine ⟨inferInstance, fun k ↦ (hW₁.2.1 k).prod_fst P₂, fun k ↦ (hW₁.2.2.1 k).prod_fst ℱ₂,
    fun s t hst ↦ ⟨(hW₁.2.2.2 hst).1.prod_fst, ?_⟩⟩
  have hm₁ : MeasurableSpace.comap (fun ω₁ (k : κ) ↦ W₁ k t ω₁ - W₁ k s ω₁) inferInstance ≤
      mΩ₁ := (Measurable.of_eval fun k ↦
    ((hW₁.2.2.1 k t).mono (ℱ₁.le t) le_rfl).sub
      ((hW₁.2.2.1 k s).mono (ℱ₁.le s) le_rfl)).comap_le
  have hInd := Indep.prod hm₁ (ℱ₁.le s) bot_le (ℱ₂.le s)
    (hW₁.2.2.2 hst).2 (indep_bot_left (μ := P₂) (ℱ₂ s))
  rw [Filtration.prod_apply]
  refine indep_of_indep_of_le_left hInd ?_
  rw [show (fun (p : Ω₁ × Ω₂) (k : κ) ↦ W₁ k t p.1 - W₁ k s p.1) =
      (fun ω₁ k ↦ W₁ k t ω₁ - W₁ k s ω₁) ∘ Prod.fst from rfl,
    ← MeasurableSpace.comap_comp]
  exact le_sup_left

/-- Lifting an `IsFilteredIndepPreBrownian` family along `Prod.snd` to `ℱ₁.prod ℱ₂`. -/
theorem IsFilteredIndepPreBrownian.prod_snd {κ : Type*}
    (ℱ₁ : Filtration ℝ≥0 mΩ₁) {ℱ₂ : Filtration ℝ≥0 mΩ₂} (P₁ : Measure Ω₁)
    [IsProbabilityMeasure P₁] {W₂ : κ → ℝ≥0 → Ω₂ → ℝ}
    (hW₂ : IsFilteredIndepPreBrownian ℱ₂ W₂ P₂) :
    IsFilteredIndepPreBrownian (ℱ₁.prod ℱ₂) (fun i t p ↦ W₂ i t p.2) (P₁.prod P₂) := by
  have := hW₂.isProbabilityMeasure
  refine ⟨inferInstance, fun i ↦ (hW₂.2.1 i).prod_snd P₁, fun i ↦ (hW₂.2.2.1 i).prod_snd ℱ₁,
    fun s t hst ↦ ⟨(hW₂.2.2.2 hst).1.prod_snd, ?_⟩⟩
  have hm₂ : MeasurableSpace.comap (fun ω₂ (i : κ) ↦ W₂ i t ω₂ - W₂ i s ω₂) inferInstance ≤
      mΩ₂ := (Measurable.of_eval fun i ↦
    ((hW₂.2.2.1 i t).mono (ℱ₂.le t) le_rfl).sub
      ((hW₂.2.2.1 i s).mono (ℱ₂.le s) le_rfl)).comap_le
  have hInd := Indep.prod bot_le (ℱ₁.le s) hm₂ (ℱ₂.le s)
    (indep_bot_left (μ := P₁) (ℱ₁ s)) (hW₂.2.2.2 hst).2
  rw [Filtration.prod_apply]
  refine indep_of_indep_of_le_left hInd ?_
  rw [show (fun (p : Ω₁ × Ω₂) (i : κ) ↦ W₂ i t p.2 - W₂ i s p.2) =
      (fun ω₂ i ↦ W₂ i t ω₂ - W₂ i s ω₂) ∘ Prod.snd from rfl,
    ← MeasurableSpace.comap_comp]
  exact le_sup_right

/-- Almost-sure sample-path continuity of the `Sum.elim` enlarged Brownian family. -/
theorem IsFilteredIndepPreBrownian.prod_ae_continuous {κ₁ κ₂ : Type*}
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
    {W₁ : κ₁ → ℝ≥0 → Ω₁ → ℝ} {W₂ : κ₂ → ℝ≥0 → Ω₂ → ℝ}
    (hW₁ : IsFilteredIndepPreBrownian ℱ₁ W₁ P₁) (_hW₂ : IsFilteredIndepPreBrownian ℱ₂ W₂ P₂)
    (hc₁ : ∀ k, ∀ᵐ ω₁ ∂P₁, Continuous (fun t ↦ W₁ k t ω₁))
    (hc₂ : ∀ i, ∀ᵐ ω₂ ∂P₂, Continuous (fun t ↦ W₂ i t ω₂)) :
    ∀ x : κ₁ ⊕ κ₂, ∀ᵐ p ∂(P₁.prod P₂), Continuous (fun t ↦
      Sum.elim (fun k t (p : Ω₁ × Ω₂) ↦ W₁ k t p.1)
        (fun i t (p : Ω₁ × Ω₂) ↦ W₂ i t p.2) x t p) := by
  have := hW₁.isProbabilityMeasure
  rintro (k | i)
  · exact Measure.quasiMeasurePreserving_fst.ae (hc₁ k)
  · exact Measure.quasiMeasurePreserving_snd.ae (hc₂ i)

/-- Canonical product Wiener enlargement: combining an arbitrary `IsFilteredIndepPreBrownian`
family `W₁` on `(Ω₁, ℱ₁, P₁)` with `multiWienerCoord` on `MultiWienerSpace ι` yields an
`IsFilteredIndepPreBrownian` family on `(Ω₁ × MultiWienerSpace ι, ℱ₁.prod (multiWienerFiltration
ι), P₁.prod (multiWienerMeasure ι))`. -/
theorem IsFilteredIndepPreBrownian.prod_multiWiener {κ₁ : Type*} (ι : Type*) [Fintype ι]
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {W₁ : κ₁ → ℝ≥0 → Ω₁ → ℝ}
    (hW₁ : IsFilteredIndepPreBrownian ℱ₁ W₁ P₁) :
    IsFilteredIndepPreBrownian (ℱ₁.prod (multiWienerFiltration ι))
      (Sum.elim (fun k t (p : Ω₁ × MultiWienerSpace ι) ↦ W₁ k t p.1)
        (fun i t (p : Ω₁ × MultiWienerSpace ι) ↦ multiWienerCoord i t p.2))
      (P₁.prod (multiWienerMeasure ι)) :=
  hW₁.prod (isFilteredIndepPreBrownian_multiWiener ι)

/-- Almost-sure sample-path continuity for the canonical `MultiWienerSpace ι` enlargement. -/
theorem IsFilteredIndepPreBrownian.prod_multiWiener_ae_continuous {κ₁ : Type*} (ι : Type*)
    [Fintype ι] {ℱ₁ : Filtration ℝ≥0 mΩ₁} {W₁ : κ₁ → ℝ≥0 → Ω₁ → ℝ}
    (hW₁ : IsFilteredIndepPreBrownian ℱ₁ W₁ P₁)
    (hc₁ : ∀ k, ∀ᵐ ω₁ ∂P₁, Continuous (fun t ↦ W₁ k t ω₁)) :
    ∀ x : κ₁ ⊕ ι, ∀ᵐ p ∂(P₁.prod (multiWienerMeasure ι)), Continuous (fun t ↦
      Sum.elim (fun k t (p : Ω₁ × MultiWienerSpace ι) ↦ W₁ k t p.1)
        (fun i t (p : Ω₁ × MultiWienerSpace ι) ↦ multiWienerCoord i t p.2) x t p) :=
  hW₁.prod_ae_continuous (isFilteredIndepPreBrownian_multiWiener ι) hc₁
    fun i ↦ .of_forall fun p ↦ continuous_multiWienerCoord i p

/-- Lifting a localizing sequence along `Prod.fst` to `ℱ₁.prod ℱ₂` under `P₁.prod P₂`. -/
theorem IsLocalizingSequence.prod_fst
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} (ℱ₂ : Filtration ℝ≥0 mΩ₂) {τ : ℕ → Ω₁ → WithTop ℝ≥0}
    (hτ : IsLocalizingSequence ℱ₁ τ P₁) :
    IsLocalizingSequence (ℱ₁.prod ℱ₂) (fun n p ↦ τ n p.1) (P₁.prod P₂) :=
  ⟨⟨fun n ↦ (hτ.isStoppingTime n).prod_fst ℱ₂,
    Measure.quasiMeasurePreserving_fst.ae hτ.tendsto_top⟩,
    Measure.quasiMeasurePreserving_fst.ae hτ.mono⟩

/-- Lifting a localizing sequence along `Prod.snd` to `ℱ₁.prod ℱ₂` under `P₁.prod P₂`. -/
theorem IsLocalizingSequence.prod_snd
    (ℱ₁ : Filtration ℝ≥0 mΩ₁) {ℱ₂ : Filtration ℝ≥0 mΩ₂} {σ : ℕ → Ω₂ → WithTop ℝ≥0}
    (hσ : IsLocalizingSequence ℱ₂ σ P₂) :
    IsLocalizingSequence (ℱ₁.prod ℱ₂) (fun n p ↦ σ n p.2) (P₁.prod P₂) :=
  ⟨⟨fun n ↦ (hσ.isStoppingTime n).prod_snd ℱ₁,
    Measure.quasiMeasurePreserving_snd.ae hσ.tendsto_top⟩,
    Measure.quasiMeasurePreserving_snd.ae hσ.mono⟩

/-- Lifting process indistinguishability along `Prod.fst` to `P₁.prod P₂`. -/
theorem Indistinguishable.prod_fst {I E : Type*}
    {X Y : I → Ω₁ → E} (h : X ≡ᵐ[P₁] Y) :
    (fun t (p : Ω₁ × Ω₂) ↦ X t p.1) ≡ᵐ[P₁.prod P₂] (fun t p ↦ Y t p.1) :=
  Measure.quasiMeasurePreserving_fst.ae h

/-- Lifting process indistinguishability along `Prod.snd` to `P₁.prod P₂`. -/
theorem Indistinguishable.prod_snd {I E : Type*}
    {X Y : I → Ω₂ → E} (h : X ≡ᵐ[P₂] Y) :
    (fun t (p : Ω₁ × Ω₂) ↦ X t p.2) ≡ᵐ[P₁.prod P₂] (fun t p ↦ Y t p.2) :=
  Measure.quasiMeasurePreserving_snd.ae h

end BrownianEnlargement

end ProbabilityTheory

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
  {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}

/-- Lifting a filtered pre-Brownian motion along `Prod.fst` to `(ℱ₁.prod ℱ₂, P₁.prod P₂)`. -/
theorem prod_fst
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} (ℱ₂ : Filtration ℝ≥0 mΩ₂) (P₂ : Measure Ω₂)
    [IsProbabilityMeasure P₂] {W₁ : ℝ≥0 → Ω₁ → ℝ}
    (hW₁ : IsFilteredPreBrownianReal ℱ₁ W₁ P₁) :
    IsFilteredPreBrownianReal (ℱ₁.prod ℱ₂) (fun t p ↦ W₁ t p.1) (P₁.prod P₂) := by
  have := (hW₁.hasLaw ∅).isProbabilityMeasure
  refine ⟨hW₁.toIsPreBrownianReal.prod_fst P₂, hW₁.adapted.prod_fst ℱ₂, fun s t hst ↦ ?_⟩
  have hm₁ : MeasurableSpace.comap (W₁ t - W₁ s) inferInstance ≤ mΩ₁ :=
    (((hW₁.adapted t).mono (ℱ₁.le t) le_rfl).sub
      ((hW₁.adapted s).mono (ℱ₁.le s) le_rfl)).comap_le
  have hInd := Indep.prod hm₁ (ℱ₁.le s) bot_le (ℱ₂.le s)
    (hW₁.indep_sub hst) (indep_bot_left (μ := P₂) (ℱ₂ s))
  rw [Filtration.prod_apply]
  refine indep_of_indep_of_le_left hInd ?_
  change MeasurableSpace.comap ((W₁ t - W₁ s) ∘ Prod.fst) inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact le_sup_left

/-- Lifting a filtered pre-Brownian motion along `Prod.snd` to `(ℱ₁.prod ℱ₂, P₁.prod P₂)`. -/
theorem prod_snd
    (ℱ₁ : Filtration ℝ≥0 mΩ₁) {ℱ₂ : Filtration ℝ≥0 mΩ₂} (P₁ : Measure Ω₁)
    [IsProbabilityMeasure P₁] {W₂ : ℝ≥0 → Ω₂ → ℝ}
    (hW₂ : IsFilteredPreBrownianReal ℱ₂ W₂ P₂) :
    IsFilteredPreBrownianReal (ℱ₁.prod ℱ₂) (fun t p ↦ W₂ t p.2) (P₁.prod P₂) := by
  have := (hW₂.hasLaw ∅).isProbabilityMeasure
  refine ⟨hW₂.toIsPreBrownianReal.prod_snd P₁, hW₂.adapted.prod_snd ℱ₁, fun s t hst ↦ ?_⟩
  have hm₂ : MeasurableSpace.comap (W₂ t - W₂ s) inferInstance ≤ mΩ₂ :=
    (((hW₂.adapted t).mono (ℱ₂.le t) le_rfl).sub
      ((hW₂.adapted s).mono (ℱ₂.le s) le_rfl)).comap_le
  have hInd := Indep.prod bot_le (ℱ₁.le s) hm₂ (ℱ₂.le s)
    (indep_bot_left (μ := P₁) (ℱ₁ s)) (hW₂.indep_sub hst)
  rw [Filtration.prod_apply]
  refine indep_of_indep_of_le_left hInd ?_
  change MeasurableSpace.comap ((W₂ t - W₂ s) ∘ Prod.snd) inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact le_sup_right

end TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### 3. Brownian integrability, Itô integrals, and Lebesgue time integrals -/

namespace TauCeti.BrownianIntegrable

variable {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
  {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}

/-- Lifting `BrownianIntegrable` along `Prod.fst` to `(ℱ₁.prod ℱ₂, P₁.prod P₂)`. -/
theorem prod_fst [SFinite P₁] [IsFiniteMeasure P₂]
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} (ℱ₂ : Filtration ℝ≥0 mΩ₂) {H : ℝ≥0 → Ω₁ → ℝ}
    (hH : BrownianIntegrable ℱ₁ P₁ H) :
    BrownianIntegrable (ℱ₁.prod ℱ₂) (P₁.prod P₂) (fun t p ↦ H t p.1) := by
  refine ⟨hH.isStronglyPredictable.prod_fst ℱ₂, fun T ↦ ?_⟩
  let μT := (volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)
  have hmp : MeasurePreserving MeasurableEquiv.prodAssoc.symm
      (μT.prod (P₁.prod P₂)) ((μT.prod P₁).prod P₂) :=
    ⟨MeasurableEquiv.prodAssoc.symm.measurable,
      by rw [← Measure.prodAssoc_prod, MeasurableEquiv.map_symm_map]⟩
  exact ((hH.memLp T).comp_fst P₂).comp_measurePreserving hmp

/-- Lifting `BrownianIntegrable` along `Prod.snd` to `(ℱ₁.prod ℱ₂, P₁.prod P₂)`. -/
theorem prod_snd [IsFiniteMeasure P₁] [SFinite P₂]
    (ℱ₁ : Filtration ℝ≥0 mΩ₁) {ℱ₂ : Filtration ℝ≥0 mΩ₂} {K : ℝ≥0 → Ω₂ → ℝ}
    (hK : BrownianIntegrable ℱ₂ P₂ K) :
    BrownianIntegrable (ℱ₁.prod ℱ₂) (P₁.prod P₂) (fun t p ↦ K t p.2) := by
  refine ⟨hK.isStronglyPredictable.prod_snd ℱ₁, fun T ↦ ?_⟩
  let μT := (volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)
  have hswap := (hK.prod_fst ℱ₁ (P₁ := P₂) (P₂ := P₁)).memLp T
  have hmp : MeasurePreserving (Prod.map id Prod.swap)
      (μT.prod (P₁.prod P₂)) (μT.prod (P₂.prod P₁)) :=
    (MeasurePreserving.id μT).prod Measure.measurePreserving_swap
  exact hswap.comp_measurePreserving hmp

end TauCeti.BrownianIntegrable

namespace TauCeti.LocallyBrownianIntegrable

variable {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
  {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}

/-- Lifting `LocallyBrownianIntegrable` along `Prod.fst` to `(ℱ₁.prod ℱ₂, P₁.prod P₂)`. -/
theorem prod_fst
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} (ℱ₂ : Filtration ℝ≥0 mΩ₂) {H : ℝ≥0 → Ω₁ → ℝ}
    (hH : LocallyBrownianIntegrable ℱ₁ P₁ H) :
    LocallyBrownianIntegrable (ℱ₁.prod ℱ₂) (P₁.prod P₂) (fun t p ↦ H t p.1) :=
  ⟨hH.isStronglyPredictable.prod_fst ℱ₂, Measure.quasiMeasurePreserving_fst.ae hH.ae_memLp⟩

/-- Lifting `LocallyBrownianIntegrable` along `Prod.snd` to `(ℱ₁.prod ℱ₂, P₁.prod P₂)`. -/
theorem prod_snd
    (ℱ₁ : Filtration ℝ≥0 mΩ₁) {ℱ₂ : Filtration ℝ≥0 mΩ₂} {K : ℝ≥0 → Ω₂ → ℝ}
    (hK : LocallyBrownianIntegrable ℱ₂ P₂ K) :
    LocallyBrownianIntegrable (ℱ₁.prod ℱ₂) (P₁.prod P₂) (fun t p ↦ K t p.2) :=
  ⟨hK.isStronglyPredictable.prod_snd ℱ₁, Measure.quasiMeasurePreserving_snd.ae hK.ae_memLp⟩

end TauCeti.LocallyBrownianIntegrable

private lemma exists_seq_simpleHolding_memLp' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) :
    ∃ (n : ℕ → ℕ) (τ : ℕ → ℕ → ℝ≥0) (a : ℕ → ℕ → Ω → ℝ),
      (∀ m, MonotoneOn (τ m) (Set.Iic (n m))) ∧
      (∀ m j, j < n m → StronglyMeasurable[ℱ (τ m j)] (a m j)) ∧
      (∀ m j, j < n m → MemLp (a m j) 2 P) ∧
      ∀ T : ℝ≥0, Tendsto (fun m ↦ eLpNorm
        (fun p ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2) 2
          ((timeMeasure T).prod P)) atTop (𝓝 0) := by
  obtain ⟨n, τ, a, C, -, hτ, ha, hb, herr⟩ := hH.exists_seq_simpleHolding_tendsto_eLpNorm
  exact ⟨n, τ, a, fun m ↦ (hτ m).monotoneOn, ha,
    fun m j hj ↦ MemLp.of_bound ((ha m j hj).mono (ℱ.le _)).aestronglyMeasurable (C m)
      (.of_forall fun ω ↦ hb m j hj ω), herr⟩

namespace ProbabilityTheory

section ItoIntegralLifting

variable {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
  {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}

/-- Lifting the `IsBrownianItoIntegral` characterization along `Prod.fst` to
`(ℱ₁.prod ℱ₂, P₁.prod P₂)`. -/
theorem IsBrownianItoIntegral.prod_fst [IsProbabilityMeasure P₂]
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} (ℱ₂ : Filtration ℝ≥0 mΩ₂)
    {W₁ : ℝ≥0 → Ω₁ → ℝ} {H I : ℝ≥0 → Ω₁ → ℝ}
    (hW₁ : IsFilteredPreBrownianReal ℱ₁ W₁ P₁) (hH : BrownianIntegrable ℱ₁ P₁ H)
    (hI : IsBrownianItoIntegral ℱ₁ W₁ P₁ H I) :
    IsBrownianItoIntegral (ℱ₁.prod ℱ₂) (fun t p ↦ W₁ t p.1) (P₁.prod P₂)
      (fun t p ↦ H t p.1) (fun t p ↦ I t p.1) := by
  have := (hW₁.hasLaw_eval 0).isProbabilityMeasure
  let W₁' : ℝ≥0 → Ω₁ × Ω₂ → ℝ := fun t p ↦ W₁ t p.1
  let H' : ℝ≥0 → Ω₁ × Ω₂ → ℝ := fun t p ↦ H t p.1
  let I' : ℝ≥0 → Ω₁ × Ω₂ → ℝ := fun t p ↦ I t p.1
  have hW₁' := hW₁.prod_fst ℱ₂ P₂
  rw [isBrownianItoIntegral_iff]
  refine ⟨hI.martingale.prod_fst ℱ₂, hI.isStronglyPredictable.prod_fst ℱ₂,
    Measure.quasiMeasurePreserving_fst.ae hI.ae_continuous,
    fun t ↦ (hI.memLp t).comp_fst P₂, fun t n τ a hτ ha ha₂ ht ↦ ?_⟩
  obtain ⟨n₁, τ₁, a₁, hτ₁, ha₁, ha₁₂, herr₁⟩ := exists_seq_simpleHolding_memLp' hH
  let a₁' (m j : ℕ) (p : Ω₁ × Ω₂) : ℝ := a₁ m j p.1
  have ha₁' (m j : ℕ) (hj : j < n₁ m) :
      StronglyMeasurable[(ℱ₁.prod ℱ₂) (τ₁ m j)] (a₁' m j) :=
    (ha₁ m j hj).prod_fst (ℱ₂ (τ₁ m j))
  have ha₁₂' (m j : ℕ) (hj : j < n₁ m) : MemLp (a₁' m j) 2 (P₁.prod P₂) :=
    (ha₁₂ m j hj).comp_fst P₂
  have hhold_eq (m : ℕ) (s : ℝ≥0) (p : Ω₁ × Ω₂) :
      simpleHolding (τ₁ m) (n₁ m) (a₁' m) s p = simpleHolding (τ₁ m) (n₁ m) (a₁ m) s p.1 := by
    simp [simpleHolding_def, a₁']
  have hgains_eq (m : ℕ) (p : Ω₁ × Ω₂) : simpleGains (τ₁ m) (n₁ m) (a₁' m) W₁' t p =
      simpleGains (τ₁ m) (n₁ m) (a₁ m) W₁ t p.1 := by simp [simpleGains_def, a₁', W₁']
  have herr₁' : Tendsto (fun m ↦ eLpNorm (fun q : ℝ≥0 × Ω₁ × Ω₂ ↦
      simpleHolding (τ₁ m) (n₁ m) (a₁' m) q.1 q.2 - H' q.1 q.2) 2
        ((timeMeasure t).prod (P₁.prod P₂))) atTop (𝓝 0) := by
    refine (herr₁ t).congr fun m ↦ ?_
    have haesm : AEStronglyMeasurable (fun q : ℝ≥0 × Ω₁ ↦
        simpleHolding (τ₁ m) (n₁ m) (a₁ m) q.1 q.2 - H q.1 q.2) ((timeMeasure t).prod P₁) :=
      ((brownianIntegrable_simpleHolding (ha₁ m) (ha₁₂ m)).memLp_timeMeasure t).sub
        (hH.memLp_timeMeasure t) |>.aestronglyMeasurable
    have hcomp : (fun q : ℝ≥0 × Ω₁ × Ω₂ ↦
        simpleHolding (τ₁ m) (n₁ m) (a₁' m) q.1 q.2 - H' q.1 q.2) =
        (fun q : ℝ≥0 × Ω₁ ↦ simpleHolding (τ₁ m) (n₁ m) (a₁ m) q.1 q.2 - H q.1 q.2) ∘
          Prod.map id Prod.fst := by
      ext ⟨s, p⟩; simp only [Function.comp_apply, Prod.map_apply, id_eq, hhold_eq, H']
    rw [hcomp, eLpNorm_comp_measurePreserving haesm
      ((MeasurePreserving.id _).prod (measurePreserving_fst (μ := P₁) (ν := P₂)))]
  have hlim₁' : Tendsto (fun m ↦ eLpNorm
      (simpleGains (τ₁ m) (n₁ m) (a₁' m) W₁' t - I' t) 2 (P₁.prod P₂)) atTop (𝓝 0) := by
    refine (hI.tendsto_simpleGains t n₁ τ₁ a₁ hτ₁ ha₁ ha₁₂ (herr₁ t)).congr fun m ↦ ?_
    have haesm : AEStronglyMeasurable (simpleGains (τ₁ m) (n₁ m) (a₁ m) W₁ t - I t) P₁ :=
      ((hW₁.memLp_simpleGains (hτ₁ m) (ha₁ m) (ha₁₂ m) t).sub (hI.memLp t)).aestronglyMeasurable
    have heq_fn : (simpleGains (τ₁ m) (n₁ m) (a₁' m) W₁' t - I' t) =
        (simpleGains (τ₁ m) (n₁ m) (a₁ m) W₁ t - I t) ∘ Prod.fst := by
      ext p; simp only [Pi.sub_apply, Function.comp_apply, hgains_eq, I']
    rw [heq_fn, eLpNorm_comp_measurePreserving haesm (measurePreserving_fst (μ := P₁) (ν := P₂))]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (ht.add herr₁').add hlim₁') (fun _ ↦ zero_le) fun m ↦ ?_
  have htri_hold : eLpNorm (fun q : ℝ≥0 × Ω₁ × Ω₂ ↦ simpleHolding (τ m) (n m) (a m) q.1 q.2 -
        simpleHolding (τ₁ m) (n₁ m) (a₁' m) q.1 q.2) 2 ((timeMeasure t).prod (P₁.prod P₂)) ≤
      eLpNorm (fun q ↦ simpleHolding (τ m) (n m) (a m) q.1 q.2 - H' q.1 q.2) 2
        ((timeMeasure t).prod (P₁.prod P₂)) +
      eLpNorm (fun q ↦ simpleHolding (τ₁ m) (n₁ m) (a₁' m) q.1 q.2 - H' q.1 q.2) 2
        ((timeMeasure t).prod (P₁.prod P₂)) := by
    rw [show (fun q : ℝ≥0 × Ω₁ × Ω₂ ↦ simpleHolding (τ m) (n m) (a m) q.1 q.2 -
        simpleHolding (τ₁ m) (n₁ m) (a₁' m) q.1 q.2) =
      (fun q ↦ simpleHolding (τ m) (n m) (a m) q.1 q.2 - H' q.1 q.2) -
        (fun q ↦ simpleHolding (τ₁ m) (n₁ m) (a₁' m) q.1 q.2 - H' q.1 q.2) by
      ext q; exact (sub_sub_sub_cancel_right _ _ _).symm]
    exact eLpNorm_sub_le one_le_two
  calc eLpNorm (simpleGains (τ m) (n m) (a m) W₁' t - I' t) 2 (P₁.prod P₂)
      ≤ eLpNorm (simpleGains (τ m) (n m) (a m) W₁' t -
          simpleGains (τ₁ m) (n₁ m) (a₁' m) W₁' t) 2 (P₁.prod P₂) +
          eLpNorm (simpleGains (τ₁ m) (n₁ m) (a₁' m) W₁' t - I' t) 2 (P₁.prod P₂) := by
        rw [(sub_add_sub_cancel _ (simpleGains (τ₁ m) (n₁ m) (a₁' m) W₁' t) _).symm]
        exact eLpNorm_add_le one_le_two
    _ = eLpNorm (fun q ↦ simpleHolding (τ m) (n m) (a m) q.1 q.2 -
          simpleHolding (τ₁ m) (n₁ m) (a₁' m) q.1 q.2) 2 ((timeMeasure t).prod (P₁.prod P₂)) +
          eLpNorm (simpleGains (τ₁ m) (n₁ m) (a₁' m) W₁' t - I' t) 2 (P₁.prod P₂) := by
        rw [hW₁'.eLpNorm_simpleGains_sub_eq (hτ m) (hτ₁ m) (ha m) (ha₁' m) (ha₂ m) (ha₁₂' m) t]
    _ ≤ _ := by dsimp only [H']; exact add_le_add_left htri_hold _

/-- Lifting the `IsBrownianItoIntegral` characterization along `Prod.snd` to
`(ℱ₁.prod ℱ₂, P₁.prod P₂)`. -/
theorem IsBrownianItoIntegral.prod_snd [IsProbabilityMeasure P₁]
    (ℱ₁ : Filtration ℝ≥0 mΩ₁) {ℱ₂ : Filtration ℝ≥0 mΩ₂}
    {W₂ : ℝ≥0 → Ω₂ → ℝ} {K J : ℝ≥0 → Ω₂ → ℝ}
    (hW₂ : IsFilteredPreBrownianReal ℱ₂ W₂ P₂) (hK : BrownianIntegrable ℱ₂ P₂ K)
    (hJ : IsBrownianItoIntegral ℱ₂ W₂ P₂ K J) :
    IsBrownianItoIntegral (ℱ₁.prod ℱ₂) (fun t p ↦ W₂ t p.2) (P₁.prod P₂)
      (fun t p ↦ K t p.2) (fun t p ↦ J t p.2) := by
  have := (hW₂.hasLaw_eval 0).isProbabilityMeasure
  let W₂' : ℝ≥0 → Ω₁ × Ω₂ → ℝ := fun t p ↦ W₂ t p.2
  let K' : ℝ≥0 → Ω₁ × Ω₂ → ℝ := fun t p ↦ K t p.2
  let J' : ℝ≥0 → Ω₁ × Ω₂ → ℝ := fun t p ↦ J t p.2
  have hW₂' := hW₂.prod_snd ℱ₁ P₁
  rw [isBrownianItoIntegral_iff]
  refine ⟨hJ.martingale.prod_snd ℱ₁, hJ.isStronglyPredictable.prod_snd ℱ₁,
    Measure.quasiMeasurePreserving_snd.ae hJ.ae_continuous,
    fun t ↦ (hJ.memLp t).comp_snd P₁, fun t n τ a hτ ha ha₂ ht ↦ ?_⟩
  obtain ⟨n₂, τ₂, a₂, hτ₂, ha₂', ha₂₂, herr₂⟩ := exists_seq_simpleHolding_memLp' hK
  let a₂' (m j : ℕ) (p : Ω₁ × Ω₂) : ℝ := a₂ m j p.2
  have ha₂'' (m j : ℕ) (hj : j < n₂ m) :
      StronglyMeasurable[(ℱ₁.prod ℱ₂) (τ₂ m j)] (a₂' m j) :=
    (ha₂' m j hj).prod_snd (ℱ₁ (τ₂ m j))
  have ha₂₂' (m j : ℕ) (hj : j < n₂ m) : MemLp (a₂' m j) 2 (P₁.prod P₂) :=
    (ha₂₂ m j hj).comp_snd P₁
  have hhold_eq (m : ℕ) (s : ℝ≥0) (p : Ω₁ × Ω₂) :
      simpleHolding (τ₂ m) (n₂ m) (a₂' m) s p = simpleHolding (τ₂ m) (n₂ m) (a₂ m) s p.2 := by
    simp [simpleHolding_def, a₂']
  have hgains_eq (m : ℕ) (p : Ω₁ × Ω₂) : simpleGains (τ₂ m) (n₂ m) (a₂' m) W₂' t p =
      simpleGains (τ₂ m) (n₂ m) (a₂ m) W₂ t p.2 := by simp [simpleGains_def, a₂', W₂']
  have herr₂' : Tendsto (fun m ↦ eLpNorm (fun q : ℝ≥0 × Ω₁ × Ω₂ ↦
      simpleHolding (τ₂ m) (n₂ m) (a₂' m) q.1 q.2 - K' q.1 q.2) 2
        ((timeMeasure t).prod (P₁.prod P₂))) atTop (𝓝 0) := by
    refine (herr₂ t).congr fun m ↦ ?_
    have haesm : AEStronglyMeasurable (fun q : ℝ≥0 × Ω₂ ↦
        simpleHolding (τ₂ m) (n₂ m) (a₂ m) q.1 q.2 - K q.1 q.2) ((timeMeasure t).prod P₂) :=
      ((brownianIntegrable_simpleHolding (ha₂' m) (ha₂₂ m)).memLp_timeMeasure t).sub
        (hK.memLp_timeMeasure t) |>.aestronglyMeasurable
    have hcomp : (fun q : ℝ≥0 × Ω₁ × Ω₂ ↦
        simpleHolding (τ₂ m) (n₂ m) (a₂' m) q.1 q.2 - K' q.1 q.2) =
        (fun q : ℝ≥0 × Ω₂ ↦ simpleHolding (τ₂ m) (n₂ m) (a₂ m) q.1 q.2 - K q.1 q.2) ∘
          Prod.map id Prod.snd := by
      ext ⟨s, p⟩; simp only [Function.comp_apply, Prod.map_apply, id_eq, hhold_eq, K']
    rw [hcomp, eLpNorm_comp_measurePreserving haesm
      ((MeasurePreserving.id _).prod (measurePreserving_snd (μ := P₁) (ν := P₂)))]
  have hlim₂' : Tendsto (fun m ↦ eLpNorm
      (simpleGains (τ₂ m) (n₂ m) (a₂' m) W₂' t - J' t) 2 (P₁.prod P₂)) atTop (𝓝 0) := by
    refine (hJ.tendsto_simpleGains t n₂ τ₂ a₂ hτ₂ ha₂' ha₂₂ (herr₂ t)).congr fun m ↦ ?_
    have haesm : AEStronglyMeasurable (simpleGains (τ₂ m) (n₂ m) (a₂ m) W₂ t - J t) P₂ :=
      ((hW₂.memLp_simpleGains (hτ₂ m) (ha₂' m) (ha₂₂ m) t).sub (hJ.memLp t)).aestronglyMeasurable
    have heq_fn : (simpleGains (τ₂ m) (n₂ m) (a₂' m) W₂' t - J' t) =
        (simpleGains (τ₂ m) (n₂ m) (a₂ m) W₂ t - J t) ∘ Prod.snd := by
      ext p; simp only [Pi.sub_apply, Function.comp_apply, hgains_eq, J']
    rw [heq_fn, eLpNorm_comp_measurePreserving haesm (measurePreserving_snd (μ := P₁) (ν := P₂))]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (ht.add herr₂').add hlim₂') (fun _ ↦ zero_le) fun m ↦ ?_
  have htri_hold : eLpNorm (fun q : ℝ≥0 × Ω₁ × Ω₂ ↦ simpleHolding (τ m) (n m) (a m) q.1 q.2 -
        simpleHolding (τ₂ m) (n₂ m) (a₂' m) q.1 q.2) 2 ((timeMeasure t).prod (P₁.prod P₂)) ≤
      eLpNorm (fun q ↦ simpleHolding (τ m) (n m) (a m) q.1 q.2 - K' q.1 q.2) 2
        ((timeMeasure t).prod (P₁.prod P₂)) +
      eLpNorm (fun q ↦ simpleHolding (τ₂ m) (n₂ m) (a₂' m) q.1 q.2 - K' q.1 q.2) 2
        ((timeMeasure t).prod (P₁.prod P₂)) := by
    rw [show (fun q : ℝ≥0 × Ω₁ × Ω₂ ↦ simpleHolding (τ m) (n m) (a m) q.1 q.2 -
        simpleHolding (τ₂ m) (n₂ m) (a₂' m) q.1 q.2) =
      (fun q ↦ simpleHolding (τ m) (n m) (a m) q.1 q.2 - K' q.1 q.2) -
        (fun q ↦ simpleHolding (τ₂ m) (n₂ m) (a₂' m) q.1 q.2 - K' q.1 q.2) by
      ext q; exact (sub_sub_sub_cancel_right _ _ _).symm]
    exact eLpNorm_sub_le one_le_two
  calc eLpNorm (simpleGains (τ m) (n m) (a m) W₂' t - J' t) 2 (P₁.prod P₂)
      ≤ eLpNorm (simpleGains (τ m) (n m) (a m) W₂' t -
          simpleGains (τ₂ m) (n₂ m) (a₂' m) W₂' t) 2 (P₁.prod P₂) +
          eLpNorm (simpleGains (τ₂ m) (n₂ m) (a₂' m) W₂' t - J' t) 2 (P₁.prod P₂) := by
        rw [(sub_add_sub_cancel _ (simpleGains (τ₂ m) (n₂ m) (a₂' m) W₂' t) _).symm]
        exact eLpNorm_add_le one_le_two
    _ = eLpNorm (fun q ↦ simpleHolding (τ m) (n m) (a m) q.1 q.2 -
          simpleHolding (τ₂ m) (n₂ m) (a₂' m) q.1 q.2) 2 ((timeMeasure t).prod (P₁.prod P₂)) +
          eLpNorm (simpleGains (τ₂ m) (n₂ m) (a₂' m) W₂' t - J' t) 2 (P₁.prod P₂) := by
        rw [hW₂'.eLpNorm_simpleGains_sub_eq (hτ m) (hτ₂ m) (ha m) (ha₂'' m) (ha₂ m) (ha₂₂' m) t]
    _ ≤ _ := by dsimp only [K']; exact add_le_add_left htri_hold _

end ItoIntegralLifting

end ProbabilityTheory

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
  {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}

/-- Lifting the canonical `L²` Itô integral along `Prod.fst` up to indistinguishability. -/
theorem itoIntegral_prod_fst_indist [IsProbabilityMeasure P₂]
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {W₁ : ℝ≥0 → Ω₁ → ℝ}
    (hW₁ : IsFilteredPreBrownianReal ℱ₁ W₁ P₁)
    (hc₁ : ∀ᵐ ω₁ ∂P₁, Continuous (fun t ↦ W₁ t ω₁))
    (ℱ₂ : Filtration ℝ≥0 mΩ₂) {H : ℝ≥0 → Ω₁ → ℝ} (hH : BrownianIntegrable ℱ₁ P₁ H) :
    (hW₁.prod_fst ℱ₂ P₂).itoIntegral (fun t p ↦ H t p.1) ≡ᵐ[P₁.prod P₂]
      fun t p ↦ hW₁.itoIntegral H t p.1 := by
  have := (hW₁.hasLaw_eval 0).isProbabilityMeasure
  exact ((hW₁.prod_fst ℱ₂ P₂).indist_of_isBrownianItoIntegral
    (Measure.quasiMeasurePreserving_fst.ae hc₁) (hH.prod_fst ℱ₂)
    ((hW₁.isBrownianItoIntegral_itoIntegral hc₁ hH).prod_fst ℱ₂ hW₁ hH)).symm

/-- Lifting the canonical `L²` Itô integral along `Prod.snd` up to indistinguishability. -/
theorem itoIntegral_prod_snd_indist [IsProbabilityMeasure P₁]
    (ℱ₁ : Filtration ℝ≥0 mΩ₁) {ℱ₂ : Filtration ℝ≥0 mΩ₂} {W₂ : ℝ≥0 → Ω₂ → ℝ}
    (hW₂ : IsFilteredPreBrownianReal ℱ₂ W₂ P₂)
    (hc₂ : ∀ᵐ ω₂ ∂P₂, Continuous (fun t ↦ W₂ t ω₂))
    {K : ℝ≥0 → Ω₂ → ℝ} (hK : BrownianIntegrable ℱ₂ P₂ K) :
    (hW₂.prod_snd ℱ₁ P₁).itoIntegral (fun t p ↦ K t p.2) ≡ᵐ[P₁.prod P₂]
      fun t p ↦ hW₂.itoIntegral K t p.2 := by
  have := (hW₂.hasLaw_eval 0).isProbabilityMeasure
  exact ((hW₂.prod_snd ℱ₁ P₁).indist_of_isBrownianItoIntegral
    (Measure.quasiMeasurePreserving_snd.ae hc₂) (hK.prod_snd ℱ₁)
    ((hW₂.isBrownianItoIntegral_itoIntegral hc₂ hK).prod_snd ℱ₁ hW₂ hK)).symm

/-- Lifting the localized Brownian Itô integral along `Prod.fst` up to indistinguishability. -/
theorem localItoIntegral_prod_fst_indist [IsProbabilityMeasure P₂]
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {W₁ : ℝ≥0 → Ω₁ → ℝ}
    (hW₁ : IsFilteredPreBrownianReal ℱ₁ W₁ P₁)
    (hc₁ : ∀ᵐ ω₁ ∂P₁, Continuous (fun t ↦ W₁ t ω₁))
    (ℱ₂ : Filtration ℝ≥0 mΩ₂) {H : ℝ≥0 → Ω₁ → ℝ}
    (hH : LocallyBrownianIntegrable ℱ₁ P₁ H) :
    (hW₁.prod_fst ℱ₂ P₂).localItoIntegral (fun t p ↦ H t p.1) ≡ᵐ[P₁.prod P₂]
      fun t p ↦ hW₁.localItoIntegral H t p.1 := by
  classical
  have := (hW₁.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := hH.exists_isLocalizingSequence_brownianIntegrable
  let τ' : ℕ → Ω₁ × Ω₂ → WithTop ℝ≥0 := fun n p ↦ τ n p.1
  have hτ'_loc : IsLocalizingSequence (ℱ₁.prod ℱ₂) τ' (P₁.prod P₂) := hτ_loc.prod_fst ℱ₂
  refine indist_of_ae_eq_before_lifetimes hτ'_loc.tendsto_top fun n ↦ ?_
  let Hτ (t : ℝ≥0) (ω₁ : Ω₁) : ℝ := if (t : WithTop ℝ≥0) ≤ τ n ω₁ then H t ω₁ else 0
  have hstop_prod := (hW₁.prod_fst ℱ₂ P₂).stoppedProcess_localItoIntegral_eq_itoIntegral_indist
    (Measure.quasiMeasurePreserving_fst.ae hc₁) (hH.prod_fst ℱ₂) (hτ'_loc.isStoppingTime n)
    ((hτ_bi n).prod_fst ℱ₂)
  have hito_prod := hW₁.itoIntegral_prod_fst_indist (P₂ := P₂) hc₁ ℱ₂ (hτ_bi n)
  have hstop_base : (fun t (p : Ω₁ × Ω₂) ↦ stoppedProcess (hW₁.localItoIntegral H) (τ n) t p.1)
      ≡ᵐ[P₁.prod P₂] fun t p ↦ hW₁.itoIntegral Hτ t p.1 :=
    (hW₁.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc₁ hH (hτ_loc.isStoppingTime n)
      (hτ_bi n)).prod_fst
  filter_upwards [hstop_prod, hito_prod, hstop_base] with p hp1 hp2 hp3 t ht
  have h1 := hp1 t
  have h3 := hp3 t
  rw [stoppedProcess_eq_of_le ht] at h1
  rw [stoppedProcess_eq_of_le (show (t : WithTop ℝ≥0) ≤ τ n p.1 from ht)] at h3
  exact h1.trans ((hp2 t).trans h3.symm)

/-- Lifting the localized Brownian Itô integral along `Prod.snd` up to indistinguishability. -/
theorem localItoIntegral_prod_snd_indist [IsProbabilityMeasure P₁]
    (ℱ₁ : Filtration ℝ≥0 mΩ₁) {ℱ₂ : Filtration ℝ≥0 mΩ₂} {W₂ : ℝ≥0 → Ω₂ → ℝ}
    (hW₂ : IsFilteredPreBrownianReal ℱ₂ W₂ P₂)
    (hc₂ : ∀ᵐ ω₂ ∂P₂, Continuous (fun t ↦ W₂ t ω₂))
    {K : ℝ≥0 → Ω₂ → ℝ} (hK : LocallyBrownianIntegrable ℱ₂ P₂ K) :
    (hW₂.prod_snd ℱ₁ P₁).localItoIntegral (fun t p ↦ K t p.2) ≡ᵐ[P₁.prod P₂]
      fun t p ↦ hW₂.localItoIntegral K t p.2 := by
  classical
  have := (hW₂.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨σ, hσ_loc, -, -, hσ_bi⟩ := hK.exists_isLocalizingSequence_brownianIntegrable
  let σ' : ℕ → Ω₁ × Ω₂ → WithTop ℝ≥0 := fun n p ↦ σ n p.2
  have hσ'_loc : IsLocalizingSequence (ℱ₁.prod ℱ₂) σ' (P₁.prod P₂) := hσ_loc.prod_snd ℱ₁
  refine indist_of_ae_eq_before_lifetimes hσ'_loc.tendsto_top fun n ↦ ?_
  let Kσ (t : ℝ≥0) (ω₂ : Ω₂) : ℝ := if (t : WithTop ℝ≥0) ≤ σ n ω₂ then K t ω₂ else 0
  have hstop_prod := (hW₂.prod_snd ℱ₁ P₁).stoppedProcess_localItoIntegral_eq_itoIntegral_indist
    (Measure.quasiMeasurePreserving_snd.ae hc₂) (hK.prod_snd ℱ₁) (hσ'_loc.isStoppingTime n)
    ((hσ_bi n).prod_snd ℱ₁)
  have hito_prod := hW₂.itoIntegral_prod_snd_indist (P₁ := P₁) ℱ₁ hc₂ (hσ_bi n)
  have hstop_base : (fun t (p : Ω₁ × Ω₂) ↦ stoppedProcess (hW₂.localItoIntegral K) (σ n) t p.2)
      ≡ᵐ[P₁.prod P₂] fun t p ↦ hW₂.itoIntegral Kσ t p.2 :=
    (hW₂.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc₂ hK (hσ_loc.isStoppingTime n)
      (hσ_bi n)).prod_snd
  filter_upwards [hstop_prod, hito_prod, hstop_base] with p hp1 hp2 hp3 t ht
  have h1 := hp1 t
  have h3 := hp3 t
  rw [stoppedProcess_eq_of_le ht] at h1
  rw [stoppedProcess_eq_of_le (show (t : WithTop ℝ≥0) ≤ σ n p.2 from ht)] at h3
  exact h1.trans ((hp2 t).trans h3.symm)

end TauCeti.Probability.IsFilteredPreBrownianReal

namespace ProbabilityTheory

section LebesgueAndMultiItoLifting

variable {Ω₁ Ω₂ E : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
  {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}

/-- Lifting pathwise `Iic T` Lebesgue integrability along `Prod.fst` to `P₁.prod P₂`. -/
theorem ae_integrableOn_Iic_prod_fst [NormedAddCommGroup E]
    {b : ℝ≥0 → Ω₁ → E} {T : ℝ≥0}
    (hb : ∀ᵐ ω₁ ∂P₁, IntegrableOn (fun s ↦ b s ω₁) (Iic T) nnvolume) :
    ∀ᵐ p : Ω₁ × Ω₂ ∂(P₁.prod P₂), IntegrableOn (fun s ↦ b s p.1) (Iic T) nnvolume :=
  Measure.quasiMeasurePreserving_fst.ae hb

/-- Lifting pathwise `Iic T` Lebesgue integrability along `Prod.snd` to `P₁.prod P₂`. -/
theorem ae_integrableOn_Iic_prod_snd [NormedAddCommGroup E]
    {b : ℝ≥0 → Ω₂ → E} {T : ℝ≥0}
    (hb : ∀ᵐ ω₂ ∂P₂, IntegrableOn (fun s ↦ b s ω₂) (Iic T) nnvolume) :
    ∀ᵐ p : Ω₁ × Ω₂ ∂(P₁.prod P₂), IntegrableOn (fun s ↦ b s p.2) (Iic T) nnvolume :=
  Measure.quasiMeasurePreserving_snd.ae hb

/-- Lifting pathwise `Ioc 0 T` Lebesgue integrability along `Prod.fst` to `P₁.prod P₂`. -/
theorem ae_integrableOn_Ioc_prod_fst [NormedAddCommGroup E]
    {b : ℝ≥0 → Ω₁ → E} {T : ℝ≥0}
    (hb : ∀ᵐ ω₁ ∂P₁, IntegrableOn (fun s ↦ b s ω₁) (Ioc 0 T) nnvolume) :
    ∀ᵐ p : Ω₁ × Ω₂ ∂(P₁.prod P₂), IntegrableOn (fun s ↦ b s p.1) (Ioc 0 T) nnvolume :=
  Measure.quasiMeasurePreserving_fst.ae hb

/-- Lifting pathwise `Ioc 0 T` Lebesgue integrability along `Prod.snd` to `P₁.prod P₂`. -/
theorem ae_integrableOn_Ioc_prod_snd [NormedAddCommGroup E]
    {b : ℝ≥0 → Ω₂ → E} {T : ℝ≥0}
    (hb : ∀ᵐ ω₂ ∂P₂, IntegrableOn (fun s ↦ b s ω₂) (Ioc 0 T) nnvolume) :
    ∀ᵐ p : Ω₁ × Ω₂ ∂(P₁.prod P₂), IntegrableOn (fun s ↦ b s p.2) (Ioc 0 T) nnvolume :=
  Measure.quasiMeasurePreserving_snd.ae hb

/-- Lifting `indepMultiIto` along `Prod.fst` to `(ℱ₁.prod ℱ₂, P₁.prod P₂)`. -/
theorem indepMultiIto_prod_fst_indist {ι : Type*} [Fintype ι] [IsProbabilityMeasure P₂]
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {B₁ : ι → ℝ≥0 → Ω₁ → ℝ}
    (hB₁ : IsFilteredIndepPreBrownian ℱ₁ B₁ P₁)
    (hc₁ : ∀ i, ∀ᵐ ω₁ ∂P₁, Continuous (fun t ↦ B₁ i t ω₁))
    (ℱ₂ : Filtration ℝ≥0 mΩ₂) {H : ι → ℝ≥0 → Ω₁ → ℝ}
    (hH : ∀ i, BrownianIntegrable ℱ₁ P₁ (H i)) :
    indepMultiIto (hB₁.prod_fst ℱ₂ P₂) (fun i t p ↦ H i t p.1) ≡ᵐ[P₁.prod P₂]
      fun t p ↦ indepMultiIto hB₁ H t p.1 := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB₁.coord_isFilteredPreBrownianReal i).itoIntegral_prod_fst_indist (hc₁ i) ℱ₂ (hH i)]
    with p hp t
  simp only [indepMultiIto_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hp i t

/-- Lifting `indepMultiIto` along `Prod.snd` to `(ℱ₁.prod ℱ₂, P₁.prod P₂)`. -/
theorem indepMultiIto_prod_snd_indist {ι : Type*} [Fintype ι] [IsProbabilityMeasure P₁]
    (ℱ₁ : Filtration ℝ≥0 mΩ₁) {ℱ₂ : Filtration ℝ≥0 mΩ₂} {B₂ : ι → ℝ≥0 → Ω₂ → ℝ}
    (hB₂ : IsFilteredIndepPreBrownian ℱ₂ B₂ P₂)
    (hc₂ : ∀ i, ∀ᵐ ω₂ ∂P₂, Continuous (fun t ↦ B₂ i t ω₂))
    {K : ι → ℝ≥0 → Ω₂ → ℝ} (hK : ∀ i, BrownianIntegrable ℱ₂ P₂ (K i)) :
    indepMultiIto (hB₂.prod_snd ℱ₁ P₁) (fun i t p ↦ K i t p.2) ≡ᵐ[P₁.prod P₂]
      fun t p ↦ indepMultiIto hB₂ K t p.2 := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB₂.coord_isFilteredPreBrownianReal i).itoIntegral_prod_snd_indist ℱ₁ (hc₂ i) (hK i)]
    with p hp t
  simp only [indepMultiIto_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hp i t

/-- Decomposition of `indepMultiIto` for the product enlargement `hB₁.prod hB₂` on
`Sum.elim`-lifted `L²` integrands. -/
theorem indepMultiIto_prod_sumElim_indist {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
    {B₁ : κ₁ → ℝ≥0 → Ω₁ → ℝ} {B₂ : κ₂ → ℝ≥0 → Ω₂ → ℝ}
    (hB₁ : IsFilteredIndepPreBrownian ℱ₁ B₁ P₁)
    (hB₂ : IsFilteredIndepPreBrownian ℱ₂ B₂ P₂)
    (hc₁ : ∀ k, ∀ᵐ ω₁ ∂P₁, Continuous (fun t ↦ B₁ k t ω₁))
    (hc₂ : ∀ i, ∀ᵐ ω₂ ∂P₂, Continuous (fun t ↦ B₂ i t ω₂))
    {H₁ : κ₁ → ℝ≥0 → Ω₁ → ℝ} {H₂ : κ₂ → ℝ≥0 → Ω₂ → ℝ}
    (hH₁ : ∀ k, BrownianIntegrable ℱ₁ P₁ (H₁ k))
    (hH₂ : ∀ i, BrownianIntegrable ℱ₂ P₂ (H₂ i)) :
    indepMultiIto (hB₁.prod hB₂)
        (Sum.elim (fun k t p ↦ H₁ k t p.1) (fun i t p ↦ H₂ i t p.2)) ≡ᵐ[P₁.prod P₂]
      fun t p ↦ indepMultiIto hB₁ H₁ t p.1 + indepMultiIto hB₂ H₂ t p.2 := by
  have := hB₁.isProbabilityMeasure
  have := hB₂.isProbabilityMeasure
  have h1 : ∀ k : κ₁, ((hB₁.prod hB₂).coord_isFilteredPreBrownianReal (Sum.inl k)).itoIntegral
      (fun t p ↦ H₁ k t p.1) ≡ᵐ[P₁.prod P₂]
      fun t p ↦ (hB₁.coord_isFilteredPreBrownianReal k).itoIntegral (H₁ k) t p.1 := fun k ↦
    (hB₁.coord_isFilteredPreBrownianReal k).itoIntegral_prod_fst_indist (hc₁ k) ℱ₂ (hH₁ k)
  have h2 : ∀ i : κ₂, ((hB₁.prod hB₂).coord_isFilteredPreBrownianReal (Sum.inr i)).itoIntegral
      (fun t p ↦ H₂ i t p.2) ≡ᵐ[P₁.prod P₂]
      fun t p ↦ (hB₂.coord_isFilteredPreBrownianReal i).itoIntegral (H₂ i) t p.2 := fun i ↦
    (hB₂.coord_isFilteredPreBrownianReal i).itoIntegral_prod_snd_indist ℱ₁ (hc₂ i) (hH₂ i)
  filter_upwards [ae_all_iff.mpr h1, ae_all_iff.mpr h2] with p hp₁ hp₂ t
  simp only [indepMultiIto_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ hp₁ k t
  · exact Finset.sum_congr rfl fun i _ ↦ hp₂ i t

/-- Lifting `multiLocalItoIntegral` along `Prod.fst` to `(ℱ₁.prod ℱ₂, P₁.prod P₂)`. -/
theorem multiLocalItoIntegral_prod_fst_indist {ι : Type*} [Fintype ι] [IsProbabilityMeasure P₂]
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {B₁ : ι → ℝ≥0 → Ω₁ → ℝ}
    (hB₁ : IsFilteredIndepPreBrownian ℱ₁ B₁ P₁)
    (hc₁ : ∀ i, ∀ᵐ ω₁ ∂P₁, Continuous (fun t ↦ B₁ i t ω₁))
    (ℱ₂ : Filtration ℝ≥0 mΩ₂) {H : ι → ℝ≥0 → Ω₁ → ℝ}
    (hH : ∀ i, LocallyBrownianIntegrable ℱ₁ P₁ (H i)) :
    multiLocalItoIntegral (hB₁.prod_fst ℱ₂ P₂) (fun i t p ↦ H i t p.1) ≡ᵐ[P₁.prod P₂]
      fun t p ↦ multiLocalItoIntegral hB₁ H t p.1 := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB₁.coord_isFilteredPreBrownianReal i).localItoIntegral_prod_fst_indist (hc₁ i) ℱ₂ (hH i)]
    with p hp t
  simp only [multiLocalItoIntegral_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hp i t

/-- Lifting `multiLocalItoIntegral` along `Prod.snd` to `(ℱ₁.prod ℱ₂, P₁.prod P₂)`. -/
theorem multiLocalItoIntegral_prod_snd_indist {ι : Type*} [Fintype ι] [IsProbabilityMeasure P₁]
    (ℱ₁ : Filtration ℝ≥0 mΩ₁) {ℱ₂ : Filtration ℝ≥0 mΩ₂} {B₂ : ι → ℝ≥0 → Ω₂ → ℝ}
    (hB₂ : IsFilteredIndepPreBrownian ℱ₂ B₂ P₂)
    (hc₂ : ∀ i, ∀ᵐ ω₂ ∂P₂, Continuous (fun t ↦ B₂ i t ω₂))
    {K : ι → ℝ≥0 → Ω₂ → ℝ} (hK : ∀ i, LocallyBrownianIntegrable ℱ₂ P₂ (K i)) :
    multiLocalItoIntegral (hB₂.prod_snd ℱ₁ P₁) (fun i t p ↦ K i t p.2) ≡ᵐ[P₁.prod P₂]
      fun t p ↦ multiLocalItoIntegral hB₂ K t p.2 := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB₂.coord_isFilteredPreBrownianReal i).localItoIntegral_prod_snd_indist ℱ₁ (hc₂ i) (hK i)]
    with p hp t
  simp only [multiLocalItoIntegral_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hp i t

/-- Decomposition of `multiLocalItoIntegral` for the product enlargement `hB₁.prod hB₂` on
`Sum.elim`-lifted locally Brownian integrable integrands. -/
theorem multiLocalItoIntegral_prod_sumElim_indist {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
    {B₁ : κ₁ → ℝ≥0 → Ω₁ → ℝ} {B₂ : κ₂ → ℝ≥0 → Ω₂ → ℝ}
    (hB₁ : IsFilteredIndepPreBrownian ℱ₁ B₁ P₁)
    (hB₂ : IsFilteredIndepPreBrownian ℱ₂ B₂ P₂)
    (hc₁ : ∀ k, ∀ᵐ ω₁ ∂P₁, Continuous (fun t ↦ B₁ k t ω₁))
    (hc₂ : ∀ i, ∀ᵐ ω₂ ∂P₂, Continuous (fun t ↦ B₂ i t ω₂))
    {H₁ : κ₁ → ℝ≥0 → Ω₁ → ℝ} {H₂ : κ₂ → ℝ≥0 → Ω₂ → ℝ}
    (hH₁ : ∀ k, LocallyBrownianIntegrable ℱ₁ P₁ (H₁ k))
    (hH₂ : ∀ i, LocallyBrownianIntegrable ℱ₂ P₂ (H₂ i)) :
    multiLocalItoIntegral (hB₁.prod hB₂)
        (Sum.elim (fun k t p ↦ H₁ k t p.1) (fun i t p ↦ H₂ i t p.2)) ≡ᵐ[P₁.prod P₂]
      fun t p ↦ multiLocalItoIntegral hB₁ H₁ t p.1 + multiLocalItoIntegral hB₂ H₂ t p.2 := by
  have := hB₁.isProbabilityMeasure
  have := hB₂.isProbabilityMeasure
  have h1 : ∀ k : κ₁,
      ((hB₁.prod hB₂).coord_isFilteredPreBrownianReal (Sum.inl k)).localItoIntegral
        (fun t p ↦ H₁ k t p.1) ≡ᵐ[P₁.prod P₂]
      fun t p ↦ (hB₁.coord_isFilteredPreBrownianReal k).localItoIntegral (H₁ k) t p.1 := fun k ↦
    (hB₁.coord_isFilteredPreBrownianReal k).localItoIntegral_prod_fst_indist (hc₁ k) ℱ₂ (hH₁ k)
  have h2 : ∀ i : κ₂,
      ((hB₁.prod hB₂).coord_isFilteredPreBrownianReal (Sum.inr i)).localItoIntegral
        (fun t p ↦ H₂ i t p.2) ≡ᵐ[P₁.prod P₂]
      fun t p ↦ (hB₂.coord_isFilteredPreBrownianReal i).localItoIntegral (H₂ i) t p.2 := fun i ↦
    (hB₂.coord_isFilteredPreBrownianReal i).localItoIntegral_prod_snd_indist ℱ₁ (hc₂ i) (hH₂ i)
  filter_upwards [ae_all_iff.mpr h1, ae_all_iff.mpr h2] with p hp₁ hp₂ t
  simp only [multiLocalItoIntegral_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ hp₁ k t
  · exact Finset.sum_congr rfl fun i _ ↦ hp₂ i t

end LebesgueAndMultiItoLifting

/-! ### 4. Domain-authentic `[Nontrivial]` positive and negative witnesses -/

section Witnesses

private lemma isFilteredIndepPreBrownian_unit_singleGluedWiener :
    IsFilteredIndepPreBrownian singleWienerFiltration (fun _ : Unit ↦ gluedWienerProcess)
      stdWienerInfinitePi := by
  refine ⟨inferInstance, fun _ ↦ isPreBrownianReal_gluedWienerProcess,
    fun _ ↦ isFilteredPreBrownianReal_singleGluedWiener.adapted,
    fun s t hst ↦ ⟨iIndepFun.of_subsingleton, ?_⟩⟩
  refine indep_of_indep_of_le_left (isFilteredPreBrownianReal_singleGluedWiener.indep_sub hst) ?_
  rw [show (fun ω (_ : Unit) ↦ gluedWienerProcess t ω - gluedWienerProcess s ω) =
      (fun x _ ↦ x) ∘ (gluedWienerProcess t - gluedWienerProcess s) from rfl,
    ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_iff.mpr fun _ ↦ measurable_id).comap_le

/-- **Domain-authentic `[Nontrivial]` positive enlargement witness**: on
`SingleWienerSpace × SingleWienerSpace` and `SingleWienerSpace × MultiWienerSpace (Fin 2)`,
product filtrations lift `IsFilteredIndepPreBrownian`, `BrownianIntegrable`, `itoIntegral`, and
`localItoIntegral` of the glued Wiener self-integral `(W_t^2 - t) / 2`. -/
theorem exists_nontrivial_productExtension_witness :
    Nontrivial (SingleWienerSpace × SingleWienerSpace) ∧
      Nontrivial (SingleWienerSpace × MultiWienerSpace (Fin 2)) ∧
      IsFilteredIndepPreBrownian (singleWienerFiltration.prod singleWienerFiltration)
        (Sum.elim (fun (_ : Unit) t (p : SingleWienerSpace × SingleWienerSpace) ↦
            gluedWienerProcess t p.1)
          (fun (_ : Unit) t (p : SingleWienerSpace × SingleWienerSpace) ↦
            gluedWienerProcess t p.2))
        (stdWienerInfinitePi.prod stdWienerInfinitePi) ∧
      IsFilteredIndepPreBrownian (singleWienerFiltration.prod (multiWienerFiltration (Fin 2)))
        (Sum.elim (fun (_ : Unit) t (p : SingleWienerSpace × MultiWienerSpace (Fin 2)) ↦
            gluedWienerProcess t p.1)
          (fun i t (p : SingleWienerSpace × MultiWienerSpace (Fin 2)) ↦
            multiWienerCoord i t p.2))
        (stdWienerInfinitePi.prod (multiWienerMeasure (Fin 2))) ∧
      BrownianIntegrable (singleWienerFiltration.prod singleWienerFiltration)
        (stdWienerInfinitePi.prod stdWienerInfinitePi)
        (fun t (p : SingleWienerSpace × SingleWienerSpace) ↦ gluedWienerProcess t p.1) ∧
      ((isFilteredPreBrownianReal_singleGluedWiener.prod_fst singleWienerFiltration
          stdWienerInfinitePi).itoIntegral
          (fun t (p : SingleWienerSpace × SingleWienerSpace) ↦ gluedWienerProcess t p.1))
          ≡ᵐ[stdWienerInfinitePi.prod stdWienerInfinitePi]
        (fun t p ↦ (gluedWienerProcess t p.1 ^ 2 - (t : ℝ)) / 2) ∧
      ((isFilteredPreBrownianReal_singleGluedWiener.prod_fst singleWienerFiltration
          stdWienerInfinitePi).localItoIntegral
          (fun t (p : SingleWienerSpace × SingleWienerSpace) ↦ gluedWienerProcess t p.1))
          ≡ᵐ[stdWienerInfinitePi.prod stdWienerInfinitePi]
        (fun t p ↦ (gluedWienerProcess t p.1 ^ 2 - (t : ℝ)) / 2) := by
  have hnt₁ : Nontrivial SingleWienerSpace :=
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : SingleWienerSpace ↦ f 0 0) h)⟩
  have hnt_prod : Nontrivial (SingleWienerSpace × SingleWienerSpace) := inferInstance
  have hnt_multi : Nontrivial (SingleWienerSpace × MultiWienerSpace (Fin 2)) := inferInstance
  have hcW : ∀ ω : SingleWienerSpace, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    continuous_gluedWienerProcess
  have hWp : IsStronglyPredictable singleWienerFiltration gluedWienerProcess :=
    isFilteredPreBrownianReal_singleGluedWiener.adapted.stronglyAdapted
      |>.isStronglyPredictable_of_continuous hcW
  have hW_bi : BrownianIntegrable singleWienerFiltration stdWienerInfinitePi gluedWienerProcess :=
    isFilteredPreBrownianReal_singleGluedWiener.brownianIntegrable_self hWp
  have hself : isFilteredPreBrownianReal_singleGluedWiener.itoIntegral gluedWienerProcess
      ≡ᵐ[stdWienerInfinitePi] fun t ω ↦ (gluedWienerProcess t ω ^ 2 - (t : ℝ)) / 2 :=
    isFilteredPreBrownianReal_singleGluedWiener.itoIntegral_self_indist (.of_forall hcW) hWp
  have hself_loc : isFilteredPreBrownianReal_singleGluedWiener.localItoIntegral gluedWienerProcess
      ≡ᵐ[stdWienerInfinitePi] fun t ω ↦ (gluedWienerProcess t ω ^ 2 - (t : ℝ)) / 2 :=
    isFilteredPreBrownianReal_singleGluedWiener.localItoIntegral_self_indist (.of_forall hcW) hWp
  refine ⟨hnt_prod, hnt_multi,
    isFilteredIndepPreBrownian_unit_singleGluedWiener.prod
      isFilteredIndepPreBrownian_unit_singleGluedWiener,
    isFilteredIndepPreBrownian_unit_singleGluedWiener.prod_multiWiener (Fin 2),
    hW_bi.prod_fst singleWienerFiltration, ?_, ?_⟩
  · exact (isFilteredPreBrownianReal_singleGluedWiener.itoIntegral_prod_fst_indist
      (.of_forall hcW) singleWienerFiltration hW_bi).trans hself.prod_fst
  · exact (isFilteredPreBrownianReal_singleGluedWiener.localItoIntegral_prod_fst_indist
      (.of_forall hcW) singleWienerFiltration hW_bi.locallyBrownianIntegrable).trans
      hself_loc.prod_fst

/-- **Domain-authentic `[Nontrivial]` negative witness**: on
`SingleWienerSpace × SingleWienerSpace`, (1) duplicating the first-coordinate Brownian motion
across `Fin 2` fails `IsFilteredIndepPreBrownian`, and (2) the anticipating second-coordinate
time-`1` process fails `IsStronglyPredictable` (hence fails `BrownianIntegrable` and
`LocallyBrownianIntegrable`) relative to `singleWienerFiltration.prod singleWienerFiltration`. -/
theorem exists_productExtension_negative_witness :
    Nontrivial (SingleWienerSpace × SingleWienerSpace) ∧
      ¬ IsFilteredIndepPreBrownian (singleWienerFiltration.prod singleWienerFiltration)
          (fun (_ : Fin 2) t (p : SingleWienerSpace × SingleWienerSpace) ↦
            gluedWienerProcess t p.1)
          (stdWienerInfinitePi.prod stdWienerInfinitePi) ∧
      ¬ IsStronglyPredictable (singleWienerFiltration.prod singleWienerFiltration)
          (fun _ (p : SingleWienerSpace × SingleWienerSpace) ↦ gluedWienerProcess 1 p.2) ∧
      ¬ LocallyBrownianIntegrable (singleWienerFiltration.prod singleWienerFiltration)
          (stdWienerInfinitePi.prod stdWienerInfinitePi)
          (fun _ (p : SingleWienerSpace × SingleWienerSpace) ↦ gluedWienerProcess 1 p.2) ∧
      ¬ BrownianIntegrable (singleWienerFiltration.prod singleWienerFiltration)
          (stdWienerInfinitePi.prod stdWienerInfinitePi)
          (fun _ (p : SingleWienerSpace × SingleWienerSpace) ↦ gluedWienerProcess 1 p.2) := by
  have hnt₁ : Nontrivial SingleWienerSpace :=
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : SingleWienerSpace ↦ f 0 0) h)⟩
  have hnt_prod : Nontrivial (SingleWienerSpace × SingleWienerSpace) := inferInstance
  have hnot_indep :
      ¬ IsFilteredIndepPreBrownian (singleWienerFiltration.prod singleWienerFiltration)
          (fun (_ : Fin 2) t (p : SingleWienerSpace × SingleWienerSpace) ↦
            gluedWienerProcess t p.1)
          (stdWienerInfinitePi.prod stdWienerInfinitePi) := by
    intro h
    have h01 : (0 : ℝ≥0) ≤ 1 := zero_le_one
    let X : SingleWienerSpace × SingleWienerSpace → ℝ :=
      fun p ↦ gluedWienerProcess 1 p.1 - gluedWienerProcess 0 p.1
    have hind : IndepFun X X (stdWienerInfinitePi.prod stdWienerInfinitePi) :=
      (h.2.2.2 h01).1.indepFun (show (0 : Fin 2) ≠ 1 by decide)
    have hlaw : HasLaw X (gaussianReal 0 1) (stdWienerInfinitePi.prod stdWienerInfinitePi) := by
      have hsub := (isPreBrownianReal_gluedWienerProcess.prod_fst
        stdWienerInfinitePi).hasLaw_sub_of_le h01
      rw [tsub_zero] at hsub
      exact hsub
    have hL2 : MemLp X 2 (stdWienerInfinitePi.prod stdWienerInfinitePi) :=
      hlaw.memLp (memLp_id_gaussianReal' 2 (by simp))
    have hcov0 := hind.covariance_eq_zero hL2 hL2
    rw [covariance_self hL2.aemeasurable, hlaw.variance_eq, variance_id_gaussianReal] at hcov0
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using hcov0.symm)
  have hnot_pred :
      ¬ IsStronglyPredictable (singleWienerFiltration.prod singleWienerFiltration)
          (fun _ (p : SingleWienerSpace × SingleWienerSpace) ↦ gluedWienerProcess 1 p.2) := by
    intro hpred
    let ξ : SingleWienerSpace × SingleWienerSpace → ℝ := fun p ↦ gluedWienerProcess 1 p.2
    have hξ : StronglyMeasurable[(singleWienerFiltration.prod singleWienerFiltration) 0] ξ :=
      hpred.stronglyAdapted 0
    have hind : IndepFun ξ ξ (stdWienerInfinitePi.prod stdWienerInfinitePi) :=
      (isFilteredPreBrownianReal_singleGluedWiener.prod_snd
        singleWienerFiltration stdWienerInfinitePi).indepFun_eval_of_measurable_zero
          hξ.measurable 1
    have hlaw : HasLaw ξ (gaussianReal 0 1) (stdWienerInfinitePi.prod stdWienerInfinitePi) := by
      simpa using
        (isPreBrownianReal_gluedWienerProcess.prod_snd stdWienerInfinitePi).hasLaw_eval 1
    have hL2 : MemLp ξ 2 (stdWienerInfinitePi.prod stdWienerInfinitePi) :=
      hlaw.memLp (memLp_id_gaussianReal' 2 (by simp))
    have hcov0 := hind.covariance_eq_zero hL2 hL2
    rw [covariance_self hL2.aemeasurable, hlaw.variance_eq, variance_id_gaussianReal] at hcov0
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using hcov0.symm)
  refine ⟨hnt_prod, hnot_indep, hnot_pred,
    fun h ↦ hnot_pred h.isStronglyPredictable,
    fun h ↦ hnot_pred h.isStronglyPredictable⟩

end Witnesses

end ProbabilityTheory

end
end
