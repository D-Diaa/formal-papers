module

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Superadditivity of Mutual Information Across Independent Coordinates

Chain-rule lower bounds showing that for a family of mutually independent random variables
`X : ∀ i : ι, Ω → α i` (`iIndepFun X P`) on arbitrary measurable spaces, the mutual information
between the joint vector `ω ↦ (X i ω)_{i}` and any random variable `Y` dominates the coordinate
sum `∑ i : ι, mutualInfoRV (X i) Y P`, together with the coordinatewise corollary for
product-valued outputs `Y : Ω → ∀ i : ι, γ i`.

## Main declarations

- `InformationTheory.sum_mutualInfoRV_coord_le_mutualInfo_pi`:
  `∑ i : ι, mutualInfoRV (X i) Y P ≤ mutualInfoRV (fun ω i ↦ X i ω) Y P` when `iIndepFun X P`.
- `InformationTheory.sum_mutualInfoRV_coord_coord_le_mutualInfo_pi`:
  `∑ i : ι, mutualInfoRV (X i) (fun ω ↦ Y ω i) P ≤ mutualInfoRV (fun ω i ↦ X i ω) Y P` when
  `iIndepFun X P`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace InformationTheory

private lemma klDiv_map_measurableEquiv_aux {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le (μ := μ) (ν := ν) e.measurable) ?_
  have : IsFiniteMeasure (μ.map e) := Measure.isFiniteMeasure_map μ e
  have : IsFiniteMeasure (ν.map e) := Measure.isFiniteMeasure_map ν e
  have h := klDiv_map_le (μ := μ.map e) (ν := ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable, MeasurableEquiv.symm_comp_self,
    Measure.map_id, Measure.map_map e.symm.measurable e.measurable,
    MeasurableEquiv.symm_comp_self, Measure.map_id] at h

private lemma mutualInfoRV_comp_equiv_left {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (e : α ≃ᵐ γ) :
    mutualInfoRV (e ∘ X) Y P = mutualInfoRV X Y P := by
  refine le_antisymm ?_ ?_
  · simpa only [Function.id_comp] using mutualInfoRV_comp_le hX hY e.measurable measurable_id
  · have h := mutualInfoRV_comp_le (e.measurable.comp_aemeasurable hX) hY
      e.symm.measurable measurable_id
    simpa only [← Function.comp_assoc, MeasurableEquiv.symm_comp_self, Function.id_comp] using h

private lemma sum_mutualInfoRV_coord_le_mutualInfo_pi_fin :
    ∀ {k : ℕ} {α : Fin k → Type*} [∀ i, MeasurableSpace (α i)]
      {β : Type*} [MeasurableSpace β]
      {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : ∀ i : Fin k, Ω → α i} {Y : Ω → β},
      (∀ i, AEMeasurable (X i) P) → AEMeasurable Y P → iIndepFun X P →
      ∑ i : Fin k, mutualInfoRV (X i) Y P ≤ mutualInfoRV (fun ω i ↦ X i ω) Y P
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp
  | k + 1, α, mα, β, mβ, Ω, mΩ, P, hP, X, Y, hX, hY, hind => by
    let Xtail : Ω → (∀ j : Fin k, α (Fin.succAbove 0 j)) :=
      fun ω j ↦ X (Fin.succAbove 0 j) ω
    have hind_tail : iIndepFun (fun j : Fin k ↦ X (Fin.succAbove 0 j)) P :=
      hind.precomp Fin.succAbove_right_injective
    have hIH := sum_mutualInfoRV_coord_le_mutualInfo_pi_fin
      (fun j ↦ hX (Fin.succAbove 0 j)) hY hind_tail
    let μ : ∀ i : Fin (k + 1), Measure (α i) := fun i ↦ P.map (X i)
    have hμ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
      (Measure.isProbabilityMeasure_map_iff (hX i)).mpr inferInstance
    let μTail : ∀ j : Fin k, Measure (α (Fin.succAbove 0 j)) :=
      fun j ↦ μ (Fin.succAbove 0 j)
    have hμTail : ∀ j, IsProbabilityMeasure (μTail j) := fun j ↦ hμ (Fin.succAbove 0 j)
    let π : Measure ((∀ i : Fin (k + 1), α i) × β) := P.map fun ω ↦ (fun i ↦ X i ω, Y ω)
    have hπ_aem : AEMeasurable (fun ω ↦ (fun i ↦ X i ω, Y ω)) P :=
      (aemeasurable_pi_iff.mpr hX).prodMk hY
    have hπ_prob : IsProbabilityMeasure π :=
      (Measure.isProbabilityMeasure_map_iff hπ_aem).mpr inferInstance
    have hπ_fst : π.fst = Measure.pi μ := by
      rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hπ_aem]
      exact (iIndepFun_iff_map_fun_eq_pi_map hX).mp hind
    have hπ_snd : π.snd = P.map Y := by
      rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hπ_aem]
      rfl
    let eX : (∀ i : Fin (k + 1), α i) ≃ᵐ α 0 × (∀ j : Fin k, α (Fin.succAbove 0 j)) :=
      MeasurableEquiv.piFinSuccAbove α 0
    let eProd : ((∀ i : Fin (k + 1), α i) × β) ≃ᵐ
        (α 0 × ((∀ j : Fin k, α (Fin.succAbove 0 j)) × β)) :=
      (eX.prodCongr (MeasurableEquiv.refl β)).trans MeasurableEquiv.prodAssoc
    let π' : Measure (α 0 × ((∀ j : Fin k, α (Fin.succAbove 0 j)) × β)) := π.map eProd
    have hπ'_prob : IsProbabilityMeasure π' :=
      (Measure.isProbabilityMeasure_map_iff eProd.measurable.aemeasurable).mpr inferInstance
    have hπ'_fst : π'.fst = μ 0 := by
      rw [Measure.fst, Measure.map_map measurable_fst eProd.measurable,
        AEMeasurable.map_map_of_aemeasurable
          (measurable_fst.comp eProd.measurable).aemeasurable hπ_aem]
      rfl
    have hπ'_snd : π'.snd = P.map fun ω ↦ (Xtail ω, Y ω) := by
      rw [Measure.snd, Measure.map_map measurable_snd eProd.measurable,
        AEMeasurable.map_map_of_aemeasurable
          (measurable_snd.comp eProd.measurable).aemeasurable hπ_aem]
      rfl
    have hπ'_snd_fst : π'.snd.fst = Measure.pi μTail := by
      have hXtail_aem : AEMeasurable (fun ω ↦ (Xtail ω, Y ω)) P :=
        (aemeasurable_pi_iff.mpr fun j ↦ hX (Fin.succAbove 0 j)).prodMk hY
      rw [hπ'_snd, Measure.fst,
        AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hXtail_aem]
      exact (iIndepFun_iff_map_fun_eq_pi_map fun j ↦ hX (Fin.succAbove 0 j)).mp hind_tail
    have hπ'_snd_snd : π'.snd.snd = π.snd := by
      have hXtail_aem : AEMeasurable (fun ω ↦ (Xtail ω, Y ω)) P :=
        (aemeasurable_pi_iff.mpr fun j ↦ hX (Fin.succAbove 0 j)).prodMk hY
      rw [hπ'_snd, Measure.snd,
        AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hXtail_aem, hπ_snd]
      rfl
    have hpi_split : (Measure.pi μ).map eX = (μ 0).prod (Measure.pi μTail) :=
      (measurePreserving_piFinSuccAbove μ 0).map_eq
    have href : (π.fst.prod π.snd).map eProd = (μ 0).prod ((Measure.pi μTail).prod π.snd) := by
      have h1 : ((Measure.pi μ).prod π.snd).map (Prod.map eX id) =
          ((Measure.pi μ).map eX).prod (π.snd.map id) :=
        (Measure.map_prod_map (Measure.pi μ) π.snd eX.measurable measurable_id).symm
      rw [hpi_split, Measure.map_id] at h1
      have h2 := (MeasureTheory.measurePreserving_prodAssoc (μ 0) (Measure.pi μTail) π.snd).map_eq
      rw [← h1, Measure.map_map MeasurableEquiv.prodAssoc.measurable
        (eX.measurable.prodMap measurable_id)] at h2
      have hcomp : (⇑MeasurableEquiv.prodAssoc ∘ Prod.map ⇑eX id) = ⇑eProd := by
        ext p <;> rfl
      rw [hπ_fst, ← hcomp]
      exact h2
    have hchain : mutualInfo π' + mutualInfo π'.snd = mutualInfo π := by
      have hkl : mutualInfo π = klDiv π' ((μ 0).prod ((Measure.pi μTail).prod π.snd)) := by
        rw [mutualInfo_def, ← href]
        exact (klDiv_map_measurableEquiv_aux π (π.fst.prod π.snd) eProd).symm
      rw [hkl, ← hπ'_fst, klDiv_fst_prod_eq_mutualInfo_add π' ((Measure.pi μTail).prod π.snd),
        mutualInfo_def π'.snd, hπ'_snd_fst, hπ'_snd_snd]
    have hhead : mutualInfoRV (X 0) Y P ≤ mutualInfo π' := by
      have heq : P.map (fun ω ↦ (X 0 ω, Y ω)) = π'.map (Prod.map id Prod.snd) := by
        rw [Measure.map_map (measurable_id.prodMap measurable_snd) eProd.measurable,
          AEMeasurable.map_map_of_aemeasurable
            ((measurable_id.prodMap measurable_snd).comp eProd.measurable).aemeasurable hπ_aem]
        rfl
      rw [mutualInfoRV_def, heq]
      exact mutualInfo_map_prodMap_le π' measurable_id measurable_snd
    have htail_mi : mutualInfo π'.snd = mutualInfoRV Xtail Y P := by
      rw [hπ'_snd, mutualInfoRV_def]
    have hpi_mi : mutualInfoRV (fun ω i ↦ X i ω) Y P = mutualInfo π :=
      mutualInfoRV_def _ _ _
    rw [Fin.sum_univ_succAbove _ 0, hpi_mi, ← hchain]
    exact add_le_add hhead (hIH.trans_eq htail_mi.symm)

/-- **Superadditivity of mutual information across independent coordinates**: if
`X : ∀ i : ι, Ω → α i` are mutually independent random variables (`iIndepFun X P`) on arbitrary
measurable spaces, then
`∑ i : ι, mutualInfoRV (X i) Y P ≤ mutualInfoRV (fun ω i ↦ X i ω) Y P`. -/
theorem sum_mutualInfoRV_coord_le_mutualInfo_pi {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {β : Type*} [MeasurableSpace β]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ i : ι, Ω → α i} {Y : Ω → β} (hX : ∀ i, AEMeasurable (X i) P)
    (hY : AEMeasurable Y P) (hind : iIndepFun X P) :
    ∑ i : ι, mutualInfoRV (X i) Y P ≤ mutualInfoRV (fun ω i ↦ X i ω) Y P := by
  let eqv : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hind' : iIndepFun (fun k : Fin (Fintype.card ι) ↦ X (eqv k)) P :=
    hind.precomp eqv.injective
  have hfin := sum_mutualInfoRV_coord_le_mutualInfo_pi_fin (fun k ↦ hX (eqv k)) hY hind'
  let em : (Π k : Fin (Fintype.card ι), α (eqv k)) ≃ᵐ Π i : ι, α i :=
    MeasurableEquiv.piCongrLeft α eqv
  have hsum_eq : ∑ k : Fin (Fintype.card ι), mutualInfoRV (X (eqv k)) Y P =
      ∑ i : ι, mutualInfoRV (X i) Y P :=
    eqv.sum_comp fun i ↦ mutualInfoRV (X i) Y P
  have hcomp_eq : (em ∘ fun ω k ↦ X (eqv k) ω) = fun ω i ↦ X i ω := by
    ext ω i
    obtain ⟨k, rfl⟩ := eqv.surjective i
    exact MeasurableEquiv.piCongrLeft_apply_apply eqv (fun k ↦ X (eqv k) ω) k
  have hmi_eq : mutualInfoRV (fun ω k ↦ X (eqv k) ω) Y P =
      mutualInfoRV (fun ω i ↦ X i ω) Y P := by
    rw [← hcomp_eq]
    exact (mutualInfoRV_comp_equiv_left
      (aemeasurable_pi_iff.mpr fun k ↦ hX (eqv k)) hY em).symm
  rw [hsum_eq, hmi_eq] at hfin
  exact hfin

/-- Coordinate-to-coordinate mutual-information lower bound across independent input coordinates:
`∑ i : ι, mutualInfoRV (X i) (fun ω ↦ Y ω i) P ≤ mutualInfoRV (fun ω i ↦ X i ω) Y P`. -/
theorem sum_mutualInfoRV_coord_coord_le_mutualInfo_pi {ι : Type*} [Fintype ι]
    {α γ : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (γ i)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ i : ι, Ω → α i} {Y : Ω → ∀ i : ι, γ i} (hX : ∀ i, AEMeasurable (X i) P)
    (hY : AEMeasurable Y P) (hind : iIndepFun X P) :
    ∑ i : ι, mutualInfoRV (X i) (fun ω ↦ Y ω i) P ≤ mutualInfoRV (fun ω i ↦ X i ω) Y P := by
  have hle : ∀ i : ι, mutualInfoRV (X i) (fun ω ↦ Y ω i) P ≤ mutualInfoRV (X i) Y P :=
    fun i ↦ by
      simpa only [Function.comp_def, id_eq] using
        mutualInfoRV_comp_le (hX i) hY measurable_id (measurable_pi_apply i)
  exact (Finset.sum_le_sum fun i _ ↦ hle i).trans
    (sum_mutualInfoRV_coord_le_mutualInfo_pi hX hY hind)

end InformationTheory

end
